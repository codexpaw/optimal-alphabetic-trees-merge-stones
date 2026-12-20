/-!
V6 local lemmas, Lean 4.37.1. No libraries required beyond the Lean prelude.
The one-dimensional support proof is adapted from v5audit/Dual.lean.
Here index 0 denotes the target row after translating and dividing by k-1.
This file does not implement the algorithm or prove the global runtime.
-/
namespace KaryBatch

def ConvexOn (f : Int → Int) (L R : Int) : Prop :=
  ∀ i : Int, L < i → i < R → f i + f i ≤ f (i-1) + f (i+1)

theorem forward_support (g : Int → Int) (T : Int)
    (h1 : 0 < T → g 0 ≤ g 1)
    (h : ∀ i, 0 < i → i < T → g i + g i ≤ g (i-1) + g (i+1))
    (n : Nat) (hn : (n:Int) ≤ T) : g 0 ≤ g (n:Int) ∧
      (0 < (n:Int) → g ((n:Int)-1) ≤ g (n:Int)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (by omega)
    have hs : g (n:Int) ≤ g ((n:Int)+1) := by
      by_cases hz : n = 0
      · subst n
        simpa using h1 (by omega)
      · have hc := h n (by omega) (by omega)
        have hp := ih'.2 (by omega)
        omega
    have he : ((n.succ : Nat) : Int) = (n:Int)+1 := by omega
    rw [he, Int.add_sub_cancel]
    exact ⟨Int.le_trans ih'.1 hs, fun _ => hs⟩

theorem support (f : Int → Int) (L R : Int) (hl : L ≤ 0) (hr : 0 ≤ R)
    (hc : ConvexOn f L R) :
    ∃ p : Int, ∀ i, L ≤ i → i ≤ R → f 0 ≤ f i + p*i := by
  let p := if 0 < R then f 0 - f 1 else f (-1) - f 0
  let g (i : Int) := f i + p*i
  have g0 : g 0 = f 0 := by simp [g]
  have step : ConvexOn g L R := by
    intro i hi hj
    have h := hc i hi hj
    simp only [g, Int.mul_sub, Int.mul_add, Int.mul_one]
    omega
  have hpos : 0 < R → g 0 ≤ g 1 := by
    intro h
    simp [g,p,h]
    omega
  have hneg : L < 0 → g 0 ≤ g (-1) := by
    intro h
    by_cases hR : 0 < R
    · have h2 := step 0 h hR
      have h3 : g 0 = g 1 := by
        simp [g,p,hR]
        omega
      simp only [Int.zero_add,Int.zero_sub] at h2
      omega
    · simp [g,p,hR]
      omega
  refine ⟨p, ?_⟩
  intro i hi hj
  rw [← g0]
  change g 0 ≤ g i
  by_cases h : 0 ≤ i
  · have aux := (forward_support g R hpos
      (fun j ha hb => step j (by omega) hb) i.toNat (by omega)).1
    rwa [show (i.toNat : Int) = i by omega] at aux
  · have aux := (forward_support (fun j => g (-j)) (-L)
      (by simpa using hneg)
      (by
        intro j ha hb
        have b := step (-j) (by omega) (by omega)
        rw [show -(j-1) = -j+1 by omega, show -(j+1) = -j-1 by omega]
        omega) (-i).toNat (by omega)).1
    rwa [show -(0:Int) = 0 by omega,show -(((-i).toNat):Int) = i by omega] at aux

/-- A genuine lower edge, bracketing the requested integer row,
interpolates exactly. C represents the original family before compression. -/
theorem exact_chord (f : Int → Int) (L R : Int) (C : Int → Int → Prop)
    (hc : ConvexOn f L R)
    (sound : ∀ i c, C i c → L ≤ i ∧ i ≤ R ∧ f i ≤ c)
    (tight : C 0 (f 0))
    (a b ca cb : Int) (ha : 0 ≤ a) (hb : 0 ≤ b) (hlen : 0 < a+b)
    (left : C (-a) ca) (right : C b cb)
    (edge : ∀ i c, C i c → (i+a)*(cb-ca) ≤ (a+b)*(c-ca)) :
    b*ca+a*cb = (a+b)*f 0 ∧ (b*ca+a*cb)/(a+b) = f 0 := by
  obtain ⟨hl,hr,_⟩ := sound 0 _ tight
  obtain ⟨p,hp⟩ := support f L R hl hr hc
  obtain ⟨l1,r1,c1⟩ := sound _ _ left
  obtain ⟨l2,r2,c2⟩ := sound _ _ right
  have a0 := hp (-a) l1 r1
  have b0 := hp b l2 r2
  have h1 := Int.mul_le_mul_of_nonneg_left
      (by omega : f 0 ≤ ca + p*(-a)) hb
  have h2 := Int.mul_le_mul_of_nonneg_left
      (by omega : f 0 ≤ cb + p*b) ha
  have eq : b*(p*a) = a*(p*b) := by ac_rfl
  have h3 := edge _ _ tight
  rw [Int.mul_add, Int.mul_neg, Int.mul_neg] at h1
  rw [Int.mul_add] at h2
  simp only [Int.zero_add, Int.mul_sub, Int.add_mul] at h3
  have val : b*ca+a*cb = (a+b)*f 0 := by
    rw [Int.add_mul]
    omega
  refine ⟨val, ?_⟩
  rw [val, Int.mul_comm, Int.mul_ediv_cancel _ (by omega : a+b ≠ 0)]

/-- A group of size D with r >= 8 k D leaves room for a normalized query. -/
theorem threshold_room (k r D T : Nat) (hk : 3 ≤ k) (hd : 1 ≤ D)
    (heavy : 8*k*D ≤ r) (threshold : r ≤ k*T + 2*(k-1)) :
    8*D-1 ≤ T ∧ 2*D+2 < T := by
  have hh : k*(8*D) < k*(T+2) := by
    rw [← Nat.mul_assoc, Nat.mul_comm k 8, Nat.mul_add, Nat.mul_comm k 2]
    omega
  have := Nat.lt_of_mul_lt_mul_left hh
  omega

theorem multiplier_cut (k r D T q : Nat) (hk : 3 ≤ k)
    (hd : 1 ≤ D) (ht : 8*D-1 ≤ T)
    (hr : r ≤ k*T + 2*(k-1))
    (hexp : q*(T-D) ≤ 2*r) :
    q < k*k := by
  have hg : 2*r+2 < k*(3*(T-D)) := by
    have h := Nat.mul_le_mul_left k (by omega : 2*T+4 ≤ 3*(T-D))
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc, Nat.mul_comm k 4] at h
    omega
  have hg' : k*(3*(T-D)) ≤ k*(k*(T-D)) :=
    Nat.mul_le_mul_left k (Nat.mul_le_mul_right (T-D) hk)
  have h : q*(T-D) < k*k*(T-D) := by
    rw [Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_right h

/-- A terminal paired with any offset from the compatible residue class
starts at more than D roots. -/
theorem safe_row (T D Q x off y : Int) (hq : 0<Q)
    (ht : 2*D+2 < T) (hx : Q*(T-D) ≤ x)
    (hoff : off ≤ Q*2) (hrow : Q*y+off = x) : D < y := by
  have h : Q*(T-D-2) ≤ Q*y := by rw [Int.mul_sub]; omega
  have := Int.le_of_mul_le_mul_left h hq
  omega

/-- If there are more middle trees than the integer weight ratio,
one of these trees is lighter than the maximum leaf. -/
theorem cheap_tree (a : List Nat) (w W : Nat)
    (hw : 0 < w) (hW : a.sum ≤ W) (hcount : W / w < a.length) :
    ∃ v ∈ a, v < w := by
  have hh : W < a.length * w := (Nat.div_lt_iff_lt_mul hw).mp hcount
  have aux : ∀ b : List Nat, b.sum < b.length * w → ∃ v ∈ b, v < w := by
    intro b
    induction b with
    | nil => simp
    | cons x xs ih =>
      intro h
      by_cases hx : x < w
      · exact ⟨x, by simp, hx⟩
      · simp only [List.sum_cons, List.length_cons, Nat.succ_mul] at h
        obtain ⟨v, hv, hl⟩ := ih (by omega)
        exact ⟨v, List.mem_cons_of_mem _ hv, hl⟩
  exact aux a (by omega)

theorem last_cap (m k peak l r D : Nat)
    (hm : m ≤ peak) (hl : l ≤ k-1) (hr : r ≤ k-1) :
    k*m+l+r ≤ 2*D+k*peak+2*(k-1) := by
  have h := Nat.mul_le_mul_left k hm
  omega

theorem pure_cut (m k peak D used : Nat) (hk : 3 ≤ k) (hu : used ≤ D)
    (hm : 2*D+k*peak+2*(k-1) < m) :
    peak < m-used ∧ 2*D+2 < m := by
  have h := Nat.mul_le_mul_right peak (by omega : 1 ≤ k)
  rw [Nat.one_mul] at h
  omega

#print axioms cheap_tree
#print axioms exact_chord
#print axioms threshold_room
#print axioms multiplier_cut
#print axioms safe_row
#print axioms last_cap
#print axioms pure_cut
end KaryBatch
