import KaryAlphabetic.V6.Kernel
namespace KaryAlphabetic.V6
open OTree

/-- Select which families to retain. The selectors only see k, total mass,
maximum leaf weight, and the three state coordinates. -/
structure Policy where
  useUp : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  useDown : Nat → Nat → Nat → Nat → Nat → Nat → Bool

def allMoves : Policy := ⟨fun _ _ _ _ _ _ => true,fun _ _ _ _ _ _ => true⟩

def Adequate (pol : Policy) : Prop :=
  ∀ (w : Nat → Nat) (k a b p l m r : Nat),
  3 ≤ k → a ≤ p → p < b → (∀ i, a ≤ i → i < b → w i ≤ w p) →
  (w p = 0 → p = a) → l < k → r < k → HasForest w k a b l m r →
  let W := rangeSum w a (b-a)
  let c := optForest w k a b l m r
  (pol.useUp k W (w p) l m r = true ∧
    HasForest w k a b 0 (k*m+l+r) 0 ∧ c = W + optForest w k a b 0 (k*m+l+r) 0) ∨
  (pol.useDown k W (w p) l m r = true ∧ Child w k a b p l m r c)

theorem all_ok : Adequate allMoves := by
  intro w k a b p l m r hk ha hb hp _ _ _ hf
  obtain ⟨c,h,rfl⟩ := (cartesian_dp_exact w k a b p l m r (by omega) ha hb hp hf).2
  rcases h with h|h
  · exact .inl ⟨rfl,h⟩
  · exact .inr ⟨rfl,h⟩

def row (pol : Policy) (A B : Table) (k n W x : Nat) : Nat → Table
  | 0 => fun _ _ _ => none
  | t+1 => fun l m r =>
    if l+m+r = 0 ∨ n < l+m+r then none else
    let up := if pol.useUp k W x l m r then
        expand W (row pol A B k n W x t 0 (k*m+l+r) 0) else []
    let dn := if pol.useDown k W x l m r then down A B k x l m r else []
    (up ++ dn).min?

variable {w : Nat → Nat} {k a b p : Nat} {A B : Table} {pol : Policy}

theorem row_exact (hpol : Adequate pol) (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b)
    (hp : ∀ i, a ≤ i → i < b → w i ≤ w p)
    (hz : w p = 0 → p = a)
    (hA : Exact w k a p A) (hB : Exact w k (p+1) b B) (t l m r : Nat)
    (hl : l < k) (hr : r < k) (ht : b-a < m+t) :
    Cell w k a b l m r
      (row pol A B k (b-a) (rangeSum w a (b-a)) (w p) t l m r) := by
  induction t generalizing l m r with
  | zero =>
    apply impossible
    intro hf
    have := root_bounds (by omega) hf
    omega
  | succ t ih =>
    rw [row]
    dsimp only
    split
    · apply impossible
      intro hf
      have := root_bounds (by omega) hf
      omega
    · have hg : m < k*m+l+r := by
        have h := Nat.mul_le_mul_right m hk
        omega
      have hx := ih 0 (k*m+l+r) 0 (by omega) (by omega) (by omega)
      apply minimize (p:=p) (by omega) ha hb
      · intro c hc
        rw [List.mem_append] at hc
        rcases hc with h|h
        · split at h
          · exact .inl ((mem_expand hx).mp h)
          · contradiction
        · split at h
          · exact .inr ((mem_down hA hB hl hr _).mp h)
          · contradiction
      · intro hf
        rw [List.mem_append]
        rcases hpol w k a b p l m r hk ha hb hp hz hl hr hf with ⟨hu,h⟩|⟨hd,h⟩
        · exact .inl (by rw [ite_eq_left hu]; exact (mem_expand hx).mpr h)
        · exact .inr (by rw [ite_eq_left hd]; exact (mem_down hA hB hl hr _).mpr h)

def cache {α : Type} (n : Nat) (f : Nat → α) (d : α) : Nat → α :=
  let data := Array.ofFn (fun i : Fin n => f i.val)
  fun i => data[i]?.getD d

theorem cache_hit {α : Type} (n : Nat) (f : Nat → α) (d : α) (i : Nat)
    (h : i < n) : cache n f d i = f i := by
  simp [cache, Array.getElem?_ofFn,h]

def freeze (k n : Nat) (f : Table) : Table :=
  flipRows (cache k (fun l => cache k (fun r => cache (n+1) (fun m => f l m r) none)
    (fun _ => none)) (fun _ _ => none))
where
  flipRows (t : Table) : Table := fun l m r => t l r m

theorem freeze_exact (hk : 3 ≤ k) (hf : Exact w k a b A) :
    Exact w k a b (freeze k (b-a) A) := by
  intro l m r hl hr
  unfold freeze freeze.flipRows
  rw [cache_hit _ _ _ _ hl,cache_hit _ _ _ _ hr]
  by_cases h : m < b-a+1
  · rw [cache_hit _ _ _ _ h]
    exact hf l m r hl hr
  · simp only [cache,Array.getElem?_ofFn,dite_eq_right h,Option.getD_none]
    apply impossible
    intro H
    have := root_bounds (by omega) H
    omega

def pivot (w : Nat → Nat) : Nat → Nat → Nat
  | a,0 => a
  | a,n+1 =>
    let p := pivot w a n
    if w p < w (a+n) then a+n else p

theorem pivot_ok (w : Nat → Nat) (a n : Nat) (hn : 0 < n) :
    let p := pivot w a n
    a ≤ p ∧ p < a+n ∧ (∀ i, a ≤ i → i < a+n → w i ≤ w p) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simp [pivot]
      intro i hi hj
      rw [show i=a by omega]
      exact Nat.le_refl _
    · obtain ⟨h1,h2,h3⟩ := ih (by omega)
      rw [pivot]
      dsimp only
      split <;> refine ⟨by omega,by omega,?_⟩ <;> intro i hi hj <;>
        by_cases he : i = a+n
      all_goals first | subst i; omega | have := h3 i hi (by omega); omega

theorem pivot_zero (w : Nat → Nat) (a n : Nat) (h : w (pivot w a n) = 0) :
    pivot w a n = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pivot] at h ⊢
    dsimp only at h ⊢
    split at h <;> split <;> first | omega | exact ih h

def empty : Table := fun l m r => if l+m+r = 0 then some 0 else none

theorem empty_exact (w : Nat → Nat) (k a b : Nat) (hk : 3 ≤ k) (he : a = b) :
    Exact w k a b empty := by
  subst b
  intro l m r _ _
  unfold empty
  split
  · have hl : l=0 := by omega
    have hm : m=0 := by omega
    have hr : r=0 := by omega
    subst l m r
    have hv : ValidForest w k a a 0 0 0 [] [] [] :=
      ⟨trivial,trivial,trivial,rfl,rfl,rfl,by simp [boundedForestLeaves,leavesList,slice]⟩
    have h := optForest_le hv
    change optForest w k a a 0 0 0 ≤ 0 at h
    intro c
    have hh : HasForest w k a a 0 0 0 := ⟨_,_,_,hv⟩
    simp [hh,show optForest w k a a 0 0 0 = 0 by omega,eq_comm]
  · apply impossible
    intro hf
    have := root_bounds (by omega) hf
    omega

def build (pol : Policy) (w : Nat → Nat) (k : Nat) : Nat → Nat → Nat → Table
  | 0,_,_ => empty
  | t+1,a,b =>
    if b ≤ a then empty else
    let p := pivot w a (b-a)
    let A := build pol w k t a p
    let B := build pol w k t (p+1) b
    freeze k (b-a) (row pol A B k (b-a) (rangeSum w a (b-a)) (w p) (b-a+1))

theorem build_exact (hpol : Adequate pol) (hk : 3 ≤ k)
    (t : Nat) (hab : a ≤ b) (ht : b-a ≤ t) :
    Exact w k a b (build pol w k t a b) := by
  induction t generalizing a b with
  | zero => exact empty_exact _ _ _ _ hk (by omega)
  | succ t ih =>
    rw [build]
    split
    · exact empty_exact _ _ _ _ hk (by omega)
    · have hp := pivot_ok w a (b-a) (by omega)
      rw [Nat.add_sub_of_le hab] at hp
      obtain ⟨ha,hb,hmax⟩ := hp
      apply freeze_exact hk
      intro l m r hl hr
      exact row_exact hpol hk ha hb hmax (pivot_zero _ _ _) (ih (by omega) (by omega)) (ih (by omega) (by omega))
        _ l m r hl hr (by omega)

end KaryAlphabetic.V6
