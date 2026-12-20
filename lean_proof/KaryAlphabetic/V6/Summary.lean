import KaryAlphabetic.V6.FastOps

/-!
Executable transfer summaries and batch Minkowski interpolation for V6.

This module formalizes concrete heavy-chain segments (`List ChainStep`),
spine-following affine routes (`ChainRoute`), bucketed lower-hull summaries
(`leafSummary`, `composeSummary`, `pureSummary`), and batch Minkowski
interpolation (`batchTable`), proving full soundness and exactness with
respect to `optForest`.
-/

namespace KaryAlphabetic.V6

/-! ### 1. Concrete heavy-chain steps and `ChainRoute` -/

/-- One step on a heavy chain from interval `[a, b)` to heavy child `[i, j)` via pivot `p`. -/
structure ChainStep where
  a : Nat
  b : Nat
  p : Nat
  i : Nat
  j : Nat
  deriving Repr, DecidableEq

/-- Total number of leaves removed along a list of chain steps. -/
def stepsLoss : List ChainStep → Nat
  | [] => 0
  | st :: rest => loss st.a st.b st.i st.j + stepsLoss rest

theorem stepsLoss_append (s₁ s₂ : List ChainStep) :
    stepsLoss (s₁ ++ s₂) = stepsLoss s₁ + stepsLoss s₂ := by
  induction s₁ with
  | nil => simp [stepsLoss]
  | cons st rest ih => simp [stepsLoss, ih, Nat.add_assoc]

/-- Validity of a concrete chain segment `[a, b) → ... → [A, B)` with ratio cap `P`. -/
def ValidSteps (w : Nat → Nat) (P A B : Nat) : Nat → Nat → List ChainStep → Prop
  | a, b, [] => a = A ∧ b = B
  | a, b, st :: rest =>
      st.a = a ∧ st.b = b ∧ Split w P st.a st.b st.p st.i st.j ∧
      ValidSteps w P A B st.i st.j rest

theorem ValidSteps.weaken {w : Nat → Nat} {P₁ P₂ A B a b : Nat} {steps : List ChainStep}
    (hP : P₁ ≤ P₂) (h : ValidSteps w P₁ A B a b steps) :
    ValidSteps w P₂ A B a b steps := by
  induction steps generalizing a b with
  | nil => exact h
  | cons st rest ih =>
    obtain ⟨ha, hb, s, hrest⟩ := h
    exact ⟨ha, hb, ⟨s.ha, s.hb, s.peak, s.tie, Nat.le_trans s.bound hP, s.canon, s.side⟩,
      ih hrest⟩

theorem ValidSteps.append {w : Nat → Nat} {P a₁ b₁ a₂ b₂ a₃ b₃ : Nat}
    {s₁ s₂ : List ChainStep}
    (h₁ : ValidSteps w P a₂ b₂ a₁ b₁ s₁) (h₂ : ValidSteps w P a₃ b₃ a₂ b₂ s₂) :
    ValidSteps w P a₃ b₃ a₁ b₁ (s₁ ++ s₂) := by
  induction s₁ generalizing a₁ b₁ with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h₁
    exact h₂
  | cons st rest ih =>
    obtain ⟨ha, hb, s, hrest⟩ := h₁
    exact ⟨ha, hb, s, ih hrest⟩

theorem ValidSteps.toSpine {w : Nat → Nat} {P A B a b : Nat} {steps : List ChainStep}
    (h : ValidSteps w P A B a b steps) :
    Spine w P A B a b (stepsLoss steps) := by
  induction steps generalizing a b with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    exact .stop
  | cons st rest ih =>
    obtain ⟨rfl, rfl, s, hrest⟩ := h
    exact .step s (ih hrest)

theorem Split.loss_pos {w : Nat → Nat} {P a b p i j : Nat}
    (s : Split w P a b p i j) : 0 < loss a b i j := by
  have ha := s.ha
  have hb := s.hb
  rcases s.side with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold loss <;> omega

theorem Edge.dest_lt {w : Nat → Nat} {k a b p l r i j u v d c : Nat}
    (hk : 3 ≤ k) (hl : l < k) (hr : r < k) (e : Edge w k a b p l r i j u v d c) :
    u < k ∧ v < k := by
  cases e <;> omega

/-- An affine route strictly following the concrete heavy steps `steps`. -/
inductive ChainRoute (w : Nat → Nat) (k : Nat) :
    List ChainStep → Nat → Nat → Nat → Nat → Nat → Int → Nat → Prop
  | nil (l r : Nat) : ChainRoute w k [] l r l r 1 0 0
  | cut (st : ChainStep) (rest : List ChainStep)
      {l r s t d z u v Q : Nat} {off : Int} {c : Nat}
      (e : Edge w k st.a st.b st.p l r st.i st.j s t d z)
      (hd : d ≤ loss st.a st.b st.i st.j)
      (sub : ChainRoute w k rest s t u v Q off c) :
      ChainRoute w k (st :: rest) l r u v Q (off - ↑(Q * d)) (z + c)
  | up (st : ChainStep) (rest : List ChainStep)
      {l r u v Q : Nat} {off : Int} {c : Nat}
      (hl : l < k) (hr : r < k)
      (sub : ChainRoute w k (st :: rest) 0 0 u v Q off c) :
      ChainRoute w k (st :: rest) l r u v
        (k * Q) (off + ↑(Q * (l + r))) (rangeSum w st.a (st.b - st.a) + c)

theorem ChainRoute.toRoute {w : Nat → Nat} {k P A B a b l r u v Q c : Nat} {off : Int}
    {steps : List ChainStep} (hv : ValidSteps w P A B a b steps)
    (h : ChainRoute w k steps l r u v Q off c) :
    Route w k A B a b (stepsLoss steps) l r u v Q off c := by
  induction h generalizing a b with
  | nil l r =>
    obtain ⟨rfl, rfl⟩ := hv
    exact .stop l r
  | cut st rest e hd _ ih =>
    obtain ⟨rfl, rfl, s, hrest⟩ := hv
    exact .cut s.ha s.hb s.canon e hd (ih hrest)
  | up st rest hl hr _ ih =>
    obtain ⟨rfl, rfl, s, hrest⟩ := hv
    have hpos := s.loss_pos
    exact .up (by simp [stepsLoss]; omega) (Nat.lt_of_le_of_lt s.ha s.hb) hl hr
      (ih ⟨rfl, rfl, s, hrest⟩)

theorem ChainRoute.is_pow {w : Nat → Nat} {k l r u v Q c : Nat} {off : Int}
    {steps : List ChainStep} (h : ChainRoute w k steps l r u v Q off c) :
    ∃ j, Q = k ^ j := by
  induction h with
  | nil => exact ⟨0, by simp⟩
  | cut _ _ _ _ _ ih => exact ih
  | up _ _ _ _ _ ih =>
    obtain ⟨j, rfl⟩ := ih
    exact ⟨j + 1, by rw [Nat.pow_succ']⟩

theorem ChainRoute.trans {w : Nat → Nat} {k : Nat}
    {s₁ s₂ : List ChainStep} {l r s t u v Q₁ Q₂ c₁ c₂ : Nat} {off₁ off₂ : Int}
    (h₁ : ChainRoute w k s₁ l r s t Q₁ off₁ c₁)
    (h₂ : ChainRoute w k s₂ s t u v Q₂ off₂ c₂) :
    ChainRoute w k (s₁ ++ s₂) l r u v (Q₁ * Q₂) ((Q₂ : Int) * off₁ + off₂) (c₁ + c₂) := by
  induction h₁ with
  | nil l r => simpa using h₂
  | @cut st rest l r s' t' d z u' v' Q off c e hd sub ih =>
    have hsub := ih h₂
    have heq : (Q₂ : Int) * (off - ↑(Q * d)) + off₂ =
        ((Q₂ : Int) * off + off₂) - ↑(Q * Q₂ * d) := by
      rw [Int.mul_sub]
      have : (Q₂ : Int) * ↑(Q * d) = ↑(Q * Q₂ * d) := by
        rw [← Int.natCast_mul]; congr 1; ac_rfl
      omega
    have hc : z + c + c₂ = z + (c + c₂) := by omega
    rw [List.cons_append, heq, hc]
    exact .cut st (rest ++ s₂) e hd hsub
  | @up st rest l r u' v' Q off c hl hr sub ih =>
    have hsub := ih h₂
    have hQ : k * Q * Q₂ = k * (Q * Q₂) := by ac_rfl
    have heq : (Q₂ : Int) * (off + ↑(Q * (l + r))) + off₂ =
        ((Q₂ : Int) * off + off₂) + ↑(Q * Q₂ * (l + r)) := by
      rw [Int.mul_add]
      have : (Q₂ : Int) * ↑(Q * (l + r)) = ↑(Q * Q₂ * (l + r)) := by
        rw [← Int.natCast_mul]; congr 1; ac_rfl
      omega
    have hc : rangeSum w st.a (st.b - st.a) + c + c₂ =
        rangeSum w st.a (st.b - st.a) + (c + c₂) := by omega
    rw [List.cons_append, hQ, heq, hc]
    exact .up st (rest ++ s₂) hl hr hsub

private theorem chainRoute_split_cons {w : Nat → Nat} {k : Nat} (hk : 3 ≤ k)
    (st : ChainStep) (rest s₂ : List ChainStep)
    (ih : ∀ {l r u v Q c} {off : Int}, l < k → r < k →
      ChainRoute w k (rest ++ s₂) l r u v Q off c →
      ∃ s t Q₁ Q₂ off₁ off₂ c₁ c₂,
        s < k ∧ t < k ∧
        Q = Q₁ * Q₂ ∧ off = (Q₂ : Int) * off₁ + off₂ ∧ c = c₁ + c₂ ∧
        ChainRoute w k rest l r s t Q₁ off₁ c₁ ∧
        ChainRoute w k s₂ s t u v Q₂ off₂ c₂)
    {L : List ChainStep} (hL : L = st :: (rest ++ s₂))
    {l r u v Q c : Nat} {off : Int} (hl : l < k) (hr : r < k)
    (h : ChainRoute w k L l r u v Q off c) :
    ∃ s t Q₁ Q₂ off₁ off₂ c₁ c₂,
      s < k ∧ t < k ∧
      Q = Q₁ * Q₂ ∧ off = (Q₂ : Int) * off₁ + off₂ ∧ c = c₁ + c₂ ∧
      ChainRoute w k (st :: rest) l r s t Q₁ off₁ c₁ ∧
      ChainRoute w k s₂ s t u v Q₂ off₂ c₂ := by
  induction h with
  | nil => cases hL
  | @cut st' rest' l r s' t' d z u' v' Q off c e hd sub _ =>
    injection hL with hst hrest
    subst st'; subst rest'
    obtain ⟨hs', ht'⟩ := e.dest_lt hk hl hr
    obtain ⟨s, t, Q₁, Q₂, off₁, off₂, c₁, c₂, hs, ht, rfl, rfl, rfl, h₁, h₂⟩ := ih hs' ht' sub
    refine ⟨s, t, Q₁, Q₂, off₁ - ↑(Q₁ * d), off₂, z + c₁, c₂, hs, ht, rfl, ?_, by omega,
      .cut st rest e hd h₁, h₂⟩
    rw [Int.mul_sub]
    have : (Q₂ : Int) * ↑(Q₁ * d) = ↑(Q₁ * Q₂ * d) := by
      rw [← Int.natCast_mul]; congr 1; ac_rfl
    omega
  | @up st' rest' l r u' v' Q off c hl' hr' sub ih_up =>
    injection hL with hst hrest
    subst st'; subst rest'
    obtain ⟨s, t, Q₁, Q₂, off₁, off₂, c₁, c₂, hs, ht, rfl, rfl, rfl, h₁, h₂⟩ :=
      ih_up rfl (by omega) (by omega)
    refine ⟨s, t, k * Q₁, Q₂, off₁ + ↑(Q₁ * (l + r)), off₂,
      rangeSum w st.a (st.b - st.a) + c₁, c₂, hs, ht, by ac_rfl, ?_, by omega,
      .up st rest hl' hr' h₁, h₂⟩
    rw [Int.mul_add]
    have : (Q₂ : Int) * ↑(Q₁ * (l + r)) = ↑(Q₁ * Q₂ * (l + r)) := by
      rw [← Int.natCast_mul]; congr 1; ac_rfl
    omega

theorem ChainRoute.split {w : Nat → Nat} {k : Nat} (hk : 3 ≤ k)
    {s₁ s₂ : List ChainStep} {l r u v Q c : Nat} {off : Int}
    (hl : l < k) (hr : r < k)
    (h : ChainRoute w k (s₁ ++ s₂) l r u v Q off c) :
    ∃ s t Q₁ Q₂ off₁ off₂ c₁ c₂,
      s < k ∧ t < k ∧
      Q = Q₁ * Q₂ ∧ off = (Q₂ : Int) * off₁ + off₂ ∧ c = c₁ + c₂ ∧
      ChainRoute w k s₁ l r s t Q₁ off₁ c₁ ∧
      ChainRoute w k s₂ s t u v Q₂ off₂ c₂ := by
  induction s₁ generalizing l r u v Q off c with
  | nil =>
    exact ⟨l, r, 1, Q, 0, off, 0, c, hl, hr, by omega, by simp, by omega, .nil l r, h⟩
  | cons st rest ih =>
    exact chainRoute_split_cons hk st rest s₂ (fun hl' hr' h' => ih hl' hr' h') rfl hl hr h

/-- Tightness of `ChainRoute`: mirrors `route_exists` along a concrete `List ChainStep`. -/
theorem chainRoute_exists {w : Nat → Nat} {k P A B a b l m r e : Nat}
    {steps : List ChainStep} (hk : 3 ≤ k)
    (hv : ValidSteps w P A B a b steps)
    (hl : l < k) (hr : r < k) (hm : stepsLoss steps < m)
    (hp : P < k ^ e * (m - stepsLoss steps))
    (hf : HasForest w k a b l m r) :
    ∃ u v Q off c x,
      ChainRoute w k steps l r u v Q off c ∧
      u < k ∧ v < k ∧ Q ≤ k ^ e ∧ x ≤ max m (k * P + 2 * (k - 1)) ∧
      ((Q * m : Nat) : Int) + off = (x : Int) ∧
      HasForest w k A B u x v ∧
      optForest w k a b l m r = c + optForest w k A B u x v := by
  induction steps generalizing a b l m r e with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hv
    exact ⟨l, r, 1, 0, 0, m, .nil l r, hl, hr, Nat.pow_pos (by omega),
      Nat.le_max_left .., by simp, hf, by simp⟩
  | cons st rest ih =>
    obtain ⟨rfl, rfl, s, hrest⟩ := hv
    have pos := s.loss_pos
    induction e using Nat.strongRecOn generalizing l m r with
    | ind e smaller =>
      rcases pruning_ok w k st.a st.b st.p l m r hk s.ha s.hb s.peak s.tie hl hr hf with
        ⟨hu, hu', he⟩ | ⟨_, hc⟩
      · have hle : m ≤ P := Nat.le_trans (of_decide_eq_true hu) s.bound
        cases e with
        | zero => simp at hp; omega
        | succ f =>
          have hmul := Nat.mul_le_mul_right m hk
          have hp' : P < k ^ f * (k * m + l + r - stepsLoss (st :: rest)) := by
            rw [Nat.pow_succ, Nat.mul_assoc] at hp
            apply Nat.lt_of_lt_of_le hp
            apply Nat.mul_le_mul_left
            have h := Nat.le_mul_of_pos_left (stepsLoss (st :: rest)) (by omega : 0 < k)
            rw [Nat.mul_sub]
            omega
          obtain ⟨u, v, Q, off, c, x, hpath, hu, hv', hQ, hx, hgrid, hbot, hh⟩ :=
            smaller f (by omega) (l := 0) (r := 0) (by omega) (by omega) (by omega) hp' hu'
          refine ⟨u, v, k * Q, off + ↑(Q * (l + r)), rangeSum w st.a (st.b - st.a) + c, x,
            .up st rest hl hr hpath, hu, hv', ?_, ?_, ?_, hbot, by omega⟩
          · rw [Nat.pow_succ', Nat.mul_le_mul_left_iff (by omega)]
            exact hQ
          · have h := Nat.mul_le_mul_left k hle
            omega
          · rw [show k * m + l + r = k * m + (l + r) by omega, Nat.mul_add,
              ← Nat.mul_assoc, Nat.mul_comm Q k] at hgrid
            omega
      · simp only [stepsLoss] at hm hp
        obtain ⟨s', t', d, z, hedge, hs, ht, hd, hf', he⟩ :=
          edge_complete hk s.ha s.hb hl hr s.side (by omega) hc
        have hp' : P < k ^ e * (m - d - stepsLoss rest) :=
          Nat.lt_of_lt_of_le hp (Nat.mul_le_mul_left _ (by omega))
        obtain ⟨u, v, Q, off, c, x, hpath, hu, hv', hQ, hx, hgrid, hbot, hh⟩ :=
          ih hrest hs ht (by omega) hp' hf'
        refine ⟨u, v, Q, off - ↑(Q * d), z + c, x, .cut st rest hedge hd hpath, hu, hv', hQ,
          by omega, ?_, hbot, by omega⟩
        have hh' : Q * (m - d) + Q * d = Q * m := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
        omega

/-! ### 2. Bucketed Transfer Summaries -/

/-- Bucketed transfer summary indexed by `(l, r, u, v, j, rem)` where `Q = k^j` (`j ≤ e`)
and `rem < k^e * (k - 1)` is the Euclidean residue `off % (k^e * (k - 1))`. -/
abbrev Summary := Nat → Nat → Nat → Nat → Nat → Nat → List Pt

/-- Euclidean remainder of an integer modulo a positive `Nat`, returned as a `Nat`. -/
def modNat (x : Int) (m : Nat) : Nat := (x % (m : Int)).toNat

theorem modNat_lt (x : Int) {m : Nat} (hm : 0 < m) : modNat x m < m := by
  have h1 : 0 ≤ x % (m : Int) := Int.emod_nonneg x (by omega)
  have h2 : x % (m : Int) < (m : Int) := Int.emod_lt_of_pos x (by omega)
  unfold modNat
  omega

theorem modNat_eq_emod (x : Int) {m : Nat} (hm : 0 < m) :
    (modNat x m : Int) = x % (m : Int) := by
  have h1 : 0 ≤ x % (m : Int) := Int.emod_nonneg x (by omega)
  unfold modNat
  omega

theorem pow_pos_of_ge3 {k : Nat} (hk : 3 ≤ k) (e : Nat) : 0 < k ^ e :=
  Nat.pow_pos (by omega)

theorem pow_inj_of_ge3 {k j₁ j₂ : Nat} (hk : 3 ≤ k) (h : k ^ j₁ = k ^ j₂) : j₁ = j₂ := by
  by_cases h1 : j₁ < j₂
  · have := Nat.pow_lt_pow_right (show 1 < k by omega) h1; omega
  · by_cases h2 : j₂ < j₁
    · have := Nat.pow_lt_pow_right (show 1 < k by omega) h2; omega
    · omega

theorem pow_le_iff_le {k j₁ j₂ : Nat} (hk : 3 ≤ k) : k ^ j₁ ≤ k ^ j₂ ↔ j₁ ≤ j₂ := by
  constructor
  · intro h
    by_cases hgt : j₂ < j₁
    · have := Nat.pow_lt_pow_right (show 1 < k by omega) hgt; omega
    · omega
  · exact Nat.pow_le_pow_right (by omega)

/-- Correctness invariant of a `Summary` for a concrete chain segment `steps` with exponent cap `e`. -/
structure ValidSummary (w : Nat → Nat) (k : Nat) (steps : List ChainStep)
    (e : Nat) (S : Summary) : Prop where
  chain : ∀ l r u v j rem, l < k → r < k → u < k → v < k → j ≤ e → rem < k ^ e * (k - 1) →
    HullChain (S l r u v j rem)
  sound : ∀ l r u v j rem p, l < k → r < k → u < k → v < k → j ≤ e → rem < k ^ e * (k - 1) →
    p ∈ S l r u v j rem →
    ChainRoute w k steps l r u v (k ^ j) p.1 p.2 ∧
    p.1 % ((k ^ e * (k - 1) : Nat) : Int) = (rem : Int)
  complete : ∀ l r u v j off c, l < k → r < k → u < k → v < k → j ≤ e →
    ChainRoute w k steps l r u v (k ^ j) off c →
    Dominates (S l r u v j (modNat off (k ^ e * (k - 1)))) [(off, c)]

/-- Two points with equal Euclidean remainder mod `m` have difference divisible by `m`. -/
private theorem cong_of_emod_eq {m : Nat} {r : Int} {pts : List Pt}
    (h : ∀ p ∈ pts, p.1 % (m : Int) = r) :
    ∀ p ∈ pts, ∀ q ∈ pts, (p.1 - q.1) % (m : Int) = 0 := by
  intro p hp q hq
  rw [Int.sub_emod, h p hp, h q hq, Int.sub_self, Int.zero_emod]

/-- Build a strictly-evaluated `MemSummary` from a bucket generator, proving `ValidSummary`. -/
theorem memSummary_build_valid {w : Nat → Nat} {k e : Nat} {steps : List ChainStep}
    {f : Summary} (hk : 3 ≤ k) (hf : ValidSummary w k steps e f) :
    ValidSummary w k steps e (MemSummary.build k e f).get := by
  have hmod : 0 < k ^ e * (k - 1) := Nat.mul_pos (pow_pos_of_ge3 hk e) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro l r u v j rem hl hr hu hv hj hrem
    rw [MemSummary.get_build k e f hl hr hu hv hj hrem]
    exact hf.chain l r u v j rem hl hr hu hv hj hrem
  · intro l r u v j rem p hl hr hu hv hj hrem hp
    rw [MemSummary.get_build k e f hl hr hu hv hj hrem] at hp
    exact hf.sound l r u v j rem p hl hr hu hv hj hrem hp
  · intro l r u v j off c hl hr hu hv hj hrt
    rw [MemSummary.get_build k e f hl hr hu hv hj (modNat_lt off hmod)]
    exact hf.complete l r u v j off c hl hr hu hv hj hrt

/-! ### 3. Single-step leaf summary (`leafSummary`) -/

/-- Enumerate all heavy-step edges `(u, v, d, cost)` from a single node `(st, light)`. -/
def stepEdges (light : Table) (k wp lightSize : Nat) (heavyRight : Bool) (l r : Nat) :
    List (Nat × Nat × Nat × Nat) :=
  if heavyRight then
    -- Heavy child is right `[p+1, b)`, light child is left `[a, p)` of size `lightSize = p - a`
    ((List.range (lightSize + 1)).flatMap fun s =>
      match light l s 0 with
      | some c => [(0, r, s + 1, c)]
      | none => []) ++
    ((List.range (lightSize + 1)).flatMap fun s =>
      (List.range k).flatMap fun u =>
        match light l s u with
        | some c => [(k - 1 - u, r, s + 1, c + wp)]
        | none => []) ++
    ((List.range l).flatMap fun t =>
      match light t 0 0 with
      | some c => [(l - 1 - t, r, 0, c + wp)]
      | none => [])
  else
    -- Heavy child is left `[a, p)`, light child is right `[p+1, b)` of size `lightSize = b - (p+1)`
    ((List.range (lightSize + 1)).flatMap fun s =>
      match light 0 s r with
      | some c => [(l, 0, s + 1, c)]
      | none => []) ++
    ((List.range (lightSize + 1)).flatMap fun s =>
      (List.range k).flatMap fun v =>
        match light v s r with
        | some c => [(l, k - 1 - v, s + 1, wp + c)]
        | none => []) ++
    ((List.range r).flatMap fun t =>
      match light 0 0 (r - 1 - t) with
      | some c => [(l, t, 0, wp + c)]
      | none => [])

theorem mem_stepEdges_right {w : Nat → Nat} {k a b p l r u v d c : Nat} {L : Table}
    (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b) (hl : l < k) (hr : r < k)
    (hL : Exact w k a p L) :
    (u, v, d, c) ∈ stepEdges L k (w p) (p - a) true l r ↔
    Edge w k a b p l r (p + 1) b u v d c := by
  simp only [stepEdges, ite_true, List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ((⟨s, hs, h⟩ | ⟨s, hs, u', hu', h⟩) | ⟨t, ht, h⟩)
    · cases hEq : L l s 0 with
      | none => simp [hEq] at h
      | some c₀ =>
        obtain ⟨hf, rfl⟩ := (hL l s 0 hl (by omega) c₀).mp hEq
        simp [hEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact .rb hf
    · cases hEq : L l s u' with
      | none => simp [hEq] at h
      | some c₀ =>
        obtain ⟨hf, rfl⟩ := (hL l s u' hl hu' c₀).mp hEq
        simp [hEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact .rc (show u' + (k - 1 - u') = k - 1 by omega) hf
    · cases hEq : L t 0 0 with
      | none => simp [hEq] at h
      | some c₀ =>
        obtain ⟨hf, rfl⟩ := (hL t 0 0 (by omega) (by omega) c₀).mp hEq
        simp [hEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact .rd ht hf
  · intro he
    cases he with
    | @rb s hf =>
      have hs := (root_bounds (by omega) hf).1
      have hEq := (hL l s 0 hl (by omega) _).mpr ⟨hf, rfl⟩
      exact .inl (.inl ⟨s, by omega, by simp [hEq]⟩)
    | @rc s u' _ huv hf =>
      have hs := (root_bounds (by omega) hf).1
      have hEq := (hL l s u' hl (by omega) _).mpr ⟨hf, rfl⟩
      refine .inl (.inr ⟨s, by omega, u', by omega, ?_⟩)
      simp [hEq, show k - 1 - u' = u by omega]
    | @rd t ht hf =>
      have hEq := (hL t 0 0 (by omega) (by omega) _).mpr ⟨hf, rfl⟩
      exact .inr ⟨t, ht, by simp [hEq]⟩
    | lb _ => omega
    | lc _ _ => omega
    | le _ _ => omega

theorem mem_stepEdges_left {w : Nat → Nat} {k a b p l r u v d c : Nat} {R : Table}
    (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b) (hl : l < k) (hr : r < k)
    (hR : Exact w k (p + 1) b R) :
    (u, v, d, c) ∈ stepEdges R k (w p) (b - (p + 1)) false l r ↔
    Edge w k a b p l r a p u v d c := by
  simp only [stepEdges, Bool.false_eq_true, ite_false, List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ((⟨s, hs, h⟩ | ⟨s, hs, v', hv', h⟩) | ⟨t, ht, h⟩)
    · cases hEq : R 0 s r with
      | none => simp [hEq] at h
      | some c₀ =>
        obtain ⟨hf, rfl⟩ := (hR 0 s r (by omega) hr c₀).mp hEq
        simp [hEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact .lb hf
    · cases hEq : R v' s r with
      | none => simp [hEq] at h
      | some c₀ =>
        obtain ⟨hf, rfl⟩ := (hR v' s r hv' hr c₀).mp hEq
        simp [hEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact .lc (show (k - 1 - v') + v' = k - 1 by omega) hf
    · cases hEq : R 0 0 (r - 1 - t) with
      | none => simp [hEq] at h
      | some c₀ =>
        obtain ⟨hf, rfl⟩ := (hR 0 0 (r - 1 - t) (by omega) (by omega) c₀).mp hEq
        simp [hEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact .le ht hf
  · intro he
    cases he with
    | @lb s hf =>
      have hs := (root_bounds (by omega) hf).1
      have hEq := (hR 0 s r (by omega) hr _).mpr ⟨hf, rfl⟩
      exact .inl (.inl ⟨s, by omega, by simp [hEq]⟩)
    | @lc s _ v' huv hf =>
      have hs := (root_bounds (by omega) hf).1
      have hEq := (hR v' s r (by omega) hr _).mpr ⟨hf, rfl⟩
      refine .inl (.inr ⟨s, by omega, v', by omega, ?_⟩)
      simp [hEq, show k - 1 - v' = v by omega]
    | @le _ ht hf =>
      have hEq := (hR 0 0 (r - 1 - v) (by omega) (by omega) _).mpr ⟨hf, rfl⟩
      exact .inr ⟨v, ht, by simp [hEq]⟩
    | rb _ => omega
    | rc _ _ => omega
    | rd _ _ => omega

theorem edge_d_le_loss {w : Nat → Nat} {k a b p i j l r u v d c : Nat}
    (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b) (e : Edge w k a b p l r i j u v d c) :
    d ≤ loss a b i j := by
  cases e with
  | rb hf =>
    have hs := (root_bounds (by omega) hf).1; unfold loss; omega
  | rc _ hf =>
    have hs := (root_bounds (by omega) hf).1; unfold loss; omega
  | rd _ _ => exact Nat.zero_le _
  | lb hf =>
    have hs := (root_bounds (by omega) hf).1; unfold loss; omega
  | lc _ hf =>
    have hs := (root_bounds (by omega) hf).1; unfold loss; omega
  | le _ _ => exact Nat.zero_le _

/-- Build the exact single-step `MemSummary` for a single heavy-chain node
using linear-time `O(span)` integer bucket-sort lower hulls (`bucketLowerHull`). -/
def leafSummary (light : MemTable) (k wp W lightSize : Nat) (heavyRight : Bool) (e : Nat) : MemSummary :=
  let m := k ^ e * (k - 1)
  MemSummary.build k e fun l r u v j rem =>
    let edges := stepEdges light.get k wp lightSize heavyRight (if j = 0 then l else 0) (if j = 0 then r else 0)
    let shift : Int := if j = 0 then 0 else ((k ^ (j - 1) * (l + r) : Nat) : Int)
    let extra : Nat := j * W
    let pts := edges.flatMap fun (u', v', d, c) =>
      if u' = u ∧ v' = v then
        let off : Int := shift - (d : Int)
        if modNat off m = rem then [(off, extra + c)] else []
      else []
    bucketLowerHull m pts

private theorem chainRoute_single_up_iter {w : Nat → Nat} {k : Nat} (st : ChainStep)
    (u v d c : Nat) (e0 : Edge w k st.a st.b st.p 0 0 st.i st.j u v d c)
    (hd : d ≤ loss st.a st.b st.i st.j) (hk : 3 ≤ k) :
    ∀ j, ChainRoute w k [st] 0 0 u v (k ^ j) (-(d : Int)) (j * rangeSum w st.a (st.b - st.a) + c)
  | 0 => by
    simpa using ChainRoute.cut st [] e0 hd (.nil u v)
  | j + 1 => by
    have ih := chainRoute_single_up_iter st u v d c e0 hd hk j
    have h := ChainRoute.up st [] (by omega : 0 < k) (by omega : 0 < k) ih
    rw [Nat.pow_succ']
    have hoff : (-(d : Int)) + ↑(k ^ j * (0 + 0)) = -(d : Int) := by simp
    have hcost : rangeSum w st.a (st.b - st.a) + (j * rangeSum w st.a (st.b - st.a) + c) =
        (j + 1) * rangeSum w st.a (st.b - st.a) + c := by
      rw [Nat.succ_mul]; omega
    rw [hoff, hcost] at h
    exact h

private theorem chainRoute_single_elim {w : Nat → Nat} {k : Nat} (st : ChainStep)
    {L : List ChainStep} (hL : L = [st])
    {l r u v Q c : Nat} {off : Int}
    (h : ChainRoute w k L l r u v Q off c) :
    ∃ j d z,
      Q = k ^ j ∧
      (if j = 0 then
        Edge w k st.a st.b st.p l r st.i st.j u v d z ∧ off = -(d : Int) ∧ c = z
      else
        Edge w k st.a st.b st.p 0 0 st.i st.j u v d z ∧
        off = ((k ^ (j - 1) * (l + r) : Nat) : Int) - (d : Int) ∧
        c = j * rangeSum w st.a (st.b - st.a) + z) := by
  induction h with
  | nil => cases hL
  | @cut st' rest l r s t d z u' v' Q off c e hd sub _ =>
    injection hL with hst hrest
    subst hst; subst hrest
    cases sub with
    | nil =>
      refine ⟨0, d, z, by simp, ?_⟩
      simp [e]
  | @up st' rest l r u' v' Q off c hl hr sub ih =>
    injection hL with hst hrest
    subst hst; subst hrest
    obtain ⟨j, d, z, hQ, hbody⟩ := ih rfl
    refine ⟨j + 1, d, z, by rw [hQ, Nat.pow_succ'], ?_⟩
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    by_cases hj : j = 0
    · subst hj
      simp only [ite_true] at hbody
      obtain ⟨he, hoff, hc⟩ := hbody
      refine ⟨he, ?_, ?_⟩
      · subst hQ; rw [hoff]; simp; omega
      · rw [hc]; simp
    · simp only [hj, ite_false] at hbody
      obtain ⟨he, hoff, hc⟩ := hbody
      refine ⟨he, ?_, ?_⟩
      · subst hQ; rw [hoff]; simp; omega
      · rw [hc, Nat.succ_mul]; omega

theorem leafSummary_valid {w : Nat → Nat} {k e : Nat} {st : ChainStep}
    {light : MemTable} {heavyRight : Bool} {lightSize : Nat}
    (hk : 3 ≤ k) (ha : st.a ≤ st.p) (hb : st.p < st.b)
    (hdir : if heavyRight then
      st.i = st.p + 1 ∧ st.j = st.b ∧ lightSize = st.p - st.a ∧ Exact w k st.a st.p light.get
      else
      st.i = st.a ∧ st.j = st.p ∧ lightSize = st.b - (st.p + 1) ∧ Exact w k (st.p + 1) st.b light.get) :
    ValidSummary w k [st] e
      (leafSummary light k (w st.p) (rangeSum w st.a (st.b - st.a)) lightSize heavyRight e).get := by
  have hmem : ∀ l r u v d c, l < k → r < k →
      ((u, v, d, c) ∈ stepEdges light.get k (w st.p) lightSize heavyRight l r ↔
       Edge w k st.a st.b st.p l r st.i st.j u v d c) := by
    intro l r u v d c hl hr
    cases heavyRight
    · obtain ⟨hi, hj, hsz, hR⟩ := hdir
      rw [hi, hj, hsz]
      exact mem_stepEdges_left hk ha hb hl hr hR
    · obtain ⟨hi, hj, hsz, hL⟩ := hdir
      rw [hi, hj, hsz]
      exact mem_stepEdges_right hk ha hb hl hr hL
  have hmod : 0 < k ^ e * (k - 1) := Nat.mul_pos (pow_pos_of_ge3 hk e) (by omega)
  unfold leafSummary
  apply memSummary_build_valid hk
  have hpts_mod : ∀ (l r u v j rem : Nat) (p : Pt),
      p ∈ ((stepEdges light.get k (w st.p) lightSize heavyRight (if j = 0 then l else 0)
            (if j = 0 then r else 0)).flatMap fun (u', v', d, c) =>
          if u' = u ∧ v' = v then
            let shift : Int := if j = 0 then 0 else ((k ^ (j - 1) * (l + r) : Nat) : Int)
            let off : Int := shift - (d : Int)
            if modNat off (k ^ e * (k - 1)) = rem then
              [(off, j * rangeSum w st.a (st.b - st.a) + c)]
            else []
          else []) →
      p.1 % ((k ^ e * (k - 1) : Nat) : Int) = (rem : Int) := by
    intro l r u v j rem p hp
    simp only [List.mem_flatMap] at hp
    obtain ⟨⟨u', v', d, c⟩, _, hIn⟩ := hp
    by_cases huv : u' = u ∧ v' = v
    · rw [ite_eq_left huv] at hIn
      let shift : Int := if j = 0 then 0 else ((k ^ (j - 1) * (l + r) : Nat) : Int)
      change p ∈ (if modNat (shift - (d : Int)) (k ^ e * (k - 1)) = rem
                  then [(shift - (d : Int), j * rangeSum w st.a (st.b - st.a) + c)] else []) at hIn
      by_cases hrm : modNat (shift - (d : Int)) (k ^ e * (k - 1)) = rem
      · rw [ite_eq_left hrm, List.mem_singleton] at hIn
        subst hIn; dsimp only; rw [← hrm, modNat_eq_emod _ hmod]
      · rw [ite_eq_right hrm] at hIn; cases hIn
    · rw [ite_eq_right huv] at hIn; cases hIn
  refine ⟨?_, ?_, ?_⟩
  · intro l r u v j rem _ _ _ _ _ _
    exact bucketLowerHull_chain _ _
  · intro l r u v j rem p hl hr hu hv hj hrem hp
    have hmemPts := bucketLowerHull_subset (cong_of_emod_eq (hpts_mod l r u v j rem)) hp
    simp only [List.mem_flatMap] at hmemPts
    obtain ⟨⟨u', v', d, c⟩, hEdge, hIn⟩ := hmemPts
    by_cases huv : u' = u ∧ v' = v
    · rw [ite_eq_left huv] at hIn
      obtain ⟨rfl, rfl⟩ := huv
      let shift : Int := if j = 0 then 0 else ((k ^ (j - 1) * (l + r) : Nat) : Int)
      change p ∈ (if modNat (shift - (d : Int)) (k ^ e * (k - 1)) = rem
                  then [(shift - (d : Int), j * rangeSum w st.a (st.b - st.a) + c)] else []) at hIn
      by_cases hrm : modNat (shift - (d : Int)) (k ^ e * (k - 1)) = rem
      · rw [ite_eq_left hrm, List.mem_singleton] at hIn
        subst hIn
        refine ⟨?_, ?_⟩
        · by_cases hj0 : j = 0
          · subst hj0
            simp only [ite_true] at hEdge
            have hsh : shift = 0 := by simp [shift]
            have he := (hmem l r u' v' d c hl hr).mp hEdge
            have hd := edge_d_le_loss hk ha hb he
            simpa [hsh] using ChainRoute.cut st [] he hd (.nil u' v')
          · simp only [hj0, ite_false] at hEdge
            have hsh : shift = ((k ^ (j - 1) * (l + r) : Nat) : Int) := by simp [shift, hj0]
            have he := (hmem 0 0 u' v' d c (by omega) (by omega)).mp hEdge
            have hd := edge_d_le_loss hk ha hb he
            obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
            have hsub := chainRoute_single_up_iter st u' v' d c he hd hk j'
            have hup := ChainRoute.up st [] hl hr hsub
            rw [Nat.pow_succ']
            have hoff : -(d : Int) + ↑(k ^ j' * (l + r)) = shift - (d : Int) := by
              rw [hsh]; simp; omega
            have hcost : rangeSum w st.a (st.b - st.a) + (j' * rangeSum w st.a (st.b - st.a) + c) =
                (j' + 1) * rangeSum w st.a (st.b - st.a) + c := by
              rw [Nat.succ_mul]; omega
            rw [hoff, hcost] at hup
            exact hup
        · dsimp only
          rw [← hrm, modNat_eq_emod _ hmod]
      · rw [ite_eq_right hrm] at hIn; cases hIn
    · rw [ite_eq_right huv] at hIn; cases hIn
  · intro l r u v j off c hl hr hu hv hj hrt
    obtain ⟨j', d, z, hQ, hbody⟩ := chainRoute_single_elim st rfl hrt
    have hj_eq : j = j' := pow_inj_of_ge3 hk hQ
    subst hj_eq
    apply (bucketLowerHull_dominates (cong_of_emod_eq (hpts_mod l r u v j (modNat off (k ^ e * (k - 1)))))).trans
    apply Dominates.of_subset
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simp only [List.mem_flatMap]
    refine ⟨(u, v, d, z), ?_, ?_⟩
    · by_cases hj0 : j = 0
      · subst hj0
        simp only [ite_true] at hbody ⊢
        exact (hmem l r u v d z hl hr).mpr hbody.1
      · simp only [hj0, ite_false] at hbody ⊢
        exact (hmem 0 0 u v d z (by omega) (by omega)).mpr hbody.1
    · by_cases hj0 : j = 0
      · subst hj0
        simp only [ite_true] at hbody ⊢
        obtain ⟨_, rfl, rfl⟩ := hbody
        simp
      · simp only [hj0, ite_false] at hbody ⊢
        obtain ⟨_, rfl, rfl⟩ := hbody
        simp

/-! ### 4. Composition (`composeSummary`) and pure `Q = 1` projection (`pureSummary`) -/

/-- Pre-index non-empty buckets `(s, t, rem₁, A)` of `S` by `(l, r, j₁)` once per `composeSummary`
call so inner `e = 2` compositions skip empty `S₁` entries without rescanning `k² · m` slots. -/
private def nonEmptyBuckets (k e : Nat) (S : MemSummary) : Array (List (Nat × Nat × Nat × List Pt)) :=
  let m := k ^ e * (k - 1)
  let stride := e + 1
  Array.ofFn (n := k * k * stride) fun idx =>
    let j₁ := idx.val % stride
    let q := idx.val / stride
    let l := q / k
    let r := q % k
    (List.range k).flatMap fun s =>
      (List.range k).flatMap fun t =>
        (List.range m).flatMap fun rem₁ =>
          let A := S.get l r s t j₁ rem₁
          if A.isEmpty then [] else [(s, t, rem₁, A)]

private theorem nonEmptyBuckets_idx_lt {k e l r j₁ : Nat} (hl : l < k) (hr : r < k) (hj₁ : j₁ ≤ e) :
    (l * k + r) * (e + 1) + j₁ < k * k * (e + 1) := by
  have hlr : l * k + r < k * k := by
    have h1 : (l + 1) * k ≤ k * k := Nat.mul_le_mul_right k hl
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  have h2 : (l * k + r + 1) * (e + 1) ≤ k * k * (e + 1) := Nat.mul_le_mul_right (e + 1) hlr
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private theorem mem_nonEmptyBuckets {k e l r j₁ s t rem₁ : Nat} {S : MemSummary} {A : List Pt}
    (hl : l < k) (hr : r < k) (hj₁ : j₁ ≤ e) :
    (s, t, rem₁, A) ∈ (nonEmptyBuckets k e S)[(l * k + r) * (e + 1) + j₁]?.getD [] ↔
    s < k ∧ t < k ∧ rem₁ < k ^ e * (k - 1) ∧ A = S.get l r s t j₁ rem₁ ∧ A.isEmpty = false := by
  have hlt := nonEmptyBuckets_idx_lt hl hr hj₁
  have hget : (nonEmptyBuckets k e S)[(l * k + r) * (e + 1) + j₁]?.getD [] =
      (List.range k).flatMap fun s =>
        (List.range k).flatMap fun t =>
          (List.range (k ^ e * (k - 1))).flatMap fun rem₁ =>
            let A := S.get l r s t j₁ rem₁
            if A.isEmpty then [] else [(s, t, rem₁, A)] := by
    have hmod1 : ((l * k + r) * (e + 1) + j₁) % (e + 1) = j₁ := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hdiv1 : ((l * k + r) * (e + 1) + j₁) / (e + 1) = l * k + r := by
      rw [Nat.mul_comm (l * k + r) (e + 1), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hdiv2 : (l * k + r) / k = l := by
      rw [Nat.mul_comm l k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    have hmod2 : (l * k + r) % k = r := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
    unfold nonEmptyBuckets
    dsimp only
    rw [Array.getElem?_eq_getElem (by simp; exact hlt), Array.getElem_ofFn]
    simp only [Option.getD_some, hmod1, hdiv1, hdiv2, hmod2]
  rw [hget]
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨s', hs', t', ht', r₁', hr₁', hmem⟩
    split at hmem
    · cases hmem
    · rename_i hne
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hmem
      refine ⟨hs', ht', hr₁', rfl, ?_⟩
      cases hEq : (S.get l r s t j₁ rem₁).isEmpty with
      | false => rfl
      | true => exact (hne hEq).elim
  · rintro ⟨hs, ht, hr₁, rfl, hne⟩
    refine ⟨s, hs, t, ht, rem₁, hr₁, ?_⟩
    rw [hne]; simp

/-- Compose two transfer `MemSummary`s with exponent cap `e` using sparse `S₁` buckets,
direct modular subtraction for `rem₂`, Minkowski sums, and linear-time `bucketLowerHull`. -/
def composeSummary (k e : Nat) (S₁ S₂ : MemSummary) : MemSummary :=
  let m := k ^ e * (k - 1)
  let ne1 := nonEmptyBuckets k e S₁
  MemSummary.build k e fun l r u v j rem =>
    let pts :=
      (List.range (j + 1)).flatMap fun j₁ =>
        let j₂ := j - j₁
        let factor : Int := ((k ^ j₂ : Nat) : Int)
        let entries := ne1[(l * k + r) * (e + 1) + j₁]?.getD []
        entries.flatMap fun (s, t, rem₁, A) =>
          let rem₂ := modNat ((rem : Int) - factor * (rem₁ : Int)) m
          let B := S₂.get s t u v j₂ rem₂
          if B.isEmpty then [] else minkGo factor A B
    bucketLowerHull m pts

private theorem modNat_linear_cong {m : Nat} (factor x₁ x₂ : Int)
    {r₁ r₂ : Nat} (h₁ : x₁ % (m : Int) = (r₁ : Int)) (h₂ : x₂ % (m : Int) = (r₂ : Int)) :
    (factor * x₁ + x₂) % (m : Int) = (factor * (r₁ : Int) + (r₂ : Int)) % (m : Int) := by
  have hr1 : (r₁ : Int) % (m : Int) = (r₁ : Int) := by rw [← h₁, Int.emod_emod]
  have hr2 : (r₂ : Int) % (m : Int) = (r₂ : Int) := by rw [← h₂, Int.emod_emod]
  rw [Int.add_emod (factor * x₁), Int.add_emod (factor * (r₁ : Int)),
      Int.mul_emod factor x₁, Int.mul_emod factor (r₁ : Int), h₁, h₂, hr1, hr2]

private theorem modNat_sub_add_cancel {m rem rem₁ : Nat} (factor : Int)
    (hmod : 0 < m) (hrem : rem < m) :
    (factor * (rem₁ : Int) + (modNat ((rem : Int) - factor * (rem₁ : Int)) m : Int)) % (m : Int) =
      (rem : Int) := by
  have h2 := modNat_eq_emod ((rem : Int) - factor * (rem₁ : Int)) hmod
  rw [Int.add_emod (factor * (rem₁ : Int)), h2, Int.emod_emod, ← Int.add_emod,
      show factor * (rem₁ : Int) + ((rem : Int) - factor * (rem₁ : Int)) = (rem : Int) by omega,
      Int.emod_eq_of_lt (by omega) (by omega)]

private theorem modNat_sub_unique {m rem rem₁ rem₂ : Nat} (factor : Int)
    (hmod : 0 < m) (hrem₂ : rem₂ < m)
    (hcong : modNat (factor * (rem₁ : Int) + (rem₂ : Int)) m = rem) :
    modNat ((rem : Int) - factor * (rem₁ : Int)) m = rem₂ := by
  have h1 : (factor * (rem₁ : Int) + (rem₂ : Int)) % (m : Int) = (rem : Int) := by
    rw [← modNat_eq_emod _ hmod, hcong]
  have h2 : ((rem : Int) - factor * (rem₁ : Int)) % (m : Int) = (rem₂ : Int) := by
    rw [← h1, Int.sub_emod, Int.emod_emod, ← Int.sub_emod,
        show factor * (rem₁ : Int) + (rem₂ : Int) - factor * (rem₁ : Int) = (rem₂ : Int) by omega,
        Int.emod_eq_of_lt (by omega) (by omega)]
  have h3 := modNat_eq_emod ((rem : Int) - factor * (rem₁ : Int)) hmod
  omega

theorem composeSummary_valid {w : Nat → Nat} {k e : Nat}
    {s₁ s₂ : List ChainStep} {S₁ S₂ : MemSummary}
    (hk : 3 ≤ k)
    (hS₁ : ValidSummary w k s₁ e S₁.get) (hS₂ : ValidSummary w k s₂ e S₂.get) :
    ValidSummary w k (s₁ ++ s₂) e (composeSummary k e S₁ S₂).get := by
  have hmod : 0 < k ^ e * (k - 1) := Nat.mul_pos (pow_pos_of_ge3 hk e) (by omega)
  unfold composeSummary
  apply memSummary_build_valid hk
  have hpts_sound : ∀ l r u v j rem p,
      l < k → r < k → u < k → v < k → j ≤ e → rem < k ^ e * (k - 1) →
      p ∈ ((List.range (j + 1)).flatMap fun j₁ =>
            let j₂ := j - j₁
            let factor : Int := ((k ^ j₂ : Nat) : Int)
            let entries := (nonEmptyBuckets k e S₁)[(l * k + r) * (e + 1) + j₁]?.getD []
            entries.flatMap fun (s, t, rem₁, A) =>
              let rem₂ := modNat ((rem : Int) - factor * (rem₁ : Int)) (k ^ e * (k - 1))
              let B := S₂.get s t u v j₂ rem₂
              if B.isEmpty then [] else minkGo factor A B) →
      ChainRoute w k (s₁ ++ s₂) l r u v (k ^ j) p.1 p.2 ∧
      p.1 % ((k ^ e * (k - 1) : Nat) : Int) = (rem : Int) := by
    intro l r u v j rem p hl hr hu hv hj hrem hmem
    simp only [List.mem_flatMap, List.mem_range] at hmem
    obtain ⟨j₁, hj₁, ⟨s, t, rem₁, A⟩, hne_mem, hIn⟩ := hmem
    obtain ⟨hs, ht, hrem₁, rfl, _⟩ := (mem_nonEmptyBuckets hl hr (by omega)).mp hne_mem
    dsimp only at hIn
    split at hIn
    · cases hIn
    · let rem₂ := modNat ((rem : Int) - ((k ^ (j - j₁) : Nat) : Int) * (rem₁ : Int)) (k ^ e * (k - 1))
      have hrem₂ : rem₂ < k ^ e * (k - 1) := modNat_lt _ hmod
      have hsub := minkGo_subset ((k ^ (j - j₁) : Nat) : Int)
        (S₁.get l r s t j₁ rem₁) (S₂.get s t u v (j - j₁) rem₂) hIn
      simp only [cartSum, List.mem_flatMap, List.mem_map] at hsub
      obtain ⟨p₁, hp₁, p₂, hp₂, rfl⟩ := hsub
      obtain ⟨hrt₁, hmod₁⟩ := hS₁.sound l r s t j₁ rem₁ p₁ hl hr hs ht (by omega) hrem₁ hp₁
      obtain ⟨hrt₂, hmod₂⟩ := hS₂.sound s t u v (j - j₁) rem₂ p₂ hs ht hu hv (by omega) hrem₂ hp₂
      refine ⟨?_, ?_⟩
      · have htr := hrt₁.trans hrt₂
        have hpow : k ^ j₁ * k ^ (j - j₁) = k ^ j := by
          rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow] at htr
        exact htr
      · dsimp only
        rw [modNat_linear_cong _ _ _ hmod₁ hmod₂]
        exact modNat_sub_add_cancel _ hmod hrem
  refine ⟨?_, ?_, ?_⟩
  · intro l r u v j rem _ _ _ _ _ _
    exact bucketLowerHull_chain _ _
  · intro l r u v j rem p hl hr hu hv hj hrem hp
    have hcong := cong_of_emod_eq fun q hq => (hpts_sound l r u v j rem q hl hr hu hv hj hrem hq).2
    exact hpts_sound l r u v j rem p hl hr hu hv hj hrem (bucketLowerHull_subset hcong hp)
  · intro l r u v j off c hl hr hu hv hj hrt
    obtain ⟨s, t, Q₁, Q₂, off₁, off₂, c₁, c₂, hs, ht, hQ, hoff, hc, hrt₁, hrt₂⟩ :=
      hrt.split hk hl hr
    obtain ⟨j₁, rfl⟩ := hrt₁.is_pow
    obtain ⟨j₂, rfl⟩ := hrt₂.is_pow
    have hj_sum : j = j₁ + j₂ := pow_inj_of_ge3 hk (by rw [hQ, Nat.pow_add])
    have hj₂_eq : j - j₁ = j₂ := by omega
    let m := k ^ e * (k - 1)
    let rem₁ := modNat off₁ m
    let rem₂ := modNat off₂ m
    have hrem₁ : rem₁ < m := modNat_lt off₁ hmod
    have hrem₂ : rem₂ < m := modNat_lt off₂ hmod
    have hcong : modNat (((k ^ j₂ : Nat) : Int) * (rem₁ : Int) + (rem₂ : Int)) m =
        modNat off m := by
      have h1 : off₁ % (m : Int) = (rem₁ : Int) := (modNat_eq_emod off₁ hmod).symm
      have h2 : off₂ % (m : Int) = (rem₂ : Int) := (modNat_eq_emod off₂ hmod).symm
      have h3 := modNat_linear_cong ((k ^ j₂ : Nat) : Int) off₁ off₂ h1 h2
      unfold modNat
      rw [hoff, h3]
    have hrem₂_inv : modNat ((modNat off m : Int) - ((k ^ j₂ : Nat) : Int) * (rem₁ : Int)) m = rem₂ :=
      modNat_sub_unique _ hmod hrem₂ hcong
    have hD₁ := hS₁.complete l r s t j₁ off₁ c₁ hl hr hs ht (by omega) hrt₁
    have hD₂ := hS₂.complete s t u v j₂ off₂ c₂ hs ht hu hv (by omega) hrt₂
    have hC₁ := hS₁.chain l r s t j₁ rem₁ hl hr hs ht (by omega) hrem₁
    have hC₂ := hS₂.chain s t u v j₂ rem₂ hs ht hu hv (by omega) hrem₂
    have hA_nonempty : (S₁.get l r s t j₁ rem₁).isEmpty = false := by
      obtain ⟨q, hq, _⟩ := hD₁ 0 1 (by omega) (off₁, c₁) (by simp)
      cases hEq : S₁.get l r s t j₁ rem₁ with
      | nil => rw [hEq] at hq; cases hq
      | cons _ _ => rfl
    have hB_nonempty : (S₂.get s t u v j₂ rem₂).isEmpty = false := by
      obtain ⟨q, hq, _⟩ := hD₂ 0 1 (by omega) (off₂, c₂) (by simp)
      cases hEq : S₂.get s t u v j₂ rem₂ with
      | nil => rw [hEq] at hq; cases hq
      | cons _ _ => rfl
    have hMink := minkGo_compose_dominates
      (factor := ((k ^ j₂ : Nat) : Int)) (by have := pow_pos_of_ge3 hk j₂; omega)
      hC₁ hC₂ hD₁ hD₂
    have hMemCart : (off, c) ∈ cartSum ((k ^ j₂ : Nat) : Int) [(off₁, c₁)] [(off₂, c₂)] := by
      simp [cartSum, hoff, hc]
    apply (bucketLowerHull_dominates (cong_of_emod_eq fun p hp =>
      (hpts_sound l r u v j (modNat off m) p hl hr hu hv hj (modNat_lt off hmod) hp).2)).trans
    intro A B hB z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    subst hz
    obtain ⟨q, hq, hle⟩ := hMink A B hB (off, c) hMemCart
    refine ⟨q, ?_, hle⟩
    simp only [List.mem_flatMap, List.mem_range]
    refine ⟨j₁, by omega, (s, t, rem₁, S₁.get l r s t j₁ rem₁), ?_, ?_⟩
    · exact (mem_nonEmptyBuckets hl hr (by omega)).mpr ⟨hs, ht, hrem₁, rfl, hA_nonempty⟩
    · dsimp only
      rw [hj₂_eq, hrem₂_inv, hB_nonempty]
      simpa using hq

/-- Downgrade an exponent-`e` `MemSummary` to a pure `Q = 1` (`e = 0`) `MemSummary`
using linear-time `bucketLowerHull`. -/
def pureSummary (k e : Nat) (S : MemSummary) : MemSummary :=
  let h := k - 1
  let m := k ^ e * h
  MemSummary.build k 0 fun l r u v _ rem =>
    let pts :=
      (List.range m).flatMap fun rem' =>
        if rem' % h = rem then S.get l r u v 0 rem' else []
    bucketLowerHull h pts

theorem pureSummary_valid {w : Nat → Nat} {k e : Nat}
    {steps : List ChainStep} {S : MemSummary}
    (hk : 3 ≤ k) (hS : ValidSummary w k steps e S.get) :
    ValidSummary w k steps 0 (pureSummary k e S).get := by
  have hh : 0 < k - 1 := by omega
  have hmod : 0 < k ^ e * (k - 1) := Nat.mul_pos (pow_pos_of_ge3 hk e) hh
  have hmod0 : 0 < k ^ 0 * (k - 1) := by simpa using hh
  unfold pureSummary
  apply memSummary_build_valid hk
  have hpts_sound : ∀ l r u v rem p,
      l < k → r < k → u < k → v < k → rem < k - 1 →
      p ∈ ((List.range (k ^ e * (k - 1))).flatMap fun rem' =>
          if rem' % (k - 1) = rem then S.get l r u v 0 rem' else []) →
      ChainRoute w k steps l r u v 1 p.1 p.2 ∧
      p.1 % ((k - 1 : Nat) : Int) = (rem : Int) := by
    intro l r u v rem p hl hr hu hv hrem hmem
    simp only [List.mem_flatMap, List.mem_range] at hmem
    obtain ⟨rem', hrem', hIn⟩ := hmem
    split at hIn
    · rename_i hrm
      obtain ⟨hrt, hmod'⟩ := hS.sound l r u v 0 rem' p hl hr hu hv (Nat.zero_le _) hrem' hIn
      refine ⟨by simpa using hrt, ?_⟩
      have hdvd : ((k - 1 : Nat) : Int) ∣ ((k ^ e * (k - 1) : Nat) : Int) :=
        ⟨(k ^ e : Nat), by rw [← Int.natCast_mul]; congr 1; ac_rfl⟩
      have h1 : p.1 % ((k - 1 : Nat) : Int) = (p.1 % ((k ^ e * (k - 1) : Nat) : Int)) % ((k - 1 : Nat) : Int) :=
        (Int.emod_emod_of_dvd p.1 hdvd).symm
      rw [h1, hmod', ← Int.natCast_emod, hrm]
    · simp at hIn
  refine ⟨?_, ?_, ?_⟩
  · intro l r u v j rem _ _ _ _ _ _
    exact bucketLowerHull_chain _ _
  · intro l r u v j rem p hl hr hu hv hj hrem hp
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [Nat.pow_zero, Nat.one_mul] at hrem ⊢
    have hcong := cong_of_emod_eq fun q hq => (hpts_sound l r u v rem q hl hr hu hv hrem hq).2
    exact hpts_sound l r u v rem p hl hr hu hv hrem (bucketLowerHull_subset hcong hp)
  · intro l r u v j off c hl hr hu hv hj hrt
    have hj0 : j = 0 := by omega
    subst hj0
    let rem' := modNat off (k ^ e * (k - 1))
    have hrem' : rem' < k ^ e * (k - 1) := modNat_lt off hmod
    have hrm : rem' % (k - 1) = modNat off (k ^ 0 * (k - 1)) := by
      simp only [Nat.pow_zero, Nat.one_mul]
      have hdvd : ((k - 1 : Nat) : Int) ∣ ((k ^ e * (k - 1) : Nat) : Int) :=
        ⟨(k ^ e : Nat), by rw [← Int.natCast_mul]; congr 1; ac_rfl⟩
      have h1 : off % ((k - 1 : Nat) : Int) = (rem' : Int) % ((k - 1 : Nat) : Int) := by
        rw [modNat_eq_emod off hmod]
        exact (Int.emod_emod_of_dvd off hdvd).symm
      have h2 : ((rem' % (k - 1) : Nat) : Int) = (modNat off (k - 1) : Int) := by
        rw [Int.natCast_emod, ← h1, modNat_eq_emod off hh]
      omega
    have hD := hS.complete l r u v 0 off c hl hr hu hv (Nat.zero_le _) hrt
    have hrem0 : modNat off (k ^ 0 * (k - 1)) < k - 1 := by simpa using modNat_lt off hmod0
    apply (bucketLowerHull_dominates (cong_of_emod_eq fun p hp =>
      (hpts_sound l r u v (modNat off (k ^ 0 * (k - 1))) p hl hr hu hv hrem0 hp).2)).trans
    intro A B hB z hz
    obtain ⟨q, hq, hle⟩ := hD A B hB z hz
    refine ⟨q, ?_, hle⟩
    simp only [List.mem_flatMap, List.mem_range]
    exact ⟨rem', hrem', by rw [ite_eq_left hrm]; exact hq⟩

/-! ### 5. Exact Batch Minkowski Evaluation (`batchTable`) -/

/-- Divide `x`-coordinates by `Q > 0`. -/
def divQ (Q : Nat) (p : Pt) : Pt := (p.1 / (Q : Int), p.2)

theorem dominates_divQ {Q : Nat} (hQ : 0 < Q) {M P : List Pt}
    (hD : Dominates M P)
    (hdivM : ∀ p ∈ M, p.1 % (Q : Int) = 0)
    (hdivP : ∀ p ∈ P, p.1 % (Q : Int) = 0) :
    Dominates (M.map (divQ Q)) (P.map (divQ Q)) := by
  intro A B hB z hz
  simp only [List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨q, hq, hle⟩ := hD A ((Q : Int) * B) (Int.mul_nonneg (by omega) hB) p hp
  refine ⟨divQ Q q, List.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
  have hq0 := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (hdivM q hq))
  have hp0 := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (hdivP p hp))
  dsimp only [divQ]
  have e1 : (Q : Int) * (B * (q.2 : Int) + A * (q.1 / (Q : Int))) =
      ((Q : Int) * B) * (q.2 : Int) + A * q.1 := by
    rw [Int.mul_add]
    have t1 : (Q : Int) * (B * (q.2 : Int)) = ((Q : Int) * B) * (q.2 : Int) := by ac_rfl
    have t2 : (Q : Int) * (A * (q.1 / (Q : Int))) = A * (q.1 / (Q : Int) * (Q : Int)) := by ac_rfl
    rw [t1, t2, hq0]
  have e2 : (Q : Int) * (B * (p.2 : Int) + A * (p.1 / (Q : Int))) =
      ((Q : Int) * B) * (p.2 : Int) + A * p.1 := by
    rw [Int.mul_add]
    have t1 : (Q : Int) * (B * (p.2 : Int)) = ((Q : Int) * B) * (p.2 : Int) := by ac_rfl
    have t2 : (Q : Int) * (A * (p.1 / (Q : Int))) = A * (p.1 / (Q : Int) * (Q : Int)) := by ac_rfl
    rw [t1, t2, hp0]
  exact Int.le_of_mul_le_mul_left (by rw [e1, e2]; exact hle) (by omega : (0 : Int) < (Q : Int))

/-- Sample all valid terminal entries `(x, bottom u x v)` with `lo ≤ x ≤ hi` and `x % step = res`. -/
def sampleTable (bottom : Table) (u v lo hi step res : Nat) : List Pt :=
  if step = 0 ∨ hi < lo then []
  else
    let x0 := lo + (res + step - lo % step) % step
    let cnt := if hi < x0 then 0 else (hi - x0) / step + 1
    (List.range cnt).flatMap fun idx =>
      let x := x0 + idx * step
      match bottom u x v with
      | some d => [((x : Int), d)]
      | none => []

theorem mem_sampleTable_iff {bottom : Table} {u v lo hi step res : Nat}
    (hstep : 0 < step) (hres : res < step) {p : Pt} :
    p ∈ sampleTable bottom u v lo hi step res ↔
    ∃ (x d : Nat), p = ((x : Int), d) ∧ lo ≤ x ∧ x ≤ hi ∧ x % step = res ∧ bottom u x v = some d := by
  unfold sampleTable
  by_cases hhl : hi < lo
  · simp only [show step = 0 ∨ hi < lo from .inr hhl, ite_true, List.not_mem_nil, false_iff]
    rintro ⟨x, _, _, _, _, _, _⟩; omega
  · simp only [show ¬ (step = 0 ∨ hi < lo) by omega, ite_false]
    let x0 := lo + (res + step - lo % step) % step
    have hx0_mod : x0 % step = res := by
      have hlt : lo % step < step := Nat.mod_lt lo hstep
      have h1 : x0 % step = (lo + (res + step - lo % step)) % step := by
        dsimp only [x0]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2 : (lo + (res + step - lo % step)) % step = res := by
        have hd := Nat.div_add_mod lo step
        rw [Nat.mul_comm step (lo / step)] at hd
        have eq1 : lo + (res + step - lo % step) = (lo / step + 1) * step + res := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [eq1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hres]
      rw [h1, h2]
    have hx0_ge : lo ≤ x0 := Nat.le_add_right _ _
    have hx0_le : ∀ x, lo ≤ x → x % step = res → x0 ≤ x := by
      intro x hxlo hxmod
      have hlt : lo % step < step := Nat.mod_lt lo hstep
      by_cases hcmp : lo % step ≤ res
      · have hdiff : (res + step - lo % step) % step = res - lo % step := by
          rw [show res + step - lo % step = step + (res - lo % step) by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hdiv : lo / step ≤ x / step := Nat.div_le_div_right hxlo
        have h1 := Nat.div_add_mod lo step
        have h2 := Nat.div_add_mod x step
        have hmul := Nat.mul_le_mul_left step hdiv
        omega
      · have hdiff : (res + step - lo % step) % step = res + step - lo % step :=
          Nat.mod_eq_of_lt (by omega)
        have h1 := Nat.div_add_mod lo step
        have h2 := Nat.div_add_mod x step
        have hdiv_lt : lo / step < x / step := by
          by_cases hle : x / step ≤ lo / step
          · have hmul := Nat.mul_le_mul_left step hle; omega
          · omega
        have hmul := Nat.mul_le_mul_left step (show lo / step + 1 ≤ x / step by omega)
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    by_cases hxhi : hi < x0
    · have hxhi' : hi < lo + (res + step - lo % step) % step := hxhi
      simp only [hxhi', ite_true, List.range_zero, List.flatMap_nil, List.not_mem_nil, false_iff]
      rintro ⟨x, _, _, hxlo, hxhi'', hxmod, _⟩
      have := hx0_le x hxlo hxmod
      omega
    · have hxhi' : ¬ hi < lo + (res + step - lo % step) % step := hxhi
      simp only [hxhi', ite_false, List.mem_flatMap, List.mem_range]
      constructor
      · rintro ⟨idx, hidx, hIn⟩
        change idx < (hi - x0) / step + 1 at hidx
        change p ∈ (match bottom u (x0 + idx * step) v with
          | some d => [(((x0 + idx * step : Nat) : Int), d)]
          | none => []) at hIn
        cases hEq : bottom u (x0 + idx * step) v with
        | none => rw [hEq] at hIn; cases hIn
        | some d =>
          rw [hEq, List.mem_singleton] at hIn
          refine ⟨x0 + idx * step, d, hIn, by omega, ?_, ?_, hEq⟩
          · have h1 : idx ≤ (hi - x0) / step := by omega
            have h2 := Nat.mul_le_mul_right step h1
            have h3 := Nat.div_mul_le_self (hi - x0) step
            omega
          · rw [Nat.add_mul_mod_self_right, hx0_mod]
      · rintro ⟨x, d, rfl, hxlo, hxhi'', hxmod, hEq⟩
        have hle := hx0_le x hxlo hxmod
        have hdiv : (x - x0) % step = 0 := by
          have h1 := Nat.div_add_mod x step
          have h2 := Nat.div_add_mod x0 step
          have heq : x - x0 = (x / step - x0 / step) * step := by
            rw [Nat.sub_mul]
            have hdl : x0 / step ≤ x / step := Nat.div_le_div_right hle
            have hm := Nat.mul_le_mul_left step hdl
            rw [Nat.mul_comm _ step, Nat.mul_comm _ step]
            omega
          rw [heq, Nat.mul_mod_left]
        refine ⟨(x - x0) / step, ?_, ?_⟩
        · change (x - x0) / step < (hi - x0) / step + 1
          have := Nat.div_le_div_right (show x - x0 ≤ hi - x0 by omega) (c := step)
          omega
        · change ((x : Int), d) ∈ (match bottom u (x0 + (x - x0) / step * step) v with
            | some d' => [(((x0 + (x - x0) / step * step : Nat) : Int), d')]
            | none => [])
          have hxx : x0 + (x - x0) / step * step = x := by
            have := Nat.div_add_mod (x - x0) step
            rw [hdiv, Nat.add_zero, Nat.mul_comm] at this
            omega
          rw [hxx, hEq]
          simp

/-- Build the batch hull for fixed `(l, r)` from `MemSummary` `S` and terminal `MemTable` `bottom`
using linear-time `O(span)` integer bucket-sort lower hulls (`bucketLowerHull`). -/
def batchHull (k e D Nv Nz start hi : Nat) (S : MemSummary) (bottom : MemTable) (l r : Nat) : List Pt :=
  let h := k - 1
  let m := k ^ e * h
  let mRes := (Nv + 2 * h - (l + r)) % h
  let cap := min hi Nz
  let pts :=
    (List.range k).flatMap fun u =>
      (List.range k).flatMap fun v =>
        (List.range (e + 1)).flatMap fun j =>
          let Q := k ^ j
          let step := Q * h
          (List.range m).flatMap fun rem =>
            let A := S.get l r u v j rem
            if A.isEmpty then []
            else
              let res := modNat (((Q * mRes : Nat) : Int) + (rem : Int)) step
              let B := bucketLowerHull step (sampleTable bottom.get u v (Q * (start - D)) cap step res)
              (minkGo 1 (negRev A) B).map (divQ Q)
  bucketLowerHull h pts

/-- Recover all rows in `[start, hi]` for all `(l, r)` into a strict `MemTable`
via Minkowski sums, `bucketLowerHull`, and linear-time `O(M + |H|)` monotonic two-pointer `sweepHull`. -/
def batchTable (k e D Nv Nz start hi : Nat) (S : MemSummary) (bottom : MemTable) : MemTable :=
  let h := k - 1
  let cap := min hi Nv
  let rows := Array.ofFn (n := k * k) fun idx =>
    let l := idx.val / k
    let r := idx.val % k
    let mRes := (Nv + 2 * h - (l + r)) % h
    let first := start + (mRes + h - start % h) % h
    sweepHull h first cap (batchHull k e D Nv Nz start hi S bottom l r)
  MemTable.build k cap fun l m r =>
    if l < k ∧ r < k ∧ start ≤ m ∧ m ≤ hi ∧ 0 < l + m + r ∧ l + m + r ≤ Nv ∧
       (l + m + r) % h = Nv % h then
      ((rows[l * k + r]?.getD #[])[m]?).join
    else none

private theorem first_le_and_sub_mod {h start m res : Nat}
    (hh : 0 < h) (hres : res < h) (hsm : start ≤ m) (hmod : m % h = res) :
    let first := start + (res + h - start % h) % h
    first ≤ m ∧ (m - first) % h = 0 := by
  intro first
  have hlt : start % h < h := Nat.mod_lt start hh
  have hfirst_mod : first % h = res := by
    have h1 : first % h = (start + (res + h - start % h)) % h := by
      dsimp only [first]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hd := Nat.div_add_mod start h
    rw [Nat.mul_comm h (start / h)] at hd
    have eq1 : start + (res + h - start % h) = (start / h + 1) * h + res := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [h1, eq1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hres]
  have hle : first ≤ m := by
    by_cases hcmp : start % h ≤ res
    · have hdiff : (res + h - start % h) % h = res - start % h := by
        rw [show res + h - start % h = h + (res - start % h) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv : start / h ≤ m / h := Nat.div_le_div_right hsm
      have h1 := Nat.div_add_mod start h
      have h2 := Nat.div_add_mod m h
      have hmul := Nat.mul_le_mul_left h hdiv
      dsimp only [first]; omega
    · have hdiff : (res + h - start % h) % h = res + h - start % h :=
        Nat.mod_eq_of_lt (by omega)
      have h1 := Nat.div_add_mod start h
      have h2 := Nat.div_add_mod m h
      have hdiv_lt : start / h < m / h := by
        by_cases hle' : m / h ≤ start / h
        · have hmul := Nat.mul_le_mul_left h hle'; omega
        · omega
      have hmul := Nat.mul_le_mul_left h (show start / h + 1 ≤ m / h by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      dsimp only [first]; omega
  refine ⟨hle, ?_⟩
  have h1 := Nat.div_add_mod m h
  have h2 := Nat.div_add_mod first h
  have heq : m - first = (m / h - first / h) * h := by
    rw [Nat.sub_mul]
    have hdl : first / h ≤ m / h := Nat.div_le_div_right hle
    have hm := Nat.mul_le_mul_left h hdl
    rw [Nat.mul_comm _ h, Nat.mul_comm _ h]
    omega
  rw [heq, Nat.mul_mod_left]

private theorem batch_div_and_point {w : Nat → Nat} {k a b A B D P e start hi l r u v j rem : Nat}
    {steps : List ChainStep} {bottom : Table}
    (hk : 3 ≤ k) (hv : ValidSteps w P A B a b steps) (hD : D = stepsLoss steps)
    (hmargin : 2 * D + 2 < start)
    (hu : u < k) (hv' : v < k) (hj : j ≤ e)
    {off : Int} {c₁ x c₂ : Nat}
    (hrt : ChainRoute w k steps l r u v (k ^ j) off c₁)
    (hmodOff : off % ((k ^ e * (k - 1) : Nat) : Int) = (rem : Int))
    (hxlo : k ^ j * (start - D) ≤ x) (hxhi : x ≤ min hi (B - A))
    (hxmod : x % (k ^ j * (k - 1)) =
      modNat (((k ^ j * ((b - a + 2 * (k - 1) - (l + r)) % (k - 1)) : Nat) : Int) + (rem : Int))
        (k ^ j * (k - 1)))
    (hbot : bottom u x v = some c₂) :
    let Q := k ^ j
    let z : Int := (x : Int) - off
    z % (Q : Int) = 0 ∧
    ∃ y : Nat, z / (Q : Int) = (y : Int) ∧
      y % (k - 1) = (b - a + 2 * (k - 1) - (l + r)) % (k - 1) ∧
      Point w k a b A B D e start hi l r bottom y (c₁ + c₂) := by
  intro Q z
  have hQpos : 0 < Q := pow_pos_of_ge3 hk j
  have hhpos : 0 < k - 1 := by omega
  have hstep : 0 < Q * (k - 1) := Nat.mul_pos hQpos hhpos
  have hdvdStep : ((Q * (k - 1) : Nat) : Int) ∣ ((k ^ e * (k - 1) : Nat) : Int) := by
    refine ⟨((k ^ (e - j) : Nat) : Int), ?_⟩
    rw [← Int.natCast_mul]
    congr 1
    have hpow : k ^ e = k ^ j * k ^ (e - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hj]
    rw [hpow]; ac_rfl
  have hoff_step : off % ((Q * (k - 1) : Nat) : Int) = (rem : Int) % ((Q * (k - 1) : Nat) : Int) := by
    rw [← hmodOff]
    exact (Int.emod_emod_of_dvd off hdvdStep).symm
  have hx_step : (x : Int) % ((Q * (k - 1) : Nat) : Int) =
      (((Q * ((b - a + 2 * (k - 1) - (l + r)) % (k - 1)) : Nat) : Int) + (rem : Int)) %
      ((Q * (k - 1) : Nat) : Int) := by
    rw [← Int.natCast_emod, hxmod, modNat_eq_emod _ hstep]
  have hdvdQ : (Q : Int) ∣ ((Q * (k - 1) : Nat) : Int) :=
    ⟨((k - 1 : Nat) : Int), by rw [← Int.natCast_mul]⟩
  have hz_step : z % ((Q * (k - 1) : Nat) : Int) =
      (((Q * ((b - a + 2 * (k - 1) - (l + r)) % (k - 1)) : Nat) : Int)) % ((Q * (k - 1) : Nat) : Int) := by
    show ((x : Int) - off) % ((Q * (k - 1) : Nat) : Int) = _
    rw [Int.sub_emod, hx_step, hoff_step]
    have hrem_add : ∀ A' R' M' : Int, ((A' + R') % M' - R' % M') % M' = A' % M' := by
      intro A' R' M'
      rw [← Int.sub_emod, show A' + R' - R' = A' by omega]
    rw [hrem_add]
  have hz_modQ : z % (Q : Int) = 0 := by
    have h2 : z % (Q : Int) = (z % ((Q * (k - 1) : Nat) : Int)) % (Q : Int) :=
      (Int.emod_emod_of_dvd z hdvdQ).symm
    rw [h2, hz_step, Int.emod_emod_of_dvd _ hdvdQ, Int.natCast_mul, Int.mul_emod_right]
  refine ⟨hz_modQ, ?_⟩
  have hroute : Route w k A B a b D l r u v Q off c₁ := hD ▸ hrt.toRoute hv
  obtain ⟨_, _, hoff_le⟩ := hroute.bounds hk
  have hz_pos : 0 < z := by
    have h1 : (Q : Int) * ((start - D : Nat) : Int) ≤ (x : Int) := by
      rw [← Int.natCast_mul]; exact Int.ofNat_le.mpr hxlo
    have h2 : (Q : Int) * 3 ≤ (Q : Int) * ((start - D : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  have hy_nn : 0 ≤ z / (Q : Int) := Int.ediv_nonneg (by omega) (by omega)
  let y : Nat := (z / (Q : Int)).toNat
  have hy_eq : (y : Int) = z / (Q : Int) := Int.toNat_of_nonneg hy_nn
  have hgrid : ((Q * y : Nat) : Int) + off = (x : Int) := by
    rw [Int.natCast_mul, hy_eq]
    have hmul := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero hz_modQ)
    omega
  have hy_mod : y % (k - 1) = (b - a + 2 * (k - 1) - (l + r)) % (k - 1) := by
    have hz_eq : z = ((Q * y : Nat) : Int) := by omega
    rw [hz_eq, ← Int.natCast_emod, ← Int.natCast_emod] at hz_step
    have hnat : (Q * y) % (Q * (k - 1)) =
        (Q * ((b - a + 2 * (k - 1) - (l + r)) % (k - 1))) % (Q * (k - 1)) := Int.ofNat.inj hz_step
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
        Nat.mod_eq_of_lt (Nat.mod_lt _ hhpos)] at hnat
    exact Nat.eq_of_mul_eq_mul_left hQpos hnat
  refine ⟨y, hy_eq.symm, hy_mod, u, v, Q, off, c₁, x, c₂, hroute, hu, hv',
    (pow_le_iff_le hk).mpr hj, hxlo, Nat.le_trans hxhi (Nat.min_le_left _ _),
    Nat.le_trans hxhi (Nat.min_le_right _ _), hgrid, hbot, rfl⟩

/-- Main soundness & exactness theorem for `batchTable`: every cell in `[start, hi]`
is exact with respect to `optForest`. -/
theorem batchTable_exact {w : Nat → Nat} {k a b A B D P e start hi : Nat}
    {steps : List ChainStep} {S : MemSummary} {bottom : MemTable}
    (hv : ValidSteps w P A B a b steps) (hD : D = stepsLoss steps)
    (hS : ValidSummary w k steps e S.get)
    (hw : Window w k a b A B D P e start hi bottom.get) :
    ∀ l m r, l < k → r < k → start ≤ m → m ≤ hi →
      Cell w k a b l m r ((batchTable k e D (b - a) (B - A) start hi S bottom).get l m r) := by
  have hk := hw.arity
  have hhpos : 0 < k - 1 := by omega
  have hmod : 0 < k ^ e * (k - 1) := Nat.mul_pos (pow_pos_of_ge3 hk e) hhpos
  intro l m r hl hr hsm hmhi
  unfold batchTable
  rw [MemTable.get_build]
  by_cases hle_min : m ≤ min hi (b - a)
  · rw [ite_eq_left ⟨hl, hr, hle_min⟩]
    have hidx_lt : l * k + r < k * k := by
      have := Nat.mul_le_mul_right k (show l + 1 ≤ k by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hrow_eq :
        ((Array.ofFn (n := k * k) fun idx =>
            let l' := idx.val / k
            let r' := idx.val % k
            let mRes := (b - a + 2 * (k - 1) - (l' + r')) % (k - 1)
            let first := start + (mRes + (k - 1) - start % (k - 1)) % (k - 1)
            sweepHull (k - 1) first (min hi (b - a))
              (batchHull k e D (b - a) (B - A) start hi S bottom l' r'))[l * k + r]?.getD #[]) =
          sweepHull (k - 1)
            (start + ((b - a + 2 * (k - 1) - (l + r)) % (k - 1) + (k - 1) - start % (k - 1)) % (k - 1))
            (min hi (b - a))
            (batchHull k e D (b - a) (B - A) start hi S bottom l r) := by
      rw [Array.getElem?_ofFn, dite_eq_left hidx_lt]
      dsimp only [Option.getD]
      rw [show (l * k + r) / k = l by rw [Nat.mul_comm l k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero],
          show (l * k + r) % k = r by rw [Nat.mul_comm l k, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]]
    rw [hrow_eq]
    by_cases hcond : l < k ∧ r < k ∧ start ≤ m ∧ m ≤ hi ∧ 0 < l + m + r ∧ l + m + r ≤ b - a ∧
        (l + m + r) % (k - 1) = (b - a) % (k - 1)
    · rw [ite_eq_left hcond]
      have hf : HasForest w k a b l m r :=
        realize hk hcond.2.2.2.2.1 hcond.2.2.2.2.2.1 hcond.2.2.2.2.2.2.symm
      have hm_mod_top : m % (k - 1) = (b - a + 2 * (k - 1) - (l + r)) % (k - 1) := by
        have h1 : (b - a + 2 * (k - 1) - (l + r)) % (k - 1) =
            (l + m + r + 2 * (k - 1) - (l + r)) % (k - 1) := by
          have hba : (l + m + r) % (k - 1) = (b - a) % (k - 1) := hcond.2.2.2.2.2.2
          have e1 : b - a + 2 * (k - 1) - (l + r) + (l + r) = b - a + 2 * (k - 1) := by omega
          have e2 : l + m + r + 2 * (k - 1) - (l + r) = m + 2 * (k - 1) := by omega
          rw [e2]
          have h3 : (b - a + 2 * (k - 1) - (l + r) + (l + r)) % (k - 1) =
              (m + 2 * (k - 1) + (l + r)) % (k - 1) := by
            rw [e1, show m + 2 * (k - 1) + (l + r) = (l + m + r) + 2 * (k - 1) by omega,
                Nat.add_mod, Nat.add_mod (l + m + r), hba]
          rw [Nat.add_mod, Nat.add_mod (m + 2 * (k - 1))] at h3
          have hlt1 := Nat.mod_lt (b - a + 2 * (k - 1) - (l + r)) hhpos
          have hlt2 := Nat.mod_lt (m + 2 * (k - 1)) hhpos
          have hlt3 := Nat.mod_lt (l + r) hhpos
          have hsub : ∀ x' y' n : Nat, x' < n → y' < n → n ≤ x' + y' → (x' + y') % n = x' + y' - n := by
            intro x' y' n hx' hy' hle
            rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
          by_cases hc1 : (b - a + 2 * (k - 1) - (l + r)) % (k - 1) + (l + r) % (k - 1) < k - 1
          · by_cases hc2 : (m + 2 * (k - 1)) % (k - 1) + (l + r) % (k - 1) < k - 1
            · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h3; omega
            · rw [Nat.mod_eq_of_lt hc1, hsub _ _ _ hlt2 hlt3 (by omega)] at h3; omega
          · by_cases hc2 : (m + 2 * (k - 1)) % (k - 1) + (l + r) % (k - 1) < k - 1
            · rw [hsub _ _ _ hlt1 hlt3 (by omega), Nat.mod_eq_of_lt hc2] at h3; omega
            · rw [hsub _ _ _ hlt1 hlt3 (by omega), hsub _ _ _ hlt2 hlt3 (by omega)] at h3; omega
        rw [h1, show l + m + r + 2 * (k - 1) - (l + r) = m + 2 * (k - 1) by omega,
            Nat.add_mul_mod_self_right]
      have hSweepEq :
          ((sweepHull (k - 1)
              (start + ((b - a + 2 * (k - 1) - (l + r)) % (k - 1) + (k - 1) - start % (k - 1)) % (k - 1))
              (min hi (b - a))
              (batchHull k e D (b - a) (B - A) start hi S bottom l r))[m]?).join =
            interpHull (m : Int) (batchHull k e D (b - a) (B - A) start hi S bottom l r) := by
        have hinc : StrictlyInc (batchHull k e D (b - a) (B - A) start hi S bottom l r) :=
          hullChain_strictInc (bucketLowerHull_chain _ _)
        rw [sweepHull_get hhpos hinc m hle_min]
        have hfl := first_le_and_sub_mod hhpos (Nat.mod_lt _ hhpos) hsm hm_mod_top
        rw [ite_eq_left hfl]
      rw [hSweepEq]
      have hInterp : interpHull (m : Int) (batchHull k e D (b - a) (B - A) start hi S bottom l r) =
          some (optForest w k a b l m r) := by
        let mRes := (b - a + 2 * (k - 1) - (l + r)) % (k - 1)
        let cap := min hi (B - A)
        let rawPts :=
          (List.range k).flatMap fun u =>
            (List.range k).flatMap fun v =>
              (List.range (e + 1)).flatMap fun j =>
                let Q := k ^ j
                let step := Q * (k - 1)
                (List.range (k ^ e * (k - 1))).flatMap fun rem =>
                  let A' := S.get l r u v j rem
                  if A'.isEmpty then []
                  else
                    let res := modNat (((Q * mRes : Nat) : Int) + (rem : Int)) step
                    let B' := bucketLowerHull step (sampleTable bottom.get u v (Q * (start - D)) cap step res)
                    (minkGo 1 (negRev A') B').map (divQ Q)
        -- 1. Soundness and congruence of every point in `rawPts`
        have hRawSound : ∀ p ∈ rawPts,
            ∃ y : Nat, p.1 = (y : Int) ∧ y % (k - 1) = mRes ∧
              Point w k a b A B D e start hi l r bottom.get y p.2 := by
          intro p hp'
          simp only [rawPts, List.mem_flatMap, List.mem_range] at hp'
          obtain ⟨u, hu, v, hv', j, hj, rem, hrem, hIn⟩ := hp'
          split at hIn
          · simp at hIn
          · simp only [List.mem_map] at hIn
            obtain ⟨z, hz, rfl⟩ := hIn
            have hsub := minkGo_subset 1 _ _ hz
            simp only [cartSum, List.mem_flatMap, List.mem_map] at hsub
            obtain ⟨pa, hpa, pb, hpb, rfl⟩ := hsub
            unfold negRev at hpa
            rw [List.mem_reverse, List.mem_map] at hpa
            obtain ⟨pa₀, hpa₀, rfl⟩ := hpa
            obtain ⟨hrt, hmodOff⟩ := hS.sound l r u v j rem pa₀ hl hr hu hv' (by omega) hrem hpa₀
            have hstep : 0 < k ^ j * (k - 1) := Nat.mul_pos (pow_pos_of_ge3 hk j) hhpos
            have hresLt := modNat_lt (((k ^ j * mRes : Nat) : Int) + (rem : Int)) hstep
            have hB_cong0 : ∀ p' ∈ sampleTable bottom.get u v (k ^ j * (start - D)) cap (k ^ j * (k - 1))
                (modNat (((k ^ j * mRes : Nat) : Int) + (rem : Int)) (k ^ j * (k - 1))),
                ∀ q' ∈ sampleTable bottom.get u v (k ^ j * (start - D)) cap (k ^ j * (k - 1))
                (modNat (((k ^ j * mRes : Nat) : Int) + (rem : Int)) (k ^ j * (k - 1))),
                (p'.1 - q'.1) % ((k ^ j * (k - 1) : Nat) : Int) = 0 :=
              cong_of_emod_eq fun p' hp' => by
                obtain ⟨x₀, _, rfl, _, _, hxmod₀, _⟩ := (mem_sampleTable_iff hstep hresLt).mp hp'
                rw [← Int.natCast_emod, hxmod₀]
            have hpb' := bucketLowerHull_subset hB_cong0 hpb
            obtain ⟨x, c₂, hpbEq, hxlo, hxhi, hxmod, hbot⟩ :=
              (mem_sampleTable_iff hstep hresLt).mp hpb'
            subst hpbEq
            have hpt := batch_div_and_point hk hv hD hw.margin hu hv' (by omega)
              hrt hmodOff hxlo hxhi hxmod hbot
            obtain ⟨_, y, hy, hymod, hPoint⟩ := hpt
            refine ⟨y, ?_, hymod, hPoint⟩
            dsimp only [divQ]
            rw [show 1 * -pa₀.1 + (x : Int) = (x : Int) - pa₀.1 by omega]
            exact hy
        have hRawCong : ∀ p ∈ rawPts, ∀ q ∈ rawPts, (p.1 - q.1) % ((k - 1 : Nat) : Int) = 0 :=
          cong_of_emod_eq (r := (mRes : Int)) fun p hp => by
            obtain ⟨y, hy, hymod, _⟩ := hRawSound p hp
            rw [hy, ← Int.natCast_emod, hymod]
        have hSound : ∀ p ∈ batchHull k e D (b - a) (B - A) start hi S bottom l r,
            ∃ y : Nat, p.1 = (y : Int) ∧ Point w k a b A B D e start hi l r bottom.get y p.2 := by
          intro p hp
          obtain ⟨y, hy, _, hPoint⟩ := hRawSound p (bucketLowerHull_subset hRawCong hp)
          exact ⟨y, hy, hPoint⟩
        -- 2. Tightness: `(m, optForest)` is dominated by `batchHull`!
        have hs' := hw.margin
        obtain ⟨E,hbudget,hfit⟩ := hw.budget
        have hp_lt := Nat.lt_of_lt_of_le hbudget
          (Nat.mul_le_mul_left (k ^ E) (Nat.sub_le_sub_right hsm D))
        obtain ⟨u, v, Q, off, c₁, x, hrt, hu, hv', hQle, hx_cap, hgrid, hbot_hf, hopt_eq⟩ :=
          chainRoute_exists hk hv hl hr (by omega) (by rw [← hD]; exact hp_lt) hf
        obtain ⟨j, rfl⟩ := hrt.is_pow
        have hx_size : x ≤ B - A := by have := (root_bounds (by omega) hbot_hf).1; omega
        have hsp_sz := hv.toSpine.size
        have hcap_le := hw.capacity
        unfold KaryAlphabetic.V6.cap at hcap_le
        have hx_hi : x ≤ hi := by omega
        have hroute : Route w k A B a b D l r u v (k ^ j) off c₁ := hD ▸ hrt.toRoute hv
        have hx_lo : k ^ j * (start - D) ≤ x := by
          have hbound := (hroute.bounds hk).2.1
          have hmul := Nat.mul_le_mul_left (k ^ j) hsm
          rw [Nat.mul_sub]
          omega
        have hj : j ≤ e := (pow_le_iff_le hk).mp
          (hfit.trim hk hQle (Nat.le_trans hx_lo (by omega)))
        have hbot_eq : bottom.get u x v = some (optForest w k A B u x v) :=
          (hw.terminal u x v hu hv' hx_hi hx_size _).mpr ⟨hbot_hf, rfl⟩
        let rem := modNat off (k ^ e * (k - 1))
        have hrem : rem < k ^ e * (k - 1) := modNat_lt off hmod
        let step := k ^ j * (k - 1)
        have hstep : 0 < step := Nat.mul_pos (pow_pos_of_ge3 hk j) hhpos
        let res := modNat (((k ^ j * mRes : Nat) : Int) + (rem : Int)) step
        have hresLt : res < step := modNat_lt _ hstep
        have hm_mod : m % (k - 1) = mRes := by
          have h1 : (b - a + 2 * (k - 1) - (l + r)) % (k - 1) =
              (l + m + r + 2 * (k - 1) - (l + r)) % (k - 1) := by
            have hba : (l + m + r) % (k - 1) = (b - a) % (k - 1) := hcond.2.2.2.2.2.2
            have e1 : b - a + 2 * (k - 1) - (l + r) + (l + r) = b - a + 2 * (k - 1) := by omega
            have e2 : l + m + r + 2 * (k - 1) - (l + r) = m + 2 * (k - 1) := by omega
            rw [e2]
            have h3 : (b - a + 2 * (k - 1) - (l + r) + (l + r)) % (k - 1) =
                (m + 2 * (k - 1) + (l + r)) % (k - 1) := by
              rw [e1, show m + 2 * (k - 1) + (l + r) = (l + m + r) + 2 * (k - 1) by omega,
                  Nat.add_mod, Nat.add_mod (l + m + r), hba]
            rw [Nat.add_mod, Nat.add_mod (m + 2 * (k - 1))] at h3
            have hlt1 := Nat.mod_lt (b - a + 2 * (k - 1) - (l + r)) hhpos
            have hlt2 := Nat.mod_lt (m + 2 * (k - 1)) hhpos
            have hlt3 := Nat.mod_lt (l + r) hhpos
            have hsub : ∀ x' y' n : Nat, x' < n → y' < n → n ≤ x' + y' → (x' + y') % n = x' + y' - n := by
              intro x' y' n hx' hy' hle
              rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
            by_cases hc1 : (b - a + 2 * (k - 1) - (l + r)) % (k - 1) + (l + r) % (k - 1) < k - 1
            · by_cases hc2 : (m + 2 * (k - 1)) % (k - 1) + (l + r) % (k - 1) < k - 1
              · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h3; omega
              · rw [Nat.mod_eq_of_lt hc1, hsub _ _ _ hlt2 hlt3 (by omega)] at h3; omega
            · by_cases hc2 : (m + 2 * (k - 1)) % (k - 1) + (l + r) % (k - 1) < k - 1
              · rw [hsub _ _ _ hlt1 hlt3 (by omega), Nat.mod_eq_of_lt hc2] at h3; omega
              · rw [hsub _ _ _ hlt1 hlt3 (by omega), hsub _ _ _ hlt2 hlt3 (by omega)] at h3; omega
          dsimp only [mRes]
          rw [h1, show l + m + r + 2 * (k - 1) - (l + r) = m + 2 * (k - 1) by omega,
              Nat.add_mul_mod_self_right]
        have hx_mod : x % step = res := by
          have hdvdStep : ((step : Nat) : Int) ∣ ((k ^ e * (k - 1) : Nat) : Int) := by
            refine ⟨((k ^ (e - j) : Nat) : Int), ?_⟩
            rw [← Int.natCast_mul]; congr 1
            dsimp only [step]
            have hpow : k ^ e = k ^ j * k ^ (e - j) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hj]
            rw [hpow]; ac_rfl
          have hoff_step : off % (step : Int) = (rem : Int) % (step : Int) := by
            rw [modNat_eq_emod off hmod]
            exact (Int.emod_emod_of_dvd off hdvdStep).symm
          have hqm_step : ((k ^ j * m : Nat) : Int) % (step : Int) =
              ((k ^ j * mRes : Nat) : Int) % (step : Int) := by
            rw [← Int.natCast_emod, ← Int.natCast_emod]
            congr 1
            dsimp only [step]
            rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hm_mod,
                Nat.mod_eq_of_lt (Nat.mod_lt _ hhpos)]
          have hcast : ((x % step : Nat) : Int) = (res : Int) := by
            rw [Int.natCast_emod, ← hgrid, Int.add_emod, hqm_step, hoff_step, ← Int.add_emod,
                ← modNat_eq_emod _ hstep]
          omega
        have hDA := hS.complete l r u v j off c₁ hl hr hu hv' hj hrt
        have hA_nonempty : (S.get l r u v j rem).isEmpty = false := by
          obtain ⟨q, hq, _⟩ := hDA 0 1 (by omega) (off, c₁) (by simp)
          cases hEq : S.get l r u v j rem with
          | nil => rw [hEq] at hq; cases hq
          | cons _ _ => rfl
        have hB_cong : ∀ p ∈ sampleTable bottom.get u v (k ^ j * (start - D)) cap step res,
            ∀ q ∈ sampleTable bottom.get u v (k ^ j * (start - D)) cap step res,
            (p.1 - q.1) % (step : Int) = 0 :=
          cong_of_emod_eq (r := (res : Int)) fun p hp => by
            obtain ⟨x₀, _, rfl, _, _, hxmod₀, _⟩ := (mem_sampleTable_iff hstep hresLt).mp hp
            rw [← Int.natCast_emod, hxmod₀]
        have hB_mem : ((x : Int), optForest w k A B u x v) ∈
            sampleTable bottom.get u v (k ^ j * (start - D)) cap step res :=
          (mem_sampleTable_iff hstep hresLt).mpr
            ⟨x, optForest w k A B u x v, rfl, hx_lo, Nat.le_min.mpr ⟨hx_hi, hx_size⟩, hx_mod, hbot_eq⟩
        have hDB : Dominates (bucketLowerHull step (sampleTable bottom.get u v (k ^ j * (start - D)) cap step res))
            [((x : Int), optForest w k A B u x v)] :=
          (bucketLowerHull_dominates hB_cong).trans (Dominates.of_subset fun p hp => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rw [hp]; exact hB_mem)
        have hMink := minkGo_compose_dominates (factor := 1) (by omega)
          (negRev_hullChain (hS.chain l r u v j rem hl hr hu hv' hj hrem))
          (bucketLowerHull_chain _ _) (negRev_dominates hDA) hDB
        have hdivM : ∀ p ∈ minkGo 1 (negRev (S.get l r u v j rem))
            (bucketLowerHull step (sampleTable bottom.get u v (k ^ j * (start - D)) cap step res)),
            p.1 % ((k ^ j : Nat) : Int) = 0 := by
          intro p hp
          have hsub := minkGo_subset 1 _ _ hp
          simp only [cartSum, List.mem_flatMap, List.mem_map] at hsub
          obtain ⟨pa, hpa, pb, hpb, rfl⟩ := hsub
          unfold negRev at hpa
          rw [List.mem_reverse, List.mem_map] at hpa
          obtain ⟨pa₀, hpa₀, rfl⟩ := hpa
          obtain ⟨hrt₀, hmodOff₀⟩ := hS.sound l r u v j rem pa₀ hl hr hu hv' hj hrem hpa₀
          obtain ⟨x₀, c₂₀, hpbEq, hxlo₀, hxhi₀, hxmod₀, hbot₀⟩ :=
            (mem_sampleTable_iff hstep hresLt).mp (bucketLowerHull_subset hB_cong hpb)
          subst hpbEq
          have hpt := batch_div_and_point hk hv hD hw.margin hu hv' hj
            hrt₀ hmodOff₀ hxlo₀ hxhi₀ hxmod₀ hbot₀
          have h1 := hpt.1
          dsimp only
          rwa [show (1 : Int) * -pa₀.1 + (x₀ : Int) = (x₀ : Int) - pa₀.1 by omega]
        have hdivP : ∀ p ∈ cartSum 1 ([(off, c₁)].map (fun q => (-q.1, q.2)))
            [((x : Int), optForest w k A B u x v)],
            p.1 % ((k ^ j : Nat) : Int) = 0 := by
          intro p hp
          simp only [cartSum, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
          subst hp
          dsimp only
          rw [show 1 * -off + (x : Int) = ((k ^ j * m : Nat) : Int) by omega,
              Int.natCast_mul, Int.mul_emod_right]
        have hDomDiv := dominates_divQ (pow_pos_of_ge3 hk j) hMink hdivM hdivP
        have hTargetIn : ((m : Int), optForest w k a b l m r) ∈
            (cartSum 1 ([(off, c₁)].map (fun q => (-q.1, q.2)))
              [((x : Int), optForest w k A B u x v)]).map (divQ (k ^ j)) := by
          simp only [cartSum, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_cons, List.not_mem_nil, or_false, divQ]
          refine Prod.ext ?_ hopt_eq
          dsimp only
          rw [show 1 * -off + (x : Int) = ((k ^ j : Nat) : Int) * (m : Int) by
                rw [← Int.natCast_mul]; omega,
              Int.mul_ediv_cancel_left _ (by have := pow_pos_of_ge3 hk j; omega)]
        have hDomOne : Dominates (batchHull k e D (b - a) (B - A) start hi S bottom l r)
            [((m : Int), optForest w k a b l m r)] := by
          apply (bucketLowerHull_dominates hRawCong).trans
          intro A' B' hB' z hz
          obtain ⟨q, hq, hle⟩ := hDomDiv A' B' hB' z (by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rw [hz]; exact hTargetIn)
          refine ⟨q, ?_, hle⟩
          simp only [rawPts, List.mem_flatMap, List.mem_range]
          refine ⟨u, hu, v, hv', j, by omega, rem, hrem, ?_⟩
          rw [hA_nonempty]
          exact hq
        exact interpHull_exact hw hl hr hf (bucketLowerHull_chain _ _) hDomOne hSound (by simp)
      intro c
      rw [hInterp]
      simp [hf, eq_comm]
    · rw [ite_eq_right hcond]
      apply impossible
      intro hf
      have hb := root_bounds (by omega) hf
      have hmd := mod_of_forest hk hf
      have hpos : 0 < l + m + r := by
        by_cases hz : l + m + r = 0
        · have hle := hb.2 hz
          have hba := hw.chain.size
          have hm0 : m = 0 := by omega
          have hstart := hw.margin
          omega
        · omega
      exact hcond ⟨hl, hr, hsm, hmhi, hpos, hb.1, hmd.symm⟩
  · rw [ite_eq_right (by omega : ¬ (l < k ∧ r < k ∧ m ≤ min hi (b - a)))]
    apply impossible
    intro hf
    have := (root_bounds (by omega) hf).1
    omega

end KaryAlphabetic.V6
