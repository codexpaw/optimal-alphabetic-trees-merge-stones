/-!
# Step-(k-1) Discrete Convexity of Bounded Forests (Section 4, Arbitrary k ≥ 3)

Formalizes the crossing-recombination proof of step-`h` (`h = k - 1`) discrete convexity
for bounded forests `(l, m, r)`:

  `2 * F(l, m, r) ≤ F(l, m - h, r) + F(l, m + h, r)`

Given:
  - Any interval cost function `C : Nat → Nat → Nat` satisfying the congruence-class
    quadrangle inequality on valid tree intervals:
      `a ≤ b < c ≤ d → a % h = b % h → c % h = d % h → (c - b) % h = 1 % h → C a c + C b d ≤ C a d + C b c`
  - Any monotone nondecreasing prefix-weight function `H : Nat → Nat` (`a ≤ b → H a ≤ H b`)
  - Optimal boundary path `P` of length `L` (for `m - h` middle roots, `L = l + (m - h) + r`)
    and `Q` of length `L + 2*h` (for `m + h` middle roots), where every edge `(x, y)` has
    `x < y` and `y % h = (x + 1) % h` (so `P i % h = i % h = Q (i + h) % h`!).

We prove:
  1. **Discrete Crossing Lemma**: On any subinterval `[a, b]` where `P a ≤ Q (a + h)` and
     `P b ≥ Q (b + h)`, there exists `t ∈ [a, b)` with `P t ≤ Q (t + h)` and
     `Q (t + h + 1) ≤ P (t + 1)` (or an exact coincidence `P t = Q (t + h)`).
  2. **Three-Case Boundary Selection**: Picking the crossing in `[0, l)` if `P l > Q (l + h)`,
     in `[L - r, L)` if `P (L - r) < Q (L - r + h)`, and in `[l, L - r)` otherwise produces
     two valid `(L + h)`-edge bounded forests `P'`, `Q'` whose combined base + boundary cost
     is `≤` the combined cost of `P` and `Q`!
-/

namespace KaryAlphabetic

/-- Sum of `f i` for `i ∈ [a, a + len)`. -/
def rangeSum (f : Nat → Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | a, len + 1 => f a + rangeSum f (a + 1) len

theorem rangeSum_add (f : Nat → Nat) (a len1 len2 : Nat) :
    rangeSum f a (len1 + len2) = rangeSum f a len1 + rangeSum f (a + len1) len2 := by
  induction len1 generalizing a with
  | zero => simp [rangeSum]
  | succ len1 ih =>
    have h1 : (len1 + 1) + len2 = (len1 + len2) + 1 := by omega
    rw [h1]
    simp only [rangeSum]
    rw [ih (a + 1)]
    have h2 : a + 1 + len1 = a + (len1 + 1) := by omega
    rw [h2, Nat.add_assoc]

theorem rangeSum_congr {f g : Nat → Nat} (a len : Nat)
    (h : ∀ i, a ≤ i → i < a + len → f i = g i) :
    rangeSum f a len = rangeSum g a len := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih =>
    simp only [rangeSum]
    rw [h a (Nat.le_refl _) (by omega)]
    rw [ih (a + 1) (fun i hi1 hi2 => h i (by omega) (by omega))]

theorem rangeSum_shift (f : Nat → Nat) (a d len : Nat) :
    rangeSum (fun i => f (i + d)) a len = rangeSum f (a + d) len := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih =>
    simp only [rangeSum]
    rw [ih (a + 1)]
    have : a + 1 + d = a + d + 1 := by omega
    rw [this]

/-- Base edge cost of a path `P : Nat → Nat` of `L` edges: `∑_{i=0}^{L-1} C(P i, P (i+1))`. -/
def pathBaseCost (C : Nat → Nat → Nat) (P : Nat → Nat) (L : Nat) : Nat :=
  rangeSum (fun i => C (P i) (P (i + 1))) 0 L

/-- Total bounded-forest cost: base edge cost + left boundary `H(P l)` + right boundary `H(N) - H(P (L - r))`. -/
def pathTotalCost (C : Nat → Nat → Nat) (H : Nat → Nat) (N : Nat) (P : Nat → Nat) (l L r : Nat) : Nat :=
  pathBaseCost C P L + H (P l) + (H N - H (P (L - r)))

/-- **Theorem 4 (Discrete Intermediate Crossing Lemma)**:
    If `a ≤ b`, `P a ≤ Q (a + h)`, and `Q (b + h) ≤ P b`, then either
    there is an exact coincidence `t ∈ [a, b]` with `P t = Q (t + h)`, OR
    there is a strict crossing `t ∈ [a, b)` with `P t < Q (t + h)` and `Q (t + h + 1) < P (t + 1)`
    (in fact both unify cleanly as `t ∈ [a, b)` with `P t ≤ Q (t + h)` and `Q (t + h + 1) ≤ P (t + 1)`
    whenever `a < b`!). -/
theorem exists_crossing (P Q : Nat → Nat) (h a b : Nat)
    (hlt : a < b)
    (hlo : P a ≤ Q (a + h))
    (hhi : Q (b + h) ≤ P b) :
    ∃ t, a ≤ t ∧ t < b ∧ P t ≤ Q (t + h) ∧ Q (t + h + 1) ≤ P (t + 1) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [show b + 1 + h = b + h + 1 by omega] at hhi
    by_cases hEq : a = b
    · subst hEq
      exact ⟨a, Nat.le_refl _, by omega, hlo, hhi⟩
    · have hab : a < b := by omega
      by_cases hmid : Q (b + h) ≤ P b
      · obtain ⟨t, ht1, ht2, hc1, hc2⟩ := ih hab hmid
        exact ⟨t, ht1, by omega, hc1, hc2⟩
      · exact ⟨b, by omega, by omega, by omega, hhi⟩

/-- Recombined path `P'` (length `L + h`): takes `P` on `0..t`, then `Q` shifted by `+h` on `t+1..L+h`. -/
def recombineP (P Q : Nat → Nat) (h t : Nat) (i : Nat) : Nat :=
  if i ≤ t then P i else Q (i + h)

/-- Recombined path `Q'` (length `L + h`): takes `Q` on `0..t+h`, then `P` shifted by `-h` on `t+h+1..L+h`. -/
def recombineQ (P Q : Nat → Nat) (h t : Nat) (i : Nat) : Nat :=
  if i ≤ t + h then Q i else P (i - h)

theorem mod_cancel_left {h r x y : Nat} (_hh : h ≥ 1) (hr : r < h) (hx : x < h) (hy : y < h)
    (heq : (r + x) % h = (r + y) % h) : x = y := by
  by_cases h1 : r + x < h
  · rw [Nat.mod_eq_of_lt h1] at heq
    by_cases h2 : r + y < h
    · rw [Nat.mod_eq_of_lt h2] at heq; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq
    by_cases h2 : r + y < h
    · rw [Nat.mod_eq_of_lt h2] at heq; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega

theorem sub_mod_eq_one_mod {h b c t : Nat} (hh : h ≥ 1) (hbc : b < c)
    (hb : b % h = t % h) (hc : c % h = (t + 1) % h) :
    (c - b) % h = 1 % h := by
  have h1 : (b + (c - b)) % h = (b + 1) % h := by
    rw [show b + (c - b) = c by omega, hc]
    rw [Nat.add_mod, ← hb, ← Nat.add_mod]
  have h2 : (b % h + (c - b) % h) % h = (b % h + 1 % h) % h := by
    rw [← Nat.add_mod, h1, Nat.add_mod]
  exact mod_cancel_left hh (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h2

/-- Exact base-cost crossing inequality for `recombineP` and `recombineQ` at any crossing `t < L`:
    handles BOTH the coincidence case (`P t = Q (t+h)` or `Q (t+h+1) = P (t+1)`) AND the
    proper crossing case (`P t ≤ Q (t+h) < Q (t+h+1) ≤ P (t+1)`) via congruence-class QI! -/
theorem recombine_baseCost_le
    (C : Nat → Nat → Nat) (h : Nat)
    (hQI : ∀ a b c d, a ≤ b → b < c → c ≤ d →
      a % h = b % h → c % h = d % h → (c - b) % h = 1 % h → C a c + C b d ≤ C a d + C b c)
    (P Q : Nat → Nat) (L t : Nat) (ht : t < L)
    (hQ_inc : Q (t + h) < Q (t + h + 1))
    (hc1 : P t ≤ Q (t + h))
    (hc2 : Q (t + h + 1) ≤ P (t + 1))
    (hmod1 : P t % h = Q (t + h) % h)
    (hmod2 : Q (t + h + 1) % h = P (t + 1) % h)
    (hmod_edge : (Q (t + h + 1) - Q (t + h)) % h = 1 % h) :
    pathBaseCost C (recombineP P Q h t) (L + h) + pathBaseCost C (recombineQ P Q h t) (L + h)
      ≤ pathBaseCost C P L + pathBaseCost C Q (L + 2 * h) := by
  let P' := recombineP P Q h t
  let Q' := recombineQ P Q h t
  -- Split P (length L = t + 1 + (L - t - 1))
  have hL : L = t + (1 + (L - t - 1)) := by omega
  have hP : pathBaseCost C P L =
      rangeSum (fun i => C (P i) (P (i + 1))) 0 t
      + C (P t) (P (t + 1))
      + rangeSum (fun i => C (P i) (P (i + 1))) (t + 1) (L - t - 1) := by
    unfold pathBaseCost
    conv => lhs; rw [hL]
    rw [rangeSum_add, rangeSum_add]
    simp only [Nat.zero_add, rangeSum, Nat.add_zero, Nat.add_assoc]
  -- Split Q (length L + 2h = (t + h) + 1 + (L - t - 1 + h))
  have hQlen : L + 2 * h = (t + h) + (1 + (L - t - 1 + h)) := by omega
  have hQ : pathBaseCost C Q (L + 2 * h) =
      rangeSum (fun i => C (Q i) (Q (i + 1))) 0 (t + h)
      + C (Q (t + h)) (Q (t + h + 1))
      + rangeSum (fun i => C (Q i) (Q (i + 1))) (t + h + 1) (L - t - 1 + h) := by
    unfold pathBaseCost
    conv => lhs; rw [hQlen]
    rw [rangeSum_add _ 0 (t + h), Nat.zero_add, rangeSum_add _ (t + h) 1]
    simp only [rangeSum, Nat.add_zero]
    rw [← Nat.add_assoc]
  -- Split P' (length L + h = t + 1 + (L - t - 1 + h))
  have hP'len : L + h = t + (1 + (L - t - 1 + h)) := by omega
  have hP' : pathBaseCost C P' (L + h) =
      rangeSum (fun i => C (P i) (P (i + 1))) 0 t
      + C (P t) (Q (t + h + 1))
      + rangeSum (fun i => C (Q i) (Q (i + 1))) (t + h + 1) (L - t - 1 + h) := by
    unfold pathBaseCost
    conv => lhs; rw [hP'len]
    rw [rangeSum_add, rangeSum_add]
    simp only [Nat.zero_add, rangeSum, Nat.add_zero]
    rw [← Nat.add_assoc]
    have h1 : rangeSum (fun i => C (P' i) (P' (i + 1))) 0 t =
              rangeSum (fun i => C (P i) (P (i + 1))) 0 t := by
      apply rangeSum_congr
      intro i _ hi2
      simp only [P', recombineP]
      have hle1 : i ≤ t := by omega
      have hle2 : i + 1 ≤ t := by omega
      simp [hle1, hle2]
    have h2 : C (P' t) (P' (t + 1)) = C (P t) (Q (t + h + 1)) := by
      simp only [P', recombineP, Nat.le_refl, ↓reduceIte]
      have hgt : ¬ (t + 1 ≤ t) := by omega
      simp [hgt, show t + 1 + h = t + h + 1 by omega]
    have h3 : rangeSum (fun i => C (P' i) (P' (i + 1))) (t + 1) (L - t - 1 + h) =
              rangeSum (fun i => C (Q i) (Q (i + 1))) (t + h + 1) (L - t - 1 + h) := by
      have hc : rangeSum (fun i => C (P' i) (P' (i + 1))) (t + 1) (L - t - 1 + h) =
                rangeSum (fun i => C (Q (i + h)) (Q (i + h + 1))) (t + 1) (L - t - 1 + h) := by
        apply rangeSum_congr
        intro i hi1 _
        simp only [P', recombineP]
        have hgt1 : ¬ (i ≤ t) := by omega
        have hgt2 : ¬ (i + 1 ≤ t) := by omega
        simp [hgt1, hgt2, show i + 1 + h = i + h + 1 by omega]
      rw [hc, rangeSum_shift (fun j => C (Q j) (Q (j + 1))) (t + 1) h (L - t - 1 + h)]
      rw [show t + 1 + h = t + h + 1 by omega]
    rw [h1, h2, h3]
  -- Split Q' (length L + h = (t + h) + 1 + (L - t - 1))
  have hQ'len : L + h = (t + h) + (1 + (L - t - 1)) := by omega
  have hQ' : pathBaseCost C Q' (L + h) =
      rangeSum (fun i => C (Q i) (Q (i + 1))) 0 (t + h)
      + C (Q (t + h)) (P (t + 1))
      + rangeSum (fun i => C (P i) (P (i + 1))) (t + 1) (L - t - 1) := by
    unfold pathBaseCost
    conv => lhs; rw [hQ'len]
    rw [rangeSum_add _ 0 (t + h), Nat.zero_add, rangeSum_add _ (t + h) 1]
    simp only [rangeSum, Nat.add_zero]
    rw [← Nat.add_assoc]
    have h1 : rangeSum (fun i => C (Q' i) (Q' (i + 1))) 0 (t + h) =
              rangeSum (fun i => C (Q i) (Q (i + 1))) 0 (t + h) := by
      apply rangeSum_congr
      intro i _ hi2
      simp only [Q', recombineQ]
      have hle1 : i ≤ t + h := by omega
      have hle2 : i + 1 ≤ t + h := by omega
      simp [hle1, hle2]
    have h2 : C (Q' (t + h)) (Q' (t + h + 1)) = C (Q (t + h)) (P (t + 1)) := by
      simp only [Q', recombineQ, Nat.le_refl, ↓reduceIte]
      have hgt : ¬ (t + h + 1 ≤ t + h) := by omega
      simp [hgt, show t + h + 1 - h = t + 1 by omega]
    have h3 : rangeSum (fun i => C (Q' i) (Q' (i + 1))) (t + h + 1) (L - t - 1) =
              rangeSum (fun i => C (P i) (P (i + 1))) (t + 1) (L - t - 1) := by
      have hc : rangeSum (fun i => C (Q' i) (Q' (i + 1))) (t + h + 1) (L - t - 1) =
                rangeSum (fun i => C (P (i - h)) (P (i - h + 1))) (t + h + 1) (L - t - 1) := by
        apply rangeSum_congr
        intro i hi1 _
        simp only [Q', recombineQ]
        have hgt1 : ¬ (i ≤ t + h) := by omega
        have hgt2 : ¬ (i + 1 ≤ t + h) := by omega
        simp [hgt1, hgt2, show i + 1 - h = i - h + 1 by omega]
      rw [hc]
      have hsh := rangeSum_shift (fun j => C (P (j - h)) (P (j - h + 1))) (t + 1) h (L - t - 1)
      rw [show t + 1 + h = t + h + 1 by omega] at hsh
      rw [← hsh]
      apply rangeSum_congr
      intro i _ _
      simp [show i + h - h = i by omega]
    rw [h1, h2, h3]
  -- Apply Quadrangle Inequality to the two crossed edges!
  have hcross := hQI (P t) (Q (t + h)) (Q (t + h + 1)) (P (t + 1)) hc1 hQ_inc hc2 hmod1 hmod2 hmod_edge
  rw [hP, hQ, hP', hQ']
  omega

/-- **Theorem 5 (Step-`h` Bounded-Forest Discrete Convexity Main Theorem, Arbitrary `k ≥ 3`)**.

Given any valid `(m - h)`-forest path `P` (length `L = l + (m - h) + r`) and `(m + h)`-forest
path `Q` (length `L + 2h`) on `[0, N]` with strictly increasing congruence-aligned vertices,
there exist two valid `(L + h)`-edge paths `P'`, `Q'` (starting at `0`, ending at `N`,
strictly increasing with all edges congruent to `1 mod h`) whose combined total bounded-forest
cost (base + left boundary + right boundary) is `≤` the combined cost of `P` and `Q`! -/
theorem bounded_forest_step_h_convex
    (C : Nat → Nat → Nat) (H : Nat → Nat) (h N l r L : Nat)
    (hh : h ≥ 2)
    (hl_le : l ≤ h) (hr_le : r ≤ h)
    (hlr : l + r ≤ L)
    (hQI : ∀ a b c d, a ≤ b → b < c → c ≤ d →
      a % h = b % h → c % h = d % h → (c - b) % h = 1 % h → C a c + C b d ≤ C a d + C b c)
    (hH_mono : ∀ a b, a ≤ b → H a ≤ H b)
    (P Q : Nat → Nat)
    (hP0 : P 0 = 0) (hPN : P L = N)
    (hQ0 : Q 0 = 0) (hQN : Q (L + 2 * h) = N)
    (hP_inc : ∀ i, i < L → P i < P (i + 1))
    (hQ_inc : ∀ i, i < L + 2 * h → Q i < Q (i + 1))
    (hP_mod : ∀ i, i ≤ L → P i % h = i % h)
    (hQ_mod : ∀ i, i ≤ L + 2 * h → Q i % h = i % h)
    (hP_le_N : ∀ i, i ≤ L → P i ≤ N)
    (hQ_le_N : ∀ i, i ≤ L + 2 * h → Q i ≤ N) :
    ∃ P' Q' : Nat → Nat,
      P' 0 = 0 ∧ P' (L + h) = N ∧
      Q' 0 = 0 ∧ Q' (L + h) = N ∧
      (∀ i, i < L + h → P' i < P' (i + 1)) ∧
      (∀ i, i < L + h → Q' i < Q' (i + 1)) ∧
      (∀ i, i ≤ L + h → P' i % h = i % h) ∧
      (∀ i, i ≤ L + h → Q' i % h = i % h) ∧
      pathTotalCost C H N P' l (L + h) r + pathTotalCost C H N Q' l (L + h) r
        ≤ pathTotalCost C H N P l L r + pathTotalCost C H N Q l (L + 2 * h) r := by
  -- Helper: strict monotonicity implies P 0 ≤ Q h and Q (L + h) ≤ P L
  have hQ_strict_mono : ∀ a b, a < b → b ≤ L + 2 * h → Q a < Q b := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases hEq : a = b
      · subst hEq; exact hQ_inc a (by omega)
      · exact Nat.lt_trans (ih (by omega) (by omega)) (hQ_inc b (by omega))
  have h0_le : P 0 ≤ Q (0 + h) := by
    rw [hP0]; exact Nat.zero_le _
  have hL_ge : Q (L + h) ≤ P L := by
    rw [hPN, ← hQN]
    exact Nat.le_of_lt (hQ_strict_mono (L + h) (L + 2 * h) (by omega) (Nat.le_refl _))
  -- Helper: given ANY valid crossing t < L, recombineP / recombineQ satisfy all structural invariants!
  have mk_valid : ∀ t, t < L → P t ≤ Q (t + h) → Q (t + h + 1) ≤ P (t + 1) →
      let P' := recombineP P Q h t
      let Q' := recombineQ P Q h t
      P' 0 = 0 ∧ P' (L + h) = N ∧
      Q' 0 = 0 ∧ Q' (L + h) = N ∧
      (∀ i, i < L + h → P' i < P' (i + 1)) ∧
      (∀ i, i < L + h → Q' i < Q' (i + 1)) ∧
      (∀ i, i ≤ L + h → P' i % h = i % h) ∧
      (∀ i, i ≤ L + h → Q' i % h = i % h) ∧
      pathBaseCost C P' (L + h) + pathBaseCost C Q' (L + h)
        ≤ pathBaseCost C P L + pathBaseCost C Q (L + 2 * h) := by
    intro t ht hc1 hc2 P' Q'
    have hm1 : P t % h = Q (t + h) % h := by
      rw [hP_mod t (by omega), hQ_mod (t + h) (by omega), Nat.add_mod_right]
    have hm2 : Q (t + h + 1) % h = P (t + 1) % h := by
      rw [hQ_mod (t + h + 1) (by omega), hP_mod (t + 1) (by omega)]
      rw [show t + h + 1 = (t + 1) + h by omega, Nat.add_mod_right]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [P', recombineP, hP0]
    · simp [P', recombineP, show ¬(L + h ≤ t) by omega, show L + h + h = L + 2 * h by omega, hQN]
    · simp [Q', recombineQ, hQ0]
    · simp [Q', recombineQ, show ¬(L + h ≤ t + h) by omega, show L + h - h = L by omega, hPN]
    · intro i hi
      simp only [P', recombineP]
      by_cases h1 : i + 1 ≤ t
      · simp [show i ≤ t by omega, h1]; exact hP_inc i (by omega)
      · by_cases h2 : i ≤ t
        · have hEq : i = t := by omega
          rw [hEq] at h1 ⊢
          simp [h1, show t + 1 + h = t + h + 1 by omega]
          exact Nat.lt_of_le_of_lt hc1 (hQ_inc (t + h) (by omega))
        · simp [h1, h2, show i + 1 + h = i + h + 1 by omega]
          exact hQ_inc (i + h) (by omega)
    · intro i hi
      simp only [Q', recombineQ]
      by_cases h1 : i + 1 ≤ t + h
      · simp [show i ≤ t + h by omega, h1]; exact hQ_inc i (by omega)
      · by_cases h2 : i ≤ t + h
        · have hEq : i = t + h := by omega
          rw [hEq] at h1 ⊢
          simp [h1, show t + h + 1 - h = t + 1 by omega]
          exact Nat.lt_of_lt_of_le (hQ_inc (t + h) (by omega)) hc2
        · simp [h1, h2, show i + 1 - h = i - h + 1 by omega]
          exact hP_inc (i - h) (by omega)
    · intro i hi
      simp only [P', recombineP]
      split
      · exact hP_mod i (by omega)
      · rw [hQ_mod (i + h) (by omega), Nat.add_mod_right]
    · intro i hi
      simp only [Q', recombineQ]
      split
      · exact hQ_mod i (by omega)
      · rw [hP_mod (i - h) (by omega)]
        have hi_ge : i = (i - h) + h := by omega
        conv => rhs; rw [hi_ge]
        rw [Nat.add_mod_right]
    · have hmod_edge : (Q (t + h + 1) - Q (t + h)) % h = 1 % h :=
        sub_mod_eq_one_mod (by omega) (hQ_inc (t + h) (by omega))
          (hQ_mod (t + h) (by omega)) (hQ_mod (t + h + 1) (by omega))
      exact recombine_baseCost_le C h hQI P Q L t ht (hQ_inc (t + h) (by omega)) hc1 hc2 hm1 hm2 hmod_edge
  -- Case split on the 3 boundary regions!
  by_cases hCase1 : Q (l + h) < P l
  · -- Case 1: P l > Q (l + h), so l > 0 and crossing exists in [0, l)!
    have hl_pos : 0 < l := by
      by_cases hl0 : l = 0
      · subst hl0; omega
      · omega
    obtain ⟨t, _, htl, hc1, hc2⟩ := exists_crossing P Q h 0 l hl_pos h0_le (Nat.le_of_lt hCase1)
    have htL : t < L := by omega
    have hV := mk_valid t htL hc1 hc2
    refine ⟨recombineP P Q h t, recombineQ P Q h t, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
      hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1, ?_⟩
    have hBase := hV.2.2.2.2.2.2.2.2
    -- Evaluate boundary terms: since t < l ≤ L - r,
    -- P' l = Q (l + h), Q' l = Q l;
    -- P' (L + h - r) = Q (L + 2h - r), Q' (L + h - r) = P (L - r)!
    have hP'l : recombineP P Q h t l = Q (l + h) := by
      simp [recombineP, show ¬(l ≤ t) by omega]
    have hQ'l : recombineQ P Q h t l = Q l := by
      simp [recombineQ, show l ≤ t + h by omega]
    have hP'r : recombineP P Q h t (L + h - r) = Q (L + 2 * h - r) := by
      simp [recombineP, show ¬(L + h - r ≤ t) by omega, show L + h - r + h = L + 2 * h - r by omega]
    have hQ'r : recombineQ P Q h t (L + h - r) = P (L - r) := by
      simp [recombineQ, show ¬(L + h - r ≤ t + h) by omega, show L + h - r - h = L - r by omega]
    have hH_le : H (Q (l + h)) ≤ H (P l) := hH_mono _ _ (Nat.le_of_lt hCase1)
    unfold pathTotalCost
    rw [hP'l, hQ'l, hP'r, hQ'r]
    omega
  · by_cases hCase2 : P (L - r) < Q (L - r + h)
    · -- Case 2: P (L - r) < Q (L - r + h), so r > 0 and crossing exists in [L - r, L)!
      have hr_pos : L - r < L := by
        by_cases hr0 : L - r = L
        · rw [hr0] at hCase2; omega
        · omega
      obtain ⟨t, ht_lo, htL, hc1, hc2⟩ := exists_crossing P Q h (L - r) L hr_pos (Nat.le_of_lt hCase2) hL_ge
      have hV := mk_valid t htL hc1 hc2
      refine ⟨recombineP P Q h t, recombineQ P Q h t, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
        hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1, ?_⟩
      have hBase := hV.2.2.2.2.2.2.2.2
      -- Since l ≤ L - r ≤ t, left boundaries unchanged (P l, Q l);
      -- right boundaries: P' (L + h - r) = Q (L + 2h - r), Q' (L + h - r) = Q (L - r + h) ≥ P (L - r)!
      have hP'l : recombineP P Q h t l = P l := by
        simp [recombineP, show l ≤ t by omega]
      have hQ'l : recombineQ P Q h t l = Q l := by
        simp [recombineQ, show l ≤ t + h by omega]
      have hP'r : recombineP P Q h t (L + h - r) = Q (L + 2 * h - r) := by
        simp [recombineP, show ¬(L + h - r ≤ t) by omega, show L + h - r + h = L + 2 * h - r by omega]
      have hQ'r : recombineQ P Q h t (L + h - r) = Q (L - r + h) := by
        have hle : L - r + h ≤ t + h := by omega
        simp only [recombineQ, show L + h - r = L - r + h by omega, hle, ↓reduceIte]
      have hH_ge : H (P (L - r)) ≤ H (Q (L - r + h)) := hH_mono _ _ (Nat.le_of_lt hCase2)
      have hH_N1 : H (P (L - r)) ≤ H N := hH_mono _ _ (hP_le_N (L - r) (by omega))
      have hH_N2 : H (Q (L - r + h)) ≤ H N := hH_mono _ _ (hQ_le_N (L - r + h) (by omega))
      unfold pathTotalCost
      rw [hP'l, hQ'l, hP'r, hQ'r]
      omega
    · -- Case 3: P l ≤ Q (l + h) AND Q (L - r + h) ≤ P (L - r)
      by_cases hEmpty : l = L - r
      · -- Middle empty: P l = Q (l + h) directly! Swap suffixes at l!
        have hEq_mid : P l = Q (l + h) := by
          have h1 : P l ≤ Q (l + h) := by omega
          have h2 : Q (L - r + h) ≤ P (L - r) := by omega
          rw [← hEmpty] at h2
          omega
        -- Swap suffixes at l: P' takes P[0..l] then Q[l+h..L+2h], Q' takes Q[0..l+h] then P[l..L]
        -- Note: this is literally recombineP / recombineQ with t = l when l < L, OR trivial swap when l = L!
        by_cases hlL : l < L
        · --Wait: if P l = Q (l + h), edge (l, l+1) in P has P l = Q(l+h) < Q(l+h+1) and we need Q(l+h+1) vs P(l+1)?
          -- Even simpler! Direct suffix swap at coincidence vertex `l` changes ZERO edges!
          let P' : Nat → Nat := fun i => if i ≤ l then P i else Q (i + h)
          let Q' : Nat → Nat := fun i => if i ≤ l + h then Q i else P (i - h)
          have hP'0 : P' 0 = 0 := by simp [P', hP0]
          have hP'N : P' (L + h) = N := by
            simp [P', show ¬(L + h ≤ l) by omega, show L + h + h = L + 2 * h by omega, hQN]
          have hQ'0 : Q' 0 = 0 := by simp [Q', hQ0]
          have hQ'N : Q' (L + h) = N := by
            simp [Q', show ¬(L + h ≤ l + h) by omega, show L + h - h = L by omega, hPN]
          have hP'inc : ∀ i, i < L + h → P' i < P' (i + 1) := by
            intro i hi; simp only [P']
            by_cases h1 : i + 1 ≤ l
            · simp [show i ≤ l by omega, h1]; exact hP_inc i (by omega)
            · by_cases h2 : i ≤ l
              · have hEq : i = l := by omega
                rw [hEq] at h1 ⊢
                simp [h1, hEq_mid, show l + 1 + h = l + h + 1 by omega]
                exact hQ_inc (l + h) (by omega)
              · simp [h1, h2, show i + 1 + h = i + h + 1 by omega]
                exact hQ_inc (i + h) (by omega)
          have hQ'inc : ∀ i, i < L + h → Q' i < Q' (i + 1) := by
            intro i hi; simp only [Q']
            by_cases h1 : i + 1 ≤ l + h
            · simp [show i ≤ l + h by omega, h1]; exact hQ_inc i (by omega)
            · by_cases h2 : i ≤ l + h
              · have hEq : i = l + h := by omega
                rw [hEq] at h1 ⊢
                simp [h1, ← hEq_mid, show l + h + 1 - h = l + 1 by omega]
                exact hP_inc l (by omega)
              · simp [h1, h2, show i + 1 - h = i - h + 1 by omega]
                exact hP_inc (i - h) (by omega)
          have hP'mod : ∀ i, i ≤ L + h → P' i % h = i % h := by
            intro i hi; simp only [P']; split
            · exact hP_mod i (by omega)
            · rw [hQ_mod (i + h) (by omega), Nat.add_mod_right]
          have hQ'mod : ∀ i, i ≤ L + h → Q' i % h = i % h := by
            intro i hi; simp only [Q']; split
            · exact hQ_mod i (by omega)
            · rw [hP_mod (i - h) (by omega)]
              have hi_ge : i = (i - h) + h := by omega
              conv => rhs; rw [hi_ge]
              rw [Nat.add_mod_right]
          -- Base cost is EXACTLY EQUAL (zero edges changed, just suffixes swapped at P l = Q (l + h))!
          have hBaseEq : pathBaseCost C P' (L + h) + pathBaseCost C Q' (L + h)
              = pathBaseCost C P L + pathBaseCost C Q (L + 2 * h) := by
            have hP_sp : pathBaseCost C P L =
                rangeSum (fun i => C (P i) (P (i + 1))) 0 l + rangeSum (fun i => C (P i) (P (i + 1))) l (L - l) := by
              unfold pathBaseCost; conv => lhs; rw [show L = l + (L - l) by omega]
              rw [rangeSum_add]; simp
            have hQ_sp : pathBaseCost C Q (L + 2 * h) =
                rangeSum (fun i => C (Q i) (Q (i + 1))) 0 (l + h) + rangeSum (fun i => C (Q i) (Q (i + 1))) (l + h) (L - l + h) := by
              unfold pathBaseCost; conv => lhs; rw [show L + 2 * h = (l + h) + (L - l + h) by omega]
              rw [rangeSum_add _ 0 (l + h)]; simp
            have hP'_sp : pathBaseCost C P' (L + h) =
                rangeSum (fun i => C (P i) (P (i + 1))) 0 l + rangeSum (fun i => C (Q i) (Q (i + 1))) (l + h) (L - l + h) := by
              unfold pathBaseCost; conv => lhs; rw [show L + h = l + (L - l + h) by omega]
              rw [rangeSum_add]; simp only [Nat.zero_add]
              congr 1
              · apply rangeSum_congr; intro i _ hi2
                simp [P', show i ≤ l by omega, show i + 1 ≤ l by omega]
              · have hc : rangeSum (fun i => C (P' i) (P' (i + 1))) l (L - l + h) =
                          rangeSum (fun i => C (Q (i + h)) (Q (i + h + 1))) l (L - l + h) := by
                  apply rangeSum_congr; intro i hi1 _
                  by_cases hEq : i = l
                  · rw [hEq]; simp [P', hEq_mid, show ¬(l + 1 ≤ l) by omega, show l + 1 + h = l + h + 1 by omega]
                  · simp [P', show ¬(i ≤ l) by omega, show ¬(i + 1 ≤ l) by omega, show i + 1 + h = i + h + 1 by omega]
                rw [hc, rangeSum_shift (fun j => C (Q j) (Q (j + 1))) l h (L - l + h)]
            have hQ'_sp : pathBaseCost C Q' (L + h) =
                rangeSum (fun i => C (Q i) (Q (i + 1))) 0 (l + h) + rangeSum (fun i => C (P i) (P (i + 1))) l (L - l) := by
              unfold pathBaseCost; conv => lhs; rw [show L + h = (l + h) + (L - l) by omega]
              rw [rangeSum_add _ 0 (l + h)]; simp only [Nat.zero_add]
              congr 1
              · apply rangeSum_congr; intro i _ hi2
                simp [Q', show i ≤ l + h by omega, show i + 1 ≤ l + h by omega]
              · have hc : rangeSum (fun i => C (Q' i) (Q' (i + 1))) (l + h) (L - l) =
                          rangeSum (fun i => C (P (i - h)) (P (i - h + 1))) (l + h) (L - l) := by
                  apply rangeSum_congr; intro i hi1 _
                  by_cases hEq : i = l + h
                  · rw [hEq]; simp [Q', ← hEq_mid, show ¬(l + h + 1 ≤ l + h) by omega, show l + h + 1 - h = l + 1 by omega, show l + h - h = l by omega]
                  · simp [Q', show ¬(i ≤ l + h) by omega, show ¬(i + 1 ≤ l + h) by omega, show i + 1 - h = i - h + 1 by omega]
                rw [hc]
                have hsh := rangeSum_shift (fun j => C (P (j - h)) (P (j - h + 1))) l h (L - l)
                rw [← hsh]
                apply rangeSum_congr; intro i _ _
                simp [show i + h - h = i by omega]
            rw [hP_sp, hQ_sp, hP'_sp, hQ'_sp]; omega
          refine ⟨P', Q', hP'0, hP'N, hQ'0, hQ'N, hP'inc, hQ'inc, hP'mod, hQ'mod, ?_⟩
          have hP'l : P' l = P l := by simp [P']
          have hQ'l : Q' l = Q l := by simp [Q', show l ≤ l + h by omega]
          have hP'r : P' (L + h - r) = Q (L + 2 * h - r) := by
            simp [P', show ¬(L + h - r ≤ l) by omega, show L + h - r + h = L + 2 * h - r by omega]
          have hQ'r : Q' (L + h - r) = P (L - r) := by
            have he : L + h - r = l + h := by omega
            simp [Q', he, ← hEmpty, hEq_mid]
          unfold pathTotalCost
          rw [hP'l, hQ'l, hP'r, hQ'r]
          omega
        · -- l = L and r = 0, so P l = P L = N > Q (L + h), contradicting ¬hCase1!
          have hlEq : l = L := by omega
          rw [hlEq] at hCase1
          have : Q (L + h) < P L := by
            rw [hPN, ← hQN]
            exact hQ_strict_mono (L + h) (L + 2 * h) (by omega) (Nat.le_refl _)
          exact absurd this hCase1
      · -- Middle nonempty: l < L - r, crossing strictly inside [l, L - r)!
        have hl_lt : l < L - r := by omega
        obtain ⟨t, ht_lo, ht_hi, hc1, hc2⟩ := exists_crossing P Q h l (L - r) hl_lt (by omega) (by omega)
        have htL : t < L := by omega
        have hV := mk_valid t htL hc1 hc2
        refine ⟨recombineP P Q h t, recombineQ P Q h t, hV.1, hV.2.1, hV.2.2.1, hV.2.2.2.1,
          hV.2.2.2.2.1, hV.2.2.2.2.2.1, hV.2.2.2.2.2.2.1, hV.2.2.2.2.2.2.2.1, ?_⟩
        have hBase := hV.2.2.2.2.2.2.2.2
        -- Since l ≤ t < L - r:
        -- P' l = P l, Q' l = Q l;
        -- P' (L + h - r) = Q (L + 2h - r), Q' (L + h - r) = P (L - r)!
        have hP'l : recombineP P Q h t l = P l := by
          simp [recombineP, ht_lo]
        have hQ'l : recombineQ P Q h t l = Q l := by
          simp [recombineQ, show l ≤ t + h by omega]
        have hP'r : recombineP P Q h t (L + h - r) = Q (L + 2 * h - r) := by
          simp [recombineP, show ¬(L + h - r ≤ t) by omega, show L + h - r + h = L + 2 * h - r by omega]
        have hQ'r : recombineQ P Q h t (L + h - r) = P (L - r) := by
          simp [recombineQ, show ¬(L + h - r ≤ t + h) by omega, show L + h - r - h = L - r by omega]
        unfold pathTotalCost
        rw [hP'l, hQ'l, hP'r, hQ'r]
        omega

end KaryAlphabetic
