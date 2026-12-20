import KaryAlphabetic.V6.Hull

/-!
Strictly-evaluated array-backed tables (`MemTable`, `MemSummary`), linear-time
step-`h` convex min-plus convolution (`convStepH` / `fastFinish`), and linear-time
bottom-up forced Case-(a) filling (`fastFillForced`) for V6.

MemTable and MemSummary materialize each entry once. The forced row update
visits at most min T top cells. Building the output table costs O_k(top+1).
-/

namespace KaryAlphabetic.V6
open OTree

/-! ### 1. Clean prefix predicate and strict `MemTable` / `MemSummary` -/

/-- A table exact for every row `m ≤ M` (including returning `none` when `b - a < m ≤ M`). -/
def PrefixClean (w : Nat → Nat) (k a b M : Nat) (T : Table) : Prop :=
  ∀ l m r, l < k → r < k → m ≤ M → Cell w k a b l m r (T l m r)

theorem PrefixClean.toPrefix {w : Nat → Nat} {k a b M : Nat} {T : Table}
    (h : PrefixClean w k a b M T) : Prefix w k a b M T :=
  fun l m r hl hr hm _ => h l m r hl hr hm

theorem PrefixClean.mono {w : Nat → Nat} {k a b M₁ M₂ : Nat} {T : Table}
    (hM : M₁ ≤ M₂) (h : PrefixClean w k a b M₂ T) : PrefixClean w k a b M₁ T :=
  fun l m r hl hr hm => h l m r hl hr (Nat.le_trans hm hM)

theorem Exact.toPrefixClean {w : Nat → Nat} {k a b M : Nat} {T : Table}
    (h : Exact w k a b T) : PrefixClean w k a b M T :=
  fun l m r hl hr _ => h l m r hl hr

/-- Strictly evaluated flat `Array`-backed forest table storing `0 ≤ l, r < k` and `0 ≤ m ≤ cap`. -/
structure MemTable where
  k : Nat
  cap : Nat
  data : Array (Option Nat)

def MemTable.idx (k cap l m r : Nat) : Nat :=
  (l * k + r) * (cap + 1) + m

def MemTable.get (t : MemTable) (l m r : Nat) : Option Nat :=
  if l < t.k ∧ r < t.k ∧ m ≤ t.cap then
    (t.data[MemTable.idx t.k t.cap l m r]?).join
  else none

def MemTable.build (k cap : Nat) (f : Table) : MemTable :=
  let stride := cap + 1
  let total := k * k * stride
  let arr := Array.ofFn (n := total) fun i =>
    let q := i.val / stride
    let m := i.val % stride
    let l := q / k
    let r := q % k
    f l m r
  ⟨k, cap, arr⟩

def MemTable.empty (k : Nat) : MemTable :=
  MemTable.build k 0 KaryAlphabetic.V6.empty

theorem MemTable.idx_lt {k cap l m r : Nat} (hl : l < k) (hr : r < k) (hm : m ≤ cap) :
    MemTable.idx k cap l m r < k * k * (cap + 1) := by
  unfold MemTable.idx
  have h1 : l * k + r + 1 ≤ k * k := by
    have hmul := Nat.mul_le_mul_right k (show l + 1 ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  have h2 := Nat.mul_le_mul_right (cap + 1) h1
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private theorem mul_right_add_div {x m y : Nat} (hm : 0 < m) (hy : y < m) :
    (x * m + y) / m = x := by
  rw [Nat.mul_comm x m, Nat.mul_add_div hm, Nat.div_eq_of_lt hy, Nat.add_zero]

private theorem mul_right_add_mod {x m y : Nat} (hy : y < m) :
    (x * m + y) % m = y := by
  rw [Nat.mul_comm x m, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

theorem MemTable.get_build (k cap : Nat) (f : Table) (l m r : Nat) :
    (MemTable.build k cap f).get l m r =
      if l < k ∧ r < k ∧ m ≤ cap then f l m r else none := by
  unfold MemTable.get MemTable.build
  dsimp only
  by_cases hcond : l < k ∧ r < k ∧ m ≤ cap
  · rw [ite_eq_left hcond, ite_eq_left hcond]
    obtain ⟨hl, hr, hm⟩ := hcond
    have hlt := MemTable.idx_lt hl hr hm
    rw [Array.getElem?_ofFn, dite_eq_left hlt]
    dsimp only [Option.join]
    have hstride : 0 < cap + 1 := by omega
    have hk : 0 < k := by omega
    have hq : MemTable.idx k cap l m r / (cap + 1) = l * k + r := by
      unfold MemTable.idx
      exact mul_right_add_div hstride (by omega)
    have hm' : MemTable.idx k cap l m r % (cap + 1) = m := by
      unfold MemTable.idx
      exact mul_right_add_mod (by omega)
    have hl' : (l * k + r) / k = l := mul_right_add_div hk hr
    have hr' : (l * k + r) % k = r := mul_right_add_mod hr
    rw [hq, hm', hl', hr']
    rfl
  · rw [ite_eq_right hcond, ite_eq_right hcond]

theorem MemTable.build_prefixClean {w : Nat → Nat} {k a b M : Nat} {f : Table}
    (hk : 3 ≤ k)
    (hf : ∀ l m r, l < k → r < k → m ≤ min M (b - a) → Cell w k a b l m r (f l m r)) :
    PrefixClean w k a b M (MemTable.build k (min M (b - a)) f).get := by
  intro l m r hl hr hm
  rw [MemTable.get_build]
  by_cases hle : m ≤ min M (b - a)
  · rw [ite_eq_left ⟨hl, hr, hle⟩]
    exact hf l m r hl hr hle
  · rw [ite_eq_right (by omega : ¬ (l < k ∧ r < k ∧ m ≤ min M (b - a)))]
    apply impossible
    intro H
    have := (root_bounds (by omega) H).1
    omega

theorem MemTable.build_exact {w : Nat → Nat} {k a b : Nat} {f : Table}
    (hk : 3 ≤ k) (hP : PrefixClean w k a b (b - a) f) :
    Exact w k a b (MemTable.build k (b - a) f).get := by
  intro l m r hl hr
  rw [MemTable.get_build]
  by_cases hle : m ≤ b - a
  · rw [ite_eq_left ⟨hl, hr, hle⟩]
    exact hP l m r hl hr hle
  · rw [ite_eq_right (by omega : ¬ (l < k ∧ r < k ∧ m ≤ b - a))]
    apply impossible
    intro H
    have := (root_bounds (by omega) H).1
    omega

theorem MemTable.empty_exact (w : Nat → Nat) (k a b : Nat) (hk : 3 ≤ k) (he : a = b) :
    Exact w k a b (MemTable.empty k).get := by
  unfold MemTable.empty
  have h0 : b - a = 0 := by omega
  rw [← h0]
  exact MemTable.build_exact hk (KaryAlphabetic.V6.empty_exact w k a b hk he).toPrefixClean

/-- Strictly evaluated flat `Array`-backed transfer summary. -/
structure MemSummary where
  k : Nat
  e : Nat
  modulus : Nat
  data : Array (List Pt)

def MemSummary.idx (k e m l r u v j rem : Nat) : Nat :=
  (((((l * k + r) * k + u) * k + v) * (e + 1) + j) * m) + rem

def MemSummary.get (S : MemSummary) (l r u v j rem : Nat) : List Pt :=
  if l < S.k ∧ r < S.k ∧ u < S.k ∧ v < S.k ∧ j ≤ S.e ∧ rem < S.modulus then
    S.data[MemSummary.idx S.k S.e S.modulus l r u v j rem]?.getD []
  else []

def MemSummary.empty (k e : Nat) : MemSummary :=
  ⟨k, e, k ^ e * (k - 1), #[]⟩

/-- Build a `MemSummary` strictly once by materializing its flat `Array`. -/
def MemSummary.build (k e : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → List Pt) : MemSummary :=
  let m := k ^ e * (k - 1)
  let total := k * k * k * k * (e + 1) * m
  let arr := Array.ofFn (n := total) fun i =>
    let rem := i.val % m
    let q1 := i.val / m
    let j := q1 % (e + 1)
    let q2 := q1 / (e + 1)
    let v := q2 % k
    let q3 := q2 / k
    let u := q3 % k
    let q4 := q3 / k
    let r := q4 % k
    let l := q4 / k
    f l r u v j rem
  ⟨k, e, m, arr⟩

private theorem MemSummary.idx_lt {k e m l r u v j rem : Nat}
    (hl : l < k) (hr : r < k) (hu : u < k) (hv : v < k) (hj : j ≤ e) (hrem : rem < m) :
    MemSummary.idx k e m l r u v j rem < k * k * k * k * (e + 1) * m := by
  unfold MemSummary.idx
  have h1 : l * k + r < k * k := by
    have hm := Nat.mul_le_mul_right k (show l + 1 ≤ k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have h2 : (l * k + r) * k + u < k * k * k := by
    have hm := Nat.mul_le_mul_right k (show l * k + r + 1 ≤ k * k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have h3 : ((l * k + r) * k + u) * k + v < k * k * k * k := by
    have hm := Nat.mul_le_mul_right k (show (l * k + r) * k + u + 1 ≤ k * k * k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have h4 : (((l * k + r) * k + u) * k + v) * (e + 1) + j < k * k * k * k * (e + 1) := by
    have hm := Nat.mul_le_mul_right (e + 1) (show ((l * k + r) * k + u) * k + v + 1 ≤ k * k * k * k by omega)
    rw [Nat.add_mul, Nat.one_mul] at hm; omega
  have hm := Nat.mul_le_mul_right m (show ((((l * k + r) * k + u) * k + v) * (e + 1) + j) + 1 ≤ k * k * k * k * (e + 1) by omega)
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

theorem MemSummary.get_build (k e : Nat) (f : Nat → Nat → Nat → Nat → Nat → Nat → List Pt)
    {l r u v j rem : Nat}
    (hl : l < k) (hr : r < k) (hu : u < k) (hv : v < k)
    (hj : j ≤ e) (hrem : rem < k ^ e * (k - 1)) :
    (MemSummary.build k e f).get l r u v j rem = f l r u v j rem := by
  unfold MemSummary.get MemSummary.build
  dsimp only
  rw [ite_eq_left ⟨hl, hr, hu, hv, hj, hrem⟩]
  let m := k ^ e * (k - 1)
  have hlt := MemSummary.idx_lt hl hr hu hv hj hrem
  rw [Array.getElem?_ofFn, dite_eq_left hlt]
  dsimp only [Option.getD]
  have hm : 0 < m := by omega
  have he : 0 < e + 1 := by omega
  have hk : 0 < k := by omega
  have hrem' : MemSummary.idx k e m l r u v j rem % m = rem := by
    unfold MemSummary.idx; exact mul_right_add_mod hrem
  have hq1 : MemSummary.idx k e m l r u v j rem / m =
      (((l * k + r) * k + u) * k + v) * (e + 1) + j := by
    unfold MemSummary.idx; exact mul_right_add_div hm hrem
  have hj' : ((((l * k + r) * k + u) * k + v) * (e + 1) + j) % (e + 1) = j :=
    mul_right_add_mod (by omega)
  have hq2 : ((((l * k + r) * k + u) * k + v) * (e + 1) + j) / (e + 1) =
      ((l * k + r) * k + u) * k + v :=
    mul_right_add_div he (by omega)
  have hv' : (((l * k + r) * k + u) * k + v) % k = v := mul_right_add_mod hv
  have hq3 : (((l * k + r) * k + u) * k + v) / k = (l * k + r) * k + u :=
    mul_right_add_div hk hv
  have hu' : ((l * k + r) * k + u) % k = u := mul_right_add_mod hu
  have hq4 : ((l * k + r) * k + u) / k = l * k + r := mul_right_add_div hk hu
  have hr' : (l * k + r) % k = r := mul_right_add_mod hr
  have hl' : (l * k + r) / k = l := mul_right_add_div hk hr
  rw [hrem', hq1, hj', hq2, hv', hq3, hu', hq4, hr', hl']

/-! ### 2. Linear-time step-`h` convex min-plus convolution (`convStepH`) -/

/-- Discrete convexity of a sequence `F` on `0..n`. -/
def NatConvex (F : Nat → Nat) (n : Nat) : Prop :=
  ∀ i, i + 2 ≤ n → 2 * F (i + 1) ≤ F i + F (i + 2)

private theorem natConvex_slope_mono {F : Nat → Nat} {n : Nat} (hC : NatConvex F n) :
    ∀ {p q : Nat}, p ≤ q → q + 1 ≤ n → F (p + 1) + F q ≤ F p + F (q + 1) := by
  intro p q hpq hqn
  induction q with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0; omega
  | succ q ih =>
    by_cases h : p = q + 1
    · subst h; omega
    · have h1 := ih (by omega) (by omega)
      have h2 := hC q (by omega)
      have hq2 : F (q + 1 + 1) = F (q + 2) := rfl
      omega

private theorem natConvex_telescope_le {F G : Nat → Nat} {nA nB i j p q : Nat}
    (hCA : NatConvex F nA) (hCB : NatConvex G nB)
    (hi : i ≤ nA) (hj : j ≤ nB) (hp : p ≤ nA) (hq : q ≤ nB)
    (hsum : p + q = i + j)
    (hLeft : ∀ a, a < i → j < nB → F (a + 1) + G j ≤ F a + G (j + 1))
    (hRight : ∀ b, b < j → i < nA → G (b + 1) + F i ≤ G b + F (i + 1)) :
    F i + G j ≤ F p + G q := by
  by_cases hpi : p ≤ i
  · obtain ⟨d, hd⟩ : ∃ d, i = p + d := ⟨i - p, by omega⟩
    have hq_eq : q = j + d := by omega
    subst hd; subst hq_eq
    clear hsum hpi hRight
    induction d with
    | zero => simp
    | succ d ih =>
      have hrec := ih (by omega) (fun a ha hj' => hLeft a (by omega) hj') (by omega)
      have h1 : F (p + d + 1) + G j ≤ F (p + d) + G (j + 1) := hLeft (p + d) (by omega) (by omega)
      have h2 : G (j + 1) + G (j + d) ≤ G j + G (j + d + 1) :=
        natConvex_slope_mono hCB (by omega : j ≤ j + d) (by omega)
      have hpd : F (p + (d + 1)) = F (p + d + 1) := by congr 1
      have hjd : G (j + (d + 1)) = G (j + d + 1) := by congr 1
      omega
  · obtain ⟨d, hd⟩ : ∃ d, j = q + d := ⟨j - q, by omega⟩
    have hp_eq : p = i + d := by omega
    subst hd; subst hp_eq
    clear hsum hpi hLeft
    induction d with
    | zero => simp
    | succ d ih =>
      have hrec := ih (by omega) (fun b hb hi' => hRight b (by omega) hi') (by omega)
      have h1 : G (q + d + 1) + F i ≤ G (q + d) + F (i + 1) := hRight (q + d) (by omega) (by omega)
      have h2 : F (i + 1) + F (i + d) ≤ F i + F (i + d + 1) :=
        natConvex_slope_mono hCA (by omega : i ≤ i + d) (by omega)
      have hqd : G (q + (d + 1)) = G (q + d + 1) := by congr 1
      have hid : F (i + (d + 1)) = F (i + d + 1) := by congr 1
      omega

/-- Update a single slot `idx` of `arr` with `min(old, val)` if `idx < arr.size`. -/
def relaxSlot (arr : Array (Option Nat)) (idx val : Nat) : Array (Option Nat) :=
  let nxt := match (arr[idx]?).join with
    | some old => min old val
    | none => val
  arr.setIfInBounds idx (some nxt)

theorem relaxSlot_size (arr : Array (Option Nat)) (idx val : Nat) :
    (relaxSlot arr idx val).size = arr.size := by
  simp [relaxSlot, Array.size_setIfInBounds]

theorem relaxSlot_get (arr : Array (Option Nat)) (idx val j : Nat) :
    ((relaxSlot arr idx val)[j]?).join =
      if j = idx ∧ idx < arr.size then
        some (match (arr[idx]?).join with | some old => min old val | none => val)
      else (arr[j]?).join := by
  unfold relaxSlot
  rw [Array.getElem?_setIfInBounds]
  by_cases h1 : idx = j
  · subst h1
    by_cases h2 : idx < arr.size
    · simp [h2]
    · simp [h2]
  · have hne : ¬ j = idx := Ne.symm h1
    simp [h1, hne]

/-- Find the first `x ≤ min h top` where `row x` is `some _`. -/
def firstFiniteGo (row : Nat → Option Nat) (x : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
      match row x with
      | some _ => some x
      | none => firstFiniteGo row (x + 1) rem

theorem firstFiniteGo_spec (row : Nat → Option Nat) :
    ∀ (rem x : Nat),
      (∀ x₀, firstFiniteGo row x rem = some x₀ →
        x ≤ x₀ ∧ x₀ < x + rem ∧ (row x₀).isSome = true ∧
        ∀ y, x ≤ y → y < x₀ → row y = none) ∧
      (firstFiniteGo row x rem = none → ∀ y, x ≤ y → y < x + rem → row y = none)
  | 0, x => ⟨(fun _ h => by cases h), (fun _ _ _ _ => by omega)⟩
  | rem + 1, x => by
    have hrec := firstFiniteGo_spec row rem (x + 1)
    unfold firstFiniteGo
    cases hx : row x with
    | some c =>
      refine ⟨fun x₀ h => ?_, fun h => by cases h⟩
      injection h with hEq; subst hEq
      exact ⟨Nat.le_refl _, by omega, by simp [hx], fun y _ _ => by omega⟩
    | none =>
      refine ⟨fun x₀ h => ?_, fun h y hy1 hy2 => ?_⟩
      · obtain ⟨h1, h2, h3, h4⟩ := hrec.1 x₀ h
        refine ⟨by omega, by omega, h3, fun y hy1 hy2 => ?_⟩
        by_cases hyx : y = x
        · subst hyx; exact hx
        · exact h4 y (by omega) hy2
      · by_cases hyx : y = x
        · subst hyx; exact hx
        · exact hrec.2 h y (by omega) (by omega)

/-- Linear-time two-pointer step-`h` convex min-plus convolution writing into `arr` (length `top + 1`).
Mirrors `kary_v6.py`'s `convolution` line for line! -/
def convStepHGo (rowA rowB : Nat → Option Nat) (adj top h : Nat)
    (i j : Nat) (arr : Array (Option Nat)) : Nat → Array (Option Nat)
  | 0 => arr
  | fuel + 1 =>
      if top < i + j + 1 then arr
      else
        match rowA i, rowB j with
        | some va, some vb =>
            let arr' := relaxSlot arr (i + j + 1) (va + vb + adj)
            let nextA := if i + h ≤ top then rowA (i + h) else none
            let nextB := if j + h ≤ top then rowB (j + h) else none
            match nextA, nextB with
            | none, none => arr'
            | some _, none => convStepHGo rowA rowB adj top h (i + h) j arr' fuel
            | none, some _ => convStepHGo rowA rowB adj top h i (j + h) arr' fuel
            | some va', some vb' =>
                if va' + vb ≤ va + vb' then
                  convStepHGo rowA rowB adj top h (i + h) j arr' fuel
                else
                  convStepHGo rowA rowB adj top h i (j + h) arr' fuel
        | _, _ => arr

def convStepH (rowA rowB : Nat → Option Nat) (adj top h : Nat)
    (arr : Array (Option Nat)) : Array (Option Nat) :=
  match firstFiniteGo rowA 0 (min (h + 1) (top + 1)),
        firstFiniteGo rowB 0 (min (h + 1) (top + 1)) with
  | some i0, some j0 => convStepHGo rowA rowB adj top h i0 j0 arr (top + 1)
  | _, _ => arr

theorem convStepHGo_size (rowA rowB : Nat → Option Nat) (adj top h : Nat) :
    ∀ (fuel i j : Nat) (arr : Array (Option Nat)),
      (convStepHGo rowA rowB adj top h i j arr fuel).size = arr.size
  | 0, _, _, _ => rfl
  | fuel + 1, i, j, arr => by
    unfold convStepHGo
    split
    · rfl
    · cases rowA i with
      | none => rfl
      | some va =>
        cases rowB j with
        | none => rfl
        | some vb =>
          dsimp only
          cases (if i + h ≤ top then rowA (i + h) else none) <;>
            cases (if j + h ≤ top then rowB (j + h) else none) <;>
            dsimp only
          · exact relaxSlot_size ..
          · rw [convStepHGo_size, relaxSlot_size]
          · rw [convStepHGo_size, relaxSlot_size]
          · split <;> rw [convStepHGo_size, relaxSlot_size]

theorem convStepH_size (rowA rowB : Nat → Option Nat) (adj top h : Nat)
    (arr : Array (Option Nat)) :
    (convStepH rowA rowB adj top h arr).size = arr.size := by
  unfold convStepH
  cases firstFiniteGo rowA 0 (min (h + 1) (top + 1)) <;>
    cases firstFiniteGo rowB 0 (min (h + 1) (top + 1)) <;>
    first | rfl | exact convStepHGo_size ..

/-- Grid specification of a step-`h` convex row (satisfied by every row of a `PrefixClean` table). -/
structure ConvexGridRow (row : Nat → Option Nat) (h cap : Nat) (a0 n : Nat) (F : Nat → Nat) : Prop where
  ha0 : a0 ≤ h
  hcap : a0 + n * h ≤ cap
  hconv : NatConvex F n
  hval : ∀ i, i ≤ n → row (a0 + i * h) = some (F i)
  hnone : ∀ x, x ≤ cap → row x = none ∨ ∃ i, i ≤ n ∧ x = a0 + i * h

theorem prefixClean_to_gridRow {w : Nat → Nat} {k a b M l r : Nat} {T : Table}
    (hk : 3 ≤ k) (hl : l < k) (hr : r < k) (hT : PrefixClean w k a b M T) :
    (∀ m, m ≤ M → T l m r = none) ∨
    ∃ a0 n F, ConvexGridRow (fun m => T l m r) (k - 1) M a0 n F := by
  let h := k - 1
  have hh : 0 < h := by omega
  cases hfirst : firstFiniteGo (fun m => T l m r) 0 (min (h + 1) (M + 1)) with
  | none =>
    left
    intro m hm
    have hnone_init := (firstFiniteGo_spec (fun m => T l m r) (min (h + 1) (M + 1)) 0).2 hfirst
    cases hEq : T l m r with
    | none => rfl
    | some c =>
      obtain ⟨hf, _⟩ := (hT l m r hl hr hm c).mp hEq
      have hmod := mod_of_forest hk hf
      have hsz := (root_bounds (by omega) hf).1
      -- Smallest grid point congruent to `m mod h` is `≤ h` and `≤ m`
      let m0 := if m % h = 0 ∧ l + r = 0 ∧ a < b then h else m % h
      have hm0_le_h : m0 ≤ h := by
        dsimp only [m0]; split
        · exact Nat.le_refl _
        · exact Nat.le_of_lt (Nat.mod_lt m hh)
      have hm0_le_m : m0 ≤ m := by
        dsimp only [m0]; split
        · rename_i h0
          have hmpos : 0 < m := by
            by_cases hm0 : m = 0
            · have := (root_bounds (by omega) hf).2 (by omega)
              omega
            · omega
          have hd := Nat.div_add_mod m h
          rw [h0.1, Nat.add_zero] at hd
          have hdiv : 1 ≤ m / h := by
            by_cases hz : m / h = 0
            · rw [hz, Nat.mul_zero] at hd; omega
            · exact Nat.pos_of_ne_zero hz
          have := Nat.mul_le_mul_left h hdiv
          rw [Nat.mul_one] at this
          omega
        · exact Nat.mod_le m h
      have hm0_mod : (b - a) % (k - 1) = (l + m0 + r) % (k - 1) := by
        rw [hmod]
        have hcong : m0 % (k - 1) = m % (k - 1) := by
          dsimp only [m0, h]; split
          · rename_i h0; rw [Nat.mod_self, h0.1]
          · exact Nat.mod_mod m (k - 1)
        rw [show l + m + r = m + (l + r) by omega, show l + m0 + r = m0 + (l + r) by omega,
            Nat.add_mod, Nat.add_mod m0, hcong]
      have hf0 : HasForest w k a b l m0 r := by
        by_cases hab : a < b
        · have hm0_pos : 0 < l + m0 + r := by
            dsimp only [m0]; split <;> omega
          exact realize hk hm0_pos (by omega) hm0_mod
        · have hba0 : b - a = 0 := by omega
          have hl0 : l = 0 := by omega
          have hm0' : m = 0 := by omega
          have hr0 : r = 0 := by omega
          have hm0_eq : m0 = 0 := by dsimp only [m0]; rw [ite_eq_right (by omega), hm0', Nat.zero_mod]
          rw [hm0_eq, ← hm0']; exact hf
      have hsome := (hT l m0 r hl hr (by omega) (optForest w k a b l m0 r)).mpr ⟨hf0, rfl⟩
      have hno := hnone_init m0 (Nat.zero_le _) (by dsimp only [h] at hm0_le_h ⊢; omega)
      rw [hno] at hsome; cases hsome
  | some a0 =>
    right
    obtain ⟨_, ha0_lt, ha0_some, ha0_min⟩ :=
      (firstFiniteGo_spec (fun m => T l m r) (min (h + 1) (M + 1)) 0).1 a0 hfirst
    have ha0_le_M : a0 ≤ M := by omega
    have ha0_le_h : a0 ≤ h := by omega
    cases hEq0 : T l a0 r with
    | none => simp [hEq0] at ha0_some
    | some c0 =>
      obtain ⟨hf0, _⟩ := (hT l a0 r hl hr ha0_le_M c0).mp hEq0
      have hba0 := (root_bounds (by omega) hf0).1
      have hmod0 := mod_of_forest hk hf0
      let topM := min M (b - a - (l + r))
      let n := (topM - a0) / h
      let F := fun i => optForest w k a b l (a0 + i * h) r
      have hgrid_hf : ∀ i, i ≤ n → HasForest w k a b l (a0 + i * h) r := by
        intro i hi
        have hle_top : a0 + i * h ≤ topM := by
          have h1 := Nat.mul_le_mul_right h hi
          have h2 := Nat.div_mul_le_self (topM - a0) h
          dsimp only [topM, n] at h1 h2 ⊢; omega
        by_cases hi0 : i = 0
        · simpa [hi0] using hf0
        · have hpos : 0 < l + (a0 + i * h) + r := by
            have := Nat.le_mul_of_pos_left h (show 0 < i by omega); omega
          apply realize hk hpos (by dsimp only [topM] at hle_top; omega)
          rw [hmod0, show l + (a0 + i * h) + r = (l + a0 + r) + i * (k - 1) by dsimp only [h]; omega,
              Nat.add_mul_mod_self_right]
      refine ⟨a0, n, F, ha0_le_h, ?_, ?_, ?_, ?_⟩
      · have h2 := Nat.div_mul_le_self (topM - a0) h
        dsimp only [topM, n, h] at h2 ⊢
        have : a0 ≤ min M (b - a - (l + r)) := by omega
        omega
      · intro i hi
        have h0 := hgrid_hf i (by omega)
        have h2 := hgrid_hf (i + 2) hi
        have heq1 : a0 + (i + 1) * h = a0 + i * h + h := by rw [Nat.succ_mul]; omega
        have heq2 : a0 + (i + 2) * h = a0 + i * h + 2 * h := by rw [Nat.add_mul]; omega
        dsimp only [F]
        rw [heq1, heq2]
        rw [heq2] at h2
        exact forest_convex hk hl hr h0 h2
      · intro i hi
        have hle_M : a0 + i * h ≤ M := by
          have h1 := Nat.mul_le_mul_right h hi
          have h2 := Nat.div_mul_le_self (topM - a0) h
          dsimp only [topM, n] at h1 h2 ⊢; omega
        exact (hT l (a0 + i * h) r hl hr hle_M (F i)).mpr ⟨hgrid_hf i hi, rfl⟩
      · intro x hx
        cases hEqx : T l x r with
        | none => left; rfl
        | some cx =>
          right
          obtain ⟨hfx, _⟩ := (hT l x r hl hr hx cx).mp hEqx
          have hbx := (root_bounds (by omega) hfx).1
          have hmodx := mod_of_forest hk hfx
          have hxa0 : a0 ≤ x := by
            by_cases hlt : x < a0
            · have := ha0_min x (Nat.zero_le _) hlt; rw [this] at hEqx; cases hEqx
            · omega
          have hdiv : (x - a0) % h = 0 := by
            have hsame : (l + a0 + r + (x - a0)) % h = (l + a0 + r) % h := by
              dsimp only [h]
              rw [show l + a0 + r + (x - a0) = l + x + r by omega, ← hmodx, hmod0]
            rw [Nat.add_mod] at hsame
            have h1 := Nat.mod_lt (l + a0 + r) hh
            have h2 := Nat.mod_lt (x - a0) hh
            by_cases hc : (l + a0 + r) % h + (x - a0) % h < h
            · rw [Nat.mod_eq_of_lt hc] at hsame; omega
            · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsame; omega
          refine ⟨(x - a0) / h, ?_, ?_⟩
          · dsimp only [n, topM]; exact Nat.div_le_div_right (by omega)
          · have hd := Nat.div_add_mod (x - a0) h
            rw [hdiv, Nat.add_zero, Nat.mul_comm] at hd
            dsimp only [h] at hd ⊢
            omega

private theorem convStepHGo_spec {rowA rowB : Nat → Option Nat} {adj top h a0 b0 nA nB : Nat}
    {F G : Nat → Nat} (hh : 0 < h)
    (hA : ConvexGridRow rowA h top a0 nA F)
    (hB : ConvexGridRow rowB h top b0 nB G) :
    ∀ (fuel i j : Nat) (arr : Array (Option Nat)),
      arr.size = top + 1 →
      i ≤ nA → j ≤ nB →
      top < a0 + b0 + 1 + (i + j + fuel) * h →
      (∀ a, a < i → j < nB → F (a + 1) + G j ≤ F a + G (j + 1)) →
      (∀ b, b < j → i < nA → G (b + 1) + F i ≤ G b + F (i + 1)) →
      let res := convStepHGo rowA rowB adj top h (a0 + i * h) (b0 + j * h) arr fuel
      (∀ m c, m ≤ top → (res[m]?).join = some c →
        (arr[m]?).join = some c ∨
        ∃ p q, p ≤ nA ∧ q ≤ nB ∧ a0 + p * h + (b0 + q * h) + 1 = m ∧ c = F p + G q + adj) ∧
      (∀ m c, m ≤ top → (arr[m]?).join = some c → ∃ c', (res[m]?).join = some c' ∧ c' ≤ c) ∧
      (∀ p q, p ≤ nA → q ≤ nB → i + j ≤ p + q →
        let m := a0 + p * h + (b0 + q * h) + 1
        m ≤ top → ∃ c', (res[m]?).join = some c' ∧ c' ≤ F p + G q + adj)
  | 0, i, j, arr, _, _, _, hfuel, _, _ => by
    unfold convStepHGo
    refine ⟨fun _ _ _ hc => .inl hc, fun _ _ _ hc => ⟨_, hc, Nat.le_refl _⟩, ?_⟩
    intro p q _ _ hpq m hm
    have hmul := Nat.mul_le_mul_right h hpq
    have hsum : a0 + b0 + 1 + (p + q) * h = m := by dsimp only [m]; rw [Nat.add_mul]; omega
    rw [show i + j + 0 = i + j by omega] at hfuel
    dsimp only [m] at hm hsum
    omega
  | fuel + 1, i, j, arr, hsz, hi, hj, hfuel, hLeft, hRight => by
    unfold convStepHGo
    have hidx_eq : a0 + i * h + (b0 + j * h) + 1 = a0 + b0 + 1 + (i + j) * h := by
      rw [Nat.add_mul]; omega
    by_cases htop : top < a0 + i * h + (b0 + j * h) + 1
    · rw [ite_eq_left htop]
      refine ⟨fun _ _ _ hc => .inl hc, fun _ _ _ hc => ⟨_, hc, Nat.le_refl _⟩, ?_⟩
      intro p q _ _ hpq m hm
      have hmul := Nat.mul_le_mul_right h hpq
      have hsum : a0 + b0 + 1 + (p + q) * h = m := by dsimp only [m]; rw [Nat.add_mul]; omega
      omega
    · rw [ite_eq_right htop, hA.hval i hi, hB.hval j hj]
      dsimp only
      let m0 := a0 + i * h + (b0 + j * h) + 1
      let v0 := F i + G j + adj
      let arr' := relaxSlot arr m0 v0
      have hm0_le : m0 ≤ top := by omega
      have hsz' : arr'.size = top + 1 := by dsimp only [arr']; rw [relaxSlot_size, hsz]
      have harr'_sound : ∀ m c, m ≤ top → (arr'[m]?).join = some c →
          (arr[m]?).join = some c ∨ (m = m0 ∧ c = v0) := by
        intro m c _ hc
        dsimp only [arr'] at hc
        rw [relaxSlot_get] at hc
        by_cases hm : m = m0
        · subst hm
          rw [ite_eq_left ⟨rfl, by omega⟩] at hc
          injection hc with hc'
          cases hcur : (arr[m0]?).join with
          | none =>
            rw [hcur] at hc'; right; exact ⟨rfl, hc'.symm⟩
          | some old =>
            rw [hcur] at hc'
            dsimp only at hc'
            by_cases hcmp : old ≤ v0
            · rw [Nat.min_eq_left hcmp] at hc'; left; exact congrArg some hc'
            · rw [Nat.min_eq_right (by omega)] at hc'; right; exact ⟨rfl, hc'.symm⟩
        · rw [ite_eq_right (by omega : ¬ (m = m0 ∧ m0 < arr.size))] at hc
          exact .inl hc
      have harr'_mono : ∀ m c, m ≤ top → (arr[m]?).join = some c →
          ∃ c', (arr'[m]?).join = some c' ∧ c' ≤ c := by
        intro m c _ hc
        dsimp only [arr']
        rw [relaxSlot_get]
        by_cases hm : m = m0
        · subst hm
          rw [ite_eq_left ⟨rfl, by omega⟩, hc]
          exact ⟨min c v0, rfl, Nat.min_le_left _ _⟩
        · rw [ite_eq_right (by omega : ¬ (m = m0 ∧ m0 < arr.size))]
          exact ⟨c, hc, Nat.le_refl _⟩
      have harr'_hit : ∃ c', (arr'[m0]?).join = some c' ∧ c' ≤ v0 := by
        dsimp only [arr']
        rw [relaxSlot_get, ite_eq_left ⟨rfl, by omega⟩]
        cases (arr[m0]?).join with
        | none => exact ⟨v0, rfl, Nat.le_refl _⟩
        | some old => exact ⟨min old v0, rfl, Nat.min_le_right _ _⟩
      have hstepA : a0 + i * h + h = a0 + (i + 1) * h := by rw [Nat.succ_mul]; omega
      have hstepB : b0 + j * h + h = b0 + (j + 1) * h := by rw [Nat.succ_mul]; omega
      have hnextA : ∀ (hi' : i + 1 ≤ nA), rowA (a0 + i * h + h) = some (F (i + 1)) := by
        intro hi'; rw [hstepA]; exact hA.hval (i + 1) hi'
      have hnextB : ∀ (hj' : j + 1 ≤ nB), rowB (b0 + j * h + h) = some (G (j + 1)) := by
        intro hj'; rw [hstepB]; exact hB.hval (j + 1) hj'
      have hnoneA : i = nA → a0 + (i + 1) * h ≤ top → rowA (a0 + i * h + h) = none := by
        intro heq hle
        rw [hstepA]
        rcases hA.hnone (a0 + (i + 1) * h) hle with h | ⟨q, hq, hqx⟩
        · exact h
        · have hmul : (i + 1) * h = q * h := by omega
          have := Nat.eq_of_mul_eq_mul_right hh hmul
          omega
      have hnoneB : j = nB → b0 + (j + 1) * h ≤ top → rowB (b0 + j * h + h) = none := by
        intro heq hle
        rw [hstepB]
        rcases hB.hnone (b0 + (j + 1) * h) hle with h | ⟨q, hq, hqx⟩
        · exact h
        · have hmul : (j + 1) * h = q * h := by omega
          have := Nat.eq_of_mul_eq_mul_right hh hmul
          omega
      -- Helper to close all three goals given a recursive step `hrec` from `(i', j')` with `i' + j' = i + j + 1`
      have combine_rec : ∀ (res : Array (Option Nat)),
          (∀ m c, m ≤ top → (res[m]?).join = some c →
            (arr'[m]?).join = some c ∨
            ∃ p q, p ≤ nA ∧ q ≤ nB ∧ a0 + p * h + (b0 + q * h) + 1 = m ∧ c = F p + G q + adj) →
          (∀ m c, m ≤ top → (arr'[m]?).join = some c → ∃ c', (res[m]?).join = some c' ∧ c' ≤ c) →
          (∀ p q, p ≤ nA → q ≤ nB → i + j + 1 ≤ p + q →
            let m := a0 + p * h + (b0 + q * h) + 1
            m ≤ top → ∃ c', (res[m]?).join = some c' ∧ c' ≤ F p + G q + adj) →
          (∀ m c, m ≤ top → (res[m]?).join = some c →
            (arr[m]?).join = some c ∨
            ∃ p q, p ≤ nA ∧ q ≤ nB ∧ a0 + p * h + (b0 + q * h) + 1 = m ∧ c = F p + G q + adj) ∧
          (∀ m c, m ≤ top → (arr[m]?).join = some c → ∃ c', (res[m]?).join = some c' ∧ c' ≤ c) ∧
          (∀ p q, p ≤ nA → q ≤ nB → i + j ≤ p + q →
            let m := a0 + p * h + (b0 + q * h) + 1
            m ≤ top → ∃ c', (res[m]?).join = some c' ∧ c' ≤ F p + G q + adj) := by
        intro res hS hM hO
        refine ⟨?_, ?_, ?_⟩
        · intro m c hm hc
          rcases hS m c hm hc with hc' | hpair
          · rcases harr'_sound m c hm hc' with hc0 | ⟨rfl, rfl⟩
            · exact .inl hc0
            · exact .inr ⟨i, j, hi, hj, rfl, rfl⟩
          · exact .inr hpair
        · intro m c hm hc
          obtain ⟨c1, hc1, hle1⟩ := harr'_mono m c hm hc
          obtain ⟨c2, hc2, hle2⟩ := hM m c1 hm hc1
          exact ⟨c2, hc2, Nat.le_trans hle2 hle1⟩
        · intro p q hp hq hpq m hm
          by_cases heq : p + q = i + j
          · have hm_eq : m = m0 := by
              dsimp only [m, m0]
              have h1 : a0 + p * h + (b0 + q * h) + 1 = a0 + b0 + 1 + (p + q) * h := by rw [Nat.add_mul]; omega
              rw [h1, heq, ← hidx_eq]
            have hopt := natConvex_telescope_le hA.hconv hB.hconv hi hj hp hq heq hLeft hRight
            obtain ⟨c1, hc1, hle1⟩ := harr'_hit
            obtain ⟨c2, hc2, hle2⟩ := hM m0 c1 hm0_le hc1
            rw [hm_eq]
            exact ⟨c2, hc2, by dsimp only [v0] at hle1; omega⟩
          · exact hO p q hp hq (by omega) hm
      have hnextA_eq :
          (if a0 + i * h + h ≤ top then rowA (a0 + i * h + h) else none) =
            if i + 1 ≤ nA then some (F (i + 1)) else none := by
        by_cases hi1 : i + 1 ≤ nA
        · have hle : a0 + i * h + h ≤ top := by
            rw [hstepA]
            have := Nat.mul_le_mul_right h hi1
            have := hA.hcap
            omega
          rw [ite_eq_left hle, ite_eq_left hi1, hnextA hi1]
        · rw [ite_eq_right hi1]
          by_cases hle : a0 + i * h + h ≤ top
          · rw [ite_eq_left hle]
            exact hnoneA (by omega) (by rw [← hstepA]; exact hle)
          · rw [ite_eq_right hle]
      have hnextB_eq :
          (if b0 + j * h + h ≤ top then rowB (b0 + j * h + h) else none) =
            if j + 1 ≤ nB then some (G (j + 1)) else none := by
        by_cases hj1 : j + 1 ≤ nB
        · have hle : b0 + j * h + h ≤ top := by
            rw [hstepB]
            have := Nat.mul_le_mul_right h hj1
            have := hB.hcap
            omega
          rw [ite_eq_left hle, ite_eq_left hj1, hnextB hj1]
        · rw [ite_eq_right hj1]
          by_cases hle : b0 + j * h + h ≤ top
          · rw [ite_eq_left hle]
            exact hnoneB (by omega) (by rw [← hstepB]; exact hle)
          · rw [ite_eq_right hle]
      rw [hnextA_eq, hnextB_eq]
      by_cases hi_lt : i + 1 ≤ nA
      · rw [ite_eq_left hi_lt]
        by_cases hj_lt : j + 1 ≤ nB
        · rw [ite_eq_left hj_lt]
          dsimp only
          by_cases hcmp : F (i + 1) + G j ≤ F i + G (j + 1)
          · rw [ite_eq_left hcmp, hstepA]
            have hrec := convStepHGo_spec (adj := adj) hh hA hB fuel (i + 1) j arr' hsz' hi_lt hj
              (by rw [show (i + 1) + j + fuel = i + j + (fuel + 1) by omega]; exact hfuel)
              (fun a ha hj1 => by
                by_cases hae : a = i
                · subst hae; exact hcmp
                · exact hLeft a (by omega) hj1)
              (fun b hb hi1 => by
                have h1 := hRight b hb (by omega)
                have h2 := hA.hconv i (by omega)
                have hF2 : F (i + 1 + 1) = F (i + 2) := rfl
                omega)
            exact combine_rec _ hrec.1 hrec.2.1 (fun p q hp hq hpq hm =>
              hrec.2.2 p q hp hq (by omega) hm)
          · rw [ite_eq_right hcmp, hstepB]
            have hrec := convStepHGo_spec (adj := adj) hh hA hB fuel i (j + 1) arr' hsz' hi hj_lt
              (by rw [show i + (j + 1) + fuel = i + j + (fuel + 1) by omega]; exact hfuel)
              (fun a ha hj1 => by
                have h1 := hLeft a ha (by omega)
                have h2 := hB.hconv j (by omega)
                have hG2 : G (j + 1 + 1) = G (j + 2) := rfl
                omega)
              (fun b hb hi1 => by
                by_cases hbe : b = j
                · subst hbe; omega
                · exact hRight b (by omega) hi1)
            exact combine_rec _ hrec.1 hrec.2.1 (fun p q hp hq hpq hm =>
              hrec.2.2 p q hp hq (by omega) hm)
        · rw [ite_eq_right hj_lt]
          dsimp only
          rw [hstepA]
          have hrec := convStepHGo_spec (adj := adj) hh hA hB fuel (i + 1) j arr' hsz' hi_lt hj
            (by rw [show (i + 1) + j + fuel = i + j + (fuel + 1) by omega]; exact hfuel)
            (fun a ha hj1 => by omega)
            (fun b hb hi1 => by
              have h1 := hRight b hb (by omega)
              have h2 := hA.hconv i (by omega)
              have hF2 : F (i + 1 + 1) = F (i + 2) := rfl
              omega)
          exact combine_rec _ hrec.1 hrec.2.1 (fun p q hp hq hpq hm =>
            hrec.2.2 p q hp hq (by omega) hm)
      · rw [ite_eq_right hi_lt]
        by_cases hj_lt : j + 1 ≤ nB
        · rw [ite_eq_left hj_lt]
          dsimp only
          rw [hstepB]
          have hrec := convStepHGo_spec (adj := adj) hh hA hB fuel i (j + 1) arr' hsz' hi hj_lt
            (by rw [show i + (j + 1) + fuel = i + j + (fuel + 1) by omega]; exact hfuel)
            (fun a ha hj1 => by
              have h1 := hLeft a ha (by omega)
              have h2 := hB.hconv j (by omega)
              have hG2 : G (j + 1 + 1) = G (j + 2) := rfl
              omega)
            (fun b hb hi1 => by omega)
          exact combine_rec _ hrec.1 hrec.2.1 (fun p q hp hq hpq hm =>
            hrec.2.2 p q hp hq (by omega) hm)
        · rw [ite_eq_right hj_lt]
          dsimp only
          exact combine_rec arr' (fun _ _ _ h => .inl h) (fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩)
            (fun p q hp hq hpq _ => by omega)

theorem convStepH_spec {rowA rowB : Nat → Option Nat} {adj top h : Nat}
    (hh : 0 < h)
    (hRowA : (∀ x, x ≤ top → rowA x = none) ∨ ∃ a0 nA F, ConvexGridRow rowA h top a0 nA F)
    (hRowB : (∀ x, x ≤ top → rowB x = none) ∨ ∃ b0 nB G, ConvexGridRow rowB h top b0 nB G)
    (arr : Array (Option Nat)) (hsz : arr.size = top + 1) :
    let res := convStepH rowA rowB adj top h arr
    (∀ m c, m ≤ top → (res[m]?).join = some c →
      (arr[m]?).join = some c ∨
      ∃ i j va vb, i + j + 1 = m ∧ rowA i = some va ∧ rowB j = some vb ∧ c = va + vb + adj) ∧
    (∀ m c, m ≤ top → (arr[m]?).join = some c → ∃ c', (res[m]?).join = some c' ∧ c' ≤ c) ∧
    (∀ i j va vb, i + j + 1 ≤ top → rowA i = some va → rowB j = some vb →
      ∃ c', (res[i + j + 1]?).join = some c' ∧ c' ≤ va + vb + adj) := by
  unfold convStepH
  rcases hRowA with hAnone | ⟨a0, nA, F, hA⟩
  · have hfA : firstFiniteGo rowA 0 (min (h + 1) (top + 1)) = none := by
      cases hEq : firstFiniteGo rowA 0 (min (h + 1) (top + 1)) with
      | none => rfl
      | some x0 =>
        obtain ⟨_, hxlt, hxsome, _⟩ := (firstFiniteGo_spec rowA (min (h + 1) (top + 1)) 0).1 x0 hEq
        rw [hAnone x0 (by omega)] at hxsome; cases hxsome
    rw [hfA]
    refine ⟨fun _ _ _ hc => .inl hc, fun _ _ _ hc => ⟨_, hc, Nat.le_refl _⟩, ?_⟩
    intro i j va vb hle hri _
    rw [hAnone i (by omega)] at hri; cases hri
  · rcases hRowB with hBnone | ⟨b0, nB, G, hB⟩
    · have hfB : firstFiniteGo rowB 0 (min (h + 1) (top + 1)) = none := by
        cases hEq : firstFiniteGo rowB 0 (min (h + 1) (top + 1)) with
        | none => rfl
        | some x0 =>
          obtain ⟨_, hxlt, hxsome, _⟩ := (firstFiniteGo_spec rowB (min (h + 1) (top + 1)) 0).1 x0 hEq
          rw [hBnone x0 (by omega)] at hxsome; cases hxsome
      rw [hfB]
      cases firstFiniteGo rowA 0 (min (h + 1) (top + 1)) <;>
        exact ⟨fun _ _ _ hc => .inl hc, fun _ _ _ hc => ⟨_, hc, Nat.le_refl _⟩,
          fun i j va vb hle _ hrj => by rw [hBnone j (by omega)] at hrj; cases hrj⟩
    · have hfA : firstFiniteGo rowA 0 (min (h + 1) (top + 1)) = some a0 := by
        have ha0_le : a0 ≤ top := by have := hA.hcap; omega
        cases hEq : firstFiniteGo rowA 0 (min (h + 1) (top + 1)) with
        | none =>
          have hno := (firstFiniteGo_spec rowA (min (h + 1) (top + 1)) 0).2 hEq a0 (Nat.zero_le _)
            (by have := hA.ha0; omega)
          have hval := hA.hval 0 (Nat.zero_le _)
          simp only [Nat.zero_mul, Nat.add_zero] at hval
          rw [hno] at hval; cases hval
        | some x0 =>
          obtain ⟨_, hxlt, hxsome, hxmin⟩ :=
            (firstFiniteGo_spec rowA (min (h + 1) (top + 1)) 0).1 x0 hEq
          rcases hA.hnone x0 (by omega) with hno | ⟨p, hp, hpx⟩
          · rw [hno] at hxsome; cases hxsome
          · have hxa : a0 ≤ x0 := by omega
            have hax : x0 ≤ a0 := by
              by_cases hlt : a0 < x0
              · have hno := hxmin a0 (Nat.zero_le _) hlt
                have hval := hA.hval 0 (Nat.zero_le _)
                simp only [Nat.zero_mul, Nat.add_zero] at hval
                rw [hno] at hval; cases hval
              · omega
            congr 1; omega
      have hfB : firstFiniteGo rowB 0 (min (h + 1) (top + 1)) = some b0 := by
        have hb0_le : b0 ≤ top := by have := hB.hcap; omega
        cases hEq : firstFiniteGo rowB 0 (min (h + 1) (top + 1)) with
        | none =>
          have hno := (firstFiniteGo_spec rowB (min (h + 1) (top + 1)) 0).2 hEq b0 (Nat.zero_le _)
            (by have := hB.ha0; omega)
          have hval := hB.hval 0 (Nat.zero_le _)
          simp only [Nat.zero_mul, Nat.add_zero] at hval
          rw [hno] at hval; cases hval
        | some x0 =>
          obtain ⟨_, hxlt, hxsome, hxmin⟩ :=
            (firstFiniteGo_spec rowB (min (h + 1) (top + 1)) 0).1 x0 hEq
          rcases hB.hnone x0 (by omega) with hno | ⟨q, hq, hqx⟩
          · rw [hno] at hxsome; cases hxsome
          · have hxb : b0 ≤ x0 := by omega
            have hbx : x0 ≤ b0 := by
              by_cases hlt : b0 < x0
              · have hno := hxmin b0 (Nat.zero_le _) hlt
                have hval := hB.hval 0 (Nat.zero_le _)
                simp only [Nat.zero_mul, Nat.add_zero] at hval
                rw [hno] at hval; cases hval
              · omega
            congr 1; omega
      rw [hfA, hfB]
      have hfuel : top < a0 + b0 + 1 + (0 + 0 + (top + 1)) * h := by
        simp only [Nat.zero_add]
        have := Nat.le_mul_of_pos_right (top + 1) hh; omega
      have hspec := convStepHGo_spec (adj := adj) hh hA hB (top + 1) 0 0 arr hsz (Nat.zero_le _) (Nat.zero_le _)
        hfuel (fun _ ha _ => by omega) (fun _ hb _ => by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at hspec
      refine ⟨?_, hspec.2.1, ?_⟩
      · intro m c hm hc
        rcases hspec.1 m c hm hc with h0 | ⟨p, q, hp, hq, hsum, rfl⟩
        · exact .inl h0
        · exact .inr ⟨a0 + p * h, b0 + q * h, F p, G q, hsum, hA.hval p hp, hB.hval q hq, rfl⟩
      · intro i j va vb hle hri hrj
        rcases hA.hnone i (by omega) with hno | ⟨p, hp, rfl⟩
        · rw [hno] at hri; cases hri
        · rcases hB.hnone j (by omega) with hno | ⟨q, hq, rfl⟩
          · rw [hno] at hrj; cases hrj
          · have hva : va = F p := by rw [hA.hval p hp] at hri; injection hri with e; exact e.symm
            have hvb : vb = G q := by rw [hB.hval q hq] at hrj; injection hrj with e; exact e.symm
            subst hva; subst hvb
            exact hspec.2.2 p q hp hq (Nat.zero_le _) hle

/-! ### 3. Linear-time `fastChildRow` and `fastFinish` (`O_k(M)` single-node DP) -/

/-- Relax `arr[m]` with `base + row m` for every `m < rem`. -/
def relaxShiftGo (row : Nat → Option Nat) (base : Nat) :
    Nat → Array (Option Nat) → Array (Option Nat)
  | 0, arr => arr
  | m + 1, arr =>
      let arr' := relaxShiftGo row base m arr
      match row m with
      | some v => relaxSlot arr' m (base + v)
      | none => arr'

theorem relaxShiftGo_size (row : Nat → Option Nat) (base : Nat) :
    ∀ (rem : Nat) (arr : Array (Option Nat)), (relaxShiftGo row base rem arr).size = arr.size
  | 0, _ => rfl
  | m + 1, arr => by
    unfold relaxShiftGo
    cases row m with
    | none => exact relaxShiftGo_size row base m arr
    | some v => rw [relaxSlot_size, relaxShiftGo_size]

theorem relaxShiftGo_spec (row : Nat → Option Nat) (base : Nat) :
    ∀ (rem : Nat) (arr : Array (Option Nat)),
      rem ≤ arr.size →
      let res := relaxShiftGo row base rem arr
      (∀ m c, m < arr.size → (res[m]?).join = some c →
        (arr[m]?).join = some c ∨ (m < rem ∧ ∃ v, row m = some v ∧ c = base + v)) ∧
      (∀ m c, m < arr.size → (arr[m]?).join = some c → ∃ c', (res[m]?).join = some c' ∧ c' ≤ c) ∧
      (∀ m v, m < rem → row m = some v → ∃ c', (res[m]?).join = some c' ∧ c' ≤ base + v)
  | 0, arr, _ =>
      ⟨fun _ _ _ h => .inl h, fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩, fun _ _ h => by omega⟩
  | rem + 1, arr, hrem => by
    have hrec := relaxShiftGo_spec row base rem arr (by omega)
    have hsz : (relaxShiftGo row base rem arr).size = arr.size := relaxShiftGo_size ..
    unfold relaxShiftGo
    cases hrow : row rem with
    | none =>
      refine ⟨?_, hrec.2.1, ?_⟩
      · intro m c hm hc
        rcases hrec.1 m c hm hc with h | ⟨hlt, v, hv, rfl⟩
        · exact .inl h
        · exact .inr ⟨by omega, v, hv, rfl⟩
      · intro m v hm hv
        by_cases he : m = rem
        · subst he; rw [hrow] at hv; cases hv
        · exact hrec.2.2 m v (by omega) hv
    | some v0 =>
      dsimp only
      refine ⟨?_, ?_, ?_⟩
      · intro m c hm hc
        rw [relaxSlot_get] at hc
        by_cases he : m = rem
        · subst m
          rw [ite_eq_left ⟨rfl, by omega⟩] at hc
          injection hc with hc'
          cases hcur : ((relaxShiftGo row base rem arr)[rem]?).join with
          | none =>
            rw [hcur] at hc'; dsimp only at hc'; exact .inr ⟨by omega, v0, hrow, hc'.symm⟩
          | some old =>
            rw [hcur] at hc'; dsimp only at hc'
            by_cases hle : old ≤ base + v0
            · rw [Nat.min_eq_left hle] at hc'
              rcases hrec.1 rem old hm hcur with h0 | ⟨hlt, v, hv, hEq⟩
              · exact .inl (by rw [← hc']; exact h0)
              · exact .inr ⟨by omega, v, hv, by omega⟩
            · rw [Nat.min_eq_right (by omega)] at hc'
              exact .inr ⟨by omega, v0, hrow, hc'.symm⟩
        · rw [ite_eq_right (by omega : ¬ (m = rem ∧ rem < (relaxShiftGo row base rem arr).size))] at hc
          rcases hrec.1 m c hm hc with h0 | ⟨hlt, v, hv, hEq⟩
          · exact .inl h0
          · exact .inr ⟨by omega, v, hv, hEq⟩
      · intro m c hm hc
        obtain ⟨c1, hc1, hle1⟩ := hrec.2.1 m c hm hc
        rw [relaxSlot_get]
        by_cases he : m = rem
        · subst m
          rw [ite_eq_left ⟨rfl, by omega⟩, hc1]
          exact ⟨min c1 (base + v0), rfl, Nat.le_trans (Nat.min_le_left _ _) hle1⟩
        · rw [ite_eq_right (by omega : ¬ (m = rem ∧ rem < (relaxShiftGo row base rem arr).size))]
          exact ⟨c1, hc1, hle1⟩
      · intro m v hm hv
        rw [relaxSlot_get]
        by_cases he : m = rem
        · subst m
          rw [hrow] at hv; injection hv with hv'; subst hv'
          rw [ite_eq_left ⟨rfl, by omega⟩]
          cases ((relaxShiftGo row base rem arr)[rem]?).join with
          | none => exact ⟨base + v0, rfl, Nat.le_refl _⟩
          | some old => exact ⟨min old (base + v0), rfl, Nat.min_le_right _ _⟩
        · rw [ite_eq_right (by omega : ¬ (m = rem ∧ rem < (relaxShiftGo row base rem arr).size))]
          exact hrec.2.2 m v (by omega) hv

/-- Loop `u = 0 .. rem - 1` of Case-(b) internal root merges (`u + v = k - 1`) via `convStepH`. -/
def fastChildMidGo (A B : MemTable) (k x top l r : Nat) :
    Nat → Array (Option Nat) → Array (Option Nat)
  | 0, arr => arr
  | u + 1, arr =>
      let arr' := fastChildMidGo A B k x top l r u arr
      convStepH (fun i => A.get l i u) (fun j => B.get (k - 1 - u) j r) x top (k - 1) arr'

/-- Loop `t = 0 .. rem - 1` of Case-(b) left-root merges (`A.get t 0 0 + B.get (l-1-t) m r + x`). -/
def fastChildLeftGo (A B : MemTable) (x top l r : Nat) :
    Nat → Array (Option Nat) → Array (Option Nat)
  | 0, arr => arr
  | t + 1, arr =>
      let arr' := fastChildLeftGo A B x top l r t arr
      match A.get t 0 0 with
      | some ca => relaxShiftGo (fun m => B.get (l - 1 - t) m r) (ca + x) (top + 1) arr'
      | none => arr'

/-- Loop `t = 0 .. rem - 1` of Case-(b) right-root merges (`A.get l m t + B.get 0 0 (r-1-t) + x`). -/
def fastChildRightGo (A B : MemTable) (x top l r : Nat) :
    Nat → Array (Option Nat) → Array (Option Nat)
  | 0, arr => arr
  | t + 1, arr =>
      let arr' := fastChildRightGo A B x top l r t arr
      match B.get 0 0 (r - 1 - t) with
      | some cb => relaxShiftGo (fun m => A.get l m t) (cb + x) (top + 1) arr'
      | none => arr'

/-- Compute `min { c | Child w k a b p l m r c }` for all `m ≤ top` in `O(k * top)` time! -/
def fastChildRow (A B : MemTable) (k x top l r : Nat) : Array (Option Nat) :=
  let arr0 := Array.replicate (top + 1) none
  let arr1 := convStepH (fun i => A.get l i 0) (fun j => B.get 0 j r) 0 top (k - 1) arr0
  let arr2 := fastChildMidGo A B k x top l r k arr1
  let arr3 := fastChildLeftGo A B x top l r l arr2
  fastChildRightGo A B x top l r r arr3

private theorem fastChildMidGo_size (A B : MemTable) (k x top l r : Nat) :
    ∀ (rem : Nat) (arr : Array (Option Nat)),
      (fastChildMidGo A B k x top l r rem arr).size = arr.size
  | 0, _ => rfl
  | u + 1, arr => by
    unfold fastChildMidGo
    rw [convStepH_size, fastChildMidGo_size]

private theorem fastChildLeftGo_size (A B : MemTable) (x top l r : Nat) :
    ∀ (rem : Nat) (arr : Array (Option Nat)),
      (fastChildLeftGo A B x top l r rem arr).size = arr.size
  | 0, _ => rfl
  | t + 1, arr => by
    unfold fastChildLeftGo
    cases A.get t 0 0 with
    | none => exact fastChildLeftGo_size ..
    | some ca => rw [relaxShiftGo_size, fastChildLeftGo_size]

private theorem fastChildRightGo_size (A B : MemTable) (x top l r : Nat) :
    ∀ (rem : Nat) (arr : Array (Option Nat)),
      (fastChildRightGo A B x top l r rem arr).size = arr.size
  | 0, _ => rfl
  | t + 1, arr => by
    unfold fastChildRightGo
    cases B.get 0 0 (r - 1 - t) with
    | none => exact fastChildRightGo_size ..
    | some cb => rw [relaxShiftGo_size, fastChildRightGo_size]

theorem fastChildRow_size (A B : MemTable) (k x top l r : Nat) :
    (fastChildRow A B k x top l r).size = top + 1 := by
  unfold fastChildRow
  rw [fastChildRightGo_size, fastChildLeftGo_size, fastChildMidGo_size, convStepH_size,
      Array.size_replicate]

private def JoinCost (w : Nat → Nat) (k a b p l i u v j r x c : Nat) : Prop :=
  HasForest w k a p l i u ∧ HasForest w k (p + 1) b v j r ∧
  c = optForest w k a p l i u + x + optForest w k (p + 1) b v j r

private theorem fastChildMidGo_spec {w : Nat → Nat} {k a b p top l r : Nat} {A B : MemTable}
    (hk : 3 ≤ k) (hl : l < k) (hr : r < k)
    (hA : PrefixClean w k a p top A.get) (hB : PrefixClean w k (p + 1) b top B.get) :
    ∀ (rem : Nat), rem ≤ k → ∀ (arr : Array (Option Nat)), arr.size = top + 1 →
      let res := fastChildMidGo A B k (w p) top l r rem arr
      (∀ m c, m ≤ top → (res[m]?).join = some c →
        (arr[m]?).join = some c ∨ Child w k a b p l m r c) ∧
      (∀ m c, m ≤ top → (arr[m]?).join = some c → ∃ c', (res[m]?).join = some c' ∧ c' ≤ c) ∧
      (∀ m i j u v c, m ≤ top → 0 < m → i + j = m - 1 → u < rem → u + v = k - 1 →
        JoinCost w k a b p l i u v j r (w p) c →
        ∃ c', (res[m]?).join = some c' ∧ c' ≤ c)
  | 0, _, arr, _ =>
      ⟨fun _ _ _ h => .inl h, fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩, fun _ _ _ _ _ _ _ _ _ hu => by omega⟩
  | u + 1, hrem, arr, hsz => by
    have hrec := fastChildMidGo_spec hk hl hr hA hB u (by omega) arr hsz
    have hsz1 : (fastChildMidGo A B k (w p) top l r u arr).size = top + 1 := by
      rw [fastChildMidGo_size, hsz]
    unfold fastChildMidGo
    dsimp only
    have hconv := convStepH_spec (adj := w p) (top := top) (h := k - 1) (by omega)
      (prefixClean_to_gridRow hk hl (by omega : u < k) hA)
      (prefixClean_to_gridRow hk (by omega : k - 1 - u < k) hr hB)
      (fastChildMidGo A B k (w p) top l r u arr) hsz1
    refine ⟨?_, ?_, ?_⟩
    · intro m c hm hc
      rcases hconv.1 m c hm hc with hc1 | ⟨i, j, va, vb, hij, hva, hvb, rfl⟩
      · exact hrec.1 m c hm hc1
      · right
        obtain ⟨hfa, rfl⟩ := (hA l i u hl (by omega) (by omega) va).mp hva
        obtain ⟨hfb, rfl⟩ := (hB (k - 1 - u) j r (by omega) hr (by omega) vb).mp hvb
        exact .inr (.inl ⟨by omega, i, j, u, k - 1 - u, by omega, by omega,
          hfa, hfb, by omega⟩)
    · intro m c hm hc
      obtain ⟨c1, hc1, hle1⟩ := hrec.2.1 m c hm hc
      obtain ⟨c2, hc2, hle2⟩ := hconv.2.1 m c1 hm hc1
      exact ⟨c2, hc2, Nat.le_trans hle2 hle1⟩
    · intro m i j u' v c hm hmp hij hu'lt huv hcomb
      by_cases heq : u' = u
      · subst u'
        obtain ⟨hfa, hfb, rfl⟩ := hcomb
        have hv_eq : v = k - 1 - u := by omega
        subst v
        have hva := (hA l i u hl (by omega) (by omega) (optForest w k a p l i u)).mpr ⟨hfa, rfl⟩
        have hvb := (hB (k - 1 - u) j r (by omega) hr (by omega)
          (optForest w k (p + 1) b (k - 1 - u) j r)).mpr ⟨hfb, rfl⟩
        have hm_eq : i + j + 1 = m := by omega
        obtain ⟨c', hc', hle⟩ := hconv.2.2 i j _ _ (by omega) hva hvb
        rw [hm_eq] at hc'
        exact ⟨c', hc', by omega⟩
      · obtain ⟨c1, hc1, hle1⟩ := hrec.2.2 m i j u' v c hm hmp hij (by omega) huv hcomb
        obtain ⟨c2, hc2, hle2⟩ := hconv.2.1 m c1 hm hc1
        exact ⟨c2, hc2, Nat.le_trans hle2 hle1⟩

private theorem fastChildLeftGo_spec {w : Nat → Nat} {k a b p top l r : Nat} {A B : MemTable}
    (hk : 3 ≤ k) (hl : l < k) (hr : r < k)
    (hA : PrefixClean w k a p top A.get) (hB : PrefixClean w k (p + 1) b top B.get) :
    ∀ (rem : Nat), rem ≤ l → ∀ (arr : Array (Option Nat)), arr.size = top + 1 →
      let res := fastChildLeftGo A B (w p) top l r rem arr
      (∀ m c, m ≤ top → (res[m]?).join = some c →
        (arr[m]?).join = some c ∨ Child w k a b p l m r c) ∧
      (∀ m c, m ≤ top → (arr[m]?).join = some c → ∃ c', (res[m]?).join = some c' ∧ c' ≤ c) ∧
      (∀ m t c, m ≤ top → t < rem →
        JoinCost w k a b p t 0 0 (l - 1 - t) m r (w p) c →
        ∃ c', (res[m]?).join = some c' ∧ c' ≤ c)
  | 0, _, arr, _ =>
      ⟨fun _ _ _ h => .inl h, fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩, fun _ _ _ _ ht => by omega⟩
  | t + 1, hrem, arr, hsz => by
    have hrec := fastChildLeftGo_spec hk hl hr hA hB t (by omega) arr hsz
    have hsz1 : (fastChildLeftGo A B (w p) top l r t arr).size = top + 1 := by
      rw [fastChildLeftGo_size, hsz]
    unfold fastChildLeftGo
    cases hca : A.get t 0 0 with
    | none =>
      refine ⟨hrec.1, hrec.2.1, fun m t' c hm ht' hcomb => ?_⟩
      by_cases he : t' = t
      · subst t'
        obtain ⟨hfa, _, _⟩ := hcomb
        have hsome := (hA t 0 0 (by omega) (by omega) (Nat.zero_le _) (optForest w k a p t 0 0)).mpr ⟨hfa, rfl⟩
        rw [hca] at hsome; cases hsome
      · exact hrec.2.2 m t' c hm (by omega) hcomb
    | some ca =>
      dsimp only
      obtain ⟨hfa, rfl⟩ := (hA t 0 0 (by omega) (by omega) (Nat.zero_le _) ca).mp hca
      have hsh := relaxShiftGo_spec (fun m => B.get (l - 1 - t) m r)
        (optForest w k a p t 0 0 + w p) (top + 1)
        (fastChildLeftGo A B (w p) top l r t arr) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro m c hm hc
        rcases hsh.1 m c (by omega) hc with hc1 | ⟨_, cb, hcb, rfl⟩
        · exact hrec.1 m c hm hc1
        · right
          obtain ⟨hfb, rfl⟩ := (hB (l - 1 - t) m r (by omega) hr hm cb).mp hcb
          exact .inr (.inr (.inl ⟨t, by omega, hfa, hfb, by omega⟩))
      · intro m c hm hc
        obtain ⟨c1, hc1, hle1⟩ := hrec.2.1 m c hm hc
        obtain ⟨c2, hc2, hle2⟩ := hsh.2.1 m c1 (by omega) hc1
        exact ⟨c2, hc2, Nat.le_trans hle2 hle1⟩
      · intro m t' c hm ht' hcomb
        by_cases he : t' = t
        · subst t'
          obtain ⟨_, hfb, rfl⟩ := hcomb
          have hcb := (hB (l - 1 - t) m r (by omega) hr hm
            (optForest w k (p + 1) b (l - 1 - t) m r)).mpr ⟨hfb, rfl⟩
          obtain ⟨c', hc', hle⟩ := hsh.2.2 m _ (by omega) hcb
          exact ⟨c', hc', by omega⟩
        · obtain ⟨c1, hc1, hle1⟩ := hrec.2.2 m t' c hm (by omega) hcomb
          obtain ⟨c2, hc2, hle2⟩ := hsh.2.1 m c1 (by omega) hc1
          exact ⟨c2, hc2, Nat.le_trans hle2 hle1⟩

private theorem fastChildRightGo_spec {w : Nat → Nat} {k a b p top l r : Nat} {A B : MemTable}
    (hk : 3 ≤ k) (hl : l < k) (hr : r < k)
    (hA : PrefixClean w k a p top A.get) (hB : PrefixClean w k (p + 1) b top B.get) :
    ∀ (rem : Nat), rem ≤ r → ∀ (arr : Array (Option Nat)), arr.size = top + 1 →
      let res := fastChildRightGo A B (w p) top l r rem arr
      (∀ m c, m ≤ top → (res[m]?).join = some c →
        (arr[m]?).join = some c ∨ Child w k a b p l m r c) ∧
      (∀ m c, m ≤ top → (arr[m]?).join = some c → ∃ c', (res[m]?).join = some c' ∧ c' ≤ c) ∧
      (∀ m t c, m ≤ top → t < rem →
        JoinCost w k a b p l m t 0 0 (r - 1 - t) (w p) c →
        ∃ c', (res[m]?).join = some c' ∧ c' ≤ c)
  | 0, _, arr, _ =>
      ⟨fun _ _ _ h => .inl h, fun _ _ _ h => ⟨_, h, Nat.le_refl _⟩, fun _ _ _ _ ht => by omega⟩
  | t + 1, hrem, arr, hsz => by
    have hrec := fastChildRightGo_spec hk hl hr hA hB t (by omega) arr hsz
    have hsz1 : (fastChildRightGo A B (w p) top l r t arr).size = top + 1 := by
      rw [fastChildRightGo_size, hsz]
    unfold fastChildRightGo
    cases hcb : B.get 0 0 (r - 1 - t) with
    | none =>
      refine ⟨hrec.1, hrec.2.1, fun m t' c hm ht' hcomb => ?_⟩
      by_cases he : t' = t
      · subst t'
        obtain ⟨_, hfb, _⟩ := hcomb
        have hsome := (hB 0 0 (r - 1 - t) (by omega) (by omega) (Nat.zero_le _)
          (optForest w k (p + 1) b 0 0 (r - 1 - t))).mpr ⟨hfb, rfl⟩
        rw [hcb] at hsome; cases hsome
      · exact hrec.2.2 m t' c hm (by omega) hcomb
    | some cb =>
      dsimp only
      obtain ⟨hfb, rfl⟩ := (hB 0 0 (r - 1 - t) (by omega) (by omega) (Nat.zero_le _) cb).mp hcb
      have hsh := relaxShiftGo_spec (fun m => A.get l m t)
        (optForest w k (p + 1) b 0 0 (r - 1 - t) + w p) (top + 1)
        (fastChildRightGo A B (w p) top l r t arr) (by omega)
      refine ⟨?_, ?_, ?_⟩
      · intro m c hm hc
        rcases hsh.1 m c (by omega) hc with hc1 | ⟨_, ca, hca, rfl⟩
        · exact hrec.1 m c hm hc1
        · right
          obtain ⟨hfa, rfl⟩ := (hA l m t hl (by omega) hm ca).mp hca
          exact .inr (.inr (.inr ⟨t, by omega, hfa, hfb, by omega⟩))
      · intro m c hm hc
        obtain ⟨c1, hc1, hle1⟩ := hrec.2.1 m c hm hc
        obtain ⟨c2, hc2, hle2⟩ := hsh.2.1 m c1 (by omega) hc1
        exact ⟨c2, hc2, Nat.le_trans hle2 hle1⟩
      · intro m t' c hm ht' hcomb
        by_cases he : t' = t
        · subst t'
          obtain ⟨hfa, _, rfl⟩ := hcomb
          have hca := (hA l m t hl (by omega) hm (optForest w k a p l m t)).mpr ⟨hfa, rfl⟩
          obtain ⟨c', hc', hle⟩ := hsh.2.2 m _ (by omega) hca
          exact ⟨c', hc', by omega⟩
        · obtain ⟨c1, hc1, hle1⟩ := hrec.2.2 m t' c hm (by omega) hcomb
          obtain ⟨c2, hc2, hle2⟩ := hsh.2.1 m c1 (by omega) hc1
          exact ⟨c2, hc2, Nat.le_trans hle2 hle1⟩

theorem fastChildRow_spec {w : Nat → Nat} {k a b p top l r : Nat} {A B : MemTable}
    (hk : 3 ≤ k) (hl : l < k) (hr : r < k)
    (hA : PrefixClean w k a p top A.get) (hB : PrefixClean w k (p + 1) b top B.get) :
    let arr := fastChildRow A B k (w p) top l r
    (∀ m c, m ≤ top → (arr[m]?).join = some c → Child w k a b p l m r c) ∧
    (∀ m c, m ≤ top → Child w k a b p l m r c → ∃ c', (arr[m]?).join = some c' ∧ c' ≤ c) := by
  unfold fastChildRow
  let arr0 : Array (Option Nat) := Array.replicate (top + 1) none
  let arr1 := convStepH (fun i => A.get l i 0) (fun j => B.get 0 j r) 0 top (k - 1) arr0
  let arr2 := fastChildMidGo A B k (w p) top l r k arr1
  let arr3 := fastChildLeftGo A B (w p) top l r l arr2
  have h0_sz : arr0.size = top + 1 := Array.size_replicate
  have h0_none : ∀ (m : Nat), (arr0[m]?).join = none := by
    intro m
    dsimp only [arr0]
    by_cases hm : m < top + 1
    · simp [hm]
    · rw [Array.getElem?_eq_none (by rw [Array.size_replicate]; omega)]; rfl
  have h1 := convStepH_spec (adj := 0) (top := top) (h := k - 1) (by omega)
    (prefixClean_to_gridRow hk hl (by omega : 0 < k) hA)
    (prefixClean_to_gridRow hk (by omega : 0 < k) hr hB)
    arr0 h0_sz
  have h1_sz : arr1.size = top + 1 := by dsimp only [arr1]; rw [convStepH_size, h0_sz]
  have h2 := fastChildMidGo_spec hk hl hr hA hB k (Nat.le_refl _) arr1 h1_sz
  have h2_sz : arr2.size = top + 1 := by dsimp only [arr2]; rw [fastChildMidGo_size, h1_sz]
  have h3 := fastChildLeftGo_spec hk hl hr hA hB l (Nat.le_refl _) arr2 h2_sz
  have h3_sz : arr3.size = top + 1 := by dsimp only [arr3]; rw [fastChildLeftGo_size, h2_sz]
  have h4 := fastChildRightGo_spec hk hl hr hA hB r (Nat.le_refl _) arr3 h3_sz
  refine ⟨?_, ?_⟩
  · intro m c hm hc
    rcases h4.1 m c hm hc with hc3 | hch
    · rcases h3.1 m c hm hc3 with hc2 | hch
      · rcases h2.1 m c hm hc2 with hc1 | hch
        · rcases h1.1 m c hm hc1 with hc0 | ⟨i, j, va, vb, hij, hva, hvb, rfl⟩
          · rw [h0_none] at hc0; cases hc0
          · obtain ⟨hfa, rfl⟩ := (hA l i 0 hl (by omega) (by omega) va).mp hva
            obtain ⟨hfb, rfl⟩ := (hB 0 j r (by omega) hr (by omega) vb).mp hvb
            exact .inl ⟨by omega, i, j, by omega, hfa, hfb, by omega⟩
        · exact hch
      · exact hch
    · exact hch
  · intro m c hm hch
    rcases hch with ⟨hmp, i, j, hij, hfa, hfb, rfl⟩ |
        ⟨hmp, i, j, u, v, hij, huv, hcomb⟩ | ⟨t, ht, hcomb⟩ | ⟨t, ht, hcomb⟩
    · have hva := (hA l i 0 hl (by omega) (by omega) (optForest w k a p l i 0)).mpr ⟨hfa, rfl⟩
      have hvb := (hB 0 j r (by omega) hr (by omega) (optForest w k (p + 1) b 0 j r)).mpr ⟨hfb, rfl⟩
      obtain ⟨c1, hc1, hle1⟩ := h1.2.2 i j _ _ (by omega) hva hvb
      rw [show i + j + 1 = m by omega] at hc1
      obtain ⟨c2, hc2, hle2⟩ := h2.2.1 m c1 hm hc1
      obtain ⟨c3, hc3, hle3⟩ := h3.2.1 m c2 hm hc2
      obtain ⟨c4, hc4, hle4⟩ := h4.2.1 m c3 hm hc3
      exact ⟨c4, hc4, by omega⟩
    · obtain ⟨c2, hc2, hle2⟩ := h2.2.2 m i j u v c hm hmp hij (by omega) huv hcomb
      obtain ⟨c3, hc3, hle3⟩ := h3.2.1 m c2 hm hc2
      obtain ⟨c4, hc4, hle4⟩ := h4.2.1 m c3 hm hc3
      exact ⟨c4, hc4, by omega⟩
    · obtain ⟨c3, hc3, hle3⟩ := h3.2.2 m t c hm ht hcomb
      obtain ⟨c4, hc4, hle4⟩ := h4.2.1 m c3 hm hc3
      exact ⟨c4, hc4, by omega⟩
    · exact h4.2.2 m t c hm ht hcomb

/-- Combine two optional costs by taking their minimum. -/
def minOpt : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

/-- Backward pass over `m = rem, ..., 1` relaxing `(0, m, 0)` with Case-(a) `W + row0[k * m]`. -/
def relaxZeroExpandGo (k W R : Nat) : Nat → Array (Option Nat) → Array (Option Nat)
  | 0, arr => arr
  | m + 1, arr =>
      let arr' :=
        if m + 1 ≤ R then
          match (arr[k * (m + 1)]?).join with
          | some v => relaxSlot arr (m + 1) (W + v)
          | none => arr
        else arr
      relaxZeroExpandGo k W R m arr'

private theorem relaxZeroExpandGo_size (k W R : Nat) :
    ∀ (rem : Nat) (arr : Array (Option Nat)), (relaxZeroExpandGo k W R rem arr).size = arr.size
  | 0, _ => rfl
  | m + 1, arr => by
    unfold relaxZeroExpandGo
    dsimp only
    split
    · cases (arr[k * (m + 1)]?).join with
      | none => exact relaxZeroExpandGo_size ..
      | some v => rw [relaxZeroExpandGo_size, relaxSlot_size]
    · exact relaxZeroExpandGo_size ..

private theorem relaxZeroExpandGo_gt (k W R : Nat) :
    ∀ (rem : Nat) (arr : Array (Option Nat)) (m : Nat),
      rem < m → ((relaxZeroExpandGo k W R rem arr)[m]?).join = (arr[m]?).join
  | 0, _, _, _ => rfl
  | r + 1, arr, m, hrm => by
    unfold relaxZeroExpandGo
    dsimp only
    rw [relaxZeroExpandGo_gt k W R r _ m (by omega)]
    split
    · cases (arr[k * (r + 1)]?).join with
      | none => rfl
      | some v =>
        rw [relaxSlot_get, ite_eq_right (by omega : ¬ (m = r + 1 ∧ r + 1 < arr.size))]
    · rfl

private theorem relaxZeroExpandGo_zero (k W R : Nat) :
    ∀ (rem : Nat) (arr : Array (Option Nat)),
      ((relaxZeroExpandGo k W R rem arr)[0]?).join = (arr[0]?).join
  | 0, _ => rfl
  | r + 1, arr => by
    unfold relaxZeroExpandGo
    dsimp only
    rw [relaxZeroExpandGo_zero k W R r _]
    split
    · cases (arr[k * (r + 1)]?).join with
      | none => rfl
      | some v =>
        rw [relaxSlot_get, ite_eq_right (by omega : ¬ (0 = r + 1 ∧ r + 1 < arr.size))]
    · rfl

private theorem relaxZeroExpandGo_exact {w : Nat → Nat} {k a b p top : Nat}
    (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b)
    (hp : ∀ i, a ≤ i → i < b → w i ≤ w p)
    (hz : w p = 0 → p = a)
    (htop_le : top ≤ b - a)
    (hcap : min (b - a) (k * ratio (rangeSum w a (b - a)) (w p) + 2 * (k - 1)) ≤ top) :
    ∀ (rem : Nat) (arr : Array (Option Nat)),
      arr.size = top + 1 →
      rem ≤ top →
      (∀ m c, m ≤ rem → (arr[m]?).join = some c → Child w k a b p 0 m 0 c) →
      (∀ m c, m ≤ rem → Child w k a b p 0 m 0 c → ∃ c', (arr[m]?).join = some c' ∧ c' ≤ c) →
      (∀ m, rem < m → m ≤ top → Cell w k a b 0 m 0 (arr[m]?).join) →
      ∀ m, 0 < m → m ≤ top →
        Cell w k a b 0 m 0 ((relaxZeroExpandGo k (rangeSum w a (b - a)) (ratio (rangeSum w a (b - a)) (w p)) rem arr)[m]?).join
  | 0, arr, _, _, _, _, hHi, m, hmpos, hmle => hHi m (by omega) hmle
  | r + 1, arr, hsz, hrem, hS, hC, hHi, m, hmpos, hmle => by
    let W := rangeSum w a (b - a)
    let R := ratio W (w p)
    let arr' :=
      if r + 1 ≤ R then
        match (arr[k * (r + 1)]?).join with
        | some v => relaxSlot arr (r + 1) (W + v)
        | none => arr
      else arr
    have hsz' : arr'.size = top + 1 := by
      dsimp only [arr']
      split
      · cases (arr[k * (r + 1)]?).join with
        | none => exact hsz
        | some v => rw [relaxSlot_size, hsz]
      · exact hsz
    have harr'_ne : ∀ m', m' ≠ r + 1 → (arr'[m']?).join = (arr[m']?).join := by
      intro m' hne
      dsimp only [arr']
      split
      · cases (arr[k * (r + 1)]?).join with
        | none => rfl
        | some v => rw [relaxSlot_get, ite_eq_right (by omega)]
      · rfl
    have hcell_r1 : Cell w k a b 0 (r + 1) 0 (arr'[r + 1]?).join := by
      have hkm_gt : r + 1 < k * (r + 1) := by
        have := Nat.mul_le_mul_right (r + 1) hk; omega
      have hup_cell : r + 1 ≤ R → Cell w k a b 0 (k * (r + 1)) 0 (arr[k * (r + 1)]?).join := by
        intro hleR
        by_cases hkm_le : k * (r + 1) ≤ top
        · exact hHi (k * (r + 1)) hkm_gt hkm_le
        · have hkm_big : b - a < k * (r + 1) := by
            have := Nat.mul_le_mul_left k hleR
            dsimp only [R, W] at this
            omega
          rw [Array.getElem?_eq_none (by omega : arr.size ≤ k * (r + 1)), Option.join_none]
          apply impossible
          intro H
          have := (root_bounds (by omega) H).1; omega
      have hSound : ∀ c, (arr'[r + 1]?).join = some c →
          (HasForest w k a b 0 (k * (r + 1) + 0 + 0) 0 ∧
            c = W + optForest w k a b 0 (k * (r + 1) + 0 + 0) 0) ∨
          Child w k a b p 0 (r + 1) 0 c := by
        intro c hc
        dsimp only [arr'] at hc
        by_cases hleR : r + 1 ≤ R
        · rw [ite_eq_left hleR] at hc
          cases hkm : (arr[k * (r + 1)]?).join with
          | none =>
            rw [hkm] at hc; exact .inr (hS (r + 1) c (Nat.le_refl _) hc)
          | some v =>
            rw [hkm, relaxSlot_get, ite_eq_left ⟨rfl, by omega⟩] at hc
            injection hc with hc'
            obtain ⟨hfkm, rfl⟩ := (hup_cell hleR v).mp hkm
            cases hcur : (arr[r + 1]?).join with
            | none =>
              rw [hcur] at hc'; dsimp only at hc'
              left; exact ⟨by simpa using hfkm, by simpa using hc'.symm⟩
            | some old =>
              rw [hcur] at hc'; dsimp only at hc'
              by_cases hle : old ≤ W + optForest w k a b 0 (k * (r + 1)) 0
              · rw [Nat.min_eq_left hle] at hc'
                right; rw [← hc']; exact hS (r + 1) old (Nat.le_refl _) hcur
              · rw [Nat.min_eq_right (by omega)] at hc'
                left; exact ⟨by simpa using hfkm, by simpa using hc'.symm⟩
        · rw [ite_eq_right hleR] at hc
          exact .inr (hS (r + 1) c (Nat.le_refl _) hc)
      have hComplete : HasForest w k a b 0 (r + 1) 0 →
          ∃ c, (arr'[r + 1]?).join = some c ∧ c ≤ optForest w k a b 0 (r + 1) 0 := by
        intro hf
        rcases pruning_ok w k a b p 0 (r + 1) 0 hk ha hb hp hz (by omega) (by omega) hf with
          ⟨hu, hfkm, hopt⟩ | ⟨_, hch⟩
        · have hleR : r + 1 ≤ R := of_decide_eq_true hu
          have hfkm' : HasForest w k a b 0 (k * (r + 1)) 0 := by simpa using hfkm
          have hkm := (hup_cell hleR (optForest w k a b 0 (k * (r + 1)) 0)).mpr ⟨hfkm', rfl⟩
          dsimp only [arr']
          rw [ite_eq_left hleR, hkm, relaxSlot_get, ite_eq_left ⟨rfl, by omega⟩]
          cases (arr[r + 1]?).join with
          | none => exact ⟨_, rfl, by simpa using Nat.le_of_eq hopt.symm⟩
          | some old =>
            exact ⟨min old (W + optForest w k a b 0 (k * (r + 1)) 0), rfl, by
              have := Nat.min_le_right old (W + optForest w k a b 0 (k * (r + 1)) 0)
              simpa [hopt] using this⟩
        · obtain ⟨c1, hc1, hle1⟩ := hC (r + 1) _ (Nat.le_refl _) hch
          dsimp only [arr']
          by_cases hleR : r + 1 ≤ R
          · rw [ite_eq_left hleR]
            cases (arr[k * (r + 1)]?).join with
            | none => exact ⟨c1, hc1, hle1⟩
            | some v =>
              rw [relaxSlot_get, ite_eq_left ⟨rfl, by omega⟩, hc1]
              exact ⟨min c1 (W + v), rfl, Nat.le_trans (Nat.min_le_left _ _) hle1⟩
          · rw [ite_eq_right hleR]; exact ⟨c1, hc1, hle1⟩
      intro c
      constructor
      · intro hc
        have hsd := cartesian_dp_sound w k a b p 0 (r + 1) 0 c (by omega) ha hb (hSound c hc)
        obtain ⟨c', hc', hle'⟩ := hComplete hsd.1
        rw [hc] at hc'; injection hc' with e
        exact ⟨hsd.1, by omega⟩
      · rintro ⟨hf, rfl⟩
        obtain ⟨c', hc', hle'⟩ := hComplete hf
        have hsd := cartesian_dp_sound w k a b p 0 (r + 1) 0 c' (by omega) ha hb (hSound c' hc')
        rw [show optForest w k a b 0 (r + 1) 0 = c' by omega]
        exact hc'
    have hrec := relaxZeroExpandGo_exact hk ha hb hp hz htop_le hcap r arr' hsz' (by omega)
      (fun m' c hm' hc => hS m' c (by omega) (by rw [← harr'_ne m' (by omega)]; exact hc))
      (fun m' c hm' hch => by
        obtain ⟨c', hc', hle⟩ := hC m' c (by omega) hch
        exact ⟨c', by rw [harr'_ne m' (by omega)]; exact hc', hle⟩)
      (fun m' hgt hle => by
        by_cases he : m' = r + 1
        · subst he; exact hcell_r1
        · rw [harr'_ne m' he]; exact hHi m' (by omega) hle)
      m hmpos hmle
    simpa [relaxZeroExpandGo, W, R, arr'] using hrec

/-- Linear-time `O_k(min M n)` single-node DP table construction replacing quadratic `row pruned`! -/
def fastFinish (A B : MemTable) (k n W x M : Nat) : MemTable :=
  let top := min M n
  let R := ratio W x
  let dn0 := fastChildRow A B k x top 0 0
  let row0 := relaxZeroExpandGo k W R top dn0
  let rows : Array (Array (Option Nat)) :=
    Array.ofFn (n := k * k) fun idx =>
      let l := idx.val / k
      let r := idx.val % k
      if l = 0 ∧ r = 0 then row0
      else fastChildRow A B k x top l r
  MemTable.build k top fun l m r =>
    if l + m + r = 0 ∨ n < l + m + r then none
    else if l = 0 ∧ r = 0 then
      (row0[m]?).join
    else
      let dnCell := ((rows[l * k + r]?).getD #[])[m]?.join
      let upCell :=
        if m ≤ R then
          match (row0[k * m + l + r]?).join with
          | some v => some (W + v)
          | none => none
        else none
      minOpt dnCell upCell

theorem fastFinish_clean {w : Nat → Nat} {k a b p M : Nat} {A B : MemTable}
    (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b)
    (hp : ∀ i, a ≤ i → i < b → w i ≤ w p)
    (hz : w p = 0 → p = a)
    (hcap : min (b - a) (k * ratio (rangeSum w a (b - a)) (w p) + 2 * (k - 1)) ≤ M)
    (hA : PrefixClean w k a p M A.get) (hB : PrefixClean w k (p + 1) b M B.get) :
    PrefixClean w k a b M (fastFinish A B k (b - a) (rangeSum w a (b - a)) (w p) M).get := by
  unfold fastFinish
  dsimp only
  let top := min M (b - a)
  let W := rangeSum w a (b - a)
  let R := ratio W (w p)
  let dn0 := fastChildRow A B k (w p) top 0 0
  let row0 := relaxZeroExpandGo k W R top dn0
  have hAtop : PrefixClean w k a p top A.get := hA.mono (Nat.min_le_left _ _)
  have hBtop : PrefixClean w k (p + 1) b top B.get := hB.mono (Nat.min_le_left _ _)
  have hdn0 := fastChildRow_spec hk (by omega : 0 < k) (by omega : 0 < k) hAtop hBtop
  have hrow0_exact : ∀ m, 0 < m → m ≤ top → Cell w k a b 0 m 0 (row0[m]?).join :=
    relaxZeroExpandGo_exact hk ha hb hp hz (Nat.min_le_right _ _) (by omega)
      top dn0 (fastChildRow_size ..) (Nat.le_refl _) hdn0.1 hdn0.2 (fun _ h1 h2 => by omega)
  have hrow0_sz : row0.size = top + 1 := by
    dsimp only [row0, dn0]; rw [relaxZeroExpandGo_size, fastChildRow_size]
  apply MemTable.build_prefixClean hk
  intro l m r hl hr hm
  by_cases hbad : l + m + r = 0 ∨ b - a < l + m + r
  · rw [ite_eq_left hbad]
    apply impossible
    intro hf
    rcases hbad with h0 | h1
    · have := (root_bounds (by omega) hf).2 h0; omega
    · have := (root_bounds (by omega) hf).1; omega
  · rw [ite_eq_right hbad]
    by_cases hlr0 : l = 0 ∧ r = 0
    · rw [ite_eq_left hlr0]
      obtain ⟨rfl, rfl⟩ := hlr0
      exact hrow0_exact m (by omega) hm
    · rw [ite_eq_right hlr0]
      have hidx_lt : l * k + r < k * k := by
        have := Nat.mul_le_mul_right k (show l + 1 ≤ k by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hdn_eq :
          (((Array.ofFn (n := k * k) fun idx =>
              let l' := idx.val / k
              let r' := idx.val % k
              if l' = 0 ∧ r' = 0 then row0 else fastChildRow A B k (w p) top l' r')[l * k + r]?).getD #[]) =
            fastChildRow A B k (w p) top l r := by
        rw [Array.getElem?_ofFn, dite_eq_left hidx_lt]
        dsimp only [Option.getD]
        rw [mul_right_add_div (by omega) hr, mul_right_add_mod hr, ite_eq_right hlr0]
      rw [hdn_eq]
      have hdn := fastChildRow_spec hk hl hr hAtop hBtop
      have hup_cell : m ≤ R → Cell w k a b 0 (k * m + l + r) 0 (row0[k * m + l + r]?).join := by
        intro hleR
        by_cases hkm_le : k * m + l + r ≤ top
        · exact hrow0_exact (k * m + l + r) (by omega) hkm_le
        · have hkm_big : b - a < k * m + l + r := by
            have := Nat.mul_le_mul_left k hleR
            dsimp only [R, W, top] at this hkm_le
            omega
          rw [Array.getElem?_eq_none (by omega : row0.size ≤ k * m + l + r), Option.join_none]
          apply impossible
          intro H
          have := (root_bounds (by omega) H).1; omega
      let dnCell := ((fastChildRow A B k (w p) top l r)[m]?).join
      let upCell :=
        if m ≤ R then
          match (row0[k * m + l + r]?).join with
          | some v => some (W + v)
          | none => none
        else none
      have hSound : ∀ c, minOpt dnCell upCell = some c →
          (HasForest w k a b 0 (k * m + l + r) 0 ∧ c = W + optForest w k a b 0 (k * m + l + r) 0) ∨
          Child w k a b p l m r c := by
        intro c hc
        have hfrom : dnCell = some c ∨ upCell = some c := by
          unfold minOpt at hc
          cases hd : dnCell <;> cases hu : upCell <;> rw [hd, hu] at hc
          · cases hc
          · exact .inr hc
          · exact .inl hc
          · rename_i a1 b1
            injection hc with hc'
            by_cases hle : a1 ≤ b1
            · rw [Nat.min_eq_left hle] at hc'; exact .inl (by rw [hc'])
            · rw [Nat.min_eq_right (by omega)] at hc'; exact .inr (by rw [hc'])
        rcases hfrom with hdn_c | hup_c
        · exact .inr (hdn.1 m c hm hdn_c)
        · dsimp only [upCell] at hup_c
          by_cases hleR : m ≤ R
          · rw [ite_eq_left hleR] at hup_c
            cases hkm : (row0[k * m + l + r]?).join with
            | none => rw [hkm] at hup_c; cases hup_c
            | some v =>
              rw [hkm] at hup_c; injection hup_c with hc'
              obtain ⟨hfkm, rfl⟩ := (hup_cell hleR v).mp hkm
              exact .inl ⟨hfkm, hc'.symm⟩
          · rw [ite_eq_right hleR] at hup_c; cases hup_c
      have hComplete : HasForest w k a b l m r →
          ∃ c, minOpt dnCell upCell = some c ∧ c ≤ optForest w k a b l m r := by
        intro hf
        rcases pruning_ok w k a b p l m r hk ha hb hp hz hl hr hf with
          ⟨hu, hfkm, hopt⟩ | ⟨_, hch⟩
        · have hleR : m ≤ R := of_decide_eq_true hu
          have hkm := (hup_cell hleR (optForest w k a b 0 (k * m + l + r) 0)).mpr ⟨hfkm, rfl⟩
          have hup_some : upCell = some (optForest w k a b l m r) := by
            dsimp only [upCell, W]; rw [ite_eq_left hleR, hkm, hopt]
          unfold minOpt
          rw [hup_some]
          cases dnCell with
          | none => exact ⟨_, rfl, Nat.le_refl _⟩
          | some d => exact ⟨min d (optForest w k a b l m r), rfl, Nat.min_le_right _ _⟩
        · obtain ⟨c1, hc1, hle1⟩ := hdn.2 m _ hm hch
          unfold minOpt
          dsimp only [dnCell]
          rw [hc1]
          cases upCell with
          | none => exact ⟨c1, rfl, hle1⟩
          | some u => exact ⟨min c1 u, rfl, Nat.le_trans (Nat.min_le_left _ _) hle1⟩
      intro c
      constructor
      · intro hc
        have hsd := cartesian_dp_sound w k a b p l m r c (by omega) ha hb (hSound c hc)
        obtain ⟨c', hc', hle'⟩ := hComplete hsd.1
        rw [hc] at hc'; injection hc' with e
        exact ⟨hsd.1, by omega⟩
      · rintro ⟨hf, rfl⟩
        obtain ⟨c', hc', hle'⟩ := hComplete hf
        have hsd := cartesian_dp_sound w k a b p l m r c' (by omega) ha hb (hSound c' hc')
        rw [show optForest w k a b l m r = c' by omega]
        exact hc'

/-! ### 4. Linear-time bottom-up `fastFillForced` (`O_k(min M n)`) -/

/-- Backward pass over `m = rem, ..., 1` filling forced `(0, m, 0)` rows below `T`. -/
def fillForcedZeroGo (k W T : Nat) : Nat → Array (Option Nat) → Array (Option Nat)
  | 0, arr => arr
  | m + 1, arr =>
      let arr' :=
        if T ≤ m + 1 then arr
        else
          match (arr[k * (m + 1)]?).join with
          | some v => arr.setIfInBounds (m + 1) (some (W + v))
          | none => arr
      fillForcedZeroGo k W T m arr'

private theorem fillForcedZeroGo_size (k W T : Nat) :
    ∀ (rem : Nat) (arr : Array (Option Nat)), (fillForcedZeroGo k W T rem arr).size = arr.size
  | 0, _ => rfl
  | m + 1, arr => by
    unfold fillForcedZeroGo
    dsimp only
    split
    · exact fillForcedZeroGo_size ..
    · cases (arr[k * (m + 1)]?).join with
      | none => exact fillForcedZeroGo_size ..
      | some v => rw [fillForcedZeroGo_size, Array.size_setIfInBounds]

private theorem fillForcedZeroGo_exact {w : Nat → Nat} {k a b p T M : Nat}
    (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b)
    (hp : ∀ i, a ≤ i → i < b → w i ≤ w p)
    (hz : w p = 0 → p = a)
    (hT : ∀ m, m < T → k * m + 2 * (k - 1) < ratio (rangeSum w a (b - a)) (w p))
    (hcap : min (b - a) (ratio (rangeSum w a (b - a)) (w p)) ≤ M) :
    ∀ (rem : Nat) (arr : Array (Option Nat)),
      let top := min M (b - a)
      arr.size = top + 1 →
      rem ≤ top →
      (∀ m, rem < m → m ≤ top → Cell w k a b 0 m 0 (arr[m]?).join) →
      (∀ m, T ≤ m → m ≤ top → Cell w k a b 0 m 0 (arr[m]?).join) →
      (∀ m, m ≤ rem → m < T → (arr[m]?).join = none) →
      ∀ m, 0 < m → m ≤ top →
        Cell w k a b 0 m 0 ((fillForcedZeroGo k (rangeSum w a (b - a)) T rem arr)[m]?).join
  | 0, arr, _, _, hHi, _, _, m, hmpos, hmle => hHi m (by omega) hmle
  | r + 1, arr, hsz, hrem, hHi, hTop, hLo, m, hmpos, hmle => by
    let top := min M (b - a)
    let W := rangeSum w a (b - a)
    let arr' :=
      if T ≤ r + 1 then arr
      else
        match (arr[k * (r + 1)]?).join with
        | some v => arr.setIfInBounds (r + 1) (some (W + v))
        | none => arr
    have hsz' : arr'.size = top + 1 := by
      dsimp only [arr']
      split
      · exact hsz
      · cases (arr[k * (r + 1)]?).join with
        | none => exact hsz
        | some v => rw [Array.size_setIfInBounds, hsz]
    have harr'_ne : ∀ m', m' ≠ r + 1 → (arr'[m']?).join = (arr[m']?).join := by
      intro m' hne
      dsimp only [arr']
      split
      · rfl
      · cases (arr[k * (r + 1)]?).join with
        | none => rfl
        | some v => rw [Array.getElem?_setIfInBounds, ite_eq_right (Ne.symm hne)]
    have hcell_r1 : Cell w k a b 0 (r + 1) 0 (arr'[r + 1]?).join := by
      by_cases hTr : T ≤ r + 1
      · dsimp only [arr']; rw [ite_eq_left hTr]; exact hTop (r + 1) hTr hrem
      · dsimp only [arr']; rw [ite_eq_right hTr]
        have hkm_gt : r + 1 < k * (r + 1) := by
          have := Nat.mul_le_mul_right (r + 1) hk; omega
        have hkm_lt_R : k * (r + 1) < ratio (rangeSum w a (b - a)) (w p) := by
          have := hT (r + 1) (by omega); omega
        have hkm_cell : Cell w k a b 0 (k * (r + 1)) 0 (arr[k * (r + 1)]?).join := by
          by_cases hkm_le : k * (r + 1) ≤ top
          · exact hHi (k * (r + 1)) hkm_gt hkm_le
          · have hkm_big : b - a < k * (r + 1) := by dsimp only [top] at hkm_le; omega
            rw [Array.getElem?_eq_none (by dsimp only [top] at hkm_le; omega : arr.size ≤ k * (r + 1)), Option.join_none]
            apply impossible
            intro H
            have := (root_bounds (by omega) H).1; omega
        have hforce : ∀ (hf : HasForest w k a b 0 (r + 1) 0),
            HasForest w k a b 0 (k * (r + 1)) 0 ∧
            optForest w k a b 0 (r + 1) 0 = W + optForest w k a b 0 (k * (r + 1)) 0 := by
          intro hf
          rcases pruning_ok w k a b p 0 (r + 1) 0 hk ha hb hp hz (by omega) (by omega) hf with
            ⟨_, h⟩ | ⟨hd, _⟩
          · simpa [W] using h
          · have hle : ratio (rangeSum w a (b - a)) (w p) ≤ k * (r + 1) + 2 * (k - 1) := of_decide_eq_true hd
            have := hT (r + 1) (by omega); omega
        cases hEq : (arr[k * (r + 1)]?).join with
        | none =>
          rw [hLo (r + 1) (Nat.le_refl _) (by omega)]
          apply impossible
          intro hf
          have hsub_hf := (hforce hf).1
          have hsome := (hkm_cell (optForest w k a b 0 (k * (r + 1)) 0)).mpr ⟨hsub_hf, rfl⟩
          rw [hEq] at hsome; cases hsome
        | some v =>
          rw [Array.getElem?_setIfInBounds, ite_eq_left rfl, ite_eq_left (by omega : r + 1 < arr.size)]
          dsimp only [Option.join]
          obtain ⟨hsub_hf, rfl⟩ := (hkm_cell v).mp hEq
          have hsd := cartesian_dp_sound w k a b p 0 (r + 1) 0 (W + optForest w k a b 0 (k * (r + 1)) 0)
            (by omega) ha hb (.inl ⟨by simpa using hsub_hf, by dsimp only [W]; simp⟩)
          have heq_opt := (hforce hsd.1).2
          intro c
          constructor
          · intro hcv
            injection hcv with hcv'
            dsimp only [W] at hcv' heq_opt
            exact ⟨hsd.1, by omega⟩
          · rintro ⟨_, rfl⟩
            exact congrArg some heq_opt.symm
    have hrec := fillForcedZeroGo_exact hk ha hb hp hz hT hcap r arr' hsz' (by omega)
      (fun m' hgt hle => by
        by_cases he : m' = r + 1
        · subst he; exact hcell_r1
        · rw [harr'_ne m' he]; exact hHi m' (by omega) hle)
      (fun m' hTm hle => by
        by_cases he : m' = r + 1
        · subst he; exact hcell_r1
        · rw [harr'_ne m' he]; exact hTop m' hTm hle)
      (fun m' hle hlt => by rw [harr'_ne m' (by omega)]; exact hLo m' (by omega) hlt)
      m hmpos hmle
    simpa [fillForcedZeroGo, W, arr'] using hrec

/-- Linear-time `O_k(min M n)` bottom-up forced Case-(a) filler replacing unmemoized `fillForced`! -/
def fastFillForced (n k W T M : Nat) (hiTbl : MemTable) : MemTable :=
  let top := min M n
  let init0 := Array.ofFn (n := top + 1) fun i =>
    if T ≤ i.val then hiTbl.get 0 i.val 0 else none
  let row0 := fillForcedZeroGo k W T (min T top) init0
  MemTable.build k top fun l m r =>
    if T ≤ m then hiTbl.get l m r
    else if l + m + r = 0 ∨ n < l + m + r then none
    else
      match (row0[k * m + l + r]?).join with
      | some v => some (W + v)
      | none => none

theorem fastFillForced_clean {w : Nat → Nat} {k a b p T M : Nat} {hiTbl : MemTable}
    (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b)
    (hp : ∀ i, a ≤ i → i < b → w i ≤ w p)
    (hz : w p = 0 → p = a)
    (hT : ∀ m, m < T → k * m + 2 * (k - 1) < ratio (rangeSum w a (b - a)) (w p))
    (hcap : min (b - a) (ratio (rangeSum w a (b - a)) (w p)) ≤ M)
    (hHi : ∀ l m r, l < k → r < k → T ≤ m → m ≤ M → Cell w k a b l m r (hiTbl.get l m r)) :
    PrefixClean w k a b M (fastFillForced (b - a) k (rangeSum w a (b - a)) T M hiTbl).get := by
  unfold fastFillForced
  dsimp only
  let top := min M (b - a)
  let W := rangeSum w a (b - a)
  let init0 := Array.ofFn (n := top + 1) fun i =>
    if T ≤ i.val then hiTbl.get 0 i.val 0 else none
  let row0 := fillForcedZeroGo k W T (min T top) init0
  have hinit_sz : init0.size = top + 1 := Array.size_ofFn
  have hrow0_sz : row0.size = top + 1 := by
    dsimp only [row0]; rw [fillForcedZeroGo_size, hinit_sz]
  have hinit_get : ∀ m, m ≤ top →
      (init0[m]?).join = if T ≤ m then hiTbl.get 0 m 0 else none := by
    intro m hm
    dsimp only [init0]
    rw [Array.getElem?_ofFn, dite_eq_left (by omega)]
    rfl
  have hrow0_exact : ∀ m, 0 < m → m ≤ top → Cell w k a b 0 m 0 (row0[m]?).join :=
    fillForcedZeroGo_exact hk ha hb hp hz hT hcap (min T top) init0 hinit_sz (Nat.min_le_right _ _)
      (fun m hgt hle => by
        rw [hinit_get m hle, ite_eq_left (by omega)]
        exact hHi 0 m 0 (by omega) (by omega) (by omega) (by omega))
      (fun m hTm hle => by
        rw [hinit_get m hle, ite_eq_left hTm]
        exact hHi 0 m 0 (by omega) (by omega) hTm (by omega))
      (fun m hle hlt => by
        rw [hinit_get m (by omega), ite_eq_right (by omega)])
  apply MemTable.build_prefixClean hk
  intro l m r hl hr hm
  by_cases hTm : T ≤ m
  · rw [ite_eq_left hTm]
    exact hHi l m r hl hr hTm (by omega)
  · rw [ite_eq_right hTm]
    have hkm_lt_R : k * m + l + r < ratio (rangeSum w a (b - a)) (w p) := by
      have := hT m (by omega); omega
    have hforce : ∀ (hf : HasForest w k a b l m r),
        HasForest w k a b 0 (k * m + l + r) 0 ∧
        optForest w k a b l m r = W + optForest w k a b 0 (k * m + l + r) 0 := by
      intro hf
      rcases pruning_ok w k a b p l m r hk ha hb hp hz hl hr hf with ⟨_, h⟩ | ⟨hd, _⟩
      · exact h
      · have hle : ratio (rangeSum w a (b - a)) (w p) ≤ k * m + 2 * (k - 1) := of_decide_eq_true hd
        have := hT m (by omega); omega
    by_cases hbad : l + m + r = 0 ∨ b - a < l + m + r
    · rw [ite_eq_left hbad]
      apply impossible
      intro hf
      rcases hbad with h0 | h1
      · have := (root_bounds (by omega) hf).2 h0; omega
      · have := (root_bounds (by omega) hf).1; omega
    · rw [ite_eq_right hbad]
      have hkm_cell : Cell w k a b 0 (k * m + l + r) 0 (row0[k * m + l + r]?).join := by
        by_cases hkm_le : k * m + l + r ≤ top
        · have hkm_pos : 0 < k * m + l + r := by
            have := Nat.mul_le_mul_right m hk; omega
          exact hrow0_exact (k * m + l + r) hkm_pos hkm_le
        · have hkm_big : b - a < k * m + l + r := by dsimp only [top] at hkm_le; omega
          rw [Array.getElem?_eq_none (by dsimp only [top] at hkm_le; omega : row0.size ≤ k * m + l + r), Option.join_none]
          apply impossible
          intro H
          have := (root_bounds (by omega) H).1; omega
      cases hEq : (row0[k * m + l + r]?).join with
      | none =>
        apply impossible
        intro hf
        have hsub_hf := (hforce hf).1
        have hsome := (hkm_cell (optForest w k a b 0 (k * m + l + r) 0)).mpr ⟨hsub_hf, rfl⟩
        rw [hEq] at hsome; cases hsome
      | some v =>
        obtain ⟨hsub_hf, rfl⟩ := (hkm_cell v).mp hEq
        have hsd := cartesian_dp_sound w k a b p l m r (W + optForest w k a b 0 (k * m + l + r) 0)
          (by omega) ha hb (.inl ⟨hsub_hf, rfl⟩)
        have heq_opt := (hforce hsd.1).2
        intro c
        simp only [Option.some.injEq]
        constructor
        · intro hcv; exact ⟨hsd.1, by omega⟩
        · rintro ⟨_, hcv⟩; omega

/-! ### 5. Linear-time `O(n)` monotone-stack Cartesian tree (`buildCTree`) -/

/-- Canonical leftmost-maximum Cartesian tree storing `[a, b)`, pivot `p`,
pivot weight `wp = w p`, and total interval weight `W = rangeSum w a (b - a)` at every node. -/
inductive CTree where
  | leaf (a : Nat) : CTree
  | node (a p b wp W : Nat) (l r : CTree) : CTree

def CTree.lo : CTree → Nat
  | .leaf a => a
  | .node a _ _ _ _ _ _ => a

def CTree.hi : CTree → Nat
  | .leaf a => a
  | .node _ _ b _ _ _ _ => b

def CTree.sumW : CTree → Nat
  | .leaf _ => 0
  | .node _ _ _ _ W _ _ => W

def CTree.size : CTree → Nat
  | .leaf _ => 0
  | .node _ _ _ _ _ l r => l.size + r.size + 1

private theorem rangeSum_add_fast (w : Nat → Nat) (a m n : Nat) :
    rangeSum w a (m + n) = rangeSum w a m + rangeSum w (a + m) n := by
  induction m generalizing a with
  | zero => simp [rangeSum]
  | succ m ih =>
    rw [Nat.succ_add, rangeSum, rangeSum, ih (a + 1), show a + 1 + m = a + (m + 1) by omega]
    omega

private theorem rangeSum_split_fast (w : Nat → Nat) (a p b : Nat) (ha : a ≤ p) (hb : p < b) :
    rangeSum w a (b - a) = rangeSum w a (p - a) + w p + rangeSum w (p + 1) (b - (p + 1)) := by
  have h1 := rangeSum_add_fast w a (p - a) (b - p)
  rw [show p - a + (b - p) = b - a by omega, show a + (p - a) = p by omega] at h1
  have h2 : rangeSum w p (b - p) = w p + rangeSum w (p + 1) (b - (p + 1)) := by
    obtain ⟨m, hm⟩ : ∃ m, b - p = m + 1 := ⟨b - p - 1, by omega⟩
    rw [hm, rangeSum]
    congr 2; omega
  rw [h1, h2]; omega

private theorem pivot_strict_left (w : Nat → Nat) (a : Nat) :
    ∀ (n x : Nat), 0 < n → a ≤ x → x < pivot w a n → w x < w (pivot w a n)
  | 0, _, hn, _, _ => by omega
  | n + 1, x, _, hax, hxp => by
    by_cases hn0 : n = 0
    · subst hn0; simp [pivot] at hxp; omega
    · have hp := pivot_ok w a n (by omega)
      rw [pivot] at hxp ⊢
      dsimp only at hxp ⊢
      by_cases hcmp : w (pivot w a n) < w (a + n)
      · rw [ite_eq_left hcmp] at hxp ⊢
        have hle := hp.2.2 x hax (by omega)
        omega
      · rw [ite_eq_right hcmp] at hxp ⊢
        exact pivot_strict_left w a n x (by omega) hax hxp

theorem pivot_eq_of_strict_left {w : Nat → Nat} {a p b : Nat}
    (ha : a ≤ p) (hb : p < b)
    (hL : ∀ x, a ≤ x → x < p → w x < w p)
    (hR : ∀ x, p < x → x < b → w x ≤ w p) :
    p = pivot w a (b - a) := by
  have hp := pivot_ok w a (b - a) (by omega)
  rw [Nat.add_sub_of_le (by omega : a ≤ b)] at hp
  let q := pivot w a (b - a)
  have hwp_le : w p ≤ w q := hp.2.2 p ha hb
  have hwq_le : w q ≤ w p := by
    by_cases hlt : q < p
    · exact Nat.le_of_lt (hL q hp.1 hlt)
    · by_cases heq : q = p
      · rw [heq]; exact Nat.le_refl _
      · exact hR q (by omega) hp.2.1
  by_cases hlt : q < p
  · have := hL q hp.1 hlt; omega
  · by_cases hgt : p < q
    · have := pivot_strict_left w a (b - a) p (by omega) ha hgt
      dsimp only [q] at hwq_le
      omega
    · omega

/-- Validity predicate for a `CTree` over weight function `w`. -/
def ValidCTree (w : Nat → Nat) : CTree → Prop
  | .leaf _ => True
  | .node a p b wp W l r =>
      a ≤ p ∧ p < b ∧
      wp = w p ∧
      W = rangeSum w a (b - a) ∧
      (∀ x, a ≤ x → x < p → w x < w p) ∧
      (∀ x, p < x → x < b → w x ≤ w p) ∧
      l.lo = a ∧ l.hi = p ∧ ValidCTree w l ∧
      r.lo = p + 1 ∧ r.hi = b ∧ ValidCTree w r

theorem ValidCTree.lo_le_hi {w : Nat → Nat} : ∀ {t : CTree}, ValidCTree w t → t.lo ≤ t.hi
  | .leaf _, _ => Nat.le_refl _
  | .node _ _ _ _ _ _ _, ⟨h1, h2, _⟩ => by simp [CTree.lo, CTree.hi]; omega

theorem ValidCTree.sumW_eq {w : Nat → Nat} : ∀ {t : CTree}, ValidCTree w t →
    t.sumW = rangeSum w t.lo (t.hi - t.lo)
  | .leaf a, _ => by simp [CTree.sumW, CTree.lo, CTree.hi, rangeSum]
  | .node _ _ _ _ _ _ _, h => h.2.2.2.1

theorem ValidCTree.size_eq {w : Nat → Nat} : ∀ {t : CTree}, ValidCTree w t →
    t.size = t.hi - t.lo
  | .leaf a, _ => by simp [CTree.size, CTree.lo, CTree.hi]
  | .node a p b _ _ l r, ⟨hap, hpb, _, _, _, _, hllo, hlhi, hvl, hrlo, hrhi, hvr⟩ => by
    have hsl := hvl.size_eq
    have hsr := hvr.size_eq
    rw [hllo, hlhi] at hsl
    rw [hrlo, hrhi] at hsr
    simp only [CTree.size, CTree.lo, CTree.hi]
    omega

theorem ValidCTree.peak {w : Nat → Nat} {a p b wp W : Nat} {l r : CTree}
    (hv : ValidCTree w (.node a p b wp W l r)) :
    ∀ x, a ≤ x → x < b → w x ≤ w p := by
  intro x hx1 hx2
  by_cases hlt : x < p
  · exact Nat.le_of_lt (hv.2.2.2.2.1 x hx1 hlt)
  · by_cases heq : x = p
    · rw [heq]; exact Nat.le_refl _
    · exact hv.2.2.2.2.2.1 x (by omega) hx2

theorem ValidCTree.tie {w : Nat → Nat} {a p b wp W : Nat} {l r : CTree}
    (hv : ValidCTree w (.node a p b wp W l r)) :
    w p = 0 → p = a := by
  intro hz
  by_cases hlt : a < p
  · have := hv.2.2.2.2.1 a (Nat.le_refl _) hlt; omega
  · have := hv.1; omega

theorem ValidCTree.canon {w : Nat → Nat} {a p b wp W : Nat} {l r : CTree}
    (hv : ValidCTree w (.node a p b wp W l r)) :
    p = pivot w a (b - a) :=
  pivot_eq_of_strict_left hv.1 hv.2.1 hv.2.2.2.2.1 hv.2.2.2.2.2.1

/-- Monotone-stack frame for linear-time `O(n)` Cartesian tree construction. -/
structure CTFrame where
  p : Nat
  wp : Nat
  left : CTree

/-- Pop all frames with `f.wp < v`, folding each popped frame with right subtree `cur`. -/
def popSmaller (v i : Nat) : List CTFrame → CTree → List CTFrame × CTree
  | [], cur => ([], cur)
  | f :: rest, cur =>
      if f.wp < v then
        let node := CTree.node f.left.lo f.p i f.wp (f.left.sumW + f.wp + cur.sumW) f.left cur
        popSmaller v i rest node
      else
        (f :: rest, cur)

/-- Flush remaining stack frames at right boundary `n`. -/
def flushStack (n : Nat) : List CTFrame → CTree → CTree
  | [], cur => cur
  | f :: rest, cur =>
      let node := CTree.node f.left.lo f.p n f.wp (f.left.sumW + f.wp + cur.sumW) f.left cur
      flushStack n rest node

/-- Single `O(n)` left-to-right monotone-stack pass over `xs : List Nat`. -/
def buildCTreeGo (i : Nat) (st : List CTFrame) (cur : CTree) : List Nat → CTree
  | [] => flushStack i st cur
  | v :: rest =>
      let (st', leftTree) := popSmaller v i st cur
      buildCTreeGo (i + 1) (⟨i, v, leftTree⟩ :: st') (CTree.leaf (i + 1)) rest

/-- Linear-time `O(n)` canonical leftmost-maximum Cartesian tree builder. -/
def buildCTree (xs : List Nat) : CTree :=
  buildCTreeGo 0 [] (CTree.leaf 0) xs

/-- Stack invariant for `(st, cur)` at right boundary `i` covering `[0, i)`. -/
private def StackInv (w : Nat → Nat) : List CTFrame → CTree → Nat → Prop
  | [], cur, i => cur.lo = 0 ∧ cur.hi = i ∧ ValidCTree w cur
  | f :: rest, cur, i =>
      f.wp = w f.p ∧
      cur.lo = f.p + 1 ∧ cur.hi = i ∧ ValidCTree w cur ∧
      (∀ x, f.p + 1 ≤ x → x < i → w x ≤ f.wp) ∧
      f.left.hi = f.p ∧ ValidCTree w f.left ∧
      (∀ x, f.left.lo ≤ x → x < f.p → w x < f.wp) ∧
      (∀ g ∈ rest, g.wp ≥ f.wp) ∧
      StackInv w rest (CTree.node f.left.lo f.p i f.wp (f.left.sumW + f.wp + cur.sumW) f.left cur) i

private theorem fold_node_valid {w : Nat → Nat} {f : CTFrame} {cur : CTree} {i : Nat}
    (hwp : f.wp = w f.p)
    (hcurLo : cur.lo = f.p + 1) (hcurHi : cur.hi = i) (hcurV : ValidCTree w cur)
    (hcurMax : ∀ x, f.p + 1 ≤ x → x < i → w x ≤ f.wp)
    (hleftHi : f.left.hi = f.p) (hleftV : ValidCTree w f.left)
    (hleftMax : ∀ x, f.left.lo ≤ x → x < f.p → w x < f.wp) :
    ValidCTree w (CTree.node f.left.lo f.p i f.wp (f.left.sumW + f.wp + cur.sumW) f.left cur) := by
  have h1 : f.left.lo ≤ f.p := by rw [← hleftHi]; exact hleftV.lo_le_hi
  have h2 : f.p < i := by have := hcurV.lo_le_hi; omega
  have hsumL := hleftV.sumW_eq
  have hsumR := hcurV.sumW_eq
  rw [hleftHi] at hsumL
  rw [hcurLo, hcurHi] at hsumR
  refine ⟨h1, h2, hwp, ?_, ?_, ?_, rfl, hleftHi, hleftV, hcurLo, hcurHi, hcurV⟩
  · rw [rangeSum_split_fast w f.left.lo f.p i h1 h2, hsumL, hsumR, hwp]
  · intro x hx1 hx2; rw [← hwp]; exact hleftMax x hx1 hx2
  · intro x hx1 hx2; rw [← hwp]; exact hcurMax x hx1 hx2

private theorem popSmaller_spec {w : Nat → Nat} (v i : Nat) :
    ∀ (st : List CTFrame) (cur : CTree),
      StackInv w st cur i →
      (∀ x, cur.lo ≤ x → x < i → w x < v) →
      let (st', leftTree) := popSmaller v i st cur
      leftTree.hi = i ∧ ValidCTree w leftTree ∧
      (∀ x, leftTree.lo ≤ x → x < i → w x < v) ∧
      (∀ g ∈ st', g.wp ≥ v) ∧
      StackInv w st' leftTree i
  | [], cur, hinv, hlt => by
    unfold popSmaller
    exact ⟨hinv.2.1, hinv.2.2, hlt, (fun _ h => by cases h), hinv⟩
  | f :: rest, cur, hinv, hlt => by
    obtain ⟨hwp, hclo, hchi, hcv, hcm, hlhi, hlv, hlm, hge, hrec⟩ := hinv
    unfold popSmaller
    by_cases hcmp : f.wp < v
    · rw [ite_eq_left hcmp]
      apply popSmaller_spec v i rest _ hrec
      intro x hx1 hx2
      simp only [CTree.lo] at hx1
      by_cases hxp : x < f.p
      · have := hlm x hx1 hxp; omega
      · by_cases heq : x = f.p
        · subst heq; omega
        · have := hcm x (by omega) hx2; omega
    · rw [ite_eq_right hcmp]
      refine ⟨hchi, hcv, hlt, ?_, ⟨hwp, hclo, hchi, hcv, hcm, hlhi, hlv, hlm, hge, hrec⟩⟩
      intro g hg
      simp only [List.mem_cons] at hg
      rcases hg with rfl | hg
      · omega
      · have := hge g hg; omega

private theorem flushStack_spec {w : Nat → Nat} (n : Nat) :
    ∀ (st : List CTFrame) (cur : CTree),
      StackInv w st cur n →
      let t := flushStack n st cur
      t.lo = 0 ∧ t.hi = n ∧ ValidCTree w t
  | [], cur, hinv => hinv
  | f :: rest, cur, hinv => by
    unfold flushStack
    exact flushStack_spec n rest _ hinv.2.2.2.2.2.2.2.2.2

private theorem stackInv_extend {w : Nat → Nat} {st : List CTFrame} {cur : CTree} {i : Nat}
    (hinv : StackInv w st cur i)
    (hlt : ∀ x, cur.lo ≤ x → x < i → w x < w i)
    (hge : ∀ g ∈ st, g.wp ≥ w i) :
    StackInv w (⟨i, w i, cur⟩ :: st) (CTree.leaf (i + 1)) (i + 1) := by
  have hcur_hi : cur.hi = i := by
    cases st with
    | nil => exact hinv.2.1
    | cons _ _ => exact hinv.2.2.1
  have hcur_v : ValidCTree w cur := by
    cases st with
    | nil => exact hinv.2.2
    | cons _ _ => exact hinv.2.2.2.1
  have lift : ∀ (s : List CTFrame) (c cNew : CTree),
      StackInv w s c i →
      (∀ g ∈ s, g.wp ≥ w i) →
      cNew.lo = c.lo → cNew.hi = i + 1 → ValidCTree w cNew →
      StackInv w s cNew (i + 1) := by
    intro s
    induction s with
    | nil =>
      intro c cNew hs _ hlo hhi hvn
      exact ⟨hlo.trans hs.1, hhi, hvn⟩
    | cons g rs ihr =>
      intro c cNew hs hge' hlo hhi hvn
      obtain ⟨hwp, hclo, hchi, hcv, hcm, hlhi, hlv, hlm, hge_r, hrec⟩ := hs
      have hg_ge : g.wp ≥ w i := hge' g (by simp)
      have hcm' : ∀ x, g.p + 1 ≤ x → x < i + 1 → w x ≤ g.wp := by
        intro x hx1 hx2
        by_cases hxi : x = i
        · subst hxi; omega
        · exact hcm x hx1 (by omega)
      have hndV := fold_node_valid hwp (hlo.trans hclo) hhi hvn hcm' hlhi hlv hlm
      refine ⟨hwp, hlo.trans hclo, hhi, hvn, hcm', hlhi, hlv, hlm, hge_r, ?_⟩
      exact ihr _ _ hrec (fun g' hg' => hge' g' (List.mem_cons_of_mem _ hg')) rfl rfl hndV
  have htopV : ValidCTree w
      (CTree.node cur.lo i (i + 1) (w i) (cur.sumW + w i + (CTree.leaf (i + 1)).sumW) cur (CTree.leaf (i + 1))) :=
    fold_node_valid (f := ⟨i, w i, cur⟩) (cur := CTree.leaf (i + 1)) (i := i + 1)
      rfl rfl rfl trivial (fun _ hx1 hx2 => by dsimp only at hx1; omega) hcur_hi hcur_v hlt
  exact ⟨rfl, rfl, rfl, trivial, (fun _ hx1 hx2 => by dsimp only at hx1; omega), hcur_hi, hcur_v, hlt, hge,
    lift st cur _ hinv hge rfl rfl htopV⟩

private theorem buildCTreeGo_spec (w : Nat → Nat) :
    ∀ (ys : List Nat) (i : Nat) (st : List CTFrame) (cur : CTree),
      (∀ j, j < ys.length → ys[j]?.getD 0 = w (i + j)) →
      StackInv w st cur i →
      (∀ x, cur.lo ≤ x → x < i → False) →
      let t := buildCTreeGo i st cur ys
      t.lo = 0 ∧ t.hi = i + ys.length ∧ ValidCTree w t
  | [], i, st, cur, _, hinv, _ => by
    unfold buildCTreeGo
    simpa using flushStack_spec i st cur hinv
  | v :: rest, i, st, cur, hw, hinv, hcurEmpty => by
    unfold buildCTreeGo
    have hv_eq : v = w i := by
      have := hw 0 (by simp)
      simpa using this
    have hpop := popSmaller_spec v i st cur hinv (fun x hx1 hx2 => (hcurEmpty x hx1 hx2).elim)
    generalize hpr : popSmaller v i st cur = pr
    rw [hpr] at hpop
    obtain ⟨st', leftTree⟩ := pr
    dsimp only at hpop ⊢
    obtain ⟨_, _, hlt, hge, hinv'⟩ := hpop
    rw [hv_eq] at hlt hge
    have hinv_next : StackInv w (⟨i, v, leftTree⟩ :: st') (CTree.leaf (i + 1)) (i + 1) := by
      rw [hv_eq]; exact stackInv_extend hinv' hlt hge
    have hw_rest : ∀ j, j < rest.length → rest[j]?.getD 0 = w (i + 1 + j) := by
      intro j hj
      have h1 := hw (j + 1) (by simp; omega)
      simpa [show i + (j + 1) = i + 1 + j by omega] using h1
    have hrec := buildCTreeGo_spec w rest (i + 1) (⟨i, v, leftTree⟩ :: st') (CTree.leaf (i + 1))
      hw_rest hinv_next (fun x hx1 hx2 => by simp [CTree.lo] at hx1; omega)
    simpa [show i + 1 + rest.length = i + (v :: rest).length by simp; omega] using hrec

/-- Main correctness theorem for the `O(n)` monotone-stack Cartesian tree builder `buildCTree`:
produces a valid canonical leftmost-maximum `CTree` covering `[0, xs.length)` with exact
pivot weights and interval sums at every node. -/
theorem buildCTree_valid (xs : List Nat) :
    let t := buildCTree xs
    t.lo = 0 ∧ t.hi = xs.length ∧ ValidCTree (weights xs) t := by
  have hw : ∀ j, j < xs.length → xs[j]?.getD 0 = weights xs (0 + j) := by
    intro j _
    simp [weights]
  have h := buildCTreeGo_spec (weights xs) xs 0 [] (CTree.leaf 0) hw
    ⟨rfl, rfl, trivial⟩ (fun x hx1 hx2 => by simp [CTree.lo] at hx1; omega)
  simpa [buildCTree] using h

end KaryAlphabetic.V6

