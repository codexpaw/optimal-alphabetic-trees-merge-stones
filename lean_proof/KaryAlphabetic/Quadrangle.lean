import KaryAlphabetic.Basic
import KaryAlphabetic.Convexity

/-!
# Congruence-Class Quadrangle Inequality (Section 2, Arbitrary k ≥ 2) & Unconditional Convexity

Machine-checked formalization of Section 2 of the paper, closing the final link in the
Lean 4 verification chain so that `bounded_forest_step_h_convex` holds unconditionally
for the exact optimal full-`k`-ary alphabetic tree cost `optCost w k`:

1. **Single-Leaf Deletion Auxiliary Operation** (`delete_leaf_min_forests`):
   Deleting a designated leaf `z` from any non-trivial strict full `k`-ary tree `t`
   produces minimal-count left/right full-`k`-ary forests whose combined merge cost
   is at most `t.mergeCost - a_z`.
2. **Constructive Quadrangle Recombination** (`quadrangle_recombination`):
   For any `k ≥ 2` (`h = k - 1`) and valid full-`k`-ary trees on `[a, d)` and `[b, c)`
   with `a ≤ b < c ≤ d`, `a % h = b % h`, `c % h = d % h`, there exist valid full-`k`-ary
   trees on `[a, c)` and `[b, d)` with total merge cost `≤` the original pair.
   Covers both the single-leaf overlap boundary (`c = b + 1`, all 3 child positions)
   and multi-leaf overlap (`c > b + 1`, unified crossing recombination).
3. **Exact Optimal Cost `optCost w k`** & **Unconditional Step-`h` Convexity**:
   - `optCost_quadrangle_ineq`: `optCost w k a c + optCost w k b d ≤ optCost w k a d + optCost w k b c`
   - `optCost_bounded_forest_step_h_convex`: plugs `optCost_quadrangle_ineq` directly into
     `bounded_forest_step_h_convex` with **zero** unproved hypotheses!
-/

namespace KaryAlphabetic

/-! ## Section 1: Array Slices and Prefix Sums -/

/-- Contiguous slice `[w a, w (a+1), ..., w (a+len-1)]`. -/
def slice (w : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | a, len + 1 => w a :: slice w (a + 1) len

theorem slice_length (w : Nat → Nat) (a len : Nat) :
    (slice w a len).length = len := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih => simp [slice, ih]

theorem slice_append (w : Nat → Nat) (a len1 len2 : Nat) :
    slice w a (len1 + len2) = slice w a len1 ++ slice w (a + len1) len2 := by
  induction len1 generalizing a with
  | zero => simp [slice]
  | succ len1 ih =>
    have h1 : (len1 + 1) + len2 = (len1 + len2) + 1 := by omega
    rw [h1]
    simp only [slice, List.cons_append]
    rw [ih (a + 1)]
    rw [show a + 1 + len1 = a + (len1 + 1) by omega]

theorem slice_split_at (w : Nat → Nat) (a len p : Nat) (hp : p < len) :
    slice w a len = slice w a p ++ [w (a + p)] ++ slice w (a + p + 1) (len - p - 1) := by
  have hlen : len = p + (1 + (len - p - 1)) := by omega
  conv => lhs; rw [hlen]
  rw [slice_append, slice_append]
  simp only [slice, List.append_assoc]

theorem listSum_slice (w : Nat → Nat) (a len : Nat) :
    listSum (slice w a len) = rangeSum w a len := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih => simp [slice, listSum, rangeSum, ih]

theorem rangeSum_mono (w : Nat → Nat) {a b : Nat} (hab : a ≤ b) :
    rangeSum w 0 a ≤ rangeSum w 0 b := by
  have hb : b = a + (b - a) := by omega
  rw [hb, rangeSum_add]
  omega

theorem sliceSum_quadrangle (w : Nat → Nat) {a b c d : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    rangeSum w a (c - a) + rangeSum w b (d - b) =
      rangeSum w a (d - a) + rangeSum w b (c - b) := by
  have h1 : rangeSum w a (c - a) = rangeSum w a (b - a) + rangeSum w b (c - b) := by
    have he : c - a = (b - a) + (c - b) := by omega
    rw [he, rangeSum_add, show a + (b - a) = b by omega]
  have h2 : rangeSum w a (d - a) = rangeSum w a (b - a) + rangeSum w b (d - b) := by
    have he : d - a = (b - a) + (d - b) := by omega
    rw [he, rangeSum_add, show a + (b - a) = b by omega]
  omega

/-! ## Section 2: Basic Tree Helpers & Single-Leaf Deletion Auxiliary Operation -/

theorem OTree.leaves_length_pos_full {k : Nat} (hk : k ≥ 2) :
    (t : OTree) → t.IsFullK k → 1 ≤ t.leaves.length
  | .leaf _, _ => by simp [OTree.leaves]
  | .node [], ⟨hlen, _⟩ => by simp at hlen; omega
  | .node (c :: cs), ⟨_, hc, _⟩ => by
    simp only [OTree.leaves, OTree.leavesList, List.length_append]
    have := OTree.leaves_length_pos_full hk c hc
    omega

theorem OTree.leavesList_length_ge_length {k : Nat} (hk : k ≥ 2) :
    (ts : List OTree) → OTree.IsFullKList k ts → ts.length ≤ (OTree.leavesList ts).length
  | [], _ => by simp [OTree.leavesList]
  | t :: ts, ⟨ht, hts⟩ => by
    simp only [OTree.leavesList, List.length_append, List.length_cons]
    have h1 := OTree.leaves_length_pos_full hk t ht
    have h2 := OTree.leavesList_length_ge_length hk ts hts
    omega

/-- Minimum number of strict full-`k`-ary trees needed to cover `n` leaves (`h = k - 1`). -/
def minCount (h n : Nat) : Nat :=
  if n = 0 then 0 else ((n - 1) % h) + 1

theorem minCount_le (h n : Nat) (hh : h ≥ 1) : minCount h n ≤ h := by
  unfold minCount
  split
  · omega
  · have := Nat.mod_lt (n - 1) (by omega : 0 < h)
    omega

theorem minCount_eq_of_bounds {h n m : Nat} (hh : h ≥ 1) (hn : 1 ≤ n)
    (hm1 : 1 ≤ m) (hm2 : m ≤ h) (hmod : n % h = m % h) :
    minCount h n = m := by
  unfold minCount
  have hn0 : n ≠ 0 := by omega
  simp only [hn0, ↓reduceIte]
  have h1 : (n - 1) % h = (m - 1) % h := by
    have ha : ((n - 1) + 1) % h = ((m - 1) + 1) % h := by
      rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega, hmod]
    have hb : (1 % h + (n - 1) % h) % h = (1 % h + (m - 1) % h) % h := by
      rw [Nat.add_comm (1 % h) ((n - 1) % h), Nat.add_comm (1 % h) ((m - 1) % h)]
      rw [← Nat.add_mod, ha, Nat.add_mod]
    exact mod_cancel_left hh (Nat.mod_lt 1 (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hb
  have hm_lt : m - 1 < h := by omega
  rw [h1, Nat.mod_eq_of_lt hm_lt]
  omega

/-- Reduce any forest of at most `2 * (k - 1)` full-`k`-ary trees to `minCount (k - 1)` trees
    by merging at most one contiguous block of `k` trees, with extra cost `≤ weightList ts`. -/
theorem reduce_forest {k : Nat} (hk : k ≥ 2) (ts : List OTree)
    (hfull : OTree.IsFullKList k ts)
    (hlen : ts.length ≤ 2 * (k - 1)) :
    ∃ ts' : List OTree,
      OTree.IsFullKList k ts' ∧
      OTree.leavesList ts' = OTree.leavesList ts ∧
      ts'.length = minCount (k - 1) (OTree.leavesList ts).length ∧
      OTree.mergeCostList ts' ≤ OTree.mergeCostList ts + OTree.weightList ts := by
  by_cases hle : ts.length ≤ k - 1
  · refine ⟨ts, hfull, rfl, ?_, by omega⟩
    cases ts with
    | nil => simp [OTree.leavesList, minCount]
    | cons t rest =>
      have hge := OTree.leavesList_length_ge_length hk (t :: rest) hfull
      have hmod := OTree.leavesList_length_mod hk (t :: rest) hfull
      exact (minCount_eq_of_bounds (by omega) (by simp at hge; omega) (by simp) hle hmod).symm
  · let ts' : List OTree := OTree.node (ts.take k) :: ts.drop k
    have hk_le : k ≤ ts.length := by omega
    have htake_len : (ts.take k).length = k := by simp [List.length_take]; omega
    have hfull' : OTree.IsFullKList k ts' := by
      refine ⟨⟨htake_len, OTree.isFullKList_take k ts hfull⟩, OTree.isFullKList_drop k ts hfull⟩
    have hleaves' : OTree.leavesList ts' = OTree.leavesList ts := by
      simp only [ts', OTree.leavesList, OTree.leaves]
      rw [← OTree.leavesList_append, List.take_append_drop]
    have hlen' : ts'.length = ts.length - (k - 1) := by
      simp [ts', List.length_drop]
      omega
    have hge := OTree.leavesList_length_ge_length hk ts hfull
    have hmod_orig := OTree.leavesList_length_mod hk ts hfull
    have hmod' : (OTree.leavesList ts).length % (k - 1) = ts'.length % (k - 1) := by
      rw [hmod_orig, hlen']
      have hts_eq : ts.length = (ts.length - (k - 1)) + (k - 1) := by omega
      conv => lhs; rw [hts_eq]
      exact Nat.add_mod_right _ _
    have hmc : OTree.mergeCostList ts' ≤ OTree.mergeCostList ts + OTree.weightList ts := by
      have heq_mc : OTree.mergeCostList ts =
          OTree.mergeCostList (ts.take k) + OTree.mergeCostList (ts.drop k) := by
        rw [← OTree.mergeCostList_append, List.take_append_drop]
      have heq_w : OTree.weightList ts =
          OTree.weightList (ts.take k) + OTree.weightList (ts.drop k) := by
        rw [← OTree.weightList_append, List.take_append_drop]
      simp only [ts', OTree.mergeCostList, OTree.mergeCost]
      omega
    refine ⟨ts', hfull', hleaves', ?_, hmc⟩
    exact (minCount_eq_of_bounds (by omega) (by omega) (by omega) (by omega) hmod').symm

/-- Locate the unique child in `cs` containing the designated leaf at `L ++ [az] ++ R`. -/
theorem split_leavesList (cs : List OTree) (L R : List Nat) (az : Nat)
    (h : OTree.leavesList cs = L ++ [az] ++ R) :
    ∃ csL u csR uL uR,
      cs = csL ++ [u] ++ csR ∧
      u.leaves = uL ++ [az] ++ uR ∧
      L = OTree.leavesList csL ++ uL ∧
      R = uR ++ OTree.leavesList csR := by
  induction cs generalizing L with
  | nil =>
    simp [OTree.leavesList] at h
  | cons c cs' ih =>
    simp only [OTree.leavesList] at h
    by_cases hlt : L.length < c.leaves.length
    · -- `az` falls inside `c`!
      have htake : c.leaves.take L.length = L := by
        have ht := congrArg (List.take L.length) h
        rw [List.take_append_of_le_length (by omega)] at ht
        rw [List.append_assoc, List.take_left] at ht
        exact ht
      have hdrop : c.leaves.drop L.length ++ OTree.leavesList cs' = [az] ++ R := by
        have hd := congrArg (List.drop L.length) h
        rw [List.drop_append_of_le_length (by omega)] at hd
        rw [List.append_assoc, List.drop_left] at hd
        exact hd
      have hd_pos : 0 < (c.leaves.drop L.length).length := by
        simp [List.length_drop]; omega
      cases hcd : c.leaves.drop L.length with
      | nil => simp [hcd] at hd_pos
      | cons x rest =>
        rw [hcd] at hdrop
        simp only [List.cons_append, List.cons.injEq] at hdrop
        obtain ⟨hx, hrest⟩ := hdrop
        subst hx
        refine ⟨[], c, cs', L, rest, by simp, ?_, by simp [OTree.leavesList], hrest.symm⟩
        have htd := List.take_append_drop L.length c.leaves
        rw [htake, hcd] at htd
        simpa [List.append_assoc] using htd.symm
    · -- `az` falls in `cs'`!
      have hle : c.leaves.length ≤ L.length := by omega
      have htakeL : L.take c.leaves.length = c.leaves := by
        have ht := congrArg (List.take c.leaves.length) h
        rw [List.take_left] at ht
        rw [List.append_assoc, List.take_append_of_le_length hle] at ht
        exact ht.symm
      have hdropL : OTree.leavesList cs' = L.drop c.leaves.length ++ [az] ++ R := by
        have hd := congrArg (List.drop c.leaves.length) h
        rw [List.drop_left] at hd
        rw [List.append_assoc, List.drop_append_of_le_length hle] at hd
        simpa [List.append_assoc] using hd
      obtain ⟨csL, u, csR, uL, uR, hcs, hu, hL', hR'⟩ := ih (L.drop c.leaves.length) hdropL
      refine ⟨c :: csL, u, csR, uL, uR, by simp [hcs], hu, ?_, hR'⟩
      simp only [OTree.leavesList, List.append_assoc]
      have htd := List.take_append_drop c.leaves.length L
      rw [htakeL, hL'] at htd
      exact htd.symm

/-- **Theorem 6 (Section 2 Auxiliary Operation — Single-Leaf Deletion)**:
    Deleting any designated leaf `az` from a strict full `k`-ary tree `t` (`k ≥ 2`) yields
    minimal-count left and right full-`k`-ary forests `fl`, `fr` whose combined merge cost
    is at most `t.mergeCost - az` (when `t` is a non-leaf node) and at most `t.mergeCost`
    (when `t` is a single leaf). -/
theorem delete_leaf_min_forests {k : Nat} (hk : k ≥ 2) :
    ∀ (n : Nat) (t : OTree) (L R : List Nat) (az : Nat),
      t.leaves.length = n →
      t.IsFullK k →
      t.leaves = L ++ [az] ++ R →
      ∃ fl fr : List OTree,
        OTree.IsFullKList k fl ∧
        OTree.IsFullKList k fr ∧
        OTree.leavesList fl = L ∧
        OTree.leavesList fr = R ∧
        fl.length = minCount (k - 1) L.length ∧
        fr.length = minCount (k - 1) R.length ∧
        OTree.mergeCostList fl + OTree.mergeCostList fr +
          (match t with | .leaf _ => 0 | .node _ => az) ≤ t.mergeCost := by
  intro n
  refine Nat.strongRecOn (motive := fun n => ∀ (t : OTree) (L R : List Nat) (az : Nat),
      t.leaves.length = n → t.IsFullK k → t.leaves = L ++ [az] ++ R →
      ∃ fl fr : List OTree,
        OTree.IsFullKList k fl ∧ OTree.IsFullKList k fr ∧
        OTree.leavesList fl = L ∧ OTree.leavesList fr = R ∧
        fl.length = minCount (k - 1) L.length ∧ fr.length = minCount (k - 1) R.length ∧
        OTree.mergeCostList fl + OTree.mergeCostList fr +
          (match t with | .leaf _ => 0 | .node _ => az) ≤ t.mergeCost) n (fun n ih => by
    intro t L R az hlen hfull hleaves
    cases t with
    | leaf w =>
      simp only [OTree.leaves] at hleaves
      have hL0 : L.length = 0 := by
        have := congrArg List.length hleaves; simp at this; omega
      have hR0 : R.length = 0 := by
        have := congrArg List.length hleaves; simp at this; omega
      have hLnil : L = [] := List.eq_nil_of_length_eq_zero hL0
      have hRnil : R = [] := List.eq_nil_of_length_eq_zero hR0
      subst hLnil; subst hRnil
      exact ⟨[], [], trivial, trivial, rfl, rfl, rfl, rfl, by simp [OTree.mergeCostList, OTree.mergeCost]⟩
    | node cs =>
      obtain ⟨hcs_len, hcs_full⟩ := hfull
      simp only [OTree.leaves] at hleaves
      obtain ⟨csL, u, csR, uL, uR, hcs_eq, hu_leaves, hL_eq, hR_eq⟩ :=
        split_leavesList cs L R az hleaves
      -- Extract `IsFullK` on `csL`, `u`, `csR`
      have hfull_split : OTree.IsFullKList k csL ∧ u.IsFullK k ∧ OTree.IsFullKList k csR := by
        rw [hcs_eq, OTree.isFullKList_append, OTree.isFullKList_append] at hcs_full
        exact ⟨hcs_full.1.1, hcs_full.1.2.1, hcs_full.2⟩
      obtain ⟨hfullL, hfull_u, hfullR⟩ := hfull_split
      -- `u.leaves.length < n` because `cs.length = k ≥ 2` and every other child has ≥ 1 leaf
      have hcsL_csR_len : csL.length + csR.length = k - 1 := by
        have := congrArg List.length hcs_eq; simp at this; omega
      have hu_lt : u.leaves.length < n := by
        have hleaves_len : (OTree.leavesList cs).length =
            (OTree.leavesList csL).length + u.leaves.length + (OTree.leavesList csR).length := by
          rw [hcs_eq, OTree.leavesList_append, OTree.leavesList_append]
          simp [OTree.leavesList, List.length_append, Nat.add_assoc]
        have hgeL := OTree.leavesList_length_ge_length hk csL hfullL
        have hgeR := OTree.leavesList_length_ge_length hk csR hfullR
        simp only [OTree.leaves] at hlen
        omega
      -- Apply IH to `u`
      obtain ⟨fl_u, fr_u, hfl_u_full, hfr_u_full, hfl_u_lv, hfr_u_lv, hfl_u_len, hfr_u_len, h_u_cost⟩ :=
        ih u.leaves.length hu_lt u uL uR az rfl hfull_u hu_leaves
      -- Reduce `csL ++ fl_u` on left and `fr_u ++ csR` on right!
      have hcandL_len : (csL ++ fl_u).length ≤ 2 * (k - 1) := by
        simp only [List.length_append, hfl_u_len]
        have := minCount_le (k - 1) uL.length (by omega)
        omega
      have hcandR_len : (fr_u ++ csR).length ≤ 2 * (k - 1) := by
        simp only [List.length_append, hfr_u_len]
        have := minCount_le (k - 1) uR.length (by omega)
        omega
      obtain ⟨fl, hfl_full, hfl_lv, hfl_len, hfl_cost⟩ :=
        reduce_forest hk (csL ++ fl_u) ((OTree.isFullKList_append _ _).mpr ⟨hfullL, hfl_u_full⟩) hcandL_len
      obtain ⟨fr, hfr_full, hfr_lv, hfr_len, hfr_cost⟩ :=
        reduce_forest hk (fr_u ++ csR) ((OTree.isFullKList_append _ _).mpr ⟨hfr_u_full, hfullR⟩) hcandR_len
      have hfl_L : OTree.leavesList fl = L := by
        rw [hfl_lv, OTree.leavesList_append, hfl_u_lv, hL_eq]
      have hfr_R : OTree.leavesList fr = R := by
        rw [hfr_lv, OTree.leavesList_append, hfr_u_lv, hR_eq]
      refine ⟨fl, fr, hfl_full, hfr_full, hfl_L, hfr_R, ?_, ?_, ?_⟩
      · rw [hfl_len, OTree.leavesList_append, hfl_u_lv, hL_eq]
      · rw [hfr_len, OTree.leavesList_append, hfr_u_lv, hR_eq]
      · -- Exact cost accounting: extra root merges ≤ listSum L + listSum R = weightList cs - az!
        have hw_cs : OTree.weightList cs = listSum L + az + listSum R := by
          rw [OTree.weightList_eq_sum_leaves, hleaves, listSum_append, listSum_append]
          simp [listSum]
        have hw_candL : OTree.weightList (csL ++ fl_u) = listSum L := by
          rw [OTree.weightList_eq_sum_leaves, OTree.leavesList_append, hfl_u_lv, hL_eq]
        have hw_candR : OTree.weightList (fr_u ++ csR) = listSum R := by
          rw [OTree.weightList_eq_sum_leaves, OTree.leavesList_append, hfr_u_lv, hR_eq]
        have hmc_cs : OTree.mergeCostList cs =
            OTree.mergeCostList csL + u.mergeCost + OTree.mergeCostList csR := by
          rw [hcs_eq, OTree.mergeCostList_append, OTree.mergeCostList_append]
          simp [OTree.mergeCostList]
        have hmc_candL : OTree.mergeCostList (csL ++ fl_u) =
            OTree.mergeCostList csL + OTree.mergeCostList fl_u := OTree.mergeCostList_append _ _
        have hmc_candR : OTree.mergeCostList (fr_u ++ csR) =
            OTree.mergeCostList fr_u + OTree.mergeCostList csR := OTree.mergeCostList_append _ _
        simp only [OTree.mergeCost]
        omega)

/-! ## Section 3: Child Endpoints & Constructive Quadrangle Recombination -/

/-- Valid strict full-`k`-ary tree covering half-open interval `[a, b)` of `w`. -/
def ValidTree (w : Nat → Nat) (k a b : Nat) (t : OTree) : Prop :=
  t.IsFullK k ∧ t.leaves = slice w a (b - a)

/-- Prefix leaf-endpoint function for a list of trees starting at index `a`. -/
def childEP (cs : List OTree) (a i : Nat) : Nat :=
  a + (OTree.leavesList (cs.take i)).length

theorem childEP_zero (cs : List OTree) (a : Nat) : childEP cs a 0 = a := by
  simp [childEP, OTree.leavesList]

theorem childEP_length (cs : List OTree) (a : Nat) :
    childEP cs a cs.length = a + (OTree.leavesList cs).length := by
  simp [childEP]

theorem childEP_ge (cs : List OTree) (a i : Nat) : a ≤ childEP cs a i := by
  unfold childEP; omega

theorem childEP_le_end (cs : List OTree) (a i : Nat) :
    childEP cs a i ≤ childEP cs a cs.length := by
  unfold childEP
  rw [List.take_of_length_le (Nat.le_refl _)]
  have htd := List.take_append_drop i cs
  have hle : (OTree.leavesList (cs.take i)).length ≤ (OTree.leavesList cs).length := by
    conv => rhs; rw [← htd, OTree.leavesList_append]
    simp [List.length_append]
  omega

theorem childEP_step (cs : List OTree) (a i : Nat) (hi : i < cs.length) :
    childEP cs a (i + 1) = childEP cs a i + (cs[i]'hi).leaves.length := by
  unfold childEP
  rw [List.take_succ_eq_append_getElem hi, OTree.leavesList_append]
  simp [OTree.leavesList, List.length_append, Nat.add_assoc]

theorem childEP_inc {k : Nat} (hk : k ≥ 2) (cs : List OTree) (a i : Nat)
    (hfull : OTree.IsFullKList k cs) (hi : i < cs.length) :
    childEP cs a i < childEP cs a (i + 1) := by
  rw [childEP_step cs a i hi]
  have h1 : (cs[i]'hi).IsFullK k := by
    have htd := List.take_append_drop i cs
    have hdrop : cs.drop i = (cs[i]'hi) :: cs.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [← htd, hdrop, OTree.isFullKList_append] at hfull
    exact hfull.2.1
  have hpos := OTree.leaves_length_pos_full hk _ h1
  omega

theorem childEP_mod {k : Nat} (hk : k ≥ 2) (cs : List OTree) (a i : Nat)
    (hfull : OTree.IsFullKList k cs) (hi : i ≤ cs.length) :
    childEP cs a i % (k - 1) = (a + i) % (k - 1) := by
  unfold childEP
  have htake_full := OTree.isFullKList_take i cs hfull
  have hmod := OTree.leavesList_length_mod hk (cs.take i) htake_full
  have htake_len : (cs.take i).length = i := by simp [List.length_take]; omega
  rw [htake_len] at hmod
  rw [Nat.add_mod, hmod, ← Nat.add_mod]

theorem child_isFullK {k : Nat} (cs : List OTree) (i : Nat)
    (hfull : OTree.IsFullKList k cs) (hi : i < cs.length) :
    (cs[i]'hi).IsFullK k := by
  have htd := List.take_append_drop i cs
  have hdrop : cs.drop i = (cs[i]'hi) :: cs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [← htd, hdrop, OTree.isFullKList_append] at hfull
  exact hfull.2.1

theorem child_leaves_eq (w : Nat → Nat) (cs : List OTree) (a len i : Nat)
    (hleaves : OTree.leavesList cs = slice w a len) (hi : i < cs.length) :
    (cs[i]'hi).leaves = slice w (childEP cs a i) (childEP cs a (i + 1) - childEP cs a i) := by
  have hsplit : cs = cs.take i ++ [cs[i]'hi] ++ cs.drop (i + 1) := by simp
  have hlv : OTree.leavesList cs =
      OTree.leavesList (cs.take i) ++ (cs[i]'hi).leaves ++ OTree.leavesList (cs.drop (i + 1)) := by
    conv => lhs; rw [hsplit]
    rw [OTree.leavesList_append, OTree.leavesList_append]
    simp [OTree.leavesList]
  have hlen_sum : (OTree.leavesList (cs.take i)).length + (cs[i]'hi).leaves.length +
      (OTree.leavesList (cs.drop (i + 1))).length = len := by
    have := congrArg List.length (hlv.symm.trans hleaves)
    simp [List.length_append, slice_length] at this
    omega
  have hslice_split : slice w a len =
      slice w a (OTree.leavesList (cs.take i)).length ++
      slice w (childEP cs a i) (cs[i]'hi).leaves.length ++
      slice w (childEP cs a i + (cs[i]'hi).leaves.length) (OTree.leavesList (cs.drop (i + 1))).length := by
    have heq : len = (OTree.leavesList (cs.take i)).length +
        ((cs[i]'hi).leaves.length + (OTree.leavesList (cs.drop (i + 1))).length) := by omega
    conv => lhs; rw [heq]
    rw [slice_append, slice_append]
    simp only [childEP, List.append_assoc]
  have hcomb := hlv.symm.trans (hleaves.trans hslice_split)
  have hdrop1 := congrArg (List.drop (OTree.leavesList (cs.take i)).length) hcomb
  rw [List.append_assoc, List.drop_left] at hdrop1
  rw [List.append_assoc, List.drop_left' (slice_length _ _ _)] at hdrop1
  have htake1 := congrArg (List.take (cs[i]'hi).leaves.length) hdrop1
  rw [List.take_left, List.take_left' (slice_length _ _ _)] at htake1
  have hstep := childEP_step cs a i hi
  rw [show childEP cs a (i + 1) - childEP cs a i = (cs[i]'hi).leaves.length by omega]
  exact htake1

theorem take_leaves_eq (w : Nat → Nat) (cs : List OTree) (a len i : Nat)
    (hleaves : OTree.leavesList cs = slice w a len) (_hi : i ≤ cs.length) :
    OTree.leavesList (cs.take i) = slice w a (childEP cs a i - a) := by
  have htd := List.take_append_drop i cs
  have hlv : OTree.leavesList (cs.take i) ++ OTree.leavesList (cs.drop i) = slice w a len := by
    rw [← OTree.leavesList_append, htd, hleaves]
  have hle : (OTree.leavesList (cs.take i)).length ≤ len := by
    have := congrArg List.length hlv; simp [slice_length] at this; omega
  have htake := congrArg (List.take (OTree.leavesList (cs.take i)).length) hlv
  rw [List.take_left] at htake
  have hsp : slice w a len = slice w a (OTree.leavesList (cs.take i)).length ++
      slice w (a + (OTree.leavesList (cs.take i)).length) (len - (OTree.leavesList (cs.take i)).length) := by
    conv => lhs; rw [show len = (OTree.leavesList (cs.take i)).length + (len - (OTree.leavesList (cs.take i)).length) by omega]
    exact slice_append w a _ _
  rw [hsp, List.take_left' (slice_length _ _ _)] at htake
  rw [show childEP cs a i - a = (OTree.leavesList (cs.take i)).length by unfold childEP; omega]
  exact htake

theorem drop_leaves_eq (w : Nat → Nat) (cs : List OTree) (a len i : Nat)
    (hleaves : OTree.leavesList cs = slice w a len) (_hi : i ≤ cs.length) :
    OTree.leavesList (cs.drop i) = slice w (childEP cs a i) (a + len - childEP cs a i) := by
  have htd := List.take_append_drop i cs
  have hlv : OTree.leavesList (cs.take i) ++ OTree.leavesList (cs.drop i) = slice w a len := by
    rw [← OTree.leavesList_append, htd, hleaves]
  have hle : (OTree.leavesList (cs.take i)).length ≤ len := by
    have := congrArg List.length hlv; simp [slice_length] at this; omega
  have hdrop := congrArg (List.drop (OTree.leavesList (cs.take i)).length) hlv
  rw [List.drop_left] at hdrop
  have hsp : slice w a len = slice w a (OTree.leavesList (cs.take i)).length ++
      slice w (a + (OTree.leavesList (cs.take i)).length) (len - (OTree.leavesList (cs.take i)).length) := by
    conv => lhs; rw [show len = (OTree.leavesList (cs.take i)).length + (len - (OTree.leavesList (cs.take i)).length) by omega]
    exact slice_append w a _ _
  rw [hsp, List.drop_left' (slice_length _ _ _)] at hdrop
  simp only [childEP]
  rw [show a + len - (a + (OTree.leavesList (cs.take i)).length) = len - (OTree.leavesList (cs.take i)).length by omega]
  exact hdrop

/-- Find the unique child index `idx < cs.length` containing position `b ∈ [a, a + len)`. -/
theorem exists_child_containing (cs : List OTree) (a b : Nat)
    (hlo : a ≤ b) (hhi : b < childEP cs a cs.length) :
    ∃ idx, idx < cs.length ∧ childEP cs a idx ≤ b ∧ b < childEP cs a (idx + 1) := by
  suffices ∀ m, m ≤ cs.length → b < childEP cs a m →
      ∃ idx, idx < m ∧ childEP cs a idx ≤ b ∧ b < childEP cs a (idx + 1) by
    obtain ⟨idx, hlt, h1, h2⟩ := this cs.length (Nat.le_refl _) hhi
    exact ⟨idx, hlt, h1, h2⟩
  intro m
  induction m with
  | zero =>
    intro _ hb
    rw [childEP_zero] at hb
    omega
  | succ m ih =>
    intro hm hb
    by_cases hmid : b < childEP cs a m
    · obtain ⟨idx, hlt, h1, h2⟩ := ih (by omega) hmid
      exact ⟨idx, by omega, h1, h2⟩
    · exact ⟨m, by omega, by omega, hb⟩

/-- **Theorem 7 (Constructive Congruence-Class Quadrangle Recombination, Arbitrary `k ≥ 2`)**:
    For any `k ≥ 2` (`h = k - 1`), any weight function `w : Nat → Nat`, any `a ≤ b < c ≤ d`
    with `a % h = b % h` and `c % h = d % h`, and any valid strict full-`k`-ary trees
    `T_ad` on `[a, d)` and `T_bc` on `[b, c)`, there exist valid strict full-`k`-ary trees
    `T_ac` on `[a, c)` and `T_bd` on `[b, d)` such that
    `T_ac.mergeCost + T_bd.mergeCost ≤ T_ad.mergeCost + T_bc.mergeCost`. -/
theorem quadrangle_recombination (w : Nat → Nat) (k : Nat) (hk : k ≥ 2) :
    ∀ (span a b c d : Nat) (T_ad T_bc : OTree),
      d - a = span →
      a ≤ b → b < c → c ≤ d →
      a % (k - 1) = b % (k - 1) →
      c % (k - 1) = d % (k - 1) →
      ValidTree w k a d T_ad →
      ValidTree w k b c T_bc →
      ∃ T_ac T_bd : OTree,
        ValidTree w k a c T_ac ∧
        ValidTree w k b d T_bd ∧
        T_ac.mergeCost + T_bd.mergeCost ≤ T_ad.mergeCost + T_bc.mergeCost := by
  intro span
  refine Nat.strongRecOn (motive := fun span => ∀ (a b c d : Nat) (T_ad T_bc : OTree),
      d - a = span → a ≤ b → b < c → c ≤ d →
      a % (k - 1) = b % (k - 1) → c % (k - 1) = d % (k - 1) →
      ValidTree w k a d T_ad → ValidTree w k b c T_bc →
      ∃ T_ac T_bd : OTree,
        ValidTree w k a c T_ac ∧ ValidTree w k b d T_bd ∧
        T_ac.mergeCost + T_bd.mergeCost ≤ T_ad.mergeCost + T_bc.mergeCost) span (fun span ih => by
    intro a b c d T_ad T_bc hspan hab hbc hcd hmod_ab hmod_cd hTad hTbc
    -- Degenerate endpoint equalities
    by_cases heq_ab : a = b
    · subst heq_ab
      exact ⟨T_bc, T_ad, hTbc, hTad, by omega⟩
    by_cases heq_cd : c = d
    · subst heq_cd
      exact ⟨T_ad, T_bc, hTad, hTbc, by omega⟩
    -- Main strict case: a < b < c < d, so d - a ≥ 3 and T_ad must be `.node cs_ad`
    have hab_lt : a < b := by omega
    have hcd_lt : c < d := by omega
    cases T_ad with
    | leaf w0 =>
      have := congrArg List.length hTad.2
      simp [OTree.leaves, slice_length] at this
      omega
    | node cs_ad =>
      obtain ⟨⟨hcs_ad_len, hcs_ad_full⟩, hcs_ad_lv⟩ := hTad
      simp only [OTree.leaves] at hcs_ad_lv
      have hEP_ad_end : childEP cs_ad a cs_ad.length = d := by
        rw [childEP_length, hcs_ad_lv, slice_length]; omega
      -- Split on single-leaf overlap (`c = b + 1`) vs multi-leaf overlap (`c > b + 1`)
      by_cases hsingle : c = b + 1
      · -- Subcase 1: Single-leaf overlap `z = b`, `c = b + 1`
        subst hsingle
        obtain ⟨idx, hidx_lt, hlo_b, hhi_b⟩ :=
          exists_child_containing cs_ad a b hab (by rw [hEP_ad_end]; omega)
        have hidx_lt_k : idx < k := by omega
        -- Subcase 1a: `idx = 0` (leaf `b` is inside the first root child)
        by_cases hidx0 : idx = 0
        · subst hidx0
          let p1 := childEP cs_ad a 1
          have hb_lt_p1 : b < p1 := by simpa [p1] using hhi_b
          have h0_full : (cs_ad[0]'hidx_lt).IsFullK k := child_isFullK cs_ad 0 hcs_ad_full hidx_lt
          have h0_lv : (cs_ad[0]'hidx_lt).leaves = slice w a (p1 - a) := by
            have := child_leaves_eq w cs_ad a (d - a) 0 hcs_ad_lv hidx_lt
            simpa [childEP_zero, p1] using this
          have hp1_le_d : p1 ≤ d := by
            have := childEP_le_end cs_ad a 1
            rw [hEP_ad_end] at this; exact this
          have hp1_lt_d : p1 < d := by
            have hdrop_full := OTree.isFullKList_drop 1 cs_ad hcs_ad_full
            have hge := OTree.leavesList_length_ge_length hk (cs_ad.drop 1) hdrop_full
            have hdrop_len : (cs_ad.drop 1).length = k - 1 := by simp [hcs_ad_len]
            have hdl := drop_leaves_eq w cs_ad a (d - a) 1 hcs_ad_lv (by omega)
            have hlen_dl := congrArg List.length hdl
            simp only [slice_length] at hlen_dl
            have hpa_eq : a + (d - a) - childEP cs_ad a 1 = d - p1 := by omega
            omega
          have hp1_mod : (b + 1) % (k - 1) = p1 % (k - 1) := by
            rw [childEP_mod hk cs_ad a 1 hcs_ad_full (by omega)]
            rw [Nat.add_mod, ← hmod_ab, ← Nat.add_mod]
          obtain ⟨T_ac, T_bp1, hTac, hTbp1, hcost_ih⟩ :=
            ih (p1 - a) (by omega) a b (b + 1) p1 (cs_ad[0]'hidx_lt) T_bc rfl
              hab (by omega) (by omega) hmod_ab hp1_mod ⟨h0_full, h0_lv⟩ hTbc
          let T_bd := OTree.node (T_bp1 :: cs_ad.drop 1)
          have hTbd_full : T_bd.IsFullK k := by
            refine ⟨by simp [hcs_ad_len]; omega, hTbp1.1, OTree.isFullKList_drop 1 cs_ad hcs_ad_full⟩
          have hTbd_lv : T_bd.leaves = slice w b (d - b) := by
            simp only [T_bd, OTree.leaves, OTree.leavesList, hTbp1.2]
            rw [drop_leaves_eq w cs_ad a (d - a) 1 hcs_ad_lv (by omega)]
            have ha_d : a + (d - a) - childEP cs_ad a 1 = d - p1 := by omega
            rw [ha_d, show d - b = (p1 - b) + (d - p1) by omega, slice_append]
            rw [show b + (p1 - b) = p1 by omega]
          have hcs_ad_split : cs_ad = (cs_ad[0]'hidx_lt) :: cs_ad.drop 1 := by
            have := List.drop_eq_getElem_cons hidx_lt
            simpa using this
          have hmc_ad : (OTree.node cs_ad).mergeCost =
              rangeSum w a (d - a) + (cs_ad[0]'hidx_lt).mergeCost + OTree.mergeCostList (cs_ad.drop 1) := by
            simp only [OTree.mergeCost, OTree.weightList_eq_sum_leaves, hcs_ad_lv, listSum_slice]
            conv => lhs; rw [hcs_ad_split]
            simp [OTree.mergeCostList, Nat.add_assoc]
          have hmc_bd : T_bd.mergeCost =
              rangeSum w b (d - b) + T_bp1.mergeCost + OTree.mergeCostList (cs_ad.drop 1) := by
            simp only [T_bd, OTree.mergeCost, OTree.weightList_eq_sum_leaves]
            have hlv_eq : OTree.leavesList (T_bp1 :: cs_ad.drop 1) = slice w b (d - b) := hTbd_lv
            rw [hlv_eq, listSum_slice]
            simp [OTree.mergeCostList, Nat.add_assoc]
          have hw_le : rangeSum w b (d - b) ≤ rangeSum w a (d - a) := by
            have hsp : rangeSum w a (d - a) = rangeSum w a (b - a) + rangeSum w b (d - b) := by
              rw [show d - a = (b - a) + (d - b) by omega, rangeSum_add, show a + (b - a) = b by omega]
            omega
          exact ⟨T_ac, T_bd, hTac, ⟨hTbd_full, hTbd_lv⟩, by omega⟩
        -- Subcase 1b: `idx = k - 1` (leaf `b` is inside the last root child)
        by_cases hidx_last : idx = k - 1
        · subst hidx_last
          let pk1 := childEP cs_ad a (k - 1)
          have hlast_full : (cs_ad[k - 1]'hidx_lt).IsFullK k := child_isFullK cs_ad (k - 1) hcs_ad_full hidx_lt
          have hEP_last : childEP cs_ad a k = d := by rw [← hcs_ad_len]; exact hEP_ad_end
          have hlast_lv : (cs_ad[k - 1]'hidx_lt).leaves = slice w pk1 (d - pk1) := by
            have := child_leaves_eq w cs_ad a (d - a) (k - 1) hcs_ad_lv hidx_lt
            simpa [show k - 1 + 1 = k by omega, hEP_last, pk1] using this
          have hpk1_gt_a : a < pk1 := by
            have htk_full := OTree.isFullKList_take (k - 1) cs_ad hcs_ad_full
            have hge := OTree.leavesList_length_ge_length hk (cs_ad.take (k - 1)) htk_full
            have htk_len : (cs_ad.take (k - 1)).length = k - 1 := by simp [List.length_take, hcs_ad_len]
            unfold pk1 childEP
            omega
          have hpk1_mod : pk1 % (k - 1) = b % (k - 1) := by
            rw [childEP_mod hk cs_ad a (k - 1) hcs_ad_full (by omega)]
            rw [Nat.add_mod_right, hmod_ab]
          obtain ⟨T_pk1c, T_bd, hTpk1c, hTbd, hcost_ih⟩ :=
            ih (d - pk1) (by omega) pk1 b (b + 1) d (cs_ad[k - 1]'hidx_lt) T_bc rfl
              hlo_b (by omega) (by omega) hpk1_mod hmod_cd ⟨hlast_full, hlast_lv⟩ hTbc
          let T_ac := OTree.node (cs_ad.take (k - 1) ++ [T_pk1c])
          have hTac_full : T_ac.IsFullK k := by
            refine ⟨by simp [List.length_take, hcs_ad_len]; omega,
              (OTree.isFullKList_append _ _).mpr ⟨OTree.isFullKList_take (k - 1) cs_ad hcs_ad_full, hTpk1c.1, trivial⟩⟩
          have hTac_lv : T_ac.leaves = slice w a (b + 1 - a) := by
            simp only [T_ac, OTree.leaves, OTree.leavesList_append, OTree.leavesList, hTpk1c.2, List.append_nil]
            rw [take_leaves_eq w cs_ad a (d - a) (k - 1) hcs_ad_lv (by omega)]
            rw [show b + 1 - a = (pk1 - a) + (b + 1 - pk1) by omega, slice_append]
            rw [show a + (pk1 - a) = pk1 by omega]
          have hcs_ad_split : cs_ad = cs_ad.take (k - 1) ++ [cs_ad[k - 1]'hidx_lt] := by
            have h1 := List.take_append_drop (k - 1) cs_ad
            have h2 : cs_ad.drop (k - 1) = [cs_ad[k - 1]'hidx_lt] := by
              rw [List.drop_eq_getElem_cons hidx_lt]
              have hnil : cs_ad.drop k = [] := List.drop_eq_nil_of_le (by omega)
              rw [show k - 1 + 1 = k by omega, hnil]
            rw [h2] at h1
            exact h1.symm
          have hmc_ad : (OTree.node cs_ad).mergeCost =
              rangeSum w a (d - a) + OTree.mergeCostList (cs_ad.take (k - 1)) + (cs_ad[k - 1]'hidx_lt).mergeCost := by
            simp only [OTree.mergeCost, OTree.weightList_eq_sum_leaves, hcs_ad_lv, listSum_slice]
            conv => lhs; rw [hcs_ad_split, OTree.mergeCostList_append]
            simp [OTree.mergeCostList, Nat.add_assoc]
          have hmc_ac : T_ac.mergeCost =
              rangeSum w a (b + 1 - a) + OTree.mergeCostList (cs_ad.take (k - 1)) + T_pk1c.mergeCost := by
            simp only [T_ac, OTree.mergeCost, OTree.weightList_eq_sum_leaves]
            have hlv_eq : OTree.leavesList (cs_ad.take (k - 1) ++ [T_pk1c]) = slice w a (b + 1 - a) := hTac_lv
            rw [hlv_eq, listSum_slice, OTree.mergeCostList_append]
            simp [OTree.mergeCostList, Nat.add_assoc]
          have hw_le : rangeSum w a (b + 1 - a) ≤ rangeSum w a (d - a) := by
            have hsp : rangeSum w a (d - a) = rangeSum w a (b + 1 - a) + rangeSum w (b + 1) (d - (b + 1)) := by
              rw [show d - a = (b + 1 - a) + (d - (b + 1)) by omega, rangeSum_add, show a + (b + 1 - a) = b + 1 by omega]
            omega
          exact ⟨T_ac, T_bd, ⟨hTac_full, hTac_lv⟩, hTbd, by omega⟩
        -- Subcase 1c: Middle root child `0 < idx < k - 1` (uses Single-Leaf Deletion!)
        · have hidx_pos : 0 < idx := by omega
          have hidx_mid : idx < k - 1 := by omega
          let u := cs_ad[idx]'hidx_lt
          let p_lo := childEP cs_ad a idx
          let p_hi := childEP cs_ad a (idx + 1)
          have hplo_ge_a : a ≤ p_lo := childEP_ge cs_ad a idx
          have hphi_le_d : p_hi ≤ d := by
            have := childEP_le_end cs_ad a (idx + 1)
            rw [hEP_ad_end] at this; exact this
          have hu_full : u.IsFullK k := child_isFullK cs_ad idx hcs_ad_full hidx_lt
          have hu_lv : u.leaves = slice w p_lo (p_hi - p_lo) :=
            child_leaves_eq w cs_ad a (d - a) idx hcs_ad_lv hidx_lt
          -- Compute exact modulos of `b - p_lo` and `p_hi - (b + 1)`!
          have hplo_mod : p_lo % (k - 1) = (b + idx) % (k - 1) := by
            rw [childEP_mod hk cs_ad a idx hcs_ad_full (by omega)]
            rw [Nat.add_mod, hmod_ab, ← Nat.add_mod]
          have hphi_mod : p_hi % (k - 1) = (b + 1 + idx) % (k - 1) := by
            rw [childEP_mod hk cs_ad a (idx + 1) hcs_ad_full (by omega)]
            rw [show a + (idx + 1) = a + (1 + idx) by omega, Nat.add_mod, hmod_ab, ← Nat.add_mod]
            rw [show b + (1 + idx) = b + 1 + idx by omega]
          have hL_mod : (b - p_lo) % (k - 1) = (k - 1 - idx) % (k - 1) := by
            have h1 : (p_lo + (b - p_lo)) % (k - 1) = (p_lo + (k - 1 - idx)) % (k - 1) := by
              rw [show p_lo + (b - p_lo) = b by omega]
              rw [Nat.add_mod, hplo_mod, ← Nat.add_mod]
              rw [show b + idx + (k - 1 - idx) = b + (k - 1) by omega, Nat.add_mod_right]
            have h2 : (p_lo % (k - 1) + (b - p_lo) % (k - 1)) % (k - 1) =
                (p_lo % (k - 1) + (k - 1 - idx) % (k - 1)) % (k - 1) := by
              rw [← Nat.add_mod, h1, Nat.add_mod]
            exact mod_cancel_left (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h2
          have hR_mod : (p_hi - (b + 1)) % (k - 1) = idx % (k - 1) := by
            have h1 : ((b + 1) + (p_hi - (b + 1))) % (k - 1) = ((b + 1) + idx) % (k - 1) := by
              rw [show b + 1 + (p_hi - (b + 1)) = p_hi by omega, hphi_mod]
            have h2 : ((b + 1) % (k - 1) + (p_hi - (b + 1)) % (k - 1)) % (k - 1) =
                ((b + 1) % (k - 1) + idx % (k - 1)) % (k - 1) := by
              rw [← Nat.add_mod, h1, Nat.add_mod]
            exact mod_cancel_left (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h2
          have hL_pos : 1 ≤ b - p_lo := by
            have hnz : (k - 1 - idx) % (k - 1) = k - 1 - idx := Nat.mod_eq_of_lt (by omega)
            rw [hnz] at hL_mod
            by_cases h0 : b - p_lo = 0
            · rw [h0, Nat.zero_mod] at hL_mod; omega
            · omega
          have hR_pos : 1 ≤ p_hi - (b + 1) := by
            have hnz : idx % (k - 1) = idx := Nat.mod_eq_of_lt (by omega)
            rw [hnz] at hR_mod
            by_cases h0 : p_hi - (b + 1) = 0
            · rw [h0, Nat.zero_mod] at hR_mod; omega
            · omega
          -- Therefore `u` has at least 3 leaves, so `u` is a `.node`!
          have hu_lv_split : u.leaves = slice w p_lo (b - p_lo) ++ [w b] ++ slice w (b + 1) (p_hi - (b + 1)) := by
            rw [hu_lv]
            have hsp := slice_split_at w p_lo (p_hi - p_lo) (b - p_lo) (by omega)
            rw [show p_lo + (b - p_lo) = b by omega, show p_hi - p_lo - (b - p_lo) - 1 = p_hi - (b + 1) by omega] at hsp
            exact hsp
          obtain ⟨fl, fr, hfl_full, hfr_full, hfl_lv, hfr_lv, hfl_len, hfr_len, hu_del_cost⟩ :=
            delete_leaf_min_forests hk u.leaves.length u (slice w p_lo (b - p_lo))
              (slice w (b + 1) (p_hi - (b + 1))) (w b) rfl hu_full hu_lv_split
          have hu_save : OTree.mergeCostList fl + OTree.mergeCostList fr + w b ≤ u.mergeCost := by
            cases hu_case : u with
            | leaf _ =>
              rw [hu_case] at hu_lv_split
              have := congrArg List.length hu_lv_split
              simp [OTree.leaves, slice_length] at this
              omega
            | node _ =>
              rw [hu_case] at hu_del_cost
              exact hu_del_cost
          have hfl_exact : fl.length = k - 1 - idx := by
            rw [hfl_len, slice_length]
            exact minCount_eq_of_bounds (by omega) hL_pos (by omega) (by omega) hL_mod
          have hfr_exact : fr.length = idx := by
            rw [hfr_len, slice_length]
            exact minCount_eq_of_bounds (by omega) hR_pos (by omega) (by omega) hR_mod
          -- Build `T_ac` and `T_bd` with exact degree `k`!
          let T_ac := OTree.node (cs_ad.take idx ++ fl ++ [OTree.leaf (w b)])
          let T_bd := OTree.node ([OTree.leaf (w b)] ++ fr ++ cs_ad.drop (idx + 1))
          have hTac_full : T_ac.IsFullK k := by
            refine ⟨by simp [List.length_take, hfl_exact]; omega, ?_⟩
            rw [OTree.isFullKList_append, OTree.isFullKList_append]
            exact ⟨⟨OTree.isFullKList_take idx cs_ad hcs_ad_full, hfl_full⟩, trivial, trivial⟩
          have hTbd_full : T_bd.IsFullK k := by
            refine ⟨by simp [List.length_drop, hfr_exact, hcs_ad_len]; omega, ?_⟩
            rw [OTree.isFullKList_append, OTree.isFullKList_append]
            exact ⟨⟨⟨trivial, trivial⟩, hfr_full⟩, OTree.isFullKList_drop (idx + 1) cs_ad hcs_ad_full⟩
          have hTac_lv : T_ac.leaves = slice w a (b + 1 - a) := by
            simp only [T_ac, OTree.leaves, OTree.leavesList_append, OTree.leavesList, hfl_lv, List.append_nil]
            rw [take_leaves_eq w cs_ad a (d - a) idx hcs_ad_lv (by omega)]
            have h1 : slice w a (p_lo - a) ++ slice w p_lo (b - p_lo) = slice w a (b - a) := by
              rw [show b - a = (p_lo - a) + (b - p_lo) by omega, slice_append, show a + (p_lo - a) = p_lo by omega]
            have h2 : slice w a (b - a) ++ [w b] = slice w a (b + 1 - a) := by
              rw [show b + 1 - a = (b - a) + 1 by omega, slice_append, show a + (b - a) = b by omega]
              rfl
            rw [h1, h2]
          have hTbd_lv : T_bd.leaves = slice w b (d - b) := by
            simp only [T_bd, OTree.leaves, OTree.leavesList_append, OTree.leavesList, hfr_lv, List.append_nil]
            rw [drop_leaves_eq w cs_ad a (d - a) (idx + 1) hcs_ad_lv (by omega)]
            have ha_d : a + (d - a) - p_hi = d - p_hi := by omega
            rw [ha_d]
            have h1 : slice w (b + 1) (p_hi - (b + 1)) ++ slice w p_hi (d - p_hi) = slice w (b + 1) (d - (b + 1)) := by
              rw [show d - (b + 1) = (p_hi - (b + 1)) + (d - p_hi) by omega, slice_append,
                  show b + 1 + (p_hi - (b + 1)) = p_hi by omega]
            rw [List.append_assoc, h1]
            rw [show d - b = 1 + (d - (b + 1)) by omega, slice_append]
            rfl
          have hcs_ad_split : cs_ad = cs_ad.take idx ++ [u] ++ cs_ad.drop (idx + 1) := by
            have h1 := List.take_append_drop idx cs_ad
            have h2 : cs_ad.drop idx = u :: cs_ad.drop (idx + 1) := List.drop_eq_getElem_cons hidx_lt
            rw [h2] at h1
            simpa [List.append_assoc] using h1.symm
          have hmc_ad : (OTree.node cs_ad).mergeCost =
              rangeSum w a (d - a) + OTree.mergeCostList (cs_ad.take idx) + u.mergeCost +
                OTree.mergeCostList (cs_ad.drop (idx + 1)) := by
            simp only [OTree.mergeCost, OTree.weightList_eq_sum_leaves, hcs_ad_lv, listSum_slice]
            conv => lhs; rw [hcs_ad_split, OTree.mergeCostList_append, OTree.mergeCostList_append]
            simp [OTree.mergeCostList, Nat.add_assoc]
          have hmc_ac : T_ac.mergeCost =
              rangeSum w a (b + 1 - a) + OTree.mergeCostList (cs_ad.take idx) + OTree.mergeCostList fl := by
            simp only [T_ac, OTree.mergeCost, OTree.weightList_eq_sum_leaves]
            have hlv_eq : OTree.leavesList (cs_ad.take idx ++ fl ++ [OTree.leaf (w b)]) = slice w a (b + 1 - a) := hTac_lv
            rw [hlv_eq, listSum_slice, OTree.mergeCostList_append, OTree.mergeCostList_append]
            simp [OTree.mergeCostList, OTree.mergeCost, Nat.add_assoc]
          have hmc_bd : T_bd.mergeCost =
              rangeSum w b (d - b) + OTree.mergeCostList fr + OTree.mergeCostList (cs_ad.drop (idx + 1)) := by
            simp only [T_bd, OTree.mergeCost, OTree.weightList_eq_sum_leaves]
            have hlv_eq : OTree.leavesList ([OTree.leaf (w b)] ++ fr ++ cs_ad.drop (idx + 1)) = slice w b (d - b) := hTbd_lv
            rw [hlv_eq, listSum_slice, OTree.mergeCostList_append, OTree.mergeCostList_append]
            simp [OTree.mergeCostList, OTree.mergeCost, Nat.add_assoc]
          have hw_sum : rangeSum w a (b + 1 - a) + rangeSum w b (d - b) =
              rangeSum w a (d - a) + w b := by
            have hq := sliceSum_quadrangle w hab (by omega : b ≤ b + 1) (by omega : b + 1 ≤ d)
            have h1 : rangeSum w b (b + 1 - b) = w b := by simp [rangeSum]
            omega
          exact ⟨T_ac, T_bd, ⟨hTac_full, hTac_lv⟩, ⟨hTbd_full, hTbd_lv⟩, by omega⟩
      · -- Subcase 2: Multi-leaf overlap `c > b + 1`, so `T_bc` is ALSO `.node cs_bc`!
        cases T_bc with
        | leaf w0 =>
          have := congrArg List.length hTbc.2
          simp [OTree.leaves, slice_length] at this
          omega
        | node cs_bc =>
          obtain ⟨⟨hcs_bc_len, hcs_bc_full⟩, hcs_bc_lv⟩ := hTbc
          simp only [OTree.leaves] at hcs_bc_lv
          let P := childEP cs_ad a
          let Q := childEP cs_bc b
          have hP0 : P 0 = a := childEP_zero cs_ad a
          have hQ0 : Q 0 = b := childEP_zero cs_bc b
          have hPk : P k = d := by rw [← hcs_ad_len]; exact hEP_ad_end
          have hQk : Q k = c := by
            rw [← hcs_bc_len]
            unfold Q
            rw [childEP_length, hcs_bc_lv, slice_length]; omega
          -- Apply Discrete Crossing Lemma (`exists_crossing` with shift `h = 0`) on `[0, k]`!
          obtain ⟨t, _, ht_lt, hc1, hc2⟩ :=
            exists_crossing P Q 0 0 k (by omega) (by simp [hP0, hQ0]; omega) (by simp [hPk, hQk]; omega)
          simp only [Nat.add_zero] at hc1 hc2
          have ht_ad : t < cs_ad.length := by omega
          have ht_bc : t < cs_bc.length := by omega
          have hQt_inc : Q t < Q (t + 1) := childEP_inc hk cs_bc b t hcs_bc_full ht_bc
          -- Strictly smaller span: `P (t + 1) - P t < d - a` since `k ≥ 2` and every other child has ≥ 1 leaf
          have hspan_lt : P (t + 1) - P t < d - a := by
            have htd1 := take_leaves_eq w cs_ad a (d - a) t hcs_ad_lv (by omega)
            have htd2 := drop_leaves_eq w cs_ad a (d - a) (t + 1) hcs_ad_lv (by omega)
            have hge1 := OTree.leavesList_length_ge_length hk (cs_ad.take t) (OTree.isFullKList_take t cs_ad hcs_ad_full)
            have hge2 := OTree.leavesList_length_ge_length hk (cs_ad.drop (t + 1)) (OTree.isFullKList_drop (t + 1) cs_ad hcs_ad_full)
            have hlen1 : (cs_ad.take t).length = t := by simp [List.length_take]; omega
            have hlen2 : (cs_ad.drop (t + 1)).length = k - t - 1 := by simp [hcs_ad_len]; omega
            have h1 := congrArg List.length htd1
            have h2 := congrArg List.length htd2
            simp only [slice_length] at h1 h2
            have hPt_ge : a ≤ P t := childEP_ge cs_ad a t
            have hPt1_le : P (t + 1) ≤ d := by
              have := childEP_le_end cs_ad a (t + 1)
              rw [hEP_ad_end] at this; exact this
            have h1' : t ≤ P t - a := by change (OTree.leavesList (cs_ad.take t)).length = P t - a at h1; omega
            have h2' : k - t - 1 ≤ d - P (t + 1) := by
              change (OTree.leavesList (cs_ad.drop (t + 1))).length = a + (d - a) - P (t + 1) at h2; omega
            omega
          -- Congruence at `t` and `t + 1`
          have hmod_t : P t % (k - 1) = Q t % (k - 1) := by
            rw [childEP_mod hk cs_ad a t hcs_ad_full (by omega),
                childEP_mod hk cs_bc b t hcs_bc_full (by omega)]
            rw [Nat.add_mod, hmod_ab, ← Nat.add_mod]
          have hmod_t1 : Q (t + 1) % (k - 1) = P (t + 1) % (k - 1) := by
            rw [childEP_mod hk cs_ad a (t + 1) hcs_ad_full (by omega),
                childEP_mod hk cs_bc b (t + 1) hcs_bc_full (by omega)]
            rw [Nat.add_mod, ← hmod_ab, ← Nat.add_mod]
          -- Apply strong IH to child `t` of `T_ad` and child `t` of `T_bc`!
          have hu_ad_v : ValidTree w k (P t) (P (t + 1)) (cs_ad[t]'ht_ad) :=
            ⟨child_isFullK cs_ad t hcs_ad_full ht_ad, child_leaves_eq w cs_ad a (d - a) t hcs_ad_lv ht_ad⟩
          have hu_bc_v : ValidTree w k (Q t) (Q (t + 1)) (cs_bc[t]'ht_bc) :=
            ⟨child_isFullK cs_bc t hcs_bc_full ht_bc, child_leaves_eq w cs_bc b (c - b) t hcs_bc_lv ht_bc⟩
          obtain ⟨U1, U2, hU1, hU2, hU_cost⟩ :=
            ih (P (t + 1) - P t) (by omega) (P t) (Q t) (Q (t + 1)) (P (t + 1))
              (cs_ad[t]'ht_ad) (cs_bc[t]'ht_bc) rfl hc1 hQt_inc hc2 hmod_t hmod_t1 hu_ad_v hu_bc_v
          -- Rebuild `T_ac` and `T_bd` by swapping suffixes at `t`!
          let T_ac := OTree.node (cs_ad.take t ++ [U1] ++ cs_bc.drop (t + 1))
          let T_bd := OTree.node (cs_bc.take t ++ [U2] ++ cs_ad.drop (t + 1))
          have hTac_full : T_ac.IsFullK k := by
            refine ⟨by simp [List.length_take, List.length_drop, hcs_ad_len, hcs_bc_len]; omega, ?_⟩
            rw [OTree.isFullKList_append, OTree.isFullKList_append]
            exact ⟨⟨OTree.isFullKList_take t cs_ad hcs_ad_full, hU1.1, trivial⟩,
                   OTree.isFullKList_drop (t + 1) cs_bc hcs_bc_full⟩
          have hTbd_full : T_bd.IsFullK k := by
            refine ⟨by simp [List.length_take, List.length_drop, hcs_ad_len, hcs_bc_len]; omega, ?_⟩
            rw [OTree.isFullKList_append, OTree.isFullKList_append]
            exact ⟨⟨OTree.isFullKList_take t cs_bc hcs_bc_full, hU2.1, trivial⟩,
                   OTree.isFullKList_drop (t + 1) cs_ad hcs_ad_full⟩
          have hPt_ge_a : a ≤ P t := by unfold P childEP; omega
          have hQt_ge_b : b ≤ Q t := by unfold Q childEP; omega
          have hQt1_le_c : Q (t + 1) ≤ c := by
            have hle_ep : (OTree.leavesList (cs_bc.take (t + 1))).length ≤ (OTree.leavesList cs_bc).length := by
              conv => rhs; rw [← List.take_append_drop (t + 1) cs_bc, OTree.leavesList_append]
              simp [List.length_append]
            have hlen_bc : (OTree.leavesList cs_bc).length = c - b := by rw [hcs_bc_lv, slice_length]
            unfold Q childEP; omega
          have hPt1_le_d : P (t + 1) ≤ d := by
            have hle_ep : (OTree.leavesList (cs_ad.take (t + 1))).length ≤ (OTree.leavesList cs_ad).length := by
              conv => rhs; rw [← List.take_append_drop (t + 1) cs_ad, OTree.leavesList_append]
              simp [List.length_append]
            have hlen_ad : (OTree.leavesList cs_ad).length = d - a := by rw [hcs_ad_lv, slice_length]
            unfold P childEP; omega
          have hTac_lv : T_ac.leaves = slice w a (c - a) := by
            simp only [T_ac, OTree.leaves, OTree.leavesList_append, OTree.leavesList, hU1.2, List.append_nil]
            rw [take_leaves_eq w cs_ad a (d - a) t hcs_ad_lv (by omega),
                drop_leaves_eq w cs_bc b (c - b) (t + 1) hcs_bc_lv (by omega)]
            have h1 : slice w a (P t - a) ++ slice w (P t) (Q (t + 1) - P t) = slice w a (Q (t + 1) - a) := by
              rw [show Q (t + 1) - a = (P t - a) + (Q (t + 1) - P t) by omega, slice_append,
                  show a + (P t - a) = P t by omega]
            rw [h1, show b + (c - b) - Q (t + 1) = c - Q (t + 1) by omega]
            rw [show c - a = (Q (t + 1) - a) + (c - Q (t + 1)) by omega, slice_append,
                show a + (Q (t + 1) - a) = Q (t + 1) by omega]
          have hTbd_lv : T_bd.leaves = slice w b (d - b) := by
            simp only [T_bd, OTree.leaves, OTree.leavesList_append, OTree.leavesList, hU2.2, List.append_nil]
            rw [take_leaves_eq w cs_bc b (c - b) t hcs_bc_lv (by omega),
                drop_leaves_eq w cs_ad a (d - a) (t + 1) hcs_ad_lv (by omega)]
            have h1 : slice w b (Q t - b) ++ slice w (Q t) (P (t + 1) - Q t) = slice w b (P (t + 1) - b) := by
              rw [show P (t + 1) - b = (Q t - b) + (P (t + 1) - Q t) by omega, slice_append,
                  show b + (Q t - b) = Q t by omega]
            rw [h1, show a + (d - a) - P (t + 1) = d - P (t + 1) by omega]
            rw [show d - b = (P (t + 1) - b) + (d - P (t + 1)) by omega, slice_append,
                show b + (P (t + 1) - b) = P (t + 1) by omega]
          -- Cost accounting
          have hcs_ad_sp : cs_ad = cs_ad.take t ++ [cs_ad[t]'ht_ad] ++ cs_ad.drop (t + 1) := by simp
          have hcs_bc_sp : cs_bc = cs_bc.take t ++ [cs_bc[t]'ht_bc] ++ cs_bc.drop (t + 1) := by simp
          have hmc_ad : (OTree.node cs_ad).mergeCost =
              rangeSum w a (d - a) + OTree.mergeCostList (cs_ad.take t) + (cs_ad[t]'ht_ad).mergeCost +
                OTree.mergeCostList (cs_ad.drop (t + 1)) := by
            simp only [OTree.mergeCost, OTree.weightList_eq_sum_leaves, hcs_ad_lv, listSum_slice]
            conv => lhs; rw [hcs_ad_sp, OTree.mergeCostList_append, OTree.mergeCostList_append]
            simp [OTree.mergeCostList, Nat.add_assoc]
          have hmc_bc : (OTree.node cs_bc).mergeCost =
              rangeSum w b (c - b) + OTree.mergeCostList (cs_bc.take t) + (cs_bc[t]'ht_bc).mergeCost +
                OTree.mergeCostList (cs_bc.drop (t + 1)) := by
            simp only [OTree.mergeCost, OTree.weightList_eq_sum_leaves, hcs_bc_lv, listSum_slice]
            conv => lhs; rw [hcs_bc_sp, OTree.mergeCostList_append, OTree.mergeCostList_append]
            simp [OTree.mergeCostList, Nat.add_assoc]
          have hmc_ac : T_ac.mergeCost =
              rangeSum w a (c - a) + OTree.mergeCostList (cs_ad.take t) + U1.mergeCost +
                OTree.mergeCostList (cs_bc.drop (t + 1)) := by
            simp only [T_ac, OTree.mergeCost, OTree.weightList_eq_sum_leaves]
            have hlv_eq : OTree.leavesList (cs_ad.take t ++ [U1] ++ cs_bc.drop (t + 1)) = slice w a (c - a) := hTac_lv
            rw [hlv_eq, listSum_slice, OTree.mergeCostList_append, OTree.mergeCostList_append]
            simp [OTree.mergeCostList, Nat.add_assoc]
          have hmc_bd : T_bd.mergeCost =
              rangeSum w b (d - b) + OTree.mergeCostList (cs_bc.take t) + U2.mergeCost +
                OTree.mergeCostList (cs_ad.drop (t + 1)) := by
            simp only [T_bd, OTree.mergeCost, OTree.weightList_eq_sum_leaves]
            have hlv_eq : OTree.leavesList (cs_bc.take t ++ [U2] ++ cs_ad.drop (t + 1)) = slice w b (d - b) := hTbd_lv
            rw [hlv_eq, listSum_slice, OTree.mergeCostList_append, OTree.mergeCostList_append]
            simp [OTree.mergeCostList, Nat.add_assoc]
          have hw_eq := sliceSum_quadrangle w hab (Nat.le_of_lt hbc) hcd
          exact ⟨T_ac, T_bd, ⟨hTac_full, hTac_lv⟩, ⟨hTbd_full, hTbd_lv⟩, by omega⟩)

/-! ## Section 4: Exact Optimal Cost `optCost w k` & Unconditional Step-`h` Convexity -/

/-- Leaf list `[.leaf (w a), ..., .leaf (w (a + len - 1))]`. -/
def leafList (w : Nat → Nat) : Nat → Nat → List OTree
  | _, 0 => []
  | a, len + 1 => OTree.leaf (w a) :: leafList w (a + 1) len

theorem leafList_length (w : Nat → Nat) (a len : Nat) :
    (leafList w a len).length = len := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih => simp [leafList, ih]

theorem leafList_full (w : Nat → Nat) (k a len : Nat) :
    OTree.IsFullKList k (leafList w a len) := by
  induction len generalizing a with
  | zero => trivial
  | succ len ih => exact ⟨trivial, ih (a + 1)⟩

theorem leafList_leaves (w : Nat → Nat) (a len : Nat) :
    OTree.leavesList (leafList w a len) = slice w a len := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih => simp [leafList, OTree.leavesList, OTree.leaves, slice, ih]

/-- Existence of a valid strict full-`k`-ary tree on `[a, b)` whenever `a < b` and
    `(b - a) % (k - 1) = 1 % (k - 1)`. -/
theorem exists_valid_tree (w : Nat → Nat) (k : Nat) (hk : k ≥ 2) :
    ∀ (len a : Nat), 1 ≤ len → len % (k - 1) = 1 % (k - 1) →
      ∃ t : OTree, ValidTree w k a (a + len) t := by
  intro len
  refine Nat.strongRecOn (motive := fun len => ∀ a, 1 ≤ len → len % (k - 1) = 1 % (k - 1) →
      ∃ t : OTree, ValidTree w k a (a + len) t) len (fun len ih => by
    intro a hlen hmod
    by_cases h1 : len = 1
    · subst h1
      refine ⟨OTree.leaf (w a), trivial, ?_⟩
      simp [OTree.leaves, slice]
    · have hge_k : k ≤ len := by
        by_cases hk2 : k = 2
        · omega
        · have hlt : 1 % (k - 1) = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hlt] at hmod
          by_cases hsmall : len < k - 1
          · rw [Nat.mod_eq_of_lt hsmall] at hmod; omega
          · by_cases heq : len = k - 1
            · rw [heq, Nat.mod_self] at hmod; omega
            · omega
      have hsub_pos : 1 ≤ len - (k - 1) := by omega
      have hsub_mod : (len - (k - 1)) % (k - 1) = 1 % (k - 1) := by
        have heq : len = (len - (k - 1)) + (k - 1) := by omega
        rw [heq, Nat.add_mod_right] at hmod
        exact hmod
      obtain ⟨t', ht'_full, ht'_lv⟩ :=
        ih (len - (k - 1)) (by omega) (a + (k - 1)) hsub_pos hsub_mod
      let t := OTree.node (leafList w a (k - 1) ++ [t'])
      refine ⟨t, ?_, ?_⟩
      · refine ⟨by simp [leafList_length]; omega, ?_⟩
        rw [OTree.isFullKList_append]
        exact ⟨leafList_full w k a (k - 1), ht'_full, trivial⟩
      · simp only [t, OTree.leaves, OTree.leavesList_append, OTree.leavesList,
          leafList_leaves, ht'_lv, List.append_nil]
        rw [show a + len - a = (k - 1) + (len - (k - 1)) by omega, slice_append]
        rw [show a + (k - 1) + (len - (k - 1)) - (a + (k - 1)) = len - (k - 1) by omega])

/-- Well-ordering principle on `Nat` (zero-Mathlib core proof). -/
theorem nat_exists_min (P : Nat → Prop) : (∃ n, P n) → ∃ m, P m ∧ ∀ y, P y → m ≤ y := by
  intro ⟨n, hn⟩
  refine Nat.strongRecOn (motive := fun n => P n → ∃ m, P m ∧ ∀ y, P y → m ≤ y) n ?_ hn
  intro n ih hPn
  by_cases hlt : ∃ k, k < n ∧ P k
  · obtain ⟨k, hkn, hPk⟩ := hlt
    exact ih k hkn hPk
  · refine ⟨n, hPn, fun y hPy => ?_⟩
    by_cases hyn : y < n
    · exact absurd ⟨y, hyn, hPy⟩ hlt
    · omega

/-- Exact minimum merge cost over all valid strict full-`k`-ary trees on `[a, b)`
    (returns `0` on invalid intervals). -/
noncomputable def optCost (w : Nat → Nat) (k a b : Nat) : Nat :=
  open Classical in
  if h : ∃ m, ∃ t, ValidTree w k a b t ∧ t.mergeCost = m then
    Classical.choose (nat_exists_min _ h)
  else
    0

theorem optCost_le (w : Nat → Nat) (k a b : Nat) (t : OTree) (ht : ValidTree w k a b t) :
    optCost w k a b ≤ t.mergeCost := by
  classical
  have hex : ∃ m, ∃ t', ValidTree w k a b t' ∧ t'.mergeCost = m := ⟨t.mergeCost, t, ht, rfl⟩
  simp only [optCost, hex, ↓reduceDIte]
  exact (Classical.choose_spec (nat_exists_min _ hex)).2 t.mergeCost ⟨t, ht, rfl⟩

theorem optCost_attained (w : Nat → Nat) (k a b : Nat) (hk : k ≥ 2)
    (hab : a < b) (hmod : (b - a) % (k - 1) = 1 % (k - 1)) :
    ∃ t : OTree, ValidTree w k a b t ∧ t.mergeCost = optCost w k a b := by
  classical
  obtain ⟨t0, ht0⟩ := exists_valid_tree w k hk (b - a) a (by omega) hmod
  rw [show a + (b - a) = b by omega] at ht0
  have hex : ∃ m, ∃ t', ValidTree w k a b t' ∧ t'.mergeCost = m := ⟨t0.mergeCost, t0, ht0, rfl⟩
  simp only [optCost, hex, ↓reduceDIte]
  exact (Classical.choose_spec (nat_exists_min _ hex)).1

/-- **Theorem 8 (Exact Congruence-Class Quadrangle Inequality for `optCost`, Arbitrary `k ≥ 2`)**:
    Completely machine-checked from the definition of `OTree` — no axioms beyond standard Lean logic! -/
theorem optCost_quadrangle_ineq (w : Nat → Nat) (k : Nat) (hk : k ≥ 2)
    (a b c d : Nat)
    (hab : a ≤ b) (hbc : b < c) (hcd : c ≤ d)
    (hmod_ab : a % (k - 1) = b % (k - 1))
    (hmod_cd : c % (k - 1) = d % (k - 1))
    (hmod_bc : (c - b) % (k - 1) = 1 % (k - 1)) :
    optCost w k a c + optCost w k b d ≤ optCost w k a d + optCost w k b c := by
  -- Show `(d - a) % (k - 1) = 1 % (k - 1)` from `a % h = b % h`, `c % h = d % h`, `(c - b) % h = 1 % h`
  have hmod_ad : (d - a) % (k - 1) = 1 % (k - 1) := by
    have h1 : (a + (d - a)) % (k - 1) = (a + (c - b)) % (k - 1) := by
      rw [show a + (d - a) = d by omega, ← hmod_cd]
      rw [Nat.add_mod, hmod_ab, ← Nat.add_mod, show b + (c - b) = c by omega]
    have h2 : (a % (k - 1) + (d - a) % (k - 1)) % (k - 1) =
        (a % (k - 1) + (c - b) % (k - 1)) % (k - 1) := by
      rw [← Nat.add_mod, h1, Nat.add_mod]
    have heq := mod_cancel_left (by omega) (Nat.mod_lt a (by omega)) (Nat.mod_lt (d - a) (by omega)) (Nat.mod_lt (c - b) (by omega)) h2
    rw [heq, hmod_bc]
  obtain ⟨T_ad, hTad, hcost_ad⟩ := optCost_attained w k a d hk (by omega) hmod_ad
  obtain ⟨T_bc, hTbc, hcost_bc⟩ := optCost_attained w k b c hk hbc hmod_bc
  obtain ⟨T_ac, T_bd, hTac, hTbd, hrecomb⟩ :=
    quadrangle_recombination w k hk (d - a) a b c d T_ad T_bc rfl hab hbc hcd hmod_ab hmod_cd hTad hTbc
  have h1 := optCost_le w k a c T_ac hTac
  have h2 := optCost_le w k b d T_bd hTbd
  omega

/-- **Theorem 9 (End-to-End Unconditional Step-`(k-1)` Bounded-Forest Discrete Convexity)**:
    Plugs `optCost_quadrangle_ineq` and `rangeSum_mono` directly into `bounded_forest_step_h_convex`.
    **Zero** assumed quadrangle inequality, **zero** assumed monotonicity — 100% closed from `OTree`! -/
theorem optCost_bounded_forest_step_h_convex
    (w : Nat → Nat) (k N l r L : Nat)
    (hk : k ≥ 3)
    (hl_le : l ≤ k - 1) (hr_le : r ≤ k - 1)
    (hlr : l + r ≤ L)
    (P Q : Nat → Nat)
    (hP0 : P 0 = 0) (hPN : P L = N)
    (hQ0 : Q 0 = 0) (hQN : Q (L + 2 * (k - 1)) = N)
    (hP_inc : ∀ i, i < L → P i < P (i + 1))
    (hQ_inc : ∀ i, i < L + 2 * (k - 1) → Q i < Q (i + 1))
    (hP_mod : ∀ i, i ≤ L → P i % (k - 1) = i % (k - 1))
    (hQ_mod : ∀ i, i ≤ L + 2 * (k - 1) → Q i % (k - 1) = i % (k - 1))
    (hP_le_N : ∀ i, i ≤ L → P i ≤ N)
    (hQ_le_N : ∀ i, i ≤ L + 2 * (k - 1) → Q i ≤ N) :
    ∃ P' Q' : Nat → Nat,
      P' 0 = 0 ∧ P' (L + (k - 1)) = N ∧
      Q' 0 = 0 ∧ Q' (L + (k - 1)) = N ∧
      (∀ i, i < L + (k - 1) → P' i < P' (i + 1)) ∧
      (∀ i, i < L + (k - 1) → Q' i < Q' (i + 1)) ∧
      (∀ i, i ≤ L + (k - 1) → P' i % (k - 1) = i % (k - 1)) ∧
      (∀ i, i ≤ L + (k - 1) → Q' i % (k - 1) = i % (k - 1)) ∧
      pathTotalCost (optCost w k) (fun n => rangeSum w 0 n) N P' l (L + (k - 1)) r +
      pathTotalCost (optCost w k) (fun n => rangeSum w 0 n) N Q' l (L + (k - 1)) r
        ≤ pathTotalCost (optCost w k) (fun n => rangeSum w 0 n) N P l L r +
          pathTotalCost (optCost w k) (fun n => rangeSum w 0 n) N Q l (L + 2 * (k - 1)) r :=
  bounded_forest_step_h_convex (optCost w k) (fun n => rangeSum w 0 n) (k - 1) N l r L
    (by omega) hl_le hr_le hlr
    (fun a b c d hab hbc hcd h1 h2 h3 => optCost_quadrangle_ineq w k (by omega) a b c d hab hbc hcd h1 h2 h3)
    (fun _ _ hab => rangeSum_mono w hab)
    P Q hP0 hPN hQ0 hQN hP_inc hQ_inc hP_mod hQ_mod hP_le_N hQ_le_N

end KaryAlphabetic
