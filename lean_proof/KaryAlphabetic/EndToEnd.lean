import KaryAlphabetic.Basic
import KaryAlphabetic.Rearrangement
import KaryAlphabetic.Convexity
import KaryAlphabetic.Quadrangle

/-!
# End-to-End Correctness Closure: From `OTree` to Exact Cartesian DP

Closes the gap between individual combinatorial lemmas and the exact Cartesian-tree DP recurrence:

1. **Bounded-Forest Exact Optimum (`optForest`) & Root Identity (`optForest_010_eq_optCost`)**:
   Defines `ValidForest w k a b l m r` and its exact minimum `optForest w k a b l m r`
   directly over `OTree` lists, proving `optForest w k a b 0 1 0 = optCost w k a b`.
2. **Exact Cartesian-Tree Recurrence Soundness (`cartesian_dp_sound`)**:
   Proves that every feasible transition `(a), (b), (c), (d), (e)` (Section 3.3, arbitrary
   `k ≥ 3`) yields a valid `(l, m, r)` bounded forest with cost `≤` the transition value.
3. **Exact Cartesian-Tree Recurrence Completeness (`cartesian_dp_complete`)**:
   Using `rearrangement_lemma_left` / `rearrangement_lemma_right` and strong induction on
   the exact depth of the maximum-weight pivot leaf `p`, proves that for EVERY valid
   `(l, m, r)` bounded forest on `[a, b)`, at least one of transitions `(a)–(e)` achieves
   cost `≤` that forest's cost!
4. **Exact Equality (`cartesian_dp_exact`)**:
   Combines soundness and completeness: `optForest w k a b l m r` is **precisely** the
   minimum over all feasible `(a)–(e)` transitions!
5. **Heavy-Chain Affine Block-Path Soundness (`block_path_sound`) & SMAWK `lex3` Optimality
   (`smawk_lex3_exact`)**:
   Proves that composing light-child transitions and in-place expansions along a heavy chain
   (`_compose_level` / `_fold_boundary`) is 100% sound (`optForest v ≤ pathCost + optForest bot`),
   and that the `lex3` total-monotone SMAWK minimum extracts the exact minimum in-range value.
-/

namespace KaryAlphabetic

/-! ## Section 1: Bounded Forests & Exact Root Identity -/

/-- A valid `(l, m, r)` bounded-depth strict full-`k`-ary forest on half-open interval `[a, b)`. -/
def ValidForest (w : Nat → Nat) (k a b l m r : Nat) (fsL fsM fsR : List OTree) : Prop :=
  OTree.IsFullKList k fsL ∧
  OTree.IsFullKList k fsM ∧
  OTree.IsFullKList k fsR ∧
  fsL.length = l ∧
  fsM.length = m ∧
  fsR.length = r ∧
  boundedForestLeaves fsL fsM fsR = slice w a (b - a)

/-- Feasibility predicate: there exists a valid `(l, m, r)` bounded forest on `[a, b)`. -/
def HasForest (w : Nat → Nat) (k a b l m r : Nat) : Prop :=
  ∃ fsL fsM fsR, ValidForest w k a b l m r fsL fsM fsR

/-- Exact minimum cost over all valid `(l, m, r)` bounded forests on `[a, b)` (0 if infeasible). -/
noncomputable def optForest (w : Nat → Nat) (k a b l m r : Nat) : Nat :=
  open Classical in
  if h : ∃ c, ∃ fsL fsM fsR, ValidForest w k a b l m r fsL fsM fsR ∧
      boundedForestCost fsL fsM fsR = c then
    Classical.choose (nat_exists_min _ h)
  else
    0

theorem optForest_le {w : Nat → Nat} {k a b l m r : Nat} {fsL fsM fsR : List OTree}
    (hv : ValidForest w k a b l m r fsL fsM fsR) :
    optForest w k a b l m r ≤ boundedForestCost fsL fsM fsR := by
  classical
  have hex : ∃ c, ∃ L M R, ValidForest w k a b l m r L M R ∧ boundedForestCost L M R = c :=
    ⟨boundedForestCost fsL fsM fsR, fsL, fsM, fsR, hv, rfl⟩
  simp only [optForest, hex, ↓reduceDIte]
  exact (Classical.choose_spec (nat_exists_min _ hex)).2 _ ⟨fsL, fsM, fsR, hv, rfl⟩

theorem optForest_attained {w : Nat → Nat} {k a b l m r : Nat}
    (hf : HasForest w k a b l m r) :
    ∃ fsL fsM fsR, ValidForest w k a b l m r fsL fsM fsR ∧
      boundedForestCost fsL fsM fsR = optForest w k a b l m r := by
  classical
  obtain ⟨L0, M0, R0, hv0⟩ := hf
  have hex : ∃ c, ∃ L M R, ValidForest w k a b l m r L M R ∧ boundedForestCost L M R = c :=
    ⟨boundedForestCost L0 M0 R0, L0, M0, R0, hv0, rfl⟩
  simp only [optForest, hex, ↓reduceDIte]
  exact (Classical.choose_spec (nat_exists_min _ hex)).1

/-- **Theorem 10 (Root DP Query = Exact Optimal Tree Cost)**:
    `optForest w k a b 0 1 0 = optCost w k a b` on every valid tree interval `[a, b)`. -/
theorem optForest_010_eq_optCost (w : Nat → Nat) (k a b : Nat) (hk : k ≥ 2)
    (hab : a < b) (hmod : (b - a) % (k - 1) = 1 % (k - 1)) :
    optForest w k a b 0 1 0 = optCost w k a b := by
  obtain ⟨t_opt, ht_valid, ht_cost⟩ := optCost_attained w k a b hk hab hmod
  have hv_opt : ValidForest w k a b 0 1 0 [] [t_opt] [] := by
    refine ⟨trivial, ⟨ht_valid.1, trivial⟩, trivial, rfl, rfl, rfl, ?_⟩
    simp [boundedForestLeaves, OTree.leavesList, ht_valid.2]
  have hle1 : optForest w k a b 0 1 0 ≤ optCost w k a b := by
    have h1 := optForest_le hv_opt
    simp [boundedForestCost, OTree.mergeCostList, OTree.weightList, ht_cost] at h1
    exact h1
  obtain ⟨fsL, fsM, fsR, hv_f, hcost_f⟩ := optForest_attained ⟨[], [t_opt], [], hv_opt⟩
  obtain ⟨_, hM_full, _, hL_len, hM_len, hR_len, hlv⟩ := hv_f
  have hL_nil : fsL = [] := List.eq_nil_of_length_eq_zero hL_len
  have hR_nil : fsR = [] := List.eq_nil_of_length_eq_zero hR_len
  subst hL_nil; subst hR_nil
  cases fsM with
  | nil => simp at hM_len
  | cons t rest =>
    have hrest_nil : rest = [] := by simp at hM_len; exact hM_len
    subst hrest_nil
    have ht_v : ValidTree w k a b t := by
      refine ⟨hM_full.1, ?_⟩
      simpa [boundedForestLeaves, OTree.leavesList] using hlv
    have hle2 : optCost w k a b ≤ optForest w k a b 0 1 0 := by
      have h2 := optCost_le w k a b t ht_v
      simp [boundedForestCost, OTree.mergeCostList, OTree.weightList] at hcost_f
      omega
    omega

/-! ## Section 2: Cartesian-Tree Transitions `(a)–(e)` & Soundness -/

/-- Transition cost predicate: `c` is realized by one of the 5 exact Section 3.3 transitions
    `(a), (b), (c), (d), (e)` on `[a, b)` with pivot `p ∈ [a, b)`. -/
def dpTransitionCost (w : Nat → Nat) (k a b p l m r c : Nat) : Prop :=
  -- (a) Full in-place expansion of all `m` middle roots
  (HasForest w k a b 0 (k * m + l + r) 0 ∧
    c = rangeSum w a (b - a) + optForest w k a b 0 (k * m + l + r) 0)
  ∨
  -- (b) Pivot `p` is a depth-0 single leaf in `fsM`
  (m ≥ 1 ∧ ∃ i j, i + j = m - 1 ∧
    HasForest w k a p l i 0 ∧ HasForest w k (p + 1) b 0 j r ∧
    c = optForest w k a p l i 0 + optForest w k (p + 1) b 0 j r)
  ∨
  -- (c) Pivot `p` is a direct child of a middle root (left `u`, right `v` siblings, `u + v = k - 1`)
  (m ≥ 1 ∧ ∃ i j u v, i + j = m - 1 ∧ u + v = k - 1 ∧
    HasForest w k a p l i u ∧ HasForest w k (p + 1) b v j r ∧
    c = optForest w k a p l i u + w p + optForest w k (p + 1) b v j r)
  ∨
  -- (d) Pivot `p` is the `(t+1)`-th left depth-1 root (`0 ≤ t < l`)
  (∃ t, t < l ∧
    HasForest w k a p t 0 0 ∧ HasForest w k (p + 1) b (l - 1 - t) m r ∧
    c = optForest w k a p t 0 0 + w p + optForest w k (p + 1) b (l - 1 - t) m r)
  ∨
  -- (e) Pivot `p` is the `(t+1)`-th right depth-1 root (`0 ≤ t < r`)
  (∃ t, t < r ∧
    HasForest w k a p l m t ∧ HasForest w k (p + 1) b 0 0 (r - 1 - t) ∧
    c = optForest w k a p l m t + w p + optForest w k (p + 1) b 0 0 (r - 1 - t))

/-- Helper: combine left slice `[a, p)`, `[w p]`, and right slice `[p+1, b)` into `[a, b)`. -/
theorem slice_join_pivot (w : Nat → Nat) {a p b : Nat} (hap : a ≤ p) (hpb : p < b) :
    slice w a (p - a) ++ [w p] ++ slice w (p + 1) (b - (p + 1)) = slice w a (b - a) := by
  have h1 := slice_split_at w a (b - a) (p - a) (by omega)
  rw [show a + (p - a) = p by omega, show b - a - (p - a) - 1 = b - (p + 1) by omega] at h1
  exact h1.symm

/-- **Theorem 11 (Cartesian DP Recurrence Soundness, Arbitrary `k ≥ 2`)**:
    Every feasible Section 3.3 transition `(a)–(e)` assembles a valid `(l, m, r)` bounded
    forest on `[a, b)` of cost `≤ c` (never under-estimates `optForest`). -/
theorem cartesian_dp_sound (w : Nat → Nat) (k a b p l m r c : Nat)
    (hk : k ≥ 2) (hap : a ≤ p) (hpb : p < b)
    (htr : dpTransitionCost w k a b p l m r c) :
    HasForest w k a b l m r ∧ optForest w k a b l m r ≤ c := by
  rcases htr with hA | hB | hC | hD | hE
  · -- (a) Full expansion via `groupByK`
    obtain ⟨hf, hc⟩ := hA
    obtain ⟨fL, fM, fR, hv, hcost⟩ := optForest_attained hf
    obtain ⟨_, hM_full, _, hL0, hM_len, hR0, hlv⟩ := hv
    have hLn : fL = [] := List.eq_nil_of_length_eq_zero hL0
    have hRn : fR = [] := List.eq_nil_of_length_eq_zero hR0
    subst hLn; subst hRn
    have hlen' : fM.length = l + m * k + r := by rw [hM_len, Nat.mul_comm]; omega
    let newL := fM.take l
    let newM := groupByK k (by omega) ((fM.drop l).take (m * k))
    let newR := fM.drop (l + m * k)
    have hmid_len : ((fM.drop l).take (m * k)).length = m * k := by
      simp [List.length_take, List.length_drop, hlen']; omega
    have hv_new : ValidForest w k a b l m r newL newM newR := by
      refine ⟨OTree.isFullKList_take l fM hM_full,
        groupByK_isFullK k (by omega) m _ hmid_len
          (OTree.isFullKList_take _ _ (OTree.isFullKList_drop l fM hM_full)),
        OTree.isFullKList_drop _ fM hM_full,
        by simp [newL, hlen']; omega,
        groupByK_length k (by omega) m _ hmid_len,
        by simp [newR, hlen'], ?_⟩
      rw [assembled_forest_leaves k (by omega) l m r fM hlen']
      simpa [boundedForestLeaves, OTree.leavesList] using hlv
    have hcost_new : boundedForestCost newL newM newR = rangeSum w a (b - a) + optForest w k a b 0 (k * m + l + r) 0 := by
      rw [assembled_forest_cost k (by omega) l m r fM hlen']
      have hw : OTree.weightList fM = rangeSum w a (b - a) := by
        rw [OTree.weightList_eq_sum_leaves]
        have hlv' : OTree.leavesList fM = slice w a (b - a) := by
          simpa [boundedForestLeaves, OTree.leavesList] using hlv
        rw [hlv', listSum_slice]
      have hmc : OTree.mergeCostList fM = optForest w k a b 0 (k * m + l + r) 0 := by
        simpa [boundedForestCost, OTree.mergeCostList, OTree.weightList] using hcost
      omega
    exact ⟨⟨newL, newM, newR, hv_new⟩, by rw [hc, ← hcost_new]; exact optForest_le hv_new⟩
  · -- (b) Pivot `p` as depth-0 root
    obtain ⟨hm, i, j, hij, hfA, hfB, hc⟩ := hB
    obtain ⟨AL, AM, AR, hvA, hcA⟩ := optForest_attained hfA
    obtain ⟨BL, BM, BR, hvB, hcB⟩ := optForest_attained hfB
    obtain ⟨hALf, hAMf, _, hALl, hAMl, hARl, hAlv⟩ := hvA
    obtain ⟨_, hBMf, hBRf, hBLl, hBMl, hBRl, hBlv⟩ := hvB
    have hAR0 : AR = [] := List.eq_nil_of_length_eq_zero hARl
    have hBL0 : BL = [] := List.eq_nil_of_length_eq_zero hBLl
    subst hAR0; subst hBL0
    let newM := AM ++ [OTree.leaf (w p)] ++ BM
    have hv_new : ValidForest w k a b l m r AL newM BR := by
      refine ⟨hALf, ?_, hBRf, hALl, by simp [newM, hAMl, hBMl]; omega, hBRl, ?_⟩
      · rw [OTree.isFullKList_append, OTree.isFullKList_append]
        exact ⟨⟨hAMf, ⟨trivial, trivial⟩⟩, hBMf⟩
      · simp only [boundedForestLeaves, newM, OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_nil]
        simp only [boundedForestLeaves, OTree.leavesList, List.append_nil, List.nil_append] at hAlv hBlv
        have : OTree.leavesList AL ++ (OTree.leavesList AM ++ [w p] ++ OTree.leavesList BM) ++ OTree.leavesList BR =
            (OTree.leavesList AL ++ OTree.leavesList AM) ++ [w p] ++ (OTree.leavesList BM ++ OTree.leavesList BR) := by
          simp [List.append_assoc]
        rw [this, hAlv, hBlv]
        exact slice_join_pivot w hap hpb
    have hcost_new : boundedForestCost AL newM BR =
        optForest w k a p l i 0 + optForest w k (p + 1) b 0 j r := by
      simp only [boundedForestCost, newM, OTree.mergeCostList_append, OTree.mergeCostList, OTree.mergeCost]
      simp only [boundedForestCost, OTree.mergeCostList, OTree.weightList] at hcA hcB
      omega
    exact ⟨⟨AL, newM, BR, hv_new⟩, by rw [hc, ← hcost_new]; exact optForest_le hv_new⟩
  · -- (c) Pivot `p` as direct child of a middle root
    obtain ⟨hm, i, j, u, v, hij, huv, hfA, hfB, hc⟩ := hC
    obtain ⟨AL, AM, AR, hvA, hcA⟩ := optForest_attained hfA
    obtain ⟨BL, BM, BR, hvB, hcB⟩ := optForest_attained hfB
    obtain ⟨hALf, hAMf, hARf, hALl, hAMl, hARl, hAlv⟩ := hvA
    obtain ⟨hBLf, hBMf, hBRf, hBLl, hBMl, hBRl, hBlv⟩ := hvB
    let midNode := OTree.node (AR ++ [OTree.leaf (w p)] ++ BL)
    let newM := AM ++ [midNode] ++ BM
    have hmid_full : midNode.IsFullK k := by
      refine ⟨by simp [hARl, hBLl]; omega, ?_⟩
      rw [OTree.isFullKList_append, OTree.isFullKList_append]
      exact ⟨⟨hARf, ⟨trivial, trivial⟩⟩, hBLf⟩
    have hv_new : ValidForest w k a b l m r AL newM BR := by
      refine ⟨hALf, ?_, hBRf, hALl, by simp [newM, hAMl, hBMl]; omega, hBRl, ?_⟩
      · rw [OTree.isFullKList_append, OTree.isFullKList_append]
        exact ⟨⟨hAMf, ⟨hmid_full, trivial⟩⟩, hBMf⟩
      · simp only [boundedForestLeaves, newM, midNode, OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_nil]
        simp only [boundedForestLeaves] at hAlv hBlv
        have : OTree.leavesList AL ++ (OTree.leavesList AM ++ (OTree.leavesList AR ++ [w p] ++ OTree.leavesList BL) ++ OTree.leavesList BM) ++ OTree.leavesList BR =
            (OTree.leavesList AL ++ OTree.leavesList AM ++ OTree.leavesList AR) ++ [w p] ++ (OTree.leavesList BL ++ OTree.leavesList BM ++ OTree.leavesList BR) := by
          simp [List.append_assoc]
        rw [this, hAlv, hBlv]
        exact slice_join_pivot w hap hpb
    have hcost_new : boundedForestCost AL newM BR =
        optForest w k a p l i u + w p + optForest w k (p + 1) b v j r := by
      simp only [boundedForestCost, newM, midNode, OTree.mergeCostList_append, OTree.weightList_append,
        OTree.mergeCostList, OTree.weightList, OTree.mergeCost, OTree.weight]
      simp only [boundedForestCost] at hcA hcB
      omega
    exact ⟨⟨AL, newM, BR, hv_new⟩, by rw [hc, ← hcost_new]; exact optForest_le hv_new⟩
  · -- (d) Pivot `p` in left depth-1 boundary
    obtain ⟨t, htl, hfA, hfB, hc⟩ := hD
    obtain ⟨AL, AM, AR, hvA, hcA⟩ := optForest_attained hfA
    obtain ⟨BL, BM, BR, hvB, hcB⟩ := optForest_attained hfB
    obtain ⟨hALf, _, _, hALl, hAMl, hARl, hAlv⟩ := hvA
    obtain ⟨hBLf, hBMf, hBRf, hBLl, hBMl, hBRl, hBlv⟩ := hvB
    have hAM0 : AM = [] := List.eq_nil_of_length_eq_zero hAMl
    have hAR0 : AR = [] := List.eq_nil_of_length_eq_zero hARl
    subst hAM0; subst hAR0
    let newL := AL ++ [OTree.leaf (w p)] ++ BL
    have hv_new : ValidForest w k a b l m r newL BM BR := by
      refine ⟨?_, hBMf, hBRf, by simp [newL, hALl, hBLl]; omega, hBMl, hBRl, ?_⟩
      · rw [OTree.isFullKList_append, OTree.isFullKList_append]
        exact ⟨⟨hALf, ⟨trivial, trivial⟩⟩, hBLf⟩
      · simp only [boundedForestLeaves, newL, OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_nil]
        simp only [boundedForestLeaves, OTree.leavesList, List.append_nil] at hAlv hBlv
        have : (OTree.leavesList AL ++ [w p] ++ OTree.leavesList BL) ++ OTree.leavesList BM ++ OTree.leavesList BR =
            OTree.leavesList AL ++ [w p] ++ (OTree.leavesList BL ++ OTree.leavesList BM ++ OTree.leavesList BR) := by
          simp [List.append_assoc]
        rw [this, hAlv, hBlv]
        exact slice_join_pivot w hap hpb
    have hcost_new : boundedForestCost newL BM BR =
        optForest w k a p t 0 0 + w p + optForest w k (p + 1) b (l - 1 - t) m r := by
      simp only [boundedForestCost, newL, OTree.mergeCostList_append, OTree.weightList_append,
        OTree.mergeCostList, OTree.weightList, OTree.mergeCost, OTree.weight]
      simp only [boundedForestCost, OTree.mergeCostList, OTree.weightList] at hcA hcB
      omega
    exact ⟨⟨newL, BM, BR, hv_new⟩, by rw [hc, ← hcost_new]; exact optForest_le hv_new⟩
  · -- (e) Pivot `p` in right depth-1 boundary
    obtain ⟨t, htr, hfA, hfB, hc⟩ := hE
    obtain ⟨AL, AM, AR, hvA, hcA⟩ := optForest_attained hfA
    obtain ⟨BL, BM, BR, hvB, hcB⟩ := optForest_attained hfB
    obtain ⟨hALf, hAMf, hARf, hALl, hAMl, hARl, hAlv⟩ := hvA
    obtain ⟨_, _, hBRf, hBLl, hBMl, hBRl, hBlv⟩ := hvB
    have hBL0 : BL = [] := List.eq_nil_of_length_eq_zero hBLl
    have hBM0 : BM = [] := List.eq_nil_of_length_eq_zero hBMl
    subst hBL0; subst hBM0
    let newR := AR ++ [OTree.leaf (w p)] ++ BR
    have hv_new : ValidForest w k a b l m r AL AM newR := by
      refine ⟨hALf, hAMf, ?_, hALl, hAMl, by simp [newR, hARl, hBRl]; omega, ?_⟩
      · rw [OTree.isFullKList_append, OTree.isFullKList_append]
        exact ⟨⟨hARf, ⟨trivial, trivial⟩⟩, hBRf⟩
      · simp only [boundedForestLeaves, newR, OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_nil]
        simp only [boundedForestLeaves, OTree.leavesList, List.nil_append] at hAlv hBlv
        have : OTree.leavesList AL ++ OTree.leavesList AM ++ (OTree.leavesList AR ++ [w p] ++ OTree.leavesList BR) =
            (OTree.leavesList AL ++ OTree.leavesList AM ++ OTree.leavesList AR) ++ [w p] ++ OTree.leavesList BR := by
          simp [List.append_assoc]
        rw [this, hAlv, hBlv]
        exact slice_join_pivot w hap hpb
    have hcost_new : boundedForestCost AL AM newR =
        optForest w k a p l m t + w p + optForest w k (p + 1) b 0 0 (r - 1 - t) := by
      simp only [boundedForestCost, newR, OTree.mergeCostList_append, OTree.weightList_append,
        OTree.mergeCostList, OTree.weightList, OTree.mergeCost, OTree.weight]
      simp only [boundedForestCost, OTree.mergeCostList, OTree.weightList] at hcA hcB
      omega
    exact ⟨⟨AL, AM, newR, hv_new⟩, by rw [hc, ← hcost_new]; exact optForest_le hv_new⟩

/-! ## Section 3: Leaf Depth, Node Flattening & Completeness via Rearrangement -/

mutual
  /-- Exact depth of leaf at 0-based index `idx` inside tree `t`. -/
  def leafDepthTree : OTree → Nat → Nat
    | .leaf _, _ => 0
    | .node cs, idx => 1 + leafDepthList cs idx

  /-- Exact depth of leaf at 0-based index `idx` inside forest `ts`. -/
  def leafDepthList : List OTree → Nat → Nat
    | [], _ => 0
    | t :: ts, idx =>
      if idx < t.leaves.length then leafDepthTree t idx
      else leafDepthList ts (idx - t.leaves.length)
end

theorem leafDepthList_append (xs ys : List OTree) (idx : Nat) :
    leafDepthList (xs ++ ys) idx =
      if idx < (OTree.leavesList xs).length then leafDepthList xs idx
      else leafDepthList ys (idx - (OTree.leavesList xs).length) := by
  induction xs generalizing idx with
  | nil => simp [OTree.leavesList]
  | cons t ts ih =>
    simp only [List.cons_append, leafDepthList, OTree.leavesList, List.length_append]
    by_cases h1 : idx < t.leaves.length
    · simp [h1, show idx < t.leaves.length + (OTree.leavesList ts).length by omega]
    · simp only [h1, ↓reduceIte, ih (idx - t.leaves.length)]
      by_cases h2 : idx < t.leaves.length + (OTree.leavesList ts).length
      · simp [h2, show idx - t.leaves.length < (OTree.leavesList ts).length by omega]
      · simp [h2, show ¬(idx - t.leaves.length < (OTree.leavesList ts).length) by omega, Nat.sub_sub]

/-- Exact depth of leaf at index `idx` in bounded forest `(fsL, fsM, fsR)`. -/
def forestDepthAt (fsL fsM fsR : List OTree) (idx : Nat) : Nat :=
  if idx < (OTree.leavesList fsL).length then
    1 + leafDepthList fsL idx
  else if idx < (OTree.leavesList fsL).length + (OTree.leavesList fsM).length then
    leafDepthList fsM (idx - (OTree.leavesList fsL).length)
  else
    1 + leafDepthList fsR (idx - (OTree.leavesList fsL).length - (OTree.leavesList fsM).length)

/-- Every leaf in `groupByK k hk xs` has depth exactly `1 + leafDepthList xs idx`! -/
theorem leafDepthList_groupByK (k : Nat) (hk : k > 0) (m : Nat) (xs : List OTree)
    (hlen : xs.length = m * k) (idx : Nat) (hidx : idx < (OTree.leavesList xs).length) :
    leafDepthList (groupByK k hk xs) idx = 1 + leafDepthList xs idx := by
  induction m generalizing xs idx with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil; simp [OTree.leavesList] at hidx
  | succ m ih =>
    have hge : xs.length ≥ k := by rw [hlen, Nat.succ_mul]; omega
    rw [groupByK_step k hk xs hge]
    simp only [leafDepthList, OTree.leaves]
    have hsp : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
    have hrest : (xs.drop k).length = m * k := by rw [List.length_drop, hlen, Nat.succ_mul]; omega
    conv => rhs; rw [hsp, leafDepthList_append]
    by_cases hlt : idx < (OTree.leavesList (xs.take k)).length
    · simp [hlt, leafDepthTree]
    · simp only [hlt, ↓reduceIte]
      have hidx_rest : idx - (OTree.leavesList (xs.take k)).length < (OTree.leavesList (xs.drop k)).length := by
        rw [hsp, OTree.leavesList_append, List.length_append] at hidx; omega
      exact ih (xs.drop k) hrest (idx - (OTree.leavesList (xs.take k)).length) hidx_rest

/-- Every leaf in an assembled `(newL, groupByK newM, newR)` forest from flat list `xs`
    has depth EXACTLY `1 + leafDepthList xs idx`! -/
theorem assembled_forest_depthAt (k : Nat) (hk : k > 0) (l m r : Nat) (xs : List OTree)
    (hlen : xs.length = l + m * k + r) (idx : Nat) (_hidx : idx < (OTree.leavesList xs).length) :
    forestDepthAt (xs.take l) (groupByK k hk ((xs.drop l).take (m * k))) (xs.drop (l + m * k)) idx
      = 1 + leafDepthList xs idx := by
  let left1 := xs.take l
  let mid1 := (xs.drop l).take (m * k)
  let right1 := xs.drop (l + m * k)
  have hmid_len : mid1.length = m * k := by simp [mid1, List.length_take, List.length_drop, hlen]; omega
  have hsplit : left1 ++ mid1 ++ right1 = xs := by
    have h1 : xs.drop l = mid1 ++ (xs.drop l).drop (m * k) := (List.take_append_drop (m * k) (xs.drop l)).symm
    have h2 : (xs.drop l).drop (m * k) = right1 := by simp [right1, List.drop_drop]
    calc left1 ++ mid1 ++ right1
        = left1 ++ (mid1 ++ right1) := List.append_assoc _ _ _
      _ = xs.take l ++ xs.drop l := by rw [← h2, ← h1]
      _ = xs := List.take_append_drop l xs
  have hlv_mid : (OTree.leavesList (groupByK k hk mid1)).length = (OTree.leavesList mid1).length := by
    rw [groupByK_leaves k hk m mid1 hmid_len]
  unfold forestDepthAt
  change (if idx < (OTree.leavesList left1).length then 1 + leafDepthList left1 idx
    else if idx < (OTree.leavesList left1).length + (OTree.leavesList (groupByK k hk mid1)).length then
      leafDepthList (groupByK k hk mid1) (idx - (OTree.leavesList left1).length)
    else 1 + leafDepthList right1 (idx - (OTree.leavesList left1).length - (OTree.leavesList (groupByK k hk mid1)).length))
    = 1 + leafDepthList xs idx
  rw [← hsplit, List.append_assoc, leafDepthList_append, leafDepthList_append]
  rw [hlv_mid]
  by_cases h1 : idx < (OTree.leavesList left1).length
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : idx < (OTree.leavesList left1).length + (OTree.leavesList mid1).length
    · have h2' : idx - (OTree.leavesList left1).length < (OTree.leavesList mid1).length := by omega
      simp only [h2, h2', ↓reduceIte]
      exact leafDepthList_groupByK k hk m mid1 hmid_len _ h2'
    · have h2' : ¬(idx - (OTree.leavesList left1).length < (OTree.leavesList mid1).length) := by omega
      simp [h2, h2']

/-- Flatten a list of all-internal nodes (each `.node cs`) into one concatenated child list. -/
def flattenNodes : List OTree → List OTree
  | [] => []
  | .leaf w :: ts => .leaf w :: flattenNodes ts
  | .node cs :: ts => cs ++ flattenNodes ts

/-- Predicate: every tree in `ts` is an internal `.node` (no single leaves). -/
def AllNodes : List OTree → Prop
  | [] => True
  | .leaf _ :: _ => False
  | .node _ :: ts => AllNodes ts

theorem allNodes_append {xs ys : List OTree} :
    AllNodes (xs ++ ys) ↔ AllNodes xs ∧ AllNodes ys := by
  induction xs with
  | nil => simp [AllNodes]
  | cons t ts ih =>
    cases t with
    | leaf _ => simp [AllNodes]
    | node _ => simp [AllNodes, ih]

theorem flattenNodes_append (xs ys : List OTree) :
    flattenNodes (xs ++ ys) = flattenNodes xs ++ flattenNodes ys := by
  induction xs with
  | nil => simp [flattenNodes]
  | cons t ts ih =>
    cases t with
    | leaf _ => simp [flattenNodes, ih]
    | node _ => simp [flattenNodes, ih, List.append_assoc]

theorem flattenNodes_props {k : Nat} (ts : List OTree)
    (hfull : OTree.IsFullKList k ts) (hnodes : AllNodes ts) :
    (flattenNodes ts).length = ts.length * k ∧
    OTree.IsFullKList k (flattenNodes ts) ∧
    OTree.leavesList (flattenNodes ts) = OTree.leavesList ts ∧
    OTree.weightList (flattenNodes ts) = OTree.weightList ts ∧
    OTree.mergeCostList ts = OTree.mergeCostList (flattenNodes ts) + OTree.weightList (flattenNodes ts) := by
  induction ts with
  | nil => simp [flattenNodes, OTree.IsFullKList, OTree.leavesList, OTree.weightList, OTree.mergeCostList]
  | cons t ts ih =>
    cases t with
    | leaf _ => exact False.elim hnodes
    | node cs =>
      obtain ⟨⟨hclen, hcfull⟩, htsfull⟩ := hfull
      obtain ⟨hlen, hff, hlv, hw, hmc⟩ := ih htsfull hnodes
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [flattenNodes, hclen, hlen, Nat.succ_mul]; omega
      · simp only [flattenNodes, OTree.isFullKList_append]; exact ⟨hcfull, hff⟩
      · simp only [flattenNodes, OTree.leavesList_append, OTree.leavesList, OTree.leaves, hlv]
      · simp only [flattenNodes, OTree.weightList_append, OTree.weightList, OTree.weight, hw]
      · simp only [flattenNodes, OTree.mergeCostList_append, OTree.weightList_append,
          OTree.mergeCostList, OTree.mergeCost]
        omega

theorem flattenNodes_depth (ts : List OTree) (hnodes : AllNodes ts) (idx : Nat)
    (hidx : idx < (OTree.leavesList ts).length) :
    leafDepthList ts idx = 1 + leafDepthList (flattenNodes ts) idx := by
  induction ts generalizing idx with
  | nil => simp [OTree.leavesList] at hidx
  | cons t ts ih =>
    cases t with
    | leaf _ => exact False.elim hnodes
    | node cs =>
      simp only [OTree.leavesList, OTree.leaves, List.length_append] at hidx
      simp only [leafDepthList, flattenNodes, OTree.leaves]
      rw [leafDepthList_append]
      by_cases h1 : idx < (OTree.leavesList cs).length
      · simp [h1, leafDepthTree]
      · simp only [h1, ↓reduceIte]
        exact ih hnodes (idx - (OTree.leavesList cs).length) (by omega)

/-- Split a list of trees at its leftmost single leaf, if it is not `AllNodes`. -/
theorem split_first_leaf (ts : List OTree) (hnot : ¬ AllNodes ts) :
    ∃ pre ax suf, ts = pre ++ [.leaf ax] ++ suf ∧ AllNodes pre := by
  induction ts with
  | nil => exact absurd trivial hnot
  | cons t ts ih =>
    cases t with
    | leaf ax => exact ⟨[], ax, ts, rfl, trivial⟩
    | node cs =>
      have hnot' : ¬ AllNodes ts := fun h => hnot h
      obtain ⟨pre, ax, suf, heq, hall⟩ := ih hnot'
      exact ⟨.node cs :: pre, ax, suf, by simp [heq], hall⟩

/-- Split a list of trees at its rightmost single leaf, if it is not `AllNodes`. -/
theorem split_last_leaf (ts : List OTree) (hnot : ¬ AllNodes ts) :
    ∃ pre ax suf, ts = pre ++ [.leaf ax] ++ suf ∧ AllNodes suf := by
  induction ts with
  | nil => exact absurd trivial hnot
  | cons t ts ih =>
    by_cases hts : AllNodes ts
    · cases t with
      | leaf ax => exact ⟨[], ax, ts, rfl, hts⟩
      | node _ => exact absurd hts hnot
    · obtain ⟨pre, ax, suf, heq, hall⟩ := ih hts
      exact ⟨t :: pre, ax, suf, by simp [heq], hall⟩

/-- Locate the unique tree in `ts` containing leaf index `idx`. -/
theorem split_at_leaf_idx (ts : List OTree) (idx : Nat)
    (hidx : idx < (OTree.leavesList ts).length) :
    ∃ pre u suf,
      ts = pre ++ [u] ++ suf ∧
      (OTree.leavesList pre).length ≤ idx ∧
      idx < (OTree.leavesList pre).length + u.leaves.length ∧
      leafDepthList ts idx = leafDepthTree u (idx - (OTree.leavesList pre).length) := by
  induction ts generalizing idx with
  | nil => simp [OTree.leavesList] at hidx
  | cons t ts ih =>
    simp only [OTree.leavesList, List.length_append] at hidx
    by_cases h1 : idx < t.leaves.length
    · refine ⟨[], t, ts, rfl, by simp [OTree.leavesList], by simp [OTree.leavesList, h1], ?_⟩
      simp [leafDepthList, OTree.leavesList, h1]
    · obtain ⟨pre, u, suf, heq, hlo, hhi, hdep⟩ := ih (idx - t.leaves.length) (by omega)
      refine ⟨t :: pre, u, suf, by simp [heq], ?_, ?_, ?_⟩
      · simp [OTree.leavesList, List.length_append]; omega
      · simp [OTree.leavesList, List.length_append]; omega
      · simp only [leafDepthList, h1, ↓reduceIte, OTree.leavesList, List.length_append]
        rw [hdep, Nat.sub_sub]

/-- Helper: extract the `idx`-th element of `slice w a len`. -/
theorem slice_getElem (w : Nat → Nat) (a len idx : Nat) (hidx : idx < len) :
    (slice w a len)[idx]'(by rw [slice_length]; exact hidx) = w (a + idx) := by
  induction len generalizing a idx with
  | zero => omega
  | succ len ih =>
    cases idx with
    | zero => simp [slice]
    | succ idx =>
      simp only [slice, List.getElem_cons_succ]
      rw [ih (a + 1) idx (by omega), show a + 1 + idx = a + (idx + 1) by omega]

/-- Helper: if `leavesList (pre ++ [t] ++ suf) = slice w a len` and `p` falls inside `t`,
    then `w p ∈ t.leaves`. -/
theorem mem_tree_leaves_of_slice (w : Nat → Nat) (a len idx : Nat)
    (pre suf : List OTree) (t : OTree)
    (hlv : OTree.leavesList (pre ++ [t] ++ suf) = slice w a len)
    (hlo : (OTree.leavesList pre).length ≤ idx)
    (hhi : idx < (OTree.leavesList pre).length + t.leaves.length) :
    w (a + idx) ∈ t.leaves := by
  have hlen_lt : idx < len := by
    have := congrArg List.length hlv
    simp [OTree.leavesList_append, OTree.leavesList, List.length_append, slice_length] at this
    omega
  have hmem : (slice w a len)[idx]'(by rw [slice_length]; exact hlen_lt) =
      (OTree.leavesList (pre ++ [t] ++ suf))[idx]'(by rw [hlv, slice_length]; exact hlen_lt) := by
    have hcongr : ∀ {l1 l2 : List Nat} (heq : l1 = l2) (i : Nat) (h1 : i < l1.length) (h2 : i < l2.length),
        l1[i]'h1 = l2[i]'h2 := by
      intro l1 l2 heq; subst heq; intros; rfl
    exact hcongr hlv.symm idx _ _
  rw [slice_getElem w a len idx hlen_lt] at hmem
  have hget : (OTree.leavesList (pre ++ [t] ++ suf))[idx]'(by rw [hlv, slice_length]; exact hlen_lt) =
      t.leaves[idx - (OTree.leavesList pre).length]'(by omega) := by
    simp only [OTree.leavesList_append, OTree.leavesList, List.append_nil, List.append_assoc]
    rw [List.getElem_append_right hlo]
    rw [List.getElem_append_left (by omega)]
  rw [hget] at hmem
  rw [hmem]
  exact List.getElem_mem (by omega)

/-- Helper: any leaf weight `ax` appearing in `slice w a (b - a)` satisfies `ax ≤ w p`
    when `w p` is the maximum weight on `[a, b)`. -/
theorem le_max_of_mem_slice (w : Nat → Nat) {a b p ax : Nat}
    (hmax : ∀ x, a ≤ x → x < b → w x ≤ w p)
    (hmem : ax ∈ slice w a (b - a)) : ax ≤ w p := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
  rw [slice_length] at hi
  rw [slice_getElem w a (b - a) i hi] at hget
  rw [← hget]
  exact hmax (a + i) (by omega) (by omega)

/-- Helper: splitting a bounded forest `(fsL, fsM, fsR)` at a single leaf `.leaf (w p)` inside `fsL`, `fsM`, or `fsR`
    recovers the exact left/right sub-interval slices `[a, p)` and `[p + 1, b)`. -/
theorem slice_split_from_concat (w : Nat → Nat) {a p b : Nat} (hap : a ≤ p) (hpb : p < b)
    (xs ys : List Nat) (hxlen : xs.length = p - a)
    (heq : xs ++ [w p] ++ ys = slice w a (b - a)) :
    xs = slice w a (p - a) ∧ ys = slice w (p + 1) (b - (p + 1)) := by
  have hsp := (slice_join_pivot w hap hpb).symm
  rw [hsp] at heq
  have htake := congrArg (List.take (p - a)) heq
  rw [List.append_assoc, List.take_left' hxlen, List.append_assoc, List.take_left' (slice_length w a (p - a))] at htake
  have hdrop := congrArg (List.drop (p - a + 1)) heq
  have hlen1 : (xs ++ [w p]).length = p - a + 1 := by simp [hxlen]
  have hlen2 : (slice w a (p - a) ++ [w p]).length = p - a + 1 := by simp [slice_length]
  rw [List.drop_left' hlen1, List.drop_left' hlen2] at hdrop
  exact ⟨htake, hdrop⟩

/-- Helper: a single tree `t` with `leafDepthTree t idx = 0` must be `.leaf _`,
    and `leafDepthTree t idx ≥ 1` implies `t` is `.node cs`. -/
theorem tree_eq_leaf_of_depth_zero {t : OTree} {idx : Nat}
    (hd : leafDepthTree t idx = 0) : ∃ x, t = OTree.leaf x := by
  cases t with
  | leaf x => exact ⟨x, rfl⟩
  | node cs => simp [leafDepthTree] at hd

theorem tree_eq_node_of_depth_pos {t : OTree} {idx : Nat}
    (hd : 1 ≤ leafDepthTree t idx) : ∃ cs, t = OTree.node cs := by
  cases t with
  | leaf _ => simp [leafDepthTree] at hd
  | node cs => exact ⟨cs, rfl⟩

/-- Core single-step rearrangement helper: given a valid forest `(fsL, fsM, fsR)` where
    `fsM` contains a single leaf AND `forestDepthAt fsL fsM fsR (p - a) ≥ 2`, produces a
    valid `(l, m, r)` forest with `≤` cost whose depth at `p - a` strictly decreases by 1! -/
theorem decrease_pivot_depth_step (w : Nat → Nat) (k a b p l m r : Nat)
    (hk : k ≥ 2) (hap : a ≤ p) (hpb : p < b)
    (hmax : ∀ x, a ≤ x → x < b → w x ≤ w p)
    (fsL fsM fsR : List OTree)
    (hv : ValidForest w k a b l m r fsL fsM fsR)
    (hhasLeaf : ¬ AllNodes fsM)
    (hdep : 2 ≤ forestDepthAt fsL fsM fsR (p - a)) :
    ∃ fsL' fsM' fsR' : List OTree,
      ValidForest w k a b l m r fsL' fsM' fsR' ∧
      boundedForestCost fsL' fsM' fsR' ≤ boundedForestCost fsL fsM fsR ∧
      forestDepthAt fsL' fsM' fsR' (p - a) < forestDepthAt fsL fsM fsR (p - a) := by
  obtain ⟨hLf, hMf, hRf, hLl, hMl, hRl, hlv⟩ := hv
  have hpos_lt : p - a < (boundedForestLeaves fsL fsM fsR).length := by
    rw [hlv, slice_length]; omega
  unfold boundedForestLeaves at hpos_lt hlv
  -- Helper: apply `rearrangement_lemma_left` on a suffix of `(fsL, fsM, fsR)` where
  -- `fsM = mA ++ [.leaf ax] ++ mB ++ mC` (`AllNodes mB`), `U = .node cs` is in `flattenNodes mB ++ fsR`,
  -- or symmetric right case!
  -- Split on which of the 3 zones (`fsL`, `fsM`, `fsR`) contains `p - a`!
  by_cases hInL : p - a < (OTree.leavesList fsL).length
  · -- Zone 1: `p` lies in `fsL` at depth ≥ 2, so `U = .node cs` is inside `fsL`!
    -- Take the FIRST single leaf `.leaf ax` in `fsM = mPre ++ [.leaf ax] ++ mSuf` (`AllNodes mPre`).
    obtain ⟨mPre, ax, mSuf, hmEq, hmPre_nodes⟩ := split_first_leaf fsM hhasLeaf
    obtain ⟨lPre, U, lSuf, hlEq, hl_lo, hl_hi, hl_dep⟩ := split_at_leaf_idx fsL (p - a) hInL
    have hU_dep : 1 ≤ leafDepthTree U (p - a - (OTree.leavesList lPre).length) := by
      unfold forestDepthAt at hdep
      simp only [hInL, ↓reduceIte] at hdep
      omega
    obtain ⟨cs, hU_eq⟩ := tree_eq_node_of_depth_pos hU_dep
    subst hU_eq
    -- Extract full-k-arity of `mPre` and `mSuf`
    have hmSplitFull : OTree.IsFullKList k mPre ∧ OTree.IsFullKList k mSuf := by
      rw [hmEq, OTree.isFullKList_append, OTree.isFullKList_append] at hMf
      exact ⟨hMf.1.1, hMf.2⟩
    obtain ⟨hPre_len, hPre_full, hPre_lv, hPre_w, hPre_mc⟩ :=
      flattenNodes_props mPre hmSplitFull.1 hmPre_nodes
    -- Apply `rearrangement_lemma_right` on `oldFlat = lPre ++ [node cs] ++ lSuf ++ flattenNodes mPre`
    -- with `l' = l`, `m' = mPre.length`, `r' = 0`!
    let pre := lPre
    let q1 := lSuf ++ flattenNodes mPre
    let q2 : List OTree := []
    have hflat_full : OTree.IsFullKList k (pre ++ [OTree.node cs] ++ q1 ++ q2) := by
      rw [hlEq] at hLf
      simp only [pre, q1, q2, List.append_nil, List.append_assoc, OTree.isFullKList_append] at hLf ⊢
      exact ⟨hLf.1, hLf.2.1, hLf.2.2, hPre_full⟩
    have hflat_len : (pre ++ [OTree.node cs] ++ q1 ++ q2).length = l + mPre.length * k + 0 := by
      have : fsL.length = lPre.length + 1 + lSuf.length := by rw [hlEq]; simp; omega
      simp only [pre, q1, q2, List.length_append, List.length_cons, List.length_nil, hPre_len]
      omega
    have hR := rearrangement_lemma_right k (by omega) l mPre.length 0 ax pre q1 q2 cs hflat_full hflat_len
    let newFlat := pre ++ cs ++ q1 ++ [OTree.leaf ax] ++ q2
    let newL := newFlat.take l
    let newMidPre := groupByK k (by omega) ((newFlat.drop l).take ((mPre.length + 1) * k))
    let newM := newMidPre ++ mSuf
    -- `ax ≤ w p ≤ (node cs).weight`
    have hax_mem : ax ∈ slice w a (b - a) := by
      rw [← hlv, hmEq]
      simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves]
    have hwp_mem : w p ∈ (OTree.node cs).leaves := by
      have hlv_all : OTree.leavesList (lPre ++ [OTree.node cs] ++ (lSuf ++ fsM ++ fsR)) = slice w a (b - a) := by
        rw [← hlv, hlEq]; simp [OTree.leavesList_append, OTree.leavesList, List.append_assoc]
      have h := mem_tree_leaves_of_slice w a (b - a) (p - a) lPre (lSuf ++ fsM ++ fsR) (OTree.node cs) hlv_all hl_lo hl_hi
      rwa [show a + (p - a) = p by omega] at h
    have hax_le_U : ax ≤ (OTree.node cs).weight :=
      Nat.le_trans (le_max_of_mem_slice w hmax hax_mem) (OTree.leaf_le_weight hwp_mem)
    -- Verify ValidForest, cost ≤, and strict depth decrease!
    have hnewFlat_len : newFlat.length = l + (mPre.length + 1) * k + 0 := hR.1
    have hnewR_nil : newFlat.drop (l + (mPre.length + 1) * k) = [] := List.drop_eq_nil_of_le (by omega)
    refine ⟨newL, newM, fsR, ?_, ?_, ?_⟩
    · refine ⟨hR.2.1, (OTree.isFullKList_append _ _).mpr ⟨hR.2.2.1, hmSplitFull.2⟩, hRf, ?_, ?_, hRl, ?_⟩
      · simp [newL, hnewFlat_len]
      · have hmid_len : ((newFlat.drop l).take ((mPre.length + 1) * k)).length = (mPre.length + 1) * k := by
          simp [hnewFlat_len]
        have hm_len : m = mPre.length + 1 + mSuf.length := by rw [← hMl, hmEq]; simp; omega
        simp [newM, newMidPre, groupByK_length k (by omega) (mPre.length + 1) _ hmid_len, hm_len]
      · have hlv_R : boundedForestLeaves newL newMidPre (newFlat.drop (l + (mPre.length + 1) * k)) =
            OTree.leavesList pre ++ OTree.leavesList [OTree.node cs] ++ OTree.leavesList q1 ++ [ax] ++ OTree.leavesList q2 :=
          hR.2.2.2.2.1
        rw [hnewR_nil] at hlv_R
        simp only [boundedForestLeaves, OTree.leavesList, List.append_nil] at hlv_R
        simp only [boundedForestLeaves, newM, OTree.leavesList_append]
        rw [← List.append_assoc, hlv_R]
        rw [← hlv, hlEq, hmEq]
        simp [pre, q1, q2, OTree.leavesList_append, OTree.leavesList, OTree.leaves, hPre_lv, List.append_assoc]
    · have hcost_R : boundedForestCost newL newMidPre (newFlat.drop (l + (mPre.length + 1) * k)) + (OTree.node cs).weight =
          (OTree.mergeCostList (pre ++ [OTree.node cs] ++ q1 ++ q2) + OTree.weightList (pre ++ [OTree.node cs] ++ q1 ++ q2)) + ax :=
        hR.2.2.2.2.2
      rw [hnewR_nil] at hcost_R
      simp only [boundedForestCost, OTree.mergeCostList, OTree.weightList, Nat.add_zero] at hcost_R
      have h_old_flat : OTree.mergeCostList (pre ++ [OTree.node cs] ++ q1 ++ q2) +
          OTree.weightList (pre ++ [OTree.node cs] ++ q1 ++ q2) =
          (OTree.mergeCostList fsL + OTree.weightList fsL) + OTree.mergeCostList mPre := by
        rw [hlEq]
        simp only [pre, q1, q2, List.append_nil, OTree.mergeCostList_append, OTree.weightList_append,
          OTree.mergeCostList, OTree.weightList]
        omega
      have h_old_M : OTree.mergeCostList fsM = OTree.mergeCostList mPre + OTree.mergeCostList mSuf := by
        rw [hmEq, OTree.mergeCostList_append, OTree.mergeCostList_append]
        simp [OTree.mergeCostList, OTree.mergeCost]
      simp only [boundedForestCost, newM, OTree.mergeCostList_append]
      omega
    · -- Depth drops by 1!
      have hidx_newFlat : p - a < (OTree.leavesList newFlat).length := by
        simp only [newFlat, pre, q1, q2, OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.length_append]
        have : (OTree.leavesList lPre).length + (OTree.leavesList cs).length =
            (OTree.leavesList lPre).length + (OTree.node cs).leaves.length := rfl
        omega
      have hdep_new_eq : forestDepthAt newL newM fsR (p - a) =
          forestDepthAt newL newMidPre [] (p - a) := by
        have hlt_lm : p - a < (OTree.leavesList newL).length + (OTree.leavesList newMidPre).length := by
          have hle_tot : (OTree.leavesList newL).length + (OTree.leavesList newMidPre).length =
              (OTree.leavesList newFlat).length := by
            have := congrArg List.length (assembled_forest_leaves k (by omega) l (mPre.length + 1) 0 newFlat hnewFlat_len)
            simp only [boundedForestLeaves, hnewR_nil, OTree.leavesList, List.append_nil, List.length_append] at this
            exact this
          omega
        unfold forestDepthAt
        by_cases h1 : p - a < (OTree.leavesList newL).length
        · simp [h1]
        · simp only [h1, ↓reduceIte, newM, OTree.leavesList_append, List.length_append,
            show p - a < (OTree.leavesList newL).length + ((OTree.leavesList newMidPre).length + (OTree.leavesList mSuf).length) by omega,
            hlt_lm]
          rw [leafDepthList_append]
          simp [show p - a - (OTree.leavesList newL).length < (OTree.leavesList newMidPre).length by omega]
      rw [hdep_new_eq]
      have hdep_asm := assembled_forest_depthAt k (by omega) l (mPre.length + 1) 0 newFlat hnewFlat_len (p - a) hidx_newFlat
      rw [hnewR_nil] at hdep_asm
      rw [hdep_asm]
      -- Compute `leafDepthList newFlat (p - a) = leafDepthList cs (p - a - |leaves lPre|)`!
      have hdep_nf : leafDepthList newFlat (p - a) = leafDepthList cs (p - a - (OTree.leavesList lPre).length) := by
        simp only [newFlat, pre, List.append_assoc]
        rw [leafDepthList_append]
        have hnot : ¬(p - a < (OTree.leavesList lPre).length) := by omega
        simp only [hnot, ↓reduceIte]
        rw [leafDepthList_append]
        have hlt_cs : p - a - (OTree.leavesList lPre).length < (OTree.leavesList cs).length := by
          simp only [OTree.leaves] at hl_hi; omega
        simp [hlt_cs]
      rw [hdep_nf]
      unfold forestDepthAt
      simp only [hInL, ↓reduceIte, hl_dep, leafDepthTree]
      omega
  · by_cases hInM : p - a < (OTree.leavesList fsL).length + (OTree.leavesList fsM).length
    · -- Zone 2: `p` lies in `fsM` at depth ≥ 2!
      -- Locate `fsM = mPre ++ [node midCs] ++ mSuf`, and locate `U = .node cs` inside `midCs`!
      let idxM := p - a - (OTree.leavesList fsL).length
      have hidxM_lt : idxM < (OTree.leavesList fsM).length := by omega
      obtain ⟨mPre, Mnode, mSuf, hmEq, hm_lo, hm_hi, hm_dep⟩ := split_at_leaf_idx fsM idxM hidxM_lt
      have hM_dep2 : 2 ≤ leafDepthTree Mnode (idxM - (OTree.leavesList mPre).length) := by
        unfold forestDepthAt at hdep
        simp only [hInL, hInM, ↓reduceIte] at hdep
        change 2 ≤ leafDepthList fsM idxM at hdep
        rw [hm_dep] at hdep
        exact hdep
      obtain ⟨midCs, hMnode_eq⟩ := tree_eq_node_of_depth_pos (by omega : 1 ≤ leafDepthTree Mnode (idxM - (OTree.leavesList mPre).length))
      subst hMnode_eq
      let idxMid := idxM - (OTree.leavesList mPre).length
      have hidxMid_lt : idxMid < (OTree.leavesList midCs).length := by
        simp only [OTree.leaves] at hm_hi; omega
      obtain ⟨cPre, U, cSuf, hcEq, hc_lo, hc_hi, hc_dep⟩ := split_at_leaf_idx midCs idxMid hidxMid_lt
      have hU_dep1 : 1 ≤ leafDepthTree U (idxMid - (OTree.leavesList cPre).length) := by
        change 2 ≤ leafDepthTree (OTree.node midCs) idxMid at hM_dep2
        simp only [leafDepthTree, hc_dep] at hM_dep2
        omega
      obtain ⟨cs, hU_eq⟩ := tree_eq_node_of_depth_pos hU_dep1
      subst hU_eq
      -- Since `¬ AllNodes fsM` and `Mnode = .node midCs`, EITHER `¬ AllNodes mPre` OR `¬ AllNodes mSuf`!
      have hLeafLR : ¬ AllNodes mPre ∨ ¬ AllNodes mSuf := by
        by_cases h1 : AllNodes mPre
        · right; intro h2; apply hhasLeaf
          rw [hmEq, allNodes_append, allNodes_append]; exact ⟨⟨h1, trivial⟩, h2⟩
        · left; exact h1
      have hmFullSplit : OTree.IsFullKList k mPre ∧ (OTree.node midCs).IsFullK k ∧ OTree.IsFullKList k mSuf := by
        rw [hmEq, OTree.isFullKList_append, OTree.isFullKList_append] at hMf
        exact ⟨hMf.1.1, hMf.1.2.1, hMf.2⟩
      obtain ⟨hmPre_full, ⟨hmidCs_len, hmidCs_full⟩, hmSuf_full⟩ := hmFullSplit
      have hwp_mem : w p ∈ (OTree.node cs).leaves := by
        have hlv_all : OTree.leavesList ((fsL ++ mPre ++ cPre) ++ [OTree.node cs] ++ (cSuf ++ mSuf ++ fsR)) = slice w a (b - a) := by
          rw [← hlv, hmEq, hcEq]; simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_assoc]
        have h := mem_tree_leaves_of_slice w a (b - a) (p - a) (fsL ++ mPre ++ cPre) (cSuf ++ mSuf ++ fsR) (OTree.node cs) hlv_all
          (by simp [OTree.leavesList_append]; omega) (by simp [OTree.leavesList_append]; omega)
        rwa [show a + (p - a) = p by omega] at h
      rcases hLeafLR with hLeafLeft | hLeafRight
      · -- Subzone 2a: closest leaf `.leaf ax` is in `mPre = mA ++ [.leaf ax] ++ mB` (`AllNodes mB`)!
        obtain ⟨mA, ax, mB, hmPre_eq, hmB_nodes⟩ := split_last_leaf mPre hLeafLeft
        have hmAB_full : OTree.IsFullKList k mA ∧ OTree.IsFullKList k mB := by
          rw [hmPre_eq, OTree.isFullKList_append, OTree.isFullKList_append] at hmPre_full
          exact ⟨hmPre_full.1.1, hmPre_full.2⟩
        obtain ⟨hmB_len, hmB_full, hmB_lv, hmB_w, hmB_mc⟩ := flattenNodes_props mB hmAB_full.2 hmB_nodes
        -- Apply `rearrangement_lemma_left` on `oldFlat = [] ++ (flattenNodes mB ++ cPre) ++ [node cs] ++ cSuf`
        -- with `l' = 0`, `m' = mB.length + 1`, `r' = 0`!
        let p1 : List OTree := []
        let p2 := flattenNodes mB ++ cPre
        let post := cSuf
        have hflat_full : OTree.IsFullKList k (p1 ++ p2 ++ [OTree.node cs] ++ post) := by
          rw [hcEq] at hmidCs_full
          simp only [p1, p2, post, List.nil_append, List.append_assoc, OTree.isFullKList_append] at hmidCs_full ⊢
          exact ⟨hmB_full, hmidCs_full.1, hmidCs_full.2.1, hmidCs_full.2.2⟩
        have hflat_len : (p1 ++ p2 ++ [OTree.node cs] ++ post).length = 0 + (mB.length + 1) * k + 0 := by
          have : cPre.length + 1 + cSuf.length = k := by
            have := congrArg List.length hcEq; simp at this; omega
          simp only [p1, p2, post, List.length_append, List.length_cons, List.length_nil, hmB_len, Nat.succ_mul]
          omega
        have hL := rearrangement_lemma_left k (by omega) 0 (mB.length + 1) 0 ax p1 p2 post cs hflat_full hflat_len
        let newFlat := p1 ++ [OTree.leaf ax] ++ p2 ++ cs ++ post
        let newSeg := groupByK k (by omega) newFlat
        let newM := mA ++ newSeg ++ mSuf
        have hnewFlat_len : newFlat.length = (mB.length + 1 + 1) * k := by
          have h1 : newFlat.length = 0 + (mB.length + 1 + 1) * k + 0 := hL.1
          omega
        have hax_mem : ax ∈ slice w a (b - a) := by
          rw [← hlv, hmEq, hmPre_eq]
          simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves]
        have hax_le_U : ax ≤ (OTree.node cs).weight :=
          Nat.le_trans (le_max_of_mem_slice w hmax hax_mem) (OTree.leaf_le_weight hwp_mem)
        have hseg_lv : OTree.leavesList newSeg = [ax] ++ OTree.leavesList mB ++ OTree.leavesList midCs := by
          rw [groupByK_leaves k (by omega) (mB.length + 1 + 1) newFlat hnewFlat_len]
          rw [hcEq]
          simp [newFlat, p1, p2, post, OTree.leavesList_append, OTree.leavesList, OTree.leaves, hmB_lv, List.append_assoc]
        refine ⟨fsL, newM, fsR, ?_, ?_, ?_⟩
        · refine ⟨hLf, ?_, hRf, hLl, ?_, hRl, ?_⟩
          · rw [OTree.isFullKList_append, OTree.isFullKList_append]
            have hseg_full : OTree.IsFullKList k newSeg := by
              have h1 : OTree.IsFullKList k (groupByK k (by omega) ((newFlat.drop 0).take ((mB.length + 1 + 1) * k))) := hL.2.2.1
              rw [List.drop_zero, List.take_of_length_le (by omega : newFlat.length ≤ (mB.length + 1 + 1) * k)] at h1
              exact h1
            exact ⟨⟨hmAB_full.1, hseg_full⟩, hmSuf_full⟩
          · have hm_len : m = mA.length + 1 + mB.length + 1 + mSuf.length := by
              rw [← hMl, hmEq, hmPre_eq]; simp; omega
            simp [newM, newSeg, groupByK_length k (by omega) (mB.length + 1 + 1) newFlat hnewFlat_len, hm_len]
            omega
          · simp only [boundedForestLeaves, newM, OTree.leavesList_append, hseg_lv]
            rw [← hlv, hmEq, hmPre_eq]
            simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_assoc]
        · have hcost_L : boundedForestCost (newFlat.take 0)
              (groupByK k (by omega) ((newFlat.drop 0).take ((mB.length + 1 + 1) * k)))
              (newFlat.drop (0 + (mB.length + 1 + 1) * k)) + (OTree.node cs).weight =
              (OTree.mergeCostList (p1 ++ p2 ++ [OTree.node cs] ++ post) +
               OTree.weightList (p1 ++ p2 ++ [OTree.node cs] ++ post)) + ax := hL.2.2.2.2.2
          have hnew_drop : newFlat.drop (0 + (mB.length + 1 + 1) * k) = [] := List.drop_eq_nil_of_le (by omega)
          have hnew_take : (newFlat.drop 0).take ((mB.length + 1 + 1) * k) = newFlat :=
            List.take_of_length_le (by simp [hnewFlat_len])
          rw [hnew_take, hnew_drop] at hcost_L
          simp only [boundedForestCost, List.take_zero, OTree.mergeCostList, OTree.weightList, Nat.zero_add, Nat.add_zero] at hcost_L
          have h_old_flat : OTree.mergeCostList (p1 ++ p2 ++ [OTree.node cs] ++ post) +
              OTree.weightList (p1 ++ p2 ++ [OTree.node cs] ++ post) =
              OTree.mergeCostList mB + (OTree.node midCs).mergeCost := by
            simp only [p1, p2, post, List.nil_append, OTree.mergeCostList_append, OTree.weightList_append,
              OTree.mergeCostList, OTree.weightList, OTree.mergeCost]
            rw [hcEq]
            simp only [OTree.mergeCostList_append, OTree.weightList_append,
              OTree.mergeCostList, OTree.weightList, OTree.mergeCost, OTree.weight]
            omega
          have h_old_M : OTree.mergeCostList fsM =
              OTree.mergeCostList mA + OTree.mergeCostList mB + (OTree.node midCs).mergeCost + OTree.mergeCostList mSuf := by
            rw [hmEq, hmPre_eq]
            simp [OTree.mergeCostList_append, OTree.mergeCostList, OTree.mergeCost, Nat.add_assoc]
          simp only [boundedForestCost, newM, OTree.mergeCostList_append]
          change OTree.mergeCostList newSeg + (OTree.node cs).weight = _ at hcost_L
          omega
        · -- Depth drops by 1!
          have hnewM_lv : OTree.leavesList newM = OTree.leavesList fsM := by
            simp only [newM, OTree.leavesList_append, hseg_lv, hmEq, hmPre_eq,
              OTree.leavesList, OTree.leaves, List.append_nil, List.append_assoc]
          have hnewM_len : (OTree.leavesList newM).length = (OTree.leavesList fsM).length :=
            congrArg List.length hnewM_lv
          unfold forestDepthAt
          simp only [hInL, hnewM_len, hInM, ↓reduceIte]
          change leafDepthList (mA ++ newSeg ++ mSuf) idxM < leafDepthList fsM idxM
          have hmPre_lv : (OTree.leavesList mPre).length =
              (OTree.leavesList mA).length + 1 + (OTree.leavesList mB).length := by
            rw [hmPre_eq]; simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.length_append]; omega
          rw [List.append_assoc, leafDepthList_append]
          have hge_mA : ¬(idxM < (OTree.leavesList mA).length) := by omega
          simp only [hge_mA, ↓reduceIte]
          rw [leafDepthList_append]
          have hlt_seg : idxM - (OTree.leavesList mA).length < (OTree.leavesList newSeg).length := by
            rw [hseg_lv]; simp [List.length_append]; omega
          simp only [hlt_seg, ↓reduceIte]
          have hlt_nf : idxM - (OTree.leavesList mA).length < (OTree.leavesList newFlat).length := by
            rw [← groupByK_leaves k (by omega) (mB.length + 1 + 1) newFlat hnewFlat_len]; exact hlt_seg
          rw [leafDepthList_groupByK k (by omega) (mB.length + 1 + 1) newFlat hnewFlat_len _ hlt_nf]
          -- Evaluate `leafDepthList newFlat (idxM - |leaves mA|)` inside `cs`!
          have hdep_nf : leafDepthList newFlat (idxM - (OTree.leavesList mA).length) =
              leafDepthList cs (idxMid - (OTree.leavesList cPre).length) := by
            simp only [newFlat, p1, p2, List.nil_append, List.append_assoc]
            rw [leafDepthList_append, leafDepthList_append, leafDepthList_append]
            have h1 : ¬(idxM - (OTree.leavesList mA).length < 1) := by omega
            have h2 : ¬(idxM - (OTree.leavesList mA).length - 1 < (OTree.leavesList mB).length) := by omega
            have h3 : ¬(idxM - (OTree.leavesList mA).length - 1 - (OTree.leavesList mB).length < (OTree.leavesList cPre).length) := by omega
            simp only [OTree.leavesList, OTree.leaves, List.append_nil, List.length_cons, List.length_nil, hmB_lv, h1, h2, h3, ↓reduceIte]
            rw [leafDepthList_append]
            have h4 : idxM - (OTree.leavesList mA).length - 1 - (OTree.leavesList mB).length - (OTree.leavesList cPre).length =
                idxMid - (OTree.leavesList cPre).length := by omega
            rw [h4]
            have h5 : idxMid - (OTree.leavesList cPre).length < (OTree.leavesList cs).length := by
              simp only [OTree.leaves] at hc_hi; omega
            simp [h5]
          rw [hdep_nf, hm_dep, leafDepthTree, hc_dep, leafDepthTree]
          omega
      · -- Subzone 2b: closest leaf `.leaf ax` is in `mSuf = mB ++ [.leaf ax] ++ mC` (`AllNodes mB`)!
        obtain ⟨mB, ax, mC, hmSuf_eq, hmB_nodes⟩ := split_first_leaf mSuf hLeafRight
        have hmBC_full : OTree.IsFullKList k mB ∧ OTree.IsFullKList k mC := by
          rw [hmSuf_eq, OTree.isFullKList_append, OTree.isFullKList_append] at hmSuf_full
          exact ⟨hmSuf_full.1.1, hmSuf_full.2⟩
        obtain ⟨hmB_len, hmB_full, hmB_lv, hmB_w, hmB_mc⟩ := flattenNodes_props mB hmBC_full.1 hmB_nodes
        -- Apply `rearrangement_lemma_right` on `oldFlat = cPre ++ [node cs] ++ (cSuf ++ flattenNodes mB) ++ []`
        -- with `l' = 0`, `m' = mB.length + 1`, `r' = 0`!
        let pre := cPre
        let q1 := cSuf ++ flattenNodes mB
        let q2 : List OTree := []
        have hflat_full : OTree.IsFullKList k (pre ++ [OTree.node cs] ++ q1 ++ q2) := by
          rw [hcEq] at hmidCs_full
          simp only [pre, q1, q2, List.append_nil, List.append_assoc, OTree.isFullKList_append] at hmidCs_full ⊢
          exact ⟨hmidCs_full.1, hmidCs_full.2.1, hmidCs_full.2.2, hmB_full⟩
        have hflat_len : (pre ++ [OTree.node cs] ++ q1 ++ q2).length = 0 + (mB.length + 1) * k + 0 := by
          have : cPre.length + 1 + cSuf.length = k := by
            have := congrArg List.length hcEq; simp at this; omega
          simp only [pre, q1, q2, List.length_append, List.length_cons, List.length_nil, hmB_len, Nat.succ_mul]
          omega
        have hR := rearrangement_lemma_right k (by omega) 0 (mB.length + 1) 0 ax pre q1 q2 cs hflat_full hflat_len
        let newFlat := pre ++ cs ++ q1 ++ [OTree.leaf ax] ++ q2
        let newSeg := groupByK k (by omega) newFlat
        let newM := mPre ++ newSeg ++ mC
        have hnewFlat_len : newFlat.length = (mB.length + 1 + 1) * k := by
          have h1 : newFlat.length = 0 + (mB.length + 1 + 1) * k + 0 := hR.1
          omega
        have hax_mem : ax ∈ slice w a (b - a) := by
          rw [← hlv, hmEq, hmSuf_eq]
          simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves]
        have hax_le_U : ax ≤ (OTree.node cs).weight :=
          Nat.le_trans (le_max_of_mem_slice w hmax hax_mem) (OTree.leaf_le_weight hwp_mem)
        have hseg_lv : OTree.leavesList newSeg = OTree.leavesList midCs ++ OTree.leavesList mB ++ [ax] := by
          rw [groupByK_leaves k (by omega) (mB.length + 1 + 1) newFlat hnewFlat_len]
          rw [hcEq]
          simp [newFlat, pre, q1, q2, OTree.leavesList_append, OTree.leavesList, OTree.leaves, hmB_lv, List.append_assoc]
        refine ⟨fsL, newM, fsR, ?_, ?_, ?_⟩
        · refine ⟨hLf, ?_, hRf, hLl, ?_, hRl, ?_⟩
          · rw [OTree.isFullKList_append, OTree.isFullKList_append]
            have hseg_full : OTree.IsFullKList k newSeg := by
              have h1 : OTree.IsFullKList k (groupByK k (by omega) ((newFlat.drop 0).take ((mB.length + 1 + 1) * k))) := hR.2.2.1
              rw [List.drop_zero, List.take_of_length_le (by omega : newFlat.length ≤ (mB.length + 1 + 1) * k)] at h1
              exact h1
            exact ⟨⟨hmPre_full, hseg_full⟩, hmBC_full.2⟩
          · have hm_len : m = mPre.length + 1 + mB.length + 1 + mC.length := by
              rw [← hMl, hmEq, hmSuf_eq]; simp; omega
            simp [newM, newSeg, groupByK_length k (by omega) (mB.length + 1 + 1) newFlat hnewFlat_len, hm_len]
            omega
          · simp only [boundedForestLeaves, newM, OTree.leavesList_append, hseg_lv]
            rw [← hlv, hmEq, hmSuf_eq]
            simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_assoc]
        · have hcost_R : boundedForestCost (newFlat.take 0)
              (groupByK k (by omega) ((newFlat.drop 0).take ((mB.length + 1 + 1) * k)))
              (newFlat.drop (0 + (mB.length + 1 + 1) * k)) + (OTree.node cs).weight =
              (OTree.mergeCostList (pre ++ [OTree.node cs] ++ q1 ++ q2) +
               OTree.weightList (pre ++ [OTree.node cs] ++ q1 ++ q2)) + ax := hR.2.2.2.2.2
          have hnew_drop : newFlat.drop (0 + (mB.length + 1 + 1) * k) = [] := List.drop_eq_nil_of_le (by omega)
          have hnew_take : (newFlat.drop 0).take ((mB.length + 1 + 1) * k) = newFlat :=
            List.take_of_length_le (by simp [hnewFlat_len])
          rw [hnew_take, hnew_drop] at hcost_R
          simp only [boundedForestCost, List.take_zero, OTree.mergeCostList, OTree.weightList, Nat.zero_add, Nat.add_zero] at hcost_R
          have h_old_flat : OTree.mergeCostList (pre ++ [OTree.node cs] ++ q1 ++ q2) +
              OTree.weightList (pre ++ [OTree.node cs] ++ q1 ++ q2) =
              (OTree.node midCs).mergeCost + OTree.mergeCostList mB := by
            simp only [pre, q1, q2, List.append_nil, OTree.mergeCostList_append, OTree.weightList_append,
              OTree.mergeCostList, OTree.weightList, OTree.mergeCost]
            rw [hcEq]
            simp only [OTree.mergeCostList_append, OTree.weightList_append,
              OTree.mergeCostList, OTree.weightList, OTree.mergeCost, OTree.weight]
            omega
          have h_old_M : OTree.mergeCostList fsM =
              OTree.mergeCostList mPre + (OTree.node midCs).mergeCost + OTree.mergeCostList mB + OTree.mergeCostList mC := by
            rw [hmEq, hmSuf_eq]
            simp [OTree.mergeCostList_append, OTree.mergeCostList, OTree.mergeCost, Nat.add_assoc]
          simp only [boundedForestCost, newM, OTree.mergeCostList_append]
          change OTree.mergeCostList newSeg + (OTree.node cs).weight = _ at hcost_R
          omega
        · -- Depth drops by 1!
          have hnewM_lv : OTree.leavesList newM = OTree.leavesList fsM := by
            simp only [newM, OTree.leavesList_append, hseg_lv, hmEq, hmSuf_eq,
              OTree.leavesList, OTree.leaves, List.append_nil, List.append_assoc]
          have hnewM_len : (OTree.leavesList newM).length = (OTree.leavesList fsM).length :=
            congrArg List.length hnewM_lv
          unfold forestDepthAt
          simp only [hInL, hnewM_len, hInM, ↓reduceIte]
          change leafDepthList (mPre ++ newSeg ++ mC) idxM < leafDepthList fsM idxM
          rw [List.append_assoc, leafDepthList_append]
          have hge_mPre : ¬(idxM < (OTree.leavesList mPre).length) := by omega
          simp only [hge_mPre, ↓reduceIte]
          rw [leafDepthList_append]
          have hlt_seg : idxMid < (OTree.leavesList newSeg).length := by
            rw [hseg_lv]; simp [List.length_append]; omega
          simp only [show idxM - (OTree.leavesList mPre).length = idxMid by rfl, hlt_seg, ↓reduceIte]
          have hlt_nf : idxMid < (OTree.leavesList newFlat).length := by
            rw [← groupByK_leaves k (by omega) (mB.length + 1 + 1) newFlat hnewFlat_len]; exact hlt_seg
          rw [leafDepthList_groupByK k (by omega) (mB.length + 1 + 1) newFlat hnewFlat_len _ hlt_nf]
          have hdep_nf : leafDepthList newFlat idxMid =
              leafDepthList cs (idxMid - (OTree.leavesList cPre).length) := by
            simp only [newFlat, pre, List.append_assoc]
            rw [leafDepthList_append]
            have h1 : ¬(idxMid < (OTree.leavesList cPre).length) := by omega
            simp only [h1, ↓reduceIte]
            rw [leafDepthList_append]
            have h2 : idxMid - (OTree.leavesList cPre).length < (OTree.leavesList cs).length := by
              simp only [OTree.leaves] at hc_hi; omega
            simp [h2]
          rw [hdep_nf, hm_dep, leafDepthTree, hc_dep, leafDepthTree]
          omega
    · -- Zone 3: `p` lies in `fsR` at depth ≥ 2, symmetric to Zone 1!
      let idxR := p - a - (OTree.leavesList fsL).length - (OTree.leavesList fsM).length
      have hidxR_lt : idxR < (OTree.leavesList fsR).length := by
        simp [List.length_append] at hpos_lt; omega
      obtain ⟨mPre, ax, mSuf, hmEq, hmSuf_nodes⟩ := split_last_leaf fsM hhasLeaf
      obtain ⟨rPre, U, rSuf, hrEq, hr_lo, hr_hi, hr_dep⟩ := split_at_leaf_idx fsR idxR hidxR_lt
      have hU_dep : 1 ≤ leafDepthTree U (idxR - (OTree.leavesList rPre).length) := by
        unfold forestDepthAt at hdep
        simp only [hInL, hInM, ↓reduceIte] at hdep
        change 2 ≤ 1 + leafDepthList fsR idxR at hdep
        rw [hr_dep] at hdep
        omega
      obtain ⟨cs, hU_eq⟩ := tree_eq_node_of_depth_pos hU_dep
      subst hU_eq
      have hmSplitFull : OTree.IsFullKList k mPre ∧ OTree.IsFullKList k mSuf := by
        rw [hmEq, OTree.isFullKList_append, OTree.isFullKList_append] at hMf
        exact ⟨hMf.1.1, hMf.2⟩
      obtain ⟨hSuf_len, hSuf_full, hSuf_lv, hSuf_w, hSuf_mc⟩ :=
        flattenNodes_props mSuf hmSplitFull.2 hmSuf_nodes
      -- Apply `rearrangement_lemma_left` on `oldFlat = [] ++ (flattenNodes mSuf ++ rPre) ++ [node cs] ++ rSuf`
      -- with `l' = 0`, `m' = mSuf.length`, `r' = r`!
      let p1 : List OTree := []
      let p2 := flattenNodes mSuf ++ rPre
      let post := rSuf
      have hflat_full : OTree.IsFullKList k (p1 ++ p2 ++ [OTree.node cs] ++ post) := by
        rw [hrEq] at hRf
        simp only [p1, p2, post, List.nil_append, List.append_assoc, OTree.isFullKList_append] at hRf ⊢
        exact ⟨hSuf_full, hRf.1, hRf.2.1, hRf.2.2⟩
      have hflat_len : (p1 ++ p2 ++ [OTree.node cs] ++ post).length = 0 + mSuf.length * k + r := by
        have : fsR.length = rPre.length + 1 + rSuf.length := by rw [hrEq]; simp; omega
        simp only [p1, p2, post, List.length_append, List.length_cons, List.length_nil, hSuf_len]
        omega
      have hL := rearrangement_lemma_left k (by omega) 0 mSuf.length r ax p1 p2 post cs hflat_full hflat_len
      let newFlat := p1 ++ [OTree.leaf ax] ++ p2 ++ cs ++ post
      let newMidSuf := groupByK k (by omega) ((newFlat.drop 0).take ((mSuf.length + 1) * k))
      let newR := newFlat.drop (0 + (mSuf.length + 1) * k)
      let newM := mPre ++ newMidSuf
      have hnewFlat_len : newFlat.length = 0 + (mSuf.length + 1) * k + r := hL.1
      have hax_mem : ax ∈ slice w a (b - a) := by
        rw [← hlv, hmEq]; simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves]
      have hwp_mem : w p ∈ (OTree.node cs).leaves := by
        have hlv_all : OTree.leavesList ((fsL ++ fsM ++ rPre) ++ [OTree.node cs] ++ rSuf) = slice w a (b - a) := by
          rw [← hlv, hrEq]; simp [OTree.leavesList_append, OTree.leavesList, List.append_assoc]
        have h := mem_tree_leaves_of_slice w a (b - a) (p - a) (fsL ++ fsM ++ rPre) rSuf (OTree.node cs) hlv_all
          (by simp [OTree.leavesList_append]; omega) (by simp [OTree.leavesList_append]; omega)
        rwa [show a + (p - a) = p by omega] at h
      have hax_le_U : ax ≤ (OTree.node cs).weight :=
        Nat.le_trans (le_max_of_mem_slice w hmax hax_mem) (OTree.leaf_le_weight hwp_mem)
      have hlv_L : boundedForestLeaves (newFlat.take 0) newMidSuf newR =
          OTree.leavesList p1 ++ [ax] ++ OTree.leavesList p2 ++ OTree.leavesList [OTree.node cs] ++ OTree.leavesList post :=
        hL.2.2.2.2.1
      simp only [boundedForestLeaves, List.take_zero, OTree.leavesList, List.nil_append] at hlv_L
      refine ⟨fsL, newM, newR, ?_, ?_, ?_⟩
      · refine ⟨hLf, (OTree.isFullKList_append _ _).mpr ⟨hmSplitFull.1, hL.2.2.1⟩, hL.2.2.2.1, hLl, ?_, ?_, ?_⟩
        · have hmid_len : ((newFlat.drop 0).take ((mSuf.length + 1) * k)).length = (mSuf.length + 1) * k := by
            simp [hnewFlat_len]
          have hm_len : m = mPre.length + 1 + mSuf.length := by rw [← hMl, hmEq]; simp; omega
          have hgl := groupByK_length k (by omega) (mSuf.length + 1) _ hmid_len
          simp only [newM, newMidSuf, List.length_append, hgl]
          omega
        · simp [newR, hnewFlat_len]
        · simp only [boundedForestLeaves, newM, OTree.leavesList_append]
          rw [List.append_assoc, List.append_assoc, hlv_L]
          rw [← hlv, hmEq, hrEq]
          simp [p1, p2, post, OTree.leavesList_append, OTree.leavesList, OTree.leaves, hSuf_lv, List.append_assoc]
      · have hcost_L : boundedForestCost (newFlat.take 0) newMidSuf newR + (OTree.node cs).weight =
            (OTree.mergeCostList (p1 ++ p2 ++ [OTree.node cs] ++ post) +
             OTree.weightList (p1 ++ p2 ++ [OTree.node cs] ++ post)) + ax := hL.2.2.2.2.2
        simp only [boundedForestCost, List.take_zero, OTree.mergeCostList, OTree.weightList, Nat.zero_add] at hcost_L
        have h_old_flat : OTree.mergeCostList (p1 ++ p2 ++ [OTree.node cs] ++ post) +
            OTree.weightList (p1 ++ p2 ++ [OTree.node cs] ++ post) =
            OTree.mergeCostList mSuf + (OTree.mergeCostList fsR + OTree.weightList fsR) := by
          rw [hrEq]
          simp only [p1, p2, post, List.nil_append, OTree.mergeCostList_append, OTree.weightList_append,
            OTree.mergeCostList, OTree.weightList]
          omega
        have h_old_M : OTree.mergeCostList fsM = OTree.mergeCostList mPre + OTree.mergeCostList mSuf := by
          rw [hmEq, OTree.mergeCostList_append, OTree.mergeCostList_append]
          simp [OTree.mergeCostList, OTree.mergeCost]
        simp only [boundedForestCost, newM, OTree.mergeCostList_append]
        omega
      · -- Depth drops by 1!
        let idxSeg := p - a - (OTree.leavesList fsL).length - (OTree.leavesList mPre).length
        have hmEq_len : (OTree.leavesList fsM).length = (OTree.leavesList mPre).length + 1 + (OTree.leavesList mSuf).length := by
          rw [hmEq]; simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.length_append]; omega
        have hidxSeg_lt : idxSeg < (OTree.leavesList newFlat).length := by
          have : (OTree.leavesList newFlat).length = 1 + (OTree.leavesList mSuf).length + (OTree.leavesList fsR).length := by
            rw [hrEq]; simp [newFlat, p1, p2, post, OTree.leavesList_append, OTree.leavesList, OTree.leaves, hSuf_lv, List.length_append]
            omega
          omega
        have hdep_new_eq : forestDepthAt fsL newM newR (p - a) =
            forestDepthAt [] newMidSuf newR idxSeg := by
          unfold forestDepthAt
          simp only [hInL, ↓reduceIte, OTree.leavesList, List.length_nil, Nat.not_lt_zero, Nat.sub_zero,
            Nat.zero_add, newM, OTree.leavesList_append, List.length_append]
          by_cases h1 : idxSeg < (OTree.leavesList newMidSuf).length
          · have h1' : p - a < (OTree.leavesList fsL).length + ((OTree.leavesList mPre).length + (OTree.leavesList newMidSuf).length) := by omega
            simp only [h1, h1', ↓reduceIte]
            rw [leafDepthList_append]
            have hge : ¬(p - a - (OTree.leavesList fsL).length < (OTree.leavesList mPre).length) := by omega
            simp [hge, idxSeg]
          · have h1' : ¬(p - a < (OTree.leavesList fsL).length + ((OTree.leavesList mPre).length + (OTree.leavesList newMidSuf).length)) := by omega
            simp only [h1, h1', ↓reduceIte]
            rw [show p - a - (OTree.leavesList fsL).length - ((OTree.leavesList mPre).length + (OTree.leavesList newMidSuf).length) =
                idxSeg - (OTree.leavesList newMidSuf).length by omega]
        rw [hdep_new_eq]
        have hdep_asm := assembled_forest_depthAt k (by omega) 0 (mSuf.length + 1) r newFlat hnewFlat_len idxSeg hidxSeg_lt
        simp only [List.take_zero] at hdep_asm
        rw [hdep_asm]
        have hdep_nf : leafDepthList newFlat idxSeg = leafDepthList cs (idxR - (OTree.leavesList rPre).length) := by
          simp only [newFlat, p1, p2, List.nil_append, List.append_assoc]
          rw [leafDepthList_append, leafDepthList_append, leafDepthList_append]
          have h1 : ¬(idxSeg < 1) := by omega
          have h2 : ¬(idxSeg - 1 < (OTree.leavesList mSuf).length) := by omega
          have h3 : ¬(idxSeg - 1 - (OTree.leavesList mSuf).length < (OTree.leavesList rPre).length) := by omega
          simp only [OTree.leavesList, OTree.leaves, List.append_nil, List.length_cons, List.length_nil, hSuf_lv, h1, h2, h3, ↓reduceIte]
          rw [leafDepthList_append]
          have h4 : idxSeg - 1 - (OTree.leavesList mSuf).length - (OTree.leavesList rPre).length =
              idxR - (OTree.leavesList rPre).length := by omega
          rw [h4]
          have h5 : idxR - (OTree.leavesList rPre).length < (OTree.leavesList cs).length := by
            simp only [OTree.leaves] at hr_hi; omega
          simp [h5]
        rw [hdep_nf]
        unfold forestDepthAt
        simp only [hInL, hInM, ↓reduceIte, show p - a - (OTree.leavesList fsL).length - (OTree.leavesList fsM).length = idxR by rfl, hr_dep, leafDepthTree]
        omega

/-- **Theorem 12 (Cartesian DP Recurrence Completeness, Arbitrary `k ≥ 2`)**:
    For any interval `[a, b)`, maximum-weight pivot `p ∈ [a, b)`, and ANY valid `(l, m, r)`
    bounded forest `(fsL, fsM, fsR)` on `[a, b)`, there exists a feasible Section 3.3
    transition `(a)–(e)` of cost `c ≤ boundedForestCost fsL fsM fsR`! -/
theorem cartesian_dp_complete (w : Nat → Nat) (k a b p l m r : Nat)
    (hk : k ≥ 2) (hap : a ≤ p) (hpb : p < b)
    (hmax : ∀ x, a ≤ x → x < b → w x ≤ w p) :
    ∀ (d : Nat) (fsL fsM fsR : List OTree),
      forestDepthAt fsL fsM fsR (p - a) = d →
      ValidForest w k a b l m r fsL fsM fsR →
      ∃ c, dpTransitionCost w k a b p l m r c ∧ c ≤ boundedForestCost fsL fsM fsR := by
  intro d
  refine Nat.strongRecOn (motive := fun d => ∀ fsL fsM fsR,
      forestDepthAt fsL fsM fsR (p - a) = d →
      ValidForest w k a b l m r fsL fsM fsR →
      ∃ c, dpTransitionCost w k a b p l m r c ∧ c ≤ boundedForestCost fsL fsM fsR) d (fun d ih => by
    intro fsL fsM fsR hd hv
    by_cases hall : AllNodes fsM
    · -- Case 1: No depth-0 single leaf in `fsM` -> hits transition `(a)`!
      obtain ⟨hLf, hMf, hRf, hLl, hMl, hRl, hlv⟩ := hv
      obtain ⟨hM_len, hM_full, hM_lv, hM_w, hM_mc⟩ := flattenNodes_props fsM hMf hall
      let fsM' := fsL ++ flattenNodes fsM ++ fsR
      have hv' : ValidForest w k a b 0 (k * m + l + r) 0 [] fsM' [] := by
        refine ⟨trivial, ?_, trivial, rfl, ?_, rfl, ?_⟩
        · rw [OTree.isFullKList_append, OTree.isFullKList_append]
          exact ⟨⟨hLf, hM_full⟩, hRf⟩
        · simp [fsM', hLl, hM_len, hMl, hRl, Nat.mul_comm]; omega
        · simp only [boundedForestLeaves, fsM', OTree.leavesList_append, OTree.leavesList, List.nil_append, List.append_nil, hM_lv]
          exact hlv
      have hle' := optForest_le hv'
      have hW_eq : rangeSum w a (b - a) =
          OTree.weightList fsL + OTree.weightList (flattenNodes fsM) + OTree.weightList fsR := by
        rw [← listSum_slice, ← hlv]
        simp only [boundedForestLeaves, listSum_append, ← OTree.weightList_eq_sum_leaves, hM_w]
      have hcost_eq : boundedForestCost fsL fsM fsR = rangeSum w a (b - a) + boundedForestCost [] fsM' [] := by
        simp only [boundedForestCost, fsM', OTree.mergeCostList_append, OTree.mergeCostList, OTree.weightList]
        omega
      refine ⟨rangeSum w a (b - a) + optForest w k a b 0 (k * m + l + r) 0,
        Or.inl ⟨⟨[], fsM', [], hv'⟩, rfl⟩, by omega⟩
    · -- Case 2: `fsM` contains a single leaf; check if `d ≥ 2` -> apply rearrangement IH!
      by_cases hd2 : 2 ≤ d
      · obtain ⟨fsL', fsM', fsR', hv', hc', hd'⟩ :=
          decrease_pivot_depth_step w k a b p l m r hk hap hpb hmax fsL fsM fsR hv hall (by omega)
        obtain ⟨c, htr, hcle⟩ := ih (forestDepthAt fsL' fsM' fsR' (p - a)) (by omega) fsL' fsM' fsR' rfl hv'
        exact ⟨c, htr, Nat.le_trans hcle hc'⟩
      · -- Case 3: `d ≤ 1` -> pivot `p` is at depth 0 or 1, directly hitting `(b)`, `(c)`, `(d)`, or `(e)`!
        obtain ⟨hLf, hMf, hRf, hLl, hMl, hRl, hlv⟩ := hv
        have hpos_lt : p - a < (boundedForestLeaves fsL fsM fsR).length := by
          rw [hlv, slice_length]; omega
        unfold boundedForestLeaves at hpos_lt hlv
        by_cases hInL : p - a < (OTree.leavesList fsL).length
        · -- Hits transition `(d)`!
          obtain ⟨lPre, u, lSuf, hlEq, hl_lo, hl_hi, hl_dep⟩ := split_at_leaf_idx fsL (p - a) hInL
          have hu_dep0 : leafDepthTree u (p - a - (OTree.leavesList lPre).length) = 0 := by
            unfold forestDepthAt at hd; simp only [hInL, ↓reduceIte] at hd; omega
          obtain ⟨ax, hu_eq⟩ := tree_eq_leaf_of_depth_zero hu_dep0
          subst hu_eq
          have hax_eq : ax = w p := by
            have hlv_all : OTree.leavesList (lPre ++ [OTree.leaf ax] ++ (lSuf ++ fsM ++ fsR)) = slice w a (b - a) := by
              rw [← hlv, hlEq]; simp [OTree.leavesList_append, OTree.leavesList, List.append_assoc]
            have hmem := mem_tree_leaves_of_slice w a (b - a) (p - a) lPre (lSuf ++ fsM ++ fsR) (OTree.leaf ax) hlv_all hl_lo hl_hi
            simp [OTree.leaves, show a + (p - a) = p by omega] at hmem
            exact hmem.symm
          subst hax_eq
          have hpre_len : (OTree.leavesList lPre).length = p - a := by
            simp [OTree.leaves] at hl_hi; omega
          have hslice_sp := slice_split_from_concat w hap hpb
            (OTree.leavesList lPre) (OTree.leavesList lSuf ++ OTree.leavesList fsM ++ OTree.leavesList fsR)
            hpre_len (by rw [← hlv, hlEq]; simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_assoc])
          have hLf_sp : OTree.IsFullKList k lPre ∧ OTree.IsFullKList k lSuf := by
            rw [hlEq, OTree.isFullKList_append, OTree.isFullKList_append] at hLf
            exact ⟨hLf.1.1, hLf.2⟩
          have hl_sum : lPre.length + 1 + lSuf.length = l := by rw [← hLl, hlEq]; simp; omega
          have hvA : ValidForest w k a p lPre.length 0 0 lPre [] [] :=
            ⟨hLf_sp.1, trivial, trivial, rfl, rfl, rfl, by simp [boundedForestLeaves, OTree.leavesList, hslice_sp.1]⟩
          have hvB : ValidForest w k (p + 1) b (l - 1 - lPre.length) m r lSuf fsM fsR :=
            ⟨hLf_sp.2, hMf, hRf, by omega, hMl, hRl, hslice_sp.2⟩
          have hleA := optForest_le hvA
          have hleB := optForest_le hvB
          have hcost_sp : boundedForestCost fsL fsM fsR =
              boundedForestCost lPre [] [] + w p + boundedForestCost lSuf fsM fsR := by
            rw [hlEq]
            simp only [boundedForestCost, OTree.mergeCostList_append, OTree.weightList_append,
              OTree.mergeCostList, OTree.weightList, OTree.mergeCost, OTree.weight]
            omega
          refine ⟨optForest w k a p lPre.length 0 0 + w p + optForest w k (p + 1) b (l - 1 - lPre.length) m r,
            Or.inr (Or.inr (Or.inr (Or.inl ⟨lPre.length, by omega, ⟨lPre, [], [], hvA⟩, ⟨lSuf, fsM, fsR, hvB⟩, rfl⟩))),
            by omega⟩
        · by_cases hInM : p - a < (OTree.leavesList fsL).length + (OTree.leavesList fsM).length
          · -- Inside `fsM`: depth 0 -> `(b)`, depth 1 -> `(c)`!
            let idxM := p - a - (OTree.leavesList fsL).length
            obtain ⟨mPre, u, mSuf, hmEq, hm_lo, hm_hi, hm_dep⟩ := split_at_leaf_idx fsM idxM (by omega)
            have hMf_sp : OTree.IsFullKList k mPre ∧ u.IsFullK k ∧ OTree.IsFullKList k mSuf := by
              rw [hmEq, OTree.isFullKList_append, OTree.isFullKList_append] at hMf
              exact ⟨hMf.1.1, hMf.1.2.1, hMf.2⟩
            have hm_sum : mPre.length + 1 + mSuf.length = m := by rw [← hMl, hmEq]; simp; omega
            cases u with
            | leaf ax =>
              -- Hits transition `(b)`!
              have hax_eq : ax = w p := by
                have hlv_all : OTree.leavesList ((fsL ++ mPre) ++ [OTree.leaf ax] ++ (mSuf ++ fsR)) = slice w a (b - a) := by
                  rw [← hlv, hmEq]; simp [OTree.leavesList_append, OTree.leavesList, List.append_assoc]
                have hmem := mem_tree_leaves_of_slice w a (b - a) (p - a) (fsL ++ mPre) (mSuf ++ fsR) (OTree.leaf ax) hlv_all
                  (by simp [OTree.leavesList_append]; omega) (by simp [OTree.leavesList_append]; omega)
                simp [OTree.leaves, show a + (p - a) = p by omega] at hmem
                exact hmem.symm
              subst hax_eq
              have hpre_len : (OTree.leavesList fsL ++ OTree.leavesList mPre).length = p - a := by
                simp [OTree.leaves] at hm_hi; simp [List.length_append]; omega
              have hslice_sp := slice_split_from_concat w hap hpb
                (OTree.leavesList fsL ++ OTree.leavesList mPre) (OTree.leavesList mSuf ++ OTree.leavesList fsR)
                hpre_len (by rw [← hlv, hmEq]; simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_assoc])
              have hvA : ValidForest w k a p l mPre.length 0 fsL mPre [] :=
                ⟨hLf, hMf_sp.1, trivial, hLl, rfl, rfl, by simp [boundedForestLeaves, OTree.leavesList, hslice_sp.1]⟩
              have hvB : ValidForest w k (p + 1) b 0 mSuf.length r [] mSuf fsR :=
                ⟨trivial, hMf_sp.2.2, hRf, rfl, rfl, hRl, by simp [boundedForestLeaves, OTree.leavesList, hslice_sp.2]⟩
              have hleA := optForest_le hvA
              have hleB := optForest_le hvB
              have hcost_sp : boundedForestCost fsL fsM fsR =
                  boundedForestCost fsL mPre [] + boundedForestCost [] mSuf fsR := by
                rw [hmEq]
                simp only [boundedForestCost, OTree.mergeCostList_append, OTree.mergeCostList, OTree.weightList, OTree.mergeCost]
                omega
              refine ⟨optForest w k a p l mPre.length 0 + optForest w k (p + 1) b 0 mSuf.length r,
                Or.inr (Or.inl ⟨by omega, mPre.length, mSuf.length, by omega, ⟨fsL, mPre, [], hvA⟩, ⟨[], mSuf, fsR, hvB⟩, rfl⟩),
                by omega⟩
            | node midCs =>
              -- Hits transition `(c)`!
              obtain ⟨hmid_len, hmid_full⟩ := hMf_sp.2.1
              let idxMid := idxM - (OTree.leavesList mPre).length
              obtain ⟨cPre, child, cSuf, hcEq, hc_lo, hc_hi, hc_dep⟩ :=
                split_at_leaf_idx midCs idxMid (by simp [OTree.leaves] at hm_hi; omega)
              have hchild_dep0 : leafDepthTree child (idxMid - (OTree.leavesList cPre).length) = 0 := by
                unfold forestDepthAt at hd
                simp only [hInL, hInM, ↓reduceIte] at hd
                change leafDepthList fsM idxM = d at hd
                rw [hm_dep, leafDepthTree] at hd
                change 1 + leafDepthList midCs idxMid = d at hd
                rw [hc_dep] at hd
                omega
              obtain ⟨ax, hchild_eq⟩ := tree_eq_leaf_of_depth_zero hchild_dep0
              subst hchild_eq
              have hax_eq : ax = w p := by
                have hlv_all : OTree.leavesList ((fsL ++ mPre ++ cPre) ++ [OTree.leaf ax] ++ (cSuf ++ mSuf ++ fsR)) = slice w a (b - a) := by
                  rw [← hlv, hmEq, hcEq]; simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_assoc]
                have hmem := mem_tree_leaves_of_slice w a (b - a) (p - a) (fsL ++ mPre ++ cPre) (cSuf ++ mSuf ++ fsR) (OTree.leaf ax) hlv_all
                  (by simp [OTree.leavesList_append]; omega) (by simp [OTree.leavesList_append]; omega)
                simp [OTree.leaves, show a + (p - a) = p by omega] at hmem
                exact hmem.symm
              subst hax_eq
              have hpre_len : (OTree.leavesList fsL ++ OTree.leavesList mPre ++ OTree.leavesList cPre).length = p - a := by
                simp [OTree.leaves] at hc_hi; simp [List.length_append]; omega
              have hslice_sp := slice_split_from_concat w hap hpb
                (OTree.leavesList fsL ++ OTree.leavesList mPre ++ OTree.leavesList cPre)
                (OTree.leavesList cSuf ++ OTree.leavesList mSuf ++ OTree.leavesList fsR)
                hpre_len (by rw [← hlv, hmEq, hcEq]; simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_assoc])
              have hc_full : OTree.IsFullKList k cPre ∧ OTree.IsFullKList k cSuf := by
                rw [hcEq, OTree.isFullKList_append, OTree.isFullKList_append] at hmid_full
                exact ⟨hmid_full.1.1, hmid_full.2⟩
              have hc_sum : cPre.length + cSuf.length = k - 1 := by
                have := congrArg List.length hcEq; simp at this; omega
              have hvA : ValidForest w k a p l mPre.length cPre.length fsL mPre cPre :=
                ⟨hLf, hMf_sp.1, hc_full.1, hLl, rfl, rfl, hslice_sp.1⟩
              have hvB : ValidForest w k (p + 1) b cSuf.length mSuf.length r cSuf mSuf fsR :=
                ⟨hc_full.2, hMf_sp.2.2, hRf, rfl, rfl, hRl, hslice_sp.2⟩
              have hleA := optForest_le hvA
              have hleB := optForest_le hvB
              have hcost_sp : boundedForestCost fsL fsM fsR =
                  boundedForestCost fsL mPre cPre + w p + boundedForestCost cSuf mSuf fsR := by
                rw [hmEq, hcEq]
                simp only [boundedForestCost, OTree.mergeCostList_append, OTree.weightList_append,
                  OTree.mergeCostList, OTree.weightList, OTree.mergeCost, OTree.weight]
                omega
              refine ⟨optForest w k a p l mPre.length cPre.length + w p + optForest w k (p + 1) b cSuf.length mSuf.length r,
                Or.inr (Or.inr (Or.inl ⟨by omega, mPre.length, mSuf.length, cPre.length, cSuf.length,
                  by omega, hc_sum, ⟨fsL, mPre, cPre, hvA⟩, ⟨cSuf, mSuf, fsR, hvB⟩, rfl⟩)),
                by omega⟩
          · -- Hits transition `(e)`!
            let idxR := p - a - (OTree.leavesList fsL).length - (OTree.leavesList fsM).length
            have hidxR_lt : idxR < (OTree.leavesList fsR).length := by
              simp [List.length_append] at hpos_lt; omega
            obtain ⟨rPre, u, rSuf, hrEq, hr_lo, hr_hi, hr_dep⟩ := split_at_leaf_idx fsR idxR hidxR_lt
            have hu_dep0 : leafDepthTree u (idxR - (OTree.leavesList rPre).length) = 0 := by
              unfold forestDepthAt at hd; simp only [hInL, hInM, ↓reduceIte] at hd
              change 1 + leafDepthList fsR idxR = d at hd
              rw [hr_dep] at hd
              omega
            obtain ⟨ax, hu_eq⟩ := tree_eq_leaf_of_depth_zero hu_dep0
            subst hu_eq
            have hax_eq : ax = w p := by
              have hlv_all : OTree.leavesList ((fsL ++ fsM ++ rPre) ++ [OTree.leaf ax] ++ rSuf) = slice w a (b - a) := by
                rw [← hlv, hrEq]; simp [OTree.leavesList_append, OTree.leavesList, List.append_assoc]
              have hmem := mem_tree_leaves_of_slice w a (b - a) (p - a) (fsL ++ fsM ++ rPre) rSuf (OTree.leaf ax) hlv_all
                (by simp [OTree.leavesList_append]; omega) (by simp [OTree.leavesList_append]; omega)
              simp [OTree.leaves, show a + (p - a) = p by omega] at hmem
              exact hmem.symm
            subst hax_eq
            have hpre_len : (OTree.leavesList fsL ++ OTree.leavesList fsM ++ OTree.leavesList rPre).length = p - a := by
              simp [OTree.leaves] at hr_hi; simp [List.length_append]; omega
            have hslice_sp := slice_split_from_concat w hap hpb
              (OTree.leavesList fsL ++ OTree.leavesList fsM ++ OTree.leavesList rPre) (OTree.leavesList rSuf)
              hpre_len (by rw [← hlv, hrEq]; simp [OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_assoc])
            have hRf_sp : OTree.IsFullKList k rPre ∧ OTree.IsFullKList k rSuf := by
              rw [hrEq, OTree.isFullKList_append, OTree.isFullKList_append] at hRf
              exact ⟨hRf.1.1, hRf.2⟩
            have hr_sum : rPre.length + 1 + rSuf.length = r := by rw [← hRl, hrEq]; simp; omega
            have hvA : ValidForest w k a p l m rPre.length fsL fsM rPre :=
              ⟨hLf, hMf, hRf_sp.1, hLl, hMl, rfl, hslice_sp.1⟩
            have hvB : ValidForest w k (p + 1) b 0 0 (r - 1 - rPre.length) [] [] rSuf :=
              ⟨trivial, trivial, hRf_sp.2, rfl, rfl, by omega, by simp [boundedForestLeaves, OTree.leavesList, hslice_sp.2]⟩
            have hleA := optForest_le hvA
            have hleB := optForest_le hvB
            have hcost_sp : boundedForestCost fsL fsM fsR =
                boundedForestCost fsL fsM rPre + w p + boundedForestCost [] [] rSuf := by
              rw [hrEq]
              simp only [boundedForestCost, OTree.mergeCostList_append, OTree.weightList_append,
                OTree.mergeCostList, OTree.weightList, OTree.mergeCost, OTree.weight]
              omega
            refine ⟨optForest w k a p l m rPre.length + w p + optForest w k (p + 1) b 0 0 (r - 1 - rPre.length),
              Or.inr (Or.inr (Or.inr (Or.inr ⟨rPre.length, by omega, ⟨fsL, fsM, rPre, hvA⟩, ⟨[], [], rSuf, hvB⟩, rfl⟩))),
              by omega⟩)

/-- **Theorem 13 (Exact Cartesian-Tree Recurrence Equality, Arbitrary `k ≥ 2`)**:
    For every feasible `(l, m, r)` on `[a, b)` with max-weight pivot `p`, `optForest w k a b l m r`
    is BOTH a lower bound on all feasible `(a)–(e)` transitions AND attained by at least one! -/
theorem cartesian_dp_exact (w : Nat → Nat) (k a b p l m r : Nat)
    (hk : k ≥ 2) (hap : a ≤ p) (hpb : p < b)
    (hmax : ∀ x, a ≤ x → x < b → w x ≤ w p)
    (hf : HasForest w k a b l m r) :
    (∀ c, dpTransitionCost w k a b p l m r c → optForest w k a b l m r ≤ c) ∧
    (∃ c, dpTransitionCost w k a b p l m r c ∧ c = optForest w k a b l m r) := by
  constructor
  · intro c htr
    exact (cartesian_dp_sound w k a b p l m r c hk hap hpb htr).2
  · obtain ⟨fsL, fsM, fsR, hv, hcost⟩ := optForest_attained hf
    obtain ⟨c, htr, hcle⟩ := cartesian_dp_complete w k a b p l m r hk hap hpb hmax
      (forestDepthAt fsL fsM fsR (p - a)) fsL fsM fsR rfl hv
    have hge := (cartesian_dp_sound w k a b p l m r c hk hap hpb htr).2
    exact ⟨c, htr, by omega⟩

/-! ## Section 4: Heavy-Chain Affine Block-Shortcut Soundness -/

/-- Exact headroom-aware inductive affine heavy-chain block-transition certificate from `[a, b)`
    down to descendant heavy-chain bottom `[a0, b0)`:
    every light-child shift shifts offset by `- Q * d` and every in-place expansion multiplies `Q` by `k`
    and shifts offset by `+ Q * (l + r)`. -/
inductive BlockShortcutSafe (w : Nat → Nat) (k a0 b0 : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Int → Nat → Nat → Prop where
  | refl (l r m : Nat) :
      BlockShortcutSafe w k a0 b0 a0 b0 l r l r 1 0 0 m
  | stepChild (a b a1 b1 l r l' r' u_l u_r Q cost stepCost d m : Nat) (off : Int)
      (hmd : d ≤ m)
      (hstep : HasForest w k a1 b1 l' (m - d) r' →
        HasForest w k a b l m r ∧ optForest w k a b l m r ≤ stepCost + optForest w k a1 b1 l' (m - d) r')
      (hnext : BlockShortcutSafe w k a0 b0 a1 b1 l' r' u_l u_r Q off cost (m - d)) :
      BlockShortcutSafe w k a0 b0 a b l r u_l u_r Q (off - ((Q * d : Nat) : Int)) (stepCost + cost) m
  | expand (a b l r u_l u_r Q cost m : Nat) (off : Int)
      (hk : k ≥ 2) (hab : a < b)
      (hnext : BlockShortcutSafe w k a0 b0 a b 0 0 u_l u_r Q off cost (k * m + l + r)) :
      BlockShortcutSafe w k a0 b0 a b l r u_l u_r (k * Q) (off + ((Q * (l + r) : Nat) : Int))
        (rangeSum w a (b - a) + cost) m

/-- Exact heavy-chain affine block-shortcut soundness. -/
theorem block_shortcut_safe_sound {w : Nat → Nat} {k a0 b0 a b l r u_l u_r Q cost m : Nat} {off : Int}
    (hpath : BlockShortcutSafe w k a0 b0 a b l r u_l u_r Q off cost m) :
    ∀ m' : Nat, ((Q * m : Nat) : Int) + off = (m' : Int) →
      HasForest w k a0 b0 u_l m' u_r →
      HasForest w k a b l m r ∧ optForest w k a b l m r ≤ cost + optForest w k a0 b0 u_l m' u_r := by
  induction hpath with
  | refl l r m =>
    intro m' heq hf
    have hm' : m = m' := by omega
    subst hm'
    exact ⟨hf, by omega⟩
  | stepChild a b a1 b1 l r l' r' u_l u_r Q cost stepCost d m off hmd hstep hnext ih =>
    intro m' heq hf
    have heq' : ((Q * (m - d) : Nat) : Int) + off = (m' : Int) := by
      have hmul : Q * (m - d) + Q * d = Q * m := by
        rw [← Nat.mul_add, show m - d + d = m by omega]
      omega
    obtain ⟨hf1, hle1⟩ := ih m' heq' hf
    obtain ⟨hf0, hle0⟩ := hstep hf1
    exact ⟨hf0, by omega⟩
  | expand a b l r u_l u_r Q cost m off hk hab hnext ih =>
    intro m' heq hf
    have heq' : ((Q * (k * m + l + r) : Nat) : Int) + off = (m' : Int) := by
      have hmul : Q * (k * m + l + r) = (k * Q) * m + Q * (l + r) := by
        rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have h1 : Q * (k * m) = k * Q * m := by rw [← Nat.mul_assoc, Nat.mul_comm Q k]
        omega
      omega
    obtain ⟨hf1, hle1⟩ := ih m' heq' hf
    have htr : dpTransitionCost w k a b a l m r (rangeSum w a (b - a) + optForest w k a b 0 (k * m + l + r) 0) :=
      Or.inl ⟨hf1, rfl⟩
    obtain ⟨hf0, hle0⟩ := cartesian_dp_sound w k a b a l m r _ hk (Nat.le_refl a) hab htr
    exact ⟨hf0, by omega⟩

end KaryAlphabetic
