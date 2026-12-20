import KaryAlphabetic.Basic

/-!
# Depth 0–1 Local Rearrangement Lemma (Section 3.2, Arbitrary k ≥ 2)

Proves the key structural lemma enabling max-leaf Cartesian tree divide-and-conquer
for arbitrary strict full `k`-ary trees (`k ≥ 2`):

If a bounded-depth forest has a depth-0 single leaf `x` (weight `ax`) and a depth-1
non-leaf subtree `U = node cs` (`cs.length = k`), then flattening the depth-0 internal
nodes, replacing `U` by its `k` children `cs`, inserting `leaf ax` in exact left-to-right
order, and regrouping the middle into `k`-tuples:
  1. Preserves strict full `k`-arity (`IsFullKList k`);
  2. Preserves the exact ordered leaf sequence (`newLeaves = oldLeaves`);
  3. Preserves exact boundary counts `l, r` and depth-0 root count;
  4. Satisfies the exact cost identity `newCost + U.weight = oldCost + ax`.
Hence whenever `ax ≤ U.weight` (in particular whenever `U` contains the maximum-weight
leaf of the interval), `newCost ≤ oldCost`.
-/

namespace KaryAlphabetic

/-- Group a flat list of trees into strict full `k`-ary internal nodes of size `k`. -/
def groupByK (k : Nat) (hk : k > 0) : List OTree → List OTree
  | [] => []
  | xs =>
    if _h : xs.length ≥ k then
      let chunk := xs.take k
      let rest := xs.drop k
      have _hdec : rest.length < xs.length := by
        simp [rest, List.length_drop]
        omega
      OTree.node chunk :: groupByK k hk rest
    else
      []
termination_by xs => xs.length

theorem groupByK_step (k : Nat) (hk : k > 0) (xs : List OTree) (hge : xs.length ≥ k) :
    groupByK k hk xs = OTree.node (xs.take k) :: groupByK k hk (xs.drop k) := by
  cases xs with
  | nil => simp at hge; omega
  | cons x xs' =>
    conv => lhs; unfold groupByK
    simp only [hge, ↓reduceDIte]

theorem groupByK_length (k : Nat) (hk : k > 0) (m : Nat) (xs : List OTree)
    (hlen : xs.length = m * k) :
    (groupByK k hk xs).length = m := by
  induction m generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    simp [groupByK]
  | succ m ih =>
    have hge : xs.length ≥ k := by rw [hlen, Nat.succ_mul]; omega
    rw [groupByK_step k hk xs hge, List.length_cons]
    have hrest : (xs.drop k).length = m * k := by
      rw [List.length_drop, hlen, Nat.succ_mul]; omega
    rw [ih _ hrest]

theorem groupByK_isFullK (k : Nat) (hk : k > 0) (m : Nat) (xs : List OTree)
    (hlen : xs.length = m * k) (hfull : OTree.IsFullKList k xs) :
    OTree.IsFullKList k (groupByK k hk xs) := by
  induction m generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    simp [groupByK, OTree.IsFullKList]
  | succ m ih =>
    have hge : xs.length ≥ k := by rw [hlen, Nat.succ_mul]; omega
    rw [groupByK_step k hk xs hge]
    simp only [OTree.IsFullKList, OTree.IsFullK]
    have hrest : (xs.drop k).length = m * k := by
      rw [List.length_drop, hlen, Nat.succ_mul]; omega
    refine ⟨⟨?_, OTree.isFullKList_take k _ hfull⟩, ih _ hrest (OTree.isFullKList_drop k _ hfull)⟩
    rw [List.length_take]; omega

theorem groupByK_leaves (k : Nat) (hk : k > 0) (m : Nat) (xs : List OTree)
    (hlen : xs.length = m * k) :
    OTree.leavesList (groupByK k hk xs) = OTree.leavesList xs := by
  induction m generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    simp [groupByK, OTree.leavesList]
  | succ m ih =>
    have hge : xs.length ≥ k := by rw [hlen, Nat.succ_mul]; omega
    rw [groupByK_step k hk xs hge]
    simp only [OTree.leavesList, OTree.leaves]
    have hrest : (xs.drop k).length = m * k := by
      rw [List.length_drop, hlen, Nat.succ_mul]; omega
    rw [ih _ hrest, ← OTree.leavesList_append, List.take_append_drop]

theorem groupByK_weight (k : Nat) (hk : k > 0) (m : Nat) (xs : List OTree)
    (hlen : xs.length = m * k) :
    OTree.weightList (groupByK k hk xs) = OTree.weightList xs := by
  induction m generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    simp [groupByK, OTree.weightList]
  | succ m ih =>
    have hge : xs.length ≥ k := by rw [hlen, Nat.succ_mul]; omega
    rw [groupByK_step k hk xs hge]
    simp only [OTree.weightList, OTree.weight]
    have hrest : (xs.drop k).length = m * k := by
      rw [List.length_drop, hlen, Nat.succ_mul]; omega
    rw [ih _ hrest, ← OTree.weightList_append, List.take_append_drop]

theorem groupByK_mergeCost (k : Nat) (hk : k > 0) (m : Nat) (xs : List OTree)
    (hlen : xs.length = m * k) :
    OTree.mergeCostList (groupByK k hk xs) = OTree.mergeCostList xs + OTree.weightList xs := by
  induction m generalizing xs with
  | zero =>
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst hnil
    simp [groupByK, OTree.mergeCostList, OTree.weightList]
  | succ m ih =>
    have hge : xs.length ≥ k := by rw [hlen, Nat.succ_mul]; omega
    rw [groupByK_step k hk xs hge]
    simp only [OTree.mergeCostList, OTree.mergeCost]
    have hrest : (xs.drop k).length = m * k := by
      rw [List.length_drop, hlen, Nat.succ_mul]; omega
    rw [ih _ hrest]
    have h1 := OTree.mergeCostList_append (xs.take k) (xs.drop k)
    have h2 := OTree.weightList_append (xs.take k) (xs.drop k)
    rw [List.take_append_drop] at h1 h2
    omega

/-- Cost of a bounded-depth forest `(left1, mid0, right1)` where `left1` and `right1`
    are rooted at initial depth 1 and `mid0` is rooted at initial depth 0. -/
def boundedForestCost (left1 mid0 right1 : List OTree) : Nat :=
  (OTree.mergeCostList left1 + OTree.weightList left1)
    + OTree.mergeCostList mid0
    + (OTree.mergeCostList right1 + OTree.weightList right1)

/-- Ordered leaves of a bounded-depth forest `(left1, mid0, right1)`. -/
def boundedForestLeaves (left1 mid0 right1 : List OTree) : List Nat :=
  OTree.leavesList left1 ++ OTree.leavesList mid0 ++ OTree.leavesList right1

theorem assembled_forest_cost (k : Nat) (hk : k > 0) (l m r : Nat) (xs : List OTree)
    (hlen : xs.length = l + m * k + r) :
    let left1 := xs.take l
    let mid1 := (xs.drop l).take (m * k)
    let right1 := xs.drop (l + m * k)
    boundedForestCost left1 (groupByK k hk mid1) right1
      = OTree.mergeCostList xs + OTree.weightList xs := by
  intro left1 mid1 right1
  have hmid_len : mid1.length = m * k := by
    simp only [mid1, List.length_take, List.length_drop, hlen]
    omega
  have hsplit : left1 ++ mid1 ++ right1 = xs := by
    have h1 : xs.drop l = mid1 ++ (xs.drop l).drop (m * k) := (List.take_append_drop (m * k) (xs.drop l)).symm
    have h2 : (xs.drop l).drop (m * k) = right1 := by
      simp only [right1, List.drop_drop]
    calc left1 ++ mid1 ++ right1
        = left1 ++ (mid1 ++ right1) := List.append_assoc _ _ _
      _ = xs.take l ++ xs.drop l := by rw [← h2, ← h1]
      _ = xs := List.take_append_drop l xs
  simp only [boundedForestCost]
  rw [groupByK_mergeCost k hk m mid1 hmid_len]
  have hm := OTree.mergeCostList_append (left1 ++ mid1) right1
  have hm2 := OTree.mergeCostList_append left1 mid1
  have hw := OTree.weightList_append (left1 ++ mid1) right1
  have hw2 := OTree.weightList_append left1 mid1
  rw [hsplit] at hm hw
  omega

theorem assembled_forest_leaves (k : Nat) (hk : k > 0) (l m r : Nat) (xs : List OTree)
    (hlen : xs.length = l + m * k + r) :
    let left1 := xs.take l
    let mid1 := (xs.drop l).take (m * k)
    let right1 := xs.drop (l + m * k)
    boundedForestLeaves left1 (groupByK k hk mid1) right1 = OTree.leavesList xs := by
  intro left1 mid1 right1
  have hmid_len : mid1.length = m * k := by
    simp only [mid1, List.length_take, List.length_drop, hlen]
    omega
  have hsplit : left1 ++ mid1 ++ right1 = xs := by
    have h1 : xs.drop l = mid1 ++ (xs.drop l).drop (m * k) := (List.take_append_drop (m * k) (xs.drop l)).symm
    have h2 : (xs.drop l).drop (m * k) = right1 := by
      simp only [right1, List.drop_drop]
    calc left1 ++ mid1 ++ right1
        = left1 ++ (mid1 ++ right1) := List.append_assoc _ _ _
      _ = xs.take l ++ xs.drop l := by rw [← h2, ← h1]
      _ = xs := List.take_append_drop l xs
  simp only [boundedForestLeaves]
  rw [groupByK_leaves k hk m mid1 hmid_len]
  rw [← OTree.leavesList_append, ← OTree.leavesList_append, hsplit]

/-- **Theorem 2 (Section 3.2 Rearrangement Lemma — Left Case, all `k ≥ 2`)**.
    Proves strict full `k`-arity preservation, exact leaf-order preservation, exact slot-count
    conservation, and exact cost identity `newCost + U.weight = oldCost + ax`. -/
theorem rearrangement_lemma_left (k : Nat) (hk : k > 0)
    (l m r ax : Nat)
    (p1 p2 post cs : List OTree)
    (hfull : OTree.IsFullKList k (p1 ++ p2 ++ [OTree.node cs] ++ post))
    (hflat : (p1 ++ p2 ++ [OTree.node cs] ++ post).length = l + m * k + r) :
    let U := OTree.node cs
    let oldFlat := p1 ++ p2 ++ [U] ++ post
    let newFlat := p1 ++ [OTree.leaf ax] ++ p2 ++ cs ++ post
    let oldCost := OTree.mergeCostList oldFlat + OTree.weightList oldFlat
    let newLeft := newFlat.take l
    let newMid := (newFlat.drop l).take ((m + 1) * k)
    let newRight := newFlat.drop (l + (m + 1) * k)
    let newCost := boundedForestCost newLeft (groupByK k hk newMid) newRight
    newFlat.length = l + (m + 1) * k + r ∧
    OTree.IsFullKList k newLeft ∧
    OTree.IsFullKList k (groupByK k hk newMid) ∧
    OTree.IsFullKList k newRight ∧
    boundedForestLeaves newLeft (groupByK k hk newMid) newRight =
      OTree.leavesList p1 ++ [ax] ++ OTree.leavesList p2 ++ OTree.leavesList [U] ++ OTree.leavesList post ∧
    newCost + U.weight = oldCost + ax := by
  intro U oldFlat newFlat oldCost newLeft newMid newRight newCost
  have hfull1 := (OTree.isFullKList_append _ post).mp hfull
  have hfull2 := (OTree.isFullKList_append _ [U]).mp hfull1.1
  have hfull3 := (OTree.isFullKList_append p1 p2).mp hfull2.1
  have hU : U.IsFullK k := hfull2.2.1
  have hcs_len : cs.length = k := hU.1
  have hcs_full : OTree.IsFullKList k cs := hU.2
  have hnew_len : newFlat.length = l + (m + 1) * k + r := by
    simp only [newFlat, List.length_append, List.length_cons, List.length_nil, hcs_len]
    simp only [List.length_append, List.length_cons, List.length_nil] at hflat
    rw [Nat.succ_mul]
    omega
  have hnew_full : OTree.IsFullKList k newFlat := by
    simp only [newFlat, OTree.isFullKList_append, OTree.IsFullKList, OTree.IsFullK]
    exact ⟨⟨⟨⟨hfull3.1, ⟨trivial, trivial⟩⟩, hfull3.2⟩, hcs_full⟩, hfull1.2⟩
  have hmid_len : newMid.length = (m + 1) * k := by
    simp only [newMid, List.length_take, List.length_drop, hnew_len]
    omega
  refine ⟨hnew_len, OTree.isFullKList_take l _ hnew_full,
    groupByK_isFullK k hk (m + 1) newMid hmid_len (OTree.isFullKList_take _ _ (OTree.isFullKList_drop l _ hnew_full)),
    OTree.isFullKList_drop _ _ hnew_full, ?_, ?_⟩
  · rw [assembled_forest_leaves k hk l (m + 1) r newFlat hnew_len]
    simp only [newFlat, U, OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_nil,
      List.append_assoc]
  · rw [show newCost = OTree.mergeCostList newFlat + OTree.weightList newFlat from
        assembled_forest_cost k hk l (m + 1) r newFlat hnew_len]
    simp only [newFlat, oldCost, oldFlat, U,
      OTree.mergeCostList_append, OTree.weightList_append,
      OTree.mergeCostList, OTree.weightList, OTree.mergeCost, OTree.weight]
    omega

/-- Corollary: Whenever `U` contains a leaf `w_max` with `ax ≤ w_max`, rearrangement does not increase cost. -/
theorem rearrangement_nonincreasing (k : Nat) (hk : k > 0)
    (l m r ax w_max : Nat)
    (p1 p2 post cs : List OTree)
    (hfull : OTree.IsFullKList k (p1 ++ p2 ++ [OTree.node cs] ++ post))
    (hflat : (p1 ++ p2 ++ [OTree.node cs] ++ post).length = l + m * k + r)
    (hmem : w_max ∈ (OTree.node cs).leaves)
    (hmax : ax ≤ w_max) :
    let oldFlat := p1 ++ p2 ++ [OTree.node cs] ++ post
    let newFlat := p1 ++ [OTree.leaf ax] ++ p2 ++ cs ++ post
    boundedForestCost (newFlat.take l) (groupByK k hk ((newFlat.drop l).take ((m + 1) * k)))
        (newFlat.drop (l + (m + 1) * k))
      ≤ OTree.mergeCostList oldFlat + OTree.weightList oldFlat := by
  have hle : w_max ≤ (OTree.node cs).weight := OTree.leaf_le_weight hmem
  have hmain := rearrangement_lemma_left k hk l m r ax p1 p2 post cs hfull hflat
  have hcost := hmain.2.2.2.2.2
  omega

/-- Symmetric right case (`leaf ax` to the right of `U`). -/
theorem rearrangement_lemma_right (k : Nat) (hk : k > 0)
    (l m r ax : Nat)
    (pre q1 q2 cs : List OTree)
    (hfull : OTree.IsFullKList k (pre ++ [OTree.node cs] ++ q1 ++ q2))
    (hflat : (pre ++ [OTree.node cs] ++ q1 ++ q2).length = l + m * k + r) :
    let U := OTree.node cs
    let oldFlat := pre ++ [U] ++ q1 ++ q2
    let newFlat := pre ++ cs ++ q1 ++ [OTree.leaf ax] ++ q2
    let oldCost := OTree.mergeCostList oldFlat + OTree.weightList oldFlat
    let newLeft := newFlat.take l
    let newMid := (newFlat.drop l).take ((m + 1) * k)
    let newRight := newFlat.drop (l + (m + 1) * k)
    let newCost := boundedForestCost newLeft (groupByK k hk newMid) newRight
    newFlat.length = l + (m + 1) * k + r ∧
    OTree.IsFullKList k newLeft ∧
    OTree.IsFullKList k (groupByK k hk newMid) ∧
    OTree.IsFullKList k newRight ∧
    boundedForestLeaves newLeft (groupByK k hk newMid) newRight =
      OTree.leavesList pre ++ OTree.leavesList [U] ++ OTree.leavesList q1 ++ [ax] ++ OTree.leavesList q2 ∧
    newCost + U.weight = oldCost + ax := by
  intro U oldFlat newFlat oldCost newLeft newMid newRight newCost
  have hfull1 := (OTree.isFullKList_append _ q2).mp hfull
  have hfull2 := (OTree.isFullKList_append _ q1).mp hfull1.1
  have hfull3 := (OTree.isFullKList_append pre [U]).mp hfull2.1
  have hU : U.IsFullK k := hfull3.2.1
  have hcs_len : cs.length = k := hU.1
  have hcs_full : OTree.IsFullKList k cs := hU.2
  have hnew_len : newFlat.length = l + (m + 1) * k + r := by
    simp only [newFlat, List.length_append, List.length_cons, List.length_nil, hcs_len]
    simp only [List.length_append, List.length_cons, List.length_nil] at hflat
    rw [Nat.succ_mul]
    omega
  have hnew_full : OTree.IsFullKList k newFlat := by
    simp only [newFlat, OTree.isFullKList_append, OTree.IsFullKList, OTree.IsFullK]
    exact ⟨⟨⟨⟨hfull3.1, hcs_full⟩, hfull2.2⟩, ⟨trivial, trivial⟩⟩, hfull1.2⟩
  have hmid_len : newMid.length = (m + 1) * k := by
    simp only [newMid, List.length_take, List.length_drop, hnew_len]
    omega
  refine ⟨hnew_len, OTree.isFullKList_take l _ hnew_full,
    groupByK_isFullK k hk (m + 1) newMid hmid_len (OTree.isFullKList_take _ _ (OTree.isFullKList_drop l _ hnew_full)),
    OTree.isFullKList_drop _ _ hnew_full, ?_, ?_⟩
  · rw [assembled_forest_leaves k hk l (m + 1) r newFlat hnew_len]
    simp only [newFlat, U, OTree.leavesList_append, OTree.leavesList, OTree.leaves, List.append_nil,
      List.append_assoc]
  · rw [show newCost = OTree.mergeCostList newFlat + OTree.weightList newFlat from
        assembled_forest_cost k hk l (m + 1) r newFlat hnew_len]
    simp only [newFlat, oldCost, oldFlat, U,
      OTree.mergeCostList_append, OTree.weightList_append,
      OTree.mergeCostList, OTree.weightList, OTree.mergeCost, OTree.weight]
    omega

end KaryAlphabetic
