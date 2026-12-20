/-!
# Strict Full k-ary Optimal Alphabetic Trees — Core Definitions & Invariants

Formalizes ordered trees (`OTree`), strict full `k`-ary predicate (`IsFullK k`),
ordered leaf list, total weight, merge cost, weighted leaf-depth sum, and the
fundamental congruence invariant `leaves.length ≡ 1 (mod k - 1)`.
-/

namespace KaryAlphabetic

/-- An ordered rooted tree with nonnegative integer (`Nat`) leaf weights. -/
inductive OTree where
  | leaf (w : Nat) : OTree
  | node (cs : List OTree) : OTree

mutual
  /-- Predicate asserting every internal node has exact degree `k`. -/
  def OTree.IsFullK (k : Nat) : OTree → Prop
    | .leaf _ => True
    | .node cs => cs.length = k ∧ OTree.IsFullKList k cs

  def OTree.IsFullKList (k : Nat) : List OTree → Prop
    | [] => True
    | t :: ts => t.IsFullK k ∧ OTree.IsFullKList k ts
end

mutual
  /-- Ordered list of leaf weights (left-to-right). -/
  def OTree.leaves : OTree → List Nat
    | .leaf w => [w]
    | .node cs => OTree.leavesList cs

  def OTree.leavesList : List OTree → List Nat
    | [] => []
    | t :: ts => t.leaves ++ OTree.leavesList ts
end

mutual
  /-- Total weight of all leaves in a tree. -/
  def OTree.weight : OTree → Nat
    | .leaf w => w
    | .node cs => OTree.weightList cs

  def OTree.weightList : List OTree → Nat
    | [] => 0
    | t :: ts => t.weight + OTree.weightList ts
end

mutual
  /-- Internal merge cost: every internal node pays the sum of leaf weights in its subtree. -/
  def OTree.mergeCost : OTree → Nat
    | .leaf _ => 0
    | .node cs => OTree.weightList cs + OTree.mergeCostList cs

  def OTree.mergeCostList : List OTree → Nat
    | [] => 0
    | t :: ts => t.mergeCost + OTree.mergeCostList ts
end

mutual
  /-- Sum of `w_i * (d + depth_i)` over all leaves of a tree rooted at initial depth `d`. -/
  def OTree.weightedDepth : OTree → Nat → Nat
    | .leaf w, d => w * d
    | .node cs, d => OTree.weightedDepthList cs (d + 1)

  def OTree.weightedDepthList : List OTree → Nat → Nat
    | [], _ => 0
    | t :: ts, d => t.weightedDepth d + OTree.weightedDepthList ts d
end

/-- Sum of a list of natural numbers. -/
def listSum : List Nat → Nat
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem OTree.isFullKList_append {k : Nat} (xs ys : List OTree) :
    OTree.IsFullKList k (xs ++ ys) ↔ OTree.IsFullKList k xs ∧ OTree.IsFullKList k ys := by
  induction xs with
  | nil => simp [OTree.IsFullKList]
  | cons x xs ih =>
    simp only [List.cons_append, OTree.IsFullKList, ih, and_assoc]

theorem OTree.isFullKList_take {k : Nat} (n : Nat) (xs : List OTree)
    (h : OTree.IsFullKList k xs) : OTree.IsFullKList k (xs.take n) := by
  have heq := List.take_append_drop n xs
  rw [← heq] at h
  exact (OTree.isFullKList_append _ _).mp h |>.1

theorem OTree.isFullKList_drop {k : Nat} (n : Nat) (xs : List OTree)
    (h : OTree.IsFullKList k xs) : OTree.IsFullKList k (xs.drop n) := by
  have heq := List.take_append_drop n xs
  rw [← heq] at h
  exact (OTree.isFullKList_append _ _).mp h |>.2

theorem OTree.weightList_append (xs ys : List OTree) :
    OTree.weightList (xs ++ ys) = OTree.weightList xs + OTree.weightList ys := by
  induction xs with
  | nil => simp [OTree.weightList]
  | cons x xs ih => simp [OTree.weightList, ih, Nat.add_assoc]

theorem OTree.leavesList_append (xs ys : List OTree) :
    OTree.leavesList (xs ++ ys) = OTree.leavesList xs ++ OTree.leavesList ys := by
  induction xs with
  | nil => simp [OTree.leavesList]
  | cons x xs ih => simp [OTree.leavesList, ih, List.append_assoc]

theorem OTree.mergeCostList_append (xs ys : List OTree) :
    OTree.mergeCostList (xs ++ ys) = OTree.mergeCostList xs + OTree.mergeCostList ys := by
  induction xs with
  | nil => simp [OTree.mergeCostList]
  | cons x xs ih => simp [OTree.mergeCostList, ih, Nat.add_assoc]

mutual
  /-- Theorem 1a: Tree weight equals the sum of its leaf weights. -/
  theorem OTree.weight_eq_sum_leaves : (t : OTree) → t.weight = listSum t.leaves
    | .leaf w => by simp [OTree.weight, OTree.leaves, listSum]
    | .node cs => by
      simp only [OTree.weight, OTree.leaves]
      exact OTree.weightList_eq_sum_leaves cs

  theorem OTree.weightList_eq_sum_leaves : (ts : List OTree) → OTree.weightList ts = listSum (OTree.leavesList ts)
    | [] => rfl
    | t :: ts => by
      simp only [OTree.weightList, OTree.leavesList, listSum_append]
      rw [OTree.weight_eq_sum_leaves t, OTree.weightList_eq_sum_leaves ts]
end

theorem mem_le_listSum {x : Nat} {xs : List Nat} (h : x ∈ xs) : x ≤ listSum xs := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    simp only [listSum]
    cases h with
    | head => omega
    | tail _ h' =>
      have := ih h'
      omega

theorem OTree.leaf_le_weight {t : OTree} {w : Nat} (h : w ∈ t.leaves) :
    w ≤ t.weight := by
  rw [OTree.weight_eq_sum_leaves]
  exact mem_le_listSum h

mutual
  /-- Theorem 1b: Weighted depth shifted by `d` equals `mergeCost t + weight t * d`. -/
  theorem OTree.weightedDepth_eq : (t : OTree) → (d : Nat) →
      t.weightedDepth d = t.mergeCost + t.weight * d
    | .leaf w, d => by simp [OTree.weightedDepth, OTree.mergeCost, OTree.weight]
    | .node cs, d => by
      simp only [OTree.weightedDepth, OTree.mergeCost, OTree.weight]
      rw [OTree.weightedDepthList_eq cs (d + 1), Nat.mul_add, Nat.mul_one]
      omega

  theorem OTree.weightedDepthList_eq : (ts : List OTree) → (d : Nat) →
      OTree.weightedDepthList ts d = OTree.mergeCostList ts + OTree.weightList ts * d
    | [], _ => by simp [OTree.weightedDepthList, OTree.mergeCostList, OTree.weightList]
    | t :: ts, d => by
      simp only [OTree.weightedDepthList, OTree.mergeCostList, OTree.weightList]
      rw [OTree.weightedDepth_eq t d, OTree.weightedDepthList_eq ts d, Nat.add_mul]
      omega
end

/-- Corollary: Merge cost of any ordered tree equals its exact weighted leaf-depth sum. -/
theorem OTree.mergeCost_eq_weightedDepth (t : OTree) :
    t.mergeCost = t.weightedDepth 0 := by
  rw [OTree.weightedDepth_eq]
  simp

mutual
  /-- Theorem 1c: Leaf-count congruence — every strict full `k`-ary tree (`k ≥ 2`) has
      `(leaves t).length ≡ 1 (mod k - 1)`. -/
  theorem OTree.leaves_length_mod {k : Nat} (hk : k ≥ 2) :
      (t : OTree) → t.IsFullK k → t.leaves.length % (k - 1) = 1 % (k - 1)
    | .leaf _, _ => by simp [OTree.leaves]
    | .node cs, ⟨hlen, hcs⟩ => by
      simp only [OTree.leaves]
      have hgo := OTree.leavesList_length_mod hk cs hcs
      rw [hlen] at hgo
      have hmod : k % (k - 1) = 1 % (k - 1) := by
        have h1 : (k - 1 + 1) % (k - 1) = 1 % (k - 1) := Nat.add_mod_left (k - 1) 1
        rwa [show k - 1 + 1 = k by omega] at h1
      rw [hgo, hmod]

  theorem OTree.leavesList_length_mod {k : Nat} (hk : k ≥ 2) :
      (ts : List OTree) → OTree.IsFullKList k ts →
      (OTree.leavesList ts).length % (k - 1) = ts.length % (k - 1)
    | [], _ => by simp [OTree.leavesList]
    | t :: ts, ⟨ht, hts⟩ => by
      simp only [OTree.leavesList, List.length_append, List.length_cons]
      rw [Nat.add_mod, OTree.leaves_length_mod hk t ht, OTree.leavesList_length_mod hk ts hts]
      rw [Nat.mod_add_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
end

/-- For `k ≥ 3`, `(leaves t).length % (k - 1) = 1` directly. -/
theorem OTree.leaves_length_mod_ge3 {k : Nat} (hk : k ≥ 3) (t : OTree) (hf : t.IsFullK k) :
    t.leaves.length % (k - 1) = 1 := by
  have h := OTree.leaves_length_mod (by omega) t hf
  have h1 : 1 % (k - 1) = 1 := Nat.mod_eq_of_lt (by omega)
  omega

end KaryAlphabetic
