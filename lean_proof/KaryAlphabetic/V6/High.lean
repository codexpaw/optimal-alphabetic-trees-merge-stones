import KaryAlphabetic.V6.Shallow
import KaryAlphabetic.V6.Eval
namespace KaryAlphabetic.V6
open OTree

/-- Every contiguous k-slot run has a prescribed lower bound on its weight. -/
def Dense (k x : Nat) (ts : List OTree) :=
  ∀ P G S, ts = P++G++S → G.length = k → x ≤ weightList G

theorem dense_bound {k x : Nat} (hk : 0 < k) (ts : List OTree) (h : Dense k x ts) :
    (ts.length / k)*x ≤ weightList ts := by
  by_cases hs : ts.length < k
  · rw [Nat.div_eq_of_lt hs,Nat.zero_mul]
    omega
  let A := ts.take k
  let B := ts.drop k
  have hA : A.length = k := by simp [A]; omega
  have he : ts = A++B := (List.take_append_drop k ts).symm
  have h1 := h [] A B he hA
  have hd : Dense k x B := by
    intro P G S heq hl
    apply h (A++P) G S _ hl
    rw [he,heq]; simp [List.append_assoc]
  have hb : B.length < ts.length := by simp [B]; omega
  have h2 := dense_bound hk B hd
  have h3 := weightList_append A B
  rw [← he] at h3
  have h4 : ts.length / k = B.length / k + 1 := by
    rw [he,List.length_append,hA,Nat.add_div_left _ hk]
  rw [h4,Nat.succ_mul]
  omega
termination_by ts.length

def Stable (k : Nat) (ts : List OTree) :=
  ∀ ys, IsFullKList k ys → ys.length = ts.length → leavesList ys = leavesList ts →
    mergeCostList ts ≤ mergeCostList ys

/-- Expand a chosen internal slot. Any k consecutive slots to its left
or right can replace the freed capacity. -/
theorem side_dense {k : Nat} {P C S : List OTree}
    (hf : IsFullKList k (P ++ [node C] ++ S))
    (ho : Stable k (P ++ [node C] ++ S)) :
    Dense k (weightList C) P ∧ Dense k (weightList C) S := by
  simp only [isFullKList_append,IsFullKList,IsFullK] at hf
  obtain ⟨⟨hP,⟨⟨hcl,hcf⟩,_⟩⟩,hS⟩ := hf
  constructor
  · rintro A G B rfl hl
    rw [isFullKList_append,isFullKList_append] at hP
    have h := ho (A++[node G]++B++C++S)
      (by simp only [isFullKList_append, IsFullKList, IsFullK]
          exact ⟨⟨⟨⟨hP.1.1,⟨⟨hl,hP.1.2⟩,trivial⟩⟩,hP.2⟩,hcf⟩,hS⟩)
      (by simp [hl,hcl]; omega)
      (by simp [leavesList_append,leavesList,leaves,List.append_assoc])
    simp only [mergeCostList_append,mergeCostList,mergeCost] at h
    omega
  · rintro A G B rfl hl
    rw [isFullKList_append,isFullKList_append] at hS
    have h := ho (P++C++A++[node G]++B)
      (by simp only [isFullKList_append, IsFullKList, IsFullK]
          exact ⟨⟨⟨⟨hP,hcf⟩,hS.1.1⟩,⟨⟨hl,hS.1.2⟩,trivial⟩⟩,hS.2⟩)
      (by simp [hl,hcl]; omega)
      (by simp [leavesList_append,leavesList,leaves,List.append_assoc])
    simp only [mergeCostList_append,mergeCostList,mergeCost] at h
    omega

variable {w : Nat → Nat} {k a b p l m r : Nat}
theorem flat_shallow (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b)
    (hW : rangeSum w a (b-a) < m * w p)
    (T : List OTree) (hf : IsFullKList k T) (he : leavesList T = slice w a (b-a))
    (hn : k*m ≤ T.length) (ho : Stable k T) : leafDepthList T (p-a) = 0 := by
  have hh : p-a < (leavesList T).length := by rw [he,slice_length]; omega
  obtain ⟨P,u,S,ht,hlo,hhi,hd⟩ := split_at_leaf_idx T (p-a) hh
  rw [hd]
  cases u with
  | leaf _ => rfl
  | node C =>
    subst T
    have hmem := mem_tree_leaves_of_slice w a (b-a) (p-a) P S (node C) he hlo hhi
    rw [Nat.add_sub_of_le ha] at hmem
    have hc : w p ≤ weightList C := leaf_le_weight hmem
    obtain ⟨h1,h2⟩ := side_dense hf ho
    have hp := dense_bound (by omega) P h1
    have hs := dense_bound (by omega) S h2
    have hl : m ≤ P.length/k+1+S.length/k := by
      have hlt : (P.length/k+1+S.length/k+1)*k > k*m := by
        rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
        have := Nat.div_add_mod' P.length k
        have := Nat.div_add_mod' S.length k
        have := Nat.mod_lt P.length (by omega : 0 < k)
        have := Nat.mod_lt S.length (by omega : 0 < k)
        simp only [List.length_append,List.length_cons,List.length_nil] at hn
        omega
      rw [Nat.mul_comm k m] at hlt
      have := Nat.lt_of_mul_lt_mul_right hlt
      omega
    have hmul := Nat.mul_le_mul hl hc
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at hmul
    rw [← listSum_slice,← he,← weightList_eq_sum_leaves] at hW
    simp only [weightList_append,weightList,weight] at hW
    omega

theorem up_to_down (hk : 3 ≤ k) (hap : a ≤ p) (hpb : p < b)
    (hW : rangeSum w a (b-a) < m * w p)
    (hf : HasForest w k a b 0 (k*m+l+r) 0)
    (hc : optForest w k a b l m r =
      rangeSum w a (b-a) + optForest w k a b 0 (k*m+l+r) 0) :
    Child w k a b p l m r (optForest w k a b l m r) := by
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
  have he : leavesList fM = slice w a (b-a) := by
    simpa [boundedForestLeaves,leavesList] using hlv
  have ho : Stable k fM := by
    intro ys hy hylen hyle
    have hvy : ValidForest w k a b 0 (k*m+l+r) 0 [] ys [] :=
      ⟨trivial,hy,trivial,rfl,hylen.trans hM_len,rfl,
        by simp [boundedForestLeaves,leavesList,hyle,he]⟩
    have hh := optForest_le hvy
    simp [boundedForestCost,mergeCostList,weightList] at hcost hh
    omega
  have hd := flat_shallow hk hap hpb hW fM hM_full he (by omega) ho
  have hd' : forestDepthAt newL newM newR (p-a) = 1 := by
    rw [assembled_forest_depthAt k (by omega) l m r fM hlen' (p-a)
      (by rw [he,slice_length]; omega),hd]
  obtain ⟨c,ht,hle⟩ := shallow w k a b p l m r hap hpb 1 _ _ _ hd' (by omega) hv_new
  have hge := (cartesian_dp_sound w k a b p l m r c (by omega) hap hpb (.inr ht)).2
  rwa [show optForest w k a b l m r = c by omega]

theorem skip_up (hk : 3 ≤ k) (ha : a ≤ p) (hb : p < b)
    (hp : ∀ i, a ≤ i → i < b → w i ≤ w p)
    (hW : rangeSum w a (b-a) < m * w p) (hf : HasForest w k a b l m r) :
    Child w k a b p l m r (optForest w k a b l m r) := by
  obtain ⟨c,h,rfl⟩ := (cartesian_dp_exact w k a b p l m r (by omega) ha hb hp hf).2
  rcases h with ⟨hf',hc⟩|h
  · exact up_to_down hk ha hb hW hf' hc
  · exact h

end KaryAlphabetic.V6
