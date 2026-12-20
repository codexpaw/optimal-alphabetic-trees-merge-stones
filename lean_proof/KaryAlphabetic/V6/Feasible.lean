import KaryAlphabetic.V6.Eval
namespace KaryAlphabetic.V6
open OTree
variable {w : Nat → Nat} {k a b l m r : Nat}

theorem mod_of_forest (hk : 3 ≤ k) (hf : HasForest w k a b l m r) :
    (b-a)%(k-1) = (l+m+r)%(k-1) := by
  obtain ⟨L,M,R,hL,hM,hR,hl,hm,hr,he⟩ := hf
  have h := leavesList_length_mod (show 2 ≤ k by omega) (L++M++R)
    (by simp only [isFullKList_append];exact ⟨⟨hL,hM⟩,hR⟩)
  rw [leavesList_append,leavesList_append, ← show boundedForestLeaves L M R =
    leavesList L ++ leavesList M ++ leavesList R from rfl,he,slice_length,
    List.length_append,List.length_append,hl,hm,hr] at h
  exact h

theorem partition (T : List OTree) (hf : IsFullKList k T)
    (hlen : T.length = l+m+r) (he : leavesList T = slice w a (b-a)) :
    HasForest w k a b l m r := by
  refine ⟨T.take l,(T.drop l).take m,(T.drop l).drop m,
    isFullKList_take _ _ hf,isFullKList_take _ _ (isFullKList_drop _ _ hf),
    isFullKList_drop _ _ (isFullKList_drop _ _ hf),?_,?_,?_,?_⟩
  · simp [hlen];omega
  · simp [hlen];omega
  · simp [hlen]
  · unfold boundedForestLeaves
    rw [List.append_assoc,← leavesList_append,List.take_append_drop,
      ← leavesList_append,List.take_append_drop,he]

theorem realize (hk : 3 ≤ k) (hpos : 0 < l+m+r) (hsize : l+m+r ≤ b-a)
    (hmod : (b-a)%(k-1) = (l+m+r)%(k-1)) : HasForest w k a b l m r := by
  let t := l+m+r-1
  have ht : t+1 = l+m+r := by unfold t;omega
  have hm := sub_mod_eq_one_mod (h:=k-1) (b:=t) (c:=b-a) (t:=t)
    (by omega) (by omega) rfl (by rw [ht];exact hmod)
  obtain ⟨u,hu,he⟩ := exists_valid_tree w k (by omega) (b-a-t) (a+t) (by omega) hm
  apply partition (leafList w a t ++ [u])
  · rw [isFullKList_append]
    exact ⟨leafList_full ..,hu,trivial⟩
  · simpa [leafList_length] using ht
  · rw [leavesList_append,leafList_leaves,leavesList,leavesList,List.append_nil,he,
      Nat.add_sub_cancel_left,← slice_append]
    rw [Nat.add_sub_of_le (show t ≤ b-a by omega)]

mutual
  theorem cost_zero : ∀ t : OTree, weight t = 0 → mergeCost t = 0
    | leaf _, _ => rfl
    | node cs, h => by
      change weightList cs = 0 at h
      rw [mergeCost,h,cost_zero_list cs h]
  theorem cost_zero_list : ∀ ts : List OTree, weightList ts = 0 → mergeCostList ts = 0
    | [], _ => rfl
    | t::ts,h => by
      rw [weightList] at h
      rw [mergeCostList,cost_zero t (by omega),cost_zero_list ts (by omega)]
end

theorem zero_opt (hf : HasForest w k a b l m r) (h : rangeSum w a (b-a) = 0) :
    optForest w k a b l m r = 0 := by
  obtain ⟨L,M,R,hv,ho⟩ := optForest_attained hf
  obtain ⟨_,_,_,_,_,_,he⟩ := hv
  rw [← listSum_slice,← he] at h
  simp only [boundedForestLeaves,listSum_append,← weightList_eq_sum_leaves] at h
  rw [← ho,boundedForestCost,cost_zero_list L (by omega),cost_zero_list M (by omega),
    cost_zero_list R (by omega)]
  omega

theorem zeros_down (hk : 3 ≤ k) (ha : a < b)
    (hp : ∀ i, a ≤ i → i < b → w i ≤ w a) (hz : w a = 0)
    (hm : 1 < m) (hf : HasForest w k a b l m r) :
    Child w k a b a l m r (optForest w k a b l m r) := by
  have H : rangeSum w a (b-a) = 0 := by
    rw [rangeSum_congr (g:=fun _ => 0) _ _ (by
      intro i hi hj
      have := hp i hi (by omega)
      omega)]
    suffices ∀ n j, rangeSum (fun _ => 0) j n = 0 from this _ _
    intro n
    induction n with
    | zero => intro j; rfl
    | succ _ ih => intro j; simp [rangeSum,ih]
  have H' : rangeSum w (a+1) (b-(a+1)) = 0 := by
    rw [show b-a=b-(a+1)+1 by omega,rangeSum] at H
    omega
  have he : HasForest w k a a 0 0 0 := ⟨[],[],[],trivial,trivial,trivial,rfl,rfl,rfl,
    by simp [boundedForestLeaves,leavesList,slice]⟩
  have h₀ := zero_opt he (by simp [rangeSum])
  have hm1 := mod_of_forest hk hf
  have hn := (root_bounds (by omega) hf).1
  have hmod : (b-(a+1))%(k-1) = (l+m+r-1)%(k-1) := by
    apply mod_cancel_left (r:=1) (h:=k-1) (by omega) (by omega)
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    rw [Nat.add_mod_mod,Nat.add_mod_mod,show 1+(b-(a+1))=b-a by omega,
      show 1+(l+m+r-1)=l+m+r by omega,hm1]
  have hopt := zero_opt hf H
  by_cases hl : l = 0
  · subst l
    have hr : HasForest w k (a+1) b 0 (m-1) r :=
      realize hk (by omega) (by omega) (by rw [hmod,show 0+m+r-1=0+(m-1)+r by omega])
    have := zero_opt hr H'
    exact .inl ⟨by omega,0,m-1,by omega,he,hr,by omega⟩
  · have hr : HasForest w k (a+1) b (l-1-0) m r :=
      realize hk (by omega) (by omega) (by rw [hmod,show l+m+r-1=l-1-0+m+r by omega])
    have := zero_opt hr H'
    exact .inr (.inr (.inl ⟨0,by omega,he,hr,by omega⟩))

end KaryAlphabetic.V6
