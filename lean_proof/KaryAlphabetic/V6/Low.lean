import KaryAlphabetic.V6.Kernel
namespace KaryAlphabetic.V6
open OTree
variable {k x z : Nat} {L M R P S : List OTree}

/-- Optimality relative to fixed root counts and a fixed leaf sequence. -/
structure Local (k x : Nat) (L M R : List OTree) : Prop where
  lf : IsFullKList k L
  mf : IsFullKList k M
  rf : IsFullKList k R
  bound : ∀ v ∈ boundedForestLeaves L M R, v ≤ x
  best : ∀ A B C, IsFullKList k A → IsFullKList k B → IsFullKList k C →
    A.length = L.length → B.length = M.length → C.length = R.length →
    boundedForestLeaves A B C = boundedForestLeaves L M R →
    boundedForestCost L M R ≤ boundedForestCost A B C

theorem Local.cut (h : Local k x L (P++S) R) :
    Local k x L P [] ∧ Local k x [] S R := by
  obtain ⟨hP,hS⟩ := (isFullKList_append P S).mp h.mf
  have hv := h.bound
  simp only [boundedForestLeaves,leavesList_append,List.mem_append] at hv
  constructor
  · refine ⟨h.lf,hP,trivial,?_,?_⟩
    · intro v hm
      simp [boundedForestLeaves,leavesList] at hm
      apply hv
      grind
    · intro A B C ha hb _ hl hm hr he
      obtain rfl := List.eq_nil_of_length_eq_zero hr
      have h' := h.best A (B++S) R ha ((isFullKList_append _ _).mpr ⟨hb,hS⟩) h.rf
        hl (by simp [hm]) rfl (by
          simp [boundedForestLeaves,leavesList] at he
          simp only [boundedForestLeaves,leavesList_append,← List.append_assoc,he])
      simp only [boundedForestCost,mergeCostList_append,mergeCostList,weightList] at h' ⊢
      omega
  · refine ⟨trivial,hS,h.rf,?_,?_⟩
    · intro v hm
      simp [boundedForestLeaves,leavesList] at hm
      apply hv
      grind
    · intro A B C _ hb hc hl hm hr he
      obtain rfl := List.eq_nil_of_length_eq_zero hl
      have h' := h.best L (P++B) C h.lf ((isFullKList_append _ _).mpr ⟨hP,hb⟩) hc
        rfl (by simp [hm]) hr (by
          simp [boundedForestLeaves,leavesList] at he
          simp only [boundedForestLeaves,leavesList_append,List.append_assoc,he])
      simp only [boundedForestCost,mergeCostList_append,mergeCostList,weightList] at h' ⊢
      omega

theorem Local.flat (h : Local k x L M R) (hk : 0 < k) (Y : List OTree)
    (hy : IsFullKList k Y) (hn : Y.length = L.length + M.length*k + R.length)
    (he : leavesList Y = boundedForestLeaves L M R) :
    boundedForestCost L M R ≤ mergeCostList Y + weightList Y := by
  rw [← assembled_forest_cost k hk _ _ _ _ hn]
  have hm : ((Y.drop L.length).take (M.length*k)).length = M.length*k := by
    simp [hn]; omega
  exact h.best _ _ _ (isFullKList_take _ Y hy) (groupByK_isFullK _ hk _ _ hm
    (isFullKList_take _ _ (isFullKList_drop _ _ hy))) (isFullKList_drop _ _ hy)
    (by simp [hn];omega) (groupByK_length _ hk _ _ hm) (by simp [hn])
    ((assembled_forest_leaves _ hk _ _ _ _ hn).trans he)

theorem sum_bound (T : List OTree) (h : ∀ u ∈ T, weight u ≤ x) :
    weightList T ≤ T.length * x := by
  induction T with
  | nil => simp [weightList]
  | cons t ts ih =>
    have h1 := h t (by simp)
    have h2 := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [weightList,List.length_cons,Nat.succ_mul]
    omega

/-- An adjacent single leaf of weight z pays for splitting one slot. -/
theorem slots_bound (T : List OTree) (hf : IsFullKList k T)
    (hm : ∀ v ∈ leavesList T, v ≤ x) (hz : z ≤ x)
    (gap : ∀ Y, IsFullKList k Y → Y.length+1 = T.length+k → leavesList Y = leavesList T →
       mergeCostList T ≤ mergeCostList Y + z) : weightList T ≤ T.length*x := by
  apply sum_bound
  intro t ht
  obtain ⟨P,S,rfl⟩ := List.mem_iff_append.mp ht
  cases t with
  | leaf a =>
    apply hm
    simp [leavesList_append,leavesList,leaves,weight]
  | node C =>
    obtain ⟨hp,⟨hn,hy⟩,hs⟩ := (isFullKList_append _ _).mp hf
    have hh := gap (P++C++S)
      (by rw [isFullKList_append,isFullKList_append]; exact ⟨⟨hp,hy⟩,hs⟩)
      (by simp [hn];omega) (by simp [leavesList_append,leavesList,leaves,List.append_assoc])
    simp only [mergeCostList_append,mergeCostList,mergeCost] at hh
    rw [weight]
    omega

theorem left_bound (hk : 0 < k) (h : Local k x L (P++[leaf z]) [])
    (hn : AllNodes P) :
    weightList L + weightList P ≤ (L.length+P.length*k)*x := by
  obtain ⟨hl,hf,he,hw,hc⟩ := flattenNodes_props P ((isFullKList_append _ _).mp h.mf).1 hn
  have hb := h.bound
  simp only [boundedForestLeaves,leavesList_append,leavesList,leaves,List.append_nil,
    List.mem_append,List.mem_singleton] at hb
  have hz : z ≤ x := hb z (by grind)
  have hs : weightList (L++flattenNodes P) ≤ (L++flattenNodes P).length*x := by
    apply slots_bound (z:=z) _ ((isFullKList_append _ _).mpr ⟨h.lf,hf⟩) _ hz
    · intro Y hy hlen hleaf
      have hh := h.flat hk (Y++[leaf z]) ((isFullKList_append _ _).mpr ⟨hy,trivial,trivial⟩)
        (by simp only [List.length_append,List.length_cons,List.length_nil,hl,Nat.succ_mul] at hlen ⊢
            omega) (by simp [boundedForestLeaves,leavesList_append,leavesList,hleaf,he,List.append_assoc])
      have hwy := congrArg listSum hleaf
      rw [← weightList_eq_sum_leaves, ← weightList_eq_sum_leaves] at hwy
      simp only [boundedForestCost,mergeCostList_append,weightList_append,mergeCostList,
        weightList,weight,mergeCost] at hh hwy ⊢
      omega
    · intro v hv
      simp only [leavesList_append,he,List.mem_append] at hv
      apply hb
      grind
  rw [weightList_append,hw,List.length_append,hl] at hs
  exact hs

theorem right_bound (hk : 0 < k) (h : Local k x [] ([leaf z]++S) R)
    (hn : AllNodes S) :
    weightList S + weightList R ≤ (S.length*k+R.length)*x := by
  obtain ⟨hl,hf,he,hw,hc⟩ := flattenNodes_props S ((isFullKList_append _ _).mp h.mf).2 hn
  have hb := h.bound
  simp only [boundedForestLeaves,leavesList_append,leavesList,leaves,List.nil_append,
    List.mem_append,List.mem_singleton] at hb
  have hz : z ≤ x := hb z (by grind)
  have hs : weightList (flattenNodes S++R) ≤ (flattenNodes S++R).length*x := by
    apply slots_bound (z:=z) _ ((isFullKList_append _ _).mpr ⟨hf,h.rf⟩) _ hz
    · intro Y hy hlen hleaf
      have hh := h.flat hk ([leaf z]++Y) ((isFullKList_append _ _).mpr ⟨⟨trivial,trivial⟩,hy⟩)
        (by simp only [List.length_append,List.length_cons,List.length_nil,hl,Nat.add_mul,Nat.one_mul,Nat.zero_mul] at hlen ⊢
            omega) (by simp [boundedForestLeaves,leavesList_append,leavesList,hleaf,he,List.append_assoc])
      have hwy := congrArg listSum hleaf
      rw [← weightList_eq_sum_leaves, ← weightList_eq_sum_leaves] at hwy
      simp only [boundedForestCost,mergeCostList_append,weightList_append,mergeCostList,
        weightList,weight,mergeCost] at hh hwy ⊢
      omega
    · intro v hv
      simp only [leavesList_append,he,List.mem_append] at hv
      apply hb
      grind
  rw [weightList_append,hw,List.length_append,hl] at hs
  exact hs

theorem single_bound {k x : Nat} {L M R : List OTree} (hk : 0 < k) (h : Local k x L M R) (hs : ¬ AllNodes M) :
    weightList L + weightList M + weightList R ≤ (L.length + M.length*k + R.length)*x := by
  obtain ⟨P,z,S,rfl,hp⟩ := split_first_leaf M hs
  have hz : z ≤ x := h.bound z (by simp [boundedForestLeaves,leavesList_append,leavesList,leaves])
  have hu := left_bound hk h.cut.1 hp
  have hv : weightList S + weightList R ≤ (S.length*k+R.length)*x := by
    by_cases hS : AllNodes S
    · rw [List.append_assoc] at h
      exact right_bound hk h.cut.2 hS
    · have hl : S.length < (P++[leaf z]++S).length := by simp;omega
      have hh := single_bound hk h.cut.2 hS
      simpa [weightList] using hh
  have hle := Nat.le_mul_of_pos_left x hk
  simp only [weightList_append,weightList,weight,List.length_append,List.length_cons,List.length_nil,
    Nat.add_mul,Nat.zero_mul,Nat.one_mul] at hu hv ⊢
  omega
termination_by M.length

variable {w : Nat → Nat} {a b l m r p : Nat}
theorem force_up (hk : 3 ≤ k) (hap : a ≤ p) (hpb : p < b)
    (hp : ∀ i, a ≤ i → i < b → w i ≤ w p)
    (hw : (k*m+l+r)*w p < rangeSum w a (b-a)) (hf : HasForest w k a b l m r) :
    HasForest w k a b 0 (k*m+l+r) 0 ∧ optForest w k a b l m r =
    rangeSum w a (b-a) + optForest w k a b 0 (k*m+l+r) 0 := by
  obtain ⟨fsL,fsM,fsR,hv,ho⟩ := optForest_attained hf
  have hall : AllNodes fsM := by
    apply Classical.byContradiction; intro hno
    have hloc : Local k (w p) fsL fsM fsR := by
      obtain ⟨hL,hM,hR,hl,hm,hr,he⟩ := hv
      refine ⟨hL,hM,hR,?_,?_⟩
      · rw [he]
        exact fun _ hx => le_max_of_mem_slice w hp hx
      · intro A B C ha hb hc hl' hm' hr' he'
        rw [ho]
        exact optForest_le ⟨ha,hb,hc,hl'.trans hl,hm'.trans hm,hr'.trans hr,he'.trans he⟩
    have hh := single_bound (by omega) hloc hno
    obtain ⟨_,_,_,hl,hm,hr,he⟩ := hv
    rw [hl,hm,hr,show l+m*k+r=k*m+l+r by rw [Nat.mul_comm m k]; omega] at hh
    rw [← listSum_slice,← he] at hw
    simp only [boundedForestLeaves,listSum_append,← weightList_eq_sum_leaves] at hw
    omega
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
  have hf' : HasForest w k a b 0 (k*m+l+r) 0 := ⟨_,_,_,hv'⟩
  have hlo := (cartesian_dp_sound w k a b p l m r _ (by omega) hap hpb (.inl ⟨hf',rfl⟩)).2
  exact ⟨hf',by omega⟩

end KaryAlphabetic.V6
