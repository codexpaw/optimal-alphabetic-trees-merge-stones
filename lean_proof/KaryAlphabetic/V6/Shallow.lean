import KaryAlphabetic.V6.Kernel
namespace KaryAlphabetic.V6

/-- Specialized from the shallow case of cartesian_dp_complete.
The conclusion excludes the expansion alternative, even when every middle root is internal. -/
theorem shallow (w : Nat → Nat) (k a b p l m r : Nat)
    (hap : a ≤ p) (hpb : p < b)
    (d : Nat) (fsL fsM fsR : List OTree)
    (hd : forestDepthAt fsL fsM fsR (p-a) = d) (hd2 : d ≤ 1)
    (hv : ValidForest w k a b l m r fsL fsM fsR) :
    ∃ c, Child w k a b p l m r c ∧ c ≤ boundedForestCost fsL fsM fsR := by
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
      Or.inr (Or.inr (Or.inl ⟨lPre.length, by omega, ⟨lPre, [], [], hvA⟩, ⟨lSuf, fsM, fsR, hvB⟩, rfl⟩)),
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
          Or.inl ⟨by omega, mPre.length, mSuf.length, by omega, ⟨fsL, mPre, [], hvA⟩, ⟨[], mSuf, fsR, hvB⟩, rfl⟩,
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
          Or.inr (Or.inl ⟨by omega, mPre.length, mSuf.length, cPre.length, cSuf.length,
            by omega, hc_sum, ⟨fsL, mPre, cPre, hvA⟩, ⟨cSuf, mSuf, fsR, hvB⟩, rfl⟩),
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
        Or.inr (Or.inr (Or.inr ⟨rPre.length, by omega, ⟨fsL, fsM, rPre, hvA⟩, ⟨[], [], rSuf, hvB⟩, rfl⟩)),
        by omega⟩
end KaryAlphabetic.V6
