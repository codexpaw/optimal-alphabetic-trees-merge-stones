import KaryAlphabetic.V6.Pruning
/-! Link path recombination in Quadrangle to the actual forest table, at arbitrary offsets. -/
namespace KaryAlphabetic.V6
open OTree
variable {w : Nat → Nat} {k N l m r a b : Nat}

noncomputable def arc (w : Nat → Nat) (k : Nat) (P : Nat → Nat) (i : Nat) :=
  optCost w k (P i) (P (i+1))

structure Path (k N n : Nat) (P : Nat → Nat) : Prop where
  start : P 0 = 0
  finish : P n = N
  inc : ∀ i, i < n → P i < P (i+1)
  residue : ∀ i, i ≤ n → P i % (k-1) = i % (k-1)

noncomputable abbrev charge (w : Nat → Nat) (k N : Nat) (P : Nat → Nat) (l n r : Nat) :=
  pathTotalCost (optCost w k) (fun i => rangeSum w 0 i) N P l n r

theorem Path.mono {n : Nat} {P : Nat → Nat} (h : Path k N n P) {i j : Nat}
    (hi : i ≤ j) (hj : j ≤ n) : P i ≤ P j := by
  induction j with
  | zero => rw [show i=0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_of_lt (h.inc j (by omega)))

theorem Path.bound {n : Nat} {P : Nat → Nat} (h : Path k N n P) :
    ∀ i, i ≤ n → P i ≤ N := by
  intro i hi
  exact h.finish ▸ h.mono hi (Nat.le_refl _)

theorem encode_cost (T : List OTree) (hf : IsFullKList k T)
    (he : leavesList T = slice w 0 N) (i : Nat) (h : i ≤ T.length) :
    rangeSum (arc w k (childEP T 0)) 0 i ≤ mergeCostList (T.take i) := by
  induction i with
  | zero => simp [rangeSum,mergeCostList]
  | succ i ih =>
    have h1 := ih (by omega)
    have hv : ValidTree w k (childEP T 0 i) (childEP T 0 (i+1)) T[i] :=
      ⟨child_isFullK T i hf (by omega),child_leaves_eq w T 0 N i he (by omega)⟩
    have h2 : arc w k (childEP T 0) i ≤ T[i].mergeCost := optCost_le _ _ _ _ _ hv
    rw [rangeSum_add,List.take_succ_eq_append_getElem (by omega),mergeCostList_append]
    simp only [rangeSum,Nat.zero_add,mergeCostList]
    omega

theorem encode (hk : 3 ≤ k) (h : HasForest w k 0 N l m r) :
    ∃ P, Path k N (l+m+r) P ∧
      charge w k N P l (l+m+r) r ≤ optForest w k 0 N l m r := by
  obtain ⟨L,M,R,⟨hL,hM,hR,hl,hm,hr,he⟩,ho⟩ := optForest_attained h
  let T := L++M++R
  have hf : IsFullKList k T := by
    rw [isFullKList_append,isFullKList_append]
    exact ⟨⟨hL,hM⟩,hR⟩
  have ht : leavesList T = slice w 0 N := by
    rw [leavesList_append,leavesList_append]
    exact he
  have hn : T.length = l+m+r := by simp [T,hl,hm,hr,Nat.add_assoc]
  refine ⟨childEP T 0,⟨childEP_zero ..,?_,?_,?_⟩,?_⟩
  · rw [← hn,childEP_length,ht,slice_length,Nat.zero_add]
  · intro i hi
    exact childEP_inc (by omega) T 0 i hf (by omega)
  · intro i hi
    simpa using childEP_mod (by omega) T 0 i hf (by omega)
  · have h1 := encode_cost T hf ht T.length (Nat.le_refl _)
    rw [List.take_length,hn] at h1
    have wa : ∀ i, i ≤ T.length → rangeSum w 0 (childEP T 0 i) = weightList (T.take i) := by
      intro i hi
      rw [weightList_eq_sum_leaves,take_leaves_eq w T 0 N i ht hi,listSum_slice,Nat.sub_zero]
    have h2 := wa l (by omega)
    have h3 := wa (l+m+r-r) (by omega)
    have h4 : rangeSum w 0 N = weightList T := by rw [weightList_eq_sum_leaves,ht,listSum_slice]
    have htl : T.take l = L := by
      rw [show T=L++(M++R) from List.append_assoc ..,← hl,List.take_left]
    have htm : T.take (l+m+r-r) = L++M := by
      rw [show l+m+r-r=(L++M).length by simp [hl,hm],show T=(L++M)++R by rfl,List.take_left]
    rw [htl] at h2
    rw [htm] at h3
    unfold charge pathTotalCost
    dsimp only
    rw [h2,h3,h4,← ho]
    change rangeSum (arc w k (childEP T 0)) 0 (l+m+r) + _ + _ ≤ _
    simp only [T,boundedForestCost,mergeCostList_append,weightList_append] at h1 ⊢
    omega

theorem decode_part (w : Nat → Nat) {P : Nat → Nat} {n : Nat} (hk : 3 ≤ k) (h : Path k N n P)
    (i j : Nat) (hij : i+j ≤ n) :
    ∃ T, IsFullKList k T ∧ T.length = j ∧
      leavesList T = slice w (P i) (P (i+j)-P i) ∧
      mergeCostList T = rangeSum (arc w k P) i j := by
  induction j generalizing i with
  | zero => exact ⟨[],trivial,rfl,by simp [leavesList,slice],rfl⟩
  | succ j ih =>
    have hi := h.inc i (by omega)
    have hm := sub_mod_eq_one_mod (by omega : 1 ≤ k-1) hi
      (h.residue i (by omega)) (h.residue (i+1) (by omega))
    obtain ⟨t,⟨hf,he⟩,ho⟩ := optCost_attained w k _ _ (by omega) hi hm
    obtain ⟨T,hf',hl,he',ho'⟩ := ih (i+1) (by omega)
    refine ⟨t::T,⟨hf,hf'⟩,by simp [hl],?_,?_⟩
    · have hle := h.mono (show i+1 ≤ i+(j+1) by omega) hij
      rw [leavesList,he,he',show i+1+j=i+(j+1) by omega]
      conv => rhs; rw [show P (i+(j+1))-P i=P (i+1)-P i+(P (i+(j+1))-P (i+1)) by omega,
        slice_append,Nat.add_sub_of_le (Nat.le_of_lt hi)]
    · rw [mergeCostList,ho,ho',rangeSum]
      rfl

theorem decode {P : Nat → Nat} (w : Nat → Nat) (hk : 3 ≤ k) (h : Path k N (l+m+r) P) :
    optForest w k 0 N l m r ≤ charge w k N P l (l+m+r) r := by
  obtain ⟨L,hL,hl,el,cl⟩ := decode_part w hk h 0 l (by omega)
  obtain ⟨M,hM,hm,em,cm⟩ := decode_part w hk h l m (by omega)
  obtain ⟨R,hR,hr,er,cr⟩ := decode_part w hk h (l+m) r (by omega)
  have h1 := h.mono (show l ≤ l+m by omega) (by omega)
  have h2 := h.bound (l+m) (by omega)
  simp only [h.start,Nat.zero_add,Nat.sub_zero] at el
  rw [h.finish] at er
  have hv : ValidForest w k 0 N l m r L M R := by
    refine ⟨hL,hM,hR,hl,hm,hr,?_⟩
    unfold boundedForestLeaves
    rw [el,em,er,Nat.sub_zero]
    have ej : ∀ x y, x ≤ y →
        slice w 0 x ++ slice w x (y-x) = slice w 0 y := by
      intro x y he
      simpa [Nat.add_sub_of_le he] using (slice_append w 0 x (y-x)).symm
    rw [ej _ _ h1,ej _ _ h2]
  have hw : weightList R = rangeSum w 0 N - rangeSum w 0 (P (l+m)) := by
    rw [weightList_eq_sum_leaves,er,listSum_slice]
    have t := rangeSum_add w 0 (P (l+m)) (N-P (l+m))
    rw [Nat.add_sub_of_le h2,Nat.zero_add] at t
    omega
  apply Nat.le_trans (optForest_le hv)
  unfold boundedForestCost charge pathTotalCost pathBaseCost
  rw [cl,cm,cr,hw,weightList_eq_sum_leaves L,el,listSum_slice,
    rangeSum_add _ 0 (l+m) r,rangeSum_add _ 0 l m,
    Nat.zero_add,Nat.zero_add, Nat.add_sub_cancel]
  unfold arc
  dsimp only
  omega

theorem at_zero (hk : 3 ≤ k) (hl : l < k) (hr : r < k)
    (h₀ : HasForest w k 0 N l m r) (h₂ : HasForest w k 0 N l (m+2*(k-1)) r) :
    2 * optForest w k 0 N l (m+(k-1)) r ≤
    optForest w k 0 N l m r + optForest w k 0 N l (m+2*(k-1)) r := by
  obtain ⟨P,hP,eP⟩ := encode hk h₀
  obtain ⟨Q,hQ,eQ⟩ := encode hk h₂
  rw [show l+(m+2*(k-1))+r=l+m+r+2*(k-1) by omega] at hQ eQ
  obtain ⟨X,Y,x0,xn,y0,yn,xi,yi,xm,ym,h⟩ :=
    optCost_bounded_forest_step_h_convex w k N l r (l+m+r) hk (by omega) (by omega) (by omega)
      P Q hP.start hP.finish hQ.start hQ.finish hP.inc hQ.inc hP.residue hQ.residue hP.bound hQ.bound
  have hX : Path k N (l+(m+(k-1))+r) X := by
    rw [show l+(m+(k-1))+r=l+m+r+(k-1) by omega]
    exact ⟨x0,xn,xi,xm⟩
  have hY : Path k N (l+(m+(k-1))+r) Y := by
    rw [show l+(m+(k-1))+r=l+m+r+(k-1) by omega]
    exact ⟨y0,yn,yi,ym⟩
  have dx := decode w hk hX
  have dy := decode w hk hY
  rw [show l+(m+(k-1))+r=l+m+r+(k-1) by omega] at dx dy
  unfold charge at dx dy eP eQ
  omega

def shifted (w : Nat → Nat) (a i : Nat) := w (i+a)

theorem shift_slice (w : Nat → Nat) (a i n : Nat) :
    slice (shifted w a) i n = slice w (i+a) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [slice,slice,ih,show i+1+a=i+a+1 by omega]
    rfl

theorem shift_has : HasForest (shifted w a) k 0 (b-a) l m r ↔ HasForest w k a b l m r := by
  simp only [HasForest,ValidForest,Nat.sub_zero,shift_slice,Nat.zero_add]

theorem shift_opt (hf : HasForest w k a b l m r) : optForest (shifted w a) k 0 (b-a) l m r = optForest w k a b l m r := by
  obtain ⟨L,M,R,h,he⟩ := optForest_attained hf
  obtain ⟨L',M',R',h',he'⟩ := optForest_attained (shift_has.mpr hf)
  apply Nat.le_antisymm
  · rw [← he]
    apply optForest_le
    simpa only [ValidForest,Nat.sub_zero,shift_slice,Nat.zero_add] using h
  · rw [← he']
    apply optForest_le
    simpa only [ValidForest,Nat.sub_zero,shift_slice,Nat.zero_add] using h' 

theorem forest_convex (hk : 3 ≤ k) (hl : l < k) (hr : r < k)
    (h₀ : HasForest w k a b l m r) (h₂ : HasForest w k a b l (m+2*(k-1)) r) :
    2 * optForest w k a b l (m+(k-1)) r ≤
    optForest w k a b l m r + optForest w k a b l (m+2*(k-1)) r := by
  have h₁ : HasForest w k a b l (m+(k-1)) r := by
    have h := (root_bounds (by omega) h₂).1
    have h' := (root_bounds (by omega) h₀).2
    apply realize hk (by omega) (by omega)
    rw [mod_of_forest hk h₀,show l+(m+(k-1))+r=l+m+r+(k-1) by omega,Nat.add_mod_right]
  have he := at_zero hk hl hr (shift_has.mpr h₀) (shift_has.mpr h₂)
  rw [shift_opt h₀,shift_opt h₁,shift_opt h₂] at he
  exact he

theorem table_convex {A : Table} {u v z : Nat} (hk : 3 ≤ k)
    (ha : Exact w k a b A) (hl : l < k) (hr : r < k)
    (hu : A l m r = some u) (hv : A l (m+(k-1)) r = some v)
    (hz : A l (m+2*(k-1)) r = some z) : 2*v ≤ u+z := by
  obtain ⟨h₀,rfl⟩ := (ha _ _ _ hl hr _).mp hu
  obtain ⟨_,rfl⟩ := (ha _ _ _ hl hr _).mp hv
  obtain ⟨h₂,rfl⟩ := (ha _ _ _ hl hr _).mp hz
  exact forest_convex hk hl hr h₀ h₂

end KaryAlphabetic.V6
