import KaryAlphabetic.V6.Queue
namespace KaryAlphabetic.V6.Valley
open List OTree

def Desc (ds : List Nat) := ds.Pairwise (· ≥ ·)
def Peak (ds : List Nat) := ∃ L R, ds = L.reverse ++ R ∧ Desc L ∧ Desc R
variable {k d : Nat} {ds : List Nat}

theorem run_max (h : Desc ds) (hb : ∀ i ∈ ds, i ≤ d) :
    ∃ n r, ds = replicate n d ++ r ∧ Desc r ∧ ∀ i ∈ r, i < d := by
  induction ds with
  | nil => exact ⟨0,[],rfl,by simp [Desc],by simp⟩
  | cons a as ih =>
    obtain ⟨ha,ht⟩ := pairwise_cons.mp h
    by_cases e : a=d
    · obtain ⟨n,r,he,hr,hb'⟩ := ih ht (fun _ hm => hb _ (mem_cons_of_mem _ hm))
      exact ⟨n+1,r,by rw [he,e,replicate_succ,cons_append],hr,hb'⟩
    · refine ⟨0,a::as,rfl,h,?_⟩
      have := hb a (by simp)
      intro i hi
      rcases mem_cons.mp hi with rfl|hi
      · omega
      · have := ha i hi;omega

theorem peel (hk : 2 ≤ k) (h : Peak ds) (hp : Packed k ds) (hn : 1 < ds.length) :
    ∃ L d R, ds = L ++ (replicate k (d+1) ++ R) ∧
      Peak (L++d::R) ∧ Packed k (L++d::R) := by
  obtain ⟨A,B,rfl,ha,hb⟩ := h
  obtain ⟨D,r,hmax,hm⟩ := deepest hk hn hp
  obtain ⟨u,L,el,hl,hL⟩ := run_max ha (d:=D+1) (fun i hi => hm i (by simp [hi]))
  obtain ⟨v,R,er,hr,hR⟩ := run_max hb (d:=D+1) (fun i hi => hm i (by simp [hi]))
  have eq : A.reverse++B = L.reverse++(replicate (u+v) (D+1)++R) := by
    rw [el,er,reverse_append,reverse_replicate,← replicate_append_replicate]
    simp only [append_assoc]
  have h0 : D+1 ∈ A.reverse++B := hmax.subset (by simp;omega)
  have hn' : 0 < u+v := by
    rw [eq] at h0
    rcases mem_append.mp h0 with hi|hi
    · have := hL _ (mem_reverse.mp hi);omega
    rcases mem_append.mp hi with hi|hi
    · by_cases he : u+v = 0
      · simp [he] at hi
      · omega
    · have := hR _ hi;omega
  have hperm : (A.reverse++B) ~ replicate (u+v) (D+1) ++ (L.reverse++R) := by
    rw [eq,← append_assoc,← append_assoc]
    exact perm_append_comm.append_right _
  have hk' := (deep_count hk hn'
    (ds:=L.reverse++R) (by
      intro i hi
      rcases mem_append.mp hi with hi|hi
      · exact hL i (mem_reverse.mp hi)
      · exact hR i hi)
    (hp.perm hperm) (by rw [hperm.length_eq] at hn;simpa using hn : 1 < u+v+(L.reverse++R).length)).2
  let rest := replicate (u+v-k) (D+1) ++ R
  have he : A.reverse++B = L.reverse++(replicate k (D+1)++rest) := by
    unfold rest
    rw [← append_assoc (replicate ..),replicate_append_replicate,Nat.add_sub_of_le hk',eq]
  refine ⟨L.reverse,D,rest,he,?_,?_⟩
  · refine ⟨D::L,rest,by simp, pairwise_cons.mpr ⟨?_,hl⟩,?_⟩
    · intro i hi; have := hL i hi;omega
    · refine pairwise_append.mpr ⟨pairwise_replicate.mpr (.inr (Nat.le_refl _)),hr,?_⟩
      intro i hi j hj
      have := eq_of_mem_replicate hi
      have := hR j hj
      omega
  · rw [he,← append_assoc] at hp
    have ht := hp.perm ((perm_append_comm (l₁:=L.reverse) (l₂:=replicate k (D+1))).append_right rest)
    rw [append_assoc] at ht
    exact (ht.contract hk).perm perm_middle.symm

abbrev Forest := List (OTree × Nat)
def cost (ts : Forest) := (ts.map fun p => p.1.weightedDepth p.2).sum
theorem cost_join (U V : Forest) : cost (U++V) = cost U + cost V := by simp [cost]

theorem sameDepth (U : Forest) (h : depths U = replicate U.length d) :
    cost U = weightedDepthList (labels U) d := by
  induction U with
  | nil => rfl
  | cons p U ih =>
    simp only [depths,map_cons,length_cons,replicate_succ,cons.injEq] at h
    change p.1.weightedDepth p.2+cost U = p.1.weightedDepth d+weightedDepthList (labels U) d
    rw [h.1,ih h.2]

theorem assemble (hk : 2 ≤ k) (U : Forest)
    (hf : IsFullKList k (labels U)) (hp : Packed k (depths U)) (hm : Peak (depths U)) :
    ∃ t, IsFullK k t ∧ t.leaves = leavesList (labels U) ∧ t.weightedDepth 0 = cost U := by
  by_cases hn : 1 < U.length
  · obtain ⟨L,d,R,he,hpeak,hpack⟩ := peel hk hm hp (by simpa [depths])
    obtain ⟨P,T,rfl,hP,hT⟩ := map_eq_append_iff.mp he
    obtain ⟨G,S,rfl,hG,hS⟩ := map_eq_append_iff.mp hT
    have hg : G.length=k := by simpa using congrArg List.length hG
    simp only [labels,map_append,isFullKList_append] at hf
    let t := node (labels G)
    have ht : t.IsFullK k := ⟨by simpa [labels] using hg,hf.2.1⟩
    let V := P++(t,d)::S
    have hv : V.length < (P++(G++S)).length := by simp [V];omega
    have heq : depths V = L++d::R := by simp [depths,V,hP,hS]
    obtain ⟨u,hu,hl,hc⟩ := assemble hk V
      (by simp only [labels,V,map_append,map_cons,isFullKList_append,IsFullKList]
          exact ⟨hf.1,ht,hf.2.2⟩)
      (heq.symm ▸ hpack) (heq.symm ▸ hpeak)
    refine ⟨u,hu,?_,?_⟩
    · rw [hl]; simp [V,labels,leavesList_append,leavesList,t,leaves]
    · have hcost := sameDepth (d:=d+1) G (by rw [hg];exact hG)
      rw [hc,cost_join,cost_join,cost_join,hcost]
      rfl
  · cases U with
    | nil =>
      obtain ⟨H,_,he⟩ := hp
      have := Nat.pow_pos (n:=H) (by omega : 0 < k)
      simp [slots,depths] at he;omega
    | cons p U =>
      have hu : U=[] := eq_nil_of_length_eq_zero (by simp only [length_cons] at hn;omega)
      subst U
      obtain ⟨H,hb,he⟩ := hp
      simp [slots,depths] at he hb
      have h := (Nat.pow_le_pow_iff_right (show 1 < k by omega)).mp (Nat.le_of_eq he.symm)
      exact ⟨p.1,hf.1,by simp [labels,leavesList],by simp [cost,show p.2=0 by omega]⟩
termination_by U.length
decreasing_by subst_vars; simp [V] at *; omega

def Assigned (L R : List Nat) (ts : List Pair) :=
  ∃ U V : List Pair, labels U = L ∧ labels V = R ∧ Desc (depths U) ∧ Desc (depths V) ∧
    (depths U++depths V) ~ depths ts ∧ price U + price V ≤ price ts

theorem Assigned.swap {L R ts} (h : Assigned L R ts) : Assigned R L ts := by
  obtain ⟨U,V,e1,e2,h1,h2,h3,h4⟩ := h
  exact ⟨V,U,e2,e1,h2,h1,perm_append_comm.trans h3,by omega⟩

theorem assign_head {x : Nat} {L R : List Nat} {ts : List Pair}
    (hw : labels ts ~ (x::L)++R) (hx : ∀ y ∈ L++R, x ≤ y)
    (ih : ∀ us : List Pair, labels us ~ L++R → Assigned L R us) :
    Assigned (x::L) R ts := by
  cases he : (depths ts).max? with
  | none =>
    have h := max?_eq_none_iff.mp he
    simp [depths] at h
    simp [h,labels] at hw
  | some j =>
    obtain ⟨hj,hmax⟩ := max?_eq_some_iff.mp he
    obtain ⟨us,hw',hd,hc⟩ := pluck hw hx hj hmax
    obtain ⟨U,V,h1,h2,h3,h4,h5,h6⟩ := ih us hw'
    refine ⟨(x,j)::U,V,by rw [← h1];rfl,h2,pairwise_cons.mpr ⟨?_,h3⟩,h4,
      (h5.cons _).trans hd,?_⟩
    · intro i hi
      exact hmax _ (hd.subset (mem_cons_of_mem _ (h5.subset (mem_append_left _ hi))))
    · change x*j+price U+price V ≤ _
      omega

theorem assign (L R : List Nat) (ts : List Pair) (hL : Ordered L) (hR : Ordered R)
    (hw : labels ts ~ L++R) : Assigned L R ts := by
  cases L with
  | nil =>
    cases R with
    | nil =>
      have ht : labels ts=[] := hw.eq_nil
      simp [labels] at ht
      exact ⟨[],[],rfl,rfl,by simp [Desc,depths],by simp [Desc,depths],by simp [ht,depths],
        by simp [ht,price]⟩
    | cons y ys =>
      apply Assigned.swap
      apply assign_head (hw.trans perm_append_comm)
      · simpa using (pairwise_cons.mp hR).1
      · exact fun us hu => assign ys [] us (pairwise_cons.mp hR).2 hL hu
  | cons x xs =>
    obtain ⟨h1,h2⟩ := pairwise_cons.mp hL
    cases R with
    | nil =>
      apply assign_head hw
      · simpa using h1
      · exact fun us hu => assign xs [] us h2 hR hu
    | cons y ys =>
      obtain ⟨h3,h4⟩ := pairwise_cons.mp hR
      by_cases he : x ≤ y
      · apply assign_head hw
        · intro i hi
          rcases mem_append.mp hi with h|h
          · exact h1 _ h
          · rcases mem_cons.mp h with rfl|h
            · exact he
            · exact Nat.le_trans he (h3 _ h)
        · exact fun us hu => assign xs (y::ys) us h2 hR hu
      · apply Assigned.swap
        apply assign_head (hw.trans perm_append_comm)
        · intro i hi
          rcases mem_append.mp hi with h|h
          · exact h3 _ h
          · rcases mem_cons.mp h with rfl|h
            · omega
            · have := h1 _ h;omega
        · exact fun us hu => assign ys (x::xs) us h4 hL hu
termination_by L.length + R.length
decreasing_by all_goals subst_vars; simp <;> omega

def plant (ts : List Pair) : Forest := ts.map fun p => (leaf p.1,p.2)
theorem planted (k : Nat) (ts : List Pair) :
    IsFullKList k (labels (plant ts)) ∧ leavesList (labels (plant ts)) = labels ts ∧
    depths (plant ts) = depths ts ∧ cost (plant ts) = price ts := by
  induction ts with
  | nil => exact ⟨trivial,rfl,rfl,rfl⟩
  | cons p ts ih =>
    simp [plant,labels,depths,cost,price,IsFullKList,IsFullK,leavesList,leaves,
      weightedDepth,Function.comp_def] at ih ⊢
    exact ih

theorem ordered_tree {L R : List Nat} {c : Nat} (hk : 2 ≤ k) (hL : Ordered L)
    (hR : Ordered R) (hc : Code k (L++R) c) :
    ∃ t, IsFullK k t ∧ t.leaves = L.reverse++R ∧ t.weightedDepth 0 ≤ c := by
  obtain ⟨ts,hw,hp,he⟩ := hc
  obtain ⟨U,V,h1,h2,h3,h4,h5,h6⟩ := assign L R ts hL hR hw
  let xs := U.reverse++V
  have hx : depths xs = (depths U).reverse++depths V := by simp [xs,depths]
  have hpk : Peak (depths xs) := ⟨_,_,hx,h3,h4⟩
  have hc' : Packed k (depths xs) := by
    rw [hx]
    exact hp.perm (h5.symm.trans ((reverse_perm _).symm.append_right _))
  obtain ⟨hf,hl,hd,hc''⟩ := planted k xs
  obtain ⟨t,ht,hv,hcost⟩ := assemble hk (plant xs) hf (hd.symm ▸ hc') (hd.symm ▸ hpk)
  refine ⟨t,ht,?_,?_⟩
  · rw [hv,hl,← h1,← h2]; simp [xs,labels]
  · have heq : price xs = price U+price V := by
      unfold price xs
      rw [map_append,map_reverse,sum_append, (reverse_perm _).sum_nat]
    omega
end KaryAlphabetic.V6.Valley
