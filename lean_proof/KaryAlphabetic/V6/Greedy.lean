import KaryAlphabetic.V6.Kraft
namespace KaryAlphabetic.V6.Valley
open List

variable {k x d c : Nat} {xs ys g r ds : List Nat} {ts : List Pair}

theorem remove_weight (hp : labels ts ~ x :: xs) :
    ∃ j U, labels U ~ xs ∧ (j :: depths U) ~ depths ts ∧ price ts = x*j+price U := by
  have h := hp.symm.subset (show x ∈ x::xs by simp)
  obtain ⟨⟨w,j⟩,hm,he⟩ := mem_map.mp h
  change w=x at he
  subst w
  obtain ⟨a,b,rfl⟩ := mem_iff_append.mp hm
  refine ⟨j,a++b,?_,?_,?_⟩
  · simp only [labels,map_append,map_cons] at hp ⊢
    exact (perm_middle.symm.trans hp).cons_inv
  · simp only [depths,map_append,map_cons]
    exact perm_middle.symm
  · simp [price];omega

theorem pluck (hp : labels ts ~ x :: xs) (hx : ∀ y ∈ xs, x ≤ y)
    (hd : d ∈ depths ts) (hmax : ∀ i ∈ depths ts, i ≤ d) :
    ∃ U, labels U ~ xs ∧ (d :: depths U) ~ depths ts ∧ x*d+price U ≤ price ts := by
  obtain ⟨j,T,h1,h2,h3⟩ := remove_weight hp
  by_cases h : j = d
  · subst j; exact ⟨T,h1,h2,by omega⟩
  have hj := hmax j (h2.subset (by simp))
  have hm : d ∈ depths T := by simpa [Ne.symm h] using h2.symm.subset hd
  obtain ⟨⟨y,i⟩,hmem,he⟩ := mem_map.mp hm
  change i=d at he
  subst i
  have hy := hx y (h1.subset (mem_map.mpr ⟨_,hmem,rfl⟩))
  obtain ⟨a,b,rfl⟩ := mem_iff_append.mp hmem
  refine ⟨a++(y,j)::b,?_,?_,?_⟩
  · simpa [labels] using h1
  · refine Perm.trans ?_ h2
    simp only [depths,map_append,map_cons]
    exact (perm_middle.cons _).trans ((Perm.swap _ _ _).trans (perm_middle.symm.cons _))
  · have hle := Nat.mul_le_mul_right (d-j) hy
    have h1 := Nat.mul_le_mul_left x hj
    have h2 := Nat.mul_le_mul_left y hj
    rw [Nat.mul_sub,Nat.mul_sub] at hle
    simp [price] at h3 ⊢
    omega

theorem deepest (hk : 2 ≤ k) (ht : 1 < ds.length) (h : Packed k ds) :
    ∃ d r, (replicate k (d+1) ++ r) ~ ds ∧ ∀ i ∈ ds, i ≤ d+1 := by
  cases hz : ds.max? with
  | none =>
    rw [max?_eq_none_iff.mp hz] at ht
    contradiction
  | some j =>
    obtain ⟨hj,hmax⟩ := max?_eq_some_iff.mp hz
    let a := ds.filter (fun i => decide (i=j))
    let b := ds.filter (fun i => !decide (i=j))
    have he : a++b ~ ds := filter_append_perm _ _
    have ha : a = replicate a.length j :=
      eq_replicate_of_mem (by intro i hi;simpa using (mem_filter.mp hi).2)
    have hn : 0 < a.length := length_pos_of_mem (a:=j) (mem_filter.mpr ⟨hj,by simp⟩)
    have hb : ∀ i ∈ b, i < j := by
      intro i hi
      obtain ⟨hi,hne⟩ := mem_filter.mp hi
      simp at hne
      have := hmax i hi
      omega
    have hs := he.length_eq
    rw [length_append] at hs
    have he' : replicate a.length j ++ b ~ ds := by rwa [← ha]
    obtain ⟨hd,hk'⟩ := deep_count hk hn hb (h.perm he'.symm) (by omega)
    refine ⟨j-1,replicate (a.length-k) j++b,?_,?_⟩
    · rw [show j-1+1=j by omega,← append_assoc,replicate_append_replicate,Nat.add_sub_of_le hk']
      exact he'
    · rwa [show j-1+1=j by omega]

def Ordered (xs : List Nat) := xs.Pairwise (· ≤ ·)
def Before (g r : List Nat) := ∀ a ∈ g, ∀ b ∈ r, a ≤ b

theorem choose_group (hp : labels ts ~ g++r) (ho : Ordered g) (hb : Before g r)
    (hd : (replicate g.length d ++ ds) ~ depths ts) (hmax : ∀ i ∈ depths ts, i ≤ d) :
    ∃ U, labels U ~ r ∧ ds ~ depths U ∧ g.sum*d+price U ≤ price ts := by
  induction g generalizing ts with
  | nil =>
    simp at hp hd
    exact ⟨ts,hp,hd,by simp⟩
  | cons a g ih =>
    rw [length_cons,replicate_succ,cons_append] at hd
    obtain ⟨h1,h2⟩ := pairwise_cons.mp ho
    obtain ⟨U,hU,hD,hc⟩ := pluck hp
      (by intro y hy;rcases mem_append.mp hy with hy|hy
          · exact h1 y hy
          · exact hb _ (by simp) _ hy) (hd.subset (by simp)) hmax
    obtain ⟨V,hV,hd',hc'⟩ := ih hU h2
      (fun x hx => hb x (mem_cons_of_mem _ hx)) (hd.trans hD.symm).cons_inv
      (fun i hi => hmax i (hD.subset (mem_cons_of_mem _ hi)))
    exact ⟨V,hV,hd',by rw [sum_cons,Nat.add_mul]; omega⟩

def Code (k : Nat) (xs : List Nat) (c : Nat) :=
  ∃ ts : List Pair, labels ts ~ xs ∧ Packed k (depths ts) ∧ price ts = c
def Opt (k : Nat) (xs : List Nat) (c : Nat) :=
  Code k xs c ∧ ∀ z, Code k xs z → c ≤ z

theorem Opt.perm (h : Opt k xs c) (e : xs ~ ys) : Opt k ys c := by
  obtain ⟨⟨t,p,hc,hf⟩,lo⟩ := h
  refine ⟨⟨t,p.trans e,hc,hf⟩,?_⟩
  rintro z ⟨u,hp,hu,hz⟩
  exact lo z ⟨u,hp.trans e.symm,hu,hz⟩

theorem one (k x : Nat) : Opt k [x] 0 := by
  refine ⟨⟨[(x,0)],Perm.refl _,⟨0,?_,?_⟩,by simp [price]⟩,fun _ _ => Nat.zero_le _⟩ <;>
    simp [slots,depths]

theorem greedy (hk : 2 ≤ k) (hg : g.length = k) (ho : Ordered g) (hb : Before g r)
    (ih : Opt k (g.sum::r) c) : Opt k (g++r) (g.sum+c) := by
  constructor
  · obtain ⟨t,hw,hp,he⟩ := ih.1
    obtain ⟨j,U,h1,h2,h3⟩ := remove_weight hw
    let xs := g.map (fun x => (x,j+1))
    have h4 : labels xs = g := by simp [xs,labels,Function.comp_def]
    have h5 : depths xs = replicate k (j+1) := by
      simp [xs,depths,Function.comp_def]
      rw [← hg]; exact map_const
    have h6 : price xs = g.sum*(j+1) := by
      suffices ∀ u : List Nat, price (u.map (fun x => (x,j+1))) = u.sum*(j+1) from this _
      intro u
      induction u with
      | nil => simp [price]
      | cons a u ih =>
        simp [price,Nat.add_mul] at ih ⊢
        omega
    refine ⟨xs++U,?_,?_,?_⟩
    · unfold labels at *; rw [map_append,h4];exact Perm.append_left _ h1
    · have ha := (hp.perm h2.symm).split
      unfold depths at *;rw [map_append,h5];exact ha
    · rw [show price (xs++U)=price xs+price U by simp [price],h6,Nat.mul_succ]
      omega
  · rintro z ⟨ts,hp,hf,rfl⟩
    have ht := hp.length_eq
    simp only [labels,length_map,length_append] at ht
    obtain ⟨d,ds,hD,hmax⟩ := deepest hk (by simp [depths];omega) hf
    obtain ⟨U,hU,hV,hle⟩ := choose_group hp ho hb
      (by rw [hg];exact hD : replicate g.length (d+1) ++ ds ~ depths ts) hmax
    have hc := (hf.perm hD.symm).contract hk
    have hl := ih.2 _ ⟨(g.sum,d)::U,hU.cons _,hc.perm (hV.cons d),rfl⟩
    rw [Nat.mul_succ] at hle
    change c ≤ g.sum*d + price U at hl
    omega
end KaryAlphabetic.V6.Valley
