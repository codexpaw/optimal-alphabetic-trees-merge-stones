import KaryAlphabetic.EndToEnd
/-! Executable Cartesian kernel. An impossible entry is none, even for all-zero inputs. -/
namespace KaryAlphabetic.V6
open OTree
abbrev Table := Nat → Nat → Nat → Option Nat
def Cell (w : Nat → Nat) (k a b l m r : Nat) (v : Option Nat) :=
  ∀ c, v = some c ↔ HasForest w k a b l m r ∧ c = optForest w k a b l m r

def Exact (w : Nat → Nat) (k a b : Nat) (t : Table) :=
  ∀ l m r, l < k → r < k → Cell w k a b l m r (t l m r)

def combine (u : Option Nat) (x : Nat) (v : Option Nat) : List Nat :=
  match u,v with
  | some a, some b => [a+x+b]
  | _, _ => []

def down (A B : Table) (k x l m r : Nat) : List Nat :=
  ((List.range m).flatMap fun i =>
    combine (A l i 0) 0 (B 0 (m-1-i) r)) ++
  ((List.range m).flatMap fun i =>
    (List.range k).flatMap fun u =>
      combine (A l i u) x (B (k-1-u) (m-1-i) r)) ++
  ((List.range l).flatMap fun t =>
    combine (A t 0 0) x (B (l-1-t) m r)) ++
  ((List.range r).flatMap fun t =>
    combine (A l m t) x (B 0 0 (r-1-t)))

def expand (W : Nat) : Option Nat → List Nat
  | none => []
  | some a => [W+a]

variable {w : Nat → Nat} {k a b p l m r : Nat} {A B : Table}
theorem mem_combine {i j s t x c : Nat} {u v : Option Nat}
    (hu : Cell w k a p l i s u) (hv : Cell w k (p+1) b t j r v) :
    c ∈ combine u x v ↔ HasForest w k a p l i s ∧ HasForest w k (p+1) b t j r ∧
      c = optForest w k a p l i s + x + optForest w k (p+1) b t j r := by
  have aux : c ∈ combine u x v ↔ ∃ y z, u = some y ∧ v = some z ∧ c = y+x+z := by
    cases u <;> cases v <;> simp [combine]
  simp only [aux, hu _, hv _]
  constructor
  · rintro ⟨y,z,⟨hy,rfl⟩,⟨hz,rfl⟩,rfl⟩
    exact ⟨hy,hz,rfl⟩
  · rintro ⟨i',j',rfl⟩
    exact ⟨_,_,⟨i',rfl⟩,⟨j',rfl⟩,rfl⟩

theorem mem_expand {u : Option Nat} {W c : Nat} (hu : Cell w k a b 0 m 0 u) :
    c ∈ expand W u ↔ HasForest w k a b 0 m 0 ∧ c = W + optForest w k a b 0 m 0 := by
  have aux : c ∈ expand W u ↔ ∃ y, u = some y ∧ c = W+y := by
    cases u <;> simp [expand]
  simp only [aux, hu _]
  constructor
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,⟨h,rfl⟩,rfl⟩

/-- A move to the two children, excluding local expansion. -/
def Child (w : Nat → Nat) (k a b p l m r c : Nat) : Prop :=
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


theorem mem_down (ha : Exact w k a p A) (hb : Exact w k (p+1) b B)
    (hl : l < k) (hr : r < k) (c : Nat) :
    c ∈ down A B k (w p) l m r ↔ Child w k a b p l m r c := by
  simp only [down, List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · rintro (((⟨i,hi,h⟩ | ⟨i,hi,u,hu,h⟩) | ⟨t,ht,h⟩) | ⟨t,ht,h⟩)
    · have h' := (mem_combine (ha l i 0 hl (by omega))
         (hb 0 (m-1-i) r (by omega) hr)).mp h
      simp only [Nat.add_zero] at h'
      exact .inl ⟨by omega,i,_,show i+(m-1-i)=m-1 by omega,h'⟩
    · have h' := (mem_combine (ha l i u hl hu)
         (hb (k-1-u) (m-1-i) r (by omega) hr)).mp h
      exact .inr (.inl ⟨by omega,i,m-1-i,u,k-1-u,by omega,by omega,h'⟩)
    · exact .inr (.inr (.inl ⟨t,ht,(mem_combine (ha t 0 0 (by omega) (by omega))
         (hb (l-1-t) m r (by omega) hr)).mp h⟩))
    · exact .inr (.inr (.inr ⟨t,ht,(mem_combine (ha l m t hl (by omega))
         (hb 0 0 (r-1-t) (by omega) (by omega))).mp h⟩))
  · rintro (⟨hm,i,j,hij,h⟩ | ⟨hm,i,j,u,v,hij,huv,h⟩ | ⟨t,ht,h⟩ | ⟨t,ht,h⟩)
    · refine .inl (.inl (.inl ⟨i,by omega,?_⟩))
      rw [show m-1-i=j by omega, mem_combine (ha l i 0 hl (by omega)) (hb 0 j r (by omega) hr), Nat.add_zero]
      exact h
    · refine .inl (.inl (.inr ⟨i,by omega,u,by omega,?_⟩))
      rw [show m-1-i=j by omega,show k-1-u=v by omega]
      exact (mem_combine (ha l i u hl (by omega)) (hb v j r (by omega) hr)).mpr h
    · exact .inl (.inr ⟨t,ht,(mem_combine (ha t 0 0 (by omega) (by omega))
         (hb (l-1-t) m r (by omega) hr)).mpr h⟩)
    · exact .inr ⟨t,ht,(mem_combine (ha l m t hl (by omega))
         (hb 0 0 (r-1-t) (by omega) (by omega))).mpr h⟩

theorem root_bounds (hk : 2 ≤ k) (hf : HasForest w k a b l m r) :
    l+m+r ≤ b-a ∧ (l+m+r = 0 → b ≤ a) := by
  obtain ⟨L,M,R,hL,hM,hR,hl,hm,hr,he⟩ := hf
  have hh : IsFullKList k (L++M++R) := by
    rw [isFullKList_append,isFullKList_append]
    exact ⟨⟨hL,hM⟩,hR⟩
  have e : leavesList (L++M++R) = slice w a (b-a) := by
    rw [leavesList_append,leavesList_append]
    exact he
  have hb := leavesList_length_ge_length hk (L++M++R) hh
  rw [e,slice_length, List.length_append,List.length_append] at hb
  refine ⟨by omega,fun h => ?_⟩
  have h0 : L++M++R = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_append,hl,hm,hr,h])
  have h1 := congrArg List.length e
  rw [h0,leavesList,slice_length,List.length_nil] at h1
  omega

theorem impossible (h : ¬ HasForest w k a b l m r) : Cell w k a b l m r none := by
  intro c
  simp [h]

theorem minimize (hk : 2 ≤ k) (hap : a ≤ p) (hpb : p < b) (xs : List Nat)
    (sound : ∀ c, c ∈ xs → dpTransitionCost w k a b p l m r c)
    (tight : HasForest w k a b l m r → optForest w k a b l m r ∈ xs) :
    Cell w k a b l m r xs.min? := by
  intro c
  rw [List.min?_eq_some_iff]
  have H := fun y h => cartesian_dp_sound w k a b p l m r y hk hap hpb (sound y h)
  constructor
  · rintro ⟨hc,hmin⟩
    obtain ⟨hf,hle⟩ := H c hc
    exact ⟨hf,Nat.le_antisymm (hmin _ (tight hf)) hle⟩
  · rintro ⟨hf,rfl⟩
    exact ⟨tight hf,fun y h => (H y h).2⟩

end KaryAlphabetic.V6
