import KaryAlphabetic.Basic

namespace KaryAlphabetic.V6.Valley
open List OTree
abbrev Pair := Nat × Nat
abbrev depths {α : Type} (ts : List (α × Nat)) := ts.map Prod.snd
abbrev labels {α : Type} (ts : List (α × Nat)) := ts.map Prod.fst
def price (ts : List Pair) := (ts.map (fun q => q.1*q.2)).sum
def slots (k H : Nat) (ds : List Nat) := (ds.map (fun d => k^(H-d))).sum
def Packed (k : Nat) (ds : List Nat) :=
  ∃ H, (∀ d ∈ ds, d ≤ H) ∧ slots k H ds = k^H

variable {k d n H : Nat} {ds es : List Nat}

theorem Packed.perm (h : Packed k ds) (p : ds ~ es) : Packed k es := by
  obtain ⟨H,hb,hc⟩ := h
  exact ⟨H,fun _ hm => hb _ (p.symm.subset hm),
    ((p.map (fun d => k^(H-d))).sum_nat).symm.trans hc⟩

theorem scale (k H t : Nat) (ds : List Nat) (h : ∀ d ∈ ds, d ≤ H) :
    slots k (H+t) ds = slots k H ds * k^t := by
  induction ds with
  | nil => simp [slots]
  | cons a ds ih =>
    have ha := h a (by simp)
    have ht := ih (fun _ hx => h _ (mem_cons_of_mem _ hx))
    simp only [slots,map_cons,sum_cons, Nat.add_mul] at ht ⊢
    rw [ht,show H+t-a=H-a+t by omega,Nat.pow_add]

theorem Packed.eq (hk : 2 ≤ k) (h : Packed k ds) (hb : ∀ d ∈ ds, d ≤ H) :
    slots k H ds = k^H := by
  obtain ⟨u,hu,he⟩ := h
  have h1 := scale k H u ds hb
  have h2 := scale k u H ds hu
  rw [Nat.add_comm u H,he,h1,Nat.mul_comm (k^u)] at h2
  exact Nat.mul_right_cancel (Nat.pow_pos (by omega)) h2

theorem Packed.contract (hk : 2 ≤ k) (h : Packed k (replicate k (d+1) ++ ds)) :
    Packed k (d :: ds) := by
  obtain ⟨H,hb,he⟩ := h
  have hd := hb (d+1) (by simp;omega)
  refine ⟨H,by simp only [mem_append] at hb; grind,?_⟩
  simp only [slots,map_append,map_replicate,sum_append,sum_replicate_nat,map_cons,sum_cons] at he ⊢
  rw [show H-d=H-(d+1)+1 by omega,Nat.pow_succ']
  exact he

theorem Packed.split (h : Packed k (d :: ds)) :
    Packed k (replicate k (d+1) ++ ds) := by
  obtain ⟨H,hb,he⟩ := h
  have hd := hb d (by simp)
  have h' := scale k H 1 (d::ds) hb
  rw [he, ← Nat.pow_add] at h'
  refine ⟨H+1,?_,?_⟩
  · intro i hi
    rcases mem_append.mp hi with h|h
    · have := eq_of_mem_replicate h
      omega
    · have := hb i (mem_cons_of_mem _ h)
      omega
  · simp only [slots,map_append,map_replicate,sum_append,sum_replicate_nat,map_cons,sum_cons] at h' ⊢
    rw [show H+1-d=H+1-(d+1)+1 by omega,Nat.pow_succ'] at h'
    exact h'

theorem deep_count (hk : 2 ≤ k) (hn : 0 < n) (hs : ∀ x ∈ ds, x < d)
    (hp : Packed k (replicate n d ++ ds)) (ht : 1 < n+ds.length) : 0 < d ∧ k ≤ n := by
  have he := hp.eq hk (H:=d) (by
    intro i hi
    rcases mem_append.mp hi with h|h
    · exact Nat.le_of_eq (eq_of_mem_replicate h)
    · exact Nat.le_of_lt (hs i h))
  have hm : n + slots k d ds = k^d := by
    simpa [slots] using he
  have hd : 0 < d := by
    cases d with
    | zero =>
      cases ds with
      | nil => simp at ht hm;omega
      | cons x xs => exact absurd (hs x (by simp)) (Nat.not_lt_zero _)
    | succ => omega
  have hv : k ∣ slots k d ds := by
    clear ht hp he hm
    induction ds with
    | nil => simp [slots]
    | cons x xs ih =>
      have hh := hs x (by simp)
      have h' := ih (fun i hi => hs i (mem_cons_of_mem _ hi))
      change k ∣ k^(d-x)+slots k d xs
      apply Nat.dvd_add _ h'
      rw [show d-x=d-x-1+1 by omega,Nat.pow_succ']
      exact Nat.dvd_mul_right _ _
  refine ⟨hd,Nat.le_of_dvd hn ((Nat.dvd_add_iff_left hv).mpr ?_)⟩
  rw [hm,show d=d-1+1 by omega,Nat.pow_succ']
  exact Nat.dvd_mul_right _ _

mutual
  def leavesAt : OTree → Nat → List Pair
    | .leaf x, d => [(x,d)]
    | .node cs, d => branchesAt cs (d+1)
  def branchesAt : List OTree → Nat → List Pair
    | [], _ => []
    | t::ts, d => leavesAt t d ++ branchesAt ts d
end

mutual
  theorem leaf_facts (k : Nat) (hk : 2 ≤ k) : ∀ (t : OTree) (d : Nat), IsFullK k t →
      labels (leavesAt t d) = t.leaves ∧ price (leavesAt t d) = t.weightedDepth d ∧
      ∃ H, d ≤ H ∧ (∀ i ∈ depths (leavesAt t d), i ≤ H) ∧
        slots k H (depths (leavesAt t d)) = k^(H-d)
    | leaf x,d,_ => by
      refine ⟨rfl,by simp [leavesAt,price,weightedDepth],d,by omega,?_,?_⟩ <;>
        simp [leavesAt,depths,slots]
    | node cs,d,⟨hn,hf⟩ => by
      obtain ⟨h1,h2,H,hd,h3,h4⟩ := branch_facts k hk cs (d+1) hf
      refine ⟨h1,h2,H,by omega,h3,?_⟩
      rw [leavesAt,h4,hn,show H-d=H-(d+1)+1 by omega,Nat.pow_succ']
  theorem branch_facts (k : Nat) (hk : 2 ≤ k) : ∀ (cs : List OTree) (d : Nat), IsFullKList k cs →
      labels (branchesAt cs d) = leavesList cs ∧ price (branchesAt cs d) = weightedDepthList cs d ∧
      ∃ H, d ≤ H ∧ (∀ i ∈ depths (branchesAt cs d), i ≤ H) ∧
        slots k H (depths (branchesAt cs d)) = cs.length*k^(H-d)
    | [],d,_ => by
      refine ⟨rfl,rfl,d,by omega,?_,?_⟩ <;> simp [branchesAt,depths,slots]
    | t::ts,d,⟨ht,hs⟩ => by
      obtain ⟨h1,h2,H,hd,h3,h4⟩ := leaf_facts k hk t d ht
      obtain ⟨g1,g2,G,gd,g3,g4⟩ := branch_facts k hk ts d hs
      refine ⟨?_,?_,H+G,by omega,?_,?_⟩
      · unfold labels at h1 g1; rw [branchesAt,leavesList,labels,map_append,h1,g1]
      · rw [branchesAt,weightedDepthList,← h2,← g2];simp [price]
      · intro i hi
        simp only [branchesAt,depths,map_append,mem_append] at hi
        rcases hi with h|h
        · exact Nat.le_trans (h3 i h) (by omega)
        · exact Nat.le_trans (g3 i h) (by omega)
      · have hx := scale k H G _ h3
        have hy := scale k G H _ g3
        rw [h4,← Nat.pow_add, show H-d+G=H+G-d by omega] at hx
        rw [Nat.add_comm G H,g4,Nat.mul_assoc,← Nat.pow_add, show G-d+H=H+G-d by omega] at hy
        rw [branchesAt,depths,map_append,length_cons,Nat.succ_mul,Nat.add_comm (ts.length*_)]
        unfold slots at *
        rw [map_append,sum_append,hx,hy]
end

end KaryAlphabetic.V6.Valley
