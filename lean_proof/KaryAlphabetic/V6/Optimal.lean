import KaryAlphabetic.V6.Eval
namespace KaryAlphabetic.V6
open OTree

def weights (xs : List Nat) (i : Nat) := xs.toArray[i]?.getD 0
theorem input_eq (xs : List Nat) : slice (weights xs) 0 xs.length = xs := by
  apply List.ext_getElem (slice_length ..)
  intro i _ hi
  rw [slice_getElem _ _ _ _ hi,Nat.zero_add]
  simp [weights, List.getElem?_eq_getElem hi]

def run (pol : Policy) (xs : List Nat) (k : Nat) : Option Nat :=
  build pol (weights xs) k xs.length 0 xs.length 0 1 0

def Realizes (xs : List Nat) (k : Nat) (t : OTree) := t.IsFullK k ∧ t.leaves = xs

def Best (xs : List Nat) (k c : Nat) : Prop :=
  (∃ t, Realizes xs k t ∧ t.mergeCost = c ∧ t.weightedDepth 0 = c) ∧
  (∀ t, Realizes xs k t → c ≤ t.mergeCost ∧ c ≤ t.weightedDepth 0)

theorem one_iff (w : Nat → Nat) (k a b : Nat) :
    HasForest w k a b 0 1 0 ↔ ∃ t, ValidTree w k a b t := by
  constructor
  · rintro ⟨L,M,R,hL,hM,hR,hl,hm,hr,he⟩
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    obtain rfl := List.eq_nil_of_length_eq_zero hr
    obtain ⟨t,rfl⟩ := List.length_eq_one_iff.mp hm
    exact ⟨t,hM.1,by simpa [boundedForestLeaves,leavesList] using he⟩
  · rintro ⟨t,h,he⟩
    exact ⟨[],[t],[],trivial,⟨h,trivial⟩,trivial,rfl,rfl,rfl,
      by simp [boundedForestLeaves,leavesList,he]⟩

theorem run_correct {pol : Policy} (hpol : Adequate pol) (xs : List Nat) (k : Nat)
    (hk : 3 ≤ k) (c : Nat) : run pol xs k = some c ↔ Best xs k c := by
  have h := build_exact (w:=weights xs) (a:=0) (b:=xs.length)
    hpol hk xs.length (by omega) (by omega) 0 1 0 (by omega) (by omega) c
  have rep : ∀ t, ValidTree (weights xs) k 0 xs.length t ↔ Realizes xs k t := by
    intro t
    simp [ValidTree,Realizes,input_eq]
  unfold run
  rw [h,one_iff]
  have hx : ∀ t, ValidTree (weights xs) k 0 xs.length t →
      optForest (weights xs) k 0 xs.length 0 1 0 = optCost (weights xs) k 0 xs.length := by
    intro t ht
    have hp := leaves_length_pos_full (by omega) t ht.1
    have hm := leaves_length_mod (by omega) t ht.1
    rw [(rep t).mp ht |>.2] at hp hm
    exact optForest_010_eq_optCost _ _ _ _ (by omega) (by omega) (by simpa using hm)
  constructor
  · rintro ⟨⟨t,ht⟩,rfl⟩
    rw [hx t ht]
    have hp := leaves_length_pos_full (by omega) t ht.1
    have hm := leaves_length_mod (by omega) t ht.1
    rw [(rep t).mp ht |>.2] at hp hm
    obtain ⟨s,hs,hc⟩ := optCost_attained (weights xs) k 0 xs.length (by omega)
      (by omega) (by simpa using hm)
    refine ⟨⟨s,(rep _).mp hs,hc,by rw [← mergeCost_eq_weightedDepth,hc]⟩,?_⟩
    intro u hu
    rw [← mergeCost_eq_weightedDepth]
    exact ⟨optCost_le _ _ _ _ u ((rep _).mpr hu),optCost_le _ _ _ _ u ((rep _).mpr hu)⟩
  · rintro ⟨⟨t,ht,rfl,_⟩,hmin⟩
    have hv := (rep t).mpr ht
    refine ⟨⟨t,hv⟩,?_⟩
    rw [hx t hv]
    have hp := leaves_length_pos_full (by omega) t ht.1
    have hm := leaves_length_mod (by omega) t ht.1
    rw [ht.2] at hp hm
    obtain ⟨s,hs,hc⟩ := optCost_attained (weights xs) k 0 xs.length (by omega)
      (by omega) (by simpa using hm)
    exact Nat.le_antisymm (hc ▸ (hmin s ((rep s).mp hs)).1) (optCost_le _ _ _ _ t hv)

theorem run_none {pol : Policy} (hpol : Adequate pol) (xs : List Nat) (k : Nat)
    (hk : 3 ≤ k) : run pol xs k = none ↔ ¬ ∃ t, Realizes xs k t := by
  have h := build_exact (w:=weights xs) (a:=0) (b:=xs.length)
    hpol hk xs.length (by omega) (by omega) 0 1 0 (by omega) (by omega)
  have main : ∀ c, run pol xs k = some c ↔ (∃ t, Realizes xs k t) ∧
      c = optForest (weights xs) k 0 xs.length 0 1 0 := by
    intro c
    unfold run
    rw [h,one_iff]
    simp [Realizes,ValidTree,input_eq]
  constructor
  · intro H ex
    have he := (main _).mpr ⟨ex,rfl⟩
    rw [H] at he
    contradiction
  · intro no
    cases he : run pol xs k with
    | none => rfl
    | some c => exact (no ((main c).mp he).1).elim

theorem run_length {pol : Policy} (hpol : Adequate pol) (xs : List Nat) (k : Nat)
    (hk : 3 ≤ k) : run pol xs k = none ↔ xs.length % (k-1) ≠ 1 := by
  rw [run_none hpol xs k hk]
  constructor
  · intro no h
    have hp : 0 < xs.length := by
      apply Nat.pos_of_ne_zero; intro he
      simp [show xs.length=0 by omega] at h
    obtain ⟨t,ht,he⟩ := exists_valid_tree (weights xs) k (by omega) xs.length 0 hp
      (by rwa [Nat.mod_eq_of_lt (show 1 < k-1 by omega)])
    exact no ⟨t,ht,by simpa [input_eq] using he⟩
  · rintro h ⟨t,hk',ht⟩
    exact h (by rw [← ht]; exact leaves_length_mod_ge3 hk t hk')

end KaryAlphabetic.V6
