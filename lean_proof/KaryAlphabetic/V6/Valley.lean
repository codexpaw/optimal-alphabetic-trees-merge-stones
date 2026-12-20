import KaryAlphabetic.V6.Order
import KaryAlphabetic.V6.Optimal
namespace KaryAlphabetic.V6.Valley
open List OTree

def rises (x : Nat) : List Nat → Bool
  | [] => true
  | y::ys => if x ≤ y then rises y ys else false

theorem rises_iff (x : Nat) (xs : List Nat) : rises x xs ↔ Ordered (x::xs) := by
  induction xs generalizing x with
  | nil => simp [rises,Ordered]
  | cons y ys ih =>
    simp only [rises, Bool.ite_eq_true_distrib,ih,Ordered,pairwise_cons]
    constructor
    · intro h
      split at h
      · exact ⟨by intro z hz; rcases mem_cons.mp hz with rfl|hz
                  · assumption
                  · exact Nat.le_trans (by assumption : x ≤ y) (h.1 z hz),h⟩
      · contradiction
    · rintro ⟨hx,hy⟩
      rw [ite_eq_left (hx y (by simp))]
      exact hy

def arms (L : List Nat) (x : Nat) : List Nat → Option (List Nat × List Nat)
  | [] => some (x::L,[])
  | y::ys =>
    if y ≤ x then arms (x::L) y ys
    else if rises y ys then some (x::L,y::ys) else none

theorem arms_ok (L : List Nat) (x : Nat) (xs : List Nat) (h : Ordered (x::L))
    {p : List Nat × List Nat} (he : arms L x xs = some p) :
    Ordered p.1 ∧ Ordered p.2 ∧ L.reverse ++ x::xs = p.1.reverse ++ p.2 := by
  induction xs generalizing x L with
  | nil =>
    simp [arms] at he
    subst p
    exact ⟨h,by simp [Ordered],by simp⟩
  | cons y ys ih =>
    rw [arms] at he
    split at he
    · have hh : Ordered (y::x::L) := by
        apply pairwise_cons.mpr
        refine ⟨?_,h⟩
        intro z hz
        rcases mem_cons.mp hz with rfl|hz
        · assumption
        · exact Nat.le_trans (by assumption : y ≤ x) ((pairwise_cons.mp h).1 _ hz)
      simpa using ih _ _ hh he
    · split at he
      · have hh := (rises_iff y ys).mp (by assumption)
        cases he
        exact ⟨h,hh,by simp⟩
      · contradiction

def quick (xs : List Nat) (k : Nat) : Option Nat :=
  match xs with
  | [] => none
  | x::ys =>
    match arms [] x ys with
    | none => none
    | some (L,R) => some (huffman (mergeSorted L R) k)

theorem quick_correct (xs : List Nat) (k c : Nat) (hk : 3 ≤ k)
    (hn : xs.length % (k-1)=1) (h : quick xs k = some c) : Best xs k c := by
  cases xs with
  | nil => contradiction
  | cons x ys =>
    rw [quick] at h
    cases he : arms [] x ys with
    | none => rw [he] at h; contradiction
    | some p =>
      obtain ⟨L,R⟩ := p
      obtain ⟨hl,hr,hx⟩ := arms_ok [] x ys (by simp [Ordered]) he
      change x::ys = L.reverse++R at hx
      rw [he] at h
      have hc : huffman (mergeSorted L R) k = c := Option.some.inj h
      have perm : mergeSorted L R ~ L++R := merge_perm_append _
      have px : mergeSorted L R ~ x::ys := by
        rw [hx]; exact perm.trans ((reverse_perm _).symm.append_right _)
      have opt := huffman_ok hk (sorted hl hr) (by rwa [px.length_eq])
      rw [hc] at opt
      have lower : ∀ t, Realizes (x::ys) k t → c ≤ t.weightedDepth 0 := by
        intro t ht
        obtain ⟨h1,h2,H,_,hb,heq⟩ := leaf_facts k (by omega) t 0 ht.1
        exact (opt.perm px).2 _ ⟨_,by rw [h1,ht.2],⟨H,hb,heq⟩,h2⟩
      obtain ⟨t,hf,ht,hle⟩ := ordered_tree (by omega : 2 ≤ k) hl hr (opt.perm perm).1
      have hv : Realizes (x::ys) k t := ⟨hf,ht.trans hx.symm⟩
      have eq := Nat.le_antisymm hle (lower t hv)
      exact ⟨⟨t,hv,(mergeCost_eq_weightedDepth _).trans eq,eq⟩,
        fun u hu => ⟨by rw [mergeCost_eq_weightedDepth];exact lower u hu,lower u hu⟩⟩

theorem arms_rising (L : List Nat) (x : Nat) (xs : List Nat) (h : Ordered xs) :
    ∃ p, arms L x xs = some p := by
  induction xs generalizing L x with
  | nil => exact ⟨_,rfl⟩
  | cons y ys ih =>
    rw [arms]
    split
    · exact ih _ _ (pairwise_cons.mp h).2
    · rw [ite_eq_left ((rises_iff _ _).mpr h)]
      exact ⟨_,rfl⟩

theorem arms_valley (L : List Nat) (x : Nat) (xs R : List Nat) (h : Desc (x::xs)) (hr : Ordered R) :
    ∃ p, arms L x (xs++R) = some p := by
  induction xs generalizing L x with
  | nil => exact arms_rising _ _ _ hr
  | cons y ys ih =>
    have hy : y ≤ x := (pairwise_cons.mp h).1 _ (by simp)
    rw [cons_append,arms,ite_eq_left hy]
    exact ih _ _ (pairwise_cons.mp h).2

theorem quick_complete {L R : List Nat} (k : Nat) (hl : Desc L) (hr : Ordered R)
    (hn : L++R ≠ []) : ∃ c, quick (L++R) k = some c := by
  have go : ∀ x xs, (∃ p, arms [] x xs = some p) → ∃ c, quick (x::xs) k = some c := by
    rintro x xs ⟨⟨l,r⟩,he⟩
    rw [quick,he]
    exact ⟨_,rfl⟩
  cases L with
  | cons x xs => exact go _ _ (arms_valley [] x xs R hl hr)
  | nil =>
    cases R with
    | nil => contradiction
    | cons x xs => exact go _ _ (arms_rising [] x xs (pairwise_cons.mp hr).2)

end KaryAlphabetic.V6.Valley
