import KaryAlphabetic.V6.Recovery

/-!
Executable lower convex hull, Minkowski sum, and linear-scan interpolation for V6,
proved sound and exact against `Recovery.Point` and `optForest` in Lean 4 core.
-/
namespace KaryAlphabetic.V6

abbrev Pt := Int × Nat

/-- Pure-integer linear-form dominance: `H` captures the lower boundary of `P`
for every supporting slope `(A, B)` with `0 ≤ B`. -/
def Dominates (H P : List Pt) : Prop :=
  ∀ A B : Int, 0 ≤ B → ∀ p ∈ P, ∃ q ∈ H,
    B * (q.2 : Int) + A * q.1 ≤ B * (p.2 : Int) + A * p.1

theorem Dominates.refl (P : List Pt) : Dominates P P :=
  fun _ _ _ p hp => ⟨p, hp, Int.le_refl _⟩

theorem Dominates.trans {H₁ H₂ P : List Pt}
    (h₁ : Dominates H₁ H₂) (h₂ : Dominates H₂ P) : Dominates H₁ P := by
  intro A B hB p hp
  obtain ⟨q, hq, hle1⟩ := h₂ A B hB p hp
  obtain ⟨r, hr, hle2⟩ := h₁ A B hB q hq
  exact ⟨r, hr, Int.le_trans hle2 hle1⟩

theorem Dominates.append {H₁ P₁ H₂ P₂ : List Pt}
    (h₁ : Dominates H₁ P₁) (h₂ : Dominates H₂ P₂) :
    Dominates (H₁ ++ H₂) (P₁ ++ P₂) := by
  intro A B hB p hp
  rw [List.mem_append] at hp
  rcases hp with hp | hp
  · obtain ⟨q, hq, hle⟩ := h₁ A B hB p hp
    exact ⟨q, List.mem_append_left _ hq, hle⟩
  · obtain ⟨q, hq, hle⟩ := h₂ A B hB p hp
    exact ⟨q, List.mem_append_right _ hq, hle⟩

theorem Dominates.of_subset {H P : List Pt} (h : ∀ p ∈ P, p ∈ H) : Dominates H P :=
  fun _ _ _ p hp => ⟨p, h p hp, Int.le_refl _⟩

/-- Strict lower-convex turn predicate: `(p1, p2, p3)` turns strictly counterclockwise
with strictly increasing x-coordinates. -/
def StrictTurn (p1 p2 p3 : Pt) : Prop :=
  p1.1 < p2.1 ∧ p2.1 < p3.1 ∧
  ((p2.2 : Int) - (p1.2 : Int)) * (p3.1 - p2.1) <
  ((p3.2 : Int) - (p2.2 : Int)) * (p2.1 - p1.1)

def decTurn (p1 p2 p3 : Pt) : Bool :=
  decide (((p2.2 : Int) - (p1.2 : Int)) * (p3.1 - p2.1) <
          ((p3.2 : Int) - (p2.2 : Int)) * (p2.1 - p1.1))

theorem middle_dominated {p1 p2 p3 : Pt}
    (hx1 : p1.1 < p2.1) (hx2 : p2.1 < p3.1)
    (hbad : ((p3.2 : Int) - (p2.2 : Int)) * (p2.1 - p1.1) ≤
            ((p2.2 : Int) - (p1.2 : Int)) * (p3.1 - p2.1))
    (A B : Int) (hB : 0 ≤ B) :
    B * (p1.2 : Int) + A * p1.1 ≤ B * (p2.2 : Int) + A * p2.1 ∨
    B * (p3.2 : Int) + A * p3.1 ≤ B * (p2.2 : Int) + A * p2.1 := by
  by_cases h1 : B * (p1.2 : Int) + A * p1.1 ≤ B * (p2.2 : Int) + A * p2.1
  · exact .inl h1
  · by_cases h3 : B * (p3.2 : Int) + A * p3.1 ≤ B * (p2.2 : Int) + A * p2.1
    · exact .inr h3
    · exfalso
      have g1 : B * (p2.2 : Int) + A * p2.1 < B * (p1.2 : Int) + A * p1.1 := by omega
      have g2 : B * (p2.2 : Int) + A * p2.1 < B * (p3.2 : Int) + A * p3.1 := by omega
      have m1 := Int.mul_lt_mul_of_pos_right g1 (by omega : 0 < p3.1 - p2.1)
      have m2 := Int.mul_lt_mul_of_pos_right g2 (by omega : 0 < p2.1 - p1.1)
      have mB := Int.mul_le_mul_of_nonneg_left hbad hB
      have eq1 : (B * (p2.2 : Int) + A * p2.1) * (p3.1 - p2.1) +
                 (B * (p2.2 : Int) + A * p2.1) * (p2.1 - p1.1) -
                 ((B * (p1.2 : Int) + A * p1.1) * (p3.1 - p2.1) +
                  (B * (p3.2 : Int) + A * p3.1) * (p2.1 - p1.1)) =
                 B * (((p2.2 : Int) - (p1.2 : Int)) * (p3.1 - p2.1)) -
                 B * (((p3.2 : Int) - (p2.2 : Int)) * (p2.1 - p1.1)) := by
        simp only [Int.add_mul, Int.mul_sub, Int.sub_mul]
        have a1 : A * p2.1 * p3.1 = A * p3.1 * p2.1 := by ac_rfl
        have a2 : A * p2.1 * p1.1 = A * p1.1 * p2.1 := by ac_rfl
        have a3 : A * p1.1 * p3.1 = A * p3.1 * p1.1 := by ac_rfl
        have t1 : B * (p2.2 : Int) * p3.1 = B * ((p2.2 : Int) * p3.1) := by ac_rfl
        have t2 : B * (p2.2 : Int) * p2.1 = B * ((p2.2 : Int) * p2.1) := by ac_rfl
        have t3 : B * (p2.2 : Int) * p1.1 = B * ((p2.2 : Int) * p1.1) := by ac_rfl
        have t4 : B * (p1.2 : Int) * p3.1 = B * ((p1.2 : Int) * p3.1) := by ac_rfl
        have t5 : B * (p1.2 : Int) * p2.1 = B * ((p1.2 : Int) * p2.1) := by ac_rfl
        have t6 : B * (p3.2 : Int) * p2.1 = B * ((p3.2 : Int) * p2.1) := by ac_rfl
        have t7 : B * (p3.2 : Int) * p1.1 = B * ((p3.2 : Int) * p1.1) := by ac_rfl
        omega
      omega

/-- Insert-sort points by `(x, c)` ascending. -/
def insertPt (p : Pt) : List Pt → List Pt
  | [] => [p]
  | q :: qs =>
    if p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2) then p :: q :: qs
    else q :: insertPt p qs

def sortPts : List Pt → List Pt
  | [] => []
  | p :: ps => insertPt p (sortPts ps)

/-- Deduplicate sorted points keeping minimum `c` for each distinct `x`. -/
def dedupSorted : List Pt → List Pt
  | [] => []
  | [p] => [p]
  | p :: q :: rest =>
    if p.1 = q.1 then dedupSorted (p :: rest)
    else p :: dedupSorted (q :: rest)

def StrictlyInc : List Pt → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => p.1 < q.1 ∧ StrictlyInc (q :: rest)

def SortedPts : List Pt → Prop
  | [] => True
  | [_] => True
  | p :: q :: rest => (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)) ∧ SortedPts (q :: rest)

theorem mem_insertPt {p q : Pt} {xs : List Pt} :
    q ∈ insertPt p xs ↔ q = p ∨ q ∈ xs := by
  induction xs with
  | nil => simp [insertPt]
  | cons x xs ih =>
    unfold insertPt
    split <;> simp [ih, or_left_comm]

theorem mem_sortPts {q : Pt} {xs : List Pt} : q ∈ sortPts xs ↔ q ∈ xs := by
  induction xs with
  | nil => simp [sortPts]
  | cons x xs ih => simp [sortPts, mem_insertPt, ih]

theorem sorted_insertPt {p : Pt} {xs : List Pt} (h : SortedPts xs) :
    SortedPts (insertPt p xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    unfold insertPt
    by_cases hc : p.1 < x.1 ∨ (p.1 = x.1 ∧ p.2 ≤ x.2)
    · rw [ite_eq_left hc]; exact ⟨hc, h⟩
    · rw [ite_eq_right hc]
      have hgt : x.1 < p.1 ∨ (x.1 = p.1 ∧ x.2 ≤ p.2) := by omega
      cases xs with
      | nil => exact ⟨hgt, trivial⟩
      | cons y ys =>
        have ih' := ih h.2
        unfold insertPt at ih' ⊢
        by_cases hc2 : p.1 < y.1 ∨ (p.1 = y.1 ∧ p.2 ≤ y.2)
        · rw [ite_eq_left hc2] at ih' ⊢; exact ⟨hgt, ih'⟩
        · rw [ite_eq_right hc2] at ih' ⊢; exact ⟨h.1, ih'⟩

theorem sorted_sortPts (xs : List Pt) : SortedPts (sortPts xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact sorted_insertPt ih

theorem dedupSorted_subset : ∀ (xs : List Pt) {q : Pt}, q ∈ dedupSorted xs → q ∈ xs
  | [], _, h => by simp [dedupSorted] at h
  | [_], _, h => by simpa [dedupSorted] using h
  | p :: r :: rs, q, h => by
    unfold dedupSorted at h
    by_cases he : p.1 = r.1
    · rw [ite_eq_left he] at h
      have h' := dedupSorted_subset (p :: rs) h
      simp only [List.mem_cons] at h' ⊢
      rcases h' with h' | h'
      · exact .inl h'
      · exact .inr (.inr h')
    · rw [ite_eq_right he] at h
      simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact .inl h
      · exact .inr (List.mem_cons.mp (dedupSorted_subset (r :: rs) h))
termination_by xs => xs.length

theorem dedupSorted_head_eq : ∀ (a : Pt) (bs : List Pt) (c : Pt) (cs : List Pt),
    dedupSorted (a :: bs) = c :: cs → c.1 = a.1
  | a, [], c, cs, h => by simp [dedupSorted] at h; rw [← h.1]
  | a, b :: bs, c, cs, h => by
    unfold dedupSorted at h
    by_cases he : a.1 = b.1
    · rw [ite_eq_left he] at h; exact dedupSorted_head_eq a bs c cs h
    · rw [ite_eq_right he] at h; injection h with h1 _; rw [← h1]

theorem dedupSorted_strictInc : ∀ (xs : List Pt), SortedPts xs → StrictlyInc (dedupSorted xs)
  | [], _ => by simp [dedupSorted, StrictlyInc]
  | [_], _ => by simp [dedupSorted, StrictlyInc]
  | p :: q :: rest, h => by
    unfold dedupSorted
    by_cases he : p.1 = q.1
    · rw [ite_eq_left he]
      apply dedupSorted_strictInc
      cases rest with
      | nil => trivial
      | cons r rs => exact ⟨by have := h.1; have := h.2.1; omega, h.2.2⟩
    · rw [ite_eq_right he]
      have hlt : p.1 < q.1 := by have := h.1; omega
      have htail := dedupSorted_strictInc (q :: rest) h.2
      cases hq : dedupSorted (q :: rest) with
      | nil => trivial
      | cons z zs =>
        have hz := dedupSorted_head_eq q rest z zs hq
        rw [hq] at htail
        exact ⟨by omega, htail⟩
termination_by xs => xs.length

theorem dedupSorted_dominates : ∀ (xs : List Pt), SortedPts xs → Dominates (dedupSorted xs) xs
  | [], _ => by simpa [dedupSorted] using Dominates.refl []
  | [p], _ => by simpa [dedupSorted] using Dominates.refl [p]
  | p :: q :: rest, h => by
    unfold dedupSorted
    by_cases he : p.1 = q.1
    · rw [ite_eq_left he]
      have hpc : p.2 ≤ q.2 := by have := h.1; omega
      have hsub : SortedPts (p :: rest) := by
        cases rest with
        | nil => trivial
        | cons r rs => exact ⟨by have := h.1; have := h.2.1; omega, h.2.2⟩
      have ih := dedupSorted_dominates (p :: rest) hsub
      intro A B hB z hz
      simp only [List.mem_cons] at hz
      rcases hz with hz | hz | hz
      · rw [hz]; exact ih A B hB p (by simp)
      · rw [hz]
        obtain ⟨u, hu, hle⟩ := ih A B hB p (by simp)
        have hle2 : B * (p.2 : Int) + A * p.1 ≤ B * (q.2 : Int) + A * q.1 := by
          rw [he]
          have := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hpc) hB
          omega
        exact ⟨u, hu, Int.le_trans hle hle2⟩
      · exact ih A B hB z (List.mem_cons_of_mem _ hz)
    · rw [ite_eq_right he]
      have ih := dedupSorted_dominates (q :: rest) h.2
      intro A B hB z hz
      cases List.mem_cons.mp hz with
      | inl hz => rw [hz]; exact ⟨p, by simp, Int.le_refl _⟩
      | inr hz =>
        obtain ⟨u, hu, hle⟩ := ih A B hB z hz
        exact ⟨u, List.mem_cons_of_mem _ hu, hle⟩
termination_by xs => xs.length

/-- Stack push maintaining reverse-ordered strictly convex lower hull. -/
def pushHull (p : Pt) : List Pt → List Pt
  | p2 :: p1 :: rest =>
    if decTurn p1 p2 p then p :: p2 :: p1 :: rest
    else pushHull p (p1 :: rest)
  | stack => p :: stack

def RevHull : List Pt → Prop
  | [] => True
  | [_] => True
  | [p2, p1] => p1.1 < p2.1
  | p3 :: p2 :: p1 :: rest => StrictTurn p1 p2 p3 ∧ RevHull (p2 :: p1 :: rest)

def HullChain : List Pt → Prop
  | [] => True
  | [_] => True
  | [p1, p2] => p1.1 < p2.1
  | p1 :: p2 :: p3 :: rest => StrictTurn p1 p2 p3 ∧ HullChain (p2 :: p3 :: rest)

theorem pushHull_subset {p q : Pt} {st : List Pt} (h : q ∈ pushHull p st) :
    q = p ∨ q ∈ st := by
  induction st with
  | nil => simpa [pushHull] using h
  | cons p2 st' ih =>
    cases st' with
    | nil => simpa [pushHull] using h
    | cons p1 rest =>
      unfold pushHull at h
      by_cases ht : decTurn p1 p2 p = true
      · rw [ite_eq_left ht] at h; simpa using h
      · rw [ite_eq_right ht] at h
        rcases ih h with rfl | hmem
        · exact .inl rfl
        · exact .inr (List.mem_cons_of_mem _ hmem)

theorem revHull_top_gt {p2 p1 : Pt} {rest : List Pt} (h : RevHull (p2 :: p1 :: rest)) :
    p1.1 < p2.1 := by
  cases rest with
  | nil => exact h
  | cons _ _ => exact h.1.2.1

theorem revHull_tail {p : Pt} {st : List Pt} (h : RevHull (p :: st)) : RevHull st := by
  cases st with
  | nil => trivial
  | cons _ st' =>
    cases st' with
    | nil => trivial
    | cons _ _ => exact h.2

theorem pushHull_revHull {p : Pt} {st : List Pt}
    (hst : RevHull st) (hgt : ∀ q ∈ st, q.1 < p.1) :
    RevHull (pushHull p st) := by
  induction st with
  | nil => trivial
  | cons p2 st' ih =>
    cases st' with
    | nil => exact hgt p2 (by simp)
    | cons p1 rest =>
      unfold pushHull
      by_cases ht : decTurn p1 p2 p = true
      · rw [ite_eq_left ht]
        exact ⟨⟨revHull_top_gt hst, hgt p2 (by simp), of_decide_eq_true ht⟩, hst⟩
      · rw [ite_eq_right ht]
        exact ih (revHull_tail hst) (fun q hq => hgt q (List.mem_cons_of_mem _ hq))

theorem pushHull_dominates {p : Pt} {st : List Pt}
    (hst : RevHull st) (hgt : ∀ q ∈ st, q.1 < p.1) :
    Dominates (pushHull p st) (p :: st) := by
  induction st with
  | nil => exact Dominates.refl [p]
  | cons p2 st' ih =>
    cases st' with
    | nil => exact Dominates.refl [p, p2]
    | cons p1 rest =>
      unfold pushHull
      by_cases ht : decTurn p1 p2 p = true
      · rw [ite_eq_left ht]; exact Dominates.refl (p :: p2 :: p1 :: rest)
      · rw [ite_eq_right ht]
        have hbad' : ((p.2 : Int) - (p2.2 : Int)) * (p2.1 - p1.1) ≤
                     ((p2.2 : Int) - (p1.2 : Int)) * (p.1 - p2.1) := by
          unfold decTurn at ht
          have hfalse : decide (((p2.2 : Int) - (p1.2 : Int)) * (p.1 - p2.1) <
                                ((p.2 : Int) - (p2.2 : Int)) * (p2.1 - p1.1)) = false := by
            cases h : decide (((p2.2 : Int) - (p1.2 : Int)) * (p.1 - p2.1) <
                              ((p.2 : Int) - (p2.2 : Int)) * (p2.1 - p1.1))
            · rfl
            · exact absurd h ht
          have := of_decide_eq_false hfalse
          omega
        have hlt1 : p1.1 < p2.1 := revHull_top_gt hst
        have hlt2 : p2.1 < p.1 := hgt p2 (by simp)
        have ih' := ih (revHull_tail hst) (fun q hq => hgt q (List.mem_cons_of_mem _ hq))
        intro A B hB z hz
        simp only [List.mem_cons] at hz
        rcases hz with hz | hz | hz
        · rw [hz]; exact ih' A B hB p (by simp)
        · rw [hz]
          rcases middle_dominated hlt1 hlt2 hbad' A B hB with h1 | h3
          · obtain ⟨u, hu, hle⟩ := ih' A B hB p1 (by simp)
            exact ⟨u, hu, Int.le_trans hle h1⟩
          · obtain ⟨u, hu, hle⟩ := ih' A B hB p (by simp)
            exact ⟨u, hu, Int.le_trans hle h3⟩
        · exact ih' A B hB z (List.mem_cons_of_mem _ (List.mem_cons.mpr hz))

def buildRevHull : List Pt → List Pt → List Pt
  | st, [] => st
  | st, p :: ps => buildRevHull (pushHull p st) ps

theorem buildRevHull_subset {st xs : List Pt} {q : Pt}
    (h : q ∈ buildRevHull st xs) : q ∈ st ∨ q ∈ xs := by
  induction xs generalizing st with
  | nil => exact .inl h
  | cons p ps ih =>
    rcases ih h with h' | h'
    · rcases pushHull_subset h' with rfl | hs
      · exact .inr (by simp)
      · exact .inl hs
    · exact .inr (List.mem_cons_of_mem _ h')

theorem strictInc_head_lt : ∀ {p : Pt} {ps : List Pt},
    StrictlyInc (p :: ps) → ∀ q ∈ ps, p.1 < q.1
  | _, [], _, _, h => by cases h
  | p, q :: rs, h, z, hz => by
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact h.1
    · exact Int.lt_trans h.1 (strictInc_head_lt h.2 z hz)

theorem buildRevHull_revHull {st xs : List Pt}
    (hst : RevHull st) (hinc : StrictlyInc xs)
    (hsep : ∀ a ∈ st, ∀ b ∈ xs, a.1 < b.1) :
    RevHull (buildRevHull st xs) := by
  induction xs generalizing st with
  | nil => exact hst
  | cons p ps ih =>
    have hgt : ∀ a ∈ st, a.1 < p.1 := fun a ha => hsep a ha p (by simp)
    have hst' := pushHull_revHull hst hgt
    have hinc' : StrictlyInc ps := by cases ps with | nil => trivial | cons _ _ => exact hinc.2
    apply ih hst' hinc'
    intro a ha b hb
    have hpb : p.1 < b.1 := strictInc_head_lt hinc b hb
    rcases pushHull_subset ha with rfl | has
    · exact hpb
    · exact Int.lt_trans (hgt a has) hpb

theorem buildRevHull_dominates {st xs : List Pt}
    (hst : RevHull st) (hinc : StrictlyInc xs)
    (hsep : ∀ a ∈ st, ∀ b ∈ xs, a.1 < b.1) :
    Dominates (buildRevHull st xs) (st ++ xs) := by
  induction xs generalizing st with
  | nil => simpa [buildRevHull] using Dominates.refl st
  | cons p ps ih =>
    have hgt : ∀ a ∈ st, a.1 < p.1 := fun a ha => hsep a ha p (by simp)
    have hst' := pushHull_revHull hst hgt
    have hinc' : StrictlyInc ps := by cases ps with | nil => trivial | cons _ _ => exact hinc.2
    have hsep' : ∀ a ∈ pushHull p st, ∀ b ∈ ps, a.1 < b.1 := by
      intro a ha b hb
      have hpb : p.1 < b.1 := strictInc_head_lt hinc b hb
      rcases pushHull_subset ha with rfl | has
      · exact hpb
      · exact Int.lt_trans (hgt a has) hpb
    have ih' := ih hst' hinc' hsep'
    have hd1 := pushHull_dominates hst hgt
    intro A B hB z hz
    rw [List.mem_append] at hz
    rcases hz with hz | hz
    · obtain ⟨u, hu, hle1⟩ := hd1 A B hB z (List.mem_cons_of_mem _ hz)
      obtain ⟨v, hv, hle2⟩ := ih' A B hB u (List.mem_append_left _ hu)
      exact ⟨v, hv, Int.le_trans hle2 hle1⟩
    · simp only [List.mem_cons] at hz
      rcases hz with hz | hz
      · rw [hz]
        obtain ⟨u, hu, hle1⟩ := hd1 A B hB p (by simp)
        obtain ⟨v, hv, hle2⟩ := ih' A B hB u (List.mem_append_left _ hu)
        exact ⟨v, hv, Int.le_trans hle2 hle1⟩
      · exact ih' A B hB z (List.mem_append_right _ hz)

theorem hullChain_append_one {xs : List Pt} {p : Pt}
    (hxs : HullChain xs)
    (hturn : ∀ a b rest, xs.reverse = b :: a :: rest → StrictTurn a b p)
    (hlast : ∀ b, xs.reverse = [b] → b.1 < p.1) :
    HullChain (xs ++ [p]) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    cases rest with
    | nil => exact hlast x rfl
    | cons y ys =>
      cases ys with
      | nil =>
        have ht := hturn x y [] rfl
        exact ⟨ht, ht.2.1⟩
      | cons z zs =>
        refine ⟨hxs.1, ih hxs.2 ?_ ?_⟩
        · intro a b tail heq
          apply hturn a b (tail ++ [x])
          rw [List.reverse_cons, heq]
          rfl
        · intro b heq
          have hlen := congrArg List.length heq
          simp at hlen

theorem revHull_to_hullChain : ∀ {st : List Pt}, RevHull st → HullChain st.reverse
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], h => h
  | p3 :: p2 :: p1 :: rest, h => by
    have ih := revHull_to_hullChain h.2
    rw [List.reverse_cons]
    apply hullChain_append_one ih
    · intro a b tail heq
      rw [List.reverse_reverse] at heq
      injection heq with hb heq2
      injection heq2 with ha _
      subst hb ha
      exact h.1
    · intro b heq
      rw [List.reverse_reverse] at heq
      cases heq

/-- Complete executable lower convex hull (Andrew's monotone chain). -/
def lowerHull (pts : List Pt) : List Pt :=
  (buildRevHull [] (dedupSorted (sortPts pts))).reverse

theorem lowerHull_subset {pts : List Pt} {q : Pt} (h : q ∈ lowerHull pts) : q ∈ pts := by
  rw [lowerHull, List.mem_reverse] at h
  rcases buildRevHull_subset h with hnil | hdedup
  · cases hnil
  · exact mem_sortPts.mp (dedupSorted_subset _ hdedup)

theorem lowerHull_chain (pts : List Pt) : HullChain (lowerHull pts) := by
  apply revHull_to_hullChain
  apply buildRevHull_revHull (by trivial : RevHull []) (dedupSorted_strictInc _ (sorted_sortPts pts))
  intro a ha; cases ha

theorem lowerHull_dominates (pts : List Pt) : Dominates (lowerHull pts) pts := by
  have h1 := buildRevHull_dominates (st := []) (by trivial : RevHull [])
    (dedupSorted_strictInc _ (sorted_sortPts pts)) (fun a ha => by cases ha)
  have h2 := dedupSorted_dominates _ (sorted_sortPts pts)
  have h3 : Dominates (sortPts pts) pts := Dominates.of_subset (fun p hp => mem_sortPts.mpr hp)
  have hrev : Dominates (lowerHull pts) (buildRevHull [] (dedupSorted (sortPts pts))) :=
    Dominates.of_subset (fun p hp => by rw [lowerHull, List.mem_reverse]; exact hp)
  exact hrev.trans (h1.trans (h2.trans h3))

/-! ## Edge Support Property of a `HullChain` -/

theorem hullChain_strictInc : ∀ {H : List Pt}, HullChain H → StrictlyInc H
  | [], _ => trivial
  | [_], _ => trivial
  | [_, _], h => ⟨h, trivial⟩
  | _ :: _ :: _ :: _, h => ⟨h.1.1, hullChain_strictInc h.2⟩

theorem strictlyInc_drop_append : ∀ {l1 l2 : List Pt}, StrictlyInc (l1 ++ l2) → StrictlyInc l2
  | [], _, hs => hs
  | _ :: t, l2, hs => by
    apply strictlyInc_drop_append (l1 := t) (l2 := l2)
    cases h : t ++ l2 with
    | nil => trivial
    | cons _ _ => rw [List.cons_append, h] at hs; exact hs.2

theorem hullChain_head_le_all {p1 p2 : Pt} {rest : List Pt}
    (hH : HullChain (p1 :: p2 :: rest)) :
    ∀ q ∈ p1 :: p2 :: rest,
      (q.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int)) ≤
      (p2.1 - p1.1) * ((q.2 : Int) - (p1.2 : Int)) := by
  induction rest generalizing p1 p2 with
  | nil =>
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp
    · exact Int.le_refl _
  | cons p3 rs ih =>
    have htail : HullChain (p2 :: p3 :: rs) := hH.2
    have hturn : StrictTurn p1 p2 p3 := hH.1
    intro q hq
    cases List.mem_cons.mp hq with
    | inl hqp => rw [hqp]; simp
    | inr hq =>
      have h2 := ih htail q hq
      have hqge : p2.1 ≤ q.1 := by
        cases List.mem_cons.mp hq with
        | inl hqp => rw [hqp]; exact Int.le_refl _
        | inr hq => exact Int.le_of_lt (strictInc_head_lt (hullChain_strictInc htail) q hq)
      have d12 : 0 < p2.1 - p1.1 := by have := hturn.1; omega
      have d23 : 0 < p3.1 - p2.1 := by have := hturn.2.1; omega
      have dq2 : 0 ≤ q.1 - p2.1 := by omega
      have m1 := Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt d12)
      have m2 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hturn.2.2) dq2
      have key : (p3.1 - p2.1) * ((q.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int))) ≤
                 (p3.1 - p2.1) * ((p2.1 - p1.1) * ((q.2 : Int) - (p1.2 : Int))) := by
        have eL : (p3.1 - p2.1) * ((q.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int))) =
                  (p3.1 - p2.1) * ((p2.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int))) +
                  (q.1 - p2.1) * (((p2.2 : Int) - (p1.2 : Int)) * (p3.1 - p2.1)) := by
          have sq : q.1 - p1.1 = (p2.1 - p1.1) + (q.1 - p2.1) := by omega
          rw [sq, Int.add_mul, Int.mul_add]
          have t : (p3.1 - p2.1) * ((q.1 - p2.1) * ((p2.2 : Int) - (p1.2 : Int))) =
                   (q.1 - p2.1) * (((p2.2 : Int) - (p1.2 : Int)) * (p3.1 - p2.1)) := by ac_rfl
          omega
        have eR : (p3.1 - p2.1) * ((p2.1 - p1.1) * ((q.2 : Int) - (p1.2 : Int))) =
                  (p3.1 - p2.1) * ((p2.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int))) +
                  (p2.1 - p1.1) * ((p3.1 - p2.1) * ((q.2 : Int) - (p2.2 : Int))) := by
          have sc : (q.2 : Int) - (p1.2 : Int) = ((p2.2 : Int) - (p1.2 : Int)) + ((q.2 : Int) - (p2.2 : Int)) := by omega
          rw [sc, Int.mul_add, Int.mul_add]
          have t : (p3.1 - p2.1) * ((p2.1 - p1.1) * ((q.2 : Int) - (p2.2 : Int))) =
                   (p2.1 - p1.1) * ((p3.1 - p2.1) * ((q.2 : Int) - (p2.2 : Int))) := by ac_rfl
          omega
        have eM : (q.1 - p2.1) * (((p3.2 : Int) - (p2.2 : Int)) * (p2.1 - p1.1)) =
                  (p2.1 - p1.1) * ((q.1 - p2.1) * ((p3.2 : Int) - (p2.2 : Int))) := by ac_rfl
        omega
      exact Int.le_of_mul_le_mul_left key d23

theorem hullChain_edge_support : ∀ {H : List Pt}, HullChain H →
    ∀ {pre suf : List Pt} {p1 p2 : Pt}, H = pre ++ p1 :: p2 :: suf →
    ∀ q ∈ H,
      (q.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int)) ≤
      (p2.1 - p1.1) * ((q.2 : Int) - (p1.2 : Int)) := by
  intro H hH pre suf p1 p2 heq q hq
  induction pre generalizing H q with
  | nil =>
    subst heq
    exact hullChain_head_le_all hH q hq
  | cons a pre' ih =>
    subst heq
    have htail : HullChain (pre' ++ p1 :: p2 :: suf) := by
      cases pre' with
      | nil => exact hH.2
      | cons b rest =>
        cases rest with
        | nil => exact hH.2
        | cons c cs => exact hH.2
    cases List.mem_cons.mp hq with
    | inr hq => exact ih htail rfl q hq
    | inl hqa =>
      rw [hqa]
      cases pre' with
      | nil =>
        have ht := hH.1
        have d1 : (p1.1 - a.1) * ((p2.2 : Int) - (p1.2 : Int)) = ((p2.2 : Int) - (p1.2 : Int)) * (p1.1 - a.1) := by ac_rfl
        have d2 : (p2.1 - p1.1) * ((p1.2 : Int) - (a.2 : Int)) = ((p1.2 : Int) - (a.2 : Int)) * (p2.1 - p1.1) := by ac_rfl
        have e1 : (a.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int)) = -((p1.1 - a.1) * ((p2.2 : Int) - (p1.2 : Int))) := by
          rw [show a.1 - p1.1 = -(p1.1 - a.1) by omega, Int.neg_mul]
        have e2 : (p2.1 - p1.1) * ((a.2 : Int) - (p1.2 : Int)) = -((p2.1 - p1.1) * ((p1.2 : Int) - (a.2 : Int))) := by
          rw [show (a.2 : Int) - (p1.2 : Int) = -((p1.2 : Int) - (a.2 : Int)) by omega, Int.mul_neg]
        have := ht.2.2
        omega
      | cons b pre'' =>
        have hb_le := ih htail rfl b (by simp)
        have hp1_ab := hullChain_head_le_all hH p1 (by simp)
        have hab : a.1 < b.1 := (hullChain_strictInc hH).1
        have hbp1 : b.1 < p1.1 := by
          cases pre'' with
          | nil => exact (hullChain_strictInc htail).1
          | cons _ _ => exact strictInc_head_lt (hullChain_strictInc htail) p1 (by simp)
        have hp12 : p1.1 < p2.1 :=
          (strictlyInc_drop_append (l1 := b :: pre'') (l2 := p1 :: p2 :: suf) (hullChain_strictInc htail)).1
        have step1 : (p1.1 - a.1) * ((b.2 : Int) - (p1.2 : Int)) ≤
                     (p1.1 - b.1) * ((a.2 : Int) - (p1.2 : Int)) := by
          have eL : (p1.1 - a.1) * ((b.2 : Int) - (p1.2 : Int)) =
                    (p1.1 - a.1) * ((b.2 : Int) - (a.2 : Int)) -
                    (p1.1 - a.1) * ((p1.2 : Int) - (a.2 : Int)) := by
            rw [← Int.mul_sub]; congr 1; omega
          have eR : (p1.1 - b.1) * ((a.2 : Int) - (p1.2 : Int)) =
                    (b.1 - a.1) * ((p1.2 : Int) - (a.2 : Int)) -
                    (p1.1 - a.1) * ((p1.2 : Int) - (a.2 : Int)) := by
            rw [← Int.sub_mul, show (b.1 - a.1) - (p1.1 - a.1) = -(p1.1 - b.1) by omega,
                Int.neg_mul, show -((p1.1 - b.1) * ((p1.2 : Int) - (a.2 : Int))) =
                (p1.1 - b.1) * ((a.2 : Int) - (p1.2 : Int)) by
                  rw [← Int.mul_neg]; congr 1; omega]
          omega
        have m1 := Int.mul_le_mul_of_nonneg_left step1 (by omega : 0 ≤ p2.1 - p1.1)
        have m2 := Int.mul_le_mul_of_nonneg_left hb_le (by omega : 0 ≤ p1.1 - a.1)
        have key : (p1.1 - b.1) * ((a.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int))) ≤
                   (p1.1 - b.1) * ((p2.1 - p1.1) * ((a.2 : Int) - (p1.2 : Int))) := by
          have eA : (p1.1 - b.1) * ((a.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int))) =
                    (p1.1 - a.1) * ((b.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int))) := by
            have s1 : a.1 - p1.1 = -(p1.1 - a.1) := by omega
            have s2 : b.1 - p1.1 = -(p1.1 - b.1) := by omega
            rw [s1, s2, Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg]
            ac_rfl
          have eB : (p2.1 - p1.1) * ((p1.1 - b.1) * ((a.2 : Int) - (p1.2 : Int))) =
                    (p1.1 - b.1) * ((p2.1 - p1.1) * ((a.2 : Int) - (p1.2 : Int))) := by ac_rfl
          have eC : (p2.1 - p1.1) * ((p1.1 - a.1) * ((b.2 : Int) - (p1.2 : Int))) =
                    (p1.1 - a.1) * ((p2.1 - p1.1) * ((b.2 : Int) - (p1.2 : Int))) := by ac_rfl
          omega
        exact Int.le_of_mul_le_mul_left key (by omega : 0 < p1.1 - b.1)

theorem hull_edge_below_all {H P : List Pt} (hH : HullChain H) (hD : Dominates H P)
    {pre suf : List Pt} {p1 p2 : Pt} (heq : H = pre ++ p1 :: p2 :: suf)
    {q : Pt} (hq : q ∈ P) :
    (q.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int)) ≤
    (p2.1 - p1.1) * ((q.2 : Int) - (p1.2 : Int)) := by
  have hp12 : p1.1 < p2.1 :=
    (strictlyInc_drop_append (l1 := pre) (l2 := p1 :: p2 :: suf)
      (by rw [← heq]; exact hullChain_strictInc hH)).1
  let B : Int := p2.1 - p1.1
  let A : Int := (p1.2 : Int) - (p2.2 : Int)
  obtain ⟨u, hu, hle⟩ := hD A B (by omega) q hq
  have hu_edge := hullChain_edge_support hH heq u hu
  have e_id : ∀ z : Pt,
      (p2.1 - p1.1) * ((z.2 : Int) - (p1.2 : Int)) -
      (z.1 - p1.1) * ((p2.2 : Int) - (p1.2 : Int)) =
      (B * (z.2 : Int) + A * z.1) - (B * (p1.2 : Int) + A * p1.1) := by
    intro z
    simp only [B, A, Int.mul_sub, Int.sub_mul]
    have t3 : (p1.2 : Int) * z.1 = z.1 * (p1.2 : Int) := Int.mul_comm ..
    have t4 : (p2.2 : Int) * z.1 = z.1 * (p2.2 : Int) := Int.mul_comm ..
    have t5 : (p1.2 : Int) * p1.1 = p1.1 * (p1.2 : Int) := Int.mul_comm ..
    have t6 : (p2.2 : Int) * p1.1 = p1.1 * (p2.2 : Int) := Int.mul_comm ..
    omega
  have eu := e_id u
  have eq' := e_id q
  omega

/-! ## Executable Minkowski Sum of Two `HullChain`s -/

def minkGo (factor : Int) : List Pt → List Pt → List Pt
  | [], _ => []
  | _, [] => []
  | [a], b :: bs => (factor * a.1 + b.1, a.2 + b.2) :: minkGo factor [a] bs
  | a :: a2 :: as, [b] => (factor * a.1 + b.1, a.2 + b.2) :: minkGo factor (a2 :: as) [b]
  | a1 :: a2 :: as, b1 :: b2 :: bs =>
    let cur : Pt := (factor * a1.1 + b1.1, a1.2 + b1.2)
    if ((a2.2 : Int) - (a1.2 : Int)) * (b2.1 - b1.1) ≤
       ((b2.2 : Int) - (b1.2 : Int)) * (a2.1 - a1.1) * factor then
      cur :: minkGo factor (a2 :: as) (b1 :: b2 :: bs)
    else
      cur :: minkGo factor (a1 :: a2 :: as) (b2 :: bs)
termination_by xs ys => xs.length + ys.length

def cartSum (factor : Int) (A B : List Pt) : List Pt :=
  A.flatMap (fun a => B.map (fun b => (factor * a.1 + b.1, a.2 + b.2)))

theorem minkGo_subset (factor : Int) : ∀ (A B : List Pt) {z : Pt},
    z ∈ minkGo factor A B → z ∈ cartSum factor A B
  | [], _, _, hz => by simp [minkGo] at hz
  | _ :: _, [], _, hz => by simp [minkGo] at hz
  | [a], b :: bs, z, hz => by
    unfold minkGo at hz
    cases List.mem_cons.mp hz with
    | inl h => rw [h]; simp [cartSum]
    | inr hz =>
      have ih := minkGo_subset factor [a] bs hz
      simp only [cartSum, List.mem_flatMap, List.mem_map] at ih ⊢
      obtain ⟨x, hx, y, hy, rfl⟩ := ih
      exact ⟨x, hx, y, List.mem_cons_of_mem _ hy, rfl⟩
  | a :: a2 :: as, [b], z, hz => by
    unfold minkGo at hz
    cases List.mem_cons.mp hz with
    | inl h => rw [h]; simp [cartSum]
    | inr hz =>
      have ih := minkGo_subset factor (a2 :: as) [b] hz
      simp only [cartSum, List.mem_flatMap, List.mem_map] at ih ⊢
      obtain ⟨x, hx, y, hy, rfl⟩ := ih
      exact ⟨x, List.mem_cons_of_mem _ hx, y, hy, rfl⟩
  | a1 :: a2 :: as, b1 :: b2 :: bs, z, hz => by
    unfold minkGo at hz
    by_cases hc : ((a2.2 : Int) - (a1.2 : Int)) * (b2.1 - b1.1) ≤
                  ((b2.2 : Int) - (b1.2 : Int)) * (a2.1 - a1.1) * factor
    · rw [ite_eq_left hc] at hz
      cases List.mem_cons.mp hz with
      | inl h => rw [h]; simp only [cartSum, List.mem_flatMap, List.mem_map]; exact ⟨a1, by simp, b1, by simp, rfl⟩
      | inr hz =>
        have ih := minkGo_subset factor (a2 :: as) (b1 :: b2 :: bs) hz
        simp only [cartSum, List.mem_flatMap, List.mem_map] at ih ⊢
        obtain ⟨x, hx, y, hy, rfl⟩ := ih
        exact ⟨x, List.mem_cons_of_mem _ hx, y, hy, rfl⟩
    · rw [ite_eq_right hc] at hz
      cases List.mem_cons.mp hz with
      | inl h => rw [h]; simp only [cartSum, List.mem_flatMap, List.mem_map]; exact ⟨a1, by simp, b1, by simp, rfl⟩
      | inr hz =>
        have ih := minkGo_subset factor (a1 :: a2 :: as) (b2 :: bs) hz
        simp only [cartSum, List.mem_flatMap, List.mem_map] at ih ⊢
        obtain ⟨x, hx, y, hy, rfl⟩ := ih
        exact ⟨x, hx, y, List.mem_cons_of_mem _ hy, rfl⟩
termination_by A B => A.length + B.length

theorem hullChain_local_min_is_global {a1 a2 : Pt} {as : List Pt}
    (hH : HullChain (a1 :: a2 :: as)) {A B : Int} (hB : 0 ≤ B)
    (hstep : B * (a1.2 : Int) + A * a1.1 ≤ B * (a2.2 : Int) + A * a2.1) :
    ∀ p ∈ a1 :: a2 :: as,
      B * (a1.2 : Int) + A * a1.1 ≤ B * (p.2 : Int) + A * p.1 := by
  intro p hp
  have hedge := hullChain_head_le_all hH p hp
  have hd : 0 < a2.1 - a1.1 := by have := (hullChain_strictInc hH).1; omega
  have hpge : 0 ≤ p.1 - a1.1 := by
    cases List.mem_cons.mp hp with
    | inl h => rw [h]; omega
    | inr hp => have := strictInc_head_lt (hullChain_strictInc hH) p hp; omega
  have m1 := Int.mul_le_mul_of_nonneg_left (by omega : 0 ≤ (B * (a2.2 : Int) + A * a2.1) - (B * (a1.2 : Int) + A * a1.1)) hpge
  have m2 := Int.mul_le_mul_of_nonneg_left hedge hB
  have key : (a2.1 - a1.1) * (B * (a1.2 : Int) + A * a1.1) ≤
             (a2.1 - a1.1) * (B * (p.2 : Int) + A * p.1) := by
    have e1 : (a2.1 - a1.1) * (B * (p.2 : Int) + A * p.1) -
              (a2.1 - a1.1) * (B * (a1.2 : Int) + A * a1.1) =
              B * ((a2.1 - a1.1) * ((p.2 : Int) - (a1.2 : Int))) +
              (p.1 - a1.1) * (A * (a2.1 - a1.1)) := by
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
      have s1 : a2.1 * (B * (p.2 : Int)) = B * (a2.1 * (p.2 : Int)) := by ac_rfl
      have s2 : a1.1 * (B * (p.2 : Int)) = B * (a1.1 * (p.2 : Int)) := by ac_rfl
      have s3 : a2.1 * (B * (a1.2 : Int)) = B * (a2.1 * (a1.2 : Int)) := by ac_rfl
      have s4 : a1.1 * (B * (a1.2 : Int)) = B * (a1.1 * (a1.2 : Int)) := by ac_rfl
      have s5 : a2.1 * (A * p.1) = p.1 * (A * a2.1) := by ac_rfl
      have s6 : a1.1 * (A * p.1) = p.1 * (A * a1.1) := by ac_rfl
      have s7 : a2.1 * (A * a1.1) = a1.1 * (A * a2.1) := by ac_rfl
      omega
    have e2 : (p.1 - a1.1) * ((B * (a2.2 : Int) + A * a2.1) - (B * (a1.2 : Int) + A * a1.1)) =
              B * ((p.1 - a1.1) * ((a2.2 : Int) - (a1.2 : Int))) +
              (p.1 - a1.1) * (A * (a2.1 - a1.1)) := by
      simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
      have s1 : p.1 * (B * (a2.2 : Int)) = B * (p.1 * (a2.2 : Int)) := by ac_rfl
      have s2 : a1.1 * (B * (a2.2 : Int)) = B * (a1.1 * (a2.2 : Int)) := by ac_rfl
      have s3 : p.1 * (B * (a1.2 : Int)) = B * (p.1 * (a1.2 : Int)) := by ac_rfl
      have s4 : a1.1 * (B * (a1.2 : Int)) = B * (a1.1 * (a1.2 : Int)) := by ac_rfl
      omega
    have m1' : 0 ≤ (p.1 - a1.1) * ((B * (a2.2 : Int) + A * a2.1) - (B * (a1.2 : Int) + A * a1.1)) := by
      simpa [Int.mul_zero] using m1
    omega
  exact Int.le_of_mul_le_mul_left key hd

private theorem slope_cross_id (A B factor : Int) (a1 a2 b1 b2 : Pt) :
    (b2.1 - b1.1) * ((B * (a2.2 : Int) + A * factor * a2.1) - (B * (a1.2 : Int) + A * factor * a1.1)) =
      B * (((a2.2 : Int) - (a1.2 : Int)) * (b2.1 - b1.1)) + A * factor * (a2.1 - a1.1) * (b2.1 - b1.1) ∧
    (a2.1 - a1.1) * factor * ((B * (b2.2 : Int) + A * b2.1) - (B * (b1.2 : Int) + A * b1.1)) =
      B * (((b2.2 : Int) - (b1.2 : Int)) * (a2.1 - a1.1) * factor) + A * factor * (a2.1 - a1.1) * (b2.1 - b1.1) := by
  constructor
  · simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have s1 : b2.1 * (B * (a2.2 : Int)) = B * ((a2.2 : Int) * b2.1) := by ac_rfl
    have s2 : b1.1 * (B * (a2.2 : Int)) = B * ((a2.2 : Int) * b1.1) := by ac_rfl
    have s3 : b2.1 * (B * (a1.2 : Int)) = B * ((a1.2 : Int) * b2.1) := by ac_rfl
    have s4 : b1.1 * (B * (a1.2 : Int)) = B * ((a1.2 : Int) * b1.1) := by ac_rfl
    have s5 : b2.1 * (A * factor * a2.1) = A * factor * a2.1 * b2.1 := by ac_rfl
    have s6 : b1.1 * (A * factor * a2.1) = A * factor * a2.1 * b1.1 := by ac_rfl
    have s7 : b2.1 * (A * factor * a1.1) = A * factor * a1.1 * b2.1 := by ac_rfl
    have s8 : b1.1 * (A * factor * a1.1) = A * factor * a1.1 * b1.1 := by ac_rfl
    omega
  · simp only [Int.mul_add, Int.mul_sub, Int.sub_mul]
    have s1 : a2.1 * factor * (B * (b2.2 : Int)) = B * ((b2.2 : Int) * a2.1 * factor) := by ac_rfl
    have s2 : a1.1 * factor * (B * (b2.2 : Int)) = B * ((b2.2 : Int) * a1.1 * factor) := by ac_rfl
    have s3 : a2.1 * factor * (B * (b1.2 : Int)) = B * ((b1.2 : Int) * a2.1 * factor) := by ac_rfl
    have s4 : a1.1 * factor * (B * (b1.2 : Int)) = B * ((b1.2 : Int) * a1.1 * factor) := by ac_rfl
    have s5 : a2.1 * factor * (A * b2.1) = A * factor * a2.1 * b2.1 := by ac_rfl
    have s6 : a1.1 * factor * (A * b2.1) = A * factor * a1.1 * b2.1 := by ac_rfl
    have s7 : a2.1 * factor * (A * b1.1) = A * factor * a2.1 * b1.1 := by ac_rfl
    have s8 : a1.1 * factor * (A * b1.1) = A * factor * a1.1 * b1.1 := by ac_rfl
    omega

theorem minkGo_dominates {factor : Int} (hf : 0 < factor) :
    ∀ (Xs Ys : List Pt), HullChain Xs → HullChain Ys →
    Dominates (minkGo factor Xs Ys) (cartSum factor Xs Ys)
  | [], _, _, _, _, _, _, _, hz => by simp [cartSum] at hz
  | _ :: _, [], _, _, _, _, _, _, hz => by simp [cartSum] at hz
  | [a], b :: bs, _, _, _, _, _, z, hz => by
    simp only [cartSum, List.mem_flatMap, List.mem_map] at hz
    obtain ⟨px, hpx, py, hpy, rfl⟩ := hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
    rw [hpx]
    have aux : ∀ (l : List Pt), py ∈ l → (factor * a.1 + py.1, a.2 + py.2) ∈ minkGo factor [a] l := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons x xs ih =>
        cases List.mem_cons.mp hl with
        | inl h => rw [h]; unfold minkGo; exact List.mem_cons_self
        | inr hl => unfold minkGo; exact List.mem_cons_of_mem _ (ih hl)
    exact ⟨_, aux (b :: bs) hpy, Int.le_refl _⟩
  | a :: a2 :: as, [b], _, _, _, _, _, z, hz => by
    simp only [cartSum, List.mem_flatMap, List.mem_map] at hz
    obtain ⟨px, hpx, py, hpy, rfl⟩ := hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpy
    rw [hpy]
    have aux : ∀ (l : List Pt), px ∈ l → (factor * px.1 + b.1, px.2 + b.2) ∈ minkGo factor l [b] := by
      intro l hl
      induction l with
      | nil => cases hl
      | cons x xs ih =>
        cases xs with
        | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rw [hl]; unfold minkGo; exact List.mem_cons_self
        | cons x2 xs' =>
          cases List.mem_cons.mp hl with
          | inl h => rw [h]; unfold minkGo; exact List.mem_cons_self
          | inr hl => unfold minkGo; exact List.mem_cons_of_mem _ (ih hl)
    exact ⟨_, aux (a :: a2 :: as) hpx, Int.le_refl _⟩
  | a1 :: a2 :: as, b1 :: b2 :: bs, hX, hY, A, B, hB, z, hz => by
    simp only [cartSum, List.mem_flatMap, List.mem_map] at hz
    obtain ⟨px, hpx, py, hpy, rfl⟩ := hz
    have hX' : HullChain (a2 :: as) := by cases as with | nil => trivial | cons _ _ => exact hX.2
    have hY' : HullChain (b2 :: bs) := by cases bs with | nil => trivial | cons _ _ => exact hY.2
    have dX : 0 < a2.1 - a1.1 := by have := (hullChain_strictInc hX).1; omega
    have dY : 0 < b2.1 - b1.1 := by have := (hullChain_strictInc hY).1; omega
    have ⟨eA, eB⟩ := slope_cross_id A B factor a1 a2 b1 b2
    unfold minkGo
    by_cases hle_slope : ((a2.2 : Int) - (a1.2 : Int)) * (b2.1 - b1.1) ≤
                         ((b2.2 : Int) - (b1.2 : Int)) * (a2.1 - a1.1) * factor
    · rw [ite_eq_left hle_slope]
      by_cases hstepA : B * (a1.2 : Int) + (A * factor) * a1.1 ≤ B * (a2.2 : Int) + (A * factor) * a2.1
      · have hstepB : B * (b1.2 : Int) + A * b1.1 ≤ B * (b2.2 : Int) + A * b2.1 := by
          have mB := Int.mul_le_mul_of_nonneg_left hle_slope hB
          have m1 := Int.mul_le_mul_of_nonneg_left (by omega : 0 ≤ (B * (a2.2 : Int) + A * factor * a2.1) - (B * (a1.2 : Int) + A * factor * a1.1)) (Int.le_of_lt dY)
          have m1' : 0 ≤ (b2.1 - b1.1) * ((B * (a2.2 : Int) + A * factor * a2.1) - (B * (a1.2 : Int) + A * factor * a1.1)) := by
            simpa [Int.mul_zero] using m1
          have key : (a2.1 - a1.1) * factor * 0 ≤ (a2.1 - a1.1) * factor * ((B * (b2.2 : Int) + A * b2.1) - (B * (b1.2 : Int) + A * b1.1)) := by
            rw [Int.mul_zero]; omega
          have hnn := Int.le_of_mul_le_mul_left key (Int.mul_pos dX hf)
          omega
        have gA := hullChain_local_min_is_global hX hB hstepA px hpx
        have gB := hullChain_local_min_is_global hY hB hstepB py hpy
        refine ⟨(factor * a1.1 + b1.1, a1.2 + b1.2), by simp, ?_⟩
        dsimp only
        rw [Int.natCast_add, Int.natCast_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
        have t1 : A * (factor * a1.1) = A * factor * a1.1 := by ac_rfl
        have t2 : A * (factor * px.1) = A * factor * px.1 := by ac_rfl
        omega
      · have hpx' : ∃ px' ∈ a2 :: as, B * (px'.2 : Int) + (A * factor) * px'.1 ≤ B * (px.2 : Int) + (A * factor) * px.1 := by
          cases List.mem_cons.mp hpx with
          | inl h => rw [h]; exact ⟨a2, by simp, by omega⟩
          | inr h => exact ⟨px, h, Int.le_refl _⟩
        obtain ⟨px', hpx', hleA⟩ := hpx'
        obtain ⟨q, hq, hle⟩ := minkGo_dominates hf (a2 :: as) (b1 :: b2 :: bs) hX' hY A B hB
          (factor * px'.1 + py.1, px'.2 + py.2)
          (by simp only [cartSum, List.mem_flatMap, List.mem_map]; exact ⟨px', hpx', py, hpy, rfl⟩)
        refine ⟨q, List.mem_cons_of_mem _ hq, Int.le_trans hle ?_⟩
        dsimp only
        rw [Int.natCast_add, Int.natCast_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
        have t1 : A * (factor * px'.1) = A * factor * px'.1 := by ac_rfl
        have t2 : A * (factor * px.1) = A * factor * px.1 := by ac_rfl
        omega
    · rw [ite_eq_right hle_slope]
      by_cases hstepB : B * (b1.2 : Int) + A * b1.1 ≤ B * (b2.2 : Int) + A * b2.1
      · have hstepA : B * (a1.2 : Int) + (A * factor) * a1.1 ≤ B * (a2.2 : Int) + (A * factor) * a2.1 := by
          have mB := Int.mul_le_mul_of_nonneg_left (by omega : ((b2.2 : Int) - (b1.2 : Int)) * (a2.1 - a1.1) * factor ≤ ((a2.2 : Int) - (a1.2 : Int)) * (b2.1 - b1.1)) hB
          have m1 := Int.mul_le_mul_of_nonneg_left (by omega : 0 ≤ (B * (b2.2 : Int) + A * b2.1) - (B * (b1.2 : Int) + A * b1.1)) (Int.le_of_lt (Int.mul_pos dX hf))
          have m1' : 0 ≤ (a2.1 - a1.1) * factor * ((B * (b2.2 : Int) + A * b2.1) - (B * (b1.2 : Int) + A * b1.1)) := by
            simpa [Int.mul_zero] using m1
          have key : (b2.1 - b1.1) * 0 ≤ (b2.1 - b1.1) * ((B * (a2.2 : Int) + A * factor * a2.1) - (B * (a1.2 : Int) + A * factor * a1.1)) := by
            rw [Int.mul_zero]; omega
          have hnn := Int.le_of_mul_le_mul_left key dY
          omega
        have gA := hullChain_local_min_is_global hX hB hstepA px hpx
        have gB := hullChain_local_min_is_global hY hB hstepB py hpy
        refine ⟨(factor * a1.1 + b1.1, a1.2 + b1.2), by simp, ?_⟩
        dsimp only
        rw [Int.natCast_add, Int.natCast_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
        have t1 : A * (factor * a1.1) = A * factor * a1.1 := by ac_rfl
        have t2 : A * (factor * px.1) = A * factor * px.1 := by ac_rfl
        omega
      · have hpy' : ∃ py' ∈ b2 :: bs, B * (py'.2 : Int) + A * py'.1 ≤ B * (py.2 : Int) + A * py.1 := by
          cases List.mem_cons.mp hpy with
          | inl h => rw [h]; exact ⟨b2, by simp, by omega⟩
          | inr h => exact ⟨py, h, Int.le_refl _⟩
        obtain ⟨py', hpy', hleB⟩ := hpy'
        obtain ⟨q, hq, hle⟩ := minkGo_dominates hf (a1 :: a2 :: as) (b2 :: bs) hX hY' A B hB
          (factor * px.1 + py'.1, px.2 + py'.2)
          (by simp only [cartSum, List.mem_flatMap, List.mem_map]; exact ⟨px, hpx, py', hpy', rfl⟩)
        refine ⟨q, List.mem_cons_of_mem _ hq, Int.le_trans hle ?_⟩
        dsimp only
        rw [Int.natCast_add, Int.natCast_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
        omega

theorem minkGo_compose_dominates {factor : Int} (hf : 0 < factor)
    {HA PA HB PB : List Pt} (hHA : HullChain HA) (hHB : HullChain HB)
    (hDA : Dominates HA PA) (hDB : Dominates HB PB) :
    Dominates (minkGo factor HA HB) (cartSum factor PA PB) := by
  apply (minkGo_dominates hf HA HB hHA hHB).trans
  intro A B hB z hz
  simp only [cartSum, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨pa, hpa, pb, hpb, rfl⟩ := hz
  obtain ⟨qa, hqa, hleA⟩ := hDA (A * factor) B hB pa hpa
  obtain ⟨qb, hqb, hleB⟩ := hDB A B hB pb hpb
  refine ⟨(factor * qa.1 + qb.1, qa.2 + qb.2), ?_, ?_⟩
  · simp only [cartSum, List.mem_flatMap, List.mem_map]
    exact ⟨qa, hqa, qb, hqb, rfl⟩
  · dsimp only
    rw [Int.natCast_add, Int.natCast_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add]
    have t1 : A * (factor * qa.1) = A * factor * qa.1 := by ac_rfl
    have t2 : A * (factor * pa.1) = A * factor * pa.1 := by ac_rfl
    omega

/-- Negating x-coordinates and reversing a `HullChain` preserves `HullChain` and `Dominates`. -/
def negRev (H : List Pt) : List Pt := (H.map (fun p => (-p.1, p.2))).reverse

theorem strictTurn_neg {p1 p2 p3 : Pt} (h : StrictTurn p1 p2 p3) :
    StrictTurn (-p3.1, p3.2) (-p2.1, p2.2) (-p1.1, p1.2) := by
  have hx1 := h.1
  have hx2 := h.2.1
  have hturn := h.2.2
  refine ⟨by omega, by omega, ?_⟩
  dsimp only
  have e1 : ((p2.2 : Int) - (p3.2 : Int)) * (-p1.1 - -p2.1) =
            -(((p3.2 : Int) - (p2.2 : Int)) * (p2.1 - p1.1)) := by
    rw [show (p2.2 : Int) - (p3.2 : Int) = -((p3.2 : Int) - (p2.2 : Int)) by omega,
        show -p1.1 - -p2.1 = p2.1 - p1.1 by omega, Int.neg_mul]
  have e2 : ((p1.2 : Int) - (p2.2 : Int)) * (-p2.1 - -p3.1) =
            -(((p2.2 : Int) - (p1.2 : Int)) * (p3.1 - p2.1)) := by
    rw [show (p1.2 : Int) - (p2.2 : Int) = -((p2.2 : Int) - (p1.2 : Int)) by omega,
        show -p2.1 - -p3.1 = p3.1 - p2.1 by omega, Int.neg_mul]
  omega

theorem negRev_hullChain {H : List Pt} (hH : HullChain H) : HullChain (negRev H) := by
  unfold negRev
  apply revHull_to_hullChain
  induction H with
  | nil => trivial
  | cons p1 rest ih =>
    cases rest with
    | nil => trivial
    | cons p2 rs =>
      cases rs with
      | nil =>
        have hlt : p1.1 < p2.1 := hH
        change -p2.1 < -p1.1
        omega
      | cons p3 rrs =>
        exact ⟨strictTurn_neg hH.1, ih hH.2⟩

theorem negRev_dominates {H P : List Pt} (hD : Dominates H P) :
    Dominates (negRev H) (P.map (fun p => (-p.1, p.2))) := by
  intro A B hB z hz
  simp only [List.mem_map] at hz
  obtain ⟨p, hp, rfl⟩ := hz
  obtain ⟨q, hq, hle⟩ := hD (-A) B hB p hp
  refine ⟨(-q.1, q.2), ?_, ?_⟩
  · unfold negRev; rw [List.mem_reverse]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
  · simp only [Int.mul_neg, Int.neg_mul] at hle ⊢; omega

/-- Executable linear-scan interpolation on a `HullChain`. -/
def interpHull (y : Int) : List Pt → Option Nat
  | [] => none
  | [p] => if p.1 = y then some p.2 else none
  | p1 :: p2 :: rest =>
    if y < p1.1 then none
    else if y = p1.1 then some p1.2
    else if y ≤ p2.1 then
      if y = p2.1 then some p2.2
      else
        let num : Int := (p2.1 - y) * (p1.2 : Int) + (y - p1.1) * (p2.2 : Int)
        some (num / (p2.1 - p1.1)).toNat
    else interpHull y (p2 :: rest)

/-- Soundness & exactness of `interpHull`: if `H` is a `HullChain` of `Point`s
dominating a point cloud `pts` that contains `(m, optForest)`, then
`interpHull m H = some (optForest ...)`! -/
theorem interpHull_exact {w : Nat → Nat} {k a b A B D P e S M l r m : Nat} {T : Table}
    (hw : Window w k a b A B D P e S M T)
    (hl : l < k) (hr : r < k)
    (hf : HasForest w k a b l m r)
    {H pts : List Pt} (hH : HullChain H) (hD : Dominates H pts)
    (hSound : ∀ p ∈ H, ∃ y : Nat, p.1 = (y : Int) ∧ Point w k a b A B D e S M l r T y p.2)
    (hTight : ((m : Int), optForest w k a b l m r) ∈ pts) :
    interpHull (m : Int) H = some (optForest w k a b l m r) := by
  obtain ⟨qL, hqL, hleL⟩ := hD 1 0 (by omega) _ hTight
  obtain ⟨qR, hqR, hleR⟩ := hD (-1) 0 (by omega) _ hTight
  have hmL : qL.1 ≤ (m : Int) := by omega
  have hmR : (m : Int) ≤ qR.1 := by omega
  have walk : ∀ (pre cur : List Pt), H = pre ++ cur →
      (∀ p ∈ pre, p.1 < (m : Int)) →
      (∀ p rest, cur = p :: rest → p.1 ≤ (m : Int)) →
      (∃ q ∈ cur, (m : Int) ≤ q.1) →
      interpHull (m : Int) cur = some (optForest w k a b l m r) := by
    intro pre cur heq hpre hhead hright
    induction cur generalizing pre with
    | nil => obtain ⟨_, hq, _⟩ := hright; cases hq
    | cons p1 rest ih =>
      have hp1_le : p1.1 ≤ (m : Int) := hhead p1 rest rfl
      cases rest with
      | nil =>
        obtain ⟨q, hq, hmq⟩ := hright
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rw [hq] at hmq
        have heq_m : p1.1 = (m : Int) := by omega
        unfold interpHull
        rw [ite_eq_left heq_m]
        obtain ⟨y1, hy1, hpt1⟩ := hSound p1 (by rw [heq]; simp)
        have hy1m : y1 = m := by omega
        rw [hy1m] at hpt1
        have hge := (point_sound hw.arity hw.margin hw.terminal hpt1).2
        let big : Int := (p1.2 : Int) + (optForest w k a b l m r : Int) + 1
        obtain ⟨q0, hq0, hle0⟩ := hD (-big) 1 (by omega) _ hTight
        dsimp only at hle0
        have hq0_eq : q0 = p1 := by
          rw [heq, List.mem_append] at hq0
          rcases hq0 with hq0 | hq0
          · have hlt := hpre q0 hq0
            have h1 := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ (m : Int) - q0.1) (by omega : 0 ≤ big)
            have h2 : (-big) * q0.1 - (-big) * (m : Int) = big * ((m : Int) - q0.1) := by
              rw [Int.mul_sub, Int.neg_mul, Int.neg_mul]; omega
            omega
          · simpa using hq0
        rw [hq0_eq, heq_m] at hle0
        have hle_opt : p1.2 ≤ optForest w k a b l m r := by omega
        exact congrArg some (by omega)
      | cons p2 tail =>
        have hp12 : p1.1 < p2.1 :=
          (strictlyInc_drop_append (l1 := pre) (l2 := p1 :: p2 :: tail)
            (by rw [← heq]; exact hullChain_strictInc hH)).1
        unfold interpHull
        rw [ite_eq_right (by omega : ¬ (m : Int) < p1.1)]
        by_cases hm1 : (m : Int) = p1.1
        · rw [ite_eq_left hm1]
          obtain ⟨y1, hy1, hpt1⟩ := hSound p1 (by rw [heq]; simp)
          have hy1m : y1 = m := by omega
          rw [hy1m] at hpt1
          have hge := (point_sound hw.arity hw.margin hw.terminal hpt1).2
          have hedge := hull_edge_below_all hH hD heq hTight
          dsimp only at hedge
          have hzero : ((m : Int) - p1.1) * ((p2.2 : Int) - (p1.2 : Int)) = 0 := by
            rw [hm1, Int.sub_self, Int.zero_mul]
          rw [hzero] at hedge
          have hle_opt : 0 ≤ (optForest w k a b l m r : Int) - (p1.2 : Int) :=
            Int.le_of_mul_le_mul_left (by simpa [Int.mul_zero] using hedge) (by omega : 0 < p2.1 - p1.1)
          exact congrArg some (by omega)
        · rw [ite_eq_right hm1]
          by_cases hm2 : (m : Int) ≤ p2.1
          · rw [ite_eq_left hm2]
            by_cases hm2eq : (m : Int) = p2.1
            · rw [ite_eq_left hm2eq]
              obtain ⟨y2, hy2, hpt2⟩ := hSound p2 (by rw [heq]; simp)
              have hy2m : y2 = m := by omega
              rw [hy2m] at hpt2
              have hge := (point_sound hw.arity hw.margin hw.terminal hpt2).2
              have hedge := hull_edge_below_all hH hD heq hTight
              rw [hm2eq] at hedge
              have hle_opt : ((p2.2 : Int) - (p1.2 : Int)) ≤ ((optForest w k a b l m r : Int) - (p1.2 : Int)) :=
                Int.le_of_mul_le_mul_left hedge (by omega : 0 < p2.1 - p1.1)
              exact congrArg some (by omega)
            · rw [ite_eq_right hm2eq]
              obtain ⟨y1, hy1, hpt1⟩ := hSound p1 (by rw [heq]; simp)
              obtain ⟨y2, hy2, hpt2⟩ := hSound p2 (by rw [heq]; simp)
              have hy1_lt_m : y1 < m := by omega
              have hm_lt_y2 : m < y2 := by omega
              have hf1 := (point_sound hw.arity hw.margin hw.terminal hpt1).1
              have hf2 := (point_sound hw.arity hw.margin hw.terminal hpt2).1
              have hmod1 := mod_of_forest hw.arity hf1
              have hmodm := mod_of_forest hw.arity hf
              have hmod2 := mod_of_forest hw.arity hf2
              have hk1 : 0 < k - 1 := by have := hw.arity; omega
              have hdiv1 : (m - y1) % (k - 1) = 0 := by
                have hsame : (l + y1 + r + (m - y1)) % (k - 1) = (l + y1 + r) % (k - 1) := by
                  rw [show l + y1 + r + (m - y1) = l + m + r by omega, ← hmodm, hmod1]
                rw [Nat.add_mod] at hsame
                have hlt1 : (l + y1 + r) % (k - 1) < k - 1 := Nat.mod_lt _ hk1
                have hlt2 : (m - y1) % (k - 1) < k - 1 := Nat.mod_lt _ hk1
                by_cases hsum : (l + y1 + r) % (k - 1) + (m - y1) % (k - 1) < k - 1
                · rw [Nat.mod_eq_of_lt hsum] at hsame; omega
                · have hge' : k - 1 ≤ (l + y1 + r) % (k - 1) + (m - y1) % (k - 1) := by omega
                  rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)] at hsame; omega
              have hdiv2 : (y2 - m) % (k - 1) = 0 := by
                have hsame : (l + m + r + (y2 - m)) % (k - 1) = (l + m + r) % (k - 1) := by
                  rw [show l + m + r + (y2 - m) = l + y2 + r by omega, ← hmod2, hmodm]
                rw [Nat.add_mod] at hsame
                have hlt1 : (l + m + r) % (k - 1) < k - 1 := Nat.mod_lt _ hk1
                have hlt2 : (y2 - m) % (k - 1) < k - 1 := Nat.mod_lt _ hk1
                by_cases hsum : (l + m + r) % (k - 1) + (y2 - m) % (k - 1) < k - 1
                · rw [Nat.mod_eq_of_lt hsum] at hsame; omega
                · have hge' : k - 1 ≤ (l + m + r) % (k - 1) + (y2 - m) % (k - 1) := by omega
                  rw [Nat.mod_eq_sub_mod hge', Nat.mod_eq_of_lt (by omega)] at hsame; omega
              let d : Nat := (m - y1) / (k - 1)
              let f : Nat := (y2 - m) / (k - 1)
              have hd_eq : d * (k - 1) = m - y1 := by
                have hdm := Nat.div_add_mod (m - y1) (k - 1)
                change (k - 1) * d + (m - y1) % (k - 1) = m - y1 at hdm
                have hc : (k - 1) * d = d * (k - 1) := Nat.mul_comm ..
                omega
              have hf_eq : f * (k - 1) = y2 - m := by
                have hdm := Nat.div_add_mod (y2 - m) (k - 1)
                change (k - 1) * f + (y2 - m) % (k - 1) = y2 - m at hdm
                have hc : (k - 1) * f = f * (k - 1) := Nat.mul_comm ..
                omega
              have hd_pos : 0 < d := by
                cases hd0 : d with
                | zero => rw [hd0] at hd_eq; simp at hd_eq; omega
                | succ _ => omega
              have hf_pos : 0 < f := by
                cases hf0 : f with
                | zero => rw [hf0] at hf_eq; simp at hf_eq; omega
                | succ _ => omega
              have hy2_grid : y1 + (d + f) * (k - 1) = y2 := by
                rw [Nat.add_mul]; omega
              have hf2' : HasForest w k a b l (y1 + (d + f) * (k - 1)) r := by rwa [hy2_grid]
              have hconv := grid_convex hw.arity hl hr hf1 hf2'
              have hedge := hull_edge_below_all hH hD heq hTight
              let C : Int → Int → Prop := fun i z =>
                (i = -(d : Int) ∧ z = (p1.2 : Int)) ∨
                (i = 0 ∧ z = (optForest w k a b l m r : Int)) ∨
                (i = (f : Int) ∧ z = (p2.2 : Int))
              have eL : grid k y1 d (-(d : Int)) = y1 := by
                unfold grid; rw [show -(d : Int) + (d : Int) = 0 by omega]; simp
              have e0 : grid k y1 d 0 = m := by
                unfold grid; simp; omega
              have eR : grid k y1 d (f : Int) = y2 := by
                unfold grid; rw [show ((f : Int) + (d : Int)).toNat = d + f by omega]; exact hy2_grid
              have hx1 : (m : Int) - p1.1 = (d : Int) * ((k - 1 : Nat) : Int) := by
                rw [hy1, ← Int.ofNat_sub (Nat.le_of_lt hy1_lt_m), ← hd_eq, Int.natCast_mul]
              have hx2_m : p2.1 - (m : Int) = (f : Int) * ((k - 1 : Nat) : Int) := by
                rw [hy2, ← Int.ofNat_sub (Nat.le_of_lt hm_lt_y2), ← hf_eq, Int.natCast_mul]
              have hx2 : p2.1 - p1.1 = ((d : Int) + (f : Int)) * ((k - 1 : Nat) : Int) := by
                rw [Int.add_mul]; omega
              have hch := KaryBatch.exact_chord
                (fun i => (optForest w k a b l (grid k y1 d i) r : Int)) (-(d : Int)) (f : Int) C
                hconv
                (by
                  rintro i z (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · refine ⟨by omega, by omega, ?_⟩
                    rw [eL]; exact Int.ofNat_le.mpr (point_sound hw.arity hw.margin hw.terminal hpt1).2
                  · refine ⟨by omega, by omega, ?_⟩
                    rw [e0]; exact Int.le_refl _
                  · refine ⟨by omega, by omega, ?_⟩
                    rw [eR]; exact Int.ofNat_le.mpr (point_sound hw.arity hw.margin hw.terminal hpt2).2)
                (.inr (.inl ⟨rfl, by rw [e0]⟩))
                (d : Int) (f : Int) (p1.2 : Int) (p2.2 : Int)
                (by omega) (by omega) (by omega)
                (.inl ⟨rfl, rfl⟩) (.inr (.inr ⟨rfl, rfl⟩))
                (by
                  rintro i z (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · rw [show -(d : Int) + (d : Int) = 0 by omega, Int.zero_mul, Int.sub_self, Int.mul_zero]
                    exact Int.le_refl _
                  · dsimp only at hedge ⊢
                    rw [hx1, hx2] at hedge
                    have hk_pos : (0 : Int) < ((k - 1 : Nat) : Int) := by omega
                    have hmul : ((k - 1 : Nat) : Int) * ((d : Int) * ((p2.2 : Int) - (p1.2 : Int))) ≤
                                ((k - 1 : Nat) : Int) * (((d : Int) + (f : Int)) * ((optForest w k a b l m r : Int) - (p1.2 : Int))) := by
                      have s1 : ((k - 1 : Nat) : Int) * ((d : Int) * ((p2.2 : Int) - (p1.2 : Int))) =
                                (d : Int) * ((k - 1 : Nat) : Int) * ((p2.2 : Int) - (p1.2 : Int)) := by ac_rfl
                      have s2 : ((k - 1 : Nat) : Int) * (((d : Int) + (f : Int)) * ((optForest w k a b l m r : Int) - (p1.2 : Int))) =
                                ((d : Int) + (f : Int)) * ((k - 1 : Nat) : Int) * ((optForest w k a b l m r : Int) - (p1.2 : Int)) := by ac_rfl
                      omega
                    simpa using Int.le_of_mul_le_mul_left hmul hk_pos
                  · rw [Int.add_comm]; exact Int.le_refl _)
              rw [e0] at hch
              have hval := hch.1
              have hnum : (p2.1 - (m : Int)) * (p1.2 : Int) + ((m : Int) - p1.1) * (p2.2 : Int) =
                          (p2.1 - p1.1) * (optForest w k a b l m r : Int) := by
                rw [hx2_m, hx1, hx2]
                have e1 : (f : Int) * ((k - 1 : Nat) : Int) * (p1.2 : Int) +
                          (d : Int) * ((k - 1 : Nat) : Int) * (p2.2 : Int) =
                          ((k - 1 : Nat) : Int) * ((f : Int) * (p1.2 : Int) + (d : Int) * (p2.2 : Int)) := by
                  rw [Int.mul_add]
                  have t1 : (f : Int) * ((k - 1 : Nat) : Int) * (p1.2 : Int) = ((k - 1 : Nat) : Int) * ((f : Int) * (p1.2 : Int)) := by ac_rfl
                  have t2 : (d : Int) * ((k - 1 : Nat) : Int) * (p2.2 : Int) = ((k - 1 : Nat) : Int) * ((d : Int) * (p2.2 : Int)) := by ac_rfl
                  omega
                have e2 : ((d : Int) + (f : Int)) * ((k - 1 : Nat) : Int) * (optForest w k a b l m r : Int) =
                          ((k - 1 : Nat) : Int) * (((d : Int) + (f : Int)) * (optForest w k a b l m r : Int)) := by ac_rfl
                rw [e1, e2, hval]
              dsimp only
              rw [hnum, Int.mul_comm, Int.mul_ediv_cancel _ (by omega : p2.1 - p1.1 ≠ 0)]
              simp
          · rw [ite_eq_right hm2]
            apply ih (pre ++ [p1])
            · simp [heq]
            · intro p hp
              rw [List.mem_append] at hp
              rcases hp with hp | hp
              · exact hpre p hp
              · simp at hp; subst hp; omega
            · intro p r' hr'
              injection hr' with hp _; subst hp; omega
            · obtain ⟨q, hq, hmq⟩ := hright
              cases List.mem_cons.mp hq with
              | inl h => rw [h] at hmq; omega
              | inr hq => exact ⟨q, hq, hmq⟩
  apply walk [] H rfl (fun _ h => by cases h)
  · intro p rest heq
    subst heq
    cases List.mem_cons.mp hqL with
    | inl h => rw [h] at hmL; exact hmL
    | inr hqL => exact Int.le_trans (Int.le_of_lt (strictInc_head_lt (hullChain_strictInc hH) qL hqL)) hmL
  · exact ⟨qR, hqR, hmR⟩

/-! ### Linear-time integer bucket-sort lower hull (`bucketLowerHull`) -/

/-- Single-pass min/max of `x`-coordinates on a nonempty point list. -/
def minMaxXGo (lo hi : Int) : List Pt → Int × Int
  | [] => (lo, hi)
  | p :: ps => minMaxXGo (min lo p.1) (max hi p.1) ps

theorem minMaxXGo_spec (lo hi : Int) (ps : List Pt) :
    let r := minMaxXGo lo hi ps
    r.1 ≤ lo ∧ hi ≤ r.2 ∧ (∀ p ∈ ps, r.1 ≤ p.1 ∧ p.1 ≤ r.2) ∧
    (r.1 = lo ∨ ∃ p ∈ ps, r.1 = p.1) := by
  induction ps generalizing lo hi with
  | nil => simp [minMaxXGo]
  | cons p ps ih =>
    unfold minMaxXGo
    have hrec := ih (min lo p.1) (max hi p.1)
    dsimp only at hrec ⊢
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro q hq
      cases List.mem_cons.mp hq with
      | inl h => rw [h]; omega
      | inr h => exact hrec.2.2.1 q h
    · rcases hrec.2.2.2 with h | ⟨q, hq, heq⟩
      · by_cases hcmp : lo ≤ p.1
        · left; omega
        · right; exact ⟨p, by simp, by omega⟩
      · right; exact ⟨q, List.mem_cons_of_mem _ hq, heq⟩

/-- Fold a list of points into an `Array (Option Nat)` of bucket minima indexed by `(x - lo) / stride`. -/
def fillBuckets (stride : Nat) (lo : Int) (arr : Array (Option Nat)) : List Pt → Array (Option Nat)
  | [] => arr
  | p :: ps =>
      let idx := (p.1 - lo).toNat / stride
      let cur := (arr[idx]?).join
      let nxt := match cur with | some old => min old p.2 | none => p.2
      fillBuckets stride lo (arr.setIfInBounds idx (some nxt)) ps

theorem fillBuckets_size (stride : Nat) (lo : Int) (arr : Array (Option Nat)) (ps : List Pt) :
    (fillBuckets stride lo arr ps).size = arr.size := by
  induction ps generalizing arr with
  | nil => rfl
  | cons p ps ih => simp [fillBuckets, ih, Array.size_setIfInBounds]

/-- Extract nonempty buckets in strictly increasing `x`-order. -/
def extractBucketsGo (stride : Nat) (lo : Int) (arr : Array (Option Nat)) (idx : Nat) :
    Nat → List Pt
  | 0 => []
  | rem + 1 =>
      let rest := extractBucketsGo stride lo arr (idx + 1) rem
      match arr[idx]? with
      | some (some c) => (lo + ((idx * stride : Nat) : Int), c) :: rest
      | _ => rest

theorem extractBucketsGo_mem (stride : Nat) (lo : Int) (arr : Array (Option Nat)) :
    ∀ (rem idx : Nat) {q : Pt},
      q ∈ extractBucketsGo stride lo arr idx rem ↔
      ∃ j, idx ≤ j ∧ j < idx + rem ∧
        arr[j]? = some (some q.2) ∧ q.1 = lo + ((j * stride : Nat) : Int)
  | 0, idx, q => by simp [extractBucketsGo]; omega
  | rem + 1, idx, q => by
    unfold extractBucketsGo
    cases hEq : arr[idx]? with
    | none =>
      simp only [extractBucketsGo_mem stride lo arr rem (idx + 1)]
      constructor
      · rintro ⟨j, hj1, hj2, ha, hx⟩; exact ⟨j, by omega, by omega, ha, hx⟩
      · rintro ⟨j, hj1, hj2, ha, hx⟩
        by_cases hje : j = idx
        · subst hje; rw [hEq] at ha; cases ha
        · exact ⟨j, by omega, by omega, ha, hx⟩
    | some opt =>
      cases opt with
      | none =>
        simp only [extractBucketsGo_mem stride lo arr rem (idx + 1)]
        constructor
        · rintro ⟨j, hj1, hj2, ha, hx⟩; exact ⟨j, by omega, by omega, ha, hx⟩
        · rintro ⟨j, hj1, hj2, ha, hx⟩
          by_cases hje : j = idx
          · subst hje; rw [hEq] at ha; cases ha
          · exact ⟨j, by omega, by omega, ha, hx⟩
      | some c =>
        simp only [List.mem_cons, extractBucketsGo_mem stride lo arr rem (idx + 1)]
        constructor
        · rintro (rfl | ⟨j, hj1, hj2, ha, hx⟩)
          · exact ⟨idx, Nat.le_refl _, by omega, hEq, rfl⟩
          · exact ⟨j, by omega, by omega, ha, hx⟩
        · rintro ⟨j, hj1, hj2, ha, hx⟩
          by_cases hje : j = idx
          · subst hje
            rw [hEq] at ha
            injection ha with ha'
            injection ha' with hc
            left; exact Prod.ext hx hc.symm
          · right; exact ⟨j, by omega, by omega, ha, hx⟩

theorem extractBucketsGo_strictInc {stride : Nat} (hstride : 0 < stride)
    (lo : Int) (arr : Array (Option Nat)) :
    ∀ (rem idx : Nat), StrictlyInc (extractBucketsGo stride lo arr idx rem)
  | 0, _ => trivial
  | rem + 1, idx => by
    unfold extractBucketsGo
    have hrec := extractBucketsGo_strictInc hstride lo arr rem (idx + 1)
    cases hEq : arr[idx]? with
    | none => exact hrec
    | some opt =>
      cases opt with
      | none => exact hrec
      | some c =>
        cases hrest : extractBucketsGo stride lo arr (idx + 1) rem with
        | nil => trivial
        | cons q qs =>
          rw [hrest] at hrec
          have hq : q ∈ extractBucketsGo stride lo arr (idx + 1) rem := by rw [hrest]; simp
          obtain ⟨j, hj1, _, _, hqx⟩ := (extractBucketsGo_mem stride lo arr rem (idx + 1)).mp hq
          have hlt : idx * stride < j * stride := Nat.mul_lt_mul_of_pos_right (by omega) hstride
          exact ⟨by rw [hqx]; omega, hrec⟩

/-- Linear-time `O(|pts| + span)` integer bucket-sort lower hull for points in one residue class mod `stride`. -/
def bucketLowerHull (stride : Nat) (pts : List Pt) : List Pt :=
  if stride = 0 then lowerHull pts
  else
    match pts with
    | [] => []
    | p₀ :: rest =>
        let (lo, hi) := minMaxXGo p₀.1 p₀.1 rest
        let span := (hi - lo).toNat / stride + 1
        let arr := fillBuckets stride lo (Array.replicate span none) (p₀ :: rest)
        let sorted := extractBucketsGo stride lo arr 0 arr.size
        (buildRevHull [] sorted).reverse

theorem bucketLowerHull_chain (stride : Nat) (pts : List Pt) :
    HullChain (bucketLowerHull stride pts) := by
  unfold bucketLowerHull
  by_cases hs0 : stride = 0
  · rw [ite_eq_left hs0]; exact lowerHull_chain pts
  · rw [ite_eq_right hs0]
    cases pts with
    | nil => trivial
    | cons p₀ rest =>
      dsimp only
      apply revHull_to_hullChain
      exact buildRevHull_revHull trivial (extractBucketsGo_strictInc (by omega) _ _ _ _)
        (fun _ h => by cases h)

private theorem fillBuckets_inv {stride : Nat} (hstride : 0 < stride) {lo hi : Int}
    (allPts : List Pt) (hcong : ∀ p ∈ allPts, (p.1 - lo) % (stride : Int) = 0)
    (hbounds : ∀ p ∈ allPts, lo ≤ p.1 ∧ p.1 ≤ hi) :
    ∀ (ps : List Pt) (arr : Array (Option Nat)),
      arr.size = (hi - lo).toNat / stride + 1 →
      (∀ p ∈ ps, p ∈ allPts) →
      (∀ (j c : Nat), arr[j]? = some (some c) → (lo + ((j * stride : Nat) : Int), c) ∈ allPts) →
      let res := fillBuckets stride lo arr ps
      (∀ (j c : Nat), res[j]? = some (some c) → (lo + ((j * stride : Nat) : Int), c) ∈ allPts) ∧
      (∀ (j c : Nat), arr[j]? = some (some c) → ∃ c', res[j]? = some (some c') ∧ c' ≤ c) ∧
      (∀ p ∈ ps, ∃ c', res[(p.1 - lo).toNat / stride]? = some (some c') ∧ c' ≤ p.2)
  | [], arr, _, _, hSound => ⟨hSound, fun j c h => ⟨c, h, Nat.le_refl _⟩, fun _ h => by cases h⟩
  | p :: ps, arr, hsz, hSub, hSound => by
    unfold fillBuckets
    let idx := (p.1 - lo).toNat / stride
    let cur := (arr[idx]?).join
    let nxt := match cur with | some old => min old p.2 | none => p.2
    let arr' := arr.setIfInBounds idx (some nxt)
    have hpAll : p ∈ allPts := hSub p (by simp)
    have hpB := hbounds p hpAll
    have hpC := hcong p hpAll
    have hidx_lt : idx < arr.size := by
      have hdiv : (p.1 - lo).toNat / stride ≤ (hi - lo).toNat / stride :=
        Nat.div_le_div_right (by omega)
      omega
    have hpx : lo + ((idx * stride : Nat) : Int) = p.1 := by
      have hmodNat : (p.1 - lo).toNat % stride = 0 := by
        have h1 : (((p.1 - lo).toNat : Nat) : Int) = p.1 - lo := Int.toNat_of_nonneg (by omega)
        have h2 : (((p.1 - lo).toNat % stride : Nat) : Int) = (p.1 - lo) % (stride : Int) := by
          rw [Int.natCast_emod, h1]
        omega
      have hdiv := Nat.div_add_mod (p.1 - lo).toNat stride
      rw [hmodNat, Nat.add_zero, Nat.mul_comm] at hdiv
      have h1 : (((p.1 - lo).toNat : Nat) : Int) = p.1 - lo := Int.toNat_of_nonneg (by omega)
      have h2 : ((idx * stride : Nat) : Int) = ((p.1 - lo).toNat : Int) := by
        dsimp only [idx]; rw [hdiv]
      omega
    have harr'_get : ∀ j, arr'[j]? = if j = idx then some (some nxt) else arr[j]? := by
      intro j
      dsimp only [arr']
      rw [Array.getElem?_setIfInBounds]
      by_cases hji : j = idx
      · subst hji; simp [hidx_lt]
      · simp [hji, Ne.symm hji]
    have hSound' : ∀ j c, arr'[j]? = some (some c) → (lo + ((j * stride : Nat) : Int), c) ∈ allPts := by
      intro j c hj
      rw [harr'_get j] at hj
      by_cases hji : j = idx
      · subst hji
        simp only [ite_true, Option.some.injEq] at hj
        subst hj
        cases hcur : arr[idx]? with
        | none =>
          have : nxt = p.2 := by simp [nxt, cur, hcur]
          rw [this, hpx]; exact hpAll
        | some opt =>
          cases opt with
          | none =>
            have : nxt = p.2 := by simp [nxt, cur, hcur]
            rw [this, hpx]; exact hpAll
          | some old =>
            have : nxt = min old p.2 := by simp [nxt, cur, hcur]
            rw [this]
            by_cases hcmp : old ≤ p.2
            · rw [Nat.min_eq_left hcmp]; exact hSound idx old hcur
            · rw [Nat.min_eq_right (by omega)]; rw [hpx]; exact hpAll
      · rw [ite_eq_right hji] at hj
        exact hSound j c hj
    have hsz' : arr'.size = (hi - lo).toNat / stride + 1 := by
      dsimp only [arr']; rw [Array.size_setIfInBounds]; exact hsz
    have hrec := fillBuckets_inv hstride allPts hcong hbounds ps arr' hsz'
      (fun q hq => hSub q (List.mem_cons_of_mem _ hq)) hSound'
    refine ⟨hrec.1, ?_, ?_⟩
    · intro j c hj
      by_cases hji : j = idx
      · subst hji
        have hnxt_le : nxt ≤ c := by
          dsimp only [nxt, cur]; rw [hj]; exact Nat.min_le_left _ _
        obtain ⟨c', hc', hle'⟩ := hrec.2.1 idx nxt (by rw [harr'_get]; simp)
        exact ⟨c', hc', Nat.le_trans hle' hnxt_le⟩
      · exact hrec.2.1 j c (by rw [harr'_get, ite_eq_right hji]; exact hj)
    · intro q hq
      cases List.mem_cons.mp hq with
      | inl h =>
        subst h
        have hnxt_le : nxt ≤ q.2 := by
          dsimp only [nxt, cur]
          cases arr[idx]? with
          | none => simp
          | some opt => cases opt with | none => simp | some _ => exact Nat.min_le_right _ _
        obtain ⟨c', hc', hle'⟩ := hrec.2.1 idx nxt (by rw [harr'_get]; simp)
        exact ⟨c', hc', Nat.le_trans hle' hnxt_le⟩
      | inr h => exact hrec.2.2 q h

theorem bucketLowerHull_subset {stride : Nat} {pts : List Pt}
    (hcong : ∀ p ∈ pts, ∀ q ∈ pts, (p.1 - q.1) % (stride : Int) = 0)
    {q : Pt} (hq : q ∈ bucketLowerHull stride pts) : q ∈ pts := by
  unfold bucketLowerHull at hq
  by_cases hs0 : stride = 0
  · rw [ite_eq_left hs0] at hq; exact lowerHull_subset hq
  · rw [ite_eq_right hs0] at hq
    cases pts with
    | nil => cases hq
    | cons p₀ rest =>
      dsimp only at hq
      rw [List.mem_reverse] at hq
      have hspec := minMaxXGo_spec p₀.1 p₀.1 rest
      let mm := minMaxXGo p₀.1 p₀.1 rest
      have hlo_mem : ∃ p ∈ p₀ :: rest, mm.1 = p.1 := by
        rcases hspec.2.2.2 with h | ⟨p, hp, heq⟩
        · exact ⟨p₀, by simp, h⟩
        · exact ⟨p, List.mem_cons_of_mem _ hp, heq⟩
      obtain ⟨plo, hplo, hlo_eq⟩ := hlo_mem
      have hcongLo : ∀ p ∈ p₀ :: rest, (p.1 - mm.1) % (stride : Int) = 0 := by
        intro p hp; rw [hlo_eq]; exact hcong p hp plo hplo
      have hbounds : ∀ p ∈ p₀ :: rest, mm.1 ≤ p.1 ∧ p.1 ≤ mm.2 := by
        intro p hp
        cases List.mem_cons.mp hp with
        | inl h => rw [h]; exact ⟨hspec.1, hspec.2.1⟩
        | inr h => exact hspec.2.2.1 p h
      have hinitSound : ∀ j c, (Array.replicate ((mm.2 - mm.1).toNat / stride + 1) (none : Option Nat))[j]? =
          some (some c) → (mm.1 + ((j * stride : Nat) : Int), c) ∈ p₀ :: rest := by
        intro j c hj
        rw [Array.getElem?_replicate] at hj
        split at hj <;> cases hj
      have hinv := fillBuckets_inv (by omega : 0 < stride) (p₀ :: rest) hcongLo hbounds
        (p₀ :: rest) (Array.replicate ((mm.2 - mm.1).toNat / stride + 1) none)
        (Array.size_replicate) (fun _ h => h) hinitSound
      have hsub := buildRevHull_subset hq
      rcases hsub with h | h
      · cases h
      · obtain ⟨j, _, _, ha, hx⟩ := (extractBucketsGo_mem stride mm.1 _ _ 0).mp h
        have hmem := hinv.1 j q.2 ha
        rwa [← hx] at hmem

theorem bucketLowerHull_dominates {stride : Nat} {pts : List Pt}
    (hcong : ∀ p ∈ pts, ∀ q ∈ pts, (p.1 - q.1) % (stride : Int) = 0) :
    Dominates (bucketLowerHull stride pts) pts := by
  unfold bucketLowerHull
  by_cases hs0 : stride = 0
  · rw [ite_eq_left hs0]; exact lowerHull_dominates pts
  · rw [ite_eq_right hs0]
    cases pts with
    | nil => exact Dominates.refl []
    | cons p₀ rest =>
      dsimp only
      have hspec := minMaxXGo_spec p₀.1 p₀.1 rest
      let mm := minMaxXGo p₀.1 p₀.1 rest
      have hlo_mem : ∃ p ∈ p₀ :: rest, mm.1 = p.1 := by
        rcases hspec.2.2.2 with h | ⟨p, hp, heq⟩
        · exact ⟨p₀, by simp, h⟩
        · exact ⟨p, List.mem_cons_of_mem _ hp, heq⟩
      obtain ⟨plo, hplo, hlo_eq⟩ := hlo_mem
      have hcongLo : ∀ p ∈ p₀ :: rest, (p.1 - mm.1) % (stride : Int) = 0 := by
        intro p hp; rw [hlo_eq]; exact hcong p hp plo hplo
      have hbounds : ∀ p ∈ p₀ :: rest, mm.1 ≤ p.1 ∧ p.1 ≤ mm.2 := by
        intro p hp
        cases List.mem_cons.mp hp with
        | inl h => rw [h]; exact ⟨hspec.1, hspec.2.1⟩
        | inr h => exact hspec.2.2.1 p h
      have hinitSound : ∀ j c, (Array.replicate ((mm.2 - mm.1).toNat / stride + 1) (none : Option Nat))[j]? =
          some (some c) → (mm.1 + ((j * stride : Nat) : Int), c) ∈ p₀ :: rest := by
        intro j c hj
        rw [Array.getElem?_replicate] at hj
        split at hj <;> cases hj
      have hinv := fillBuckets_inv (by omega : 0 < stride) (p₀ :: rest) hcongLo hbounds
        (p₀ :: rest) (Array.replicate ((mm.2 - mm.1).toNat / stride + 1) none)
        (Array.size_replicate) (fun _ h => h) hinitSound
      let arr := fillBuckets stride mm.1 (Array.replicate ((mm.2 - mm.1).toNat / stride + 1) none) (p₀ :: rest)
      let sorted := extractBucketsGo stride mm.1 arr 0 arr.size
      have hDomBuild := buildRevHull_dominates (st := []) (xs := sorted) trivial
        (extractBucketsGo_strictInc (by omega) mm.1 arr arr.size 0) (fun _ h => by cases h)
      have hDomRev : Dominates (buildRevHull [] sorted).reverse sorted := by
        intro A B hB z hz
        obtain ⟨q, hq, hle⟩ := hDomBuild A B hB z (by simpa using hz)
        exact ⟨q, List.mem_reverse.mpr hq, hle⟩
      apply hDomRev.trans
      intro A B hB p hp
      obtain ⟨c', hc', hle'⟩ := hinv.2.2 p hp
      have hpB := hbounds p hp
      have hpC := hcongLo p hp
      have hszArr : arr.size = (mm.2 - mm.1).toNat / stride + 1 := by
        dsimp only [arr]; rw [fillBuckets_size, Array.size_replicate]
      have hidx_lt : (p.1 - mm.1).toNat / stride < arr.size := by
        have hdiv : (p.1 - mm.1).toNat / stride ≤ (mm.2 - mm.1).toNat / stride :=
          Nat.div_le_div_right (by omega)
        omega
      have hpx : mm.1 + (((p.1 - mm.1).toNat / stride * stride : Nat) : Int) = p.1 := by
        have hmodNat : (p.1 - mm.1).toNat % stride = 0 := by
          have h1 : (((p.1 - mm.1).toNat : Nat) : Int) = p.1 - mm.1 := Int.toNat_of_nonneg (by omega)
          have h2 : (((p.1 - mm.1).toNat % stride : Nat) : Int) = (p.1 - mm.1) % (stride : Int) := by
            rw [Int.natCast_emod, h1]
          omega
        have hdiv := Nat.div_add_mod (p.1 - mm.1).toNat stride
        rw [hmodNat, Nat.add_zero, Nat.mul_comm] at hdiv
        have h1 : (((p.1 - mm.1).toNat : Nat) : Int) = p.1 - mm.1 := Int.toNat_of_nonneg (by omega)
        have h2 : (((p.1 - mm.1).toNat / stride * stride : Nat) : Int) = ((p.1 - mm.1).toNat : Int) := by
          rw [hdiv]
        omega
      have hmemSorted : (p.1, c') ∈ sorted :=
        (extractBucketsGo_mem stride mm.1 arr arr.size 0).mpr
          ⟨(p.1 - mm.1).toNat / stride, Nat.zero_le _, by omega, hc', hpx.symm⟩
      refine ⟨(p.1, c'), hmemSorted, ?_⟩
      have hmul := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hle') hB
      dsimp only
      omega

/-! ### 9. Linear-time `O(M + |H|)` monotonic two-pointer hull sweep (`sweepHull`) -/

/-- Advance a hull past all edges strictly left of `y`. -/
def advanceHull (y : Int) : List Pt → List Pt
  | p1 :: p2 :: rest => if p2.1 < y then advanceHull y (p2 :: rest) else p1 :: p2 :: rest
  | H => H

/-- Evaluate `interpHull y` in `O(1)` at the current head of an already-advanced hull. -/
def interpHead (y : Int) : List Pt → Option Nat
  | [] => none
  | [p] => if p.1 = y then some p.2 else none
  | p1 :: p2 :: _ =>
      if y < p1.1 then none
      else if y = p1.1 then some p1.2
      else if y ≤ p2.1 then
        if y = p2.1 then some p2.2
        else
          let num : Int := (p2.1 - y) * (p1.2 : Int) + (y - p1.1) * (p2.2 : Int)
          some (num / (p2.1 - p1.1)).toNat
      else none

theorem interpHead_advanceHull (y : Int) :
    ∀ {H : List Pt}, StrictlyInc H → interpHead y (advanceHull y H) = interpHull y H
  | [], _ => rfl
  | [_], _ => rfl
  | p1 :: p2 :: rest, hinc => by
    unfold advanceHull interpHull
    have hp12 : p1.1 < p2.1 := hinc.1
    by_cases hlt : p2.1 < y
    · rw [ite_eq_left hlt]
      rw [ite_eq_right (by omega : ¬ y < p1.1), ite_eq_right (by omega : ¬ y = p1.1),
          ite_eq_right (by omega : ¬ y ≤ p2.1)]
      exact interpHead_advanceHull y hinc.2
    · rw [ite_eq_right hlt]
      unfold interpHead
      by_cases h1 : y < p1.1
      · simp [h1]
      · by_cases h2 : y = p1.1
        · simp [h2]
        · have h3 : y ≤ p2.1 := by omega
          simp [h1, h2, h3]

theorem advanceHull_mono {y₁ y₂ : Int} (hle : y₁ ≤ y₂) :
    ∀ H : List Pt, advanceHull y₂ (advanceHull y₁ H) = advanceHull y₂ H
  | [] => rfl
  | [_] => rfl
  | p1 :: p2 :: rest => by
    by_cases h1 : p2.1 < y₁
    · have h2 : p2.1 < y₂ := by omega
      have e1 : advanceHull y₁ (p1 :: p2 :: rest) = advanceHull y₁ (p2 :: rest) := by
        rw [advanceHull, ite_eq_left h1]
      have e2 : advanceHull y₂ (p1 :: p2 :: rest) = advanceHull y₂ (p2 :: rest) := by
        rw [advanceHull, ite_eq_left h2]
      rw [e1, e2]
      exact advanceHull_mono hle (p2 :: rest)
    · have e1 : advanceHull y₁ (p1 :: p2 :: rest) = p1 :: p2 :: rest := by
        rw [advanceHull, ite_eq_right h1]
      rw [e1]

/-- Monotonic two-pointer sweep filling `arr[m]` for `m = m0, m0 + h, ..., ≤ hi` in `O(|H| + (hi - m0)/h)` time! -/
def sweepHullGo (h m hi : Nat) (H : List Pt) (arr : Array (Option Nat)) : Nat → Array (Option Nat)
  | 0 => arr
  | rem + 1 =>
      if hi < m then arr
      else
        let H' := advanceHull (m : Int) H
        let arr' := arr.setIfInBounds m (interpHead (m : Int) H')
        sweepHullGo h (m + h) hi H' arr' rem

/-- Fill an array of length `hi + 1` with `interpHull m H` for every `m ∈ [start, hi]`
satisfying `m % h = first % h`, in `O(|H| + hi + 1)` time including array allocation. -/
def sweepHull (h first hi : Nat) (H : List Pt) : Array (Option Nat) :=
  let arr0 := Array.replicate (hi + 1) none
  if h = 0 ∨ hi < first then arr0
  else sweepHullGo h first hi H arr0 ((hi - first) / h + 1)

private theorem sweepHullGo_size (h : Nat) :
    ∀ (rem m hi : Nat) (H : List Pt) (arr : Array (Option Nat)),
      (sweepHullGo h m hi H arr rem).size = arr.size
  | 0, _, _, _, _ => rfl
  | rem + 1, m, hi, H, arr => by
    unfold sweepHullGo
    split
    · rfl
    · rw [sweepHullGo_size, Array.size_setIfInBounds]

private theorem sweepHullGo_get (h : Nat) (hh : 0 < h) (H0 : List Pt) (hinc : StrictlyInc H0) :
    ∀ (rem m hi : Nat) (arr : Array (Option Nat)),
      arr.size = hi + 1 →
      (∀ x, m ≤ x → x ≤ hi → (x - m) % h = 0 → x < m + rem * h) →
      ∀ x, x ≤ hi →
        ((sweepHullGo h m hi (advanceHull (m : Int) H0) arr rem)[x]?).join =
          if m ≤ x ∧ (x - m) % h = 0 then interpHull (x : Int) H0 else (arr[x]?).join
  | 0, m, hi, arr, _, hfuel, x, hx => by
    unfold sweepHullGo
    by_cases hc : m ≤ x ∧ (x - m) % h = 0
    · have := hfuel x hc.1 hx hc.2; simp at this; omega
    · rw [ite_eq_right hc]
  | rem + 1, m, hi, arr, hsz, hfuel, x, hx => by
    unfold sweepHullGo
    by_cases hgt : hi < m
    · rw [ite_eq_left hgt, ite_eq_right (by omega : ¬ (m ≤ x ∧ (x - m) % h = 0))]
    · rw [ite_eq_right hgt]
      dsimp only
      have hadv_same : advanceHull (m : Int) (advanceHull (m : Int) H0) = advanceHull (m : Int) H0 :=
        advanceHull_mono (Int.le_refl _) H0
      rw [hadv_same]
      have hadv_next : advanceHull ((m + h : Nat) : Int) (advanceHull (m : Int) H0) =
          advanceHull ((m + h : Nat) : Int) H0 :=
        advanceHull_mono (by omega) H0
      let arr' := arr.setIfInBounds m (interpHead (m : Int) (advanceHull (m : Int) H0))
      have hsz' : arr'.size = hi + 1 := by dsimp only [arr']; rw [Array.size_setIfInBounds, hsz]
      have hfuel' : ∀ z, m + h ≤ z → z ≤ hi → (z - (m + h)) % h = 0 → z < m + h + rem * h := by
        intro z hz1 hz2 hmod
        have hmod0 : (z - m) % h = 0 := by
          rw [show z - m = (z - (m + h)) + h by omega, Nat.add_mod_right]; exact hmod
        have := hfuel z (by omega) hz2 hmod0
        rw [Nat.succ_mul] at this
        omega
      have hrec := sweepHullGo_get h hh H0 hinc rem (m + h) hi arr' hsz' hfuel' x hx
      rw [← hadv_next] at hrec
      have hres : ((sweepHullGo h (m + h) hi (advanceHull (m : Int) H0) arr' rem)[x]?).join =
          if m + h ≤ x ∧ (x - (m + h)) % h = 0 then interpHull (x : Int) H0 else (arr'[x]?).join := by
        have hstep_eq : sweepHullGo h (m + h) hi (advanceHull (m : Int) H0) arr' rem =
            sweepHullGo h (m + h) hi (advanceHull ((m + h : Nat) : Int) (advanceHull (m : Int) H0)) arr' rem := by
          cases rem with
          | zero => rfl
          | succ r' =>
            unfold sweepHullGo
            by_cases hhi' : hi < m + h
            · rw [ite_eq_left hhi', ite_eq_left hhi']
            · rw [ite_eq_right hhi', ite_eq_right hhi', advanceHull_mono (Int.le_refl _)]
        rw [hstep_eq]; exact hrec
      rw [hres]
      by_cases hxm : x = m
      · subst x
        rw [ite_eq_right (by omega : ¬ (m + h ≤ m ∧ (m - (m + h)) % h = 0)),
            ite_eq_left ⟨Nat.le_refl _, by simp⟩]
        dsimp only [arr']
        rw [Array.getElem?_setIfInBounds, ite_eq_left rfl, ite_eq_left (by omega : m < arr.size)]
        exact interpHead_advanceHull (m : Int) hinc
      · have harr'_x : (arr'[x]?).join = (arr[x]?).join := by
          dsimp only [arr']
          rw [Array.getElem?_setIfInBounds, ite_eq_right (Ne.symm hxm)]
        rw [harr'_x]
        by_cases hcond : m ≤ x ∧ (x - m) % h = 0
        · have hge : m + h ≤ x := by
            have hpos : 0 < x - m := by omega
            have hd := Nat.div_add_mod (x - m) h
            rw [hcond.2, Nat.add_zero] at hd
            have hdiv : 1 ≤ (x - m) / h := by
              by_cases hz : (x - m) / h = 0
              · rw [hz, Nat.mul_zero] at hd; omega
              · exact Nat.pos_of_ne_zero hz
            have hmul := Nat.mul_le_mul_left h hdiv
            rw [Nat.mul_one] at hmul; omega
          have hmod' : (x - (m + h)) % h = 0 := by
            have h1 := hcond.2
            rw [show x - m = (x - (m + h)) + h by omega, Nat.add_mod_right] at h1
            exact h1
          rw [ite_eq_left ⟨hge, hmod'⟩, ite_eq_left hcond]
        · have hnot : ¬ (m + h ≤ x ∧ (x - (m + h)) % h = 0) := by
            rintro ⟨hge, hmod'⟩
            apply hcond
            refine ⟨by omega, ?_⟩
            rw [show x - m = (x - (m + h)) + h by omega, Nat.add_mod_right]
            exact hmod'
          rw [ite_eq_right hnot, ite_eq_right hcond]

theorem sweepHull_get {h first hi : Nat} {H : List Pt}
    (hh : 0 < h) (hinc : StrictlyInc H) (x : Nat) (hx : x ≤ hi) :
    ((sweepHull h first hi H)[x]?).join =
      if first ≤ x ∧ (x - first) % h = 0 then interpHull (x : Int) H else none := by
  unfold sweepHull
  by_cases hbad : h = 0 ∨ hi < first
  · rw [ite_eq_left hbad]
    have hnot : ¬ (first ≤ x ∧ (x - first) % h = 0) := by omega
    rw [ite_eq_right hnot]
    have hlt : x < hi + 1 := by omega
    simp [hlt]
  · rw [ite_eq_right hbad]
    have hgt : first ≤ hi := by omega
    have hstep0 : sweepHullGo h first hi H (Array.replicate (hi + 1) none) ((hi - first) / h + 1) =
        sweepHullGo h first hi (advanceHull (first : Int) H) (Array.replicate (hi + 1) none) ((hi - first) / h + 1) := by
      unfold sweepHullGo
      rw [ite_eq_right (by omega : ¬ hi < first), ite_eq_right (by omega : ¬ hi < first),
          advanceHull_mono (Int.le_refl _)]
    rw [hstep0]
    have hfuel : ∀ z, first ≤ z → z ≤ hi → (z - first) % h = 0 →
        z < first + ((hi - first) / h + 1) * h := by
      intro z hz1 hz2 _
      have hd := Nat.div_add_mod (hi - first) h
      have hmod := Nat.mod_lt (hi - first) hh
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ h]
      omega
    have hres := sweepHullGo_get h hh H hinc ((hi - first) / h + 1) first hi
      (Array.replicate (hi + 1) none) Array.size_replicate hfuel x hx
    rw [hres]
    have hnone : ((Array.replicate (hi + 1) (none : Option Nat))[x]?).join = none := by
      have hlt : x < hi + 1 := by omega
      simp [hlt]
    rw [hnone]

end KaryAlphabetic.V6
