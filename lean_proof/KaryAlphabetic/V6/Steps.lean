import KaryAlphabetic.V6.Complexity

/-! Local loop charges. The first projection is executable. The second counts
visits, charging reserved fuel for bounded inner scans and slots for allocation. -/
namespace KaryAlphabetic.V6.Steps

abbrev Counted (α : Type) := α × Nat
abbrev Row := Array (Option Nat)

def emit (p : Pt) (r : Counted (List Pt)) : Counted (List Pt) :=
  (p :: r.1, r.2 + 1)

def mink (f : Int) : List Pt → List Pt → Counted (List Pt)
  | [], _ | _, [] => ([],0)
  | [a], b :: bs => emit (f*a.1+b.1,a.2+b.2) (mink f [a] bs)
  | a :: a' :: as, [b] => emit (f*a.1+b.1,a.2+b.2) (mink f (a'::as) [b])
  | a :: a' :: as, b :: b' :: bs =>
    let p := (f*a.1+b.1,a.2+b.2)
    if ((a'.2:Int)-a.2)*(b'.1-b.1) ≤ ((b'.2:Int)-b.2)*(a'.1-a.1)*f then
      emit p (mink f (a'::as) (b::b'::bs))
    else emit p (mink f (a::a'::as) (b'::bs))
termination_by xs ys => xs.length + ys.length

theorem mink_spec (f : Int) (xs ys : List Pt) :
    (mink f xs ys).1 = minkGo f xs ys ∧
    (mink f xs ys).2 = (minkGo f xs ys).length ∧
    (minkGo f xs ys).length ≤ xs.length + ys.length := by
  induction xs, ys using mink.induct f with
  | case1 | case2 => simp [mink,minkGo]
  | case3 _ _ _ ih | case4 _ _ _ _ ih =>
    rw [mink,minkGo]
    simp only [emit, ih.1, ih.2.1, List.length_cons]
    have := ih.2.2
    simp only [List.length_cons] at *
    simp only [true_and]; omega
  | case5 _ _ _ _ _ _ h ih | case6 _ _ _ _ _ _ h ih =>
    rw [mink,minkGo]
    simp only [h, ↓reduceIte, emit, ih.1, ih.2.1, List.length_cons]
    have := ih.2.2
    simp only [List.length_cons] at *
    simp only [true_and]; omega

def push (p : Pt) : List Pt → Counted (List Pt)
  | b::a::xs =>
    if decTurn a b p then (p::b::a::xs,1)
    else let r := push p (a::xs); (r.1,r.2+1)
  | st => (p::st,1)

theorem push_spec (p : Pt) (st : List Pt) :
    (push p st).1 = pushHull p st ∧
    (push p st).2 + (push p st).1.length = st.length + 2 := by
  induction st with
  | nil => simp [push,pushHull]
  | cons b st ih =>
    cases st with
    | nil => simp [push,pushHull]
    | cons a xs =>
      rw [push,pushHull]
      split
      · simp; omega
      · have := ih.2
        simp only [ih.1, List.length_cons] at *
        simp only [true_and]; omega

def stack (st : List Pt) : List Pt → Counted (List Pt)
  | [] => (st,0)
  | x::xs =>
    let p := push x st
    let r := stack p.1 xs
    (r.1,p.2+r.2)

theorem stack_spec (st xs : List Pt) :
    (stack st xs).1 = buildRevHull st xs ∧
    (stack st xs).2 + (stack st xs).1.length = st.length + 2*xs.length := by
  induction xs generalizing st with
  | nil => simp [stack,buildRevHull]
  | cons x xs ih =>
    rw [stack,buildRevHull]
    refine ⟨(ih _).1.trans (by rw [(push_spec x st).1]), ?_⟩
    have := (ih (push x st).1).2
    have := (push_spec x st).2
    simp only [List.length_cons]
    omega

theorem extracted (s : Nat) (l : Int) (a : Row) (i n : Nat) :
    (extractBucketsGo s l a i n).length ≤ n := by
  induction n generalizing i with
  | zero => simp [extractBucketsGo]
  | succ n ih =>
    rw [extractBucketsGo]
    have := ih (i+1)
    split <;> simp only [List.length_cons] <;> omega

def span (s : Nat) : List Pt → Nat
  | [] => 0
  | p::ps =>
    let r := minMaxXGo p.1 p.1 ps
    (r.2-r.1).toNat / s + 1

theorem span_bound (s : Nat) (pts : List Pt) (lo hi : Int)
    (h : ∀ p ∈ pts, lo ≤ p.1 ∧ p.1 ≤ hi) :
    span s pts ≤ (hi-lo).toNat / s + 1 := by
  cases pts with
  | nil => simp [span]
  | cons p ps =>
    have h0 := h p (by simp)
    have bounds : ∀ xs : List Pt, ∀ a b : Int, lo ≤ a → b ≤ hi →
        (∀ x ∈ xs, lo ≤ x.1 ∧ x.1 ≤ hi) →
        lo ≤ (minMaxXGo a b xs).1 ∧ (minMaxXGo a b xs).2 ≤ hi := by
      intro xs
      induction xs with
      | nil => simp [minMaxXGo]; intros; omega
      | cons x xs ih =>
        intro a b ha hb hs
        rw [minMaxXGo]
        have := hs x (by simp)
        exact ih _ _ (by omega) (by omega) (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have := bounds ps _ _ h0.1 h0.2 (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact Nat.add_le_add_right (Nat.div_le_div_right (by omega)) 1

def bucket (s : Nat) : List Pt → Counted (List Pt)
  | [] => ([],0)
  | p::ps =>
    let lo := (minMaxXGo p.1 p.1 ps).1
    let n := span s (p::ps)
    let a := fillBuckets s lo (Array.replicate n none) (p::ps)
    let xs := extractBucketsGo s lo a 0 a.size
    let r := stack [] xs
    (r.1.reverse, 2*(p::ps).length + 2*n + r.2 + r.1.length)

theorem bucket_spec (s : Nat) (hs : 0 < s) (xs : List Pt) :
    (bucket s xs).1 = bucketLowerHull s xs ∧
    (bucket s xs).2 ≤ 2*xs.length + 4*span s xs := by
  cases xs with
  | nil => simp [bucket,bucketLowerHull,span,Nat.ne_of_gt hs]
  | cons p ps =>
    constructor
    · simp only [bucket,bucketLowerHull,Nat.ne_of_gt hs, ↓reduceIte, (stack_spec _ _).1,span]
    · let n := span s (p::ps)
      let lo := (minMaxXGo p.1 p.1 ps).1
      let a := fillBuckets s lo (Array.replicate n none) (p::ps)
      have hlen : a.size = n := by simp [a,fillBuckets_size]
      have he := extracted s lo a 0 a.size
      have ht := (stack_spec [] (extractBucketsGo s lo a 0 a.size)).2
      simp only [bucket, List.length_nil, a, n, lo] at *
      omega

def advance (y : Int) : List Pt → Counted (List Pt)
  | a::b::xs =>
    if b.1 < y then
      let r := advance y (b::xs)
      (r.1,r.2+1)
    else (a::b::xs,0)
  | xs => (xs,0)

theorem advance_spec (y : Int) (xs : List Pt) :
    (advance y xs).1 = advanceHull y xs ∧
    (advance y xs).2 + (advance y xs).1.length = xs.length := by
  induction xs with
  | nil => simp [advance,advanceHull]
  | cons a xs ih =>
    cases xs with
    | nil => simp [advance,advanceHull]
    | cons b xs =>
      rw [advance,advanceHull]
      split
      · refine ⟨ih.1, ?_⟩
        have := ih.2
        simp only [List.length_cons] at *
        omega
      · simp

def scan (h m hi : Nat) (xs : List Pt) (a : Row) : Nat → Counted Row
  | 0 => (a,0)
  | n+1 =>
    if hi < m then (a,0)
    else
      let p := advance m xs
      let r := scan h (m+h) hi p.1 (a.setIfInBounds m (interpHead m p.1)) n
      (r.1,r.2+p.2+1)

theorem scan_spec (h m hi : Nat) (xs : List Pt) (a : Row) (n : Nat) :
    (scan h m hi xs a n).1 = sweepHullGo h m hi xs a n ∧
    (scan h m hi xs a n).2 ≤ n + xs.length := by
  induction n generalizing m xs a with
  | zero => simp [scan,sweepHullGo]
  | succ n ih =>
    rw [scan,sweepHullGo]
    split
    · simp
    · have t := ih (m+h) (advance m xs).1
        (a.setIfInBounds m (interpHead m (advance m xs).1))
      refine ⟨t.1.trans (by rw [(advance_spec m xs).1]), ?_⟩
      have := t.2
      have := (advance_spec m xs).2
      dsimp only
      omega

def sweep (h first hi : Nat) (xs : List Pt) : Counted Row :=
  let a := Array.replicate (hi+1) none
  if h = 0 ∨ hi < first then (a,hi+1)
  else
    let r := scan h first hi xs a ((hi-first)/h + 1)
    (r.1,hi+1+r.2)

theorem sweep_spec (h first hi : Nat) (xs : List Pt) :
    (sweep h first hi xs).1 = sweepHull h first hi xs ∧
    (sweep h first hi xs).2 ≤ 2*(hi+1) + xs.length := by
  unfold sweep sweepHull
  dsimp only
  split
  · simp only [true_and]; omega
  · have t := scan_spec h first hi xs (Array.replicate (hi+1) none) ((hi-first)/h+1)
    refine ⟨t.1, ?_⟩
    have := t.2
    have := Nat.div_le_self (hi-first) h
    dsimp only
    omega

/- One convolution reserves two initial searches and a merge scan. Each outer
   iteration pays one dispatch, including when it skips a shift. -/
def loops (f : Nat → Row → Row) (fuel : Nat) : Nat → Row → Counted Row
  | 0,a => (a,0)
  | i+1,a =>
    let p := loops f fuel i a
    (f i p.1,p.2+(fuel+1))

theorem loops_cost (f : Nat → Row → Row) (fuel n : Nat) (a : Row) :
    (loops f fuel n a).2 = n*(fuel+1) := by
  induction n <;> simp [loops, *,Nat.succ_mul]

def mid (A B : MemTable) (k x top l r : Nat) :=
  loops (fun u => convStepH (fun i => A.get l i u)
    (fun j => B.get (k-1-u) j r) x top (k-1)) (3*(top+1))

def left (A B : MemTable) (x top l r : Nat) :=
  loops (fun t a => match A.get t 0 0 with
    | some c => relaxShiftGo (fun m => B.get (l-1-t) m r) (c+x) (top+1) a
    | none => a) (top+1)

def right (A B : MemTable) (x top l r : Nat) :=
  loops (fun t a => match B.get 0 0 (r-1-t) with
    | some c => relaxShiftGo (fun m => A.get l m t) (c+x) (top+1) a
    | none => a) (top+1)

theorem mid_eq (A B : MemTable) (k x top l r n : Nat) (a : Row) :
    (mid A B k x top l r n a).1 = fastChildMidGo A B k x top l r n a := by
  unfold mid
  induction n <;> simp only [loops,fastChildMidGo, *]

theorem left_eq (A B : MemTable) (x top l r n : Nat) (a : Row) :
    (left A B x top l r n a).1 = fastChildLeftGo A B x top l r n a := by
  unfold left
  induction n <;> simp only [loops,fastChildLeftGo, *] <;> rfl

theorem right_eq (A B : MemTable) (x top l r n : Nat) (a : Row) :
    (right A B x top l r n a).1 = fastChildRightGo A B x top l r n a := by
  unfold right
  induction n <;> simp only [loops,fastChildRightGo, *] <;> rfl

def row (A B : MemTable) (k x top l r : Nat) : Counted Row :=
  let a := convStepH (fun i => A.get l i 0) (fun j => B.get 0 j r) 0 top (k-1)
    (Array.replicate (top+1) none)
  let b := mid A B k x top l r k a
  let c := left A B x top l r l b.1
  let d := right A B x top l r r c.1
  (d.1,4*(top+1)+b.2+c.2+d.2)

theorem row_eq (A B : MemTable) (k x top l r : Nat) :
    (row A B k x top l r).1 = fastChildRow A B k x top l r := by
  simp only [row,fastChildRow,right_eq,left_eq,mid_eq]

theorem row_cost (A B : MemTable) (k x top l r : Nat) (hl : l ≤ k) (hr : r ≤ k) :
    (row A B k x top l r).2 ≤ (8*k+4)*(top+1) := by
  simp only [row,mid,left,right,loops_cost]
  have h₁ := Nat.mul_le_mul_left k (show 3*(top+1)+1 ≤ 4*(top+1) by omega)
  have h₂ := Nat.mul_le_mul hl (show top+1+1 ≤ 2*(top+1) by omega)
  have h₃ := Nat.mul_le_mul hr (show top+1+1 ≤ 2*(top+1) by omega)
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm k, Nat.mul_assoc] at *
  omega

def charge (k top : Nat) (g : Fin (k*k) → Counted Row) (z : Counted Row) :=
  z.2 + top + ((List.finRange (k*k)).map (fun i => (g i).2)).sum + k*k + k*k*(top+1)

def finish (A B : MemTable) (k n W x M : Nat) : Counted MemTable :=
  let top := min M n
  let R := ratio W x
  let z := row A B k x top 0 0
  let row0 := relaxZeroExpandGo k W R top z.1
  let g := fun idx : Fin (k*k) =>
    let l := idx.val / k
    let r := idx.val % k
    if l = 0 ∧ r = 0 then (row0,0) else row A B k x top l r
  let rows := Array.ofFn fun i => (g i).1
  let table := MemTable.build k top fun l m r =>
    if l + m + r = 0 ∨ n < l + m + r then none
    else if l = 0 ∧ r = 0 then
      (row0[m]?).join
    else
      let dnCell := ((rows[l * k + r]?).getD #[])[m]?.join
      let upCell :=
        if m ≤ R then
          match (row0[k * m + l + r]?).join with
          | some v => some (W + v)
          | none => none
        else none
      minOpt dnCell upCell

  (table, charge k top g z)

theorem sum_le {α : Type} (xs : List α) (g : α → Counted Row) (b : Nat)
    (h : ∀ i, (g i).2 ≤ b) :
    (xs.map (fun i => (g i).2)).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h i
    omega

theorem finish_spec (A B : MemTable) (k n W x M : Nat) (hk : 0 < k) :
    (finish A B k n W x M).1 = fastFinish A B k n W x M ∧
    (finish A B k n W x M).2 ≤ (k*k+1)*((8*k+6)*(min M n+1)) := by
  constructor
  · have proj : ∀ (p : Prop) [Decidable p] (a b : Counted Row),
        (if p then a else b).1 = (if p then a.1 else b.1) := by
      intros; split <;> rfl
    simp only [finish,fastFinish,proj,row_eq]
    rfl
  · let top := min M n
    let z := row A B k x top 0 0
    let row0 := relaxZeroExpandGo k W (ratio W x) top z.1
    let g := fun i : Fin (k*k) =>
      if i.val / k = 0 ∧ i.val % k = 0 then (row0,0)
      else row A B k x top (i.val/k) (i.val%k)
    change charge k top g z ≤ (k*k+1)*((8*k+6)*(top+1))
    have hz : z.2 ≤ (8*k+4)*(top+1) := row_cost _ _ _ _ _ _ _ (by omega) (by omega)
    have hs := sum_le (List.finRange (k*k)) g ((8*k+4)*(top+1)) (by
      intro i
      unfold g
      split
      · exact Nat.zero_le _
      · exact row_cost _ _ _ _ _ _ _ (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hk).mpr i.isLt))
          (Nat.le_of_lt (Nat.mod_lt _ hk)))
    rw [List.length_finRange] at hs
    have h : (8*k+6)*(top+1) = (8*k+4)*(top+1) + 2*(top+1) := by
      rw [← Nat.add_mul]
    unfold charge
    rw [h,Nat.add_mul,Nat.one_mul,Nat.mul_add (k*k) ((8*k+4)*(top+1)),Nat.mul_left_comm (k*k) 2,Nat.mul_add (k*k) top,Nat.mul_one]
    omega

/-- Charge a bucket of affine offsets using the semantic route invariant. -/
theorem route_bucket {w : Nat → Nat} {k A B a b D l r u v Q s : Nat}
    (hk : 3 ≤ k) (hs : 0 < s) (xs : List Pt)
    (h : ∀ p ∈ xs, Route w k A B a b D l r u v Q p.1 p.2) :
    (bucket s xs).2 ≤ 2*xs.length + 4*((Q*(D+2))/s+1) := by
  have bnd := span_bound s xs (-((Q*D : Nat) : Int)) (2*((Q:Int)-1))
    (fun p hp => ((h p hp).bounds hk).2)
  have h₁ : (2*((Q:Int)-1) - -((Q*D : Nat) : Int)).toNat ≤ Q*(D+2) := by
    rw [Nat.mul_add,Nat.mul_two]
    omega
  have := Nat.div_le_div_right (c := s) h₁
  have := (bucket_spec s hs xs).2
  omega

/-- The stored hull of each valid summary has a short coordinate range. -/
theorem summary_span {w : Nat → Nat} {k P A B a b e : Nat}
    {steps : List ChainStep} {S : MemSummary} (hk : 3 ≤ k)
    (hv : ValidSteps w P A B a b steps) (hs : ValidSummary w k steps e S.get)
    {l r u v j rem : Nat} (hl : l < k) (hr : r < k) (hu : u < k) (hw : v < k)
    (hj : j ≤ e) (hm : rem < k^e * (k-1)) :
    span (k^e * (k-1)) (S.get l r u v j rem) ≤ (stepsLoss steps+2)/(k-1)+1 := by
  let D := stepsLoss steps
  have h₀ := span_bound (k^e * (k-1)) (S.get l r u v j rem)
    (-((k^j*D : Nat) : Int)) (2*(((k^j : Nat) : Int)-1)) (by
      intro p hp
      exact (((hs.sound _ _ _ _ _ _ p hl hr hu hw hj hm hp).1.toRoute hv).bounds hk).2)
  have h₁ : (2*(((k^j : Nat) : Int)-1) - -((k^j*D : Nat) : Int)).toNat ≤ k^e*(D+2) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right (D+2) ((pow_le_iff_le hk).mpr hj))
    rw [Nat.mul_add,Nat.mul_two]
    omega
  apply Nat.le_trans h₀
  apply Nat.add_le_add_right
  apply Nat.le_trans (Nat.div_le_div_right h₁)
  rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel_left _ (pow_pos_of_ge3 hk e)]
  exact Nat.le_refl _

end KaryAlphabetic.V6.Steps
