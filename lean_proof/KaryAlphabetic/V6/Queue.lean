import KaryAlphabetic.V6.Greedy
namespace KaryAlphabetic.V6.Valley
open List
def mergeSorted (xs ys : List Nat) := xs.merge ys (fun x y => decide (x ≤ y))

theorem sorted {xs ys : List Nat} (hx : Ordered xs) (hy : Ordered ys) :
    Ordered (mergeSorted xs ys) := by
  unfold Ordered mergeSorted
  have hm := pairwise_merge (le:=fun x y : Nat => decide (x ≤ y))
    (by simp; intros; omega) (by simp; intros; omega) xs ys
    (by simpa [Ordered] using hx) (by simpa [Ordered] using hy)
  simpa using hm

structure Streams where
  input : List Nat
  front : List Nat
  rear : List Nat

def Streams.queue (s : Streams) := s.front ++ s.rear.reverse
def Streams.items (s : Streams) := s.input ++ s.queue
def Streams.view (s : Streams) := mergeSorted s.input s.queue
def Streams.push (s : Streams) (x : Nat) : Streams := ⟨s.input,s.front,x::s.rear⟩

def headStep (xs fs rs : List Nat) : Nat × Streams :=
  match xs,fs with
  | [], [] => (0,⟨[],[],rs⟩)
  | [], y::ys => (y,⟨[],ys,rs⟩)
  | x::xs, [] => (x,⟨xs,[],rs⟩)
  | x::xs,y::ys =>
      if x ≤ y then (x,⟨xs,y::ys,rs⟩) else (y,⟨x::xs,ys,rs⟩)

def pop (s : Streams) : Nat × Streams :=
  match s.front with
  | [] => headStep s.input s.rear.reverse []
  | f::fs => headStep s.input (f::fs) s.rear

def pull : Nat → Streams → List Nat × Streams
  | 0,s => ([],s)
  | n+1,s =>
    let p := pop s
    let q := pull n p.2
    (p.1::q.1,q.2)

def loop (k : Nat) : Nat → Streams → Nat → Nat
  | 0,_,acc => acc
  | n+1,s,acc =>
    let q := pull k s
    let w := q.1.sum
    loop k n (q.2.push w) (acc+w)

structure Ready (s : Streams) : Prop where
  input : Ordered s.input
  queue : Ordered s.queue

variable {s : Streams} {k : Nat}
theorem view_perm (s : Streams) : s.view ~ s.items := merge_perm_append _

theorem pop_step (h : Ready s) (hn : 0 < s.view.length) :
    s.view = (pop s).1 :: (pop s).2.view ∧ Ready (pop s).2 ∧ (pop s).2.queue ⊆ s.queue := by
  have step : ∀ (xs fs rs : List Nat), (fs=[] → rs=[]) → Ordered xs →
      Ordered (fs++rs.reverse) → 0 < (mergeSorted xs (fs++rs.reverse)).length →
      let p := headStep xs fs rs
      mergeSorted xs (fs++rs.reverse) = p.1::p.2.view ∧ Ready p.2 ∧ p.2.queue ⊆ fs++rs.reverse := by
    intro xs fs rs hz ha hb hl
    have tail : ∀ {x : Nat} {as : List Nat}, Ordered (x::as) → Ordered as :=
      fun h => (pairwise_cons.mp h).2
    cases fs with
    | nil =>
      obtain rfl := hz rfl
      cases xs with
      | nil => simp [mergeSorted] at hl
      | cons x xs =>
        refine ⟨?_,⟨tail ha,hb⟩,Subset.refl _⟩
        cases xs <;> simp [mergeSorted,headStep,Streams.view,Streams.queue]
    | cons y ys =>
      change Ordered (y::(ys++rs.reverse)) at hb
      have ss : ys++rs.reverse ⊆ y::(ys++rs.reverse) := fun _ hx => mem_cons_of_mem _ hx
      cases xs with
      | nil => exact ⟨by simp [mergeSorted,headStep,Streams.view,Streams.queue],⟨ha,tail hb⟩,ss⟩
      | cons x xs =>
        by_cases he : x ≤ y
        · simp only [headStep,he,↓reduceIte]
          exact ⟨by simp [Streams.view,Streams.queue,mergeSorted,he],⟨tail ha,hb⟩,Subset.refl _⟩
        · simp only [headStep,he,↓reduceIte]
          exact ⟨by simp [Streams.view,Streams.queue,mergeSorted,he],⟨ha,tail hb⟩,ss⟩
  obtain ⟨xs,fs,rs⟩ := s
  cases fs with
  | nil =>
    have he := step xs rs.reverse [] (by simp) h.input (by simpa [Streams.queue] using h.queue)
      (by simpa [Streams.view,Streams.queue] using hn)
    simpa [pop,Streams.view,Streams.queue] using he
  | cons f fs => exact step xs (f::fs) rs (by simp) h.input h.queue hn

theorem pull_spec (n : Nat) (h : Ready s) (hn : n ≤ s.view.length) :
    let p := pull n s
    s.view = p.1++p.2.view ∧ Ready p.2 ∧ p.2.queue ⊆ s.queue ∧ p.1.length=n := by
  induction n generalizing s with
  | zero => exact ⟨rfl,h,Subset.refl _,rfl⟩
  | succ n ih =>
    obtain ⟨he,hr,hs⟩ := pop_step h (by omega)
    obtain ⟨he',hr',hs',hn'⟩ := ih hr (by rw [he,length_cons] at hn;omega)
    refine ⟨?_,hr',fun _ hx => hs (hs' hx),?_⟩
    · rw [pull,he]
      dsimp only
      rw [he',cons_append]
    · simp [pull,hn']

def MonotoneQueue (k : Nat) (s : Streams) :=
  ∀ x ∈ s.queue, ∀ y ∈ s.items, x ≤ k*y

theorem charge {g : List Nat} {x : Nat} :
    (∀ y ∈ g, x ≤ k*y) → g.length*x ≤ k*g.sum := by
  induction g with
  | nil => simp
  | cons a g ih =>
    intro h
    have := h a (by simp)
    have := ih (fun _ hy => h _ (mem_cons_of_mem _ hy))
    rw [length_cons,Nat.succ_mul,sum_cons,Nat.mul_add];omega

theorem below {g : List Nat} {x : Nat} (h : ∀ y ∈ g, y ≤ x) : g.sum ≤ g.length*x := by
  induction g with
  | nil => simp
  | cons a g ih =>
    have := h a (by simp)
    have := ih (fun _ hy => h _ (mem_cons_of_mem _ hy))
    rw [length_cons,Nat.succ_mul,sum_cons];omega

theorem loop_ok (hk : 2 ≤ k) (n : Nat) (h : Ready s) (hq : MonotoneQueue k s)
    (hn : s.items.length = n*(k-1)+1) (acc : Nat) :
    ∃ c, Opt k s.items c ∧ loop k n s acc = acc+c := by
  induction n generalizing s acc with
  | zero =>
    obtain ⟨x,hx⟩ := length_eq_one_iff.mp (show s.items.length = 1 by simpa using hn)
    rw [hx]; exact ⟨0,one _ _,rfl⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hn
    have hv := (view_perm s).length_eq
    obtain ⟨he,hs,hr,hg⟩ := pull_spec k h (by omega)
    let g := (pull k s).1
    let u := (pull k s).2
    change s.view = g ++ u.view at he
    change g.length=k at hg
    have hi : s.items ~ g++u.items :=
      (view_perm s).symm.trans (he ▸ Perm.append_left g (view_perm u))
    have ho : Ordered (g++u.view) := he ▸ sorted h.input h.queue
    obtain ⟨hsort,_,hbefore⟩ := pairwise_append.mp ho
    have hb : Before g u.items := fun x hx y hy => hbefore x hx y ((view_perm u).symm.subset hy)
    have hb' : ∀ x ∈ u.queue, x ≤ g.sum := by
      intro x hx
      apply Nat.le_of_mul_le_mul_left _ (show 0 < k by omega)
      rw [← hg]
      exact charge (fun y hy => by rw [hg];exact hq x (hr hx) y (hi.symm.subset (mem_append_left _ hy)))
    have hre : Ready (u.push g.sum) := by
      refine ⟨hs.input,?_⟩
      have eq : (u.push g.sum).queue = u.queue ++ [g.sum] := by simp [Streams.push,Streams.queue]
      rw [eq]
      exact pairwise_append.mpr ⟨hs.queue,by simp,by simpa using hb'⟩
    have eq : (u.push g.sum).items = u.items ++ [g.sum] := by simp [Streams.push,Streams.items,Streams.queue]
    have hm : MonotoneQueue k (u.push g.sum) := by
      intro x hx y hy
      rw [eq] at hy
      have hx' : x ≤ g.sum := by
        have eq' : (u.push g.sum).queue = u.queue ++ [g.sum] := by simp [Streams.push,Streams.queue]
        rw [eq'] at hx
        rcases mem_append.mp hx with h|h
        · exact hb' x h
        · simp at h;omega
      rcases mem_append.mp hy with hy|hy
      · have h₁ := below (g:=g) (x:=y) (fun a h => hb a h y hy)
        rw [hg] at h₁;omega
      · simp at hy
        exact Nat.le_trans (by omega : x ≤ y) (Nat.le_mul_of_pos_left _ (by omega))
    have hn' : (u.push g.sum).items.length = n*(k-1)+1 := by
      have := hi.length_eq
      rw [length_append,hg] at this
      rw [eq,length_append,length_singleton]
      omega
    obtain ⟨c,hc,heq⟩ := ih hre hm hn' (acc+g.sum)
    have h₀ := hc.perm (eq ▸ perm_append_singleton g.sum u.items : (u.push g.sum).items ~ g.sum::u.items)
    refine ⟨g.sum+c,(greedy hk hg hsort hb h₀).perm hi.symm,?_⟩
    rw [loop]
    exact heq.trans (Nat.add_assoc ..)

def huffman (xs : List Nat) (k : Nat) := loop k (xs.length / (k-1)) ⟨xs,[],[]⟩ 0
theorem huffman_ok {xs : List Nat} (hk : 3 ≤ k) (ho : Ordered xs) (hn : xs.length % (k-1) = 1) :
    Opt k xs (huffman xs k) := by
  have he := Nat.div_add_mod' xs.length (k-1)
  rw [hn] at he
  obtain ⟨c,hc,hv⟩ := loop_ok (s:=⟨xs,[],[]⟩) (by omega : 2 ≤ k) (xs.length/(k-1))
    ⟨ho,by simp [Streams.queue,Ordered]⟩ (by simp [MonotoneQueue,Streams.queue])
    (by simpa [Streams.items,Streams.queue] using he.symm) 0
  unfold huffman
  rw [hv,Nat.zero_add]
  simpa [Streams.items,Streams.queue] using hc

/-- Count one per pop and one per list cell reversed by that pop. -/
def pullWork : Nat → Streams → Nat
  | 0,_ => 0
  | n+1,s => 1 + (if s.front.isEmpty then s.rear.length else 0) + pullWork n (pop s).2

private theorem pop_rear (s : Streams) :
    (if s.front.isEmpty then s.rear.length else 0) + (pop s).2.rear.length = s.rear.length := by
  obtain ⟨xs,fs,rs⟩ := s
  cases fs <;> simp [pop,headStep] <;> split <;> simp_all <;> split <;> rfl

theorem pullWork_eq (n : Nat) (s : Streams) :
    pullWork n s + (pull n s).2.rear.length = n + s.rear.length := by
  induction n generalizing s with
  | zero => simp [pullWork,pull]
  | succ n ih =>
    rw [pullWork,pull]
    dsimp only
    have := ih (pop s).2
    have := pop_rear s
    omega

/-- Follow the states of loop, charging the pull, k summands and one push per merge. -/
def queueWork (k : Nat) : Nat → Streams → Nat
  | 0,_ => 0
  | n+1,s =>
    let q := pull k s
    pullWork k s + k + 1 + queueWork k n (q.2.push q.1.sum)

theorem queueWork_le (k n : Nat) (s : Streams) :
    queueWork k n s ≤ n * (2*k+2) + s.rear.length := by
  induction n generalizing s with
  | zero => simp [queueWork]
  | succ n ih =>
    rw [queueWork,Nat.succ_mul]
    dsimp only
    have h := ih ((pull k s).2.push (pull k s).1.sum)
    simp only [Streams.push,List.length_cons] at h ⊢
    have := pullWork_eq k s
    omega

theorem huffman_work (xs : List Nat) (hk : 3 ≤ k) :
    queueWork k (xs.length / (k-1)) ⟨xs,[],[]⟩ ≤ 4 * xs.length := by
  apply Nat.le_trans (queueWork_le _ _ _)
  simp only [List.length_nil,Nat.add_zero]
  calc
    _ ≤ xs.length / (k-1) * ((k-1) * 4) := Nat.mul_le_mul_left _ (by omega)
    _ = xs.length / (k-1) * (k-1) * 4 := (Nat.mul_assoc _ _ _).symm
    _ ≤ xs.length * 4 := Nat.mul_le_mul_right 4 (Nat.div_mul_le_self _ _)
    _ = _ := Nat.mul_comm _ _

end KaryAlphabetic.V6.Valley
