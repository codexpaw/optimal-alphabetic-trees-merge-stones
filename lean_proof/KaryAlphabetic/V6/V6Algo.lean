import KaryAlphabetic.V6.Valley
import KaryAlphabetic.V6.Summary

/-!
End-to-end executable V6 solver (`solveV6`) and full correctness proof.

This module implements the complete V6 heavy-light decomposition, ratio-bounded
chunking (`R_j ≤ 2 r ∧ 8 k D ≤ r`), weighted 3-way median splits (`split3By`),
inner `Q ≤ k^2` Minkowski hull summaries, threshold forced expansions (`m < T`),
and outer `Q = 1` prefix-capped batch recursion, proving:

  * `solveV6_correct : solveV6 xs k = some c ↔ Best xs k c`
  * `solveV6_none    : solveV6 xs k = none ↔ ¬ ∃ t, Realizes xs k t`
  * `solveV6_length  : solveV6 xs k = none ↔ xs.length % (k - 1) ≠ 1`
-/

namespace KaryAlphabetic.V6
open OTree

/-! ### 1. Weighted 3-way split, heavy-chain nodes, and V6 chunking -/

/-- Split a nonempty list `x :: xs` around its weighted median element `(left, mid, right)`. -/
def split3Go {α : Type} (wt : α → Nat) (target acc : Nat) (revLeft : List α) (x : α) :
    List α → List α × α × List α
  | [] => (revLeft.reverse, x, [])
  | y :: ys =>
      if target < acc + wt x then (revLeft.reverse, x, y :: ys)
      else split3Go wt target (acc + wt x) (x :: revLeft) y ys

def listWeight {α : Type} (wt : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => wt x + listWeight wt xs

def split3By {α : Type} (wt : α → Nat) (x : α) (xs : List α) : List α × α × List α :=
  let tot := wt x + listWeight wt xs
  split3Go wt ((tot - 1) / 2) 0 [] x xs

private theorem split3Go_spec {α : Type} (wt : α → Nat) (target acc : Nat)
    (revLeft : List α) (x : α) (xs : List α) :
    let (L, mid, R) := split3Go wt target acc revLeft x xs
    L ++ [mid] ++ R = revLeft.reverse ++ x :: xs ∧
    L.length < revLeft.length + (x :: xs).length ∧
    R.length < (x :: xs).length := by
  induction xs generalizing acc revLeft x with
  | nil => simp [split3Go]
  | cons y ys ih =>
    unfold split3Go
    by_cases h : target < acc + wt x
    · rw [ite_eq_left h]
      simp
    · rw [ite_eq_right h]
      have hrec := ih (acc + wt x) (x :: revLeft) y
      dsimp only at hrec ⊢
      refine ⟨?_, ?_, ?_⟩
      · rw [hrec.1]; simp [List.append_assoc]
      · have := hrec.2.1; simp at this ⊢; omega
      · have := hrec.2.2; simp at this ⊢; omega

theorem split3By_spec {α : Type} (wt : α → Nat) (x : α) (xs : List α) :
    let (L, mid, R) := split3By wt x xs
    L ++ [mid] ++ R = x :: xs ∧ L.length < (x :: xs).length ∧ R.length < (x :: xs).length := by
  have h := split3Go_spec wt ((wt x + listWeight wt xs - 1) / 2) 0 [] x xs
  simpa [split3By] using h

/-- One heavy-chain node with its precomputed light-subtree exact `MemTable`. -/
structure ChainNode where
  step : ChainStep
  heavyRight : Bool
  lightSize : Nat
  lightTable : MemTable
  wp : Nat
  W : Nat
  R : Nat

def nodeLoss (nd : ChainNode) : Nat :=
  loss nd.step.a nd.step.b nd.step.i nd.step.j

/-- Validity of a single `ChainNode`. -/
structure ValidNode (w : Nat → Nat) (k : Nat) (nd : ChainNode) : Prop where
  ha : nd.step.a ≤ nd.step.p
  hb : nd.step.p < nd.step.b
  peak : ∀ x, nd.step.a ≤ x → x < nd.step.b → w x ≤ w nd.step.p
  tie : w nd.step.p = 0 → nd.step.p = nd.step.a
  canon : nd.step.p = pivot w nd.step.a (nd.step.b - nd.step.a)
  hwp : nd.wp = w nd.step.p
  hW : nd.W = rangeSum w nd.step.a (nd.step.b - nd.step.a)
  hR : nd.R = ratio nd.W (w nd.step.p)
  hdir : if nd.heavyRight then
      nd.step.i = nd.step.p + 1 ∧ nd.step.j = nd.step.b ∧
      nd.lightSize = nd.step.p - nd.step.a ∧ Exact w k nd.step.a nd.step.p nd.lightTable.get
    else
      nd.step.i = nd.step.a ∧ nd.step.j = nd.step.p ∧
      nd.lightSize = nd.step.b - (nd.step.p + 1) ∧ Exact w k (nd.step.p + 1) nd.step.b nd.lightTable.get

theorem ValidNode.toSplit {w : Nat → Nat} {k P : Nat} {nd : ChainNode}
    (hv : ValidNode w k nd) (hP : nd.R ≤ P) :
    Split w P nd.step.a nd.step.b nd.step.p nd.step.i nd.step.j := by
  have hside : Towards nd.step.a nd.step.b nd.step.p nd.step.i nd.step.j := by
    cases h : nd.heavyRight
    · have hd := hv.hdir; rw [h] at hd; exact .inr ⟨hd.1, hd.2.1⟩
    · have hd := hv.hdir; rw [h] at hd; exact .inl ⟨hd.1, hd.2.1⟩
  exact ⟨hv.ha, hv.hb, hv.peak, hv.tie, by rw [← hv.hW, ← hv.hR]; exact hP, hv.canon, hside⟩

theorem ValidNode.loss_pos {w : Nat → Nat} {k : Nat} {nd : ChainNode}
    (hv : ValidNode w k nd) : 0 < nodeLoss nd :=
  (hv.toSplit (Nat.le_refl _)).loss_pos

/-- Validity of a linked chain segment `nodes` from `[a, b)` to `[A, B)`. -/
def ValidChain (w : Nat → Nat) (k A B : Nat) : Nat → Nat → List ChainNode → Prop
  | a, b, [] => a = A ∧ b = B
  | a, b, nd :: rest =>
      nd.step.a = a ∧ nd.step.b = b ∧ ValidNode w k nd ∧ ValidChain w k A B nd.step.i nd.step.j rest

def chainPeak : List ChainNode → Nat
  | [] => 0
  | nd :: rest => max nd.R (chainPeak rest)

def chainLoss : List ChainNode → Nat
  | [] => 0
  | nd :: rest => nodeLoss nd + chainLoss rest

theorem chainLoss_eq_stepsLoss (nodes : List ChainNode) :
    chainLoss nodes = stepsLoss (nodes.map (·.step)) := by
  induction nodes with
  | nil => rfl
  | cons nd rest ih => simp [chainLoss, stepsLoss, nodeLoss, ih]

theorem chainLoss_append (ns₁ ns₂ : List ChainNode) :
    chainLoss (ns₁ ++ ns₂) = chainLoss ns₁ + chainLoss ns₂ := by
  induction ns₁ with
  | nil => simp [chainLoss]
  | cons nd rest ih => simp [chainLoss, ih, Nat.add_assoc]

theorem chainPeak_append (ns₁ ns₂ : List ChainNode) :
    chainPeak (ns₁ ++ ns₂) = max (chainPeak ns₁) (chainPeak ns₂) := by
  induction ns₁ with
  | nil => simp [chainPeak]
  | cons nd rest ih => simp [chainPeak, ih, Nat.max_assoc]

theorem ValidChain.toSteps {w : Nat → Nat} {k P A B a b : Nat} {nodes : List ChainNode}
    (hc : ValidChain w k A B a b nodes) (hP : chainPeak nodes ≤ P) :
    ValidSteps w P A B a b (nodes.map (·.step)) := by
  induction nodes generalizing a b with
  | nil => exact hc
  | cons nd rest ih =>
    obtain ⟨ha, hb, hv, hrest⟩ := hc
    simp only [chainPeak] at hP
    exact ⟨ha, hb, hv.toSplit (by omega), ih hrest (by omega)⟩

theorem ValidChain.append {w : Nat → Nat} {k a₁ b₁ a₂ b₂ a₃ b₃ : Nat}
    {ns₁ ns₂ : List ChainNode}
    (h₁ : ValidChain w k a₂ b₂ a₁ b₁ ns₁) (h₂ : ValidChain w k a₃ b₃ a₂ b₂ ns₂) :
    ValidChain w k a₃ b₃ a₁ b₁ (ns₁ ++ ns₂) := by
  induction ns₁ generalizing a₁ b₁ with
  | nil => obtain ⟨rfl, rfl⟩ := h₁; exact h₂
  | cons nd rest ih =>
    obtain ⟨ha, hb, hv, hrest⟩ := h₁
    exact ⟨ha, hb, hv, ih hrest⟩

theorem ValidChain.split_append {w : Nat → Nat} {k A B a b : Nat}
    {ns₁ ns₂ : List ChainNode}
    (h : ValidChain w k A B a b (ns₁ ++ ns₂)) :
    ∃ a' b', ValidChain w k a' b' a b ns₁ ∧ ValidChain w k A B a' b' ns₂ := by
  induction ns₁ generalizing a b with
  | nil => exact ⟨a, b, ⟨rfl, rfl⟩, h⟩
  | cons nd rest ih =>
    obtain ⟨ha, hb, hv, hrest⟩ := h
    obtain ⟨a', b', h₁, h₂⟩ := ih hrest
    exact ⟨a', b', ⟨ha, hb, hv, h₁⟩, h₂⟩

theorem ValidChain.size {w : Nat → Nat} {k A B a b : Nat} {nodes : List ChainNode}
    (h : ValidChain w k A B a b nodes) : B - A + chainLoss nodes = b - a := by
  have hs := (h.toSteps (Nat.le_refl _)).toSpine.size
  rwa [← chainLoss_eq_stepsLoss] at hs

theorem ValidChain.loss_pos {w : Nat → Nat} {k A B a b : Nat} {nodes : List ChainNode}
    (h : ValidChain w k A B a b nodes) (hne : nodes ≠ []) : 0 < chainLoss nodes := by
  cases nodes with
  | nil => exact (hne rfl).elim
  | cons nd rest =>
    have := h.2.2.1.loss_pos
    simp [chainLoss]; omega

/-! ### 4. Inner summary builder via weighted 3-way split (`evalSummary`) -/

/-- Build the exponent-`e` transfer `MemSummary` for a nonempty list of chain nodes using `split3By`. -/
def evalSummaryW (k e : Nat) (nodes : List ChainNode) : MemSummary :=
  match nodes with
  | [] => MemSummary.empty k e
  | [nd] => leafSummary nd.lightTable k nd.wp nd.W nd.lightSize nd.heavyRight e
  | nd₀ :: nd₁ :: rest =>
      let sp := split3By nodeLoss nd₀ (nd₁ :: rest)
      let L := sp.1
      let mid := sp.2.1
      let R := sp.2.2
      have hspec := split3By_spec nodeLoss nd₀ (nd₁ :: rest)
      have _ : L.length < (nd₀ :: nd₁ :: rest).length := hspec.2.1
      have _ : R.length < (nd₀ :: nd₁ :: rest).length := hspec.2.2
      let Sm := leafSummary mid.lightTable k mid.wp mid.W mid.lightSize mid.heavyRight e
      let S1 := if L.isEmpty then Sm else composeSummary k e (evalSummaryW k e L) Sm
      if R.isEmpty then S1 else composeSummary k e S1 (evalSummaryW k e R)
termination_by nodes.length

theorem evalSummaryW_valid {w : Nat → Nat} {k e A B a b : Nat} (hk : 3 ≤ k)
    (nodes : List ChainNode) (hne : nodes ≠ [])
    (hc : ValidChain w k A B a b nodes) :
    ValidSummary w k (nodes.map (·.step)) e (evalSummaryW k e nodes).get := by
  induction hn : nodes.length using Nat.strongRecOn generalizing nodes a b A B with
  | ind n ih =>
    cases nodes with
    | nil => exact (hne rfl).elim
    | cons nd rest =>
      cases rest with
      | nil =>
        unfold evalSummaryW
        obtain ⟨_, _, hv, _⟩ := hc
        simpa [hv.hwp, hv.hW] using leafSummary_valid hk hv.ha hv.hb hv.hdir
      | cons nd2 rest2 =>
        rw [evalSummaryW]
        dsimp only
        have hspec := split3By_spec nodeLoss nd (nd2 :: rest2)
        generalize hsp : split3By nodeLoss nd (nd2 :: rest2) = sp
        rw [hsp] at hspec
        obtain ⟨L, mid, R⟩ := sp
        dsimp only at hspec ⊢
        have hEq : L ++ [mid] ++ R = nd :: nd2 :: rest2 := hspec.1
        have hLlt : L.length < n := by rw [← hn]; exact hspec.2.1
        have hRlt : R.length < n := by rw [← hn]; exact hspec.2.2
        have hMapEq : List.map (fun x => x.step) (nd :: nd2 :: rest2) =
            List.map (fun x => x.step) (L ++ [mid] ++ R) := congrArg (List.map (·.step)) hEq.symm
        rw [← hEq] at hc
        obtain ⟨a₁, b₁, hcLM, hcR⟩ := hc.split_append
        obtain ⟨a₂, b₂, hcL, hcM⟩ := hcLM.split_append
        have hSm : ValidSummary w k [mid.step] e
            (leafSummary mid.lightTable k mid.wp mid.W mid.lightSize mid.heavyRight e).get := by
          obtain ⟨_, _, hv, _⟩ := hcM
          simpa [hv.hwp, hv.hW] using leafSummary_valid hk hv.ha hv.hb hv.hdir
        have hS1 : ValidSummary w k ((L ++ [mid]).map (·.step)) e
            (if L.isEmpty then
              leafSummary mid.lightTable k mid.wp mid.W mid.lightSize mid.heavyRight e
            else
              composeSummary k e (evalSummaryW k e L)
                (leafSummary mid.lightTable k mid.wp mid.W mid.lightSize mid.heavyRight e)).get := by
          cases L with
          | nil => simpa using hSm
          | cons x xs =>
            have hSL := ih (x :: xs).length hLlt (x :: xs) (by simp) hcL rfl
            simpa [List.map_append] using composeSummary_valid hk hSL hSm
        rw [hMapEq]
        cases R with
        | nil => simpa using hS1
        | cons y ys =>
          have hSR := ih (y :: ys).length hRlt (y :: ys) (by simp) hcR rfl
          simpa [List.map_append] using composeSummary_valid hk hS1 hSR

/-! ### 5. V6 chunk partitioning (`makeChunks`) -/

/-- A V6 chunk along a heavy chain. -/
structure Chunk where
  nodes : List ChainNode
  peak : Nat
  lossSum : Nat
  weight : Nat
  isMulti : Bool

/-- Greedily absorb nodes satisfying `nd.R ≤ 2 * r ∧ 8 * k * (D + nodeLoss nd) ≤ r`. -/
def takeChunkGo (k r D : Nat) : List ChainNode → List ChainNode × List ChainNode
  | [] => ([], [])
  | nd :: rest =>
      let D' := D + nodeLoss nd
      if nd.R ≤ 2 * r ∧ 8 * k * D' ≤ r then
        let (taken, rem) := takeChunkGo k r D' rest
        (nd :: taken, rem)
      else ([], nd :: rest)

theorem takeChunkGo_spec (k r D : Nat) (xs : List ChainNode) :
    let (taken, rem) := takeChunkGo k r D xs
    taken ++ rem = xs ∧
    (taken ≠ [] → chainPeak taken ≤ 2 * r ∧ 8 * k * (D + chainLoss taken) ≤ r) := by
  induction xs generalizing D with
  | nil => simp [takeChunkGo]
  | cons nd rest ih =>
    unfold takeChunkGo
    by_cases hcond : nd.R ≤ 2 * r ∧ 8 * k * (D + nodeLoss nd) ≤ r
    · rw [ite_eq_left hcond]
      have hrec := ih (D + nodeLoss nd)
      dsimp only at hrec ⊢
      refine ⟨by simpa using hrec.1, fun _ => ?_⟩
      cases htk : (takeChunkGo k r (D + nodeLoss nd) rest).1 with
      | nil =>
        simp [chainPeak, chainLoss]
        exact hcond
      | cons y ys =>
        have hne : (takeChunkGo k r (D + nodeLoss nd) rest).1 ≠ [] := by rw [htk]; simp
        have ⟨hp, hd⟩ := hrec.2 hne
        rw [htk] at hp hd
        simp only [chainPeak, chainLoss] at hp hd ⊢
        refine ⟨by omega, ?_⟩
        rw [show D + (nodeLoss nd + (nodeLoss y + chainLoss ys)) =
            D + nodeLoss nd + (nodeLoss y + chainLoss ys) by omega]
        exact hd
    · rw [ite_eq_right hcond]
      simp

private theorem takeChunkGo_append (k r D : Nat) (xs : List ChainNode) :
    (takeChunkGo k r D xs).1 ++ (takeChunkGo k r D xs).2 = xs :=
  (takeChunkGo_spec k r D xs).1

def mkChunk (k : Nat) (ns : List ChainNode) : Chunk :=
  let P := chainPeak ns
  let D := chainLoss ns
  let b := max D ((P + 8 * k - 1) / (8 * k))
  { nodes := ns, peak := P, lossSum := D, weight := b, isMulti := decide (2 ≤ ns.length) }

/-- Partition a chain into V6 chunks using the exact rule `R_j ≤ 2 r ∧ 8 k D ≤ r`. -/
def makeChunks (k : Nat) : List ChainNode → List Chunk
  | [] => []
  | nd :: rest =>
      match hpr : takeChunkGo k nd.R 0 (nd :: rest) with
      | ([], _) => mkChunk k [nd] :: makeChunks k rest
      | (y :: ys, rem) =>
          have hlt : rem.length < (nd :: rest).length := by
            have hspec := takeChunkGo_append k nd.R 0 (nd :: rest)
            rw [hpr] at hspec
            have hlen := congrArg List.length hspec
            simp at hlen ⊢
            omega
          mkChunk k (y :: ys) :: makeChunks k rem
termination_by xs => xs.length

/-- Chunk-level structural invariant matching V6. -/
def ValidChunk (k : Nat) (g : Chunk) : Prop :=
  g.nodes ≠ [] ∧
  g.peak = chainPeak g.nodes ∧
  g.lossSum = chainLoss g.nodes ∧
  g.isMulti = decide (2 ≤ g.nodes.length) ∧
  (2 ≤ g.nodes.length →
    match g.nodes with
    | [] => False
    | nd₀ :: _ => g.peak ≤ 2 * nd₀.R ∧ 8 * k * g.lossSum ≤ nd₀.R)

theorem makeChunks_spec (k : Nat) (xs : List ChainNode) :
    (makeChunks k xs).flatMap (·.nodes) = xs ∧
    (∀ g ∈ makeChunks k xs, ValidChunk k g) := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => simp [makeChunks]
    | cons nd rest =>
      rw [makeChunks]
      have hspec := takeChunkGo_spec k nd.R 0 (nd :: rest)
      generalize hpr : takeChunkGo k nd.R 0 (nd :: rest) = pr
      rw [hpr] at hspec
      obtain ⟨taken, rem⟩ := pr
      dsimp only at hspec ⊢
      cases taken with
      | nil =>
        have hrec := ih rest.length (by rw [← hn]; simp) rest rfl
        refine ⟨by simpa [mkChunk] using hrec.1, ?_⟩
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · refine ⟨by simp [mkChunk], rfl, rfl, rfl, fun h => by simp [mkChunk] at h⟩
        · exact hrec.2 g hg
      | cons y ys =>
        have hflat : (y :: ys) ++ rem = nd :: rest := hspec.1
        have hlt : rem.length < n := by
          have hlen := congrArg List.length hflat; simp at hlen hn; omega
        have hrec := ih rem.length hlt rem rfl
        refine ⟨?_, ?_⟩
        · simp only [List.flatMap_cons, mkChunk, hrec.1, hflat]
        · intro g hg
          simp only [List.mem_cons] at hg
          rcases hg with rfl | hg
          · refine ⟨by simp [mkChunk], rfl, rfl, rfl, fun h2 => ?_⟩
            have hy_eq : y = nd := by injection hflat
            have ⟨hp, hd⟩ := hspec.2 (by simp)
            simpa [mkChunk, hy_eq] using And.intro hp hd
          · exact hrec.2 g hg

/-! ### 6. Chunk evaluation (`evalChunk`) and multi-chunk recursion (`evalChunks`) -/

def chunksNodes (gs : List Chunk) : List ChainNode :=
  gs.flatMap (·.nodes)

theorem chunksNodes_append (gs₁ gs₂ : List Chunk) :
    chunksNodes (gs₁ ++ gs₂) = chunksNodes gs₁ ++ chunksNodes gs₂ := by
  simp [chunksNodes, List.flatMap_append]

def chunksPeak (gs : List Chunk) : Nat :=
  chainPeak (chunksNodes gs)

def chunksLoss (gs : List Chunk) : Nat :=
  chainLoss (chunksNodes gs)

/-- `O(1)` interval length of the first chunk without flattening `chunksNodes`. -/
def chunksSpan (gs : List Chunk) : Nat :=
  match gs with
  | [] => 0
  | g :: _ => match g.nodes with | [] => 0 | nd :: _ => nd.step.b - nd.step.a

/-- `O(|gs|)` loss sum using precomputed per-chunk `lossSum`. -/
def chunksLossFast : List Chunk → Nat
  | [] => 0
  | g :: rest => g.lossSum + chunksLossFast rest

/-- `O(|gs|)` peak ratio using precomputed per-chunk `peak`. -/
def chunksPeakFast : List Chunk → Nat
  | [] => 0
  | g :: rest => max g.peak (chunksPeakFast rest)

theorem chunksLossFast_eq {k : Nat} (gs : List Chunk) (hvg : ∀ g ∈ gs, ValidChunk k g) :
    chunksLossFast gs = chunksLoss gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hg := hvg g (by simp)
    have hrest := ih (fun g' hg' => hvg g' (List.mem_cons_of_mem _ hg'))
    simp only [chunksLossFast, chunksLoss, chunksNodes, List.flatMap_cons, chainLoss_append]
    rw [hg.2.2.1, hrest]; rfl

theorem chunksPeakFast_eq {k : Nat} (gs : List Chunk) (hvg : ∀ g ∈ gs, ValidChunk k g) :
    chunksPeakFast gs = chunksPeak gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih =>
    have hg := hvg g (by simp)
    have hrest := ih (fun g' hg' => hvg g' (List.mem_cons_of_mem _ hg'))
    simp only [chunksPeakFast, chunksPeak, chunksNodes, List.flatMap_cons, chainPeak_append]
    rw [hg.2.1, hrest]; rfl

/-- Largest exponent up to two allowed by the remaining terminal rows. -/
def chunkExponent (k gap room : Nat) : Nat :=
  if room < k * gap then 0 else if room < k^2 * gap then 1 else 2

theorem chunkExponent_fits (k gap room : Nat) :
    Fits k 2 (chunkExponent k gap room) gap room := by
  unfold chunkExponent
  split
  · exact Or.inr (by simp_all)
  · split
    · exact Or.inr (by assumption)
    · exact Or.inl rfl

/-- Evaluate a single chunk `g` up to prefix `M` from `bottom`, optionally exporting its `Q=1` `MemSummary`.
Single-node chunks use linear-time `fastFinish`; multi-node chunks use `bucketLowerHull` + `sweepHull` + `fastFillForced`. -/
def evalChunk (k : Nat) (g : Chunk) (M : Nat) (bottom : MemTable) (exportSum : Bool) :
    MemTable × MemSummary :=
  match g.nodes with
  | [] => (bottom, MemSummary.empty k 0)
  | [nd] =>
      let n := nd.step.b - nd.step.a
      let A := if nd.heavyRight then nd.lightTable else bottom
      let B := if nd.heavyRight then bottom else nd.lightTable
      let tbl := fastFinish A B k n nd.W nd.wp M
      let S := if exportSum then
        leafSummary nd.lightTable k nd.wp nd.W nd.lightSize nd.heavyRight 0
        else MemSummary.empty k 0
      (tbl, S)
  | nd₀ :: nd₁ :: rest =>
      let ns := nd₀ :: nd₁ :: rest
      let a := nd₀.step.a
      let b := nd₀.step.b
      let n := b - a
      let M' := min M n
      let D := g.lossSum
      let Nz := n - D
      let h := k - 1
      let T := (nd₀.R - 2 * h + k - 1) / k
      let e := chunkExponent k (T - D) (min Nz M')
      let S := evalSummaryW k e ns
      let hiTbl := batchTable k e D n Nz T M' S bottom
      let tbl := fastFillForced n k nd₀.W T M hiTbl
      let S0 := if exportSum then pureSummary k e S else MemSummary.empty k 0
      (tbl, S0)

theorem evalChunk_spec {w : Nat → Nat} {k A B a b M : Nat} {g : Chunk} {bottom : MemTable}
    {exportSum : Bool}
    (hk : 3 ≤ k) (hvg : ValidChunk k g)
    (hc : ValidChain w k A B a b g.nodes)
    (hcap : min (b - a) (cap k g.lossSum g.peak) ≤ M)
    (hbot : PrefixClean w k A B M bottom.get) :
    let res := evalChunk k g M bottom exportSum
    PrefixClean w k a b M res.1.get ∧
    (exportSum = true → ValidSummary w k (g.nodes.map (·.step)) 0 res.2.get) := by
  obtain ⟨hne, hpeak, hloss, _, hmulti⟩ := hvg
  cases hns : g.nodes with
  | nil => exact (hne hns).elim
  | cons nd₀ rest =>
    cases rest with
    | nil =>
      rw [hns] at hc hpeak hloss
      obtain ⟨ha_eq, hb_eq, hv, hEnd⟩ := hc
      subst ha_eq; subst hb_eq
      unfold evalChunk
      rw [hns]
      dsimp only
      have hcap1 : min (nd₀.step.b - nd₀.step.a)
          (k * ratio (rangeSum w nd₀.step.a (nd₀.step.b - nd₀.step.a)) (w nd₀.step.p) + 2 * (k - 1)) ≤ M := by
        rw [hpeak, show chainPeak [nd₀] = nd₀.R by simp [chainPeak]] at hcap
        rw [← hv.hW, ← hv.hR]
        unfold cap at hcap; omega
      have hAB : PrefixClean w k nd₀.step.a nd₀.step.p M
          (if nd₀.heavyRight then nd₀.lightTable else bottom).get ∧
          PrefixClean w k (nd₀.step.p + 1) nd₀.step.b M
          (if nd₀.heavyRight then bottom else nd₀.lightTable).get := by
        cases hhr : nd₀.heavyRight
        · have hd := hv.hdir; rw [hhr] at hd
          obtain ⟨hi, hj, _, hR⟩ := hd
          obtain ⟨hA, hB⟩ := hEnd
          rw [hi] at hA; rw [hj] at hB; subst hA; subst hB
          exact ⟨by simpa using hbot, by simpa using hR.toPrefixClean⟩
        · have hd := hv.hdir; rw [hhr] at hd
          obtain ⟨hi, hj, _, hL⟩ := hd
          obtain ⟨hA, hB⟩ := hEnd
          rw [hi] at hA; rw [hj] at hB; subst hA; subst hB
          exact ⟨by simpa using hL.toPrefixClean, by simpa using hbot⟩
      have hTbl : PrefixClean w k nd₀.step.a nd₀.step.b M
          (fastFinish (if nd₀.heavyRight then nd₀.lightTable else bottom)
            (if nd₀.heavyRight then bottom else nd₀.lightTable)
            k (nd₀.step.b - nd₀.step.a) nd₀.W nd₀.wp M).get := by
        rw [hv.hwp, hv.hW]
        exact fastFinish_clean hk hv.ha hv.hb hv.peak hv.tie hcap1 hAB.1 hAB.2
      refine ⟨hTbl, fun hexp => ?_⟩
      rw [ite_eq_left hexp]
      simpa [hv.hwp, hv.hW] using leafSummary_valid hk hv.ha hv.hb hv.hdir
    | cons nd₁ rest' =>
      rw [hns] at hc hpeak hloss hmulti
      have ⟨hP_le, h8k⟩ := hmulti (by simp)
      have ha_eq : nd₀.step.a = a := hc.1
      have hb_eq : nd₀.step.b = b := hc.2.1
      have hv₀ : ValidNode w k nd₀ := hc.2.2.1
      subst ha_eq; subst hb_eq
      unfold evalChunk
      rw [hns]
      dsimp only
      let ns := nd₀ :: nd₁ :: rest'
      let n := nd₀.step.b - nd₀.step.a
      let M' := min M n
      let D := g.lossSum
      let h := k - 1
      let T := (nd₀.R - 2 * h + k - 1) / k
      have hD_eq : D = stepsLoss (ns.map (·.step)) := by
        dsimp only [D, ns]
        rw [hloss, chainLoss_eq_stepsLoss]
      have hD_pos : 1 ≤ D := by
        have := hc.loss_pos (by simp)
        dsimp only [D]; omega
      have hR_big : 8 * k ≤ nd₀.R := by
        have := Nat.mul_le_mul_left (8 * k) hD_pos
        dsimp only [D] at this; omega
      have hR_le_kT : nd₀.R ≤ k * T + 2 * (k - 1) := by
        dsimp only [T, h]
        have h1 := Nat.div_add_mod (nd₀.R - 2 * (k - 1) + k - 1) k
        have h2 := Nat.mod_lt (nd₀.R - 2 * (k - 1) + k - 1) (show 0 < k by omega)
        omega
      have hT_below : ∀ m, m < T → k * m + 2 * (k - 1) < nd₀.R := by
        intro m hm
        have h1 : m + 1 ≤ T := by omega
        have h2 := Nat.mul_le_mul_left k h1
        have h3 := Nat.mul_div_le (nd₀.R - 2 * (k - 1) + k - 1) k
        rw [Nat.mul_add, Nat.mul_one] at h2
        dsimp only [T, h] at h2
        omega
      obtain ⟨hmargin, hbudget⟩ := inner_room hk hD_pos h8k hR_le_kT hP_le
      have hSteps : ValidSteps w g.peak A B nd₀.step.a nd₀.step.b (ns.map (·.step)) :=
        hc.toSteps (by omega)
      have hSpine : Spine w g.peak A B nd₀.step.a nd₀.step.b D := by
        rw [hD_eq]; exact hSteps.toSpine
      have hNz : n - D = B - A := by
        have hsz := hc.size
        omega
      let e := chunkExponent k (T - D) (min (n - D) M')
      have he : Fits k 2 e (T - D) (min (B - A) M') := by
        rw [← hNz]; exact chunkExponent_fits _ _ _
      have hWin : Window w k nd₀.step.a nd₀.step.b A B D g.peak e T M' bottom.get :=
        ⟨hk, hSpine, hmargin, ⟨2, hbudget, he⟩, by dsimp only [M', n, D]; omega,
          (hbot.mono (Nat.min_le_left M n)).toPrefix⟩
      have hS := evalSummaryW_valid (e := e) hk ns (by simp) hc
      have hBatch := batchTable_exact hSteps hD_eq hS hWin
      have hcapR : min n (ratio (rangeSum w nd₀.step.a n) (w nd₀.step.p)) ≤ M := by
        rw [← hv₀.hW, ← hv₀.hR]
        have hR_le_P : nd₀.R ≤ g.peak := by
          rw [hpeak]; simp only [chainPeak]; exact Nat.le_max_left _ _
        have hkR : nd₀.R ≤ k * g.peak :=
          Nat.le_trans hR_le_P (Nat.le_mul_of_pos_left g.peak (by omega))
        unfold cap at hcap
        dsimp only [n]
        omega
      have hHiAll : ∀ l m r, l < k → r < k → T ≤ m → m ≤ M →
          Cell w k nd₀.step.a nd₀.step.b l m r
            ((batchTable k e D n (n - D) T M' (evalSummaryW k e ns) bottom).get l m r) := by
        intro l m r hl hr hTm hmM
        by_cases hmN : m ≤ M'
        · rw [hNz]; exact hBatch l m r hl hr hTm hmN
        · unfold batchTable
          rw [MemTable.get_build, ite_eq_right (by dsimp only [M', n] at hmN ⊢; omega)]
          apply impossible
          intro H
          have := (root_bounds (by omega) H).1
          dsimp only [M', n] at hmN; omega
      have hTbl : PrefixClean w k nd₀.step.a nd₀.step.b M
          (fastFillForced n k nd₀.W T M
            (batchTable k e D n (n - D) T M' (evalSummaryW k e ns) bottom)).get := by
        rw [hv₀.hW]
        exact fastFillForced_clean hk hv₀.ha hv₀.hb hv₀.peak hv₀.tie
          (fun m' hm' => by rw [← hv₀.hW, ← hv₀.hR]; exact hT_below m' hm')
          hcapR hHiAll
      refine ⟨hTbl, fun hexp => ?_⟩
      rw [ite_eq_left hexp]
      exact pureSummary_valid hk hS

/-- Evaluate a nonempty list of chunks right-to-left using weighted 3-way splits and outer `Q=1` batching. -/
def evalChunks (k : Nat) (gs : List Chunk) (M : Nat) (bottom : MemTable)
    (exportSum : Bool) : MemTable × MemSummary :=
  match gs with
  | [] => (bottom, MemSummary.empty k 0)
  | [g] => evalChunk k g M bottom exportSum
  | g₀ :: g₁ :: rest =>
      let gs' := g₀ :: g₁ :: rest
      let sp := split3By (fun g : Chunk => g.weight) g₀ (g₁ :: rest)
      let L := sp.1
      let mid := sp.2.1
      let R := sp.2.2
      have hspec := split3By_spec (fun g : Chunk => g.weight) g₀ (g₁ :: rest)
      have _ : L.length < gs'.length := hspec.2.1
      have _ : R.length < gs'.length := hspec.2.2
      let n := chunksSpan gs'
      let D := chunksLossFast gs'
      let P := chunksPeakFast gs'
      let U := cap k D P
      let Msub := min U n
      let need := exportSum || decide (U < min M n)
      let (tblR, sumR) := if R.isEmpty then (bottom, MemSummary.empty k 0)
                          else evalChunks k R Msub bottom need
      let (tblM, sumM) := evalChunk k mid Msub tblR need
      let sumMR := if need then (if R.isEmpty then sumM else composeSummary k 0 sumM sumR)
                   else MemSummary.empty k 0
      let (tblL, sumL) := if L.isEmpty then (tblM, sumMR)
                          else
                            let (tL, sL) := evalChunks k L Msub tblM need
                            (tL, if need then composeSummary k 0 sL sumMR else MemSummary.empty k 0)
      let tbl :=
        if U < min M n then
          let hiTbl := batchTable k 0 D n (n - D) (U + 1) (min M n) sumL bottom
          MemTable.build k (min M n) (fun l m r => if m ≤ U then tblL.get l m r else hiTbl.get l m r)
        else
          MemTable.build k (min M n) tblL.get
      let outSum := if exportSum then sumL else MemSummary.empty k 0
      (tbl, outSum)
termination_by gs.length

private theorem evalChunks_combine {w : Nat → Nat} {k A B a b M D P : Nat}
    {gs : List Chunk} {bottom : MemTable} {lRes : MemTable × MemSummary} {exportSum : Bool}
    (hk : 3 ≤ k)
    (hc : ValidChain w k A B a b (chunksNodes gs))
    (hD_orig : D = chunksLoss gs)
    (hP_orig : P = chunksPeak gs)
    (hbot : PrefixClean w k A B M bottom.get)
    (hL_spec : PrefixClean w k a b (min (cap k D P) (b - a)) lRes.1.get ∧
      ((exportSum || decide (cap k D P < min M (b - a))) = true →
        ValidSummary w k ((chunksNodes gs).map (·.step)) 0 lRes.2.get)) :
    PrefixClean w k a b M
      (if cap k D P < min M (b - a) then
        let hiTbl := batchTable k 0 D (b - a) (b - a - D) (cap k D P + 1) (min M (b - a)) lRes.2 bottom
        MemTable.build k (min M (b - a)) (fun l m r => if m ≤ cap k D P then lRes.1.get l m r else hiTbl.get l m r)
      else
        MemTable.build k (min M (b - a)) lRes.1.get).get ∧
    (exportSum = true → ValidSummary w k ((chunksNodes gs).map (·.step)) 0
      (if exportSum then lRes.2 else MemSummary.empty k 0).get) := by
  let U := cap k D P
  let Msub := min U (b - a)
  refine ⟨?_, fun hexp => ?_⟩
  · by_cases hU : U < min M (b - a)
    · rw [ite_eq_left hU]
      have hneed_true : (exportSum || decide (U < min M (b - a))) = true := by simp [hU]
      have hSumAll := hL_spec.2 hneed_true
      have hSteps : ValidSteps w P A B a b ((chunksNodes gs).map (·.step)) :=
        hc.toSteps (by rw [hP_orig]; exact Nat.le_refl _)
      have hD_steps : D = stepsLoss ((chunksNodes gs).map (·.step)) := by
        rw [hD_orig, chunksLoss, chainLoss_eq_stepsLoss]
      have hSpine : Spine w P A B a b D := by rw [hD_steps]; exact hSteps.toSpine
      obtain ⟨hmargin, hbudget⟩ := outer_room (D := D) (P := P) hk
      have hNz : b - a - D = B - A := by
        have hsz := hc.size
        rw [hD_orig, chunksLoss]
        omega
      have hWin : Window w k a b A B D P 0 (U + 1) (min M (b - a)) bottom.get :=
        ⟨hk, hSpine, hmargin, ⟨0, hbudget, Or.inl rfl⟩, by omega,
          (hbot.mono (Nat.min_le_left M (b - a))).toPrefix⟩
      have hBatch := batchTable_exact hSteps hD_steps hSumAll hWin
      apply MemTable.build_prefixClean hk
      intro l m r hl hr hm
      by_cases hmU : m ≤ U
      · rw [ite_eq_left hmU]
        exact hL_spec.1 l m r hl hr (by omega)
      · rw [ite_eq_right hmU]
        rw [hNz]
        exact hBatch l m r hl hr (by omega) hm
    · rw [ite_eq_right hU]
      apply MemTable.build_prefixClean hk
      intro l m r hl hr hm
      exact hL_spec.1 l m r hl hr (by omega)
  · rw [ite_eq_left hexp]
    exact hL_spec.2 (by simp [hexp])

theorem evalChunks_spec {w : Nat → Nat} {k A B a b M : Nat} {bottom : MemTable}
    {exportSum : Bool} (hk : 3 ≤ k) (gs : List Chunk) (hne : gs ≠ [])
    (hvg : ∀ g ∈ gs, ValidChunk k g)
    (hc : ValidChain w k A B a b (chunksNodes gs))
    (hcap : min (b - a) (cap k (chunksLoss gs) (chunksPeak gs)) ≤ M)
    (hbot : PrefixClean w k A B M bottom.get) :
    let res := evalChunks k gs M bottom exportSum
    PrefixClean w k a b M res.1.get ∧
    (exportSum = true → ValidSummary w k ((chunksNodes gs).map (·.step)) 0 res.2.get) := by
  induction hn : gs.length using Nat.strongRecOn generalizing gs a b A B M bottom exportSum with
  | ind len ih =>
    cases gs with
    | nil => exact (hne rfl).elim
    | cons g₀ rest =>
      cases rest with
      | nil =>
        rw [evalChunks]
        have hvg₀ := hvg g₀ (by simp)
        have hnodes : chunksNodes [g₀] = g₀.nodes := by simp [chunksNodes]
        have hloss : chunksLoss [g₀] = g₀.lossSum := by
          simp [chunksLoss, hnodes, hvg₀.2.2.1]
        have hpeak : chunksPeak [g₀] = g₀.peak := by
          simp [chunksPeak, hnodes, hvg₀.2.1]
        rw [hnodes] at hc ⊢
        rw [hloss, hpeak] at hcap
        exact evalChunk_spec hk hvg₀ hc hcap hbot
      | cons g₁ rest' =>
        rw [evalChunks]
        dsimp only
        have hspec := split3By_spec (fun g : Chunk => g.weight) g₀ (g₁ :: rest')
        generalize hsp : split3By (fun g : Chunk => g.weight) g₀ (g₁ :: rest') = sp
        rw [hsp] at hspec
        obtain ⟨L, mid, R⟩ := sp
        dsimp only at hspec ⊢
        have hEq : L ++ [mid] ++ R = g₀ :: g₁ :: rest' := hspec.1
        have hLlt : L.length < len := by rw [← hn]; exact hspec.2.1
        have hRlt : R.length < len := by rw [← hn]; exact hspec.2.2
        have hg0ne := (hvg g₀ (by simp)).1
        have hn_eq : chunksSpan (g₀ :: g₁ :: rest') = b - a := by
          cases h0 : g₀.nodes with
          | nil => exact (hg0ne h0).elim
          | cons nd tail =>
            have hns : chunksNodes (g₀ :: g₁ :: rest') = nd :: (tail ++ chunksNodes (g₁ :: rest')) := by
              simp [chunksNodes, h0]
            rw [hns] at hc
            obtain ⟨ha_eq, hb_eq, _, _⟩ := hc
            simp [chunksSpan, h0, ha_eq, hb_eq]
        have hDFast : chunksLossFast (g₀ :: g₁ :: rest') = chunksLoss (g₀ :: g₁ :: rest') :=
          chunksLossFast_eq _ hvg
        have hPFast : chunksPeakFast (g₀ :: g₁ :: rest') = chunksPeak (g₀ :: g₁ :: rest') :=
          chunksPeakFast_eq _ hvg
        generalize hn0_eq : chunksSpan (g₀ :: g₁ :: rest') = n0
        have hn0_val : n0 = b - a := hn0_eq.symm.trans hn_eq
        subst hn0_val
        generalize hD0_eq : chunksLossFast (g₀ :: g₁ :: rest') = D
        generalize hP0_eq : chunksPeakFast (g₀ :: g₁ :: rest') = P
        have hD_orig : D = chunksLoss (g₀ :: g₁ :: rest') := hD0_eq.symm.trans hDFast
        have hP_orig : P = chunksPeak (g₀ :: g₁ :: rest') := hP0_eq.symm.trans hPFast
        have hnodes_eq : chunksNodes (g₀ :: g₁ :: rest') = chunksNodes L ++ mid.nodes ++ chunksNodes R := by
          rw [← hEq]; simp [chunksNodes, List.flatMap_append]
        have hc' : ValidChain w k A B a b (chunksNodes L ++ mid.nodes ++ chunksNodes R) := by
          rw [← hnodes_eq]; exact hc
        obtain ⟨a₂, b₂, hcLM, hcR⟩ := hc'.split_append
        obtain ⟨a₁, b₁, hcL, hcM⟩ := hcLM.split_append
        have hvgL : ∀ g ∈ L, ValidChunk k g := fun g hg => hvg g (by rw [← hEq]; simp [hg])
        have hvgM : ValidChunk k mid := hvg mid (by rw [← hEq]; simp)
        have hvgR : ∀ g ∈ R, ValidChunk k g := fun g hg => hvg g (by rw [← hEq]; simp [hg])
        have hD_eq : D = chunksLoss L + mid.lossSum + chunksLoss R := by
          rw [hD_orig, chunksLoss, hnodes_eq, chainLoss_append, chainLoss_append, hvgM.2.2.1]; rfl
        have hP_eq : P = max (max (chunksPeak L) mid.peak) (chunksPeak R) := by
          rw [hP_orig, chunksPeak, hnodes_eq, chainPeak_append, chainPeak_append, hvgM.2.1]; rfl
        have hszL := hcL.size
        have hszM := hcM.size
        have hszR := hcR.size
        let U := cap k D P
        let Msub := min U (b - a)
        let need := exportSum || decide (U < min M (b - a))
        have hMsub_le_M : Msub ≤ M := by
          dsimp only [Msub, U]; rw [hD_orig, hP_orig]; omega
        have hbotSub : PrefixClean w k A B Msub bottom.get := hbot.mono hMsub_le_M
        have hcap_piece : ∀ D' P' sz', D' ≤ D → P' ≤ P → sz' ≤ b - a → min sz' (cap k D' P') ≤ Msub := by
          intro D' P' sz' hD' hP' hsz'
          have hmul := Nat.mul_le_mul_left k hP'
          dsimp only [Msub, U, cap]; omega
        -- Step 1: right part `R`
        generalize hrRes : (if R.isEmpty then (bottom, MemSummary.empty k 0)
                            else evalChunks k R Msub bottom need) = rRes
        have hR_spec : PrefixClean w k a₂ b₂ Msub rRes.1.get ∧
            (need = true → R ≠ [] → ValidSummary w k ((chunksNodes R).map (·.step)) 0 rRes.2.get) := by
          cases R with
          | nil =>
            obtain ⟨rfl, rfl⟩ := hcR
            rw [← hrRes]; simp [hbotSub]
          | cons y ys =>
            have hcapR : min (b₂ - a₂) (cap k (chunksLoss (y :: ys)) (chunksPeak (y :: ys))) ≤ Msub :=
              hcap_piece _ _ _ (by omega) (by omega) (by omega)
            have hrec := ih (y :: ys).length hRlt (y :: ys) (by simp) hvgR hcR hcapR hbotSub (exportSum := need) rfl
            rw [← hrRes]
            exact ⟨by simpa using hrec.1, fun hn' _ => by simpa using hrec.2 hn'⟩
        -- Step 2: middle chunk `mid`
        have hcapM : min (b₁ - a₁) (cap k mid.lossSum mid.peak) ≤ Msub :=
          hcap_piece _ _ _ (by omega) (by omega) (by omega)
        have hM_spec := evalChunk_spec hk hvgM hcM hcapM hR_spec.1 (exportSum := need)
        generalize hmRes : evalChunk k mid Msub rRes.1 need = mRes
        rw [hmRes] at hM_spec
        -- Compose `mid` and `R` (guarded by `need`!)
        generalize hsumMR : (if need then (if R.isEmpty then mRes.2 else composeSummary k 0 mRes.2 rRes.2)
                             else MemSummary.empty k 0) = sumMR
        have hMR_sum : need = true →
            ValidSummary w k ((mid.nodes ++ chunksNodes R).map (·.step)) 0 sumMR.get := by
          intro hneed
          cases R with
          | nil =>
            rw [← hsumMR, ite_eq_left hneed]; simpa [chunksNodes] using hM_spec.2 hneed
          | cons y ys =>
            have hSR := hR_spec.2 hneed (by simp)
            rw [← hsumMR, ite_eq_left hneed]
            simpa [List.map_append] using composeSummary_valid hk (hM_spec.2 hneed) hSR
        -- Step 3: left part `L`
        generalize hlRes : (if L.isEmpty then (mRes.1, sumMR)
                            else
                              let prL := evalChunks k L Msub mRes.1 need
                              (prL.1, if need then composeSummary k 0 prL.2 sumMR else MemSummary.empty k 0)) = lRes
        have hL_spec : PrefixClean w k a b Msub lRes.1.get ∧
            (need = true → ValidSummary w k ((chunksNodes (g₀ :: g₁ :: rest')).map (·.step)) 0 lRes.2.get) := by
          cases L with
          | nil =>
            obtain ⟨rfl, rfl⟩ := hcL
            rw [← hlRes]
            refine ⟨by simpa using hM_spec.1, fun hneed => ?_⟩
            have := hMR_sum hneed
            rw [hnodes_eq]
            simpa [chunksNodes] using this
          | cons x xs =>
            have hcapL : min (b - a) (cap k (chunksLoss (x :: xs)) (chunksPeak (x :: xs))) ≤ Msub :=
              hcap_piece _ _ _ (by omega) (by omega) (by omega)
            have hrec := ih (x :: xs).length hLlt (x :: xs) (by simp) hvgL hcL hcapL hM_spec.1 (exportSum := need) rfl
            rw [← hlRes]
            refine ⟨by simpa using hrec.1, fun hneed => ?_⟩
            have hSL := hrec.2 hneed
            have hSMR := hMR_sum hneed
            have hcomp := composeSummary_valid hk hSL hSMR
            simpa [hneed, hnodes_eq, List.map_append, List.append_assoc] using hcomp
        -- Step 4: combine prefix `[0, U]` with outer `Q=1` batch `[U+1, min M (b-a)]`
        exact evalChunks_combine hk hc hD_orig hP_orig hbot hL_spec

/-! ### 7. Heavy-light Cartesian decomposition on `CTree` and top-level `solveV6` -/

mutual
/-- Extract the heavy chain from a prebuilt `CTree` in `O(chain len)` without rescanning
pivots or range sums, recursively solving each light subtree with `evalV6Tree`. -/
def extractChainV6 (k : Nat) : CTree → List ChainNode × Nat × Nat
  | .leaf x => ([], x, x)
  | .node x p y wp W l r =>
      let R := ratio W wp
      let leftSz := p - x
      let rightSz := y - (p + 1)
      if rightSz ≤ leftSz then
        let lightTbl := evalV6Tree k r
        let nd : ChainNode := ⟨⟨x, y, p, x, p⟩, false, rightSz, lightTbl, wp, W, R⟩
        let (rest, A, B) := extractChainV6 k l
        (nd :: rest, A, B)
      else
        let lightTbl := evalV6Tree k l
        let nd : ChainNode := ⟨⟨x, y, p, p + 1, y⟩, true, leftSz, lightTbl, wp, W, R⟩
        let (rest, A, B) := extractChainV6 k r
        (nd :: rest, A, B)
termination_by t => 2 * t.size
decreasing_by
  all_goals simp only [CTree.size]; omega

/-- Full V6 recursive solver directly over the `O(n)` prebuilt `CTree`, returning a
strictly-evaluated `MemTable`. Every subroutine runs within the `O_k(n log n)` bound. -/
def evalV6Tree (k : Nat) : CTree → MemTable
  | .leaf _ => MemTable.empty k
  | .node a p b wp W l r =>
      let (nodes, _, _) := extractChainV6 k (.node a p b wp W l r)
      let gs := makeChunks k nodes
      let (tbl, _) := evalChunks k gs (b - a) (MemTable.empty k) false
      MemTable.build k (b - a) tbl.get
termination_by t => 2 * t.size + 1
decreasing_by
  omega
end

private theorem extractChainV6_spec {w : Nat → Nat} {k : Nat}
    (t : CTree) (hvt : ValidCTree w t)
    (ihEval : ∀ u : CTree, u.size < t.size → ValidCTree w u → Exact w k u.lo u.hi (evalV6Tree k u).get) :
    let res := extractChainV6 k t
    ValidChain w k res.2.1 res.2.2 t.lo t.hi res.1 ∧ res.2.1 = res.2.2 ∧
    (t.lo < t.hi → res.1 ≠ []) := by
  induction t with
  | leaf x =>
    unfold extractChainV6
    exact ⟨⟨rfl, rfl⟩, rfl, fun h => by simp [CTree.lo, CTree.hi] at h⟩
  | node x p y wp W l r ihl ihr =>
    obtain ⟨hxp, hpy, hwp, hW, hL, hR, hllo, hlhi, hvl, hrlo, hrhi, hvr⟩ := hvt
    have hpeak : ∀ z, x ≤ z → z < y → w z ≤ w p :=
      ValidCTree.peak ⟨hxp, hpy, hwp, hW, hL, hR, hllo, hlhi, hvl, hrlo, hrhi, hvr⟩
    have htie : w p = 0 → p = x :=
      ValidCTree.tie ⟨hxp, hpy, hwp, hW, hL, hR, hllo, hlhi, hvl, hrlo, hrhi, hvr⟩
    have hcanon : p = pivot w x (y - x) :=
      ValidCTree.canon ⟨hxp, hpy, hwp, hW, hL, hR, hllo, hlhi, hvl, hrlo, hrhi, hvr⟩
    have hl_lt : l.size < (CTree.node x p y wp W l r).size := by simp [CTree.size]; omega
    have hr_lt : r.size < (CTree.node x p y wp W l r).size := by simp [CTree.size]; omega
    rw [extractChainV6]
    dsimp only
    by_cases hside : y - (p + 1) ≤ p - x
    · rw [ite_eq_left hside]
      have hlight := ihEval r hr_lt hvr
      rw [hrlo, hrhi] at hlight
      have hrec := ihl hvl (fun u hu hvu => ihEval u (Nat.lt_trans hu hl_lt) hvu)
      rw [hllo, hlhi] at hrec
      refine ⟨⟨rfl, rfl, ⟨hxp, hpy, hpeak, htie, hcanon, hwp, hW, by rw [hwp],
        by simpa using hlight⟩, hrec.1⟩, hrec.2.1, fun _ => by simp⟩
    · rw [ite_eq_right hside]
      have hlight := ihEval l hl_lt hvl
      rw [hllo, hlhi] at hlight
      have hrec := ihr hvr (fun u hu hvu => ihEval u (Nat.lt_trans hu hr_lt) hvu)
      rw [hrlo, hrhi] at hrec
      refine ⟨⟨rfl, rfl, ⟨hxp, hpy, hpeak, htie, hcanon, hwp, hW, by rw [hwp],
        by simpa using hlight⟩, hrec.1⟩, hrec.2.1, fun _ => by simp⟩

theorem evalV6Tree_exact {w : Nat → Nat} {k : Nat} (hk : 3 ≤ k)
    (t : CTree) (hvt : ValidCTree w t) :
    Exact w k t.lo t.hi (evalV6Tree k t).get := by
  induction hn : t.size using Nat.strongRecOn generalizing t with
  | ind sz ih =>
    cases t with
    | leaf x =>
      rw [evalV6Tree]
      exact MemTable.empty_exact w k x x hk rfl
    | node a p b wp W l r =>
      have hap := hvt.1
      have hpb := hvt.2.1
      rw [evalV6Tree]
      dsimp only
      have hExt := extractChainV6_spec (.node a p b wp W l r) hvt
        (fun u hu hvu => ih u.size (by rw [← hn]; exact hu) u hvu rfl)
      let ext := extractChainV6 k (.node a p b wp W l r)
      have hneNodes : ext.1 ≠ [] := hExt.2.2 (by simp [CTree.lo, CTree.hi]; omega)
      have ⟨hFlat, hValidChunks⟩ := makeChunks_spec k ext.1
      let gs := makeChunks k ext.1
      have hneGs : gs ≠ [] := by
        intro hempty
        dsimp only [gs] at hempty
        rw [hempty] at hFlat
        exact hneNodes hFlat.symm
      have hcGs : ValidChain w k ext.2.1 ext.2.2 a b (chunksNodes gs) := by
        dsimp only [chunksNodes]; rw [hFlat]; exact hExt.1
      have hbot : PrefixClean w k ext.2.1 ext.2.2 (b - a) (MemTable.empty k).get :=
        (MemTable.empty_exact w k ext.2.1 ext.2.2 hk hExt.2.1).toPrefixClean
      have hChunks := evalChunks_spec hk gs hneGs hValidChunks hcGs (Nat.min_le_left _ _) hbot
        (exportSum := false)
      exact MemTable.build_exact hk hChunks.1

/-- End-to-end executable `O_k(n log n)` V6 solver for strict full `k`-ary optimal alphabetic trees. -/
def solveGeneral (xs : List Nat) (k : Nat) : Option Nat :=
  (evalV6Tree k (buildCTree xs)).get 0 1 0

theorem solveGeneral_correct (xs : List Nat) (k : Nat) (hk : 3 ≤ k) (c : Nat) :
    solveGeneral xs k = some c ↔ Best xs k c := by
  have ⟨hlo, hhi, hvt⟩ := buildCTree_valid xs
  have h0 := evalV6Tree_exact (w := weights xs) hk (buildCTree xs) hvt
  rw [hlo, hhi] at h0
  have h := h0 0 1 0 (by omega) (by omega) c
  have rep : ∀ t, ValidTree (weights xs) k 0 xs.length t ↔ Realizes xs k t := by
    intro t; simp [ValidTree, Realizes, input_eq]
  unfold solveGeneral
  rw [h, one_iff]
  have hx : ∀ t, ValidTree (weights xs) k 0 xs.length t →
      optForest (weights xs) k 0 xs.length 0 1 0 = optCost (weights xs) k 0 xs.length := by
    intro t ht
    have hp := leaves_length_pos_full (by omega) t ht.1
    have hm := leaves_length_mod (by omega) t ht.1
    rw [(rep t).mp ht |>.2] at hp hm
    exact optForest_010_eq_optCost _ _ _ _ (by omega) (by omega) (by simpa using hm)
  constructor
  · rintro ⟨⟨t, ht⟩, rfl⟩
    rw [hx t ht]
    have hp := leaves_length_pos_full (by omega) t ht.1
    have hm := leaves_length_mod (by omega) t ht.1
    rw [(rep t).mp ht |>.2] at hp hm
    obtain ⟨s, hs, hc⟩ := optCost_attained (weights xs) k 0 xs.length (by omega)
      (by omega) (by simpa using hm)
    refine ⟨⟨s, (rep _).mp hs, hc, by rw [← mergeCost_eq_weightedDepth, hc]⟩, ?_⟩
    intro u hu
    rw [← mergeCost_eq_weightedDepth]
    exact ⟨optCost_le _ _ _ _ u ((rep _).mpr hu), optCost_le _ _ _ _ u ((rep _).mpr hu)⟩
  · rintro ⟨⟨t, ht, rfl, _⟩, hmin⟩
    have hv := (rep t).mpr ht
    refine ⟨⟨t, hv⟩, ?_⟩
    rw [hx t hv]
    have hp := leaves_length_pos_full (by omega) t ht.1
    have hm := leaves_length_mod (by omega) t ht.1
    rw [ht.2] at hp hm
    obtain ⟨s, hs, hc⟩ := optCost_attained (weights xs) k 0 xs.length (by omega)
      (by omega) (by simpa using hm)
    exact Nat.le_antisymm (hc ▸ (hmin s ((rep s).mp hs)).1) (optCost_le _ _ _ _ t hv)

theorem solveGeneral_none (xs : List Nat) (k : Nat) (hk : 3 ≤ k) :
    solveGeneral xs k = none ↔ ¬ ∃ t, Realizes xs k t := by
  have ⟨hlo, hhi, hvt⟩ := buildCTree_valid xs
  have h0 := evalV6Tree_exact (w := weights xs) hk (buildCTree xs) hvt
  rw [hlo, hhi] at h0
  have h := h0 0 1 0 (by omega) (by omega)
  have main : ∀ c, solveGeneral xs k = some c ↔ (∃ t, Realizes xs k t) ∧
      c = optForest (weights xs) k 0 xs.length 0 1 0 := by
    intro c
    unfold solveGeneral
    rw [h, one_iff]
    simp [Realizes, ValidTree, input_eq]
  constructor
  · intro H ex
    have he := (main _).mpr ⟨ex, rfl⟩
    rw [H] at he
    contradiction
  · intro no
    cases he : solveGeneral xs k with
    | none => rfl
    | some c => exact (no ((main c).mp he).1).elim

theorem solveGeneral_length (xs : List Nat) (k : Nat) (hk : 3 ≤ k) :
    solveGeneral xs k = none ↔ xs.length % (k - 1) ≠ 1 := by
  rw [solveGeneral_none xs k hk]
  constructor
  · intro no h
    have hp : 0 < xs.length := by
      apply Nat.pos_of_ne_zero; intro he
      simp [show xs.length = 0 by omega] at h
    obtain ⟨t, ht, he⟩ := exists_valid_tree (weights xs) k (by omega) xs.length 0 hp
      (by rwa [Nat.mod_eq_of_lt (show 1 < k - 1 by omega)])
    exact no ⟨t, ht, by simpa [input_eq] using he⟩
  · rintro h ⟨t, hk', ht⟩
    exact h (by rw [← ht]; exact leaves_length_mod_ge3 hk t hk')

/-- Reject invalid lengths before building a tree. For a valley use the
two queues, otherwise use the general heavy-chain algorithm. -/
def solveV6 (xs : List Nat) (k : Nat) : Option Nat :=
  if xs.length % (k-1) = 1 then
    match Valley.quick xs k with
    | some c => some c
    | none => solveGeneral xs k
  else none

theorem solveV6_eq_general (xs : List Nat) (k : Nat) (hk : 3 ≤ k) :
    solveV6 xs k = solveGeneral xs k := by
  unfold solveV6
  split
  · rename_i hn
    cases he : Valley.quick xs k with
    | none => rfl
    | some c =>
      exact ((solveGeneral_correct xs k hk c).mpr (Valley.quick_correct xs k c hk hn he)).symm
  · exact ((solveGeneral_length xs k hk).mpr (by assumption)).symm

theorem solveV6_correct (xs : List Nat) (k : Nat) (hk : 3 ≤ k) (c : Nat) :
    solveV6 xs k = some c ↔ Best xs k c := by
  rw [solveV6_eq_general xs k hk,solveGeneral_correct xs k hk]

theorem solveV6_none (xs : List Nat) (k : Nat) (hk : 3 ≤ k) :
    solveV6 xs k = none ↔ ¬ ∃ t, Realizes xs k t := by
  rw [solveV6_eq_general xs k hk,solveGeneral_none xs k hk]

theorem solveV6_length (xs : List Nat) (k : Nat) (hk : 3 ≤ k) :
    solveV6 xs k = none ↔ xs.length % (k-1) ≠ 1 := by
  rw [solveV6_eq_general xs k hk,solveGeneral_length xs k hk]

end KaryAlphabetic.V6
