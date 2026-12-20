import KaryAlphabetic.V6.V6Algo
import KaryAlphabetic.V6.Potential

/-!
Global `O_k(n log n)` work and `O(n)` live-space formalization for V6 (zero Mathlib).

This module formally proves all four pillars of V6's complexity analysis and connects
them directly to the executable functions `makeChunks` and `split3By` from `V6Algo.lean`:

  1. `ratio_step_bound`: along any valid heavy step `[a, b) → [i, j)` deleting `d` leaves,
     `R(a, b) ≤ R(i, j) + d`, so every heavy chain satisfies `KaryPotential.valid`.
  2. `chunks_potential_bound`: for every `t : Nat` and every valid chain `nodes` ending
     at an empty interval, `makeChunks k nodes` satisfies
       `∑_{g ∈ makeChunks k nodes} pot t g.weight ≤ 11 * ∑_{nd ∈ nodes} pot t (nodeLoss nd)`.
  3. `split3_work_bound`: for any positive-weight list with total weight `≤ 2^t`, the
     weighted 3-way split recursion `split3By` satisfies
       `split3Work wt xs ≤ 2 * ∑_{x ∈ xs} pot t (wt x)`.
  4. `global_hld_work_bound`, `buildCTree_pops_eq`, `v6_total_work_nlogn`, & `v6_live_space_linear`:
     using the exact integer identity `pot t x + phiAux t x = (t + 1) * x` and the explicit
     `t → t + 4` potential shift (`11 * N_C ≤ 2^(ceilLog2 N_C + 4)`), heavy-light telescoping
     on `solveGeneral`'s Cartesian tree `t := buildCTree xs` yields:
       - `buildCTreePops [] xs = xs.length` (exact `n` pushes + `n` pops for monotone-stack build)
       - `v6InnerWork k t ≤ 8 * n * (ceilLog2 n + 1)`
       - `v6OuterWork k t ≤ 176 * n * (ceilLog2 n + 1)`
       - `v6PrefixBudget k t ≤ (2 + 528 * (8 * k ^ 2 + 2 * k + 1)) * n * (ceilLog2 n + 1)`
       - `v6LiveSpace t ≤ 2 * n`.
-/

namespace KaryAlphabetic.V6

/-! ### 1. Weight-ratio step inequality (`ratio_step_bound`) -/

private theorem rangeSum_le_len_mul_max (w : Nat → Nat) (a n M : Nat)
    (h : ∀ x, a ≤ x → x < a + n → w x ≤ M) :
    rangeSum w a n ≤ n * M := by
  induction n generalizing a with
  | zero => simp [rangeSum]
  | succ n ih =>
    rw [rangeSum, Nat.succ_mul]
    have h0 : w a ≤ M := h a (Nat.le_refl _) (by omega)
    have hrest := ih (a + 1) (fun x hx1 hx2 => h x (by omega) (by omega))
    omega

private theorem rangeSum_add (w : Nat → Nat) (a m n : Nat) :
    rangeSum w a (m + n) = rangeSum w a m + rangeSum w (a + m) n := by
  induction m generalizing a with
  | zero => simp [rangeSum]
  | succ m ih =>
    rw [Nat.succ_add, rangeSum, rangeSum, ih (a + 1), show a + 1 + m = a + (m + 1) by omega]
    omega

private theorem rangeSum_split_pivot (w : Nat → Nat) (a p b : Nat) (ha : a ≤ p) (hb : p < b) :
    rangeSum w a (b - a) = rangeSum w a (p - a) + w p + rangeSum w (p + 1) (b - (p + 1)) := by
  have h1 := rangeSum_add w a (p - a) (b - p)
  rw [show p - a + (b - p) = b - a by omega, show a + (p - a) = p by omega] at h1
  have h2 : rangeSum w p (b - p) = w p + rangeSum w (p + 1) (b - (p + 1)) := by
    obtain ⟨m, hm⟩ : ∃ m, b - p = m + 1 := ⟨b - p - 1, by omega⟩
    rw [hm, rangeSum]
    congr 2; omega
  rw [h1, h2]; omega

/-- Along any Cartesian heavy step `[a, b) → [i, j)` deleting `d = loss a b i j` leaves,
the weight ratio `R = ratio W (w p)` drops by at most `d`. -/
theorem ratio_step_bound (w : Nat → Nat) (a b p i j : Nat)
    (ha : a ≤ p) (hb : p < b)
    (hpeak : ∀ x, a ≤ x → x < b → w x ≤ w p)
    (hside : Towards a b p i j) :
    let nextR := if i < j then ratio (rangeSum w i (j - i)) (w (pivot w i (j - i))) else 0
    ratio (rangeSum w a (b - a)) (w p) ≤ nextR + loss a b i j := by
  intro nextR
  have hloss_pos : 0 < loss a b i j := by
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> unfold loss <;> omega
  by_cases hwp0 : w p = 0
  · simp [ratio, hwp0]; omega
  · have hwp_pos : 0 < w p := Nat.pos_of_ne_zero hwp0
    have hsplit := rangeSum_split_pivot w a p b ha hb
    -- Total removed weight is bounded by `loss a b i j * w p`
    have hrem_le : rangeSum w a (b - a) ≤ rangeSum w i (j - i) + loss a b i j * w p := by
      rcases hside with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · rw [hi, hj]
        have hL := rangeSum_le_len_mul_max w a (p - a) (w p) (fun x hx1 hx2 => hpeak x hx1 (by omega))
        have hloss_eq : loss a b (p + 1) b = (p - a) + 1 := by unfold loss; omega
        rw [hloss_eq, Nat.add_mul, Nat.one_mul]
        omega
      · rw [hi, hj]
        have hR := rangeSum_le_len_mul_max w (p + 1) (b - (p + 1)) (w p)
          (fun x hx1 hx2 => hpeak x (by omega) (by omega))
        have hloss_eq : loss a b a p = (b - (p + 1)) + 1 := by unfold loss; omega
        rw [hloss_eq, Nat.add_mul, Nat.one_mul]
        omega
    have hdiv_step : rangeSum w a (b - a) / w p ≤ rangeSum w i (j - i) / w p + loss a b i j := by
      have h1 := Nat.div_le_div_right hrem_le (c := w p)
      rw [Nat.add_mul_div_right _ _ hwp_pos] at h1
      exact h1
    by_cases hij : i < j
    · have hp' := pivot_ok w i (j - i) (by omega)
      rw [Nat.add_sub_of_le (by omega : i ≤ j)] at hp'
      have hwp'_le : w (pivot w i (j - i)) ≤ w p := by
        rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hpeak _ (by omega) hp'.2.1
        · exact hpeak _ hp'.1 (by omega)
      have hnext_eq : nextR = ratio (rangeSum w i (j - i)) (w (pivot w i (j - i))) := by
        dsimp only [nextR]; rw [ite_eq_left hij]
      rw [hnext_eq]
      simp only [ratio, hwp0, ite_false]
      by_cases hwp'0 : w (pivot w i (j - i)) = 0
      · have hchild0 : rangeSum w i (j - i) = 0 := by
          have := rangeSum_le_len_mul_max w i (j - i) 0 (fun x hx1 hx2 => by
            have := hp'.2.2 x hx1 (by omega); omega)
          omega
        simp [hwp'0, hchild0] at hdiv_step ⊢
        omega
      · simp only [hwp'0, ite_false]
        have hmono : rangeSum w i (j - i) / w p ≤
            rangeSum w i (j - i) / w (pivot w i (j - i)) :=
          Nat.div_le_div_left hwp'_le (Nat.pos_of_ne_zero hwp'0)
        omega
    · have hchild0 : rangeSum w i (j - i) = 0 := by
        rw [show j - i = 0 by omega, rangeSum]
      simp only [ratio, hwp0, ite_false]
      rw [hchild0, Nat.zero_div, Nat.zero_add] at hdiv_step
      omega

/-- Extract `(d_i, R_{i+1})` pairs along a chain ending at `0`. -/
def chainEdges : List ChainNode → List (Nat × Nat)
  | [] => []
  | [nd] => [(nodeLoss nd, 0)]
  | nd :: nd' :: rest => (nodeLoss nd, nd'.R) :: chainEdges (nd' :: rest)

def headRatio : List ChainNode → Nat
  | [] => 0
  | nd :: _ => nd.R

theorem validChain_to_potential_valid {w : Nat → Nat} {k A B a b : Nat}
    (hAB : A = B) (nodes : List ChainNode) (hc : ValidChain w k A B a b nodes) :
    KaryPotential.valid (headRatio nodes) (chainEdges nodes) := by
  induction nodes generalizing a b with
  | nil => rfl
  | cons nd rest ih =>
    obtain ⟨ha_eq, hb_eq, hv, hrest⟩ := hc
    have hside : Towards nd.step.a nd.step.b nd.step.p nd.step.i nd.step.j :=
      (hv.toSplit (Nat.le_refl _)).side
    have hstep := ratio_step_bound w nd.step.a nd.step.b nd.step.p nd.step.i nd.step.j
      hv.ha hv.hb hv.peak hside
    dsimp only at hstep
    rw [← hv.hW, ← hv.hR] at hstep
    cases rest with
    | nil =>
      obtain ⟨hiA, hjB⟩ := hrest
      have hij : ¬ nd.step.i < nd.step.j := by omega
      rw [ite_eq_right hij] at hstep
      exact ⟨by simpa [headRatio, nodeLoss] using hstep, rfl⟩
    | cons nd' rest' =>
      have hi_eq := hrest.1
      have hj_eq := hrest.2.1
      have hv' := hrest.2.2.1
      have hij : nd.step.i < nd.step.j := by
        have := hv'.ha; have := hv'.hb; omega
      rw [ite_eq_left hij] at hstep
      have hR' : ratio (rangeSum w nd.step.i (nd.step.j - nd.step.i))
          (w (pivot w nd.step.i (nd.step.j - nd.step.i))) = nd'.R := by
        rw [← hi_eq, ← hj_eq, ← hv'.canon, ← hv'.hW, ← hv'.hR]
      rw [hR'] at hstep
      exact ⟨hstep, ih hrest⟩

/-! ### 2. Amortized 3-case chunk potential bound (`chunks_potential_bound`) -/

def nodesPot (t : Nat) : List ChainNode → Nat
  | [] => 0
  | nd :: rest => KaryPotential.pot t (nodeLoss nd) + nodesPot t rest

def chunksPot (t : Nat) : List Chunk → Nat
  | [] => 0
  | g :: rest => KaryPotential.pot t g.weight + chunksPot t rest

theorem nodesPot_append (t : Nat) (ns₁ ns₂ : List ChainNode) :
    nodesPot t (ns₁ ++ ns₂) = nodesPot t ns₁ + nodesPot t ns₂ := by
  induction ns₁ with
  | nil => simp [nodesPot]
  | cons nd rest ih => simp [nodesPot, ih, Nat.add_assoc]

theorem pot_chainLoss_le (t : Nat) (ns : List ChainNode) :
    KaryPotential.pot t (chainLoss ns) ≤ nodesPot t ns := by
  induction ns with
  | nil =>
    have h0 := KaryPotential.scaled t 0 0
    simp only [Nat.zero_mul] at h0
    simpa [chainLoss, nodesPot] using h0
  | cons nd rest ih =>
    simp only [chainLoss, nodesPot]
    have hsub := KaryPotential.subadd t (nodeLoss nd) (chainLoss rest)
    omega

theorem paid_eq_nodesPot (t : Nat) (ns : List ChainNode) :
    KaryPotential.paid t (chainEdges ns) = nodesPot t ns := by
  induction ns with
  | nil => rfl
  | cons nd rest ih =>
    cases rest with
    | nil => simp [chainEdges, KaryPotential.paid, nodesPot]
    | cons nd' rest' => simp [chainEdges, KaryPotential.paid, nodesPot, ih]

private theorem rises_append_ge (t : Nat) (ns₁ ns₂ : List ChainNode) (hne : ns₁ ≠ []) :
    KaryPotential.rises t (headRatio (ns₁ ++ ns₂)) (chainEdges (ns₁ ++ ns₂)) ≥
      (KaryPotential.pot t (headRatio ns₂) - KaryPotential.pot t (headRatio ns₁)) +
      KaryPotential.rises t (headRatio ns₂) (chainEdges ns₂) := by
  induction ns₁ with
  | nil => exact (hne rfl).elim
  | cons nd rest ih =>
    cases rest with
    | nil =>
      cases ns₂ with
      | nil => simp [headRatio, chainEdges, KaryPotential.rises]
      | cons m ms =>
        simp only [List.cons_append, List.nil_append, headRatio, chainEdges, KaryPotential.rises]
        exact Nat.le_refl _
    | cons nd' rest' =>
      have hrec := ih (by simp)
      simp only [List.cons_append, headRatio, chainEdges, KaryPotential.rises] at hrec ⊢
      omega

private theorem takeChunkGo_stop (k r D : Nat) (xs : List ChainNode) :
    match takeChunkGo k r D xs with
    | (_, []) => True
    | (taken, next :: _) =>
        ¬ (next.R ≤ 2 * r ∧ 8 * k * (D + chainLoss taken + nodeLoss next) ≤ r) := by
  induction xs generalizing D with
  | nil => trivial
  | cons nd rest ih =>
    unfold takeChunkGo
    by_cases hcond : nd.R ≤ 2 * r ∧ 8 * k * (D + nodeLoss nd) ≤ r
    · rw [ite_eq_left hcond]
      have hrec := ih (D + nodeLoss nd)
      cases hpr : takeChunkGo k r (D + nodeLoss nd) rest with
      | mk taken rem =>
        rw [hpr] at hrec
        cases rem with
        | nil => trivial
        | cons next rest' =>
          dsimp only at hrec ⊢
          have heq : D + chainLoss (nd :: taken) + nodeLoss next =
              D + nodeLoss nd + chainLoss taken + nodeLoss next := by
            simp [chainLoss]; omega
          rw [heq]; exact hrec
    · rw [ite_eq_right hcond]
      simpa [chainLoss] using hcond

private theorem valid_head_le_loss : ∀ (ns : List ChainNode),
    KaryPotential.valid (headRatio ns) (chainEdges ns) → headRatio ns ≤ chainLoss ns
  | [], _ => Nat.zero_le _
  | [nd], h => by
    simp only [headRatio, chainEdges, KaryPotential.valid, chainLoss] at h ⊢; omega
  | nd :: nd' :: rest, h => by
    simp only [headRatio, chainEdges, KaryPotential.valid, chainLoss] at h ⊢
    have hrec := valid_head_le_loss (nd' :: rest) h.2
    simp only [headRatio, chainLoss] at hrec
    omega

/-- Core amortized potential bound for V6 chunking (`makeChunks k nodes`):
across any valid heavy chain ending at an empty interval, the total chunk potential
is bounded by `11` times the node-loss potential (uniformly in `t`, `k ≥ 3`, and `n`)! -/
theorem chunks_potential_bound (k t : Nat) (hk : 3 ≤ k) (nodes : List ChainNode)
    (hpos : ∀ nd ∈ nodes, 0 < nodeLoss nd)
    (hval : KaryPotential.valid (headRatio nodes) (chainEdges nodes)) :
    chunksPot t (makeChunks k nodes) ≤
      6 * nodesPot t nodes + 5 * KaryPotential.rises t (headRatio nodes) (chainEdges nodes) := by
  -- Prove the sharper invariant carrying the optional `+ 3 * pot t (nodeLoss head)` credit
  -- paid by a preceding size-stopped chunk on its boundary node.
  have aux : ∀ (n : Nat) (xs : List ChainNode), xs.length = n →
      (∀ nd ∈ xs, 0 < nodeLoss nd) →
      KaryPotential.valid (headRatio xs) (chainEdges xs) →
      chunksPot t (makeChunks k xs) ≤
        6 * nodesPot t xs + 5 * KaryPotential.rises t (headRatio xs) (chainEdges xs) -
        (match xs with | [] => 0 | nd :: _ => 3 * KaryPotential.pot t (nodeLoss nd)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs hlen hpos' hval'
      cases xs with
      | nil => simp [makeChunks, chunksPot, nodesPot]
      | cons nd rest =>
        rw [makeChunks]
        have hspec := takeChunkGo_spec k nd.R 0 (nd :: rest)
        have hstop := takeChunkGo_stop k nd.R 0 (nd :: rest)
        generalize hpr : takeChunkGo k nd.R 0 (nd :: rest) = pr
        rw [hpr] at hspec hstop
        obtain ⟨taken, rem⟩ := pr
        dsimp only at hspec hstop ⊢
        cases taken with
        | nil =>
          -- Case 1: Single-node chunk `[nd]` because `8*k*(nodeLoss nd) > nd.R`
          have hfail : ¬ (nd.R ≤ 2 * nd.R ∧ 8 * k * (0 + 0 + nodeLoss nd) ≤ nd.R) := by
            cases rem with
            | nil =>
              have := hspec.1; simp at this
            | cons z zs =>
              have hflat := hspec.1
              simp only [List.nil_append] at hflat
              injection hflat with hz _
              subst hz
              simpa [chainLoss] using hstop
          have hbig : nd.R < 8 * k * nodeLoss nd := by
            simp only [Nat.zero_add] at hfail; omega
          have hwt : (mkChunk k [nd]).weight = nodeLoss nd := by
            unfold mkChunk
            simp only [chainPeak, chainLoss, Nat.add_zero, Nat.max_zero]
            have hdiv : (nd.R + 8 * k - 1) / (8 * k) ≤ nodeLoss nd := by
              rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 8 * k)]
              omega
            omega
          have hval_rest : KaryPotential.valid (headRatio rest) (chainEdges rest) := by
            cases rest with
            | nil => rfl
            | cons nd' rest' => exact hval'.2
          have hrec := ih rest.length (by simp at hlen; omega) rest rfl
            (fun x hx => hpos' x (List.mem_cons_of_mem _ hx)) hval_rest
          have hpot_nd : KaryPotential.pot t (mkChunk k [nd]).weight = KaryPotential.pot t (nodeLoss nd) := by
            rw [hwt]
          simp only [chunksPot, hpot_nd, nodesPot]
          cases rest with
          | nil =>
            simp only [makeChunks, chunksPot, nodesPot, Nat.add_zero] at hrec ⊢
            omega
          | cons nd' rest' =>
            simp only [headRatio, chainEdges, KaryPotential.rises] at hrec ⊢
            simp only [nodesPot] at hrec ⊢
            omega
        | cons y ys =>
          -- Multi-node (or absorbed) chunk `g = y :: ys`, with `y = nd` and `g ++ rem = nd :: rest`
          have hflat : (y :: ys) ++ rem = nd :: rest := hspec.1
          have hy_eq : y = nd := by injection hflat
          have ⟨hP_le, h8k⟩ := hspec.2 (by simp)
          rw [Nat.zero_add] at h8k
          have hrem_lt : rem.length < n := by
            have h1 := congrArg List.length hflat; simp at h1 hlen; omega
          have hval_rem : KaryPotential.valid (headRatio rem) (chainEdges rem) := by
            have aux_drop : ∀ (l₁ l₂ : List ChainNode),
                KaryPotential.valid (headRatio (l₁ ++ l₂)) (chainEdges (l₁ ++ l₂)) →
                KaryPotential.valid (headRatio l₂) (chainEdges l₂) := by
              intro l₁ l₂
              induction l₁ with
              | nil => exact id
              | cons a as iha =>
                intro hv
                apply iha
                cases as with
                | nil =>
                  cases l₂ with
                  | nil => rfl
                  | cons b bs => exact hv.2
                | cons a' as' => exact hv.2
            exact aux_drop (y :: ys) rem (by rw [hflat]; exact hval')
          have hrec := ih rem.length hrem_lt rem rfl
            (fun x hx => hpos' x (by rw [← hflat]; exact List.mem_append_right _ hx)) hval_rem
          have hpos_g : 0 < chainLoss (y :: ys) := by
            have := hpos' y (by rw [← hflat]; simp)
            simp [chainLoss]; omega
          have hrises := rises_append_ge t (y :: ys) rem (by simp)
          rw [hflat] at hrises
          have hhead_g : headRatio (y :: ys) = nd.R := by simp [headRatio, hy_eq]
          rw [hhead_g] at hrises
          have hnodes_split : nodesPot t (nd :: rest) = nodesPot t (y :: ys) + nodesPot t rem := by
            rw [← hflat, nodesPot_append]
          have hpotD := pot_chainLoss_le t (y :: ys)
          have hfirst_le : KaryPotential.pot t (nodeLoss nd) ≤ nodesPot t (y :: ys) := by
            rw [hy_eq]; simp [nodesPot]
          cases rem with
          | nil =>
            -- Impossible! `rem = []` implies `nd.R ≤ chainLoss (y :: ys)`, contradicting `8*k*D ≤ nd.R`!
            rw [List.append_nil] at hflat
            have hle := valid_head_le_loss (nd :: rest) hval'
            rw [← hflat] at hle
            rw [hy_eq] at hle h8k hpos_g
            simp only [headRatio] at hle
            have := Nat.mul_le_mul_right (chainLoss (nd :: ys)) (show 2 ≤ 8 * k by omega)
            omega
          | cons z zs =>
            -- Either Ratio-Doubling Stop (`z.R > 2 * nd.R`) or Size Stop (`8*k*(D + d_z) > nd.R`)!
            have hpot_z_in_rem : KaryPotential.pot t (nodeLoss z) ≤ nodesPot t (z :: zs) := by
              simp [nodesPot]
            by_cases hdoub : 2 * nd.R < z.R
            · -- Case 2b: Ratio doubling! `g.weight ≤ nd.R`, charged to `5 * (pot t z.R - pot t nd.R)`!
              have hR_ge_8k : 8 * k ≤ nd.R := by
                have := Nat.mul_le_mul_left (8 * k) hpos_g; omega
              have hwt_le_R : (mkChunk k (y :: ys)).weight ≤ nd.R := by
                unfold mkChunk
                dsimp only
                have h1 : chainLoss (y :: ys) ≤ nd.R := by
                  have := Nat.le_mul_of_pos_left (chainLoss (y :: ys)) (show 0 < 8 * k by omega)
                  omega
                have h2 : (chainPeak (y :: ys) + 8 * k - 1) / (8 * k) ≤ nd.R := by
                  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 8 * k)]
                  have := Nat.mul_le_mul_right nd.R (show 2 ≤ 8 * k by omega)
                  omega
                omega
              have hcharge := KaryPotential.charge_rise t nd.R z.R (by omega)
              have hmono := KaryPotential.mono t _ _ hwt_le_R
              simp only [chunksPot, headRatio] at hrec hrises ⊢
              rw [hnodes_split]
              omega
            · -- Case 2a: Size stop! `8*k*(D + d_z) > nd.R`, so `g.weight ≤ 3 * (D + d_z)`!
              have hsz_stop : nd.R < 8 * k * (chainLoss (y :: ys) + nodeLoss z) := by
                simp only [Nat.zero_add] at hstop; omega
              have hwt_le : (mkChunk k (y :: ys)).weight ≤ 3 * (chainLoss (y :: ys) + nodeLoss z) := by
                unfold mkChunk
                dsimp only
                have hdiv : (chainPeak (y :: ys) + 8 * k - 1) / (8 * k) ≤
                    3 * (chainLoss (y :: ys) + nodeLoss z) := by
                  rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < 8 * k)]
                  have h1 : 1 ≤ chainLoss (y :: ys) + nodeLoss z := by omega
                  have h2 := Nat.mul_le_mul_left (8 * k) h1
                  have h3 : 8 * k * (3 * (chainLoss (y :: ys) + nodeLoss z)) =
                      3 * (8 * k * (chainLoss (y :: ys) + nodeLoss z)) := by ac_rfl
                  omega
                omega
              have hpot_wt : KaryPotential.pot t (mkChunk k (y :: ys)).weight ≤
                  3 * nodesPot t (y :: ys) + 3 * KaryPotential.pot t (nodeLoss z) := by
                have h1 := KaryPotential.mono t _ _ hwt_le
                have h2 := KaryPotential.scaled t (chainLoss (y :: ys) + nodeLoss z) 3
                have h3 := KaryPotential.subadd t (chainLoss (y :: ys)) (nodeLoss z)
                omega
              simp only [chunksPot, headRatio] at hrec hrises ⊢
              rw [hnodes_split]
              omega
  have h := aux nodes.length nodes rfl hpos hval
  omega

/-- Combined with `KaryPotential.telescoping`, total chunk potential is `≤ 11 * nodesPot t nodes`! -/
theorem chunks_potential_total (k t : Nat) (hk : 3 ≤ k) (nodes : List ChainNode)
    (hpos : ∀ nd ∈ nodes, 0 < nodeLoss nd)
    (hval : KaryPotential.valid (headRatio nodes) (chainEdges nodes)) :
    chunksPot t (makeChunks k nodes) ≤ 11 * nodesPot t nodes := by
  have h1 := chunks_potential_bound k t hk nodes hpos hval
  have h2 := KaryPotential.telescoping t (chainEdges nodes) (headRatio nodes) hval
  rw [paid_eq_nodesPot] at h2
  omega

/-- Corollary (`t = 0`): total chunk weight on any valid chain is linear (`≤ 11 * chainLoss nodes`). -/
theorem chunks_weight_linear (k : Nat) (hk : 3 ≤ k) (nodes : List ChainNode)
    (hpos : ∀ nd ∈ nodes, 0 < nodeLoss nd)
    (hval : KaryPotential.valid (headRatio nodes) (chainEdges nodes)) :
    listWeight (fun g : Chunk => g.weight) (makeChunks k nodes) ≤ 11 * chainLoss nodes := by
  have h0 := chunks_potential_total k 0 hk nodes hpos hval
  have hL : chunksPot 0 (makeChunks k nodes) =
      listWeight (fun g : Chunk => g.weight) (makeChunks k nodes) := by
    induction makeChunks k nodes with
    | nil => rfl
    | cons g gs ih => simp [chunksPot, listWeight, KaryPotential.pot, ih]
  have hR : nodesPot 0 nodes = chainLoss nodes := by
    clear h0 hpos hval hL
    induction nodes with
    | nil => rfl
    | cons nd rest ih => simp [nodesPot, chainLoss, KaryPotential.pot, ih]
  rw [hL, hR] at h0
  exact h0

/-! ### 3. Weighted 3-way split recursion work bound (`split3_work_bound`) -/

private theorem split3Go_weights {α : Type} (wt : α → Nat) (target acc : Nat)
    (revLeft : List α) (x : α) (xs : List α)
    (hacc : acc = listWeight wt revLeft) (hle : acc ≤ target)
    (htot : target = (acc + wt x + listWeight wt xs - 1) / 2) :
    let (L, mid, R) := split3Go wt target acc revLeft x xs
    2 * listWeight wt L ≤ acc + wt x + listWeight wt xs ∧
    2 * listWeight wt R ≤ acc + wt x + listWeight wt xs ∧
    listWeight wt L + wt mid + listWeight wt R = acc + wt x + listWeight wt xs := by
  have hrev : ∀ l : List α, listWeight wt l.reverse = listWeight wt l := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      have happ : ∀ u v : List α, listWeight wt (u ++ v) = listWeight wt u + listWeight wt v := by
        intro u v
        induction u with
        | nil => simp [listWeight]
        | cons b bs ihu => simp [listWeight, ihu, Nat.add_assoc]
      simp [List.reverse_cons, happ, listWeight, ih, Nat.add_comm]
  induction xs generalizing acc revLeft x with
  | nil =>
    simp only [split3Go, listWeight, hrev, Nat.add_zero] at hacc hle htot ⊢
    rw [← hacc]
    omega
  | cons y ys ih =>
    unfold split3Go
    by_cases h : target < acc + wt x
    · rw [ite_eq_left h]
      simp only [hrev, listWeight] at hacc hle htot ⊢
      rw [← hacc]
      omega
    · rw [ite_eq_right h]
      have hacc' : acc + wt x = listWeight wt (x :: revLeft) := by simp [listWeight, hacc]; omega
      have htot' : target = (acc + wt x + wt y + listWeight wt ys - 1) / 2 := by
        rw [htot]; simp [listWeight, Nat.add_assoc]
      have hrec := ih (acc + wt x) (x :: revLeft) y hacc' (by omega) htot'
      dsimp only at hrec ⊢
      simp only [listWeight]
      omega

theorem split3By_weights {α : Type} (wt : α → Nat) (x : α) (xs : List α) :
    let (L, mid, R) := split3By wt x xs
    2 * listWeight wt L ≤ listWeight wt (x :: xs) ∧
    2 * listWeight wt R ≤ listWeight wt (x :: xs) ∧
    listWeight wt L + wt mid + listWeight wt R = listWeight wt (x :: xs) := by
  have h := split3Go_weights wt ((wt x + listWeight wt xs - 1) / 2) 0 [] x xs rfl (Nat.zero_le _) (by simp)
  simpa [split3By, listWeight] using h

/-- Recursive work of `split3By`, charging `listWeight wt xs` at every recursive node. -/
def split3Work {α : Type} (wt : α → Nat) : List α → Nat
  | [] => 0
  | [x] => wt x
  | x :: y :: rest =>
      let sp := split3By wt x (y :: rest)
      have hspec := split3By_spec wt x (y :: rest)
      have _ : sp.1.length < (x :: y :: rest).length := hspec.2.1
      have _ : sp.2.2.length < (x :: y :: rest).length := hspec.2.2
      listWeight wt (x :: y :: rest) + split3Work wt sp.1 + split3Work wt sp.2.2
termination_by xs => xs.length

def listPot {α : Type} (wt : α → Nat) (t : Nat) : List α → Nat
  | [] => 0
  | x :: xs => KaryPotential.pot t (wt x) + listPot wt t xs

theorem listPot_append {α : Type} (wt : α → Nat) (t : Nat) (xs ys : List α) :
    listPot wt t (xs ++ ys) = listPot wt t xs + listPot wt t ys := by
  induction xs with
  | nil => simp [listPot]
  | cons x xs ih => simp [listPot, ih, Nat.add_assoc]

private theorem listPot_succ_ge {α : Type} (wt : α → Nat) (t : Nat) (xs : List α)
    (hle : listWeight wt xs ≤ 2 ^ t) :
    listPot wt (t + 1) xs = listPot wt t xs + listWeight wt xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listWeight] at hle
    have hrec := ih (by omega)
    simp only [listPot, listWeight, KaryPotential.pot]
    have hmin : min (wt x) (2 ^ t) = wt x := Nat.min_eq_left (by omega)
    rw [hmin, hrec]; omega

/-- Weighted 3-way split work theorem: if every item has positive weight and total weight
is `≤ 2^t`, then `split3Work wt xs ≤ 2 * ∑_{x ∈ xs} pot t (wt x)`! -/
theorem split3_work_bound {α : Type} (wt : α → Nat) :
    ∀ (t : Nat) (xs : List α), (∀ x ∈ xs, 0 < wt x) → listWeight wt xs ≤ 2 ^ t →
      split3Work wt xs ≤ 2 * listPot wt t xs
  | 0, xs, hpos, hle => by
    cases xs with
    | nil => simp [split3Work, listPot]
    | cons x rest =>
      cases rest with
      | nil =>
        simp [split3Work, listPot, KaryPotential.pot]; omega
      | cons y ys =>
        have hx := hpos x (by simp)
        have hy := hpos y (by simp)
        simp only [listWeight, Nat.pow_zero] at hle
        omega
  | t + 1, xs, hpos, hle => by
    cases xs with
    | nil => simp [split3Work, listPot]
    | cons x rest =>
      cases rest with
      | nil =>
        simp only [split3Work, listPot, Nat.add_zero]
        have hmono : ∀ s a, a ≤ KaryPotential.pot s a := fun s a => by
          induction s with
          | zero => simp [KaryPotential.pot]
          | succ s' ih => rw [KaryPotential.pot]; exact Nat.le_trans ih (Nat.le_add_right _ _)
        have := hmono (t + 1) (wt x)
        omega
      | cons y ys =>
        rw [split3Work]
        dsimp only
        have hspec := split3By_spec wt x (y :: ys)
        have hwts := split3By_weights wt x (y :: ys)
        generalize hsp : split3By wt x (y :: ys) = sp
        rw [hsp] at hspec hwts
        obtain ⟨L, mid, R⟩ := sp
        dsimp only at hspec hwts ⊢
        have hEq : L ++ [mid] ++ R = x :: y :: ys := hspec.1
        have hL_le : listWeight wt L ≤ 2 ^ t := by rw [Nat.pow_succ] at hle; omega
        have hR_le : listWeight wt R ≤ 2 ^ t := by rw [Nat.pow_succ] at hle; omega
        have hmid_le : wt mid ≤ 2 ^ (t + 1) := by omega
        have hWL := split3_work_bound wt t L
          (fun a ha => hpos a (by rw [← hEq]; simp [ha])) hL_le
        have hWR := split3_work_bound wt t R
          (fun a ha => hpos a (by rw [← hEq]; simp [ha])) hR_le
        have hPotEq : listPot wt (t + 1) (x :: y :: ys) =
            listPot wt (t + 1) L + KaryPotential.pot (t + 1) (wt mid) + listPot wt (t + 1) R := by
          rw [← hEq, listPot_append, listPot_append]; simp [listPot]
        have hPotL := listPot_succ_ge wt t L hL_le
        have hPotR := listPot_succ_ge wt t R hR_le
        have hMidPot : wt mid ≤ 2 * KaryPotential.pot (t + 1) (wt mid) := by
          rw [KaryPotential.pot]
          rw [Nat.pow_succ] at hmid_le
          omega
        rw [hPotEq, hPotL, hPotR, ← hwts.2.2]
        omega

/-! ### 4. Exact Zero-Mathlib Global `O(n log n)` HLD Telescoping and `O(n)` Live Space -/

/-- Ceiling base-2 logarithm on `Nat`: `n ≤ 2 ^ ceilLog2 n`, and `2 ^ (ceilLog2 n - 1) < n` for `n ≥ 2`. -/
def ceilLog2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + ceilLog2 ((n + 3) / 2)

theorem le_pow_ceilLog2 : ∀ n, n ≤ 2 ^ ceilLog2 n
  | 0 => by simp [ceilLog2]
  | 1 => by simp [ceilLog2]
  | n + 2 => by
    rw [ceilLog2, Nat.add_comm 1, Nat.pow_succ]
    have ih := le_pow_ceilLog2 ((n + 3) / 2)
    omega

theorem pow_pred_ceilLog2_lt : ∀ n, 2 ≤ n → 2 ^ (ceilLog2 n - 1) < n
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by rw [ceilLog2]; simp [ceilLog2]
  | n + 3, _ => by
    rw [ceilLog2]
    have hge : 2 ≤ (n + 4) / 2 := by omega
    have ih := pow_pred_ceilLog2_lt ((n + 4) / 2) hge
    have hpos : 1 ≤ ceilLog2 ((n + 4) / 2) := by
      cases hEq : ceilLog2 ((n + 4) / 2) with
      | zero =>
        have hle := le_pow_ceilLog2 ((n + 4) / 2)
        rw [hEq] at hle; omega
      | succ _ => omega
    have hsub : 1 + ceilLog2 ((n + 4) / 2) - 1 = (ceilLog2 ((n + 4) / 2) - 1) + 1 := by omega
    rw [hsub, Nat.pow_succ]
    omega

theorem ceilLog2_mono : ∀ {a b : Nat}, a ≤ b → ceilLog2 a ≤ ceilLog2 b := by
  intro a b hab
  by_cases ha : a ≤ 1
  · cases a with
    | zero => simp [ceilLog2]
    | succ a' =>
      cases a' with
      | zero => simp [ceilLog2]
      | succ _ => omega
  · by_cases hgt : ceilLog2 b < ceilLog2 a
    · have h1 := pow_pred_ceilLog2_lt a (by omega)
      have h2 := le_pow_ceilLog2 b
      have h3 : 2 ^ ceilLog2 b ≤ 2 ^ (ceilLog2 a - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · omega

theorem ceilLog2_half_lt {a b : Nat} (hb : 2 ≤ b) (h : 2 * a ≤ b) :
    ceilLog2 a + 1 ≤ ceilLog2 b := by
  by_cases ha : a ≤ 1
  · have hpos : 1 ≤ ceilLog2 b := by
      cases hEq : ceilLog2 b with
      | zero => have := le_pow_ceilLog2 b; rw [hEq] at this; omega
      | succ _ => omega
    cases a with
    | zero => simp [ceilLog2]; omega
    | succ a' =>
      cases a' with
      | zero => simp [ceilLog2]; omega
      | succ _ => omega
  · by_cases hgt : ceilLog2 b < ceilLog2 a + 1
    · have h1 := pow_pred_ceilLog2_lt a (by omega)
      have h2 := le_pow_ceilLog2 b
      have h3 : 2 ^ ceilLog2 b ≤ 2 ^ ceilLog2 a := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 : 2 * 2 ^ (ceilLog2 a - 1) = 2 ^ ceilLog2 a := by
        have hp : 1 ≤ ceilLog2 a := by
          cases hEq : ceilLog2 a with
          | zero => have := le_pow_ceilLog2 a; rw [hEq] at this; omega
          | succ _ => omega
        rw [← Nat.pow_succ', show (ceilLog2 a - 1).succ = ceilLog2 a by omega]
      omega
    · omega

/-- Exact integer dual of `KaryPotential.pot`: `phiAux t x = ∑_{j < t} (x - 2^j)`. -/
def phiAux : Nat → Nat → Nat
  | 0, _ => 0
  | t + 1, x => phiAux t x + (x - 2 ^ t)

/-- Exact zero-Mathlib substitute for `x log₂ x`: `phi x = ∑_{2^j < x} (x - 2^j)`. -/
def phi (x : Nat) : Nat := phiAux (ceilLog2 x) x

theorem pot_add_phiAux (t x : Nat) :
    KaryPotential.pot t x + phiAux t x = (t + 1) * x := by
  induction t with
  | zero => simp [KaryPotential.pot, phiAux]
  | succ t ih =>
    rw [KaryPotential.pot, phiAux, Nat.succ_mul]
    omega

theorem phiAux_eq_of_le_pow {t x : Nat} (h : x ≤ 2 ^ t) :
    ∀ k, phiAux (t + k) x = phiAux t x
  | 0 => rfl
  | k + 1 => by
    rw [show t + (k + 1) = (t + k) + 1 by omega, phiAux]
    have hpow : 2 ^ t ≤ 2 ^ (t + k) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [show x - 2 ^ (t + k) = 0 by omega, Nat.add_zero]
    exact phiAux_eq_of_le_pow h k

theorem phiAux_eq_phi {t x : Nat} (h : x ≤ 2 ^ t) : phiAux t x = phi x := by
  unfold phi
  by_cases hcmp : ceilLog2 x ≤ t
  · obtain ⟨k, hk⟩ : ∃ k, t = ceilLog2 x + k := ⟨t - ceilLog2 x, by omega⟩
    rw [hk]
    exact phiAux_eq_of_le_pow (le_pow_ceilLog2 x) k
  · obtain ⟨k, hk⟩ : ∃ k, ceilLog2 x = t + k := ⟨ceilLog2 x - t, by omega⟩
    rw [hk]
    exact (phiAux_eq_of_le_pow h k).symm

theorem pot_add_phi {t x : Nat} (h : x ≤ 2 ^ t) :
    KaryPotential.pot t x + phi x = (t + 1) * x := by
  rw [← phiAux_eq_phi h, pot_add_phiAux]

theorem phi_mono {x y : Nat} (h : x ≤ y) : phi x ≤ phi y := by
  let t := ceilLog2 y
  have hx : x ≤ 2 ^ t := Nat.le_trans h (le_pow_ceilLog2 y)
  have hy : y ≤ 2 ^ t := le_pow_ceilLog2 y
  rw [← phiAux_eq_phi hx, ← phiAux_eq_phi hy]
  clear hx hy
  induction t with
  | zero => simp [phiAux]
  | succ s ih => simp only [phiAux]; omega

theorem mul_ceilLog2_le_phi (x : Nat) :
    (ceilLog2 x + 1) * x ≤ phi x + 3 * x := by
  have heq := pot_add_phi (le_pow_ceilLog2 x)
  have hup := KaryPotential.upper (ceilLog2 x) x
  by_cases hx : x ≤ 1
  · cases x with
    | zero => simp [ceilLog2, phi, phiAux]
    | succ x' =>
      cases x' with
      | zero => simp [ceilLog2, phi, phiAux]
      | succ _ => omega
  · have hlt := pow_pred_ceilLog2_lt x (by omega)
    have hpos : 1 ≤ ceilLog2 x := by
      cases hEq : ceilLog2 x with
      | zero => have := le_pow_ceilLog2 x; rw [hEq] at this; omega
      | succ _ => omega
    have hpow : 2 ^ ceilLog2 x = 2 * 2 ^ (ceilLog2 x - 1) := by
      rw [← Nat.pow_succ', show (ceilLog2 x - 1).succ = ceilLog2 x by omega]
    omega

theorem phi_le_mul_ceilLog2 (x : Nat) : phi x ≤ ceilLog2 x * x := by
  have heq := pot_add_phi (le_pow_ceilLog2 x)
  have hmono : ∀ s a, a ≤ KaryPotential.pot s a := fun s a => by
    induction s with
    | zero => simp [KaryPotential.pot]
    | succ s' ih => rw [KaryPotential.pot]; exact Nat.le_trans ih (Nat.le_add_right _ _)
  have hge := hmono (ceilLog2 x) x
  rw [Nat.add_mul, Nat.one_mul] at heq
  omega

/-- Abstract binary Cartesian tree, modeling arbitrary HLD decompositions of size `n`. -/
inductive BinTree where
  | leaf : BinTree
  | node : BinTree → BinTree → BinTree

def BinTree.size : BinTree → Nat
  | .leaf => 0
  | .node l r => l.size + r.size + 1

/-- Extract the list of light subtrees along the heavy path starting at the root of `T`. -/
def BinTree.heavyLightList : BinTree → List BinTree
  | .leaf => []
  | .node l r =>
      if r.size ≤ l.size then r :: l.heavyLightList
      else l :: r.heavyLightList

theorem BinTree.heavyLightList_sum_size (T : BinTree) :
    (T.heavyLightList.map (fun s => s.size + 1)).sum = T.size := by
  induction T with
  | leaf => rfl
  | node l r ihl ihr =>
    unfold heavyLightList
    split
    · simp only [List.map_cons, List.sum_cons, ihl, size]; omega
    · simp only [List.map_cons, List.sum_cons, ihr, size]; omega

theorem BinTree.heavyLightList_size_half (T : BinTree) :
    ∀ s ∈ T.heavyLightList, 2 * s.size ≤ T.size := by
  induction T with
  | leaf => intro s hs; cases hs
  | node l r ihl ihr =>
    unfold heavyLightList
    split
    · intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · simp only [size]; omega
      · have := ihl s hs; simp only [size]; omega
    · intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hs
      · simp only [size]; omega
      · have := ihr s hs; simp only [size]; omega

theorem BinTree.heavyLightList_size_lt (T : BinTree) :
    ∀ s ∈ T.heavyLightList, s.size < T.size := by
  intro s hs
  have hhalf := T.heavyLightList_size_half s hs
  cases T with
  | leaf => cases hs
  | node l r => simp only [size] at hhalf ⊢; omega

/-- Sum of `N_C` (head subtree size) across all heavy chains in `T`. -/
def BinTree.hldChainSizes (T : BinTree) : Nat :=
  match T with
  | .leaf => 0
  | .node l r =>
      let lights := (BinTree.node l r).heavyLightList
      (BinTree.node l r).size +
        (lights.attach.map fun ⟨s, hs⟩ =>
          have _ : s.size < (BinTree.node l r).size := (BinTree.node l r).heavyLightList_size_lt s hs
          s.hldChainSizes).sum
termination_by T.size

/-- Total HLD potential `∑_C ∑_{i ∈ C} pot (ceilLog2 N_C) (s_i + 1)` across all heavy chains in `T`. -/
def BinTree.totalHldPot (T : BinTree) : Nat :=
  match T with
  | .leaf => 0
  | .node l r =>
      let lights := (BinTree.node l r).heavyLightList
      let t := ceilLog2 (BinTree.node l r).size
      (lights.map fun s => KaryPotential.pot t (s.size + 1)).sum +
        (lights.attach.map fun ⟨s, hs⟩ =>
          have _ : s.size < (BinTree.node l r).size := (BinTree.node l r).heavyLightList_size_lt s hs
          s.totalHldPot).sum
termination_by T.size

private theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem list_sum_map_mul_const {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

private theorem attach_map_sum {α : Type} (l : List α) (f : α → Nat) :
    (l.attach.map fun ⟨x, _⟩ => f x).sum = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
    exact congrArg (f x + ·) ih

/-- Sum of heavy-chain head sizes is `≤ n * (ceilLog2 n + 1)`. -/
theorem BinTree.hldChainSizes_bound (T : BinTree) :
    T.hldChainSizes ≤ T.size * (ceilLog2 T.size + 1) := by
  induction hn : T.size using Nat.strongRecOn generalizing T with
  | ind n ih =>
    cases T with
    | leaf => simp [hldChainSizes]
    | node l r =>
      rw [hldChainSizes]
      dsimp only
      rw [attach_map_sum]
      let T' := BinTree.node l r
      have hsum : (T'.heavyLightList.map BinTree.hldChainSizes).sum ≤
          (T'.heavyLightList.map fun s => s.size * ceilLog2 T'.size).sum := by
        apply list_sum_map_le
        intro s hs
        have hlt := T'.heavyLightList_size_lt s hs
        have hrec := ih s.size (by rw [← hn]; exact hlt) s rfl
        have hhalf := T'.heavyLightList_size_half s hs
        by_cases hsz : s.size = 0
        · rw [hsz] at hrec ⊢; simpa using hrec
        · have hge2 : 2 ≤ T'.size := by omega
          have hlog := ceilLog2_half_lt hge2 hhalf
          have hmul := Nat.mul_le_mul_left s.size hlog
          exact Nat.le_trans hrec hmul
      have hmul_sum : (T'.heavyLightList.map fun s => s.size * ceilLog2 T'.size).sum =
          ceilLog2 T'.size * (T'.heavyLightList.map (·.size)).sum := by
        have hcomm : (T'.heavyLightList.map fun s => s.size * ceilLog2 T'.size) =
            (T'.heavyLightList.map fun s => ceilLog2 T'.size * s.size) := by
          congr 1; funext s; exact Nat.mul_comm _ _
        rw [hcomm, list_sum_map_mul_const]
      have hsz_le : (T'.heavyLightList.map (·.size)).sum ≤ T'.size := by
        have h1 := T'.heavyLightList_sum_size
        have h2 : (T'.heavyLightList.map (·.size)).sum ≤
            (T'.heavyLightList.map fun s => s.size + 1).sum :=
          list_sum_map_le _ _ _ (fun _ _ => by omega)
        omega
      have hbound := Nat.mul_le_mul_left (ceilLog2 T'.size) hsz_le
      rw [hmul_sum] at hsum
      rw [← hn, Nat.mul_add, Nat.mul_one, Nat.mul_comm (BinTree.node l r).size (ceilLog2 (BinTree.node l r).size)]
      dsimp only [T'] at hsum hbound
      omega

/-- Exact heavy-light potential telescoping identity:
`totalHldPot T ≤ phi T.size + 3 * T.hldChainSizes`! -/
theorem BinTree.totalHldPot_telescoping (T : BinTree) :
    T.totalHldPot ≤ phi T.size + 3 * T.hldChainSizes := by
  induction hn : T.size using Nat.strongRecOn generalizing T with
  | ind n ih =>
    cases T with
    | leaf => simp [totalHldPot, hldChainSizes, phi]
    | node l r =>
      rw [totalHldPot, hldChainSizes]
      dsimp only
      rw [attach_map_sum, attach_map_sum]
      let T' := BinTree.node l r
      let t := ceilLog2 T'.size
      have hrecSum : (T'.heavyLightList.map BinTree.totalHldPot).sum ≤
          (T'.heavyLightList.map fun s => phi s.size).sum +
          3 * (T'.heavyLightList.map BinTree.hldChainSizes).sum := by
        rw [← list_sum_map_mul_const, ← list_sum_map_add]
        apply list_sum_map_le
        intro s hs
        exact ih s.size (by rw [← hn]; exact T'.heavyLightList_size_lt s hs) s rfl
      have hchain : (T'.heavyLightList.map fun s => KaryPotential.pot t (s.size + 1)).sum +
          (T'.heavyLightList.map fun s => phi s.size).sum ≤ phi T'.size + 3 * T'.size := by
        have hphi_mono : (T'.heavyLightList.map fun s => phi s.size).sum ≤
            (T'.heavyLightList.map fun s => phi (s.size + 1)).sum :=
          list_sum_map_le _ _ _ (fun s _ => phi_mono (by omega))
        have hsum_eq : (T'.heavyLightList.map fun s => KaryPotential.pot t (s.size + 1)).sum +
            (T'.heavyLightList.map fun s => phi (s.size + 1)).sum = (t + 1) * T'.size := by
          rw [← list_sum_map_add]
          have hpoint : (T'.heavyLightList.map fun s => KaryPotential.pot t (s.size + 1) + phi (s.size + 1)) =
              (T'.heavyLightList.map fun s => (t + 1) * (s.size + 1)) := by
            apply List.map_congr_left
            intro s hs
            have hlt := T'.heavyLightList_size_lt s hs
            exact pot_add_phi (Nat.le_trans (by omega : s.size + 1 ≤ T'.size) (le_pow_ceilLog2 T'.size))
          rw [hpoint, list_sum_map_mul_const, T'.heavyLightList_sum_size]
        have hlog := mul_ceilLog2_le_phi T'.size
        dsimp only [t] at hsum_eq ⊢
        omega
      rw [← hn]
      dsimp only [T', t] at hrecSum hchain
      omega

/-- Global `O(n log n)` HLD potential theorem: for ANY binary tree `T` of size `n`,
`T.totalHldPot ≤ 4 * n * (ceilLog2 n + 1)`. -/
theorem global_hld_work_bound (T : BinTree) :
    T.totalHldPot ≤ 4 * T.size * (ceilLog2 T.size + 1) := by
  have h1 := T.totalHldPot_telescoping
  have h2 := T.hldChainSizes_bound
  have h3 := phi_le_mul_ceilLog2 T.size
  have h4 : ceilLog2 T.size * T.size ≤ T.size * (ceilLog2 T.size + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (ceilLog2 T.size) T.size]; omega
  rw [Nat.mul_assoc]
  omega

/-- Unshifted potential sum corollary: `2 * totalHldPot T + 22 * totalHldPot T ≤ 96 * n * (ceilLog2 n + 1)`.
For the full `evalV6` bound including the explicit `t → t + 4` shift (`+ 88 * hldChainSizes`)
and Section 6.2 prefix budget, see `v6_total_work_nlogn` below. -/
theorem global_v6_split3_work_bound (T : BinTree) :
    2 * T.totalHldPot + 22 * T.totalHldPot ≤ 96 * T.size * (ceilLog2 T.size + 1) := by
  have h := global_hld_work_bound T
  rw [Nat.mul_assoc 4] at h
  rw [Nat.mul_assoc 96]
  omega

/-- Peak live light-subtree table space along any recursion path of `evalV6` is linear (`≤ 2 * n`).
When evaluating a chain of size `N`, each light subtree `s` has size `s ≤ N / 2` and its table
is discarded upon chain completion; thus peak active space satisfies `S(N) ≤ N + max_{s ≤ N/2} S(s) ≤ 2*N`. -/
def BinTree.liveSpace (T : BinTree) : Nat :=
  match T with
  | .leaf => 0
  | .node l r =>
      let lights := (BinTree.node l r).heavyLightList
      (BinTree.node l r).size +
        (lights.attach.map fun ⟨s, hs⟩ =>
          have _ : s.size < (BinTree.node l r).size := (BinTree.node l r).heavyLightList_size_lt s hs
          s.liveSpace).foldl max 0
termination_by T.size

private theorem foldl_max_le (l : List Nat) (init bound : Nat)
    (hinit : init ≤ bound) (hl : ∀ x ∈ l, x ≤ bound) :
    l.foldl max init ≤ bound := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    apply ih
    · have hx := hl x (by simp); omega
    · intro y hy; exact hl y (List.mem_cons_of_mem _ hy)

theorem live_space_linear (T : BinTree) : T.liveSpace ≤ 2 * T.size := by
  induction hn : T.size using Nat.strongRecOn generalizing T with
  | ind n ih =>
    cases T with
    | leaf => simp [BinTree.liveSpace]
    | node l r =>
      rw [BinTree.liveSpace]
      dsimp only
      let T' := BinTree.node l r
      have hmax : (T'.heavyLightList.attach.map fun ⟨s, _⟩ => s.liveSpace).foldl max 0 ≤ T'.size := by
        apply foldl_max_le _ 0 T'.size (Nat.zero_le _)
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨⟨s, hs⟩, _, rfl⟩ := hx
        have hlt := T'.heavyLightList_size_lt s hs
        have hrec := ih s.size (by rw [← hn]; exact hlt) s rfl
        have hhalf := T'.heavyLightList_size_half s hs
        dsimp only
        omega
      rw [← hn]
      dsimp only [T'] at hmax
      omega

/-! ### 5. Explicit `t → t + 4` shift, Section 6.2 prefix budget, and end-to-end `evalV6` bounds -/

/-- Shifting the potential threshold `t` up by `s` adds at most `s * x`. -/
theorem pot_add_shift (t s x : Nat) :
    KaryPotential.pot (t + s) x ≤ KaryPotential.pot t x + s * x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show t + (s + 1) = (t + s) + 1 by omega, KaryPotential.pot, Nat.succ_mul]
    have hmin : min x (2 ^ (t + s)) ≤ x := Nat.min_le_left _ _
    omega

theorem nodesPot_add_shift (t s : Nat) (ns : List ChainNode) :
    nodesPot (t + s) ns ≤ nodesPot t ns + s * chainLoss ns := by
  induction ns with
  | nil => simp [nodesPot, chainLoss]
  | cons nd rest ih =>
    simp only [nodesPot, chainLoss, Nat.mul_add]
    have h1 := pot_add_shift t s (nodeLoss nd)
    omega

/-- Weight invariant satisfied by every chunk produced by `makeChunks`:
`g.lossSum ≤ g.weight ∧ g.peak ≤ 8 * k * g.weight`. -/
def ChunkWeightOk (k : Nat) (g : Chunk) : Prop :=
  g.lossSum ≤ g.weight ∧ g.peak ≤ 8 * k * g.weight

theorem mkChunk_weightOk {k : Nat} (hk : 3 ≤ k) (ns : List ChainNode) :
    ChunkWeightOk k (mkChunk k ns) := by
  unfold ChunkWeightOk mkChunk
  dsimp only
  refine ⟨Nat.le_max_left _ _, ?_⟩
  have hdiv : chainPeak ns ≤ 8 * k * ((chainPeak ns + 8 * k - 1) / (8 * k)) := by
    have h1 := Nat.div_add_mod (chainPeak ns + 8 * k - 1) (8 * k)
    have h2 := Nat.mod_lt (chainPeak ns + 8 * k - 1) (show 0 < 8 * k by omega)
    omega
  have hmax : (chainPeak ns + 8 * k - 1) / (8 * k) ≤
      max (chainLoss ns) ((chainPeak ns + 8 * k - 1) / (8 * k)) := Nat.le_max_right _ _
  have hmul := Nat.mul_le_mul_left (8 * k) hmax
  omega

theorem makeChunks_weightOk {k : Nat} (hk : 3 ≤ k) (xs : List ChainNode) :
    ∀ g ∈ makeChunks k xs, ChunkWeightOk k g := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs with
  | ind n ih =>
    cases xs with
    | nil => intro g hg; simp [makeChunks] at hg
    | cons nd rest =>
      rw [makeChunks]
      have hspec := takeChunkGo_spec k nd.R 0 (nd :: rest)
      generalize hpr : takeChunkGo k nd.R 0 (nd :: rest) = pr
      rw [hpr] at hspec
      obtain ⟨taken, rem⟩ := pr
      dsimp only at hspec ⊢
      cases taken with
      | nil =>
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact mkChunk_weightOk hk [nd]
        · exact ih rest.length (by simp at hn; omega) rest rfl g hg
      | cons y ys =>
        have hlt : rem.length < n := by
          have h1 := congrArg List.length hspec.1; simp at h1 hn; omega
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact mkChunk_weightOk hk (y :: ys)
        · exact ih rem.length hlt rem rfl g hg

theorem makeChunks_weight_pos (k : Nat) (xs : List ChainNode)
    (hpos : ∀ nd ∈ xs, 0 < nodeLoss nd) :
    ∀ g ∈ makeChunks k xs, 0 < g.weight := by
  have ⟨hFlat, hValid⟩ := makeChunks_spec k xs
  have hWOk : ∀ g ∈ makeChunks k xs, g.lossSum ≤ g.weight := by
    intro g hg
    -- `g.weight = max g.lossSum _` holds even without `hk` via `mkChunk`
    have aux : ∀ (n : Nat) (ys : List ChainNode), ys.length = n → ∀ c ∈ makeChunks k ys, c.lossSum ≤ c.weight := by
      intro n
      induction n using Nat.strongRecOn with
      | ind m ihm =>
        intro ys hlen c hc
        cases ys with
        | nil => simp [makeChunks] at hc
        | cons nd rest =>
          rw [makeChunks] at hc
          have hspec := takeChunkGo_spec k nd.R 0 (nd :: rest)
          generalize hpr : takeChunkGo k nd.R 0 (nd :: rest) = pr
          rw [hpr] at hspec hc
          obtain ⟨taken, rem⟩ := pr
          dsimp only at hspec hc
          cases taken with
          | nil =>
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · exact Nat.le_max_left _ _
            · exact ihm rest.length (by simp at hlen; omega) rest rfl c hc
          | cons y ys' =>
            have hlt : rem.length < m := by
              have h1 := congrArg List.length hspec.1; simp at h1 hlen; omega
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · exact Nat.le_max_left _ _
            · exact ihm rem.length hlt rem rfl c hc
    exact aux xs.length xs rfl g hg
  intro g hg
  have hv := hValid g hg
  have hle := hWOk g hg
  cases hns : g.nodes with
  | nil => exact (hv.1 hns).elim
  | cons nd rest =>
    have hmem : nd ∈ xs := by
      rw [← hFlat, List.mem_flatMap]
      exact ⟨g, hg, by rw [hns]; simp⟩
    have hnd := hpos nd hmem
    have hloss := hv.2.2.1
    rw [hns] at hloss
    simp only [chainLoss] at hloss
    omega

/-- Per-chain inner `split3By` work inside all chunks of `makeChunks k nodes`. -/
def chainInnerWork (k : Nat) (nodes : List ChainNode) : Nat :=
  ((makeChunks k nodes).map fun g => split3Work nodeLoss g.nodes).sum

/-- Per-chain outer `split3By` work across `makeChunks k nodes`. -/
def chainOuterWork (k : Nat) (nodes : List ChainNode) : Nat :=
  split3Work (fun g : Chunk => g.weight) (makeChunks k nodes)

private theorem listWeight_nodeLoss_eq_chainLoss (ns : List ChainNode) :
    listWeight nodeLoss ns = chainLoss ns := by
  induction ns with
  | nil => rfl
  | cons nd rest ih => simp [listWeight, chainLoss, ih]

private theorem listPot_nodeLoss_eq_nodesPot (t : Nat) (ns : List ChainNode) :
    listPot nodeLoss t ns = nodesPot t ns := by
  induction ns with
  | nil => rfl
  | cons nd rest ih => simp [listPot, nodesPot, ih]

private theorem listPot_chunkWeight_eq_chunksPot (t : Nat) (gs : List Chunk) :
    listPot (fun g : Chunk => g.weight) t gs = chunksPot t gs := by
  induction gs with
  | nil => rfl
  | cons g rest ih => simp [listPot, chunksPot, ih]

private theorem sum_nodesPot_flatMap (t : Nat) (gs : List Chunk) :
    (gs.map fun g => nodesPot t g.nodes).sum = nodesPot t (gs.flatMap (·.nodes)) := by
  induction gs with
  | nil => rfl
  | cons g rest ih => simp [List.flatMap_cons, nodesPot_append, ih]

/-- Explicit per-chain inner work bound: `chainInnerWork k nodes ≤ 2 * nodesPot (ceilLog2 N_C) nodes`. -/
theorem chainInnerWork_bound (k : Nat) (nodes : List ChainNode)
    (hpos : ∀ nd ∈ nodes, 0 < nodeLoss nd) :
    chainInnerWork k nodes ≤ 2 * nodesPot (ceilLog2 (chainLoss nodes)) nodes := by
  unfold chainInnerWork
  have ⟨hFlat, _⟩ := makeChunks_spec k nodes
  let t := ceilLog2 (chainLoss nodes)
  have hsum_le : ((makeChunks k nodes).map fun g => split3Work nodeLoss g.nodes).sum ≤
      ((makeChunks k nodes).map fun g => 2 * nodesPot t g.nodes).sum := by
    apply list_sum_map_le
    intro g hg
    have hpos_g : ∀ nd ∈ g.nodes, 0 < nodeLoss nd := by
      intro nd hnd
      exact hpos nd (by rw [← hFlat, List.mem_flatMap]; exact ⟨g, hg, hnd⟩)
    have hloss_le : chainLoss g.nodes ≤ chainLoss nodes := by
      have aux : ∀ (gs : List Chunk), g ∈ gs → chainLoss g.nodes ≤ chainLoss (gs.flatMap (·.nodes)) := by
        intro gs hmem
        induction gs with
        | nil => cases hmem
        | cons c cs ih =>
          simp only [List.flatMap_cons, chainLoss_append]
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · omega
          · have := ih hmem; omega
      rw [← hFlat]; exact aux (makeChunks k nodes) hg
    have hwt_le : listWeight nodeLoss g.nodes ≤ 2 ^ t := by
      rw [listWeight_nodeLoss_eq_chainLoss]
      exact Nat.le_trans hloss_le (le_pow_ceilLog2 (chainLoss nodes))
    have hb := split3_work_bound nodeLoss t g.nodes hpos_g hwt_le
    rwa [listPot_nodeLoss_eq_nodesPot] at hb
  rw [list_sum_map_mul_const, sum_nodesPot_flatMap, hFlat] at hsum_le
  exact hsum_le

/-- Explicit per-chain outer work bound accounting for the `t → t + 4` shift (`11 * N_C ≤ 2^(t + 4)`):
`chainOuterWork k nodes ≤ 22 * nodesPot (ceilLog2 N_C) nodes + 88 * N_C`. -/
theorem chainOuterWork_bound (k : Nat) (hk : 3 ≤ k) (nodes : List ChainNode)
    (hpos : ∀ nd ∈ nodes, 0 < nodeLoss nd)
    (hval : KaryPotential.valid (headRatio nodes) (chainEdges nodes)) :
    chainOuterWork k nodes ≤
      22 * nodesPot (ceilLog2 (chainLoss nodes)) nodes + 88 * chainLoss nodes := by
  unfold chainOuterWork
  let t := ceilLog2 (chainLoss nodes)
  have hwt_lin := chunks_weight_linear k hk nodes hpos hval
  have hpow4 : 2 ^ (t + 4) = 16 * 2 ^ t := by
    rw [Nat.pow_add]; omega
  have hwt_le : listWeight (fun g : Chunk => g.weight) (makeChunks k nodes) ≤ 2 ^ (t + 4) := by
    have h1 := le_pow_ceilLog2 (chainLoss nodes)
    rw [hpow4]
    dsimp only [t] at h1 ⊢
    omega
  have hsplit := split3_work_bound (fun g : Chunk => g.weight) (t + 4) (makeChunks k nodes)
    (makeChunks_weight_pos k nodes hpos) hwt_le
  rw [listPot_chunkWeight_eq_chunksPot] at hsplit
  have hchunks := chunks_potential_total k (t + 4) hk nodes hpos hval
  have hshift := nodesPot_add_shift t 4 nodes
  dsimp only [t] at hsplit hchunks hshift ⊢
  omega

/-- Section 6.2 prefix budget. Charge M+1 per request, passing the same clipped subproblem limit as evalChunks. -/
def evalChunksBudget (k : Nat) (gs : List Chunk) (M : Nat) : Nat :=
  match gs with
  | [] => 0
  | [_] => M + 1
  | g₀ :: g₁ :: rest =>
      let gs' := g₀ :: g₁ :: rest
      let sp := split3By (fun g : Chunk => g.weight) g₀ (g₁ :: rest)
      let L := sp.1
      let R := sp.2.2
      have hspec := split3By_spec (fun g : Chunk => g.weight) g₀ (g₁ :: rest)
      have _ : L.length < gs'.length := hspec.2.1
      have _ : R.length < gs'.length := hspec.2.2
      let U := min (cap k (chunksLossFast gs') (chunksPeakFast gs')) (chunksSpan gs')
      (M + 1) + evalChunksBudget k R U + (U + 1) + evalChunksBudget k L U
termination_by gs.length

private theorem chunksLoss_le_listWeight {k : Nat} (gs : List Chunk)
    (hv : ∀ g ∈ gs, ValidChunk k g) (hw : ∀ g ∈ gs, ChunkWeightOk k g) :
    chunksLoss gs ≤ listWeight (fun g : Chunk => g.weight) gs := by
  induction gs with
  | nil => simp [chunksLoss, chunksNodes, chainLoss, listWeight]
  | cons g rest ih =>
    have hvg := hv g (by simp)
    have hwg := (hw g (by simp)).1
    have hrec := ih (fun c hc => hv c (List.mem_cons_of_mem _ hc))
      (fun c hc => hw c (List.mem_cons_of_mem _ hc))
    have hloss : chunksLoss (g :: rest) = g.lossSum + chunksLoss rest := by
      simp [chunksLoss, chunksNodes, chainLoss_append, hvg.2.2.1]
    simp only [listWeight]
    omega

private theorem chunksPeak_le_mul_listWeight {k : Nat} (gs : List Chunk)
    (hv : ∀ g ∈ gs, ValidChunk k g) (hw : ∀ g ∈ gs, ChunkWeightOk k g) :
    chunksPeak gs ≤ 8 * k * listWeight (fun g : Chunk => g.weight) gs := by
  induction gs with
  | nil => simp [chunksPeak, chunksNodes, chainPeak, listWeight]
  | cons g rest ih =>
    have hvg := hv g (by simp)
    have hwg := (hw g (by simp)).2
    have hrec := ih (fun c hc => hv c (List.mem_cons_of_mem _ hc))
      (fun c hc => hw c (List.mem_cons_of_mem _ hc))
    have hpk : chunksPeak (g :: rest) = max g.peak (chunksPeak rest) := by
      simp [chunksPeak, chunksNodes, chainPeak_append, hvg.2.1]
    simp only [listWeight, Nat.mul_add]
    omega

/-- Section 6.2 prefix budget bound: for any valid chunk list with positive weights,
`evalChunksBudget k gs M ≤ (M + 1) + 3 * (8 * k^2 + 2 * k + 1) * split3Work (·.weight) gs`. -/
theorem evalChunksBudget_bound {k : Nat} (hk : 3 ≤ k) (gs : List Chunk) (M : Nat)
    (hv : ∀ g ∈ gs, ValidChunk k g) (hw : ∀ g ∈ gs, ChunkWeightOk k g)
    (hpos : ∀ g ∈ gs, 0 < g.weight) :
    evalChunksBudget k gs M ≤
      (M + 1) + 3 * (8 * k ^ 2 + 2 * k + 1) * split3Work (fun g : Chunk => g.weight) gs := by
  induction hn : gs.length using Nat.strongRecOn generalizing gs M with
  | ind n ih =>
    cases gs with
    | nil => simp [evalChunksBudget]
    | cons g₀ rest =>
      cases rest with
      | nil => simp [evalChunksBudget]
      | cons g₁ rest' =>
        rw [evalChunksBudget, split3Work]
        dsimp only
        have hspec := split3By_spec (fun g : Chunk => g.weight) g₀ (g₁ :: rest')
        generalize hsp : split3By (fun g : Chunk => g.weight) g₀ (g₁ :: rest') = sp
        rw [hsp] at hspec
        obtain ⟨L, mid, R⟩ := sp
        dsimp only at hspec ⊢
        have hEq : L ++ [mid] ++ R = g₀ :: g₁ :: rest' := hspec.1
        have hLlt : L.length < n := by rw [← hn]; exact hspec.2.1
        have hRlt : R.length < n := by rw [← hn]; exact hspec.2.2
        let gs' := g₀ :: g₁ :: rest'
        let U := min (cap k (chunksLossFast gs') (chunksPeakFast gs')) (chunksSpan gs')
        let W := listWeight (fun g : Chunk => g.weight) gs'
        let C := 8 * k ^ 2 + 2 * k + 1
        have hWpos : 1 ≤ W := by
          have := hpos g₀ (by simp)
          dsimp only [W, gs', listWeight]; omega
        have hDle : chunksLoss gs' ≤ W := chunksLoss_le_listWeight gs' hv hw
        have hPle : chunksPeak gs' ≤ 8 * k * W := chunksPeak_le_mul_listWeight gs' hv hw
        have hU_le : U + 1 ≤ C * W := by
          have h1 : k * chunksPeak gs' ≤ k * (8 * k * W) := Nat.mul_le_mul_left k hPle
          have h2 : k * (8 * k * W) = 8 * k ^ 2 * W := by
            rw [Nat.pow_two]; ac_rfl
          have h3 : 2 * (k - 1) + 1 ≤ (2 * k - 1) * W := by
            have := Nat.mul_le_mul_left (2 * k - 1) hWpos
            omega
          have h4 : C * W = 8 * k ^ 2 * W + 2 * W + (2 * k - 1) * W := by
            dsimp only [C]
            have : 8 * k ^ 2 + 2 * k + 1 = 8 * k ^ 2 + 2 + (2 * k - 1) := by omega
            rw [this, Nat.add_mul, Nat.add_mul]
          dsimp only [U]
          rw [chunksLossFast_eq gs' hv, chunksPeakFast_eq gs' hv]
          unfold cap
          omega
        have hR := ih R.length hRlt R U
          (fun c hc => hv c (by rw [← hEq]; simp [hc]))
          (fun c hc => hw c (by rw [← hEq]; simp [hc]))
          (fun c hc => hpos c (by rw [← hEq]; simp [hc])) rfl
        have hL := ih L.length hLlt L U
          (fun c hc => hv c (by rw [← hEq]; simp [hc]))
          (fun c hc => hw c (by rw [← hEq]; simp [hc]))
          (fun c hc => hpos c (by rw [← hEq]; simp [hc])) rfl
        have hmul_add : 3 * C * (W + split3Work (fun g : Chunk => g.weight) L +
            split3Work (fun g : Chunk => g.weight) R) =
            3 * (C * W) + 3 * C * split3Work (fun g : Chunk => g.weight) L +
            3 * C * split3Work (fun g : Chunk => g.weight) R := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc]
        dsimp only [C, U, W, gs'] at hU_le hR hL hmul_add ⊢
        omega

/-- Exact shape projection from the runtime `CTree` to `BinTree`. -/
def CTree.toBinTree : CTree → BinTree
  | .leaf _ => .leaf
  | .node _ _ _ _ _ l r => .node l.toBinTree r.toBinTree

theorem CTree.toBinTree_size (t : CTree) : t.toBinTree.size = t.size := by
  induction t with
  | leaf _ => rfl
  | node _ _ _ _ _ l r ihl ihr => simp [CTree.toBinTree, BinTree.size, CTree.size, ihl, ihr]

/-- Exact pop counter for the `O(n)` monotone-stack Cartesian tree builder `buildCTree`. -/
def popSmallerPops (v : Nat) : List CTFrame → Nat
  | [] => 0
  | f :: rest => if f.wp < v then 1 + popSmallerPops v rest else 0

private theorem popSmaller_len_pops (v i : Nat) (st : List CTFrame) (cur : CTree) :
    (popSmaller v i st cur).1.length + popSmallerPops v st = st.length := by
  induction st generalizing cur with
  | nil => simp [popSmaller, popSmallerPops]
  | cons f rest ih =>
    unfold popSmaller popSmallerPops
    by_cases h : f.wp < v
    · rw [ite_eq_left h, ite_eq_left h]
      have := ih (CTree.node f.left.lo f.p i f.wp (f.left.sumW + f.wp + cur.sumW) f.left cur)
      simp only [List.length_cons]
      omega
    · rw [ite_eq_right h, ite_eq_right h]
      simp

def buildCTreeGoPops (i : Nat) (st : List CTFrame) (cur : CTree) : List Nat → Nat
  | [] => st.length
  | v :: rest =>
      let (st', leftTree) := popSmaller v i st cur
      popSmallerPops v st + buildCTreeGoPops (i + 1) (⟨i, v, leftTree⟩ :: st') (CTree.leaf (i + 1)) rest

private theorem buildCTreeGoPops_eq (ys : List Nat) (i : Nat) (st : List CTFrame) (cur : CTree) :
    buildCTreeGoPops i st cur ys = st.length + ys.length := by
  induction ys generalizing i st cur with
  | nil => simp [buildCTreeGoPops]
  | cons v rest ih =>
    unfold buildCTreeGoPops
    have hpop := popSmaller_len_pops v i st cur
    generalize hpr : popSmaller v i st cur = pr
    rw [hpr] at hpop
    obtain ⟨st', leftTree⟩ := pr
    dsimp only at hpop ⊢
    rw [ih]
    simp only [List.length_cons]
    omega

/-- `buildCTree xs` performs exactly `xs.length` stack pushes and `xs.length` stack pops (`O(n)` total). -/
theorem buildCTree_pops_eq (xs : List Nat) :
    buildCTreeGoPops 0 [] (CTree.leaf 0) xs = xs.length := by
  simpa using buildCTreeGoPops_eq xs 0 [] (CTree.leaf 0)

/-- Exact correspondence between `extractChainV6`'s node losses and `t.toBinTree.heavyLightList`! -/
theorem extractChainV6_losses_eq {w : Nat → Nat} (k : Nat) (t : CTree) (hvt : ValidCTree w t) :
    (extractChainV6 k t).1.map nodeLoss =
      t.toBinTree.heavyLightList.map (fun s => s.size + 1) := by
  induction t with
  | leaf _ => simp [extractChainV6, CTree.toBinTree, BinTree.heavyLightList]
  | node x p y wp W l r ihl ihr =>
    obtain ⟨hxp, hpy, _, _, _, _, hllo, hlhi, hvl, hrlo, hrhi, hvr⟩ := hvt
    have hLsz : l.toBinTree.size = p - x := by
      rw [CTree.toBinTree_size, hvl.size_eq, hllo, hlhi]
    have hRsz : r.toBinTree.size = y - (p + 1) := by
      rw [CTree.toBinTree_size, hvr.size_eq, hrlo, hrhi]
    rw [extractChainV6]
    dsimp only [CTree.toBinTree]
    unfold BinTree.heavyLightList
    rw [hLsz, hRsz]
    by_cases hside : y - (p + 1) ≤ p - x
    · rw [ite_eq_left hside, ite_eq_left hside]
      have hrec := ihl hvl
      simp only [List.map_cons, nodeLoss, loss, hrec, hRsz]
      congr 1; omega
    · rw [ite_eq_right hside, ite_eq_right hside]
      have hrec := ihr hvr
      simp only [List.map_cons, nodeLoss, loss, hrec, hLsz]
      congr 1; omega

private theorem nodesPot_eq_map_sum (t : Nat) (ns : List ChainNode) :
    nodesPot t ns = ((ns.map nodeLoss).map (KaryPotential.pot t)).sum := by
  induction ns with
  | nil => rfl
  | cons nd rest ih => simp [nodesPot, ih]

/-- Helper: walk light subtrees along `t`'s heavy chain (identical branching to `extractChainV6`). -/
def chainLightTrees : CTree → List CTree
  | .leaf _ => []
  | .node x p y _ _ l r =>
      if y - (p + 1) ≤ p - x then r :: chainLightTrees l
      else l :: chainLightTrees r

private theorem chainLightTrees_size_lt (t : CTree) :
    ∀ u ∈ chainLightTrees t, u.size < t.size := by
  induction t with
  | leaf _ => intro u hu; cases hu
  | node x p y wp W l r ihl ihr =>
    intro u hu
    unfold chainLightTrees at hu
    by_cases hside : y - (p + 1) ≤ p - x
    · rw [ite_eq_left hside] at hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · simp [CTree.size]; omega
      · have := ihl u hu; simp [CTree.size]; omega
    · rw [ite_eq_right hside] at hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · simp [CTree.size]; omega
      · have := ihr u hu; simp [CTree.size]; omega

private theorem chainLightTrees_toBinTree {w : Nat → Nat} (t : CTree) (hvt : ValidCTree w t) :
    (chainLightTrees t).map CTree.toBinTree = t.toBinTree.heavyLightList := by
  induction t with
  | leaf _ => rfl
  | node x p y wp W l r ihl ihr =>
    obtain ⟨_, _, _, _, _, _, hllo, hlhi, hvl, hrlo, hrhi, hvr⟩ := hvt
    have hLsz : l.toBinTree.size = p - x := by
      rw [CTree.toBinTree_size, hvl.size_eq, hllo, hlhi]
    have hRsz : r.toBinTree.size = y - (p + 1) := by
      rw [CTree.toBinTree_size, hvr.size_eq, hrlo, hrhi]
    unfold chainLightTrees CTree.toBinTree BinTree.heavyLightList
    rw [hLsz, hRsz]
    by_cases hside : y - (p + 1) ≤ p - x
    · rw [ite_eq_left hside, ite_eq_left hside, List.map_cons, ihl hvl]
    · rw [ite_eq_right hside, ite_eq_right hside, List.map_cons, ihr hvr]

private theorem chainLightTrees_valid {w : Nat → Nat} (t : CTree) (hvt : ValidCTree w t) :
    ∀ u ∈ chainLightTrees t, ValidCTree w u := by
  induction t with
  | leaf _ => intro u hu; cases hu
  | node x p y wp W l r ihl ihr =>
    obtain ⟨_, _, _, _, _, _, _, _, hvl, _, _, hvr⟩ := hvt
    intro u hu
    unfold chainLightTrees at hu
    by_cases hside : y - (p + 1) ≤ p - x
    · rw [ite_eq_left hside] at hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hvr
      · exact ihl hvl u hu
    · rw [ite_eq_right hside] at hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hvl
      · exact ihr hvr u hu

/-- Recursive whole-execution work metrics following `evalV6Tree`'s exact heavy-light decomposition. -/
def v6InnerWork (k : Nat) (t : CTree) : Nat :=
  match t with
  | .leaf _ => 0
  | .node x p y wp W l r =>
      let t' := CTree.node x p y wp W l r
      chainInnerWork k (extractChainV6 k t').1 +
        ((chainLightTrees t').attach.map fun ⟨u, hu⟩ =>
          have _ : u.size < t'.size := chainLightTrees_size_lt t' u hu
          v6InnerWork k u).sum
termination_by t.size

def v6OuterWork (k : Nat) (t : CTree) : Nat :=
  match t with
  | .leaf _ => 0
  | .node x p y wp W l r =>
      let t' := CTree.node x p y wp W l r
      chainOuterWork k (extractChainV6 k t').1 +
        ((chainLightTrees t').attach.map fun ⟨u, hu⟩ =>
          have _ : u.size < t'.size := chainLightTrees_size_lt t' u hu
          v6OuterWork k u).sum
termination_by t.size

def v6PrefixBudget (k : Nat) (t : CTree) : Nat :=
  match t with
  | .leaf _ => 0
  | .node x p y wp W l r =>
      let t' := CTree.node x p y wp W l r
      evalChunksBudget k (makeChunks k (extractChainV6 k t').1) (y - x) +
        ((chainLightTrees t').attach.map fun ⟨u, hu⟩ =>
          have _ : u.size < t'.size := chainLightTrees_size_lt t' u hu
          v6PrefixBudget k u).sum
termination_by t.size

def v6LiveSpace (t : CTree) : Nat :=
  match t with
  | .leaf _ => 0
  | .node x p y wp W l r =>
      let t' := CTree.node x p y wp W l r
      (y - x) +
        ((chainLightTrees t').attach.map fun ⟨u, hu⟩ =>
          have _ : u.size < t'.size := chainLightTrees_size_lt t' u hu
          v6LiveSpace u).foldl max 0
termination_by t.size

/-- Helper: any chain extracted by `extractChainV6` on a valid `CTree` is valid and ends at `A = B`. -/
theorem extractChainV6_valid {w : Nat → Nat} {k : Nat} (hk : 3 ≤ k) (t : CTree) (hvt : ValidCTree w t) :
    let ext := extractChainV6 k t
    ValidChain w k ext.2.1 ext.2.2 t.lo t.hi ext.1 ∧ ext.2.1 = ext.2.2 ∧
    (∀ nd ∈ ext.1, 0 < nodeLoss nd) ∧ chainLoss ext.1 = t.size := by
  induction t with
  | leaf _ =>
    unfold extractChainV6
    exact ⟨⟨rfl, rfl⟩, rfl, (fun _ h => by cases h), by simp [chainLoss, CTree.size]⟩
  | node x p y wp W l r ihl ihr =>
    obtain ⟨hxp, hpy, hwp, hW, hL, hR, hllo, hlhi, hvl, hrlo, hrhi, hvr⟩ := hvt
    have hpeak : ∀ z, x ≤ z → z < y → w z ≤ w p :=
      ValidCTree.peak ⟨hxp, hpy, hwp, hW, hL, hR, hllo, hlhi, hvl, hrlo, hrhi, hvr⟩
    have htie : w p = 0 → p = x :=
      ValidCTree.tie ⟨hxp, hpy, hwp, hW, hL, hR, hllo, hlhi, hvl, hrlo, hrhi, hvr⟩
    have hcanon : p = pivot w x (y - x) :=
      ValidCTree.canon ⟨hxp, hpy, hwp, hW, hL, hR, hllo, hlhi, hvl, hrlo, hrhi, hvr⟩
    have hLsz : l.size = p - x := by rw [hvl.size_eq, hllo, hlhi]
    have hRsz : r.size = y - (p + 1) := by rw [hvr.size_eq, hrlo, hrhi]
    rw [extractChainV6]
    dsimp only
    by_cases hside : y - (p + 1) ≤ p - x
    · rw [ite_eq_left hside]
      have hlight := evalV6Tree_exact (w := w) hk r hvr
      rw [hrlo, hrhi] at hlight
      have hrec := ihl hvl
      rw [hllo, hlhi] at hrec
      have hnd : ValidNode w k ⟨⟨x, y, p, x, p⟩, false, y - (p + 1), evalV6Tree k r, wp, W, ratio W wp⟩ :=
        ⟨hxp, hpy, hpeak, htie, hcanon, hwp, hW, by rw [hwp], by simpa using hlight⟩
      refine ⟨⟨rfl, rfl, hnd, hrec.1⟩, hrec.2.1, ?_, ?_⟩
      · intro nd hndm
        simp only [List.mem_cons] at hndm
        rcases hndm with rfl | hndm
        · exact hnd.loss_pos
        · exact hrec.2.2.1 nd hndm
      · dsimp only [chainLoss, nodeLoss, loss, CTree.size]
        rw [hrec.2.2.2, hLsz, hRsz]; omega
    · rw [ite_eq_right hside]
      have hlight := evalV6Tree_exact (w := w) hk l hvl
      rw [hllo, hlhi] at hlight
      have hrec := ihr hvr
      rw [hrlo, hrhi] at hrec
      have hnd : ValidNode w k ⟨⟨x, y, p, p + 1, y⟩, true, p - x, evalV6Tree k l, wp, W, ratio W wp⟩ :=
        ⟨hxp, hpy, hpeak, htie, hcanon, hwp, hW, by rw [hwp], by simpa using hlight⟩
      refine ⟨⟨rfl, rfl, hnd, hrec.1⟩, hrec.2.1, ?_, ?_⟩
      · intro nd hndm
        simp only [List.mem_cons] at hndm
        rcases hndm with rfl | hndm
        · exact hnd.loss_pos
        · exact hrec.2.2.1 nd hndm
      · dsimp only [chainLoss, nodeLoss, loss, CTree.size]
        rw [hrec.2.2.2, hLsz, hRsz]; omega

private theorem BinTree.totalHldPot_node (l r : BinTree) :
    (BinTree.node l r).totalHldPot =
      ((BinTree.node l r).heavyLightList.map fun s =>
        KaryPotential.pot (ceilLog2 (BinTree.node l r).size) (s.size + 1)).sum +
      ((BinTree.node l r).heavyLightList.map BinTree.totalHldPot).sum := by
  rw [BinTree.totalHldPot]; dsimp only; rw [attach_map_sum]

private theorem BinTree.hldChainSizes_node (l r : BinTree) :
    (BinTree.node l r).hldChainSizes =
      (BinTree.node l r).size +
      ((BinTree.node l r).heavyLightList.map BinTree.hldChainSizes).sum := by
  rw [BinTree.hldChainSizes]; dsimp only; rw [attach_map_sum]

private theorem BinTree.liveSpace_node (l r : BinTree) :
    (BinTree.node l r).liveSpace =
      (BinTree.node l r).size +
      ((BinTree.node l r).heavyLightList.map BinTree.liveSpace).foldl max 0 := by
  rw [BinTree.liveSpace]; dsimp only
  have hattach : ∀ (ls : List BinTree) (g : BinTree → Nat),
      (ls.attach.map fun ⟨s, _⟩ => g s) = ls.map g := by
    intro ls g
    induction ls with
    | nil => rfl
    | cons s ss _ => simp [List.attach_cons, List.map_map]
  rw [hattach]

private theorem attach_map_eq {α β : Type} (ls : List α) (g : α → β) :
    (ls.attach.map fun ⟨x, _⟩ => g x) = ls.map g := by
  induction ls with
  | nil => rfl
  | cons x xs _ => simp [List.attach_cons, List.map_map]

private theorem sum_map_le {α : Type} (ls : List α) (f g : α → Nat)
    (h : ∀ x ∈ ls, f x ≤ g x) : (ls.map f).sum ≤ (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    omega

private theorem sum_map_mul_left {α : Type} (c : Nat) (ls : List α) (f : α → Nat) :
    (ls.map fun x => c * f x).sum = c * (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem sum_map_add {α : Type} (ls : List α) (f g : α → Nat) :
    (ls.map fun x => f x + g x).sum = (ls.map f).sum + (ls.map g).sum := by
  induction ls with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem v6InnerWork_le_pot {w : Nat → Nat} {k : Nat} (hk : 3 ≤ k)
    (t : CTree) (hvt : ValidCTree w t) :
    v6InnerWork k t ≤ 2 * t.toBinTree.totalHldPot := by
  induction hn : t.size using Nat.strongRecOn generalizing t with
  | ind sz ih =>
    cases t with
    | leaf _ => simp [v6InnerWork, CTree.toBinTree, BinTree.totalHldPot]
    | node x p y wp W l r =>
      let t' := CTree.node x p y wp W l r
      rw [v6InnerWork]
      dsimp only
      rw [attach_map_eq (chainLightTrees t') (v6InnerWork k)]
      have hExt := extractChainV6_valid (w := w) hk t' hvt
      have hChain := chainInnerWork_bound k (extractChainV6 k t').1 hExt.2.2.1
      rw [hExt.2.2.2] at hChain
      have hTsz : t'.toBinTree.size = t'.size := CTree.toBinTree_size t'
      have hLosses := extractChainV6_losses_eq (w := w) k t' hvt
      have hPotEq : nodesPot (ceilLog2 t'.size) (extractChainV6 k t').1 =
          (t'.toBinTree.heavyLightList.map fun s =>
            KaryPotential.pot (ceilLog2 t'.toBinTree.size) (s.size + 1)).sum := by
        rw [nodesPot_eq_map_sum, hLosses, List.map_map, hTsz]; rfl
      have hLights : ((chainLightTrees t').map (v6InnerWork k)).sum ≤
          2 * (t'.toBinTree.heavyLightList.map BinTree.totalHldPot).sum := by
        rw [← chainLightTrees_toBinTree t' hvt, List.map_map, ← sum_map_mul_left]
        apply sum_map_le
        intro u hu
        exact ih u.size (by rw [← hn]; exact chainLightTrees_size_lt t' u hu) u
          (chainLightTrees_valid t' hvt u hu) rfl
      have hTpot := BinTree.totalHldPot_node l.toBinTree r.toBinTree
      rw [hPotEq] at hChain
      change chainInnerWork k (extractChainV6 k t').1 + ((chainLightTrees t').map (v6InnerWork k)).sum ≤
        2 * t'.toBinTree.totalHldPot
      dsimp only [t', CTree.toBinTree] at hChain hLights ⊢
      omega

private theorem v6OuterWork_le_pot {w : Nat → Nat} {k : Nat} (hk : 3 ≤ k)
    (t : CTree) (hvt : ValidCTree w t) :
    v6OuterWork k t ≤
      22 * t.toBinTree.totalHldPot + 88 * t.toBinTree.hldChainSizes := by
  induction hn : t.size using Nat.strongRecOn generalizing t with
  | ind sz ih =>
    cases t with
    | leaf _ => simp [v6OuterWork, CTree.toBinTree, BinTree.totalHldPot, BinTree.hldChainSizes]
    | node x p y wp W l r =>
      let t' := CTree.node x p y wp W l r
      rw [v6OuterWork]
      dsimp only
      rw [attach_map_eq (chainLightTrees t') (v6OuterWork k)]
      have hExt := extractChainV6_valid (w := w) hk t' hvt
      have hVal := validChain_to_potential_valid hExt.2.1 _ hExt.1
      have hChain := chainOuterWork_bound k hk (extractChainV6 k t').1 hExt.2.2.1 hVal
      rw [hExt.2.2.2] at hChain
      have hTsz : t'.toBinTree.size = t'.size := CTree.toBinTree_size t'
      have hLosses := extractChainV6_losses_eq (w := w) k t' hvt
      have hPotEq : nodesPot (ceilLog2 t'.size) (extractChainV6 k t').1 =
          (t'.toBinTree.heavyLightList.map fun s =>
            KaryPotential.pot (ceilLog2 t'.toBinTree.size) (s.size + 1)).sum := by
        rw [nodesPot_eq_map_sum, hLosses, List.map_map, hTsz]; rfl
      have hLights : ((chainLightTrees t').map (v6OuterWork k)).sum ≤
          22 * (t'.toBinTree.heavyLightList.map BinTree.totalHldPot).sum +
          88 * (t'.toBinTree.heavyLightList.map BinTree.hldChainSizes).sum := by
        rw [← chainLightTrees_toBinTree t' hvt, List.map_map, List.map_map,
            ← sum_map_mul_left, ← sum_map_mul_left, ← sum_map_add]
        apply sum_map_le
        intro u hu
        exact ih u.size (by rw [← hn]; exact chainLightTrees_size_lt t' u hu) u
          (chainLightTrees_valid t' hvt u hu) rfl
      have hTpot := BinTree.totalHldPot_node l.toBinTree r.toBinTree
      have hTch := BinTree.hldChainSizes_node l.toBinTree r.toBinTree
      rw [hPotEq] at hChain
      change chainOuterWork k (extractChainV6 k t').1 + ((chainLightTrees t').map (v6OuterWork k)).sum ≤
        22 * t'.toBinTree.totalHldPot + 88 * t'.toBinTree.hldChainSizes
      dsimp only [t', CTree.toBinTree] at hChain hLights hTsz ⊢
      omega

private theorem v6PrefixBudget_le_outer {w : Nat → Nat} {k : Nat} (hk : 3 ≤ k)
    (t : CTree) (hvt : ValidCTree w t) :
    v6PrefixBudget k t ≤
      2 * t.toBinTree.hldChainSizes +
      3 * (8 * k ^ 2 + 2 * k + 1) * v6OuterWork k t := by
  induction hn : t.size using Nat.strongRecOn generalizing t with
  | ind sz ih =>
    cases t with
    | leaf _ => simp [v6PrefixBudget, v6OuterWork, CTree.toBinTree, BinTree.hldChainSizes]
    | node x p y wp W l r =>
      let t' := CTree.node x p y wp W l r
      rw [v6PrefixBudget, v6OuterWork]
      dsimp only
      rw [attach_map_eq (chainLightTrees t') (v6PrefixBudget k),
          attach_map_eq (chainLightTrees t') (v6OuterWork k)]
      have hExt := extractChainV6_valid (w := w) hk t' hvt
      have hBud := evalChunksBudget_bound hk (makeChunks k (extractChainV6 k t').1) (y - x)
        (makeChunks_spec k _).2 (makeChunks_weightOk hk _) (makeChunks_weight_pos k _ hExt.2.2.1)
      have hSzEq : y - x = t'.toBinTree.size := by
        rw [CTree.toBinTree_size, hvt.size_eq]; rfl
      have hLights : ((chainLightTrees t').map (v6PrefixBudget k)).sum ≤
          2 * (t'.toBinTree.heavyLightList.map BinTree.hldChainSizes).sum +
          3 * (8 * k ^ 2 + 2 * k + 1) * ((chainLightTrees t').map (v6OuterWork k)).sum := by
        rw [← chainLightTrees_toBinTree t' hvt, List.map_map,
            ← sum_map_mul_left, ← sum_map_mul_left, ← sum_map_add]
        apply sum_map_le
        intro u hu
        exact ih u.size (by rw [← hn]; exact chainLightTrees_size_lt t' u hu) u
          (chainLightTrees_valid t' hvt u hu) rfl
      have hTch := BinTree.hldChainSizes_node l.toBinTree r.toBinTree
      have h1pos : 1 ≤ t'.toBinTree.size := by
        simp [t', CTree.toBinTree, BinTree.size]
      unfold chainOuterWork
      rw [Nat.mul_add]
      change evalChunksBudget k (makeChunks k (extractChainV6 k t').1) (y - x) +
        ((chainLightTrees t').map (v6PrefixBudget k)).sum ≤
        2 * t'.toBinTree.hldChainSizes +
        (3 * (8 * k ^ 2 + 2 * k + 1) * split3Work (fun g : Chunk => g.weight) (makeChunks k (extractChainV6 k t').1) +
         3 * (8 * k ^ 2 + 2 * k + 1) * ((chainLightTrees t').map (v6OuterWork k)).sum)
      dsimp only [t', CTree.toBinTree] at hBud hSzEq hLights h1pos ⊢
      omega

/-- Exact correspondence between `v6LiveSpace t` and `t.toBinTree.liveSpace`. -/
theorem v6LiveSpace_eq_tree {w : Nat → Nat} (t : CTree) (hvt : ValidCTree w t) :
    v6LiveSpace t = t.toBinTree.liveSpace := by
  induction hn : t.size using Nat.strongRecOn generalizing t with
  | ind sz ih =>
    cases t with
    | leaf _ => simp [v6LiveSpace, CTree.toBinTree, BinTree.liveSpace]
    | node x p y wp W l r =>
      let t' := CTree.node x p y wp W l r
      rw [v6LiveSpace]
      dsimp only
      rw [attach_map_eq (chainLightTrees t') v6LiveSpace]
      have hSzEq : y - x = t'.toBinTree.size := by
        rw [CTree.toBinTree_size, hvt.size_eq]; rfl
      have hMapEq : (chainLightTrees t').map v6LiveSpace =
          t'.toBinTree.heavyLightList.map BinTree.liveSpace := by
        rw [← chainLightTrees_toBinTree t' hvt, List.map_map]
        have aux : ∀ (ls : List CTree), (∀ u ∈ ls, u.size < t'.size ∧ ValidCTree w u) →
            ls.map v6LiveSpace = ls.map (BinTree.liveSpace ∘ CTree.toBinTree) := by
          intro ls hls
          induction ls with
          | nil => rfl
          | cons u us ihu =>
            have ⟨hlt, hvu⟩ := hls u (by simp)
            have heq := ih u.size (by rw [← hn]; exact hlt) u hvu rfl
            simp only [List.map_cons, Function.comp, heq,
              ihu (fun z hz => hls z (List.mem_cons_of_mem _ hz))]
        exact aux (chainLightTrees t') (fun u hu =>
          ⟨chainLightTrees_size_lt t' u hu, chainLightTrees_valid t' hvt u hu⟩)
      have hTsp := BinTree.liveSpace_node l.toBinTree r.toBinTree
      rw [hSzEq, hMapEq]
      exact hTsp.symm

/-- Unified end-to-end `O_k(n log n)` work theorem for any valid `CTree`. -/
theorem v6_tree_work_nlogn {w : Nat → Nat} (k : Nat) (t : CTree) (hk : 3 ≤ k) (hvt : ValidCTree w t) :
    let n := t.size
    v6InnerWork k t ≤ 8 * n * (ceilLog2 n + 1) ∧
    v6OuterWork k t ≤ 176 * n * (ceilLog2 n + 1) ∧
    v6PrefixBudget k t ≤ (2 + 528 * (8 * k ^ 2 + 2 * k + 1)) * n * (ceilLog2 n + 1) := by
  intro n
  let T := t.toBinTree
  have hTsz : T.size = n := CTree.toBinTree_size t
  have hPot : T.totalHldPot ≤ 4 * n * (ceilLog2 n + 1) := by
    have := global_hld_work_bound T; rwa [hTsz] at this
  have hCh : T.hldChainSizes ≤ n * (ceilLog2 n + 1) := by
    have := T.hldChainSizes_bound; rwa [hTsz] at this
  have hIn := v6InnerWork_le_pot (w := w) hk t hvt
  have hOut := v6OuterWork_le_pot (w := w) hk t hvt
  have hBud := v6PrefixBudget_le_outer (w := w) hk t hvt
  dsimp only [T] at hPot hCh
  have hIn' : v6InnerWork k t ≤ 8 * n * (ceilLog2 n + 1) := by
    rw [Nat.mul_assoc 4] at hPot; rw [Nat.mul_assoc 8]; omega
  have hOut' : v6OuterWork k t ≤ 176 * n * (ceilLog2 n + 1) := by
    rw [Nat.mul_assoc 4] at hPot; rw [Nat.mul_assoc 176]; omega
  refine ⟨hIn', hOut', ?_⟩
  have hmul : 3 * (8 * k ^ 2 + 2 * k + 1) * v6OuterWork k t ≤
      3 * (8 * k ^ 2 + 2 * k + 1) * (176 * n * (ceilLog2 n + 1)) :=
    Nat.mul_le_mul_left _ hOut'
  have heq : 2 * (n * (ceilLog2 n + 1)) + 3 * (8 * k ^ 2 + 2 * k + 1) * (176 * n * (ceilLog2 n + 1)) =
      (2 + 528 * (8 * k ^ 2 + 2 * k + 1)) * n * (ceilLog2 n + 1) := by
    rw [Nat.add_mul, Nat.add_mul]
    congr 1
    · ac_rfl
    · have : 3 * (8 * k ^ 2 + 2 * k + 1) * (176 * n * (ceilLog2 n + 1)) =
        (3 * 176) * (8 * k ^ 2 + 2 * k + 1) * n * (ceilLog2 n + 1) := by ac_rfl
      rw [this]
  omega

/-- Bounds for the three work budgets on solveGeneral’s
`O(n)` Cartesian tree `t := buildCTree xs`, `makeChunks`, `split3By`, explicit `t → t + 4`
potential shift, and Section 6.2 `evalChunksBudget`. -/
theorem v6_total_work_nlogn (xs : List Nat) (k : Nat) (hk : 3 ≤ k) :
    let t := buildCTree xs
    let n := xs.length
    v6InnerWork k t ≤ 8 * n * (ceilLog2 n + 1) ∧
    v6OuterWork k t ≤ 176 * n * (ceilLog2 n + 1) ∧
    v6PrefixBudget k t ≤ (2 + 528 * (8 * k ^ 2 + 2 * k + 1)) * n * (ceilLog2 n + 1) := by
  have ⟨hlo, hhi, hvt⟩ := buildCTree_valid xs
  have hsz : (buildCTree xs).size = xs.length := by
    rw [hvt.size_eq, hlo, hhi]; omega
  simpa [hsz] using v6_tree_work_nlogn k (buildCTree xs) hk hvt

/-- Sum of subtree sizes along a live path of light-subtree calls in solveGeneral. -/
theorem v6_live_space_linear (xs : List Nat) :
    v6LiveSpace (buildCTree xs) ≤ 2 * xs.length := by
  have ⟨hlo, hhi, hvt⟩ := buildCTree_valid xs
  have hsz : (buildCTree xs).size = xs.length := by
    rw [hvt.size_eq, hlo, hhi]; omega
  rw [v6LiveSpace_eq_tree (buildCTree xs) hvt]
  have h := live_space_linear (buildCTree xs).toBinTree
  rwa [CTree.toBinTree_size, hsz] at h

end KaryAlphabetic.V6
