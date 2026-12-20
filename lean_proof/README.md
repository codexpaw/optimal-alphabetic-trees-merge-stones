# KaryAlphabetic

Exact minimum cost of merging adjacent blocks of exactly $k$ items. Use Lean 4.37.1 with no external packages.

```bash
lake build
LEAN_NUM_THREADS=2 lake env leanchecker --verbose KaryAlphabetic
lake env lean --stdin <<'LEAN'
import KaryAlphabetic
open KaryAlphabetic.V6
#eval solveV6 [6,6,1,10,1,6,6] 3
#eval solveV6 [8,4,1,2,7] 3
#eval solveV6 [1,2] 3
#print axioms solveV6_correct
LEAN
```

The three examples return `some 62`, `some 29` and `none`.

For $k \ge 3$ and natural weights, `solveV6 xs k = some c` holds exactly when `Best xs k c` holds. This entails existence of a full ordered tree with those leaves, cost $c$, and minimal weighted depth. The output is `none` exactly when the length is not 1 modulo $k-1$.

## Algorithm and cost

For fixed $k$ with unit-cost integer arithmetic, Lean and Python use $O_k(n\log(n+1))$ time and $O_k(n)$ live space. Both check length first. A weakly decreasing prefix followed by a weakly increasing suffix takes $O(n)$ time. Lean merges the two sorted arms and uses a FIFO for newly merged weights. `Valley.huffman_work` bounds the total charge for pops, reversed cells, summands and pushes by $4n$.

`solveGeneral` uses a monotone Cartesian stack, heavy chains, weighted splits, convex convolution, bucket hulls and a linear sweep. Within a chunk, `chunkExponent` drops each multiplier whose minimum terminal row exceeds the available prefix. Outer summaries use only $Q=1$. Lean stores summaries in flat arrays and Python uses sparse dictionaries with shared terminal samples.

On `buildCTree xs`, `v6_total_work_nlogn` bounds the inner and outer split weights and the recursive prefix budget. `v6_live_space_linear` bounds the sum of subtree sizes along a path of light calls by $2n$. Section 6 of the accompanying report accounts for local work and allocation in this model.

The direct-addressing bound is $O(k^{12} n\log(n+1))$ time and $O(k^{12}n)$ live cells. [Report §§6.4–6.5](../v6/V6_严格满k叉树_nlogn算法与证明.txt) account for summary sizes, local operations and array lifetimes.

[Steps.lean](KaryAlphabetic/V6/Steps.lean) pairs results with charges. The first projections equal the original executable operations. For positive stride, bucket processing costs at most $2|X|+4\,\mathrm{span}$. A Minkowski merge emits at most $|A|+|B|$ points. A sweep costs at most $2(hi+1)+|H|$. Finishing a table reserves at most $(k^2+1)(8k+6)(\min(M,n)+1)$ units, counting convolution and shift loops by fuel. The source-level accounting assumes constant-time updates of unique arrays. Composing the local charges through `evalV6Tree` and reasoning about runtime copy-on-write remain separate verification tasks.

## Proof map

| Module | Theorem | Content |
| --- | --- | --- |
| `V6/Batch.lean` | `KaryBatch.exact_chord`, `threshold_room`, `multiplier_cut`, `safe_row`, `pure_cut` | Discrete chord recovery, chunk threshold & multiplier cutoff (`Q ≤ k^2`), safe row lower bound, outer `Q = 1` cutoff |
| `V6/Potential.lean` | `KaryPotential.subadd`, `scaled`, `charge_rise`, `pay_drop`, `telescoping` | Finite integer potential `pot t x` and chain telescoping |
| `V6/Kernel.lean`, `Eval.lean`, `Optimal.lean` | `row_exact`, `build_exact`, `run_correct`, `run_none`, `run_length` | Executable Cartesian kernel connected to `Best xs k c` and `Realizes xs k t` |
| `V6/Shallow.lean`, `High.lean`, `Low.lean`, `Feasible.lean`, `Pruning.lean` | `force_up`, `skip_up`, `zeros_down`, `pruning_ok`, `solve_correct` | Weight-ratio pruning Lemmas 1 & 2 (`R_v > km+2h`, `m > R_v`, zero-weight intervals) |
| `V6/Curve.lean`, `Transfer.lean`, `Witness.lean`, `Recovery.lean` | `edge_sound`, `edge_complete`, `route_exists`, `inner_room`, `outer_room`, `recover` | Spine-following affine routes and lower-edge exact recovery |
| `V6/Hull.lean` | `lowerHull_dominates`, `bucketLowerHull_chain`, `bucketLowerHull_subset`, `bucketLowerHull_dominates`, `sweepHull_get`, `minkGo_compose_dominates`, `negRev_dominates`, `interpHull_exact` | Executable lower convex hull, linear-time $O(\lvert P\rvert + \text{span})$ bucket-sort lower hull, linear-time $O(M + 1 + \lvert H\rvert)$ monotonic two-pointer sweep, Minkowski sum, reflection, and chord interpolation |
| `V6/FastOps.lean` | `MemTable.build_prefixClean`, `MemSummary.get_build`, `convStepH_spec`, `fastFinish_clean`, `fastFillForced_clean`, `buildCTree_valid` | Strictly-evaluated flat `Array`-backed tables/summaries, linear-time $O_k(M)$ two-pointer step-$h$ convex min-plus convolution (`fastFinish`), linear-time bottom-up forced Case-(a) filler (`fastFillForced`), and $O(n)$ monotone-stack Cartesian tree builder (`buildCTree`) |
| `V6/Summary.lean` | `leafSummary_valid`, `composeSummary_valid`, `pureSummary_valid`, `batchTable_exact` | Transfer composition, direct residue subtraction and batch recovery |
| `V6/Kraft.lean`, `Greedy.lean`, `Order.lean` | `leaf_facts`, `greedy`, `ordered_tree` | Kraft equality, Huffman exchange and realization in the original leaf order |
| `V6/Queue.lean`, `Valley.lean` | `huffman_ok`, `huffman_work`, `quick_complete`, `quick_correct` | Linear queue work, detection and optimality for weak valleys |
| `V6/V6Algo.lean` | `chunkExponent_fits`, `evalV6Tree_exact`, `solveGeneral_correct`, `solveV6_eq_general`, `solveV6_correct`, `solveV6_none`, `solveV6_length` | Capacity cut, full solver and equivalence of the two entry points |
| `V6/Complexity.lean` | `buildCTree_pops_eq`, `evalChunksBudget_bound`, `v6_total_work_nlogn`, `v6_live_space_linear` | Stack pops, weighted splits, prefix requests and live subtree sizes |
| `V6/Steps.lean` | `bucket_spec`, `mink_spec`, `sweep_spec`, `finish_spec`, `route_bucket`, `summary_span` | Result equality, local work bounds and bucket spans from semantic route and summary invariants |
| `V6/Audit.lean` | `#print axioms` | Dependencies of the main results |

## First-Principles Tree & Convexity Foundations (`KaryAlphabetic/`)

| Module | Theorem | Mathematical Content |
| --- | --- | --- |
| `KaryAlphabetic/Basic.lean` | `OTree.mergeCost_eq_weightedDepth`, `OTree.leaves_length_mod_ge3` | Ordered tree merge cost equals weighted leaf-depth sum; strict full $k$-ary trees satisfy $n \equiv 1 \pmod{k-1}$ |
| `KaryAlphabetic/Rearrangement.lean` | `rearrangement_lemma_left` / `right`, `rearrangement_nonincreasing` | Depth 0–1 rearrangement preserves full $k$-arity, exact leaf order, slot counts, and never increases cost when moving toward a maximum-weight leaf |
| `KaryAlphabetic/Convexity.lean` | `exists_crossing`, `bounded_forest_step_h_convex` | Step-$h$ ($h=k-1$) discrete convexity of bounded forests `(l, m, r)` ($0 \le l, r \le h$) via 3-case boundary crossing recombination |
| `KaryAlphabetic/Quadrangle.lean` | `delete_leaf_min_forests`, `quadrangle_recombination`, `optCost_quadrangle_ineq`, `optCost_bounded_forest_step_h_convex` | Unconditional end-to-end congruence-class quadrangle inequality and step-$h$ bounded-forest convexity directly for `optCost w k` |
| `KaryAlphabetic/EndToEnd.lean` | `optForest_010_eq_optCost`, `cartesian_dp_sound`, `cartesian_dp_complete`, `cartesian_dp_exact`, `block_shortcut_safe_sound` | Root identity, exact Cartesian-tree DP equivalence for all 5 transitions `(a)–(e)`, and affine heavy-chain block-shortcut soundness |
