# Optimal Alphabetic Trees and Minimum Cost to Merge Stones

**[Read the English research paper (PDF)](paper-v6.pdf)** · [LaTeX source](paper-v6.tex) · [Citation](CITATION.cff)

*Near-Linear Exact Optimization of Full k-ary Alphabetic Trees* presents the exact full-arity model, algorithm and proof, and the Lean artifact. The English paper and reproducible artifact were archived together as v1.0.1. The current v1.0.2 revision expands the acknowledgement of AI-assisted reproducibility checks.

[![DOI v1.0.2](https://zenodo.org/badge/DOI/10.5281/zenodo.25541940.svg)](https://doi.org/10.5281/zenodo.25541940) · [GitHub v1.0.2](https://github.com/codexpaw/optimal-alphabetic-trees-merge-stones/releases/tag/v1.0.2) · Previous archived release [v1.0.1 · DOI 10.5281/zenodo.25540566](https://doi.org/10.5281/zenodo.25540566)

[中文说明](README.zh-CN.md) · [Python solver](v6/kary_v6.py) · [Lean 4 proof](lean_proof/README.md) · [Research report (中文)](v6/V6_严格满k叉树_nlogn算法与证明.txt)

Given a row of weighted piles, merge **exactly $k$ consecutive piles** at a time. Each merge costs the sum of their weights. What is the least total cost of reducing the row to one pile?

This repository solves [LeetCode 1000 · Minimum Cost to Merge Stones](https://leetcode.com/problems/minimum-cost-to-merge-stones/) for every fixed $k \ge 3$. It gives an exact **$O_k(n\log(n+1))$ time, $O_k(n)$ space** algorithm, a Python implementation, and a Lean 4 proof of optimality for the executable Lean solver. The case $k=3$ is the **optimal full ternary alphabetic tree** problem.

## One example, two formulations

For weights `[3, 5, 1, 2, 6]` and $k=3$, the first merge can cost 9, 8 or 9. The final merge always costs 17. Choosing the middle triple gives the minimum **25**.

```text
3   5   1   2   6                17
    └───8───┘                  /  |  \
3       8       6             3   8   6
└──────17───────┘                /|\
                                5 1 2
```

In the tree, the leaves keep their original left-to-right order and each internal node has exactly $k$ children. A leaf of weight $w_i$ contributes once per ancestor. Minimizing merge cost therefore minimizes the weighted external path length $\sum_i w_i d_i$, where $d_i$ is the leaf depth. Labeling children in order gives the equivalent **optimal alphabetic prefix code** problem for full $k$-ary trees.

Each merge removes $k-1$ piles. A nonempty input is feasible exactly when $n \equiv 1 \pmod{k-1}$.

## Quick start

Python 3.10+ and the standard library suffice. Run from the repository root.

```bash
git clone https://github.com/codexpaw/optimal-alphabetic-trees-merge-stones.git
cd optimal-alphabetic-trees-merge-stones
echo "3 5 1 2 6" | python3 v6/kary_v6.py 3
```

```python
from v6.kary_v6 import solve

assert solve([3, 5, 1, 2, 6], k=3) == 25
assert solve([2, 1, 4, 3], k=4) == 10
assert solve([3, 2, 4, 1], k=3) == -1
assert solve([7]) == 0
```

`solve(weights, k=3)` takes a nonempty iterable of nonnegative integer weights and returns the minimum cost, or `-1` for an infeasible length. The Lean entry point `solveV6 xs k` returns `some cost` or `none`.

### Recover an optimal tree

```python
from v6.reconstruct import reconstruct

plan = reconstruct([3, 5, 1, 2, 6], 3)
assert plan.cost == 25
assert plan.depths == [1, 2, 2, 2, 1]
assert plan.merges == [(1, 4), (0, 5)]
```

[Reconstruction](v6/reconstruct.py) returns leaf depths and a postorder merge plan, or `None` for infeasible lengths. Each pair denotes a zero-based half-open interval of the **original** input. At that step the interval contains exactly $k$ surviving piles. The example merges the middle three leaves and then the whole row.

An interpolated cost need not be a hull vertex. The second pass retains evaluated prefixes and recomputes only the reachable rows at each split, in up to three short bands for multipliers $1,k,k^2$. It follows transitions that attain the exact cost. For fixed $k$ this uses $O_k(n\log(n+1))$ time and space, including on valley inputs. See §6.6 of the report for the proof and [check_plan.py](v6/check_plan.py) for independent replay.

## Algorithm

| Input | Time | Live space |
| --- | --- | --- |
| General ordered weights | $O_k(n\log(n+1))$ | $O_k(n)$ |
| Weakly decreasing, then weakly increasing | $O(n)$ | $O(n)$ |

The bounds count integer arithmetic, comparisons and array access at unit cost for fixed $k$. The second row includes sorted and constant inputs.

1. **Split at maximum weights.** A monotone stack builds the Cartesian tree. At each node the dynamic program represents an ordered forest by its two boundary counts and its number of middle roots.
2. **Recover many root counts at once.** On a heavy chain, a sequence of transitions maps a root count $m$ to $Qm+\delta$. Weight ratios bound the useful multipliers within a group to $1,k,k^2$. Terminal capacity can reduce this set further. Across groups, only $Q=1$ is needed for the high rows.
3. **Use discrete convexity.** Within a residue class modulo $k-1$, the forest cost is convex. Lower hulls and Minkowski sums combine transitions with terminal costs. A single sweep recovers each requested value exactly.
4. **Schedule by weight.** Weighted splits limit how often each part of the chain is processed. Contributions from light subtrees telescope across chains. Consuming prefix tables from right to left keeps live space linear.

**Dependence on arity.** With direct addressing, cost evaluation takes $O(k^{12} n\log(n+1))$ time and $O(k^{12} n)$ live cells. Let $L=k^e(k-1)$ for $e\le 2$. A dense summary has $k^4(e+1)L$ slots. Composition tries at most $k^6 L^2(e+1)(e+2)/2$ compatible bucket pairs. At $e=2$ this gives $3k^6(k-1)$ slots and up to $6k^{10}(k-1)^2$ pairs. The $O(k^2)$ factor in the prefix budget applies only to prefix processing. Section 6.5 accounts for sparse Python dictionaries, including a conservative $O(k^{17}n\log(n+1))$ time bound with linear probing cost per lookup. Reducing the number of endpoint pairs and residue classes is an open optimization.

For a single valley, merging the two sorted arms supplies a Huffman queue. The deepest leaves can be grouped into consecutive blocks of $k$ while preserving the original order. This makes the unconstrained Huffman cost attainable by an alphabetic tree. Use `solve(a, k, use_valley=False)` to run the general algorithm on the same input.

## Lean 4 verification

The project pins Lean 4.37.1 and uses the Lean standard distribution.

```bash
cd lean_proof
lake build
lake env lean --stdin <<'LEAN'
import KaryAlphabetic
open KaryAlphabetic.V6
#eval solveV6 [3,5,1,2,6] 3
#print axioms solveV6_correct
LEAN
```

[The main theorem](lean_proof/KaryAlphabetic/V6/V6Algo.lean) states that for $k\ge3$, `solveV6 xs k = some c ↔ Best xs k c`. [Best](lean_proof/KaryAlphabetic/V6/Optimal.lean) requires a full ordered tree with precisely these leaves and cost $c$, and proves that every such tree costs at least $c$.

[Complexity.lean](lean_proof/KaryAlphabetic/V6/Complexity.lean) bounds the work of weighted splits, recursive prefix requests and live subtree sizes. [Queue.lean](lean_proof/KaryAlphabetic/V6/Queue.lean) proves a linear queue-work bound. The [proof guide](lean_proof/README.md) maps the remaining results to their modules.

[Steps.lean](lean_proof/KaryAlphabetic/V6/Steps.lean) proves that four instrumented primitives return the same results as `bucketLowerHull`, `minkGo`, `sweepHull` and `fastFinish`. Their charges count visits, allocated slots and reserved loop iterations. The report connects these local results to global budgets and assumes constant-time updates of uniquely owned arrays. End-to-end optimality is machine checked for the Lean cost solver. The reconstruction proof is in §6.6.

## Reproduce the comparisons

Run the following from the repository root. [The reference solver](v6/reference.py) uses interval dynamic programming.

```bash
python3 -m v6.check_plan
python3 v6/verify_v6.py
python3 v6/cross_paths.py
python3 v6/stress.py
python3 v6/check_valley.py
python3 v6/check_rules.py
```

Large reference cases use `windows=True`. Section 7.6 derives the leftmost split window for any required forest size by uncrossing two paths with the same number of edges. The smaller cases enumerate all splits.

The [native Lean comparison](v6/lean_e2e.log) matched Python and interval DP on 27,216 calls, including 640 single-valley inputs. The [Python test suite](v6/verify.log) also checked 3,572,409 individual table entries. [bench_v6.py](v6/bench_v6.py) measures general-case performance.

## Citation

codexpaw. (2026). *Optimal Full k-ary Alphabetic Trees and Minimum Cost to Merge Stones* (v1.0.2) [Software and English preprint]. Zenodo. [DOI 10.5281/zenodo.25541940](https://doi.org/10.5281/zenodo.25541940). Previous revision (v1.0.1): [DOI 10.5281/zenodo.25540566](https://doi.org/10.5281/zenodo.25540566).

Earlier software-only archive: [v1.0.0 DOI 10.5281/zenodo.25459634](https://doi.org/10.5281/zenodo.25459634).

[All versions on Zenodo](https://doi.org/10.5281/zenodo.25459633) · [GitHub v1.0.0](https://github.com/codexpaw/optimal-alphabetic-trees-merge-stones/releases/tag/v1.0.0)

## License

[Apache License 2.0](LICENSE) · Copyright 2026 codexpaw
