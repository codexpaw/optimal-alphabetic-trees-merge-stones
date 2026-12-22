# 严格满 k 叉最优字母树与相邻石子合并

**[英文论文 PDF](paper-v6.pdf)** · [LaTeX 源码](paper-v6.tex) · [引用](CITATION.cff)

论文题为 *Near-Linear Exact Optimization of Full k-ary Alphabetic Trees*，完整呈现严格满 k 叉模型、算法证明和 Lean 验证。英文论文与可复现材料随 v1.0.1 归档；当前 v1.0.2 修订完善了 AI 协助披露。

[![DOI v1.0.2](https://zenodo.org/badge/DOI/10.5281/zenodo.25541940.svg)](https://doi.org/10.5281/zenodo.25541940) · [GitHub v1.0.2](https://github.com/codexpaw/optimal-alphabetic-trees-merge-stones/releases/tag/v1.0.2) · 上一归档版 [v1.0.1 · DOI 10.5281/zenodo.25540566](https://doi.org/10.5281/zenodo.25540566)

[English](README.md) · [Python 源码](v6/kary_v6.py) · [Lean 4 证明](lean_proof/README.md) · [完整研究报告](v6/V6_严格满k叉树_nlogn算法与证明.txt)

一排石子，每次选取恰好 $k$ 堆相邻的石子，合并成一堆，费用等于这 $k$ 堆的总重量。怎样选择合并顺序，才能让总代价最低？

本项目求解[力扣 1000 · 合并石头的最低成本](https://leetcode.cn/problems/minimum-cost-to-merge-stones/) 中固定 $k\ge3$ 的情形。通用算法用 $O_k(n\log(n+1))$ 时间和 $O_k(n)$ 空间求出精确最小代价。仓库提供 Python 实现、可执行的 Lean 4 求解器及其最优性证明。

## 从石子合并到最优字母树

以 $k=3$、堆重 `[3, 5, 1, 2, 6]` 为例。第一次合并三堆相邻石子有三种选择。

| 首次合并 | 剩余三堆 | 最后合并 | 总费用 |
| --- | --- | --- | --- |
| 3 + 5 + 1 = 9 | 9, 2, 6 | 17 | 26 |
| 5 + 1 + 2 = 8 | 3, 8, 6 | 17 | **25** |
| 1 + 2 + 6 = 9 | 3, 5, 9 | 17 | 26 |

最优顺序对应下面这棵严格满三叉树。

```text
          17
        /  |  \
       3   8   6
          /|\
         5 1 2
```

每次合并产生一个恰有 $k$ 个孩子的内部节点。相邻条件保证从左到右读取叶子，得到的恰是原序列。第 $i$ 片叶子的权重 $w_i$ 在每个祖先处都被计入一次，因此总代价为 $\sum_i w_i d_i$，其中 $d_i$ 是叶深。

这就得到**严格满 k 叉最优字母树**问题。把每个节点的孩子从左到右标为 $0,\ldots,k-1$，根到叶的路径给出保持字典序的前缀码。$k=3$ 时，这也是满三叉树上的最优字母编码问题。

每次合并使堆数减少 $k-1$。非空输入可合为一堆的充要条件为 $n\equiv1\pmod{k-1}$。

## 使用方法

Python 3.10 及以上版本，依赖标准库。在仓库根目录运行以下命令，输出为 `25`。

```bash
echo "3 5 1 2 6" | python3 v6/kary_v6.py 3
```

```python
from v6.kary_v6 import solve

assert solve([3, 5, 1, 2, 6], k=3) == 25
assert solve([2, 1, 4, 3], k=4) == 10
assert solve([3, 2, 4, 1], k=3) == -1
assert solve([7]) == 0
```

`solve(weights, k=3)` 接受非空的非负整数序列。无解时 Python 返回 `-1`，Lean 返回 `none`。设置 `use_valley=False` 可直接调用通用算法。

### 输出最优树和合并顺序

```python
from v6.reconstruct import reconstruct

plan = reconstruct([3, 5, 1, 2, 6], 3)
assert plan.cost == 25
assert plan.depths == [1, 2, 2, 2, 1]
assert plan.merges == [(1, 4), (0, 5)]
```

[重构接口](v6/reconstruct.py)返回最优费用、叶深和后序合并区间，无解时返回 `None`。区间以原序列为准，从零开始，左闭右开。上例先合并中间三堆，再合并整个区间。

插值得到的最优值可能落在凸包边的内部。重构时保存前缀表，在每个分拆处只补算 $1,k,k^2$ 对应的至多三段可达行，再选取达到最优值的转移。固定 $k$ 时，含单谷在内的重构时间和空间均为 $O_k(n\log(n+1))$。证明见报告第 6.6 节，[回放程序](v6/check_plan.py)独立检查合并次序、叶深及费用。

## 算法与复杂度

| 输入 | 时间 | 空间 |
| --- | --- | --- |
| 一般有序权重 | $O_k(n\log(n+1))$ | $O_k(n)$ |
| 单谷序列，含单调和等权序列 | $O(n)$ | $O(n)$ |

固定 $k$，整数运算、比较和数组访问按单位成本计。一般情形的关键是把许多不同根数的最优代价放在一起求。

1. **建立最大笛卡尔树。** 单调栈确定每个区间内最靠左的最大权叶。动态规划用左右边界根数和中间根数描述一片有序森林。
2. **沿重链合并转移。** 一段路径将中间根数 $m$ 映射为 $Qm+\delta$。权重比限制了组内最优路径所需的乘子，只需考虑 $1,k,k^2$。段尾容量还能继续排除不可达的乘子。跨组补高行时只需 $Q=1$。
3. **批量恢复最优值。** 固定模 $k-1$ 的余数后，森林代价具有离散凸性。利用下凸包和闵可夫斯基和合成路径与段尾代价，一次扫描即可恢复整段所需的值。
4. **按权重分治。** 组内和组间都按加权中位点切分。轻子树上的对数项在全树求和时相消，前缀表从右向左依次使用和释放。

单谷序列先非增后非减。从谷底向两边取叶权，可得到两个有序流。将它们与已合并节点的队列一起处理，得到满 $k$ 叉 Huffman 代价。最深的叶子可以连续分组，逐层收缩后仍保持原有叶序，因此这个代价可由有序树达到。

**分支数的影响**　直接寻址下，求值时间上界为 $O(k^{12} n\log(n+1))$，活跃单元为 $O(k^{12}n)$。令 $L=k^e(k-1)$，$e\le2$。稠密摘要有 $k^4(e+1)L$ 个槽，一次拼接至多尝试 $k^6 L^2(e+1)(e+2)/2$ 对桶。取 $e=2$ 得 $3k^6(k-1)$ 个槽和至多 $6k^{10}(k-1)^2$ 对桶。前缀预算中的 $k^2$ 只乘前缀工作。报告第 6.5 节还给出 Python 稀疏字典按线性探测收费的保守时间界 $O(k^{17}n\log(n+1))$。进一步的优化方向是减少端点枚举和余数分类。

## Lean 4 形式化验证

项目固定使用 Lean 4.37.1。在仓库根目录执行以下命令。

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

[主定理](lean_proof/KaryAlphabetic/V6/V6Algo.lean)为 `solveV6 xs k = some c ↔ Best xs k c`。对任意 $k\ge3$，[Best](lean_proof/KaryAlphabetic/V6/Optimal.lean) 要求存在一棵叶序恰为输入、总代价为 $c$ 的严格满树，并且所有满足条件的树的代价均至少为 $c$。

[复杂度证明](lean_proof/KaryAlphabetic/V6/Complexity.lean)给出加权分拆总量、递归前缀请求量及活跃子树规模的上界。[队列证明](lean_proof/KaryAlphabetic/V6/Queue.lean)给出单谷算法的线性队列工作量界。完整推导见[研究报告](v6/V6_严格满k叉树_nlogn算法与证明.txt)第 4 至 7 节。

[Steps.lean](lean_proof/KaryAlphabetic/V6/Steps.lean) 证明四个带计数版本与 `bucketLowerHull`、`minkGo`、`sweepHull`、`fastFinish` 返回值相同，并界定访问次数、分配槽数及循环预算。局部计数与全局预算的衔接见报告第六节，独占数组更新按常数时间计。Lean 已机器验证可执行求值器的最优性，树重构采用第 6.6 节的数学证明。

## 复核结果

[原生 Lean 验证记录](v6/lean_e2e.log)涵盖 27,216 次求值，结果与 Python 及独立区间动态规划一致。[Python 测试](v6/verify.log)还逐项核验了 3,572,409 个表格位置。在仓库根目录可分别运行以下测试。

```bash
python3 -m v6.check_plan
python3 v6/verify_v6.py
python3 v6/cross_paths.py
python3 v6/stress.py
python3 v6/check_valley.py
python3 v6/check_rules.py
```

大样例的区间对拍启用 `windows=True`。报告第 7.6 节通过交换等边数分割路径的后缀，将单树四边形不等式推广到森林，推出最左最优分点的窗口。小样例枚举所有合法分点。

## 引用方式

codexpaw. (2026). *Optimal Full k-ary Alphabetic Trees and Minimum Cost to Merge Stones* (v1.0.2) [Software and English preprint]. Zenodo. [DOI 10.5281/zenodo.25541940](https://doi.org/10.5281/zenodo.25541940). Previous revision (v1.0.1): [DOI 10.5281/zenodo.25540566](https://doi.org/10.5281/zenodo.25540566).

原始软件归档：[v1.0.0 DOI 10.5281/zenodo.25459634](https://doi.org/10.5281/zenodo.25459634)。

[Zenodo 全部版本](https://doi.org/10.5281/zenodo.25459633) · [GitHub v1.0.0](https://github.com/codexpaw/optimal-alphabetic-trees-merge-stones/releases/tag/v1.0.0)

## 许可证

[Apache License 2.0](LICENSE) · Copyright 2026 codexpaw
