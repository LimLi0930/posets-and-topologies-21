# 从开集公理到可执行递推

## 哪些结论已经证明

对有标号的有限集，$T(n)$ 数的是不同的开集族。$P(n)$ 数的是偏序，$S(n,k)$ 数的是把 $n$ 个标签划分为 $k$ 个非空块的方式。空集也在范围内。

$$
T(n)=\sum_{k=0}^n S(n,k)P(k).
$$

Lean 内核已经证明两个可执行算法对每个自然数 $n$ 都返回这个数学定义下的 $T(n)$。两条路线共享斯特林变换与删点定理。两者都只接收自然数 $n$，都不读取表格。

- [Executable.correct](Executable.lean) 直接在完全可选图上递归删点。
- [Reduction.correct](Reduction.lean) 按极小元数分层。前两层复用小一阶的偏序数，第 3 至 5 层使用少三个点的轮图，后续各层使用下闭集矩。`Reduction.independent` 证明两个算法的输出相同。

`Reduction.twenty_one` 给出 21 点实际基数等于程序返回值的无条件定理。把该返回值进一步认定为仓库列出的十进制整数，还需要完成大规模数值验证。`Bridge.actual_totals_of_inputs` 明列了这一结论的前提。

### 已由内核核验的具体数字

| 标签数 $n$ | 偏序数 $P(n)$ | 拓扑数 $T(n)$ |
|---:|---:|---:|
| 0 | 1 | 1 |
| 1 | 1 | 1 |
| 2 | 3 | 4 |
| 3 | 19 | 29 |
| 4 | 219 | 355 |
| 5 | 4,231 | 6,942 |
| 6 | 130,023 | 209,527 |
| 7 | 6,129,859 | 9,535,241 |
| 8 | 431,723,379 | 642,779,354 |

在 21 点本身，[HighLayers.six](HighLayers.lean) 已无条件证明如下六层。$L(n,k)$ 表示恰有 $k$ 个极小元的有标号偏序数。

| $k$ | $L(21,k)$ |
|---:|---:|
| 16 | 30662583797614139558032822515 |
| 17 | 1942440557714773400302515 |
| 18 | 24799482103917642870 |
| 19 | 58212069872670 |
| 20 | 22020075 |
| 21 | 1 |

[Rows.lean](Rows.lean) 对 W21 中 7 个代表和 W20 中 8 个代表的数值给出独立证明。定理名的后缀是原 TSV 的行号，从 1 开始。例如 [W21 第 2340 行](W21.tsv#L2340) 的中心为空，三个互不相邻的外圈组各有 6 个点。由 [Disjoint.odd_count](Disjoint.lean) 分解为 $P(6)^3=2198166306322167$。这些定理写明了各组大小和具体数值。TSV 文件仍由独立的运行时程序读取。

## 证明路线

| 数学步骤 | 对应文件与核验内容 |
|---|---|
| 拓扑、预序、划分 | [Topology](Topology.lean) 从开集公理出发，构造有限拓扑与预序的双射。[Partition](Partition.lean) 取拓扑不可区分关系的商，得到块上的偏序。 |
| 斯特林变换 | [Transform](Transform.lean) 按块数分组。[StirlingProof](StirlingProof.lean) 证明加入新标签的递推，核对 21 点用到的全部系数。 |
| 可选图与删点 | [General](General.lean)、[Pivot](Pivot.lean) 连接偏序、严格偏序与图的合法选边。[VerifiedCounts](VerifiedCounts.lean) 将所有递归步骤实现为终止程序，证明 `solve_correct` 和 `compute_correct`。 |
| 极小元与反链 | [Minima](Minima.lean)、[FirstLayers](FirstLayers.lean)、[Antichains](Antichains.lean) 证明固定标签双射和 $(k+1)L(n+1,k+1)=(n+1)A_k(n)$。$A_k(n)$ 是所有偏序中 $k$ 元反链的总数。 |
| 下闭集矩 | [Marked](Marked.lean) 用两种方式数标记极小元的偏序。[MomentInputs](MomentInputs.lean)、[MomentFast](MomentFast.lean)、[MomentFive](MomentFive.lean) 核验 0 至 5 点用到的矩。[HighLayers](HighLayers.lean) 证明逐层反解的正确性。 |
| 七色轮图 | [Colors](Colors.lean) 从固定不可比点对得到七色。[Rotation](Rotation.lean) 证明切口取补反向、轮图的区间性质和旋转反射保值。[GroupSizes](GroupSizes.lean) 表明计数只依赖七组大小。 |
| 三个反链总数 | [Wheels](Wheels.lean) 数二元反链。[WheelTriples](WheelTriples.lean)、[WheelWeights](WheelWeights.lean) 按指定第三点或中心大小数三元反链。[WheelFour](WheelFour.lean) 把实际严格偏序与 [Anchor](Anchor.lean) 的符号矩阵对应起来，用固定四标签的加倍权重数四元反链。 |
| 归并 | [Multinomial](Multinomial.lean) 证明每个有序七元组的多项式系数。[WheelSum](WheelSum.lean) 证明总权重为 $7^n$ 和二元反链的按组求和公式。[TupleSums](TupleSums.lean) 将三元、四元反链按组求和，其中四元项先固定两个有序颜色，再按其余 16 个点的组大小求和。 |
| 精确整数 | [Arithmetic](Arithmetic.lean) 给出分层方程的唯一解。[Bridge](Bridge.lean) 把实际基数连接到这些方程。[Crosscheck](Crosscheck.lean) 证明可用另三个下闭集矩替代三个反链数。 |

## 斯特林反演能确定什么

由于 $S(n,n)=1$，把最后一项单独取出，得到 [Bridge.split_last](Bridge.lean) 的等式

$$
T(n)=P(n)+\sum_{k=0}^{n-1} S(n,k)P(k).
$$

例如，0 到 8 点的偏序数已经证明。它们在第 9 行的贡献是 $18\,749\,246\,912$。给定 $T(9)=63\,260\,289\,423$，减去这部分便得到 $P(9)=44\,511\,042\,511$。再用这个值处理第 10 行，一直算到第 20 行。

[StirlingInputs.lean](StirlingInputs.lean) 把上述过程分为几个可分别审查的结论。

| 定理 | 前提与结论 |
|---|---|
| `numeric` | `decide` 核对两张整数表的 12 个算术等式。这里还没有把表中数值认定为实际基数。 |
| `step`、`recover` | 消去两边相同的低阶贡献，再用强归纳从 12 个拓扑数恢复 0 到 20 点的偏序数。 |
| `past_iff` | `PastT ↔ PastP`。两边分别断言 9 到 20 点的实际拓扑数或偏序数与对应表格一致。 |
| `difference21`、`targets_iff` | 假设 `PastT`，得到 $T(21)-P(21)=499565453958384831854545458848750937008165748$，从而两个 21 点目标等价。要确定总数还需算出其中一个目标。 |

## 21 点整数还需要哪些证明

[StirlingInputs.totals](StirlingInputs.lean) 选用低阶拓扑数。[Cited.totals](Cited.lean) 选用低阶偏序数。两者都保留 10 个下闭集矩和 3 个轮图加权和。`StirlingInputs.equivalent` 与 `Cited.equivalent` 分别证明这两种前提都等价于 [Bridge.RequiredInputs](Bridge.lean) 的 **25 个数值等式**。这是这条证明路线的一组充分条件，其他路线可以选用不同的输入。

| 对象 | 待证的范围 | 项数 |
|---|---|---:|
| 低阶总数 | $T(9),\ldots,T(20)$ 与 `StirlingInputs.table` 一致，或等价地，$P(9),\ldots,P(20)$ 与 `Arithmetic.prior` 一致 | 12 |
| 下闭集矩 | $G_{21}[m]=\sum_{\lvert Q\rvert=m}d(Q)^{21-m}$ 与 `g21` 一致，$6\le m\le15$，$d(Q)$ 是下闭集数 | 10 |
| 反链总数 | $A_2(20), A_3(20), A_4(20)$ 分别与 `a2`、`a3`、`a4` 一致 | 3 |

这里 $P(m)$ 只数偏序的个数。下闭集矩还要知道这些偏序各有多少个下闭集，反链总数则要按每个偏序中的反链出现次数求和。斯特林反演只处理第一行。定理里的 `ms` 和 `ts` 是有限枚举，[WheelSum.profiles](WheelSum.lean) 已证明它们存在。给定枚举后，三项加权和仍需证明。

[Crosscheck.equivalent](Crosscheck.lean) 证明上述条件等价于核验 12 个偏序数和 $6\le m\le18$ 的 13 个下闭集矩。这是同一组任务的另一种表达，验证其中一条路线就足够了。16 至 18 点的矩在这里是待核验的目标值。

采用轮图路线时，未归并的 18 个标签已有 $7^{18}=1,628,413,597,910,449$ 种着色。按组大小和二面体对称归并之后，[W21.tsv](W21.tsv) 有 11,845 个代表。完整的表格证明还需覆盖其余代表，证明文件中的代表恰好覆盖所有轨道，并把实际表格求和接到定理上。辅助程序能检查轨道覆盖、权重和总和。它不产生这些证明。

## 怎样复核

在仓库根目录用 Lean 4.19.0 执行下列命令。只依赖 Lean 自带的库，完整构建需要几分钟和数 GB 内存。

```sh
lake build
lake env lean Audit.lean
python3 verify.py --sources
lake env lean --run CheckTables.lean report inputs.json W21.tsv
lake env lean --run CheckTables.lean W20.tsv W21.tsv
python3 verify.py
```

[Audit.lean](Audit.lean) 打印主要定理的类型、前提结构和公理依赖。一个定理所需的形参不会出现在 `#print axioms` 的列表里，核查时要同时看类型。仓库的 CI 只允许 `propext`、`Classical.choice` 和 `Quot.sound` 三项标准依赖。

在输出中查找 `T21.StirlingInputs.totals`，可看到 `ht`、`g`、`w` 三个证明参数。它们依次对应上表三行。[复核报告](SOURCES.md)打印每一项的计算值。要得到无条件的十进制结果，还需要为这些等式提供内核接受的证明，或用其他证明直接确定总数。

### 复现计算证书

[Replay](Replay.lean) 逐支核验共享子图，包含漏支、多支、错误子图、错误叶值、引用越界的拒绝测试。[SymReplay](SymReplay.lean) 还核查每个标签置换及逆映射和全部邻接项。[SplitReplay](SplitReplay.lean) 分批核验八点证书的 213 个节点和 5,574 条引用。每一批在内核中核验，再由证明拼接。

可在仓库根目录运行 `python3 generate_counts.py 8` 重建 [Eight.lean](Eight.lean) 的候选证书，数字换成 6 或 7 可重建相应文件。生成器只输出文本，是否接受由 Lean 内核决定。三位编码支持一次重标号至多 8 个剩余顶点，更大的子图需要扩展证书格式或使用另外的归约。
