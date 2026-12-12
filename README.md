# 21 点有标号拓扑计数

**Labeled posets and topologies on 21 points**

The computation gives **11642965089261732001208612355365207830684090459** topologies on a fixed set of 21 labels. The corresponding number of labeled partial orders is **11143399635303347169354066896516456893675924711**.

Run `python3 verify.py` with Python 3.10+ to reproduce the totals offline. The script first reconstructs the lower-order inputs from [Rafael Ayala’s published data](SOURCES.md) and then checks the project’s wheel sums. The full set of 11,845 graph counts for 21 points still needs independent verification.

在固定的 21 个不同标签上计数。交换两个标签后得到的不同开集族分别计数。

| 计数对象 | 完整整数 |
|---|---:|
| 偏序，等价于 T₀ 拓扑 | 11143399635303347169354066896516456893675924711 |
| 含不可区分点的拓扑 | 499565453958384831854545458848750937008165748 |
| 全部拓扑 | **11642965089261732001208612355365207830684090459** |

这是一次计算结果，尚待外部独立复算。未作首创性或世界纪录认定。

## Lean 4 形式化证明

在仓库根目录使用 Lean 4.19.0，版本由 [lean-toolchain](lean-toolchain) 指定。只需 Lean 自带的库。两个原始 ZIP 保留发布时的内容，Lean 文件请从本仓库获取。

```sh
lake build
lake env lean Audit.lean
lake env lean --run CheckTables.lean W20.tsv W21.tsv
```

第一条命令构建 [T21.lean](T21.lean) 导入的证明模块。第二条通过 [Audit.lean](Audit.lean) 显示主要结论及其依赖的公理。

| 模块 | Lean 内核核验的结论 |
|---|---|
| [Minima.lean](Minima.lean) · `fixedLabels` | 给定标签，恰有指定的 $k$ 个极小元的偏序，与少一个点、指定的 $k-1$ 个标签构成反链的偏序一一对应。 |
| [Anchor.lean](Anchor.lean) · `fixed_four` | 对固定的四个标签，在每个有标号偏序恰好出现一次时，五点换锚使 12 个有序点对的权之和等于反链出现次数的 12 倍。代码将权乘二以使用整数，对应系数为 24。 |
| [Pivot.lean](Pivot.lean) · `finite_deletion` | 删点与还原互逆。对有限区间的可选图，原计数等于各合法分支的子图计数之和。 |
| [Arithmetic.lean](Arithmetic.lean) · `totals21_of_equations` | 给定低阶数值、反链总数和 `Equations21` 中的分层与汇总方程，21 点偏序数和拓扑数唯一确定，等于本页列出的整数。 |

### 从拓扑定义出发的证明

**任意有限点数的计数算法已有 Lean 证明。** [直接删点法](Executable.lean) 与 [极小元分层法](Reduction.lean) 从同一开集公理出发，两个程序都只以点数 $n$ 为输入。`Reduction.correct` 证明分层程序的结果恰为 $T(n)$，涵盖 21 点。[中文证明指南](PROOF.md) 列出了主要定理、证书和复核方式。

Lean 内核已无条件核验 $0\le n\le 8$ 的具体整数，包括 $P(8)=431723379$、$T(8)=642779354$。对 21 点，[最后六层](HighLayers.lean) 和 [7 个独立轮图代表](Rows.lean) 的具体计数也已通过内核检查。

### 21 点的形式化归约与验证边界

**已知 1 到 20 点的拓扑数，可以算出 21 点上有多少个拓扑含不可区分的点。** 把不可区分的点分到同一块，每个这样的拓扑就对应一个至多含 20 块的划分和块上的一个偏序。还要计入所有点都能区分的情形，这一项恰好是 $P(21)$。由于 8 点及以下的数值已有证明，[StirlingInputs.difference21](StirlingInputs.lean) 只需给定 $T(9)$ 到 $T(20)$ 即可推出

$$
T(21)=P(21)+499565453958384831854545458848750937008165748.
$$

**Lean 对两个 21 点整数的证明仍有前提。** [StirlingInputs.totals](StirlingInputs.lean) 把当前轮图路线的前提列为三组共 25 个数值等式。

| 待核验的量 | 项数 | 数据来源与核对方式 |
|---|---:|---|
| 低阶拓扑数 $T(9)$ 至 $T(20)$ | 12 | 用低阶偏序数作斯特林变换。9 至 18 点可对照 [OEIS A000798](https://oeis.org/A000798)，19、20 点可对照 Ayala 的 [19 点论文](https://arxiv.org/abs/2606.31526)和 [20 点论文表 2](https://arxiv.org/pdf/2612.07927#page=13)。 |
| 下闭集矩 $G(m,21-m)$，$6\le m\le15$ | 10 | 从 [Ayala 的直方图](SOURCES.md)逐项计算。它们给出按极小元个数分层时所需的额外信息。 |
| 20 点偏序中的反链总数 $A_2,A_3,A_4$ | 3 | 本项目用 [W21.tsv](W21.tsv) 加权求和，分别用于 21 点恰有 3、4、5 个极小元的情形。 |

[StirlingInputs.past_iff](StirlingInputs.lean) 证明第一行可以换成 [Cited.totals](Cited.lean) 的 12 个低阶偏序数，**两套总数只取一套**。其余 13 项仍需核验。推导见[证明指南](PROOF.md)，数据来源和逐项复核方法见[来源说明](SOURCES.md)。

### 数据核验

完成 `lake build` 后，在仓库根目录运行下面两条命令，可从文献数据重建低阶输入，再逐项打印并核对上述 25 个目标值。

```sh
python3 verify.py --sources
lake env lean --run CheckTables.lean report inputs.json W21.tsv
```

要同时核对 20 和 21 点的轮图，运行 `lake env lean --run CheckTables.lean W20.tsv W21.tsv`。[CheckTables.lean](CheckTables.lean) 读取两张表共 20,770 行，检查二面体轨道的覆盖与互斥、计数范围、多项式系数之和以及六个反链总数。成功时最后一行是 `Both tables match all six antichain inputs.`。

两张表的运行时核验以提供的图计数为输入。要验证完整的 21 点整数，还需对大规模计数给出可由内核复核的证书或其他证明。C++ 实现未作形式化验证。

**Scope in English.** Lean proves that two executable algorithms count labeled topologies for every finite size, starting from the open-set axioms. Exact counts through eight labels, the top six layers at 21 labels and seven individual W21 entries have unconditional proofs. The decimal totals for 21 labels remain conditional on [25 numerical equalities](PROOF.md). [Stirling inversion](StirlingInputs.lean) lets us use either the 12 topology counts or the 12 poset counts for sizes 9 through 20. The current reduction also uses ten ideal moments and three weighted wheel sums. The runtime report checks these values against the supplied data.

## 下载与复核材料

- [精简包 T21.zip](T21.zip?raw=true) 包含源码、证明、计数表和验证程序。也可直接在本仓库根目录运行验证程序。
- [完整研究包 T21-research.zip](T21-research.zip?raw=true) 包含各条计算路线、分项数据、推导和交叉验证记录。解压后请先读根目录的 README。
- [SHA256SUMS](SHA256SUMS) 列出仓库文件和两个原始压缩包的校验值。

## 立即复核

仓库根目录下的脚本只需要 Python 3.10 以上版本和标准库。保留断言，使用 `python3 verify.py --sources` 可单独复算 [55 个低阶输入](SOURCES.md)。两个原始 ZIP 保留旧版复核入口。下列命令在仓库或精简包中都适用。

```sh
python3 verify.py
```

应得到 [result.txt](result.txt) 中的结果。脚本从 [W20.tsv](W20.tsv) 和 [W21.tsv](W21.tsv) 重新求和。表中每行前七个数依次是中心与六个外圈组的大小，末项为固定分组的可选图计数。两张表分别有 8,925 和 11,845 个代表。展开所有旋转和反射后，脚本逐个检查有序分组是否完整、重叠项是否一致、各步除法是否整除，再检查 20 点已知总数、21 点独立同余和上下界。仓库版还会用固定四标签的公式另算一次 21 点所需的四元反链总数。上述核对共用表格中的图计数。

## 怎样从头重算图表

两份独立可编译的 C++ 源文件采用同一删点递推。标量版使用支持 128 位整数的 GCC。先抽查 124 行并验证结果，已在本次计算中运行通过。

```sh
g++ -std=c++17 -O3 -DFBITS=22 scalar.cpp -o scalar
./scalar < sample.in > mine.tsv
python3 verify.py mine.tsv
```

支持 AVX-512 VPOPCNTDQ 和 BMI2 的 x86-64 机器可用共享缓存版，以下配置需约 3.4 GiB 的缓存和额外运行空间。完整重算可能很久。各行输出顺序取决于并行调度。

```sh
g++ -std=c++17 -O3 -march=native -pthread -DPBITS=25 -DFBITS=22 parallel.cpp -o parallel
./parallel 8 < W21.in > mine21.tsv 2> mine21.log
python3 verify.py --full21 mine21.tsv
```

也可以用标量版读取同一份 W21.in，或将 W20.in 作为输入，用 `--full20` 核验。每个求值程序只读取七列组大小，内含已知较小规模偏序数以处理完整双向团，无需读取 W21.tsv。输入按行划分即可并行和断点续算。两份 C++ 源码为直接重算入口。本次生成表格还使用了矩阵求和、等价变换与有理数消元等加速方法，相关细节收录在完整研究包。

## 数学说明

- [反链与轮图公式](wheel.md) 把 21 点问题化为 18 点图计数。
- [可选弧递推](intervals.md)、[切口翻转](rotation.md) 和 [图缓存](graph_notes.md) 说明如何计算每行。
- [时间和空间](complexity.md) 证明完整记忆化的删点递推上界为 $2^{N^2/8+o(N^2)}$，并给出固定删点次序下的匹配例子。工作程序设置了有限缓存，可能重复展开同一图。

## 从偏序到拓扑

每个有限拓扑的特化预序将拓扑不可区分的点分成等价类，商集上形成偏序。反向给出一个集合划分及其各块间的偏序，取上闭集的原像即可唯一确定拓扑。若 $P(j)$ 为有标号偏序数，$S(N,j)$ 为第二类斯特林数，则
$$
T(N)=\sum_{j=0}^{N} S(N,j)P(j).
$$

[inputs.json](inputs.json) 中的三个数组依次为 $P(0),\ldots,P(20)$、$G_{20}$ 和 $G_{21}$。两个矩数组分别收录到下标 17 和 15。令 $d(Q)$ 表示下闭集数，$G_N[m]=\sum_{|Q|=m}d(Q)^{N-m}$。该量计数指定 $N-m$ 个极小元且允许更多极小元的偏序。于是对于 $k\ge6$，按额外极小元作容斥可得
$$
L(N,k)=\binom Nk\sum_{i=0}^{N-k}(-1)^i \binom{N-k}i G_N[N-k-i].
$$

低阶数据由 Rafael Ayala 发布。仓库按 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) 收录 19 点项目的直方图和矩表，并引用 20 点论文表 2 的一个数值。文件来源、许可和推导见 [SOURCES.md](SOURCES.md)。本项目也用轮图方法复算了 20 点结果。
