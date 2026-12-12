# 21 点计算的数据来源与复核 / Data provenance

在仓库根目录执行 `python3 verify.py --sources` 即可离线重建 [inputs.json](inputs.json) 的全部 55 项。此步骤只使用下列两份原始数据和论文中的一个整数。它不会读取 W20、W21、21 点偏序总数或拓扑总数。完整的 `python3 verify.py` 也会先做这项核对，再使用重建的数组。

## 逐项核对 25 个数值条件

使用 Lean 4.19.0 和 Python 3.10 以上版本，在仓库根目录执行

```sh
lake build
python3 verify.py --sources
lake env lean --run CheckTables.lean report inputs.json W21.tsv
```

第二步从文献数据重建低阶输入，第三步把重建过的数组及轮图表与 [StirlingInputs.totals](StirlingInputs.lean) 的三组目标值逐项核对。报告按下列顺序打印。

| 报告中的行 | 来源 | 如何复核 |
|---|---|---|
| `T(9)` 到 `T(20)` | 从 [inputs.json](inputs.json) 第一个数组的偏序数作斯特林变换 | [CheckTables.auditLower](CheckTables.lean) 先比对 `Arithmetic.prior`，再用数组重算 12 个拓扑数并比对 `StirlingInputs.table`。9 至 18 点可分别对照 [OEIS A000798](https://oeis.org/A000798) 的拓扑数和 [A001035](https://oeis.org/A001035) 的偏序数。19、20 点见下方两篇论文。 |
| `G(6,15)` 到 `G(15,6)` | [ayala_d_histograms.txt](ayala_d_histograms.txt) 中 6 到 15 点的下闭集数分布 | 对每个 $m$ 按下文公式取 $k=21-m$，与第三个数组及 `Arithmetic.g21` 核对。例如 $G(6,15)=1979766486751829839307362678$。 |
| `A2`、`A3`、`A4` | 本项目 [W21.tsv](W21.tsv) 中的 11,845 个轮图代表 | 展开旋转和反射，核对 134,596 个有序七元组的覆盖与权重，按[反链公式](wheel.md)求和，再比对 `Arithmetic.a2`、`a3`、`a4`。 |

报告成功表明所给数据与目标数值相符。要进一步核实图计数，可用下列命令从 [W21.in](W21.in) 的七列组大小重新计算。这一步可能耗时很长。标量程序使用支持 128 位整数的 GCC，并在遇到完整双向团时复用较小的已知偏序数。

```sh
g++ -std=c++17 -O3 -DFBITS=22 scalar.cpp -o scalar
./scalar < W21.in > mine21.tsv
python3 verify.py --full21 mine21.tsv
```

## 引用与许可

Rafael Ayala, [*The number of labeled partial orders and topologies on 19 points*](https://arxiv.org/abs/2606.31526), 2026. 摘要列出 $P(19)$ 和 $T(19)$。脚本从下列公开数据重建数值，无需在线读取 OEIS。

The two files below are data by **Rafael Ayala**, from [posets-and-topologies-19, commit 704b5ea](https://github.com/Rafael-Ayala/posets-and-topologies-19/tree/704b5eab45ded166ed8fbfa4ed3de81b5eed5ee5/data). They are redistributed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) according to the [original data license](https://github.com/Rafael-Ayala/posets-and-topologies-19/blob/704b5eab45ded166ed8fbfa4ed3de81b5eed5ee5/data/LICENSE.txt). Both files have been renamed. Their contents are unchanged. The derived arrays and verification code are produced separately in this project.

| 上游原文件 | 仓库内副本 | Git blob |
|---|---|---|
| [data/d_histograms.txt](https://github.com/Rafael-Ayala/posets-and-topologies-19/blob/704b5eab45ded166ed8fbfa4ed3de81b5eed5ee5/data/d_histograms.txt) | [ayala_d_histograms.txt](ayala_d_histograms.txt) | `ce387213a3b0e2fa13def2ff3b545c700fa45cbd` |
| [data/moments.csv](https://github.com/Rafael-Ayala/posets-and-topologies-19/blob/704b5eab45ded166ed8fbfa4ed3de81b5eed5ee5/data/moments.csv) | [ayala_moments.csv](ayala_moments.csv) | `7dcd2bb771a9079644b42ad7ba7522ede3c62f67` |

Rafael Ayala, [*The number of labeled partial orders and topologies on 20 points*](https://arxiv.org/abs/2612.07927), 2026, [Table 2, p. 13](https://arxiv.org/pdf/2612.07927#page=13). 脚本从该表引用 $G(17,3)=18539029019606797121385291203257246065878$ 来重建 $P(20)$。同表列出的 $P(20)$ 和 $T(20)$ 可供核对。这个三阶矩用于 20 点计算，与上面十个 $G(m,21-m)$ 分开。没有复制该 20 点项目的源码或分块数据。

## 从直方图到低阶输入

记 $H_m(d)$ 为恰有 $d$ 个下闭集的 $m$ 点有标号偏序的数量。对空集取 $H_0(1)=1$。由直方图可算

$$
G(m,k)=\sum_d H_m(d)d^k,\qquad P(m)=G(m,0).
$$

[verify.py](verify.py) 核对每份原始数据的 SHA-256，再对 $0\le m\le15$、$0\le k\le4$ 比较直方图和矩表。矩表另提供 $G(16,3)$ 和 $G(16,4)$。结合论文中的 $G(17,3)$，可以逐阶恢复 $P(16)$ 到 $P(20)$。

具体而言，对 $n=16,\ldots,20$，从 $k=n$ 递减到 $k=3$，按标记极小元的双计数反解每层，最后加上前两层。

$$
L(n,k)=\binom nk G(n-k,k)-\sum_{j=k+1}^n \binom jk L(n,j),
\qquad
P(n)=\left(n+\binom n2\right)P(n-1)+\sum_{k=3}^n L(n,k).
$$

这给出 21 个偏序数、18 个 $G_{20}[m]=G(m,20-m)$ 和 16 个 $G_{21}[m]=G(m,21-m)$。仓库以 [inputs.json](inputs.json) 作为对照。20 点轮图复算另行核对 $P(20)$。

## Lean 证明边界

[Cited.lean](Cited.lean) 的 `T21.Cited.totals` 区分两组前提。

- `LowerCounts` 引用低阶数据所给出的 12 个偏序数和 10 个下闭集矩。更小的有关数值已由 Lean 直接证明。上述 Python 核对能重建这些数值，并未重新枚举 Ayala 的原始偏序。
- `WheelChecks` 是本项目 3 个加权轮图求和的目标，涉及实际图计数。验证脚本对 W21 的四元反链使用轨道和固定标签两种方法求和，两者共享同一张表。

`T21.Cited.equivalent` 证明两组条件合起来等价于 [Bridge.RequiredInputs](Bridge.lean)。[StirlingInputs.equivalent](StirlingInputs.lean) 证明用 12 个拓扑数替换这 12 个偏序数后仍然等价。引用文献、核对表格与复算程序都不会自动生成这些条件的 Lean 证明。完整 21 点十进制整数仍待无条件证明。通用算法的正确性不依赖这些外部数字，详见[证明指南](PROOF.md)。
