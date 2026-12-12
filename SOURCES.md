# 低阶数据来源与复核 / Data provenance

在仓库根目录执行 `python3 verify.py --sources` 即可离线重建 [inputs.json](inputs.json) 的全部 55 项。此步骤只使用下列两份原始数据和论文中的一个整数。它不会读取 W20、W21、21 点偏序总数或拓扑总数。完整的 `python3 verify.py` 也会先做这项核对，再使用重建的数组。

## 引用与许可

Rafael Ayala, [*The number of labeled partial orders and topologies on 19 points*](https://arxiv.org/abs/2606.31526), 2026. 关联数列为 OEIS [A001035](https://oeis.org/A001035) 与 [A000798](https://oeis.org/A000798)。

The two files below are data by **Rafael Ayala**, from [posets-and-topologies-19, commit 704b5ea](https://github.com/Rafael-Ayala/posets-and-topologies-19/tree/704b5eab45ded166ed8fbfa4ed3de81b5eed5ee5/data). They are redistributed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) according to the [original data license](https://github.com/Rafael-Ayala/posets-and-topologies-19/blob/704b5eab45ded166ed8fbfa4ed3de81b5eed5ee5/data/LICENSE.txt). Both files have been renamed. Their contents are unchanged. The derived arrays and verification code are produced separately in this project.

| 上游原文件 | 仓库内副本 | Git blob |
|---|---|---|
| [data/d_histograms.txt](https://github.com/Rafael-Ayala/posets-and-topologies-19/blob/704b5eab45ded166ed8fbfa4ed3de81b5eed5ee5/data/d_histograms.txt) | [ayala_d_histograms.txt](ayala_d_histograms.txt) | `ce387213a3b0e2fa13def2ff3b545c700fa45cbd` |
| [data/moments.csv](https://github.com/Rafael-Ayala/posets-and-topologies-19/blob/704b5eab45ded166ed8fbfa4ed3de81b5eed5ee5/data/moments.csv) | [ayala_moments.csv](ayala_moments.csv) | `7dcd2bb771a9079644b42ad7ba7522ede3c62f67` |

Rafael Ayala, [*The number of labeled partial orders and topologies on 20 points*](https://arxiv.org/abs/2612.07927), 2026, [Table 2, p. 13](https://arxiv.org/pdf/2612.07927#page=13). 本项目引用该表的数值 $G(17,3)=18539029019606797121385291203257246065878$。没有复制该 20 点项目的源码或分块数据。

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

`T21.Cited.equivalent` 证明两组条件合起来等价于 [Bridge.RequiredInputs](Bridge.lean)。Lean 内核核验条件推导，完整 21 点十进制整数仍待无条件证明。通用算法的正确性不依赖这些外部数字，详见 [证明指南](PROOF.md)。
