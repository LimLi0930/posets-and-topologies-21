# 用可选关系图计算偏序数

给定顶点集 $V$，已知全部强制比较 $F$ 和容许比较 $S$。把自环算入 $S$ 以便表述。假设 $S$ 自反且传递，$F$ 无环且
$$
S F S\subseteq F\subseteq S .
$$
这里相乘是关系复合。任务是求严格偏序 $P$ 的个数，要求 $F\subseteq P\subseteq S$。

## 只保留可选的有向弧

置 $R=S\setminus (F\cup\Delta)$，$\Delta$ 为全部自环。把 $P=F\cup T$ 代入传递性可见，只需在 $R$ 中选 $T$，满足

- 不同时选互反的两弧。
- 若 $i\to j,j\to k$ 都选了，且 $i\to k$ 是可选弧，就必须选 $i\to k$。

第一条保证 $i\ne k$。第二条的充分性来自 $S$ 传递，所以缺失的长弧已经是强制弧。凡路径中使用了任一强制弧，结果也已由 $S F S\subseteq F$ 保证。由此得到的个数只依赖 $R$，记作 $C(R)$。

任选一个顶点 $x$，设 $L=R^-(x),M=R^+(x)$。枚举 $D\subseteq L,U\subseteq M$ 满足 $D\cap U=\varnothing$，作为本轮选中的入邻居与出邻居。在 $R$ 删掉 $x$ 后，再删下列矩形内的弧
$$
D\times U,\qquad (L\setminus D)\times D,\qquad U\times(M\setminus U).
$$
余图记作 $R_{D,U}$。第一块选中，后两块不选，其余仍然可选。递推式为
$$
C(R)=\sum_{D,U} C(R_{D,U}),\qquad C(\varnothing)=1.
$$

为严格证明递归正确，把 $x$ 处原先的强制入、出邻居记为 $D_0,U_0$，并置 $D'=D\cup D_0, U'=U\cup U_0$。由于 $SFS\subseteq F$，$D'\cap U'=\varnothing$。从 $S$（去掉 $x$）中只保留满足两条蕴涵的 $(i,j)$，得 $S'$。
$$
j\in D'\Longrightarrow i\in D',\qquad i\in U'\Longrightarrow j\in U'.
$$
$S'$ 仍自反且传递。把 $F$ 限于其余顶点并补入 $D'\times U'$ 得 $F'$。原强制弧由吸收律保证上述两条蕴涵，补入的弧由经 $x$ 的路径保证在 $S$ 中，且满足两条蕴涵。因此 $F'\subseteq S'$，并且 $S'F'S'\subseteq F'$。无自环和传递性保证无环。含 $D_0$ 或 $U_0$ 的新增强制弧其实都已存在，违反蕴涵的可选弧也只能出现在上述后两个矩形内。故可选图恰为 $R_{D,U}$，递归不会漏计或重复。

