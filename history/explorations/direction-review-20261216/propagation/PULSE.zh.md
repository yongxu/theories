# 隔得越远，影响一定来得越迟吗？

2026-12-15 · [原问与结论](README.zh.md) · [起点](../formed-dependence/return/README.zh.md) · [谁能可靠地传递一位消息](relay/README.zh.md)

同样的一批事，每次添一件。单件都能做，有些能结成一对，结对就停。两对如果有共同的直接前身，起初就有直接作用。现在只改远处一条许可，原先能做的一对，改为不能做。两端照旧按同一规则演化。在我这里，只看本地那一行，能否辨出远处哪件事不能做了？

[FullGrowth](FullGrowth.lean) 的 `full_growth` 给出一族例子。把所有可达状态都列进初表。只有走一步能由列状态到达行状态、且行状态已经终止的地方填 $1/4$，其余填零。每一轮都用当时的表重算往返响应。

$$
K(B)=BB^{\mathsf T}/2,\qquad B_{n+1}=(3I-K(B_n))B_n/2.
$$

取一个未改动的终点 $i$，读 $K(B_n)_{ii}=\tfrac12\sum_j B_n(i,j)^2$，不往表里写东西。对每个自然数 $m$，存在两套这样的生长许可，满足下表全部条件。

| 在同一对输入上比较 | 已证范围 |
| --- | --- |
| 在原表上由 $i$ 到删去的那一行 | 有路，最短路至少 $2^m$ 步 |
| 两表的响应 | 初始都满足 $0\preceq K\preceq I$，以后也保持 |
| 第 $n$ 轮的本地强度，删后减删前 | **每个** $n\ge 4m+9$ 都大于 $1/8$ |
| 各处理点起初只知道自己那一行，每层只与原图邻点交换消息 | 即使只需在这两张表上分别读准到 $1/16$，也至少要 $2^m$ 层 |

[NaturalComparison](NaturalComparison.lean) 按同一份已发生事项把较小系统嵌入较大系统，恰好缺一个状态。最后一项把这个状态放回公共索引并填零。`same_local_row` 和 `full_growth` 证明这样对齐得到的本地读数与在各自完整状态空间中演化相同。误差可取到 $1/16$，因为差距严格大于两倍误差。一次反馈更新允许调用先前形成的一切联系。一层邻点通信的范围则由起点决定。**两种计时在同一次演化上已经分开。** 不能把反馈轮数直接叫作物理时间，也不能把这个例子读成超光速通信。

[SparseGrowth](SparseGrowth.lean) 把两张完整表的行列度数、系数、填零关系和差距放进同一个结论。任给非负整数 $v,b$，都有例子能在第 $n$ 轮分出距离大于 $vn+b$ 的改变。

这是一对许可有别的可能历史。未给出某个主体选择、编码或撤去远端许可的操作。每次观测都要读整行，未把测量和通信折成秒。$m$ 增大时实验规模随之增大。选择的初值、反馈律和连接方式仍需解释。

## 为什么删了一对，本地反而变强

把单件画成点，许可的配对画成边。[构造](ForkedTrack.lean)从一条边开始。每轮取四条并联支路，每条内串接两份上一轮的图，另加三条连接边。再把所得图复制一次，分别在两头跨接两份图。保留近端跨接，远端的那条可保留也可删去。每个顶点都有邻边，因此删后没有单件变成新终点。

[PairGrowth](PairGrowth.lean) 把许可写成向下封闭的集合族。[WholeTable](WholeTable.lean) 逐项核对，完整生长矩阵除了配对行、单件列以外都为零。[Padding](Padding.lean) 与 [PaddedBounds](PaddedBounds.lean) 证明补零、换标号、重算响应、删行和迭代相容，连每一种路长都保留。[PairResult](PairResult.lean) 核对每个原配对行有两个非零项，每列至多五个。这里主动选了这一族图，没有证明一般的生长会选到它。

- 两头都连着时，能找到一组带符号的行系数 $v$，在近端为 1，总平方和至多 5，而 $B^{\mathsf T}v=0$。支路把抵消条件分摊开来，所需平方和不会随长度无限增大。这条约束在每次更新后仍成立，本地强度始终至多 $4/5$。
- 删去远端的连接后，存在列向量 $u$ 使 $Bu$ 恰好只在近端为 1，其余为零。两份图沿层次交替取号就能做到。其代价有上界。第 $4m+9$ 轮起，本地强度至少为 $15/16$。

两条计算见 [PairWitness](PairWitness.lean) 与 [PairSignal](PairSignal.lean)。$u,v$ 用于证明，实际更新只用初表。定量界来自 [Residual](Residual.lean)、[ResidualEstimate](ResidualEstimate.lean) 与 [EndTest](EndTest.lean)。记 $D_n=I-K(B_n)$，初始 $K\preceq I$ 时，

$$
0\preceq D_{n+1}\preceq D_n,\qquad
(9/4)^n\langle Bu,D_n Bu\rangle\le 2\|u\|^2.
$$

[ExcitationCost](ExcitationCost.lean) 还给出反向约束。若两边在第 $m$ 轮某方向的读数相同，后来在一边显著变大，则在变大的一边，要生成该方向中可生成的部分，所需初始平方代价有相应下界。更早的 [Echo](Echo.lean) 保留另一种局部试验，在空列写一项并多更新一次，同一项读到 $5/4-K_{ii}/2$。

## 能不能只靠一条细链做到

[ThinColumns](ThinColumns.lean) 的 `thin_limit` 要求每个非零项为 $1/4$，**每列**至多两个非零项，初始 $K\preceq I$，另有一空列。任意给正阈值，可以统一选一个距离。只要把该距离外的一行乘以 $|s|\le1$，上述回声差在**所有轮次**都低于阈值。证明由 [Spreading](Spreading.lean) 与 [UniformLimit](UniformLimit.lean) 给出。前例限制的是**每行**两个，每列可以到五个。三、四是否足够，不能从这个比较断定。

撤去等权条件，细链也能做到。[PathTable](PathTable.lean) 的原链非零权在 $[1/4,1/2]$ 内，把远端一行减半，邻接与最短距离不变。距离 $0<L\le 2^m$ 时，从第 $3m+17$ 轮起再做同一回声试验，差值大于 $1/32$。见 [PathSignal](PathSignal.lean) 与 [ThresholdPath](ThresholdPath.lean)。因而远端变化能否留下稳定差距，光看图的形状也定不了。

[Persistence](Persistence.lean) 的 `persists_iff` 刻画了其中一侧。对任意一族带观察点的有限表，均满足 $K\preceq I$，下列条件等价。

1. 存在固定正数，使每个轮次都能在族中找到一张表，观察点的 $1-K_{ii}$ 至少有这么大。
2. 存在固定 $\delta>0$，对每个 $\epsilon>0$，族中有表和向量 $v$ 满足 $2v_i-\|v\|^2\ge\delta$ 且 $\|B^{\mathsf T}v\|^2\le\epsilon$。

表可随轮次或精度改变。两条件都只论一侧缺了多少响应。另一侧会不会恢复、能否形成可传的差别，还要另证。

## 沿最快的路，何时第一次能分辨

把更新放宽为 $B\mapsto p(K(B))B$，每次仍重算 $K$。设多项式 $p$ 次数 $r>0$，首项系数 $a$。令 $c_0=0$，$c_{n+1}=1+(2r+1)c_n$，$d_n=r c_n=((2r+1)^n-1)/2$。[ResponsePolynomial](ResponsePolynomial.lean) 证明第 $n$ 轮恰能写成初始 $K$ 的多项式乘 $B$，次数 $d_n$，首项系数 $a^{c_n}$。

把第 $k$ 行乘以 $s$，其余不变。$i\ne k$。初始路长若大于 $d_n$，第 $n$ 轮的 $i$ 行相同。若恰等于 $d_n$，原值减改后值在第 $j$ 列等于

$$
(1-s^2)a^{c_n}(K^{d_n})_{ik} B_{kj}.
$$

初始 $K$ 逐项非负且 $s^2\ne1$ 时，这一行首次在第 $n$ 轮出现差异。见 [InitialPulse](InitialPulse.lean) 与 [FirstArrival](FirstArrival.lean)。内层可能有不同次数的项抵消。允许负号，连最短路也能[彼此抵消](Interference.lean)。对原反馈律，整行翻号在别的行里永远看不出来。首达本身没有给出可观测幅度。

对原律 $p(z)=(3-z)/2$，[PropagationDepth](PropagationDepth.lean) 与 [DepthFromGrowth](DepthFromGrowth.lean) 给出最坏情况下精确的邻点通信深度 $(3^n-1)/2$。上界允许无限消息，下界允许任意内部记忆。这里要求算法对原初始图所容许的全部输入正确，其中用来分辨的一张表把一行减半。本文开头的完整生长例子是另一个界，只用两套许可方案，允许误差，适用范围和常数各有不同。

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
