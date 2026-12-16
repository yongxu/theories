# 同一份送达记录里，光滑对应会把某只钟压扁吗？

2026-12-15 · [原问](../README.zh.md) · [起点和终点](../charts/ORDER.zh.md#maps) · [能流和校钟](INCOMING.zh.md#iff)

想象把每件事在另一张图上标出来。任取两件事，能否从前一件传到后一件，两图回答一样。标记可以弯曲、伸缩。即使两个事件永远不会被标成同一点，也可能有一只走得好好的钟，恰好在一瞬间画出了一条速度为零的轨迹吗？

对于下列四维区域，这种事不会发生。**证明要用到曲率，但无需假定引力场方程。**

<a id="claim"></a>
## 只向源区借一个局部条件

两边各有一片光滑四维标架，时间方向已定，度量为一个正号、三个负号。源区开且连通。可达关系使用[有限段相接的实际路径](../curvature/Signals.lean)，包括光型路径与停留。只给一个光滑映射 $C$，把源事件送到目标区域内，并且

$$
 x\preceq y \quad\Longleftrightarrow\quad C(x)\widehat\preceq C(y).
$$

在源区，任给 $x$ 的邻域，只要 $y$ 够近，$x\preceq z\preceq y$ 的所有 $z$ 都留在邻域里。这个条件叫 [`Tight`](../charts/CausalPieces.lean)。在目标区域不作这个要求。$C$ 不必满射，微分是否非退化也未给定。

[FourCones](FourCones.lean) 的 `four_cones` 推出每一点的微分双向保留闭未来锥。[已核过的线性代数](../charts/Conformal.lean)随即给出

$$
 C^*\widehat g=\sigma g,\qquad \sigma>0.
$$

在源标架中取 $O=(1,0,0,0)$，记 $M$ 为 $dC$ 在两标架里的矩阵。$\sigma=\widehat g(MO,MO)$，这表达式在我们尚不知道它会不会为零的时候也可以算。钟的倍率是 $\sqrt{\sigma}$。结论允许它随事件而变。

<a id="somewhere"></a>
## 先找一个不会被压扁的点

源区的局部条件排除不同事件彼此可达。若 $C(x)=C(y)$，目标中停留就能走通两个方向，故 $x=y$。这只保证单射。为找到微分满秩的点，在所有源点中选微分秩最高的一个 $x$。只要源区非空，秩是有上界的自然数，所以可以选到。

假如这里有一个非零核向量 $w$，能不能使它在附近也随位置光滑地落在核里？记 $L_y=dC_y$，令 $T$ 把目标向量投到 $L_x$ 的像，取 $S$ 使 $TL_xS=1$。在附近 $TL_yS$ 仍可逆，$TL_y$ 的秩至少和 $L_x$ 一样高。由 $x$ 的选择，它的核只好等于 $L_y$ 的核。于是

$$
 Y(y)= w-S(TL_yS)^{-1}TL_y w
$$

处处落在核里，且 $Y(x)=w$。见 [RangeTest](RangeTest.lean) 和 [MovingKernel](MovingKernel.lean)。沿 $Y$ 的一小段积分曲线，像点静止，原处却在运动，违背单射。见 [NoLostField](NoLostField.lean)、[FirstClock](FirstClock.lean)。这段只用了相同有限维与光滑性。

<a id="local"></a>
## 只要还有一条类时方向

现在任取一点，假定微分的像碰到目标未来锥内部。先把目标速度往回读。若像速度严格在锥内，源里相应的短直线映过去便能走。由送达记录和源区的[起点判据](../charts/ORDER.zh.md#read)，原速度必在源未来锥里。像速度在边界时，往已找到的内部方向微调再取极限就行。

这已能排除微分的核。否则正反两个速度的像同为零，它们在原处也得同时属于未来锥。于是微分可逆，目标点周围一小球都在像内。见 [ClockImage](ClockImage.lean)。

再把源速度往前送。设想像点间有一条允许的绕路，离开选定的小球。它必先穿过球面。球面上的事有原像，且该原像在两端之间。只要源终点足够近，源区的局部条件与 $C$ 的连续性就迫使它的像留在半径更小的球里，矛盾。因而哪怕球外有走不完的路，也不影响在这里读回未来锥。见 [CrossingBall](CrossingBall.lean)、[OpenWindows](OpenWindows.lean)。

至此，在一个非空的开集上双向保锥，$\sigma>0$。反过来，若 $\sigma>0$，$MO$ 或 $-MO$ 已在目标未来锥内部。这里只要找到一个方向就能启动证明。双向保锥一旦得证，未来的 $O$ 只能映向未来。于是这个开集恰好是 $\{\sigma>0\}$。

<a id="linear"></a>
## 在第一次退化前看比例的倒数

只在刚才的开集上设
$$
 \phi=\sigma^{-1/2},\quad N=\operatorname{grad}_g\phi,\quad
 t=\frac{g(N,N)}{2\phi}.
$$
另取
$$
 Q=C^*\widehat{\mathrm{Ric}}-\mathrm{Ric},\qquad
 g(A(v),w)=\tfrac12\left(Q(v,w)-\tfrac16\operatorname{tr}_g(Q)\,g(v,w)\right).
$$
$Q$ 由原来两套标架各自的 Ricci 以及 $dC$ 计算，**即使在可疑的零点也仍光滑**。见 [CurvatureGap](CurvatureGap.lean)、[AdjustedGap](AdjustedGap.lean)。

由[换尺后的 Ricci 公式](RateRicci.lean)，有
$$
 \phi Q=2\operatorname{Hess}_g\phi+(\Delta_g\phi-6t)g.
$$
取迹得 $\phi\operatorname{tr}_g Q=6\Delta_g\phi-24t$。代回，再对 $2\phi t=g(N,N)$ 求导，得到一个线性系统

$$
 d\phi(v)=g(N,v),\qquad
 \nabla_vN=\phi A(v)+t v,\qquad
 dt(v)=g(A(v),N).
$$

见 [RemoveTrace](RemoveTrace.lean)、[ScaleEvolution](ScaleEvolution.lean)、[AuxRate](AuxRate.lean)。四维用在求迹和曲率公式里。这个证明没有比较别的维数能不能解出同类方程。

沿一条留在源区内的有限直线段，把 $Y=(\phi,t,N)$ 用原标架记下。方程就是 $Y'=P Y$。向量分量要减去标架联络项。$P$ 只用 $A$ 和原标架的量，在整段上有界。见 [ComparisonSystem](ComparisonSystem.lean)、[ScaleTransport](ScaleTransport.lean)。[RegularPatch](RegularPatch.lean) 先缩到每个正值点附近的小球再用此式。[RawScale](RawScale.lean) 对球外给出的函数值不参与任何微分推断。

若 $r$ 是从正值出发第一次遇到 $\sigma\le0$ 的时刻，设 $\|P\|\le K$。任意 $0\le s<r$ 都有
$$
  1=\phi(s)^2\sigma(s)\le\|Y(s)\|^2\sigma(s)
   \le\|Y(0)\|^2 e^{2Ks}\sigma(s).
$$
最后一步是 Grönwall 估计。只把最右端的连续表达式延到 $r$，就会得到 $1\le0$。没有假定 $Y$ 在零点有极限。见 [NoFrontier](NoFrontier.lean)。用小球内的线段接续，由连通性得到整片皆正。见 [ScaleFrontier](ScaleFrontier.lean)。

<a id="clock"></a>
## 把已证的那一步接回测量

对[四维膨胀解](EXPANSION.zh.md#classification)，源耦合 $\kappa=2j>0$ 且至少一处亮，源区的局部条件已在[任意光滑势下推出](../charts/ORDER.zh.md#any-potential)。在另一边，设目标标架域内处处满足 Einstein 方程，源是电磁二形式的应力，耦合非零。仅在这一步引入这些额外物理条件。

[OrderClock](OrderClock.lean) 的 `order_clock` 将前面的可达条件接到[能流判据](INCOMING.zh.md#iff)。取一个亮点 $x$，两边的观察者沿相互对应的未来速度射线各取自己的单位速度。给定两边耦合及可比较的能量单位，恰有

$$
 C^*\widehat g=g\quad\Longleftrightarrow\quad
 \left(\forall y,\ \exists z_y,\ \widehat E_y=\widehat J_{n_y}\right)
 \quad\text{且}\quad
 \widehat\kappa\,\widehat E_x=\kappa E_x .
$$

[正读数](SheetSingle.lean)由亮点、正耦合与源观察者的未来单位条件保证。第一个等号在每一处都要看，方向由原解的光向经过 $dC$ 得到。第二个等号只用一个亮点。缺少第一项时，[更早暗区里的斜向来波](INCOMING.zh.md#past)仍能和后来所有读数共存。

这里的每一对端点都可提问，区域的光滑结构、标架类型、共同的四维和光滑比较也已给出。从有限记录能否取得这些东西，仍要追问。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
