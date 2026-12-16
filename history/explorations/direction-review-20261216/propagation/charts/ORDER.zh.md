# 只给送达的起点和终点，能读回当地光锥吗？

2026-12-15 · [原问](../README.zh.md) · [沿路生成可达关系](../curvature/Signals.lean) · [从两次查收到维数](RANK.zh.md) · [由锥到钟](README.zh.md) · [斜向来波](../examples/INCOMING.zh.md)

一条消息从这里传到了附近。光看两端，怎么知道中途没有绕到很远的地方再回来？如果可以任意绕行，终点虽近，两端的差未必代表本地能走的方向。

给定一个光滑的事件区域。在每一对事件上，只回答一次「从 $x$ 能否送到 $y$」，记为 $x\preceq y$。实际语义取 [`Joined`](../curvature/Signals.lean)，即允许有限段相接，每段可微，端点也有导数，沿途切向量均属于当地闭未来锥。停留也允许。读记录的人拿不到路径、导数、光钟或沿途标架。证明者用这些东西核对由答案恢复的方向是否正确。

<a id="read"></a>
## 从同一个起点读

固定 $x$，在事件图上取一条可微曲线 $c$ 经过它，$c(0)=x$。检查所有充分小的正 $t$，看 $x\preceq c(t)$ 是否都为真。这里**不问** $c(t)$ 能否到 $c(t')$，也不要求 $c$ 本身是一条允许的路。收集通过检验的 $c'(0)$，在切空间中取闭包。

这只用了给定的可达关系和微分结构。要证明读到的正好是闭未来锥，暂取如下局部条件 [`Tight`](CausalPieces.lean)。

> 任取 $x$ 的邻域 $N$。当 $y$ 足够靠近 $x$，所有满足 $x\preceq z\preceq y$ 的事件 $z$ 都在 $N$ 里。

[OrderCone](OrderCone.lean) 的 `recover` 给出等式
$$
 \overline{\{c'(0)\mid c(0)=x,\ x\preceq c(t)\ \text{对所有充分小的 }t>0\}}
 =\{v\mid v\text{ 在 }x\text{ 的闭未来锥内}\}.
$$

往里看，严格在未来锥内的初速，在一小段直线上仍可走。[LaunchVelocity](LaunchVelocity.lean) 由此读出锥内，向时间方向加任意小的正分量再取极限即可补上边界。

往外看，给一个不在锥内的 $v$，在 $x$ 的正交标架里它满足 $v^0<\|\mathbf v\|$。找一个线性泛函 $f$，满足 $f(\mathbf v)=\|\mathbf v\|$ 且 $f(\mathbf w)\le\|\mathbf w\|$。取小的 $\epsilon>0$，使
$$
 P(w)=(1+\epsilon)w^0-f(\mathbf w)
$$
在 $v$ 上为负。它在未来锥内却有至少 $\epsilon w^0$ 的余量。把 $P$ 固定在事件坐标中，因[标架连续](Margin.lean)，它在小邻域内对所有未来速度仍非负。见 [OuterClock](OuterClock.lean)。

由局部条件，每条连接 $x$ 和附近 $c(t)$ 的路都留在这个邻域。把每段在任意中途时刻切开，[两小段仍是允许的路](CausalPieces.lean)，故每个中途点确实落在这个序区间里。[逐段取中值](TravelTime.lean)得到 $P(c(t))-P(x)\ge0$。取右导数得 $P(c'(0))\ge0$，排除了这个 $v$。见 [FirstTangent](FirstTangent.lean)。

这个判据可以排除一类解释。它没有从有限样本造出连续区域，也没有解释哪些可传的变化会形成光滑标架。

<a id="time"></a>
## 谁保证中途事件留在附近？

找一个可微函数 $\tau$。每点附近有一个正数 $L$，对这一小片内任何未来速度 $v$ 都满足
$$
 \|v\|\le L\,d\tau(v).
$$
$\tau$ 在整片上共用，$L$ 只在这一小片内共用。沿任何允许的路，$\tau$ 都不会减少。若局部估计在以 $x$ 为中心、半径 $R$ 的球内成立，只要 $L(\tau(y)-\tau(x))<R$，从 $x$ 到 $y$ 的整条路就出不了球。[ClockFence](ClockFence.lean) 和 [TimeBound](TimeBound.lean) 用导数比较证明，到达每个中途点 $z$ 都有
$$
 \|z-x\|\le L(\tau(z)-\tau(x)).
$$
证明只在可能越界之前使用局部速度界。允许拼接多段，也不要求各段的导数连续。[ShortWindows](ShortWindows.lean) 据此推出局部条件，进而排除不同事件彼此都可达。

<a id="any-potential"></a>
## 需要先知道引力势和亮点吗？

以[张开光束的标架](../examples/NullPatch.lean)为例，取相位 $s$ 和沿光线增加的径向坐标 $r>0$。度量用到的势 $B(s,r)$ 在半平面上光滑。原先我们借助[有亮点的解分类](../examples/EXPANSION.zh.md#classification)先写出 $B=M(s)/r+\Lambda r^2/6$，才取得速度界。把这一步撤掉，结论仍成立。

关键是找两个连续正权重 $A(s)$、$D(r)$，让 $A(s)>D(r)B(s,r)$。这样，辅助函数
$$
 \tau=k^0\left(\int_0^s A(t)\,dt+\int_1^r D(t)\,dt\right)
$$
沿标架读数为 $w$ 的方向，导数就是
$$
 k^0 G\!\left((A-DB)k+D\ell,w\right).
$$
括号内是两条同向光轴的正组合。乘上 $k^0$ 后总向未来，对非零未来速度有严格余量。见 [SheetTimeAxis](../examples/SheetTimeAxis.lean) 和 [TimeMargin](TimeMargin.lean)。

**哪怕 $B$ 在两头增长得任意快，也能让每个点都有余量。** 用 $u=\log r$ 把半平面铺平，对实数 $z$ 取
$$
 H(z)=1+\max_{|a|,|b|\le1}|B(az,\exp(bz))| .
$$
这个最大值随 $z$ 连续。$|s|$、$|u|$ 较大者对应的方框必然罩住 $(s,u)$。因此 $|B(s,r)|<H(s)H(u)$。取 $A(s)=H(s)$、$D(r)=1/H(\log r)$ 就够了。第二个积分在对数坐标中写成 $\int_0^{\log r}\exp(t)/H(t)\,dt$，无需在 $r=0$ 给势赋值。见 [PotentialBox](../examples/PotentialBox.lean)、[PotentialTime](../examples/PotentialTime.lean) 和 [EverySheet](../examples/EverySheet.lean)。

原来那一族解还能直接写出光滑权重 $A=1+M^2+\Lambda^2$ 和 $D=r/(1+r^2)^2$，见 [SheetTimeRates](../examples/SheetTimeRates.lean) 和 [SheetTime](../examples/SheetTime.lean)。两种构造都只给出证明用的函数，实际收发者没有得到一只显示 $\tau$ 的钟。这里没有推出所有因果菱形都紧，也没有声称全局双曲。

[GenericClock](../examples/GenericClock.lean) 现对这族标架的**任意光滑势、任意展开秩和任意有限环境维数**恢复未来锥。证明不需指定场或引力方程。论证只管留在定义域内的因果路径。若只得到共同切片内的事件，能恢复的仍可能只有切片里可见的方向，见[同一处通过四个与五个的差别](RANK.zh.md)。

<a id="maps"></a>
## 两套事件标记之间

令 $C$ 是从第一片到第二片的光滑映射。对任一对源事件，$x\preceq y$ 当且仅当 $C(x)\preceq C(y)$。源区满足上面的局部条件。先看一般证明，暂给下列两件事中的任一件。

- 凡在两个像点之间的目标事件，都在 $C$ 的像里。覆盖整个目标区域当然足够。
- 目标区域也已知满足同一局部条件。

第一种情形中，把目标的每个中途事件找一个原像，就能用源区的局部条件和 $C$ 的连续性把它圈住。第二种情形中直接在目标区域使用局部条件。这两种理由都能保证未来方向经 $dC$ 仍是未来方向。见 [OrderWindow](OrderWindow.lean) 和 [OrderEither](OrderEither.lean)。没有用逆映射。

反过来，若 $dC(v)$ 严格在目标未来锥内，源图内以 $v$ 开始的短直线，其像全程允许走。把两端的可达性传回源图，便知 $v$ 属于源未来锥。若只知道 $dC(v)$ 在边界，再有某个 $w$ 使 $dC(w)$ 严格在锥内，就对 $v+\epsilon w$ 使用这个论证，取极限。见 [InteriorReturn](InteriorReturn.lean)、[OrderReturn](OrderReturn.lean)。

**这条证明还用到每点的微分像里有一个类时方向。** 微分满射时这点自动满足。若本来就双向保锥，它也必须成立。在任意维数下不能只凭所给的光滑性省掉这笔检查。例如在 $1+1$ 维平直时空的光坐标里，$(u,v)\mapsto(u^3,v)$ 是光滑双射，坐标分别比较大小就能看出它保留并反映可达性。可在 $u=0$ 处，微分抹掉了一条光坐标。指向过去的 $(-1,0)$ 和指向未来的 $(1,0)$ 都成了零。这是一项直接代入的低维对照。

**在四维里可以同时撤掉目标条件和微分条件。** [从第一次非退化到全片](../examples/REGULAR.zh.md)只借源区的局部条件和光滑的事件对应。先用单射找到一点微分满秩，再把目标的绕路截在像内一颗小球的球面上。最后用两边的曲率把钟尺比例的倒数送到每一个邻点，排除第一次退化。这一步无需 Einstein 方程。

在通常的连续时空理论中，过去和未来都能区分事件时，从类时先后关系的双射可以走到共形等距。见 [Malament 的教材，命题 2.2.4](https://sites.socsci.uci.edu/~dmalamen/bio/GR.pdf#page=146)。这里使用的是给定光滑图里的有限分段可达关系，允许光型段，目标也可以只覆盖一部分。没有把一般重建定理当作 Lean 的前提。

<a id="loop"></a>
## 取走局部条件

把两个图都放在同一片四维空间 $\mathbb R\times\mathbb R^3$。固定两根正交空间单位轴 $e,a$，写 $X_e,X_a$ 为沿轴分量，用
$$
  g_b=(dt-bX_e\,dX_a)^2-|dX|^2,\qquad dt-bX_e\,dX_a\ge\|dX\|
$$
定义几何和未来锥。只把 $b$ 从 $1$ 改为 $2$。[LoopFrame](LoopFrame.lean) 给出光滑标架和逆。[LoopStep](LoopStep.lean) 逐段核对可走条件。

在任一空间点，依次沿 $+e,-a,-e,+a$ 绕一个边长 $L$ 的正方形，每条边都用光速。四边走完，空间位置复原，坐标时间改变量为
$$
 \Delta t=4L-bL^2.
$$
可以让它任意负。此后原地等待，就能回到指定的任一坐标时刻。任意一条空间直线给足坐标时间也能走通，于是任意两件事都彼此可达。见 [LoopSquare](LoopSquare.lean)。

可在 $X=e$ 处，方向 $(2,a)$ 在第一套几何里是未来光型，在第二套里是空间型。[LoopLoss](LoopLoss.lean) 证明两边即便用恒等映射对齐，所有送达答案都相同，光锥却不同。这里的可达关系带环，连反对称性都不满足。它排除了“有光滑标架就一定能从全局可达读回当地锥”。能否从某种更弱的无环条件得到同样结果，要另作判断。

[核验入口](../README.zh.md#check) · [声明检查](AuditCharts.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
