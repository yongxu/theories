# 一束光展开时，哪里会出现四？

2026-12-15 · [原问](../README.zh.md) · [方向的交接](../dimension/README.zh.md) · [按亮灭计数](RADIAL.zh.md) · [场自身的引力](../examples/RADIATION.zh.md)

**先说最容易误读的一点。** 保留谁能影响谁，改变钟尺比例，四维里同一个无源电磁二形式仍可无源。这恰好使传播方程看不见一类物理改变。需要分辨两种解释时，可以让自由钟也参加，比较[沿钟读出的电磁能量](../examples/RADIATION.zh.md#pair)。

这里另问一个方向。既然有一束这样的光，它朝不同方向的展开速度，还容许多少个空间维度？

<a id="screen"></a>
## 一个横向读数怎样接到前面的方向实验

取任意有限维实空间 $V$，已从[信号往返与运动](../geometry/README.zh.md)得到内积，记 $G=dt^2-|dx|^2$，$D=1+\dim V$，$O=(1,0)$。下文单独加入 Maxwell 物理。符号 $F$ 指二形式，Lean 里用 $A$ 这样的线性算子表达它，$F(v,w)=G(Av,w)$。`Skew` 表示反对称。用 $G$ 降指标记为 $\flat$。

在平直空间试一个线性变化的场 $(1+G(k,x))F$。只看原点，[Waves](Waves.lean) 把无源方程化为 $k^\flat\wedge F=0$ 和 $Ak=0$。[LightModes](LightModes.lean) 对非零场、非零 $k$ 推出 $G(k,k)=0$。取 $G(k,O)=1$，写 $k=(1,e)$，得到
$$
Av=G(k,v)a-G(a,v)k,\qquad G(k,a)=0 .
$$

[ModeScreen](ModeScreen.lean) 证明两个这样的 $a$ 表示同一场，恰当且仅当它们相差 $k$ 的倍数。$a_{\rm s}-a_0e$ 就是电场的空间读数。取它的单位方向，[ReadPolarization](ReadPolarization.lean) 得到与[光线交接](../dimension/LightScreen.lean)相同的方向变换。保留正负号是实质条件。若仪器只给一条无向的轴，就不能直接使用需要符号的判据。

<a id="change"></a>
## 把同一个场带到另一套钟尺中

固定点与点的配对，把度量改为 $r^2G$，$r>0$，记 $b=\operatorname{grad}_G\log r$。先固定 $F$。物理正交标架中的算子是 $r^{-2}A$。[MetricChange](MetricChange.lean) 从无挠与度量相容算联络，[FreeField](FreeField.lean) 对实际场沿直线求导。无源指外微分为零，以及协变导数的散度收缩为零。若原来平直度量下无源，[FieldSource](FieldSource.lean) 的 `FreeAt.change` 在该点给出
$$
\text{改后仍无源}\quad\Longleftrightarrow\quad D=4\quad\text{或}\quad Ab=0 .
$$

出发处 $r=1$ 远远不够。例如取 $r=1/(1+t)$，上面的非零光波取 $k=(1,e)$。沿初始空间切片连钟尺都相同，此刻的时间导数却已不同。取单位 $a=(0,u)$，$u\perp e$。[ScalarProbe](ScalarProbe.lean) 算出原点沿 $u$ 的电流收缩，按本文约定恰为 $4-D$。**这一次读数需要一阶场的变化信息。** 只给原点场值算不出散度。[TwoTests](TwoTests.lean) 通过各自对应的维数把这个检验和方向交接接起来。两者的物理实现仍各需根据。

三次改动可以辨认这一步借了什么。

- 改取 $r=1/(1+G(k,x))$，$Ak=0$ 会使任意维的这种波都通过，见 [OneJet](OneJet.lean)。
- 若要求两套正交仪器处处报告相同的分量，就要把 $F$ 一起乘 $r^2$。对上述时间变化的例子，[Components](Components.lean) 证明闭合式会失败，四维也一样。
- 允许标量响应 $\chi$ 进入第二条方程，第一条仍作用在 $F$ 上，[Constitutive](Constitutive.lean) 用 $\chi=r^{4-D}$ 使任意维都能通过。二形式和真空响应是这里选择的物理输入。四维 Maxwell 共形性质的背景见 [Côté、Faraoni 与 Giusti](https://arxiv.org/abs/1905.09968)。

<a id="shape"></a>
## 撤掉两边都给同一个场的约定

现在只看一个世界 $r^2G$。在一个邻域上有无源场，在所问点非零。以 $O$ 为当地单位标架的时间轴，给出可微的未来光方向 $K=(1,e)$。要求邻域内测得
$$
T(O,K)=0 .
$$
这里 $T$ 是用实际正交标架中的场算出的应力能量。这个等式要求能量流沿所给方向达到纯辐射的极限。[LightFlux](LightFlux.lean) 从反对称性和横向正定性还原上面的场形。[FromEnergy](FromEnergy.lean) 接上微分检验。在任意点看到一道亮光，尚不足以确认邻域满足等式。

记 $L=D K$，$u$ 是当处电场的单位方向。对横向单位 $v\perp e$ 定义
$$
B(v)=\langle v,(L(0,v))_{\rm s}\rangle+G(b,K).
$$
[Expansion](Expansion.lean) 把它与度量联络给出的横向伸长率相配。[PhysicalEnergy](PhysicalEnergy.lean) 说明重新归一化光线参数会把各横向速率一起乘同一因子。下面只比较比值。

[OrdinaryField](OrdinaryField.lean) 把场方程写回平直导数。[FrontRates](FrontRates.lean) 微分 $F=K^\flat\wedge a^\flat$。[OpticalLaw](OpticalLaw.lean) 消掉电场的导数，对 $G(K,z)=0$ 得
$$
G(La,z)+G(a,Lz)
  =\big(\operatorname{tr} L+(D-4)G(b,K)\big)G(a,z).
$$
[StraightRay](StraightRay.lean) 推出 $LK=0$。取 $z=a$ 并转回横向单位读数，便有
$$
2 B(u)=\sum_{v\in\mathcal B}B(v)
$$
其中 $\mathcal B$ 是横向空间任一正交单位基。若 $B(u)\ne 0$，就可以把这条总和关系改写成一个严格判据。

> [`from_energy`](FromEnergy.lean) 在以上条件下，$D=4$ 当且仅当每个同时垂直于 $e,u$ 的单位方向 $v$ 都有 $B(v)/B(u)>1/2$。

把 $u$ 放进基中，余下各项除以 $B(u)$ 后总和为 1。若每项大于一半，只能恰有一项。反向在四维，任选这样的 $v$ 都能与 $u$ 补成基。[TraceEstimate](TraceEstimate.lean)、[RestTrace](RestTrace.lean) 和 [LastRate](LastRate.lean) 用投影的迹核对，无须事先列全横向方向。**前提中仍有一个全称量词。** 只试已知方向，不能排除未探到的方向。若 $L=0$ 而 $G(b,K)\ne 0$，由 [ShapeTest](ShapeTest.lean) 直接得到四维。

<a id="half"></a>
## 恰好一半的五维解

取四个空间维度，$k=(1,e)$，$\ell=(1/2,-e/2)$，$a=(0,u)$。在 $r=1+G(\ell,x)>0$ 处令
$$
w=-G(a,x)/r,\qquad k'=k+wa+\tfrac12 w^2\ell,\qquad a'=a+w\ell,
\qquad F=r^{-1}(k')^\flat\wedge (a')^\flat .
$$
[Widening](Widening.lean)、[PencilRates](PencilRates.lean) 和 [PencilField](PencilField.lean) 直接检验无源方程。把光方向归一化后，[BoundaryWave](BoundaryWave.lean) 和 [Five](Five.lean) 给出原点的三个横向速率 **2、1、1**。把严格大于改成大于等于，五维就会通过。

高维零型 Maxwell 场的展开和剪切关系已有[Ortaggio 的推导，附录 B](https://arxiv.org/pdf/gr-qc/0701036#page=11)。这里核对了横向速率的界和取到边界的解。这里的背景度量给定，还没有强制这束光独自提供引力。这个区别在[径向实验](RADIAL.zh.md#backreaction)中会改变答案。

若放开共形平直，沿任意光型梯度追踪一段纯辐射，[哪些局部读数可以保留](CURVED.zh.md)？

[核验入口](../README.zh.md#check) · [声明检查](AuditOptics.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
