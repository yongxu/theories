# 只带一只钟，怎么知道真的变了？

2026-12-15 · [原问](../README.zh.md) · [改写坐标](../charts/README.zh.md) · [另一条路只听回声](../echoes/README.zh.md#single)

让同一个实验在两种解释里各走一遍。观察者松手自由下落，在出发时记下当地电磁能量密度 $E(0)$，在自己的钟走过 $T>0$ 后再记 $E(T)$。两边不用会合，也没有人替他对齐第二个事件的坐标。

<a id="pair"></a>
## 第一眼完全相同

用 $G$ 表示号差为 $(+,-,-,-)$ 的平直形式。取空间正交单位架 $e,a,b$，写 $k=(1,e)$，$\ell=(0,a)$，$u=G(k,x)$。取同一开带 $-1<u<1$，同一个非零电磁二形式
$$
F(v,w)=G(k,v)G(\ell,w)-G(\ell,v)G(k,w).
$$
让 $s$ 取 $+1,-1$ 两值。两份物理度量为
$$
g_s=(1-su)^2G.
$$

- [NullPair](NullPair.lean) 里，任意两点间由因果路径给出的可达性相同。所有穿过 $u=0$ 的钟在穿过的那一刻连单位标架都相同。沿同一初始光方向出发，光走的局部无参数轨迹也[相同](LightData.lean)。
- [NullMatter](NullMatter.lean) 用这同一个 $F$ 算应力能量张量 $T_{\rm em}$。两边都满足无源 Maxwell 方程和 $\mathrm{Ric}=4T_{\rm em}$，标量曲率与宇宙项同为零。两边在 $u=0$ 还具有相同的 Ricci 张量。比较时固定了耦合，物质的引力也算在内。
- [EnergyClock](EnergyClock.lean) 的 `exact_reading` 对任一出发点、任一朝未来的单位初速、自由钟留在开带并满足测地线方程的整段时间给出
$$
\boxed{\quad
\frac{1}{\sqrt{E(\tau)}}=\frac{1}{\sqrt{E(0)}}-3s\,\tau .
\quad}
$$

从 $u=0$ 以标架速度 $(1,0)$ 出发，两边第一眼都读到 $1$。**第二眼，一边高于 1，一边低于 1。** 比较升降就够了。用什么共同能量单位和时间单位都不影响这个判断，公式里的 3 对应上面选定的单位和耦合。正号解的钟不能跨过右端变为零的时刻来使用此式。

把同一实验搬到别的坐标下，[ChartEnergy](../charts/ChartEnergy.lean) 从二形式、钟和速度的变换推出能量读数逐次相同。[Opposite](Opposite.lean) 还排除了重新挑点、另选观察者、只配一小块的补救。两解之间连保持未来方向与钟长的局部映射都没有。**时间定向很重要。** $x\mapsto -x$ 能交换两解，同时把未来换成过去。

这比[真空那对](README.zh.md)多排除了一种解释。那一对的差别可以归到没有给定的宇宙常数，这一对连它也相同。

**不直接读总能量行不行？** 两边各自放开一只自由钟和带电反射体，出发时同地同速。[只发一次信](RETURN.zh.md)，回声就在指定截止时刻的两边到达。换掉反射体的荷质比，判断也可能改变。

<a id="scope"></a>
## 两次什么时候够？

[ExactPair](ExactPair.lean) 的 `two_local`、`paired_field` 使用下列范围。两边各有自己的坐标区，可以大小不同。都能在各自适配的坐标中写成

$$
g=G/f^2,\qquad f>0,\qquad F=k^\flat\wedge\ell^\flat
$$

其中 $\flat$ 用 $G$ 降指标。$f$ 在连通开区光滑，未规定它随什么变。要求上面这个**场在共形坐标中的分量恒定**。当地正交标架读到的场分量随 $f^2$ 变。还要求同一正耦合 $\kappa=2j$，两边在[每个事件各九个方向](../optics/README.zh.md)的光束面积和热量通过二阶平衡检验。

在这个范围，任意两位自由落体的观察者各自选好出发事件和朝未来的单位初速。选一个两只钟都实际走得到的正固有时 $T$。以下三件事等价。

1. $E(0)$ 相同且 $E(T)$ 相同。
2. 出发处附近存在光滑映射，配起两次出发和初速度，处处保留并反映未来锥，也保留单位钟长。
3. 还可以选到一个这样的映射，把电磁二形式一同配起。

`NearMap` 只要求在第一边含出发点的一个连通开邻域上定义，微分处处可逆。点 2 没有预先要求场相配。这个意义下能辨认的是**带着这位观察者的局部几何**。换一个速度，同一事件的能量也可能改变。两次读数没有定出远处区域的边界和拓扑。若两种解释原来就在同一连通开区，连初始事件和标架速度标签也固定，[TwoReadings](TwoReadings.lean) 的 `exact_pair` 进一步得到 $f$ 在整区逐点相同。

两次是观察者需做的能量读数。九向平衡、几何和场的范围是比较双方须先有理由接受的物理条件。若要从实验建立这些条件，两次读数远远不够。共形平直 Einstein–Maxwell 解和电磁平面波的既有背景见 [Podolský 与 Ortaggio，附录式 (A2)](https://arxiv.org/pdf/gr-qc/0212073#page=14)。一般的波形自由度比上式多。

<a id="proof"></a>
## 怎么从读数配回两种描述

**先用九向平衡。** $N$ 是满足 $df(v)=G(N,v)$ 的向量场。令 $P=G(k,\cdot)\otimes G(k,\cdot)$。在物理正交标架中，场的应力能量为 $f^4P$。由 [Illuminated](Illuminated.lean) 的九向收缩得到
$$
D_vN=j f^3G(k,v) k+\rho v.
$$

[MixedLight](MixedLight.lean) 交换两次微分。[AlignedLight](AlignedLight.lean) 先取两个横向方向推出 $d\rho=0$，再取任意方向和时间轴推出 $N=\nu k$。对它求导，横向项迫使 $\rho=0$。于是
$$
df=\nu\,du,\qquad d\nu=j f^3\,du.
$$

这一步才排除了任意横向变化。[PhaseState](PhaseState.lean) 沿小球里的线段用常微分方程唯一性，再经连通性推出一处 $(f,\nu)$ 决定整区。[IlluminatedLaw](IlluminatedLaw.lean) 和 [RadiationBalance](RadiationBalance.lean) 由此算得 $\mathrm{Ric}=2j f^4P$，非空时唯一的 $\Lambda=0$，源守恒。这里也验证了 Maxwell 无源方程，并且把九向条件改写成每点每向至少存在一组趋近的光束读数。此处的源守恒可以推出，一般物质源仍需[独立条件](../gravity/README.zh.md)。

**再让钟自己走。** $v(\tau)$ 是单位标架中的钟速。从[自由落体方程](MeterRun.lean) 得到 $G(k,v)/f$ 恒定。[FallingMeter](FallingMeter.lean) 验证了单位速率与未来方向在整段保持。写 $f_0=f(x_0)$，沿实际运动定义
$$
Q=\sqrt{E(0)},\quad Y=f_0/f,\quad U=\nu/f_0^2 .
$$
[NormalizedMeter](NormalizedMeter.lean) 得到
$$
Y(0)=1,\qquad Y'=-Q U,\qquad U'=j Q Y^{-5},\qquad E=Q^2Y^{-6}.
$$

比较两条记录，共同的初读数给出同一个 $Q>0$。取
$$
W=(Y_1-Y_2)(U_2-U_1).
$$
它从零起步，导数
$$
W'=Q(U_2-U_1)^2 + j Q (Y_1-Y_2)(Y_2^{-5}-Y_1^{-5})\ge 0 .
$$
若末次能量也相同，$W(T)=0$，所以 $U_2(0)=U_1(0)$。实际上 [TwoEnds](TwoEnds.lean) 还证明 $(U_2-U_1)^2$ 不减。用中值定理，[ReadingError](ReadingError.lean) 得到
$$
T\sqrt{E(0)}\, |U_2(0)-U_1(0)|
\le
\left|\left(\frac{E(0)}{E_1(T)}\right)^{1/6}
-\left(\frac{E(0)}{E_2(T)}\right)^{1/6}\right|.
$$
这是第一眼与耦合精确相同时的界。只要末次换算后的值落进同一宽度为 $\delta$ 的区间，右端就不超过 $\delta$。间隔很短，斜率分辨就会变差。

**最后构造对应。** 设两边分别从 $x,y$ 以 $v,w$ 出发，写 $\lambda=f_2(y)/f_1(x)$。初读数相同给出 $G(k,w)=dG(k,v)$，$d=\lambda^{-2}$。令 $B=(w-v)/G(k,v)$。[ObserverChange](ObserverChange.lean) 和 [BeamMap](BeamMap.lean) 构造
$$
Lz=z+G(k,z)B
-\frac{G(B,z)+G(B,B)G(k,z)/2}{d} k.
$$
它保留 $G$ 和未来锥，把 $v$ 送到 $w$，把 $F$ 拉回为 $dF$。取 $\phi(z)=y+\lambda L(z-x)$。另一个读数给出的恰是 $\nu_2(y)=\lambda^2\nu_1(x)$。[CarriedState](CarriedState.lean) 和 [MatchingChart](MatchingChart.lean) 证明 $(f_2\circ\phi/\lambda,\nu_2\circ\phi/\lambda^2)$ 与第一边满足同一个方程，初值相同。于是 $\phi$ 在附近保留钟尺，$\lambda^2d=1$ 还使场相同。

反向由[曲率随校准变换](../charts/CurvatureChange.lean)得应力能量随之对应。只需在起点附近把一条自由落体映过去，就能从一个很短的正时间间隔确定 $Q,U(0)$。[LocalRecord](LocalRecord.lean) 和 [Measurements](Measurements.lean) 再用演化唯一性推出任意共同运行时间上的同读，无须假定映射一直延伸到 $T$。

<a id="third"></a>
## 耦合也要从读数里认出来呢？

两边仍是上述恒定场，允许 $\kappa=2j$ 各取任意正值。若两端能量相同，**耦合较强的一边在每个中间时刻能量都严格较低**。

令 $j_2>j_1$，$D=Y_2-Y_1$。两端 $D=0$。若内部有 $D\le 0$，则存在内部非正极小值。在那一点
$$
D''=-Q^2(j_2Y_2^{-5}-j_1Y_1^{-5})<0,
$$
矛盾。[InteriorValue](InteriorValue.lean) 用一阶导数和中值定理核验这一步。因此任选 $0<t<T$，三次同读当且仅当耦合相同且可作上述局部对应，见 [Coupling](Coupling.lean) 的 `three_local`。这只定出 $\kappa$。若用热量律解释它，温度与熵的系数仍只以乘积出现。

另一个方向是保留光锥与场，换掉波前的几何。[膨胀解的校钟](MATCH.zh.md)解释了为什么同样的二形式与耦合在那一族里能定下整片钟速。

上述三次同读比较共同固有时区间上的绝对读数。若光源幅度与仪器单位都未校准，在[另一族场与引力的解](STATIONS.zh.md#calibration)中，完整记录也可能定不出耦合。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
