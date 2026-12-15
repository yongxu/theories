# 两次亮灭之间，两位接收者各自读到了什么？

2026-12-15 · [原问](../README.zh.md) · [无源场的限制](FIELD.zh.md) · [一只自由钟](../examples/RADIATION.zh.md)

一近一远两位接收者看见两次闪光，中间一段完全黑暗。在每个亮段，测量当地电磁能量密度 $E$，用自己的钟累计
$$
M=\int \sqrt{E}\,d\tau .
$$
各自记下前段和后段的增量。**若一人后段相对前段的增幅比另一人大，在下面的传播条件下，时空恰为四维。** 这是一条单向判据。比值相同，四维仍然可能。

两位接收者可以在同一条径向线上移动和加速。各自可以把累计数乘任一固定正数、加任一固定偏移。无需对表，交换记录时不用换算单位。信号是否来自同一束、在两站之间是否一直符合这里的方程，仍须另外查证。单站的亮灭次序没有提供这些根据。

<a id="conditions"></a>
## 比较哪些世界

沿用[有限维的时空](FIELD.zh.md#screen)，物理度量 $r^2G$，$r>0$ 可随时空改变。先选一条在这些共形坐标中静止的中心线，写 $\rho=|x_{\rm s}|>0$。从中心连续发出的光锥给出
$$
s=x_0-\rho,\qquad K=(1,x_{\rm s}/\rho).
$$
[SignalLabel](SignalLabel.lean) 中的 `last` 直接从未来关系得到 $s$。中心线上时刻 $u$ 发出的信号能到这里当且仅当 $u\le s$。对每个固定的 $s$，只比较同一条生成线 $x=(s+\rho,\rho e)$ 上的两站，$|e|=1$。这里的 $s$ 是证明里的共同参数。仪器只用当地固有时。

[PulseTest](PulseTest.lean) 的 `Between` 要求在两个接收事件之间每个半径处，钟尺有给定的一阶变化，且在各点的一个邻域里

- 电磁二形式满足真空无源 Maxwell 方程；
- 当地单位标架中的能流满足 $T(O,K)=0$，$O=(1,0)$。这要求纯径向辐射，允许场为零。

方向随整个锥族而变。只给两端的能量密度、只在一条线上给场值，或只知道波峰朝外走，都不够。条件也没有要求每个方向上发出相等的能量。

## 为什么要开平方

[Passage](Passage.lean) 用接收轨迹的实际导数核对钟速。设当地正交标架中未来单位速度为 $v$，$c=d\tau/ds>0$，令 $I=-G(AO,AO)$，$A$ 是按平直形式表示的场。由纯辐射应力张量以及 $s$ 沿轨迹的导数，
$$
E=r^{-4}I\,G(K,v)^2,\qquad \frac c r G(K,v)=1 .
$$
因此 [Redshift](Redshift.lean) 给出
$$
\frac{dM}{ds}=c\sqrt E=\frac{\sqrt I}{r}.
$$
运动改变能量，也改变穿过同一段信号所花的固有时。两次变化在这里相消。

[UniqueRate](UniqueRate.lean) 还把累计办法反推了一遍。限定仪表的瞬时增长率只依赖所见能量 $h(E)$，要求所有未来单位观察者在同一事件每经过一单位波前标签增加同样多。给定一处非零纯辐射，沿径向选速度可以使 $G(K,v)$ 取任意 $q>0$。于是 $h(q^2E_0)=q h(E_0)$ 对每个 $q>0$ 成立，等价于 $h(z)=\alpha\sqrt z$ 在正半轴成立。无需连续性。黑暗时取零，正刻度取 $\alpha>0$。若还容许记忆、偏振或别的输入，上述唯一性没有覆盖。

## 两站何时一定同读

在光线上用 $\partial_K$ 记沿固定 $s,e$ 增大半径的导数。几何给出 $D_K K=0$，所有横向方向上 $D K$ 的伸长率为 $1/\rho$。[RadialFront](RadialFront.lean) 与 [RadialAmplitude](RadialAmplitude.lean) 从场方程分别得到
$$
\begin{aligned}
 I\ne0 &\implies (D-4)\left(\rho^{-1}+\partial_K\log r\right)=0,\\
 \partial_K I&=-2I/\rho .
\end{aligned}
$$
第二式穿过场的零点也成立。当 $D\ne4$ 时，非零处的物理横向尺度 $\rho r$ 沿光线不变。[ZeroCrossing](ZeroCrossing.lean) 直接对 $I/r^2$ 求导，黑暗时导数也为零。因此在每个 $s$ 两端的累计速率相同，即使站位先后互换也一样。沿 $s$ 用中值定理，两人的增量在任一子段都相同。

[`pulse_test`](PulseTest.lean) 用一次共同区间的增量不等推出四维，需同一累计单位。一般定理没有让仪器自动认出共同区间。两段时，用 $A_1,A_2$ 和 $B_1,B_2$ 记两站前后读到的增量。[TwoGates](TwoGates.lean) 和 [`two_gates`](PulseTest.lean) 用
$$
A_2B_1-A_1B_2\ne 0
$$
推出四维。两站读数分别作正仿射变换时，左侧只乘两个增益的乘积。若仪器在途中漂移，这个结论就失去根据。

<a id="realizations"></a>
## 真的能让仪器自己看出起止吗？

在一块开角域上取两个正交单位空间方向 $e,p$，令 $X=\langle e,x_{\rm s}\rangle,\ Y=\langle p,x_{\rm s}\rangle$。取电场的横向向量
$$
a=\left(0,\frac{X p-Y e}{X^2+Y^2}\right),
\qquad F=h(s)\,K^\flat\wedge a^\flat .
$$
[AngularGradient](AngularGradient.lean)、[Sector](Sector.lean) 和 [Flash](Flash.lean) 验证它在所用角域内无源。下列背景分别允许四维的 $r=1$ 和任意有限维 $D\ge3$ 的 $r=1/\rho$。在正向的 $e$ 线上，$\sqrt I=|h(s)|/\rho$。这个解在 $X=Y=0$ 处奇异。它既未给出光源的制备方式，也未构造覆盖整个球面的正则脉冲。

**一次闪光。** [OnePulse](OnePulse.lean) 取 $P(s)=s^2(1-s)^2$ 在 $(0,1)$ 上，外面为零。两站固定在半径 1 和 2。[FlashPair](FlashPair.lean) 的 `pulse_examples` 从实际轨迹、场与钟算得

| 背景 | 第一站 | 第二站 |
|---|---|---|
| 四维，$r=1$ | $1/30$ | $1/60$ |
| 任意 $D\ge3$，$r=1/\rho$ | $1/30$ | $1/30$ |

**两次闪光。** [DoubleFlash](DoubleFlash.lean) 取 $h(s)=P(3s)-P(3s-2)$。四维平直背景中第一站不动，第二站半径 $2+s$，坐标速度为光速的一半。[MovingStation](MovingStation.lean) 验得两只钟的速率分别为 $1,\sqrt3$。[LocalGates](LocalGates.lean) 的 `visible` 从实际应力能量证明，所有当地未来单位观察者看到能量为正的时段，正好是 $(0,1/3)$ 与 $(2/3,1)$。在这个例子里，沿途的亮灭可以给出两段的起止。

更一般地，换成任何可微波形，只要恰好在这两段非零，两站的累计速率分别为 $|h(s)|$ 和 $|h(s)|/(2+s)$。[LobeComparison](LobeComparison.lean) 用柯西中值定理得 $A_1/B_1=2+s_1,\ A_2/B_2=2+s_2$，$s_1,s_2$ 各落在本段内部。因此 $A_2B_1>A_1B_2$。不必预先告诉仪器波形，也没有预给接收强度随距离的律。这里用的是理想的零阈值和连续累计。探测噪声、吸收与散射尚未列入。

若能读出额外信息，还有两个检验可交叉核对。[TwoStations](TwoStations.lean) 比较 $E/\omega^2$，$\omega$ 是同一波前标记的到达速率。[FirstTurn](FirstTurn.lean) 让两只固定半径的钟从某个共同的波前开始计时，等电场第一次垂直于初始方向，比较 $E_{\rm 初}(\Delta\tau)^2$。[RadialVector](RadialVector.lean) 用闭合式推出 $\rho AO$ 在同一条生成线上不变，[StationaryAxes](StationaryAxes.lean) 核对了所用空间轴不会自转。[StationPair](StationPair.lean) 给出四维和五维的实算。这种转向本身已经需要两个横向方向。前面的亮灭实验只用一种偏振。

<a id="backreaction"></a>
## 若同一束光还要独自提供引力

**这会推翻以上算例的一种读法。** 以上背景由外部给定。若在四维共形平直开区里，令同一束光承担引力方程的全部零方向收缩，非零耦合时，上面这种从固定中心线发出的径向场只能为零。结论逐点适用于中心线以外有上述邻域条件的地方。即使所测范围只是开角域，即使还允许加一个正比于度量的项，也逃不开这一步。

令 $f=1/r$，$df(v)=G(N,v)$。要求开区内逐点满足九个方向的 $\mathrm{Ric}(v,v)=2j\,T(v,v)$，$j\ne0$。在纯径向场邻域里，[CoupledShell](../examples/CoupledShell.lean) 从[同一条九向重建](../examples/Illuminated.lean)得到
$$
D_v N=\lambda G(K,v)K+\sigma v,\qquad
\lambda=j f^3 I .
$$
记下标为方向导数。若场非零，[ShellMix](../examples/ShellMix.lean) 保留了 $K$ 自身的变化，再交换两次微分。[ShellSpread](../examples/ShellSpread.lean) 先用 $(O,K)$，再用 $(O,AO)$，分别得到
$$
\sigma_O=\lambda_K,\qquad \sigma_O=\lambda/\rho .
$$
由 $I_K=-2I/\rho$ 推出 $f_K=f/\rho$。看起来只要求物理横向尺度冻结。再沿 $O$ 求导，因 $K,\rho$ 沿 $O$ 不变，得到 $\sigma=f_O/\rho$。再求一次，
$$
\sigma_O=(\lambda+\sigma)/\rho .
$$
于是 $\sigma=0$。[ShellRate](../examples/ShellRate.lean) 保证非零性沿 $O$ 在附近保持，所以这整个小段上 $\sigma=0$，从而 $\sigma_O=0$，与 $\lambda\ne0$ 矛盾。见 [ShellTrace](../examples/ShellTrace.lean) 的 `no_radial`。

这个矛盾用到了共形平直、固定的同心光锥族、精确的纯辐射和独自供源。拿掉固定中心条件，[平面波](../examples/RADIATION.zh.md)可以同时满足两套方程。相关分类背景见 [Podolský 与 Ortaggio 的附录](https://arxiv.org/pdf/gr-qc/0212073#page=14)。不能把给定背景上的四维判据直接接成整套 Einstein–Maxwell 机制。

[PauseReadings](PauseReadings.lean) 容许两站在暗段中各自任取一次。进一步只看当地重复出现的表值，见[暗了一阵，两地的表各停在哪里](CURVED.zh.md)。让波前换一种几何后，[同一束光能同时提供引力](../examples/EXPANSION.zh.md)。

[核验入口](../README.zh.md#check) · [声明检查](AuditOptics.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
