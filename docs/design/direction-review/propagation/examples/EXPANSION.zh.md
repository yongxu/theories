# 光束展开了两个方向，时空就只有四维吗？

2026-12-15 · [原问](../README.zh.md) · [两站的分辨能力](../optics/CURVED.zh.md) · [同一事件的潮汐](TIDES.zh.md) · [下一次读数](STATIONS.zh.md)

**能从这束光推出两个方向确实在展开。总维数还取决于有没有方向被漏掉。** 考虑一组光滑时空。让同一束光既满足无源 Maxwell 方程，又承担 Einstein 方程里的全部物质项。如果在共同的三个空间方向上做实验，四维解和任意更高有限维解可以给出完全相同的局部结果。连从共同区域出发、经任意地方绕回来的消息是否可达，也可以相同。

这里的「共同区域」在高维中只是一张四维切片。额外方向上能发出光，能带钟走，能用新的实验分开两种情形。若一开始就交给我们高维时空中的**全部事件**及其因果关系，手上的信息已经不同。这时在给定的光滑图里，[只靠送达答案就能读回完整的当地锥](../charts/ORDER.zh.md#time)。

<a id="family"></a>
## 从哪里开始限制了答案

[哪些条件能定住钟速](MATCH.zh.md)另有一条比较。它保留下面的解作出发点，放开另一种解释的度规形式。

用正时间号差，$G$ 表示标架中的 Lorentz 内积。取一对光型向量 $k,\ell$，$G(k,\ell)=1$，以及垂直于它们的单位空间臂 $a$。再取正交投影 $P$，消去 $k,\ell$，保留 $a$。记它的秩为 $n$。令 $s=G(k,x)$，$r=G(\ell,x)>0$。在整个半空间上取

$$
g=2\,ds\,dr+2 B(s,r)\,ds^2-r^2|dy|^2-|dz|^2 .
$$

$y$ 表示 $P$ 选出的空间方向，$z$ 表示剩下的空间方向。[NullSheet](NullSheet.lean)、[NullPatch](NullPatch.lean) 和 [SheetFrame](SheetFrame.lean) 用投影写出标架及逆。$B$ 可以是任意光滑的二元函数。场在这个标架中取
$$
F=q(x)\, k^\flat\wedge a^\flat .
$$
起初 $q$ 可依赖全部坐标。物质张量由这个场求出，$T=q^2 k^\flat\otimes k^\flat$。

这里选的是平直的横截面，已选好随 $r$ 伸长和保持不变的两组方向，势不依赖横向坐标。额外方向平直、无耦合。还选了固定线偏振的纯辐射二形式。没有给一个球心，没有把光包限制在所有方向上的有限区域内。与[同心球面实验](../optics/RADIAL.zh.md#backreaction)相比，既放开了共形平直，也改变了波前几何。相关的高维与四维区分见 [Ortaggio、Podolský、Žofka 第 3 节与附录](https://arxiv.org/pdf/0708.4299#page=5)。

<a id="classification"></a>
## 两套方程共同留下哪些解

设至少一点 $q\ne0$，引力耦合 $\kappa=2j>0$。在上述类中，[SheetClass](SheetClass.lean) 的 `solution_iff` 给出精确的双向条件。无源 Maxwell 方程及
$$
\mathrm{Ric}-\tfrac12\mathrm{Scal}\,g+\Lambda g=2jT
$$
在整个开区成立，当且仅当

* $n=2$，且 $\Lambda=0$ 或 $P$ 覆盖全部横向方向。
* 存在可微 $f$ 和光滑 $M$，使
$$
q(x)=\frac{f(s)}r,\qquad B(s,r)=\frac{M(s)}r+\frac{\Lambda r^2}6,
\qquad M'(s)=j f(s)^2 .
$$

$M$ 是本号差和本坐标下 $1/r$ 项的带符号系数。这里没有推论总质量为正，也没有为 $r=0$ 构造正则延拓。$\Lambda$ 的符号以写出的方程为准。

**第一步靠传播。** [SheetConnection](SheetConnection.lean) 和 [SheetField](SheetField.lean) 直接从标架求出
$$
\nabla_v k = B_r G(k,v)k+r^{-1} P v.
$$
光线旁的 $n$ 个方向相对伸长率为 $1/r$，其余为零。[SheetPulse](SheetPulse.lean) 在每一点得到 $(n-2)q=0$ 和 $d(rq)$ 平行于 $ds$。前者在亮点选出 $n=2$。后者沿等相面内的线段积分，给出 [SheetFalloff](SheetFalloff.lean) 的衰减式。暗区不必除以零。

**第二步靠引力。** [SheetOperator](SheetOperator.lean) 对实际联络求导。再由 [SheetRicci](SheetRicci.lean) 在**全部**方向上取迹。$n=2$ 时，令
$$
J=B_s/r,\qquad X=B_{rr},\qquad Y=B_r/r,\qquad C=2B/r^2 .
$$
[SheetSource](SheetSource.lean) 给出
$$
J=j q^2,\qquad X+2Y=\Lambda,\qquad 2Y+C=\Lambda .
$$
剩下的平直方向要求 $\Lambda=0$。从 $\partial_r(rB)=\Lambda r^2/2$ 积分，再代入 $J$ 即得 $M'$。[SheetIdentities](SheetIdentities.lean) 与 [SheetClass](SheetClass.lean) 也逐项核过反向。因而 $\Lambda\ne0$ 会在**剩下方向必为平直直积**的前提下选出四维。换成有自身曲率的额外空间，[纯辐射和相同宇宙项就要分开问](EXTRA.zh.md)。仍为纯辐射且宇宙项非零时，存在与四维解在共同区域同答的六维解，两边的宇宙项数值不同。若数值也须相同，在额外方向加磁场仍可保留共同的光向读数，类时能量却会改变。

[SheetEinstein](SheetEinstein.lean) 把任意维度的计算接到无挠度量联络、曲率和迹。四维时另与仓库原有的标架曲率逐项相等。[SheetBalance](SheetBalance.lean) 的 `Solution.balance` 把同一个应力接回[九条光向的面积与热量检验](../optics/README.zh.md)。此处用到了给定的场方程及匹配的耦合，不能据此声称已从因果先后推出平衡律。

<a id="lift"></a>
## 让另一个解释真的走一遍

从上面的任一有亮点的四维解出发，取 $\Lambda=0$。在任意更高有限维空间里选择三个正交单位方向，保留原来的 $B,f,j$，其余方向都归入 $z$。[SheetLift](SheetLift.lean) 的 `lift` 再次检查高维方程。它允许任何符合条件的脉冲。

记保留三个方向的嵌入为 $T$，丢弃其他方向的投影为 $Q$。$QT$ 是恒等。两张图的标架和逆都与这两个线性操作相容。

* 共同方向上的局部度量、场、应力、联络、完整的曲率作用都相同。高维那一边重新取迹，Ricci 也相同。见 [SheetTransfer](SheetTransfer.lean)、[SheetTides](SheetTides.lean) 与 [SheetHidden](SheetHidden.lean) 的 `Agreement`。
* 对高维中任意切向量 $w$，有 $g_4(Qw,Qw)\ge g_D(w,w)$。时间分量保持。[SheetRoutes](SheetRoutes.lean) 把每段因果路径投回去，任意有限接续仍成立。反过来可以直接嵌入。因而在 $r>0$ 中，任意共同端点的可达性相同，允许途中离开切片。
* [ClockPaths](ClockPaths.lean) 允许带一个读数 $t$，沿每段满足 $0\le\dot t$ 且 $\dot t^2\le g(\dot x,\dot x)$。两边可达到的读数下界完全相同。还可把路径限制为严格类时。绕路本身的钟可以走得更少。
* [SheetSpare](SheetSpare.lean) 找到一个额外单位方向 $d$。$(1,d)$ 在局部标架中是新的光方向，$d$ 上的横向伸长率为零。它可以被一个能朝该方向做实验的装置认出。[SheetRound](SheetRound.lean) 验证本模型中整个横向空间等速伸长恰好要求没有这种方向。

在[实际的双闪光和两台接收器](STATIONS.zh.md)里，第一站、第二站的读数彼此不同。拿四维和高维两种解释比较，同一站的整段记录却都相同。这正指出一条看似成功的维数检验从何处借用了答案。用[早一拍和晚一拍的送达结果](../charts/RANK.zh.md#access)做检验时，在同一个解里只改变能在哪里布点，答案就会从四变成至少五。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
