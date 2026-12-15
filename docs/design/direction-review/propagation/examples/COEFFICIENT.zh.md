# 电磁应力里的四，是否已经预设了四维？

2026-12-15 · [原问](../README.zh.md#look) · [一个观测者的判据](OBSERVER.zh.md#derivation) · [无源方程](../optics/FIELD.zh.md)

我们用过一个含 $n-4$ 的维数公式。它借了电磁应力里的 $1/4$。如果取这个分数是因为先认定时空四维，再拿它检验四维，推导会原地打转。

先撤掉这项，连应力该有哪些项都暂时不写。保留可检验的一条物理假设。一束光沿任意方向 $k$ 通过时，一个对称响应 $S$ 的光向收缩满足
$$
  g(Sk,k)=-\kappa\, g(Ak,Ak).
$$
这里 $A$ 是把电磁二形式升起一个指标得到的算子，$\kappa$ 在整片区域取同一个值。$S$ 也升了一个指标。取有限维、号差 $+,-,\ldots,-$，使用光滑标架的无挠度量联络。让 $A$ 满足无源 Maxwell 方程。

**若还要求 $S$ 守恒，就只剩一个与地点无关的自由常数。** 记 $b=\operatorname{tr}(A^2)$。在一个连通开区域上，以上对 $S$ 的要求合起来，恰好等价于
$$
 S=\kappa\left(A^2-\frac{b}{4}I\right)+C I .
$$
[SourceRecovery](SourceRecovery.lean) 的 `recover` 核对了两个方向。改变 $C$，光向收缩和散度都不改变。除非另有一次标定，不能据此令 $C=0$。取 $\kappa=1,C=0$ 时得到[原先的电磁应力](../optics/BeamStress.lean)。可与 [Ortaggio、Podolský、Žofka 的式 (7)–(9)](https://arxiv.org/pdf/0708.4299#page=3) 对读，注意号差和单位。

<a id="test"></a>
## 能分辨不同解释的两次读数

对同一片区域的两点取差，时空总维数记作 $n$。常数项消去，
$$
 4\,\Delta\operatorname{tr} S=(4-n)\,\kappa\,\Delta b .
$$

[TwoTrace](TwoTrace.lean) 的 `equal_trace` 给出全部情形。**两处响应的迹相等，当且仅当 $n=4$、$\kappa=0$、两处 $b$ 相等三者中至少一个成立。** 因此非零耦合下，应当找能让 $b$ 改变的场，再比较两次响应。只问一个点的迹是否为零，会把常数项误当作维数信息。

[TrialCoefficient](TrialCoefficient.lean) 直接让另一种解释参与检验。试写 $S_\alpha=\kappa A^2+(C-\alpha b)I$。它守恒，当且仅当 $\alpha=\kappa/4$ 或 $b$ 在整片区域恒定。后一种情形下，改动任意 $\alpha$ 都能由改动 $C$ 抵消。用[纯辐射](RADIATION.zh.md)反复检验会遇到更强的退化。即使强度不同、回声不同，仍有 $b=0$，连 $C$ 都不用改。

这里不能把两次迹读数当成已经取得的实验数据。迹要覆盖所有方向。如果仪器只够到[共同切片](EXTRA.zh.md)，它可能连两个迹中的一个都读不全。把定义好的应力代进公式也不能独立检验应力。还要从别的响应或实际运动得到待比较的量。

<a id="why"></a>
## 两个二从何而来

光向数据不能看见 $f I$，因为 $g(k,k)=0$。反过来，两个对称二次型在所有光方向上一致，差必为度量的倍数。[零锥证明](../gravity/NullForm.lean)和 [RestOffset](RestOffset.lean) 因而先给出
$$
 S=\kappa A^2+f I .
$$
此处 $f$ 还可以处处不一样。由任一固定单位时间向量 $u$，可写成 $f=g(Su,u)+\kappa g(Au,Au)$，因此也知道了它的可微性。

令 $P_v(u)=(\nabla_u A)v$，$M_v(u)=(\nabla_v A)u$，$\dagger$ 表示度量伴随。无源方程的两部分分别给出
$$
 M_v=P_v-P_v^\dagger,\qquad \operatorname{tr} P_v=0 .
$$
第一式还用到 $A$ 的反对称性对协变导数仍成立，见 [FieldTraceIdentity](FieldTraceIdentity.lean) 的 `signed`、`exchange`。于是

$$
\begin{aligned}
 d b(v)
   &=\operatorname{tr}(M_v A+A M_v)\\
   &=2\operatorname{tr}(A M_v)
    =4\operatorname{tr}(A P_v),\\
 (\operatorname{div} A^2)(v)
   &=\operatorname{tr}(P_{Av})+\operatorname{tr}(A P_v)
    =\operatorname{tr}(A P_v).
\end{aligned}
$$

第一个二来自平方的两项，第二个二来自 $\operatorname{tr}(A P_v^\dagger)=-\operatorname{tr}(A P_v)$。没有在取迹时数出四个方向。[EndDerivative](EndDerivative.lean) 和 [FrameChange](FrameChange.lean) 从作用在逐个向量上的实际导数出发。移动标架引入的交换子取迹为零。[FieldSquare](FieldSquare.lean) 算出上面两行。

[IsotropicChange](IsotropicChange.lean) 和 [VacuumTrace](VacuumTrace.lean) 再把散度为零写成 $4df+\kappa\,db=0$。[ConstantShift](ConstantShift.lean) 在同一连通区域上推出 $f=C-\kappa b/4$。这最后一步使用了 $\kappa$ 为常数。若允许耦合随地点变化，求导时会出现额外项。

把 $S$ 换成从标架算出的 Einstein 张量，可[用标量曲率做同一检验](GRAVITY.zh.md#pair)。这里要区分两种改动。若同时改变几何与物质两侧的迹项，[整族改写](GRAVITY.zh.md#choices)仍会满足同一套方程。若各自都要守恒，两侧能辨认系数所需的变化也不同。

四从二形式的代数和微分方程中出现。要再把它同维数联系起来，需要响应如何随场变化的独立事实。为什么光向响应是这里的二次式，为什么场是二形式，都还留在这段推导之前。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
