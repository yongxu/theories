# 光还没来，凭什么说另一边也是暗的？

2026-12-15 · [一次读数能做什么](MATCH.zh.md) · [原解](EXPANSION.zh.md#classification) · [原问](../README.zh.md#look)

[上次校钟](MATCH.zh.md#input)用到了一个条件。若这里没有光，在另一套解释中也没有光。假如这段历史根本没有记录，先替两边划好相同的暗区，就把需要查明的一部分写进了前提。

现在允许对方在暗处添光。**只要指定同一条辐射方向，并要求能量在当地收支相符，暗处也会被方程确定。** 这里的方向条件很强。连原来无光、无从辨认光向的地方，都要求另一边若有光就沿指定的方向走。以下把这笔借用和亮度分开。若连原来的方向也可改变，[一束斜向来波](INCOMING.zh.md#past)让两套完整的无源 Einstein–Maxwell 解在后来整片重合，仍在早先暗处给出不同答案。

## 一个地点各选一位观察者

原解仍取四维、整片 $r>0$ 的膨胀解，至少一处有光，$\kappa=2j>0$。在光滑事件对应 $C$ 下，逐点保留并反映未来锥。写
$$
 C^*\widehat g=\phi^{-2}g,\qquad
 T=q^2\,\alpha\otimes\alpha,\qquad C^*\widehat T=w\,\alpha\otimes\alpha,\quad \alpha=ds=g(k,\cdot).
$$
$\phi>0$ 和 $w$ 都待定。$\widehat T$ 在另一片四维区域里对称、分量可微。每处做[九个光向的检验](ChosenBundles.lean)，$\widehat\kappa>0$ 固定。两边都用连通的开区域。应力正则性、对称性和光向检验覆盖目标区域，方向对应只要求在映像上成立。

在出现分歧的地方，即 $q=0$ 而 $w\ne0$，在另一边选一位未来单位观察者 $z$，要求
$$
(\widehat\nabla^\mu\widehat T_{\mu\nu})z^\nu=0 .
$$
每个地点可选不同的人。其操作含义是在当地惯性标架里核对一个小体积内能量密度的变化与各面的净流出。需要邻域内的变化率，单次能量读数没有这个信息。若事先不知道哪里有分歧，可在目标一切有光处检验。完整的应力守恒当然也足够。

[LocalBalance](LocalBalance.lean) 与 [ConservedLight](ConservedLight.lean) 给出同一个常数 $a>0$，满足
$$
 C^*\widehat g=a g,\qquad
 \widehat\kappa\,w=\kappa\,q^2,\qquad
 w=0\ \Longleftrightarrow\ q=0 .
$$
在任意一处原本有光的事件，沿同一未来类时方向，比较双方**各自单位速度**测得的能量密度 $E,\widehat E$。即使耦合不同也有
$
 \kappa E = a\,\widehat\kappa\,\widehat E > 0.
$
两边要有独立的参照，把耦合乘能量密度换到同一曲率单位。这两个乘积相等当且仅当 $a=1$。耦合相同时才可直接比能量密度。若连参照都可一同缩放，裸数字不能判断物理差别。`Calibrated` 只说 $C$ 在原区域上逐点保留度规，未要求它是一一对应的全局映射。

下面的余项 $L$ 也满足 $a(L\circ C)=\Lambda$。若给的是另一边完整的 Einstein 方程，[SheetNoDarkAssumption](SheetNoDarkAssumption.lean) 中的 $L$ 就是 $\widehat\Lambda$。独立知道两边有相同的非零宇宙学常数时，连这一次读数也可省掉。光向检验本身没有给出这个常数的数值。

<a id="why"></a>
## 为什么只剩一个分量

把目标方程中的 $R_{\mu\nu}-\widehat\kappa\,\widehat T_{\mu\nu}$ 记为 $Q_{\mu\nu}$。九向相等迫使 $Q=f\widehat g$。对 $L=\widehat R/2-f$，收缩 Bianchi 恒等式给出
$$
 dL(v)=\widehat\kappa\,(\widehat\nabla\cdot\widehat T)(v).
$$
这里 $\widehat R$ 是标量曲率，见 [TraceBalance](TraceBalance.lean)。辐射应力无迹，在对应事件上 $L=f$。换到归一化后的标架，取另一条光向 $l$ 满足 $g(l,k)=1$，就有 $L\circ C=\widehat{\operatorname{Ric}}(l,k)$，右边用目标单位标架分量。[RayReading](RayReading.lean) 同时核对了标量和导数的换算。

新标架中的 $k$ 沿自身仍是测地的，容许改变参数。对任意沿 $k$ 的辐射应力 $I k^\flat\otimes k^\flat$，散度只剩 $k^\flat$ 方向。具体说，求导后有两项乘 $k^\flat$，最后一项正比于 $(\widehat\nabla_k k)^\flat$，也在同一方向。即使不知道强度导数，也可先对 $\alpha(v)=0$ 的分量作此计算。见 [RayDivergence](RayDivergence.lean)、[RayRest](RayRest.lean)、[SheetAxis](SheetAxis.lean)。每一个类时方向都斜穿这张光面，故沿其中一条测得导数为零，就排除了所有方向的变化。

还需说明为何只检查添光的地方。沿用[前证](MATCH.zh.md)的记号，在原标架写
$$
 N=\nabla\phi,\qquad \nabla_vN=\sigma v+b\,\alpha(v)k,\qquad
 2\phi b=\phi^2(\widehat\kappa\, w-\kappa q^2).
$$
若原本有光，前证在当地已得到 $N=\nabla N=0$。两边都暗则上式直接给出 $b=0$。余下的添光点由一位观察者检验。把三者接起来，靠的是如下恒等式
$$
 l(L\circ C)=6b\,(\phi/r-\alpha(N)).
$$
[SheetMixed](SheetMixed.lean) 和 [SheetLevel](SheetLevel.lean) 用曲率交换求得 $l\sigma=b/r-(\Lambda/3)g(l,N)$。把它代进 $L\circ C=\phi^2\Lambda+6\phi\sigma-3g(N,N)$ 的导数，得到[上式](SheetTraceFlow.lean)。结合光面内导数为零，[SheetExtra](SheetExtra.lean) 得到 $L\circ C$ 在整片恒定。

最后不能直接除去括号。[SheetExpansionRate](SheetExpansionRate.lean) 证明括号是新标架沿一个横向测得的膨胀率。它在 $N=0$ 处严格为正。因此在包含所有可能零点的一个开集上 $b=0$，$(\sigma,N)$ 满足[齐次线性方程](StationaryRate.lean)。零初值沿每一小段唯一延续，故该对变量的零集相对开，又由连续性相对闭。它含有一个亮点，由连通性覆盖整片。[SheetGuard](SheetGuard.lean) 由此排除了中途停止膨胀再改变钟尺的可能。[SheetReduced](SheetReduced.lean) 把结论换回双方的单位。

<a id="dark"></a>
## 如果不核对能量收支，增加光向有用吗？

取 $\kappa=2,\ \Lambda=0$。令 $f(s)$ 在 $s>0$ 时为 $e^{-1/s}$，其余为零。用
$$
 M(s)=\int_0^s f(t)^2\,dt,\qquad q=f(s)/r
$$
得到[整片光滑的原解](DarkRuler.lean)。$s\le0$ 完全无光，$s>0$ 处处有光。另一套取
$$
 \psi(s)=\int_0^{-s}\!\int_0^u f(t)\,dt\,du,\qquad
 \phi=1+r\psi(s),\qquad \widehat g=\phi^{-2}g.
$$
[DarkProfile](DarkProfile.lean) 给出 $\psi''(s)=f(-s)$。[RateMap](RateMap.lean) 保留了任意两事件间由有限段可微因果路径给出的可达关系。$s\ge0$ 时 $\phi=1$，$s<0$ 时 $\phi>1$。在新单位标架中取同向、同偏振的实振幅
$$
 \widehat q=\phi q+\sqrt{\phi r}\, f(-2s).
$$
两项没有同时非零的点，平方给出 $\widehat q^2=\phi^2 q^2+\phi r\psi''$。这确实给出[光滑非负的代数电磁应力](DarkStress.lean)。新标架里的系数是 $\widehat q^2$，协变张量拉回后的系数是 $w=\widehat q^2/\phi^2$。

[计算曲率](DarkRicci.lean)得到新单位标架的分量
$$
 \widehat{\operatorname{Ric}}=6\psi'(s)G+2\widehat q^2\,\alpha\otimes\alpha.
$$
其中 $G$ 是标架的 Minkowski 型。**每一个光向都通过**，因为光向收缩总会抹去第一项。亮起后整段钟尺、场和能量密度全部一样，亮点例如 $(s,r)=(1,1)$。但第一项随位置改变。对任意单位未来速度 $v$，[DarkBalance](DarkBalance.lean) 算得
$$
 (\widehat\nabla\cdot\widehat T)(v)=3\phi\, f(-s)\,\alpha(v).
$$
它恰在 $s<0$ 非零。在这个区域，单次能量读数本身也可区分零与非零。散度检验还能单独判定替代解释违背守恒，无须先知道原解在这里是暗的。越靠近波前，非零差额可以越小。没有给出有限噪声下的统一分辨率。

[DarkPair](DarkPair.lean) 给出反例的完整条件。取 [Sheet.two](SheetPlane.lean) 和任一三维空间正交基即可实现，热量检验常数例如熵系数 $1$、温度系数 $1/2$。替代解释通过光向检验却违反守恒，不能作为另一套完整的 Einstein–Maxwell 解。这个差别正好检验了前面多用的那项条件。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
