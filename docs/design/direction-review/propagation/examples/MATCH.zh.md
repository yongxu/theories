# 什么时候一次当地读数就够了？

2026-12-15 · [原问](../README.zh.md#look) · [膨胀解](EXPANSION.zh.md) · [平面波反例](RADIATION.zh.md) · [潮汐对照](TIDES.zh.md)

**先看这次读数还要分辨什么。** 如果两种解释之间只剩一个整片通用的比例，在一个亮点比较一次能量密度就够了。最难的部分是证明其他自由度已经用完。让另一边任意改变钟尺比例，任意安排亮度，再看什么会迫使它们处处一致。

取[这里的四维解](EXPANSION.zh.md#classification)，在整片 $r>0$ 上满足无源 Maxwell 方程和 Einstein 方程。引力耦合 $\kappa=2j>0$，至少有一处亮点。允许 $M$ 变号，有暗段，甚至整段 $M=0$。另一边也有四维光滑 Lorentz 标架。**没有要求另一边也取同样的度规形式。**

用光滑映射 $C$ 指出对应事件。暂时只让微分 $C_*$ 保留并反映每个事件的未来锥。两边可用不同坐标。没有指定哪些类时轨迹是自由落体，也没规定钟速。记 $g$ 为原度规，$\widehat g$ 为另一边的度规。先前的[光锥结果](../charts/Conformal.lean)给出
$$
C^*\widehat g=\phi^{-2}g,\qquad \phi>0 .
$$
$\phi$ 仍可随事件变化。下文的度规比例是长度比例的平方。

<a id="input"></a>
## 两边各自已经知道什么

另一边有一份对称应力张量 $\widehat T$，在各自标架内按[九个光方向](../gravity/NineRays.lean)逐点检验
$$
\widehat{\operatorname{Ric}}(n,n)=\widehat\kappa\,\widehat T(n,n).
$$
对光滑应力，可在每一处、每一个方向各取一束光，检验[面积与热量之差的极限](../optics/NineGaps.lean)。[ChosenBundles](ChosenBundles.lean) 允许各处各向的取样时序、加速度和光束都不同。一束通过就够。这里用了无穷小极限，并在整个开区域上提出条件。**有限个点通过检验不够。** 下面两种比较只用九个方向的条件，允许另一边有未定的迹项。

### 只对照辐射方向和暗区

让 $k$ 为原解的光向，$\alpha=g(k,\cdot)=ds$，在标架里 $T=q^2\alpha\otimes\alpha$。给另一种解释下列自由
$$
C^*\widehat T=w(x)\,\alpha\otimes\alpha,\qquad q(x)=0\Longrightarrow w(x)=0.
$$
没有给定 $w$ 的数值或比例。对方甚至可以尝试略掉某次闪光。[SheetDirection](SheetDirection.lean) 证明，若每处的光向检验都通过，则存在**一个**常数 $a>0$ 使
$$
C^*\widehat g=a g,\qquad \widehat\kappa\, w(x)=\kappa\,q(x)^2.
$$
因此固定相同耦合时，连整个协变应力张量都可以原样保留。还不能说钟已经相同。

**暗处也没有光，必须事先知道吗？** 指定同一个可能的辐射方向，再加入[当地的能量收支检验](CONSERVATION.zh.md)，可以从方程推出两边暗区相同。若把这两条依据都拿走，[一个反例](CONSERVATION.zh.md#dark)甚至让全部光向都通过。换成两套完整的 Einstein–Maxwell 解后，处处[对照能量密度与指定方向的能流](INCOMING.zh.md#iff)，恰好能判断是否只剩常数倍率。

在任意亮点取任意未来单位速度 $v$。另一边找沿 $C_*v$ 正方向的观察者，让他在当地用自己的钟得到单位速度 $z$。[UnitTangent](UnitTangent.lean) 验证这就唯一选定了 $z$。双方无需知道两只钟的比例。用共同能量单位比较两位观察者的能量密度
$$
E=T(v,v)>0,\qquad \widehat E=\widehat T(z,z).
$$
固定 $\widehat\kappa=\kappa$，[SheetSingle](SheetSingle.lean) 与 [SheetReading](SheetReading.lean) 的 `one_comparison` 给出
$$
a\,\widehat E=E,\qquad
\boxed{\quad \widehat E=E\ \Longleftrightarrow\ C^*\widehat g=g\text{ 在整片成立}.\quad}
$$
若两个候选解都从同一个亮点预言不同的能量密度，校准过的仪器在这里就能分开它们。若在暗处，两个零不能定出 $a$。若仪器倍率也可任意调整，亮点的一次数字仍不足。判据使用的是理想局部读数，未采集现实数据。

### 对照完整电磁二形式

也可以给出另一种独立依据。要求 $C^*\widehat F=F$，用双方各自的度规从电磁二形式算应力。这里**已经给定绝对的场幅标准**，还要知道两边使用的耦合。

[SheetRigidity](SheetRigidity.lean) 与 [SheetCalibration](SheetCalibration.lean) 从同样的光向检验推出
$$
C^*\widehat g=\frac{\widehat\kappa}{\kappa}\,g.
$$
所以 $\widehat\kappa$ 也必须为正。耦合相同就无须再比较一次能量。此时由[换图后的自由落体](../charts/Trajectory.lean)与[能量读数](../charts/ChartEnergy.lean)，对应的钟和场会逐次同答。此处只判断给定映射拉回的几何，未断言 $C$ 在全局上一一对应。

[平面波](RADIATION.zh.md#pair)却可以保留同一二形式、同一耦合和每个光锥而让钟速分开。下文用到的横向膨胀和潮汐对比在那一对解里消失了。有关一般零型电磁场下共形相关的不同解，另见 [Hruška 与 Žofka 的研究](https://utf.mff.cuni.cz/publications/index.php?action=detail&id=451)。

<a id="proof"></a>
## 为什么变化不能藏在钟尺里

**先把未知比例放到原图上。** 记 $G$ 为单位标架里的 Lorentz 内积，取 $N=\nabla\phi$、$H(u)=\nabla_u N$。将原标架乘 $\phi$，这正好给出拉回度规的单位标架。[ConeUnits](ConeUnits.lean) 由 $C$ 的微分直接求出这一步。记带撇的分量为新单位标架下的分量。[RateConnection](RateConnection.lean)、[RateCurvature](RateCurvature.lean) 与 [RateRicci](RateRicci.lean) 逐项计算出
$$
\operatorname{Ric}'(u,v)=\phi^2\operatorname{Ric}(u,v)
+\phi\big(\operatorname{tr}H\,G(u,v)+2G(Hu,v)\big)
-3G(N,N)G(u,v).
$$
九向检验定下 Ricci 除度规倍数外的部分。原来的应力在两种比较中都沿 $\alpha\otimes\alpha$，另一边也一样。由[两边相减](AlignedRicci.lean)可写
$$
H(u)=\sigma u+b\,\alpha(u)k .
$$
这里的 $\sigma$ 来自 $G(\ell,Hk)$，$G(\ell,k)=1$。它可以求导。[ShapeDerivative](ShapeDerivative.lean) 没有要求先选出一个光滑的迹项。

**同一个导数有两种读法。** 换序计算对 $N$ 的两次协变导数。因为 $\nabla_k k=0$，在垂直于 $k$ 的方向上 [ShapeCommutator](ShapeCommutator.lean) 给出
$$
G(z,R(k,v)N)=(k\sigma)\,G(z,v),\qquad G(z,k)=0 .
$$
令 $a_1$ 为一条横臂。取 $(z,v)=(k,\ell)$ 和 $(a_1,a_1)$，由 [SheetFocus](SheetFocus.lean) 得
$$
k\sigma=-B_{rr}\alpha(N)=-\frac{B_r}{r}\alpha(N),\qquad
\left(B_{rr}-\frac{B_r}{r}\right)\alpha(N)=\frac{3M(s)}{r^3}\alpha(N)=0.
$$
用到了 $B=M(s)/r+\Lambda r^2/6$。这里 $M$ 是平面截面解中 $1/r$ 项的系数，不能套用球对称 Schwarzschild 坐标里质量的正负号。

当 $M\ne0$，在邻域内有 $\alpha(N)=0$。沿任意 $v$ 求导得
$$
0=G(\nabla_v k,N)+G(k,Hv)=r^{-1}G(Pv,N)+\sigma\alpha(v).
$$
取 $v=\ell$ 得 $\sigma=0$，于是所有展开方向上 $N$ 的分量为零。沿横臂再求一次导数，用 $\nabla_{a_1}a_1=r^{-1}\ell-(B/r)k$ 得 $G(\ell,N)=0$。在四维，亮点迫使展开秩为 2，正好用完所有横向方向。故 $N=0$，$H=0$。见 [SheetSide](SheetSide.lean)、[SheetFixed](SheetFixed.lean) 和 [SheetContrast](SheetContrast.lean)。

**还有整段零质量的可能。** 亮点上 $M'=jf^2>0$，所以即使 $M$ 穿过零，附近也有 $M\ne0$ 的点。由连续性，所有亮点都满足 $N=H=0$。暗处两边都没有辐射，因此 $b=0$。至此整片都有 $H=\sigma I$。再交换一次协变导数并取迹，就得到
$$
\nabla_v N=\sigma v,\qquad v\sigma=-\operatorname{Ric}(v,N)/3.
$$
沿短线段这是关于 $(\sigma,N)$ 的齐次线性方程。由一个亮点的零初值和区域连通性，整片都为零。见 [NearbyContrast](NearbyContrast.lean)、[ScalarHessian](ScalarHessian.lean)、[StationaryRate](StationaryRate.lean) 与 [SheetUniform](SheetUniform.lean)。没有假设实解析性。

剩下常量 $\phi$。此时 Ricci 在新标架中乘 $\phi^2$。若只给辐射方向，另一个应力的系数是 $\phi^2w$。若保留二形式，[ConeMatter](ConeMatter.lean) 给出的应力系数则是 $\phi^4q^2$。把两个幂次放进同一个[光向等式](SheetWeight.lean)，便得开头的两个结论。

<a id="free"></a>
## 把仍然可选的两个倍率都做出来

对每个上述原解，任选 $c,L>0$。在纵向把事件标记改为 $(s',r')=(cs,cr)$，横向坐标保持。给另一套解选
$$
\widehat M(s')=cM(s'/c),\quad \widehat f(s')=L f(s'/c),\quad
\widehat\kappa=\kappa/L^2,\quad \widehat\Lambda=\Lambda/c^2.
$$
[StretchPair](StretchPair.lean) 的 `stretched` 同时给出全域双射、光锥检验、两套场方程和三种读数的换算
$$
 C^*\widehat g=c^2 g,\quad C^*\widehat F=Lc F,\quad
 C^*\widehat T=L^2 T,\qquad \widehat E=(L/c)^2 E .
$$
若要保持同一个非零宇宙学常数，必须再令 $c=1$。若 $\Lambda=0$，取 $c=2,L=1$ 保留耦合、方向、暗区和协变应力，另一只钟走两倍时间，能量密度只有四分之一。仪表增益若也能乘四，两边又会显示同一个数。取 $L=1/c$ 则二形式完全相同，耦合变为 $c^2\kappa$。两条判据各有自己的校准前提。

**还没有从因果次序推出单位或维数。** 两条判据都依赖整片光滑四维几何、光向检验和相互对应的实验。若能接触的只是一张共同切片，[高维解](EXPANSION.zh.md#lift)仍然能对这些实验给出同样的答案。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
