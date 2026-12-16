# 在暗处能分辨两种解释吗？

2026-12-15 · [原问](../README.zh.md#look) · [场与引力](EXPANSION.zh.md) · [单站预报](STATIONS.zh.md)

**能分辨一次光滑的钟尺缩放与一类真正不同的几何。** 最有用的读数可以选在两次闪光之间。两位观察者在同一事件交会，各自在两条共同的臂上测潮汐。若共用单位，各人先作两臂之差，再比较两人的差。若各有自己的单位，各加测一条臂作参考。这里给出一个一定能分开的例子和一个少测一次就会误判的例子。

<a id="arms"></a>
## 先让替代解释不受场方程限制

采用 $+---$ 和仓库[曲率号差](../curvature/FrameCurvature.lean)。未来单位速度 $v$，单位空间臂 $a$，$G(v,a)=0$。读数为
$$
K(v,a)=G(R(v,a)v,a).
$$
这是测地偏离中每单位臂长、以固有时求二阶导的**向内**分量。臂长、钟速已在当地归一化。假设可理想地读出这个极限。即使持表人需要推力才能保持位置，用来测潮汐的也是局部自由试体。仪器构造和排除推力、旋转与噪声的实验过程没有从场方程推出。

让替代模型使用任意正光滑函数 $h$，取度规 $h^{-2}\eta$，$\eta$ 平直。保留所有光锥，不限制物质。[ScaleCurvature](ScaleCurvature.lean) 先求实际曲率。[TwoArms](TwoArms.lean) 的 `arm` 把任一对相互正交的速度和臂的读数写成
$$
K(v,a)=d(v,v)-d(a,a)-c .
$$
$d,c$ 由该点的标尺变化决定。让 $v,z$ 都垂直于两条共同的臂 $a,n$，消去 $d,c$ 就得到
$$
K(z,n)-K(z,a)=K(v,n)-K(v,a). \tag{1}
$$
`flat_test` 对任意这样的四个向量成立。只要一次违反，就排除了这种缩放。一次相等不能确认时空共形平直。

<a id="five"></a>
## 先前四个数会放过什么

在[平直横截面的解族](EXPANSION.zh.md#family)中选径向单位速度 $v$。记 $\alpha(v)=G(k,v)$，$\beta(v)=G(\ell,v)$，$n=\beta(v)k-\alpha(v)\ell$ 指向光的前进方向。取参与伸长的两条正交单位臂 $a,b$。另两位观察者速度
$$
w=(5v+3n)/4,\qquad z=(5v+3b)/4 .
$$
相对速度均为光速的 $3/5$。[SheetSpeeds](SheetSpeeds.lean) 与 [SheetControl](SheetControl.lean) 验证归一化与正交。

| 谁测 | 哪条臂 | 记号 |
|---|---|---|
| $v$ | $a$ | $A$ |
| $v$ | $n$ | $X$ |
| $w$ | $a$ | $B_1$ |
| $z$ | $a$ | $B_2$ |
| $z$ | $n$ | $H$ |

先只交出前四个数。在解族内，[SheetTidal](SheetTidal.lean) 给出

$$
A=J\alpha(v)^2+Y,\quad X=B_{rr},\quad B_1=J\alpha(v)^2/4+Y,\quad
B_2=(25A-9C)/16,
$$

其中 $B$ 是度规势，$Y=B_r/r,\ C=2B/r^2,\ J=B_s/r$。因而可从四个数复原
$$
P=\tfrac43(A-B_1),\quad Y=(4B_1-A)/3,\quad C=(25A-16B_2)/9 .
$$

再量第一位的能量密度 $E=T(v,v)$。[SheetSample](SheetSample.lean) 的 `local_test` 在展开秩已为 2 时给出这一点的 Einstein 方程的充要条件
$$
P=jE,\qquad X=C,\qquad 2Y+C=\Lambda,\qquad
\Lambda=0\ \text{或所有横向方向都参与展开}.
$$
$\kappa=2j$。$\Lambda,j$ 若预先给定，可以逐项检验。若亮点处两者都拿来拟合，$E>0$ 时两条等式各定一个数。还要比较其他事件才能检查这两个数是否保持恒定。最后关于剩余方向的条件另有几何来源。

**一度容易把这个推导读得太强。** 只看四个潮汐数，任意一组实数都能由某个光滑的平直度规缩放在一个事件上仿出。取 $h(x)=\exp(G(Dx,x)/2)$，调自伴的 $D$，甚至能保留 $h(0)=1,dh(0)=0$。见 [QuadraticRuler](QuadraticRuler.lean)、[FourTides](FourTides.lean) 和 [FifthTide](FifthTide.lean) 的 `imitate`。它仿的是四个几何数，没有要求仿出同一个物质场或满足同一条源方程。误判的原因在于从四个数还原 $C,Y$ 时，已经用到了一种特定的几何。

现在交出第五个数。替代模型无论怎样取标尺，都必须给 $H=B_2+X-A$。在同一配置下，满足这个等式也就能仿出五个数，见 [TidalLimit](TidalLimit.lean) 的 `test_iff`。在已分类的脉冲解中却有

$$
H-B_2-X+A=\frac9{16}(X-2Y+C)=\frac{27M(s)}{8r^3}.
$$

这个残差与 $\Lambda$ 无关。它来自[直接求曲率](SheetComponents.lean)及[补测的臂](SheetControl.lean)。回头看，**若只为排除共形平直，所需的是同两位观察者各测两条臂**。顺光运动的 $w$ 及 $B_1$ 没有进入式 (1)。

<a id="units"></a>
## 两位观察者没有共同单位

一位观察者在自己的三条臂上共用同一正倍率，另一位可以有不同的正倍率。每一条臂的零点已校正。在两人相对运动的平面里，第一人取臂 $b$，第二人取 $b'=(5b+3v)/4$。[BoostPlane](BoostPlane.lean) 从曲率的反对称性和多线性证明
$$
U=K(v,b)=K(z,b')=V .
$$
这个等式适用于一般四维光滑标架，不要求平直。[SharedPlane](SharedPlane.lean) 还核对了任意维上述解族里的参考值 $U=V=A$。

用每个人自己的仪表值算
$$
\mathcal D=(H-B_2)\,U-(X-A)\,V .
$$
[RelativeArms](RelativeArms.lean) 证明，两套单位换算只把它乘上两个正倍率的积。任意平直度规缩放都给零。若参考值为零，这个比较可能失去分辨力。两条臂共有的加性偏置会在差中抵消，却会留在参考值中。

[双闪光](STATIONS.zh.md)取 $\Lambda=0$，$M=1+j\int_0^s f^2$。在中间暗段，**电磁场恰为零**，$M>0$，$A=-M/r^3$。由 [DarkTest](DarkTest.lean)，即使用独立单位，$\mathcal D$ 仍严格为负。闪光前已有正的背景项 $M(0)=1$，不能把暗段的全部潮汐归因于第一段光。这里用到了局部潮汐，单独一个光锥或一对钟面数字没有提供这项信息。这个判据对四维和[保留同一切片的高维解](EXPANSION.zh.md#lift)也会同答。

<a id="motion"></a>
## 若只有一位正在移动的观察者

还有一条带导数的核对，仍限于这族几何。令 $\theta=-G(\nabla_a k,a)/\alpha(v)$，$U_v=2\alpha(v)\beta(v)$。用固有时沿轨迹求 $\dot C$，则
$$
\frac{\theta\dot C+(C-Y)(U_v\theta^2-C)}{2\theta^2}=J\alpha(v)^2 .
$$
[SheetDrift](SheetDrift.lean)、[SheetObserver](SheetObserver.lean) 和 [SheetLocal](SheetLocal.lean) 不要求速度只沿径向，$U_v$ 记录相对该平面的运动。此处需独立知道光向、伸长率和运动方向，还要有一段邻近读数。径向且保持 $r$ 时 $U_v=1$，$\theta=\sqrt C$，代入源方程后有 $d\sqrt C/d\tau=jE$。因此真正积分能量密度和[累计场幅](../optics/CURVED.zh.md)会回答不同的问题。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
