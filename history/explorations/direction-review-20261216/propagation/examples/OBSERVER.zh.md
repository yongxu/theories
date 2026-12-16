# 用同一位观测者检验维数和引力响应

2026-12-15 · [原问](../README.zh.md) · [用钟检验维数](../charts/RANK.zh.md) · [四维与六维的同一场实验](EXTRA.zh.md)

一个人只能沿着自己能走的方向做实验。如果整套装置都留在同一个四维区域里，即使把所有送达答案都拿到手，他也可能漏掉别的方向。引力会不会把这个遗漏暴露出来？

有一个精确的问法。取有限维，度量号差 $+,-,\ldots,-$。把观测者的未来单位速度记为 $u$。令 $F(v,w)=g(Av,w)$ 为电磁二形式，$Y$ 为升了第一个指标的 Ricci 算子。记三项数值

$$
 \rho=g(Yu,u),\qquad Q=-g(Au,Au),\qquad E=T(u,u).
$$

$\rho$ 是观测者方向上的 Ricci 收缩，$Q$ 是他测到的电场强度平方，$E$ 是电磁场的总能量密度。下文把电磁常数并入场和引力耦合 $\kappa>0$ 的单位中。

<a id="one"></a>
## 一个等式，两种检验

若 Maxwell 场是全部物质源，且该点满足带常数项的 Einstein 方程，时空总维数 $n$ 一定满足

$$
 \boxed{\ (n-4)(\rho-\kappa Q)=2(\Lambda-\rho+\kappa E)\ }.
$$

* 已独立知道 $\kappa,\Lambda$，并能得到这三项数值。当 $\rho\ne\kappa Q$ 时，右边除以 $\rho-\kappa Q$ 再加四，就只能得到一个维数。在四维，等式化成 $\rho=\Lambda+\kappa E$。若 $\rho=\kappa Q$，维数从等式中消失，只剩 $\Lambda=\kappa(Q-E)$。
* 已从[早晚查收](../charts/ReadingDimension.lean)独立得到了 $n$。给定对称的 Ricci 和反对称的场。此时若**每个光方向** $k$ 都满足 $\mathrm{Ric}(k,k)=-\kappa g(Ak,Ak)$，加上框内这一个类时条件，恰好等价于该点的 Einstein 方程。见 [OneReading](OneReading.lean) 的 `complete_local` 和 `timed_balance`。没有独立定下 $\Lambda$ 时，这一式也可以用来给它赋值。在任意一组孤立的读数中，各处给出同一个数还需要检验。[若给出连通区域上的实际几何与无源场](GRAVITY.zh.md#equation)，以及处处相同的光向响应规律，这个共同常数的存在就能推出。

两种读法分别把场方程和维数当作已知。拿第一种推回的数去做第二种，代数上必然通过。

<a id="derivation"></a>
## 四从哪一行出现

令 $s=\operatorname{tr}Y$，$b=\operatorname{tr} A^2$。采用[电磁应力](../optics/BeamStress.lean)和场方程
$$
 T(v,w)=g(A^2v,w)-\tfrac14 b\,g(v,w),\qquad
 Y-\tfrac12 s I+\Lambda I=\kappa(A^2-\tfrac14 b I).
$$
取迹，代入 $u$，再利用 $A$ 的反对称性分别得到
$$
 (1-n/2)s+n\Lambda=\kappa(1-n/4)b,\qquad
 \rho-s/2+\Lambda=\kappa E,\qquad E=Q-b/4 .
$$
消去 $s,b$ 就是框内等式。过程不除以 $n-2$、$b$ 或场强，暗处也成立。反推时，所有光向数据只保证 $Y-\kappa A^2$ 是恒等算子的某个倍数，见[零锥上的二次型](../gravity/NullForm.lean)。倍数必为 $\rho-\kappa Q$。把这个形式代入迹式，正好缺上面的类时条件。

[MaxwellObserverLaw](MaxwellObserverLaw.lean) 的 `scalar`、`reading`、`rank` 和 `four` 逐步核对了推导。$n-4$ 来自二形式应力的 $1/4$ 和 Einstein 张量的 $1/2$。可对照 [Ortaggio、Podolský、Žofka 的式 (7)–(10)](https://arxiv.org/pdf/0708.4299#page=3)，需换算号差和单位。若撤掉电磁应力的形式，[光向响应加守恒能否重新给出四分之一](COEFFICIENT.zh.md)？可以，仍有一个自由常数。这里没有从因果先后得到这两个系数。$n=4$ 使任意二形式的这一应力无迹。单束纯辐射在别的维数也可以无迹。

<a id="compare"></a>
## 两套解释在什么地方分开

两边引力耦合相同，在各自世界里取到相同的 $\rho,Q$，总能量分别为 $E,H$，宇宙项分别为 $\Lambda,\Gamma$。记两个时空的实际总维数为 $n,m$，则

$$
 (m-n)(\rho-\kappa Q)=2\big(\Gamma-\Lambda+\kappa(H-E)\big).
$$

[CompareObservers](CompareObservers.lean) 的 `Reading` 只要求三项数值来自同一事件和同一单位观测者。比较式不要求两边的时空有共同切片，也不以能先测得维数为前提。`slice_reading` 说明有共同切片时如何配对。`Reading.test` 另证，若能完整布点且有合适的时间函数，可以用这位观测者的初速安排起点的钟，独立核对这套几何的维数。联络、曲率、取迹和无源场都用[同一套标架](ResponseModel.lean)。两边的宇宙项相同且 $\rho\ne\kappa Q$ 时，能量相同与维数相同等价。若只给出共同区域里的收发记录，便不能把那个上限冒充 $m$。见[同一时空里两种布点权限](../charts/RANK.zh.md#access)。

还有一个看似能免去 $\Lambda$ 的办法。在同一世界作两次实验，取差得到
$$
 (n-4)\Delta(\rho-\kappa Q)=2(\kappa\Delta E-\Delta\rho).
$$
分母 $\Delta(\rho-\kappa Q)$ 必须非零。两次闪光再不一样，若它们都是[同族纯辐射](SheetLocalTrace.lean)，就都满足 $E=Q$、$\rho-\kappa Q=\Lambda$，差式只给出 $0=0$。[曲面乘积构造](EXTRA.zh.md)让这一失败在整片区域上发生。

<a id="access"></a>
## 这位观测者到底能拿到什么

三个量都在一个事件上定义。所需实验却有不同的范围。$\rho$ 在定义中取遍了全部方向的潮汐迹。只在三条空间臂上试探，未必得到了这个迹。$Q$ 可从 $Au$ 的模平方计算。$E$ 还含有全场的收缩。按四维事先列好的分量算 $E$，就可能恰好略过[额外方向的磁场](EXTRA.zh.md#magnet)。

所以这里给出了两套解释对独立读数的**相容条件**。要把它变成现场的测量法，还要交代这几种响应怎样被仪器分别读出，读数中有没有已经用过要判断的维数。由光线的截面变化到光向 Ricci 收缩、以及在四维如何把逐点常量连成一个整体，已有[另一步证明](../optics/README.zh.md)。光向平衡律、物质源选择和独立校准在这里仍有物理内容。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
