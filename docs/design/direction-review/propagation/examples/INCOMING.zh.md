# 后来的记录全相同，更早的暗处也一定相同吗？

2026-12-15 · [从因果先后到钟尺](../README.zh.md#look) · [先前的校钟条件](MATCH.zh.md) · [能量收支](CONSERVATION.zh.md)

设想两份记录。它们同意任意两个事件之间能否发去消息。后来一整片区域内，嵌在当地的钟、光的方向、偏振和能量，全都相同。两边都满足同一组引力和电磁场方程，耦合与宇宙项也相同。**在更早的一个地点，一份记录说那里没有光，另一份却容得下一束从侧面来的光。**

先前我们比较两套物理时，曾要求新场即使出现在原来的暗区，也必须沿原来的方向走。在暗处，谁告诉我们这个方向？下面先查明这条要求究竟有多强，再把它撤掉。

<a id="check"></a>
## 能量是从这个方向流出去的吗？

在当地取未来单位观察者 $z$，指定一条候选光向 $K\ne0$。在正时间号差下写
$$
 n=\frac{K}{G(K,z)}-z,\qquad
 E=T(z,z),\qquad J_n=-T(z,n).
$$
$n$ 在观察者自己的静止空间内，长度为一。$K$ 乘任意正数，$n$ 不变。用光速为一的单位，$J_n$ 是沿 $n$ 向外的**有符号**能流密度。用同一套仪器单位比较 $E$ 和 $J_n$，不需要把另一边的频率搬过来。

对任意电磁二形式给出的应力，即使未假定是纯辐射，也有
$$
 E-J_n=\frac{T(z,K)}{G(K,z)}\ge0,\qquad
 E=J_n \ \Longleftrightarrow\
 \exists I,\quad T=I\,K^\flat\otimes K^\flat .
$$
右边容许 $I=0$。因此一个人测得等号，换一个人仍得等号，前提是看同一条光向。只有事先确定好候选光向才有这个检验。实际要有两种读数，或能直接测它们的差。单测 $T(K,K)$ 不够。取 $G(K,L)=1$ 的另一条光向 $L$，用 $K^\flat\wedge L^\flat$ 产生的电场，$T(K,K)=0$，但 $E-J_n=1/2$。见 [FluxReading](FluxReading.lean)。

[RestView](RestView.lean) 先把观察者移到时间轴，同时搬运场和标架。[原有的光向判据](../optics/LightFlux.lean)从场里减去指定方向上与它有同一电场分量的候选波。剩余算子的平方迹非正，取零时该剩余必消失。[FluxBound](FluxBound.lean) 和 [ObserverFlux](ObserverFlux.lean) 由此得到上面的界和等号条件。这里没有把光的偏振交给判据。

<a id="iff"></a>
## 为什么等号能管到钟尺？

固定一套[四维膨胀解](EXPANSION.zh.md#classification)，至少有一处亮点。另一边取任意四维光滑标架和电磁二形式，应力全部来自这个场，并满足 Einstein 方程。完整的 [Einstein–Maxwell 方程](Electrovac.lean) 当然足够。校钟这一步只用到目标场的反对称性和引力方程，连目标场的无源微分方程也可以先放下。下文的反例才要专门核对这两条微分方程。两边的耦合取正常数，宇宙项各自恒定。给一个光滑映射 $C$，保留并反映[所有端点的送达关系](../charts/ORDER.zh.md)。由此可[推出](REGULAR.zh.md#claim)它的微分逐点保留并反映未来锥。以下推导只用到这个局部结论。只比较映到的区域。检验的候选光向是 $K=C_*k$，其中 $k$ 是沿原解的 $r$ 方向传播的光向。

[从事件先后到完整的校钟判据](REGULAR.zh.md#clock)分为两步。[FluxClock](FluxClock.lean) 的 `checks_constant` 证明
$$
 \boxed{\quad
 (\forall x,\ \exists z_x,\ E_x=J_{n_x})\quad\Longleftrightarrow\quad
 (\exists a>0,\ \forall x,\ (C^*\widehat g)_x=a\,g_x).
 \quad}
$$
左边在目标的对应处测。它允许每处换一个人。右边同一个 $a$ 要用遍原区域，包括一切暗处。

- 正推。[RayTest](RayTest.lean) 将等号改写成 $C^*\widehat T=w\,ds\otimes ds$。用[膨胀、曲率和方程](SheetNoDarkAssumption.lean)推出同一个 $a$，并得到 $a\widehat\Lambda=\Lambda$ 和 $\widehat\kappa\,w=\kappa q^2$。
- 反推。常数换尺保留协变 Ricci 张量。四维电磁应力无迹，[StressTrace](StressTrace.lean) 给出标量曲率为宇宙项的四倍。[FixedScale](FixedScale.lean) 由两边的方程推出耦合乘协变应力相同，因而每处都测得等号。

只有到了这一步，[`checks_energy`](FluxClock.lean) 才让**一个亮点**的比较决定 $a=1$ 与否。沿同一未来类时方向各用自己的单位速度，在独立可对照的曲率单位中，$\widehat\kappa\,\widehat E=\kappa E$ 当且仅当 $a=1$。这没有识别出偏振，也没有说明整片时空都在 $C$ 的像里。

此处还借了两种能力。一是能认出具体的 $C_*k$，尤其穿过原来暗区时，单凭没有光的记录选不出它。二是能在**每个对应点**检验等式。一处测出严格不等，足以推翻整体换单位的解释。许多处测到等号，能否定下剩下的地方？

<a id="past"></a>
## 让另一束光真的从旁边来

取 $r>0$、两条展开臂，$\kappa=2$，$\Lambda=0$。原解取
$$
 f(s)=\begin{cases}e^{-1/s}&s>0\\0&s\le0,\end{cases}\qquad
 M(s)=\int_0^s f(t)^2\,dt,\qquad
 g=2\,ds\,dr+2\,\frac{M(s)}r\,ds^2-r^2|dy|^2 .
$$
原来的波在单位标架中振幅为 $q=f(s)/r$。$s<0$ 内时空平直。取任意 $d>0$。

**先挑想保留的记录，再指定要分开的地点。** [TiltedPair](TiltedPair.lean) 的 `at_any` 给出，任意选好 $s(x)<-d$ 的一个事件 $x$，就有一套新解，满足

1. 整个区域上两套解都满足无源 Maxwell 方程和以此场为唯一物质源的 Einstein 方程，耦合与宇宙项相同。所有事件对的分段因果可达关系完全相同。
2. 在 $s>-d$ 的每一点，度规和电磁场在其开邻域内完全相同。包括后来所有亮点，也包括波到来前一段暗区。
3. 在 $x$，新度规相对原度规的系数小于一。每位沿同一未来类时方向、在两边各自单位化的观察者，测得的能量从零变成正数。沿旧方向的能流等式在这里对每个人都破裂。见 [TiltedDetector](TiltedDetector.lean)，其中 `realized` 也在三维欧氏空间上给出了非空实例。

新解可以依赖所挑的 $x$。在标准时间定向中 $s$ 沿未来因果路不减。因此，任意给定一个出发事件，连从它出发后能抵达的**全部**事件，也都能落在共同区内。[TiltedRecord](TiltedRecord.lean) 只要求被比较记录中的 $s$ 有下界，故也包括任意有限或紧的记录。这比较了当地的几何与电磁场，没有假定有人把较早的异地读数带进后来。

两个解在一片开区相同，并没有给相同的 Cauchy 初值。在 $s<-d$ 处固定 $s,y$ 而遍历 $0<r<\infty$ 的一整条光线就从来不进共同区。结论涉及未到达记录的另一束光，未给出逆因果的通信方式。

<a id="construction"></a>
## 这束光也必须为它引起的曲率负责

在原解暗处选横向中心 $o$，令 $Y=P(x-o)$ 为横向偏移，$h=|Y|^2/2$，再取
$$
 V=d+s+rh,\quad K=k+h\ell-Y,\qquad A=a+G(Y,a)\ell .
$$
这里指标在原单位标架中读，$a$ 是原来的一条横臂。$K$ 是 $V$ 的光型梯度，$A$ 是与它垂直的单位空间偏振。二者在这片平直区平行。见 [TiltedAxes](TiltedAxes.lean)、[TiltedPhase](TiltedPhase.lean)、[TiltedParallel](TiltedParallel.lean)。

取 $\psi(V)=\int_0^{-V}\int_0^u f(t)\,dt\,du$。新度规与新增波在新单位标架中的振幅为
$$
 \phi=1+\psi(V),\qquad \widehat g=\phi^{-2}g,\qquad
 Q=\sqrt\phi\, f(-2V),\quad Q^2=\phi\,\psi''(V).
$$
在新标架中，将 $Q K^\flat\wedge A^\flat$ 加在原场分量上。因 $V\ge d+s$，两项从不同时非零。两处波前之间有开间隔，连同波前在内[所有场分量光滑](TiltedSmooth.lean)，没有作实解析假设。

在 $s<0$ 处，$\nabla\phi=\psi'K$，Hessian 为 $\psi'' K^\flat\otimes K^\flat$。[新曲率](TiltedCurvature.lean)在新单位标架中为
$$
 \widehat{\operatorname{Ric}}=2\phi\psi'' K^\flat\otimes K^\flat=2\widehat T .
$$
还要用**新度规自己的联络**核对无源方程。沿新标架里的 $u$，$K,A$ 的协变导数分别为 $\psi' G(K,u)K$ 和 $\psi' G(A,u)K$。第二项与 $K$ 作外积时消失，场的协变导数只剩
$$
 (\phi Q'+\psi'Q)\,G(K,u)\,K^\flat\wedge A^\flat .
$$
因 $K$ 光型且与 $A$ 垂直，交替和与散度都为零。见 [TiltedTransport](TiltedTransport.lean)、[TiltedMode](TiltedMode.lean) 和 [TiltedMaxwell](TiltedMaxwell.lean)。在 $V>0$ 处两套几何和场原样重合。这两个开集覆盖全域，见 [TiltedComplete](TiltedComplete.lean)。有关共形平坦的电磁平面波可对照 [Podolský 与 Ortaggio 附录式 (A2)](https://arxiv.org/pdf/gr-qc/0212073#page=14)，更广的共形相关电磁解见 [Hruška 与 Žofka](https://utf.mff.cuni.cz/publications/index.php?action=detail&id=451)。

现在要让波斜穿 $x$，只需取 $o=x-ta$，$t=\sqrt{-(d+s(x))/r(x)}$。于是 $V(x)=(d+s(x))/2<0$，$G(k,K)=h=t^2/2>0$。所以新场沿原 $k$ 的双重收缩严格为正。这个数能检出本例，前面纵向电场的例子说明它不能替代一般的能流比较。见 [TiltedAim](TiltedAim.lean)。

<a id="detector"></a>
## 正好从侧面来的一次读数

选 $k=(1,e)$，$\ell=(1,-e)/2$，$a=(0,a_1)$。仍可改变中心。让 $d=1$，取 $s=-4,r=1$ 且横坐标为零的事件，取 $o=x-2a$。此时 $h=2$，$V=-1$，$K=(2,-2a_1)$。对静止于当地标架的观察者，旧方向是 $e$。

**两边沿 $e$ 的能流读数都为零。** 再读总能量密度，原解为零，新解为 $4Q^2>0$。在同一台仪器的同一单位制下，任何常数换算都不能把零变为正。见 [TiltedStation](TiltedStation.lean)。这里检验的是理想读数，没有给实际仪器规定噪声或灵敏度下限。

## 会不会只需重排事件的对应？

看某一事件能否同时满足
$$
 \operatorname{Ric}\ne0,\qquad
 \forall u,v,w,z,\quad \operatorname{Ric}(R(u,v)w,z)=0 .
$$
换坐标、换标架、用正常数整体换尺都保留这个性质。[CurvatureKernel](CurvatureKernel.lean) 和 [KernelScale](KernelScale.lean) 给出变换下的证明。这里检验的是两个张量间的关系。`no_relabel` 针对定义在整片上的光滑对应。即使只比较两点的张量，`transfer` 也排除了同时匹配这些张量的可逆线性对应。仅看标量曲率，这对解始终同为零。

在斜向来波照到的这个事件，曲率作用的所有结果都与 $K$ 垂直，而 Ricci 非零，故两项同时成立。原解的暗处 Ricci 为零，亮处则有
$$
 G(k,R(k,\ell)\ell)=-2M(s)/r^3\ne0 .
$$
取 $z=\ell$ 就能否定第二项。原解**没有任何一个点**能充当这个事件。见 [TiltedOriginal](TiltedOriginal.lean)、[TiltedKernel](TiltedKernel.lean) 和 [`no_relabel`](TiltedPair.lean)。

因此要从记录判断一段过去是否无光，得交代记录能接住哪些来路。即便给了四维、完整方程、光锥和后来整段精确一致的几何，仍未回答这个问题。本例限于 $r>0$ 区域，没有要求光线向过去可走无限仿射参数，也没有要求钟尺倍率有统一的上下界。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
