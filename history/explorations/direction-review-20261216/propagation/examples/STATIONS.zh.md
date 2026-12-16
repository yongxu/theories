# 第一段光已经过去，能否预告最后的读数？

2026-12-15 · [原问](../README.zh.md) · [几何与场方程](EXPANSION.zh.md) · [当地怎样测潮汐](TIDES.zh.md) · [停表检验](../optics/CURVED.zh.md)

**给一条可以失败的预报。** 站在固定半径处，从闪光开始前记录两条臂的潮汐和一只累计表。累计表在两次闪光之间暂停时，记下它比初始值多出的量 $L$。

1. 回查累计增量为 $L/2$ 的时刻。
2. 等增量达到 $3L/2$。此时第二次闪光仍在继续。
3. 两次各取 $\sigma=K_{\rm 横}/K_{\rm 径}+1/2$，算 $\rho=\sqrt{\sigma_1/\sigma_2}$。在下述模型中应有
$$
1<\rho<3,\qquad
\boxed{\quad\frac{K_{\rm 径,结束}}{K_{\rm 径,开始}}=\frac{3\rho-1}{3-\rho}\quad}.
$$

[SheetAlone](SheetAlone.lean) 的 `before_end` 在推断时没有输入末次潮汐。[WithoutEnd](WithoutEnd.lean) 的 `within_signal` 进一步撤掉了“选取时刻在结束之前”的先验上界。看见正的累计增量重复了一次，后来还能再增加，足以在这个例子中定位中间的暂停。`Pick` 还要读到初始基线，证明里用 $N(0)$ 表示它。若记录从第一次发光中途才开始，不能据这条证明找回基线。这里用理想连续记录和严格递增的钟。若有噪声或有限采样，取样策略和允许误差还要另定。尚未采集实验数据。

<a id="scope"></a>
## 这个预报许给哪一台装置

沿用[引力解](EXPANSION.zh.md#classification)，展开秩为 2，$\Lambda=0$，$\kappa=2j>0$。取 $r=1$，$M(0)=1$，$s$ 是波前标记。$a$ 在展开平面内，$n$ 是光在接收者系里的径向。按[号差](TIDES.zh.md#arms)读出 $K_{\rm 横}=K(v,a)$、$K_{\rm 径}=K(v,n)$。每次两臂共用同一正倍率，各自零点校正。两次算 $\sigma$ 时可以各用自己的倍率，比较起止的径向读数则必须保持相同的倍率。累计表允许自己的固定正倍率和任意固定零点。钟面只须保留次序。

**光源的两次发光具有特别的对称性。** [SmoothFlashes](SmoothFlashes.lean) 取
$$
e(x)=
\begin{cases}
\exp(-1/x-1/(1-x)),&0<x<1,\\
0,&\text{其他情形},
\end{cases}
\qquad f(s)=e(3s)-e(3s-2).
$$
每一段自身关于中点对称，第二段与第一段同形反号。模型还以
$$
I(s)=\int_0^s f(u)^2\,du,\qquad M(s)=1+jI(s)
$$
定义度规势 $B=M(s)/r$。同一场同时照亮接收器并提供引力源。[SheetHeld](SheetHeld.lean) 给出轨迹的单位未来速度及实际钟速
$$
\frac{d\tau}{ds}=\sqrt{2M(s)},\quad
E=\frac{f(s)^2}{2M(s)},\quad
K_{\rm 径}=2M(s).
$$
保持半径是控制条件。不能凭累计表曾经停住就知道半径保持不变。

<a id="marks"></a>
## 为什么表能替代外来的时间标签

按 $dN=\sqrt E\,d\tau$ 累计，$dN/ds=|f(s)|$。钟速在这一乘积里消掉了。若是累计能量密度，导数会变成 $f^2/\sqrt{2M}$，须另算。这里能使引力回应显出来的，是与累计表一起记录的潮汐。

[FlashMarks](FlashMarks.lean) 分别对 $|f|,f^2$ 用反射对称性积分。[SheetMarks](SheetMarks.lean) 证明四分之一与四分之三刻度各只出现一次。[SheetWindow](SheetWindow.lean) 的 `Pick` 只看当地先后、增量和是否重复，`available` 证明这样的记录确实存在。计算给出两个标签 $s_1=1/6,\ s_2=5/6$，并得 $I(s_2)=3I(s_1)$，$I(1)=4I(s_1)$。**装置没有用这些标签作输入。**

在这个解族中 $K_{\rm 横}=jE-K_{\rm 径}/2$，于是
$$
\sigma(s)=\frac{j f(s)^2}{4M(s)^2},\qquad
z=j I(s_1)>0,\qquad \rho=\frac{1+3z}{1+z}.
$$
消去 $z$ 就得开头的预报，见 [SheetForecast](SheetForecast.lean)。同一组总量、亮灭和暂停，若每段的前后形状不对称，半段的场幅积分与平方积分未必一起到一半，原推导就断了。预报失败时应重查光源、站位、仪器与方程的组合。预报通过也不能据此排除高维。

<a id="calibration"></a>
## 一次亮时读数会留下另一种解释

仍固定同一个波形、初始系数和站位。让两次实验各自使用自己的潮汐单位和能量单位。取[三位观察者的四个潮汐数及一项能量](TIDES.zh.md#five)。在 $X=C>0,\ E>0$ 时，[SampleUnits](SampleUnits.lean) 给出完整的比较。两份数据相差这两种正倍率，当且仅当 $P/C$ 与 $(2Y+C)/C$ 各自相等。单个事件不能再借未知的能量倍率约束绝对耦合。

这里 $\Lambda=0$，只剩 $\sigma=P/C$。两个正耦合 $j,k$ 在同一亮时取样，整份记录能靠单位对齐恰好要求
$$
j=k\quad\text{或}\quad jk I(s)^2=1 .
$$
[SheetMirror](SheetMirror.lean) 用交叉相乘得到这个分解。[FlashHistory](FlashHistory.lean) 证明任何较晚的亮时都有严格较大的 $I$，所以在两个不同亮时都对齐，只能 $j=k$。两次取样甚至允许重新换单位。

**若光源振幅未校准，必须改判。** [SheetRescale](SheetRescale.lean) 同时改变 $q\mapsto\lambda q$ 与 $j\mapsto j/\lambda^2$，$\lambda>0$。场和引力方程照样成立。度规、潮汐、钟完全不变，能量乘 $\lambda^2$，累计增量乘 $\lambda$。未知倍率刚好能吸收这些变化。此时辨出的是 $jI(s_1)$，绝对的 $j$ 仍然分不开。

<a id="outer"></a>
## 再交给另一站

第二台接收器取 $r=2+s$。这时 $d\tau/ds=\sqrt{2(1+M(s)/(2+s))}$，$dN/ds=|f(s)|/(2+s)$。因果路径上的 $s$ 不会减少，而同一个 $s$ 上有光线从内站到外站。[SheetTravel](SheetTravel.lean) 与 [SheetSignal](SheetSignal.lean) 证明，在整块 $r>0$ 图内没有更早的接收事件。暗时这句话说的是几何上的可达性，不能说此时真的收到了光。

[SheetPause](SheetPause.lean) 与 [SheetWindow](SheetWindow.lean) 给出的半程检验，两站各自就能执行。内站在增量的一半暂停。外站第一段相对权重更大，暂停分数超过一半。这个分辨只要求各自读出重复的数对。它与开头只读到第二段中途的预报不同，算总量的一半要等到结束。

[SheetPair](SheetPair.lean) 与 [SheetHidden](SheetHidden.lean) 证明，四维及更高维中，这两站的每一个读数都可以照旧。要由停表差异辨认整个时空维数，还须查明[所有方向上的展开](../optics/CURVED.zh.md#assumptions)。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
