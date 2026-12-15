# 只追着光走，哪些量永远看不见？

2026-12-15 · [原问](../README.zh.md) · [从往返时间量空间](../geometry/README.zh.md) · [空间维数](../dimension/README.zh.md) · [求曲率](../curvature/README.zh.md) · [局部光束](../optics/README.zh.md)

想象两个实验室把所有能发出的信号逐项对过，何时可达、何时不可达，全都相同。现在要把一只钟从这里拿到那里。它与当地的钟是否还走得一样快？再把一小束光送过去，它会聚得多快？这三个问题需要的资料依次增多。

## 一条时间方向需要什么

[TimeIndex](TimeIndex.lean) 的 `index_one` 从一个没有预先拆成时间和空间的实赋范空间开始。给一个对称双线性型 $Q$，选择未来集合 $C$，要求

- $C$ 闭，在非负伸缩下不变，$C\cap(-C)$ 里只有零向量。
- $Q(v,v)\ge 0$ 时，$v$ 或 $-v$ 至少有一个在 $C$ 里。
- 有 $u\in C$ 满足 $Q(u,u)>0$。

那么 $u$ 的整个正交补上，非零向量的平方都严格为负。否则取这样的 $v$，直线 $u+sv$ 上的平方始终为正。连通性使它一路留在未来。向两头放大再缩回，闭性迫使 $v,-v$ 同属未来。矛盾。

这里「每条非负方向都可以定向」很强。只要求偏序，或只在某个窄锥里挑方向，证明便失效。这一条说明何时正号恰有一个，空间维数另由[交接检验](../dimension/README.zh.md)给出。

## 校钟消去一个自由度

[FromTransmission](FromTransmission.lean) 的 `from_clocks` 直接使用可靠传送用时构造的实空间。以端口可比较和三角往返互易为前提，所有能通过送达检验的双侧微小换读法能否改变一拍的全部空间分量，等价于存在一套 `Reconstruction`。其中空间内积唯一，未来恰为

$$
t\ge0,\qquad G((t,x),(t,x))=t^2-\langle x,x\rangle\ge0.
$$

这里的 $G$ 就是代码中的 `g.tensor`。记 $o=(1,0)$。可加换读法 $L$ 若正反都保留可达性，[ObserversLight](ObserversLight.lean) 和 [ClockScale](ClockScale.lean) 证明

$$
G(Lv,Lw)=G(Lo,Lo)\,G(v,w),\qquad G(Lo,Lo)>0.
$$

[NullForm](NullForm.lean) 的关键是任何对称型在每条光线上取零，便是 $G$ 的倍数。把单位钟也校准，即 $G(Lo,Lo)=1$，才能确定整个型。只看可达性，任一正倍数给出相同答案。这个论证逐个切空间成立。换到下一个地点，比例可以重新选择。关于全时空因果序何时确定共形类，可对照 [Surya 的综述](https://link.springer.com/article/10.1007/s41114-019-0023-1)中关于过去和未来可区分性的条件。本处从可加读数出发，没有预设那条重建定理。

再写 $Lo=(t,y)$。若每个 $L(0,x)$ 的空间分量与 $x$ 之差平行于 $y$，且它的时间分量与 $\langle y,x\rangle$ 乘积非负，[Straight](Straight.lean) 和 [Standard](Standard.lean) 的 `unique_straight` 证明，任意未来单位 $Lo$ 恰好指定一个这样的变换。它正是[用出射光辨先后](../dimension/README.zh.md#bearing)时用的洛伦兹推进。平行和符号条件交代了怎样排除另加的转动与反射。

<a id="nine"></a>
## 逐点九个数够了，少一个会怎样

在三维空间取正交单位架 $e,a,b$。对每条归一光线 $k=(1,n)$，读对称型 $Q(k,k)$。下文应用中 $Q=\mathrm{Ric}-\kappa T$。[NineRays](NineRays.lean) 给出一套直接的选择

$$
n\in\{ \pm e,\pm a,\pm b,\ (3e+4a)/5,\ (3e+4b)/5,\ (3a+4b)/5 \}.
$$

每对正反读数相减给出时空混合项，相加给出空间对角项与钟分量的和。后三项逐一给出剩下的三项交叉量。九个数都为零，**当且仅当** $Q=Q(o,o)G$。再加同类光线也看不到 $Q(o,o)$。

[SharpCount](SharpCount.lean) 的 `need_nine` 给任意少于九个的向量，构造出在这些向量自身以及在钟的对角读数上为零、且与度量不成比例的对称型。做法是固定零钟分量，保留其余九个系数，向较低维的读数空间作线性映射，取非零核。选取向量时甚至可以越出光锥。这是在任意对称残差中，逐点用标量对角读数作保证所需的数目。限制候选型、允许一次读整个张量、利用多地点的特殊模型，都会改题。

[RayErrors](RayErrors.lean)、[Stability](Stability.lean) 与 [Attainment](Attainment.lean) 还给出上述九个方向的最佳统一放大率

$$
\max_i |Q(k_i,k_i)| \le \varepsilon
\quad\Longrightarrow\quad
\sup_{\|n\|=1}|Q((1,n),(1,n))|\le(5+\sqrt{3})\varepsilon .
$$

写 $n=re+sa+tb$。取多项式 $-(r+s+t)+5(rs+rt+st)$，它是一个对称二次型在时间分量固定为一时的值。九点绝对值全为一，在 $n=-(e+a+b)/\sqrt3$ 处达到右端。换一套九点可能改善常数。这个界控制其他光方向的收缩，控制不了度量倍数，也没有给出由有限样本估计二阶导数的误差。

## 从每个地点各差一个数，到整片只差一个数

[MovingFrame](MovingFrame.lean) 与 [FieldLaw](FieldLaw.lean) 先把曲率来源留空。设 $R,T$ 是在开且连通区域上逐分量可微的对称型，联络与度量相容。记 $S=\mathrm{tr}_G R$。若

$$
\nabla\!\cdot R = \tfrac12\,dS,\qquad \nabla\!\cdot T=0,
$$

九个零读数给出 $R-\kappa T=fG$。实际求一次散度，$\nabla\!\cdot(fG)=df$，所以 $d(S/2-f)=0$。连通性给出常数 $\Lambda=S/2-f$，于是

$$
R-\tfrac12 S G+\Lambda G=\kappa T.
$$

[下一节](../curvature/README.zh.md)从光滑标架求出 $R=\mathrm{Ric}$，也证明第一条散度恒等式。第二条是物质守恒。若 $\kappa\ne0$，场方程反过来蕴含物质守恒。本文固定号差 $(+,-,-,-)$ 和左端 $+\Lambda G$。与采用相反度量或曲率约定的文献比较，先对齐整个方程。

这里有两种容易混淆的唯一性。

1. 在同一非空连通区域，固定整个 $R,T,G$ 和 $\kappa$，能成立的 $\Lambda$ 至多一个。
2. [Invisible](Invisible.lean) 的 `unseen_iff` 证明，两个可微、对称、守恒的源在每点的九条光线上给出相同读数，当且仅当它们相差 $cG$，其中 $c$ 是区域共用的常数。$T\mapsto T+cG$ 与 $\Lambda\mapsto\Lambda+\kappa c$ 一起发生，方程仍成立。只用光线读源，无法在这两份解释之间取舍。

## 为什么要看二阶

[Jacobson 的局部视界热力学论证](https://arxiv.org/abs/gr-qc/9504004)给出一条可追问的物理假设。取加速度尺度 $\alpha>0$，单位加速度的温度 $\tau>0$，单位面积的熵 $\eta>0$。沿仿射参数 $s$，给定局部流量律

$$
H'(s)=-\alpha s\,T_{kk}(s) A(s).
$$

若 $A(0)>0$、$A'(0)=0$、$A''(0)=-rA(0)$，源在零处连续，[Equilibrium](Equilibrium.lean)、[Pencil](Pencil.lean) 和 [HeatBalance](HeatBalance.lean) 得到

$$
\lim_{s\uparrow0}
\frac{H(s)-H(0)-\tau\alpha\eta\,[A(s)-A(0)]}{s^2}
=\frac{\alpha A(0)}2\big(\tau\eta r-T_{kk}(0)\big).
$$

两边的一阶变化本来都为零。任意一列从过去趋于零的采样，只要上式归一化差趋于零，就得到 $r=(\tau\eta)^{-1}T_{kk}(0)$，反之亦然。下两节分别从[相邻光线场](../curvature/README.zh.md)与[局部初值](../optics/README.zh.md)求出 $r$。流量律、温度、熵以及平衡的物理成立范围仍各自要解释。常数的数值没有从因果序推出。

在[一类平面辐射解](../examples/RADIATION.zh.md#third)中，若还要从读数认出耦合，多取一次中间读数就够。

[核验入口](../README.zh.md#check) · [声明检查](AuditGravity.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
