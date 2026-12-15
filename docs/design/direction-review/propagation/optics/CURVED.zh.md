# 暗了一阵，两地的表各停在哪里？

2026-12-15 · [原问](../README.zh.md) · [横向的半数界](FIELD.zh.md#half) · [带引力的双闪光](../examples/EXPANSION.zh.md) · [两次读数预告第三次](../examples/STATIONS.zh.md)

同一束光两次照亮接收器。每站用自己的钟，按当地能量密度 $E$ 的平方根累计

$$
N=\int\sqrt{E}\,d\tau .
$$

在两次闪光之间，钟继续走，累计表停了一段。一个人看到表停在总增量的一半，另一个人看到它停在过半处。没有对钟，没有共同计量单位，没有人告诉他们该同时按下哪个按钮。这能选出四维吗？

**还缺一项关于光束的辨认。** 若光在传播时对所有横向方向有相同的相对伸长率，在下面列出的条件下可以。若只在已知的两个方向上检查伸长率，[任意多的额外方向](../examples/EXPANSION.zh.md#lift)都能与同一份记录相容。连场和引力一起解也如此。

<a id="record"></a>
## 只交给观察者哪些数

一段记录含起止累计值与所有当地的「钟面，累计表」数对。若两个不同的钟面数对应同一表值 $z$，且 $N_0<z<N_1$，记下
$$
f=\frac{z-N_0}{N_1-N_0}.
$$
保留所有这样的 $f$。允许两站各自换任意严格递增的钟面刻度，累计表各用固定正增益和任意零点。[LocalPause](LocalPause.lean) 的 `local_pause` 与 `trace_units` 证明这些改变都保留这份集合。操作只问同一台表哪一个数读到了两次。出现多段暂停时也不用先选其中一段。

[CurvedTest](CurvedTest.lean) 的 `local_readings` 证明，在下列模型中，若总维数 $D\ne4$，则两地的这两个集合相同。知道某个分数只出现在一边，就能排除 $D\ne4$ 的模型。证明一个分数没有出现一般需要完整记录或对记录的独立约束。有限抽样、读数噪声和亮度阈值都可能把短暂的暗段与微弱辐射混在一起。

<a id="assumptions"></a>
## 哪些条件另有来源

1. 有光滑标架及其逆、一个时间方向和有限维内积空间组成的局部 Lorentz 几何。联络满足度量相容和无挠。[FrameLevi](FrameLevi.lean) 从这两个条件推出唯一性。这里不要求度规共形平直。
2. 比较同一次传播。两条类时轨迹各按顺序穿过同一批波前，覆盖同一段，每张波前各经过一次。亮时两处由同一条光线的片段相连。片段的切向可取波前函数 $s$ 的光型梯度 $k$ 的倍数。[SameFront](SameFront.lean) 由 $ds(k)=G(k,k)=0$ 验证两端在同一波前。两端都暗时，`passage` 可直接用两处所有未来单位观察者测得 $E=0$，不用对中间空区另设展开条件。**当地两份记录本身没有证明它们来自同一次传播。**
3. 取真空 Maxwell 二形式、纯辐射且光方向为 $k$。在邻域已知 $k$ 非零且为光型，给一个单位观察者 $O$。若 $T(O,k)=0$，则由 [RecognizeWave](RecognizeWave.lean) 的 `Pure.recognize` 和 `from_flux` 可取 $a=F^\sharp O/G(k,O)$，恢复 $G(k,a)=0$ 以及 $F=k^\flat\wedge a^\flat$。只在一点观察到零通量，不够代替微分所需的邻域条件。
4. 沿所用片段，所有垂直于 $k$ 的 $z$ 都满足 $G(\nabla_z k,z)=\theta G(z,z)$。$\theta$ 随位置可变，也能为零。这项对**全部**横向方向的约束排除了剪切。它是几何输入，并非由亮灭记录推出。

<a id="transport"></a>
## 四怎样出现在式子里

记 $Lz=\nabla_z k$，$Mz=\nabla_z a$，$I=-G(a,a)$。由光型梯度和度量相容，$L$ 自伴且 $Lk=0$。[PhaseGradient](PhaseGradient.lean)、[FrameMaxwell](FrameMaxwell.lean) 与 [CurvedPulse](CurvedPulse.lean) 用标架的实际导数把无源方程交给 [NullTransport](NullTransport.lean)。闭合式和无源散度分别提供消去 $M$ 所需的关系，得到

$$
G(Mk,a)=-G(La,a),\qquad
2G(La,a)=\operatorname{tr}(L)G(a,a),\qquad
kI=-\operatorname{tr}(L)\, I.
$$

同样伸长时，[ScreenTraceLaw](ScreenTraceLaw.lean) 给出 $\operatorname{tr}(L)=(D-2)\theta$，而 $G(La,a)=\theta G(a,a)$。于是
$$
(D-4)\theta I=0.
$$
这里没有除以强度。故 $D\ne4$ 时 $kI=0$，暗点也包括在内。高维中无剪切而又展开会排斥非零的这种光场，相关推导见 [Ortaggio 附录 B](https://arxiv.org/pdf/gr-qc/0701036#page=11) 以及 [Ortaggio、Podolský、Žofka 第 3 节](https://arxiv.org/pdf/0708.4299#page=5)。这里再把约束传到接收器。

单位未来速度 $v$ 测得 $E=I\,G(k,v)^2$。由 [GeneratorPassage](GeneratorPassage.lean)，令 $c=d\tau/ds>0$，对实际轨迹求导得 $cG(k,v)=1$。所以 $dN/ds=c\sqrt E=\sqrt I$。钟速的影响恰好消去。若 $D\ne4$，两站累计增量作为 $s$ 的函数一致，于是连不带 $s$ 的暂停分数集合也一致。$s$ 只是证明里用来比较同一物理过程的标签。通过光学实验测出 $s$ 的绝对刻度不在结论中。

**反过来，四维也能同读。** 譬如没有展开，或者两站取同一条轨迹。若要知道在什么几何里两表真会分开，需要构造同时满足源方程的场与站位。见[双闪光与多余的方向](../examples/EXPANSION.zh.md)。

[核验入口](../README.zh.md#check) · [声明检查](AuditOptics.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
