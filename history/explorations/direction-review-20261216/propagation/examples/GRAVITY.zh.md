# 光向的响应律给了多少引力方程？

2026-12-15 · [原问](../README.zh.md#response) · [曲率怎样算](../curvature/README.zh.md#resolution) · [电磁系数](COEFFICIENT.zh.md) · [一位观测者](OBSERVER.zh.md)

取一个光滑时空里的两个事件。假如那里的电磁场不变量不同，把它们的**标量曲率**放在一起比较，会发生什么？

设总维数 $n$ 有限，度量号差为 $+,-,\ldots,-$。记 $Y$ 为把 Ricci 升起一个指标所得的算子，$A$ 为电磁二形式的算子，$s=\operatorname{tr}Y$，$b=\operatorname{tr}(A^2)$。使用同一连通开区域上的光滑标架、它的无挠度量联络与无源 Maxwell 方程。再给一条物理规律

$$
 \mathrm{Ric}(k,k)=-\kappa\,g(Ak,Ak)
 \quad\text{对每一点、每一条光方向 }k .
 \tag{1}
$$

$\kappa$ 在整片区域取相同值。**只要 $\kappa\ne 0$，且这两点的 $b$ 确实不同，两点的 $s$ 相等就与 $n=4$ 等价。** 证明用到了式 (1) 的全部范围。只知道两点之间能不能送信，还远远没有给出这一条物理规律。

<a id="equation"></a>
## 从光线到完整方程

[NullEinstein](NullEinstein.lean) 的 `Raised.equation` 证明，在上述标架和无源场条件下，式 (1) **等价于存在一个区域共用的常数** $\Lambda$，使得

$$
 Y-\tfrac12 s I+\Lambda I=\kappa\bigl(A^2-\tfrac14 b I\bigr).
 \tag{2}
$$

式 (1) 已经指定了物质的无迹部分和它对曲率的作用。另加一个有光向响应的源，或让耦合随点改变，都要重新推导。只有与度量成比例的项能躲过所有方向的比较。洛伦兹号差、光滑性、选用二形式以及 Ricci 的响应律都留在前提里。

**推导。** [由标架算出联络与曲率](../curvature/README.zh.md)，先在任意有限维做两次收缩。[RicciOperator](RicciOperator.lean) 和 [GeometricRate](GeometricRate.lean) 核对了 $Y$ 和它的协变导数确实来自同一份几何。用不同的方向分解恒等算子，两个迹不变。收缩 Bianchi 恒等式给出 $2\operatorname{div}Y=ds$，故 $S=Y-sI/2$ 守恒。$I$ 在光向的收缩为零，$S$ 仍有式 (1) 的响应。[对称性、守恒和二形式方程](COEFFICIENT.zh.md#why)因而给出 $S=\kappa(A^2-b I/4)+C I$，令 $\Lambda=-C$ 即得式 (2)。反过来沿任一光向收缩式 (2) 就得到式 (1)。

[AmbientEquation](AmbientEquation.lean) 的 `coupled_iff` 还处理了另一种输入。有人直接交来联络、潮汐和升指标的 Ricci，须逐项与标架导数、曲率算子和真实的迹吻合。这一版本取 $\kappa>0$。一般恒等式允许任意实常数 $\kappa$。常数跨点相同用到了区域预连通和标架可逆，见 [LocalFrame](../curvature/Derivations.lean) 和 [ConstantShift](ConstantShift.lean)。断开的区域各自只能保证一个常数。空区域上的等式给不出唯一数值。

沿所有光向写引力方程、再用守恒恢复宇宙项有明确前史，可对读 [Padmanabhan](https://arxiv.org/abs/gr-qc/0609012) 和 [Ellis 等，第 3 节](https://arxiv.org/pdf/1008.1196#page=5)。这里要核对的是把标准电磁应力撤去、把维数也放开后，每一步还剩哪些前提。

<a id="pair"></a>
## 两处的差能辨认什么

对式 (2) 取迹，两点相减，

$$
 (1-n/2)\,\Delta s=\kappa(1-n/4)\,\Delta b .
 \tag{3}
$$

左边 $\Delta s=0$ 时，右边在 $\kappa\,\Delta b\ne0$ 下只能由 $n=4$ 消去。反向代回四维，$s=4\Lambda$，所以处处相等。[`Raised.scalar_test`](NullEinstein.lean) 核对了两个方向。若 $\Delta b=0$ 或 $\kappa=0$，在 $n\ne 2$ 时式 (3) 只给出 $\Delta s=0$。在 $n=2$ 时它消去了 $\Delta s$。一次纯辐射脉冲可以让能量剧烈改变，仍有 $b=0$。

还能少借一条假设。**$\Delta b\ne0$ 自己保证了在所选两点之一，存在一个光方向能定下 $\kappa$。** 在那个方向上，$-g(Ak,Ak)\ne0$，用式 (1) 相除即可。证明分两步。

1. 空间维数至多一时，每个光向的 $Ak$ 都和 $k$ 成比例。零响应张量也满足与 $A$ 的单位耦合光向式，且处处守恒。若 $\Delta b\ne0$，对这个零张量用[两次迹检验](COEFFICIENT.zh.md#test)，便会得到总维数四，与总维数至多二矛盾。
2. 空间维数大于一时，若某一点的所有光向都读零，[光锥上的二次型](../gravity/NullForm.lean)给出 $A^2=cI$。取时间单位向量 $u$，则 $c=-g(Au,Au)\ge0$。还能取一根非零空间向量 $v$，让 $Av$ 的时间分量为零，因为一个线性泛函在这里必有非零核。于是 $c\,g(v,v)=-g(Av,Av)\ge0$，得到 $c\le0$。所以该点 $b=0$。若两点全读零，就违反 $\Delta b\ne0$。

见 [DarkDirections](DarkDirections.lean)、[VaryingField](VaryingField.lean)。[OneCoupling](OneCoupling.lean) 的 `Raised.fit` 合起来说明，固定整份几何、电磁场及其单位，在这两点见到变化后，若能用同一系数解释所有光向，式 (2) 中的 $(\kappa,\Lambda)$ 就只有一组。只交来光向收缩、没有完整几何时，不能靠它们定下 $\Lambda$。把 $A$ 整体乘以非零常数 $a$，把 $\kappa$ 除以 $a^2$，物理响应也不变。

**这里还没有一台能自动找到那个方向的仪器。** 两个迹都涉及全体方向。在高维中，若仪器只够到[共同四维部分](EXTRA.zh.md)，把能读到的方向加总就当成完整的迹，会把待判的维数带回前提。这里的等式给出条件预测，尚无实测。

<a id="choices"></a>
## 换掉两个系数，证明还会通过吗？

分开要求两侧各自守恒，会得到两个检验。

- [EinsteinDivergence](EinsteinDivergence.lean) 的 `all_choices` 给出 $Y-\alpha s I$ 守恒，当且仅当 $\alpha=1/2$ 或 $s$ 在整片区域恒定。
- [TrialCoefficient](TrialCoefficient.lean) 给出 $\kappa(A^2-\beta b I)$ 守恒，在 $\kappa\ne0$ 时当且仅当 $\beta=1/4$ 或 $b$ 恒定。

所以**四维纯电磁解正好无法单靠这一族解的守恒认出几何侧的 $1/2$**。它们都有 $s=4\Lambda$。若允许重新拟合常数项，改动 $\alpha$ 后仍能给出同一套预言。选择 $1/2$ 的根据要回到对任意光滑标架都成立的几何恒等式，以及确有 $s$ 改变的几何。

如果只比较两边合起来的方程，情况更细。把式 (2) 左边减去右边记成 $E$，试用另一组实常数

$$
 Y-\alpha s I+\lambda I=c\left(A^2-\beta b I\right).
 \tag{4}
$$

在满足式 (2) 且 $\kappa\,\Delta b\ne0$ 的同一份数据上，[SimultaneousTrace](SimultaneousTrace.lean) 的 `exhaustive` 证明式 (4) 处处通过，当且仅当 $c=\kappa$，且存在实数 $t$ 使

$$
 \alpha=\tfrac12+t(n/2-1),\qquad
 \beta=\tfrac14+t(n/4-1),\qquad
 \lambda=(1+tn)\Lambda .
$$

理由是先用一条非零响应的光线固定 $c$。由前面的小维数反证知道 $n>2$，所以可以让 $t$ 配准 $\alpha$。两点相减后，$\kappa\,\Delta b\ne0$ 就固定了 $\beta$，再代回任一点固定 $\lambda$。这份穷尽只针对式 (4) 所写的常系数形式，包含把 $Y$ 的系数固定成一这一约定。

也可以从式 (4) 起步，事先不指定式 (2)。在同样的几何与无源条件下，$c\,\Delta b\ne0$ 时，只要式 (4) 有一组参数能通过，沿光向收缩就回到式 (1)。因而存在一组标准参数，所有通过的改写仍恰是上面这族，见 `from_trial`。

[ResidualTrace](ResidualTrace.lean) 解开了这族自由度的含义。式 (4) 的差正是 $E+t\operatorname{tr}(E)I$。再取迹只会乘以 $1+tn$。当它非零，任意输入上都能反推出 $E=0$，变的只是方程的写法。

唯一例外是 $t=-1/n$，此时只保留无迹部分。**若原来指定了 $\Lambda$，会丢失这一条指定。** 零场、零 Ricci 满足去迹式，却不满足 $\Lambda=1$ 的原式。若原来只要求存在某个区域共用的 $\Lambda$，保留同一套几何与无源条件后，去迹式又足以恢复原来的存在命题。见 `misses_constant` 与 `singular`。能否区别两种解释，要先说清楚常数是否已从别处定下。

<a id="echo"></a>
## 能把两个迹换成当地的收发吗？

在[一族沿光线张开的标架](NullSheet.lean)里可以做另一项条件检验。它只比较两个地点各自得到的四个阈值。**第一处必须先通过一个检查，才有资格把两处的相等解释为四维。**

取光轴 $k,\ell$，$g(k,\ell)=1$，用 $P$ 投影到随光束张开的横向空间，记其维数为 $d$。还允许有不参与张开的方向。区域为 $\beta(x)=g(\ell,x)>0$，势可取这个模型中的任意光滑势。[场的条件](OpenDirections.lean)是整个区域上无源和式 (1)，同一个 $\kappa>0$。两站必须在[同一条生成线](Generator.lean)上，即 $y=x+h k$，$h>0$。

### 一站上怎样读

在同一个事件放出两只中性自由钟。第一只的未来单位速度 $u$ 在两条光轴张成的平面内，$g(k,u)>0$。第二只的未来单位速度 $v$ 满足 $\gamma=g(u,v)>1$ 和 $Pv=v-\gamma u$。相对第一只钟，第二只钟只能沿张开的横向运动，不能再有相对径向运动。[准备条件](SideLaunch.lean)不要求知道 $\gamma$ 的数值。

每只钟配一个同时同速出发的带电反射体。按测试粒子处理，两者的荷质比在本站同为 $e\ne0$。两只钟都从零开始，面读数到固有时的函数在零附近可微，在零有二阶导数，初始倍率 $K,L$ 各自为正。每只钟在下列比较中复用同一套刻度。

* [两项回声](MirrorCharge.lean)各用本钟上的 $t-at^2$ 和 $t+at^2$ 作为收发期限。对 $4a^2$ 取[短时分界](PROBES.zh.md)，记为 $E_0,E_1$。
* [两项单程比较](CrossClock.lean)在第一只钟读 $t$ 时发信，问第二只钟读 $ct$ 时是否来得及收到，再反向做一次。对 $c$ 取分界，依次记为 $C,D$。

每个分界都说，固定任一严格在分界某侧的正参数后，所有足够小的正 $t$ 都给出该侧的答案。等号未定。这里需要整套短时比较，四个阈值不能读成四次发信。

[FourTrials](FourTrials.lean) 给出 $E_0=(Ke)^2 Q(u)$、$E_1=(Le)^2 Q(v)$，其中 $Q(w)=-g(Aw,Aw)$。两项单程分界为 $C=\rho K/L$、$D=\rho L/K$，$\rho>1$ 且 $2\rho\gamma=\rho^2+1$。于是只用本站读数就能算出[两个数](LocalRatios.lean)

$$
 T=4 C^2 E_1-(CD+1)^2 E_0,\qquad B=(CD-1)^2 E_0 .
$$

第一站要求 $T_x>0,\ B_x>0,\ T_x\ne B_x$。满足时，[`Interacts.four_by_echo`](LocalStation.lean) 给出

$$
 \boxed{\quad T_y B_x=T_x B_y\quad\Longleftrightarrow\quad n=4.\quad}
$$

两站之间可以更换钟、荷质比和速度。全程用交叉相乘，零读数不会被除法当成有效比值。

### 为什么第一站要先过关

记 $q=g(\ell,Ak)$，在模型选定的张开方向上取单位空间向量 $a_0$，记 $M=-g(Aa_0,Aa_0)$。[侧向运动](TiltForce.lean)给出 $Q(v)=\gamma^2 Q(u)+(\gamma^2-1)M$。于是 $T=sM$、$B=sQ(u)$，共同因子 $s=(\rho^2-1)^2(Ke)^2>0$。当 $M\ne0$ 时才用[径向读数](NoBeam.lean)把 $Q(u)$ 写成 $q^2$。

[第一站的条件](RatioReading.lean)恰好是 $q\ne0$、$M>0$ 且 $M\ne q^2$。若存在不参与张开的额外方向，[场方程会迫使 $M=q^2$](HiddenBalance.lean)，所以过关后才知道 $n=d+2$。[第二站的两个数也都严格为正](DimensionRatio.lean)，不会因同时为零而凑成相等。[沿生成线的两个幂次](SeparatePowers.lean)分别满足 $r^d q_y=q_x$、$r^4 M_y=M_x$，其中 $r=\beta(y)/\beta(x)>1$。[交叉相乘](DimensionRatio.lean)后有

$$
 r^4 T_y B_x=r^{2d}T_x B_y .
$$

这就解释了为什么比较时无需测量 $r$，也说明第一站不过关时，直接拿两站相等来判维数会漏掉什么。

**哪些维数有机会进入第二站？** 独立复核指出，奇数维连第一站也过不了。以下是据已证等式作的纸笔推论，未另作 Lean 声明。

在第一站，记 $c$ 为 [RayOffset](RayOffset.lean) 中的标量偏移量，故 $Y=\kappa A^2+cI$，$Y$ 和 $A$ 可交换。既然 $M>0$，[`beam_zero`](NoBeam.lean) 消去了沿光轴的辐射项。由 [Ricci 的分解](SheetRicci.lean)和[横向系数](UnusedAxis.lean)，光轴平面与 $\operatorname{range}P$ 上的 $Y$ 分别为 $(c+\kappa q^2)I$ 和 $(c-\kappa M)I$。两个系数不同。第一站过关已保证这两部分张成全部空间，故 $A$ 保持横向特征空间。在这 $d$ 维实空间上，限制算子 $A_\perp$ 满足 $A_\perp^2=-MI$，于是 $(\det A_\perp)^2=(-M)^d$。左边非负，$M>0$，故 $d$ 只能为偶数。又有 $Pa_0=a_0\ne0$，所以总维数候选只剩 $4,6,8,\ldots$。这也没有保证每个偶数维都能过关。即使在四维，若 $M=q^2$，第一站仍会失去判别力。

**存在性的边界。** [ReportExists](ReportExists.lean) 证明给定上述场、可发射的正则条件 `Ready` 与合格的准备，能得到一份阈值报告。若另有 $k^0=1$，还给出一种准备。它没有保证报告通过第一站的正值与不等检验。本组没有构造满足全部条件并实际过关的场解，也没有说明当地仅凭这些收发怎样独立找到光轴、配准两站或保证横向对齐。读数有误差时能否稳健判别仍未定。

[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
