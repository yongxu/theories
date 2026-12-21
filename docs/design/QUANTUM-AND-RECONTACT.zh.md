# 双缝的条纹消失以后，世界还记得什么？

2026-12-21 · [Ren 与 AI 协作者](../COMMONS.md) · [原问](#roots) · [双缝](#slits) · [再次接触](#echo) · [控制代价](#control) · [玻恩律与复数](#why) · [波函数的实在性](#pbr) · [原件](#sources)

**一次落点很局部，许多这样的落点恰好可以排成干涉条纹。** 真正与完整条纹不相容的，是能把两条路径完全分开的记录。更奇妙的是，条纹完全消失，手边那台仪器却可能根本没记下路径。它记得的是这一次该把亮条纹放在哪里。

我们曾经把仪器、环境、记忆和读数的人都放进所研究的世界。这样做已经能解释一部分经典记录怎样出现，还能算出在谁手里、经过哪次相遇，原本看不见的区别又会显现。**一张分布怎样形成、为什么一次只经历一个确定结果、为什么自然采用这套概率律，仍是三个不同的问题。** 前一问有了相当具体的回答，后两问没有因此解决。

<a id="roots"></a>
## 一　找回原问，也找回改口的地方

按[对话原件](#sources)的说话人来读，最初是 Ren 在 10 月 6 日提出一个直觉，怀疑「我」和世界的划分是否根本。12 月 1 日问经典能否从量子内部产生，12 月 2 日把「不二」说成同一条相连的因果过程。到 12 月 3 日，问题变成波粒互补和信息损失为何必然。12 月 4 日又分出两问，一问是否已经超出哥本哈根，另一问能否反过来从因果组合说明为什么偏偏是量子力学。

早期《量子物理语言 · 从虚到测》第 225–226 行把粒子一侧写成局部点击、离散计数，代价是失去干涉。这句话经不起[逐个电子的真双缝实验](https://arxiv.org/abs/1210.6243)。当电子一个个留下位置记录时，累计分布正显示干涉。要把那一栏改成**能够区分电子经过哪条路的记录**，并说明谁能接触它。屏幕记下落点和缝旁仪器记下路径，是两种记录。

旧论文也纠正过自己。[两轮审阅的第七条意见](../../history/pieces/physics-and-quantum/papers/beyond-copenhagen-ontic-foundations/companion/REFEREE-AUDIT-LOG.md#L32)要求收窄标题里的「超越」。[修订稿首节](../../history/pieces/physics-and-quantum/papers/beyond-copenhagen-ontic-foundations/paper-en.md#L13)讲得很清楚，工作做到了把教科书常常留给外部观察者的几件事逐件建模，没有证明哥本哈根内部矛盾。[哥本哈根这一名称本来就涵盖多种立场](https://plato.stanford.edu/entries/qm-copenhagen/)，不能把它们统统解释成意识创造现实。

<a id="slits"></a>
## 二　一个电子，第二条路怎么会让它更少到达某处？

对一个忽略自旋的纯态粒子，波函数 $\psi(x,t)$ 是量子态在位置表象中的复振幅。共同乘一个恒定相位不改任何概率。让一路相对另一路多走半个波长，就可能把相长改成相消。取两缝同时开放时到达同一位置的两个振幅 $a,b$，把缝宽、传播和入射权重都计入。若路径还分别留下归一化的纯标记 $e_0,e_1$，屏上概率密度按[振幅相加与玻恩规则](https://www.feynmanlectures.caltech.edu/III_01.html)给出

$$
\|a e_0+b e_1\|^2
=|a|^2+|b|^2+2\operatorname{Re}\!\left(a^*b\,\langle e_0|e_1\rangle\right).
$$

取 $a=-b\ne0$。标记相同，这个位置是暗的。标记正交，交叉项为零，这里反而亮了。无人读取标记也一样。把两条路当成两堆各有非负概率的小球，单纯相加就做不到相消。这个计算用了线性叠加、态的复内积、系统与标记的组合律和玻恩规则。它不会自己说明自然为什么采用这些前提，也没有给每一发指认一条经典轨道。

旧档 [CFP3 的两路径证明](../../history/pieces/physics-and-quantum/papers/inevitable-laws-and-information-loss/paper-en.md#L50)用的是等幅相干输入、独立制备的有限维仪器和两路分别施加的幺正 $U_0,U_1$。它处理干涉的核心，真实缝宽、距离和波长决定的衍射包络还要另算。记仪器初态为 $\omega$，两路条件态为 $\omega_j=U_j\omega U_j^\dagger$。扫描相位 $\phi$ 时，一个输出端的概率、条纹可见度和仪器可辨度分别是

$$
c=\operatorname{tr}(U_0\omega U_1^\dagger),\quad
p_+(\phi)=\frac{1+\operatorname{Re}(e^{i\phi}c)}2,\quad
V=|c|,\quad D=\tfrac12\|\omega_0-\omega_1\|_1 .
$$

[Englert 不等式](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.77.2154)给出 $V^2+D^2\le1$。纯初态时等号来自两个纯态的迹距离公式。混合初态可以添一个参考系统做纯化，再舍掉参考，区分能力只会下降。两路等先验，最优猜路成功率是 $(1+D)/2$。旧 Lean 证明了上界，最优测量的普遍可达性可对照 [Holevo–Helstrom 定理](https://cs.uwaterloo.ca/~watrous/TQI/TQI.double.3.pdf)。

<a id="echo"></a>
## 三　让两种解释走到第二次相遇

把路叫作 $S$，把一枚能当记录仪的量子比特叫作 $E$。令 $S$ 从 $|+\rangle=(|0\rangle+|1\rangle)/\sqrt2$ 出发。两路分别对 $E$ 做恒等和翻相 $Z$，合起来就是受控 $Z$ 门，记为 CZ。下面只改变仪器的准备方式。

| 初态 | 若只走左路，仪器会怎样 | 若只走右路，仪器会怎样 | 不分组的条纹 | 只凭这枚仪器最优猜路 |
|---|---|---|---|---|
| $E$ 为 $\lvert+\rangle$ | $\lvert+\rangle$ | $\lvert-\rangle$ | 消失 | 必对 |
| $E$ 为完全混合态 $I/2$ | $I/2$ | $I/2$ | 消失 | 一半 |

两种情形连作用在路上的单次信道都一样。第二种情形的[完整联合态](../../history/pieces/physics-and-quantum/papers/inevitable-laws-and-information-loss/paper-en.md#L65)是一半「路为正相、仪器为 0」，一半「路为负相、仪器为 1」。按仪器读数分组会见到相差半个周期的两套条纹，合起来正好平。[Schwindt、Kwiat 与 Englert 的实验](https://arxiv.org/pdf/quant-ph/9908072#page=3)已经演示了没有可用路径信息时仍能按标记找回条纹。分组只改变条件统计，不会改写先前的落点。若另有可用的纯化参照，联合能辨到的还可能更多。

**同一个例子已进入现役。** 在第二种情形分别制备正相和负相。[第一次相遇](../../formal/Dao/Analysis/Geometry/ContactEcho.lean#L91)之后，两边各自的完整局部态都为 $I/2$，互信息与所算的熵产生都为 $\ln2$。原来是正相还是负相，藏在两边如何配对里面。

- 保留原来这一对，在落屏前再做一次 CZ。因为 $\mathrm{CZ}^2=I$，原来的正负相复原。读 $X$ 的正端口，概率分别为 1 和 0。
- 换成局部态完全相同、却与路无关的独立仪器，再做一次 CZ。两种输入都只剩 $1/2$。

[恢复、替换与同一份报告对应不同后果的证明](../../formal/Dao/Analysis/Geometry/ContactEcho.lean#L120)对这两种制备在同一乘积基下用经典相关表就够了。它说明互信息的数值没有告诉我们关联的内容。它没有证明这件事需要纠缠。若把两种制备先等权混在一起，第一次相遇的互信息也会变成零，不能混用两个账目。另见[更早的连续相位版本](../../history/explorations/direction-review-20261216/contact-readout/ContactEcho.lean#L112)与[现役说明](INFORMATION-AND-TIME.zh.md#integrated-physics)。

<a id="control"></a>
## 四　我们今天能多问一步什么？

这次把问题换成**仅凭路这一侧，能不能查明第一次相遇时仪器究竟有没有能力记路？** 上节的反做 CZ 能找回输入相位，对两种仪器却都成功，因而答不了这一次。下面是本次纸笔推导，借用[后续同答](../../formal/Dao/Core/Kernel/Continuation.lean#L64)的证明方法，尚未在 Lean 中实现。

令路的初态仍为 $|+\rangle$，初始仪器态为 $\omega(v,d)=(I+vZ+dX)/2$，$v,d\ge0$，$v^2+d^2\le1$。$X,Y,Z$ 是泡利矩阵。条件态之差为 $dX$，因而 $D=d$，而 $c=v$。固定 $v$，从 $d=0$ 到 $\sqrt{1-v^2}$，整条干涉曲线都相同。等幅输入后仪器边缘也是同一个 $(I+vZ)/2$。即使分别把两边的局部态都测全，也不能选定 $d$。

**如果只能操作路，重复多少次都无效。** 允许任意有限次路侧操作、辅助、记录和根据记录改选路侧操作，并允许与原仪器重复做 CZ。按仪器的 $Z$ 基把联合态分成四块。给定 $v$，两个对角块起初逐块相同。每个路侧操作的每一结果分支和 CZ 都只在块内作用。读路时只用两个对角块之和。因此每条完整记录的概率都一样。这里拿未归一化的分支态作为状态，拿记录概率是否超过任一有理数作为问句，正合 `sameOfClosed` 的两个前提。

**如果可以转动仪器，转多少才够？** 在第一次 CZ 之后，允许自行预排有限个 CZ 和仪器的 $R_y(\theta)=e^{-i\theta Y/2}$，旋转角绝对值总和至多 $B$ 弧度。两种候选共用同一个 $v$。路侧辅助的初态相同，独立于仪器，不能取得仪器的纯化参照。路侧可反馈，CZ 时序与仪器转角预先选定。只供一份联合态，末端只读路侧，所有结果都入账。在这些时序与操作上取最优，两种 $d_0,d_1$ 的记录分布可达到的最大总变差为

$$
\boxed{\mathrm{TV}_{\max}=\tfrac12|d_1-d_0|\,\sin\big(\min\{B,\pi/2\}\big).}
$$

总变差是两分布对同一事件给出的最大概率差。上表两台仪器等先验，$B=0$ 只能猜，$30^\circ$ 时最佳成功率为 $62.5\%$，$90^\circ$ 时达 $75\%$。这里猜的是**用了哪种仪器**。上表的「必对」指已知仪器时猜路。

**上界。** 将路侧操作连同辅助和记录一起做等距扩张，把最后不读的部分留到最后再丢。首遇后的两个正交分量 $|+0\rangle,|-1\rangle$ 演化成 $a,b$，两种情形的态差是 $(d_1-d_0)(|a\rangle\langle b|+|b\rangle\langle a|)/2$。把 $a,b$ 沿仪器基分为 $a_0,a_1,b_0,b_1$。设 $\|a_1\|=\sin\alpha,\ \|b_0\|=\sin\beta$，角在第一象限。起初均为零。路侧操作和 CZ 保持各块范数。一次旋转后 $\|a'_1\|\le\cos(|\theta|/2)\sin\alpha+\sin(|\theta|/2)\cos\alpha$，另一分量同理。当 $B\le\pi/2$ 时归纳得 $\alpha,\beta\le B/2$。丢掉仪器后，

$$
\left\|\operatorname{tr}_E |a\rangle\langle b|\right\|_1
\le \sum_{k=0}^1\|a_k\|\|b_k\|=\sin(\alpha+\beta)\le\sin B.
$$

加共轭项，乘态差系数，再取一半迹范数即得上界。更大的预算用原联合态的迹距离封顶。

**取等。** 令 $\theta=\min\{B,\pi/2\}$。路上做 Hadamard 门，仪器转 $-\theta$，随后再做 CZ，读路的 $X$。将这个读数倒推到首遇后，测的是 $Z_S\otimes(Z_E\cos\theta+X_E\sin\theta)$，均值为 $d\sin\theta$。两种正端口的概率差恰好取等。若规定只能在最后一次 CZ 之后转仪器，读路便仍然无效。若允许直接读仪器或只报筛选后的子样本，问题也变了。

这条界限刻画了一套特定控制条件。与[量子可观测性](https://arxiv.org/abs/quant-ph/0307127)、[固定环境基与经典记忆](https://arxiv.org/abs/2412.01998)、[有限环境访问下的量子擦除](https://arxiv.org/abs/1410.2313)有近邻。不能据此宣称新物理。即使首遇后额外对路做一次不读结果的 $Z$ 投影，上述 $Z_S\otimes X_E$ 仍能保留。这个诊断单独也不能判定坍缩。

<a id="why"></a>
## 五　离「为什么偏偏是量子」还差在哪里？

**从退相干到一个结果。** [CFP2 的五个步骤](../../history/pieces/physics-and-quantum/papers/complex-spaces-situations-and-projections/paper11-complex-spaces-situations-and-projections.md#L197)把换坐标、只看子系统、压去非对角项、给定结果后更新、写成宏观报告分开。对完备正交投影采用 Lüders 更新，且结果 $k$ 的概率 $p_k>0$ 时，不读结果的状态与已知 $k$ 的条件态相距 $1-p_k$（迹距离）。原因是其他分量都在正交子空间，未读态还给它们合计 $1-p_k$ 的权重。即便已去尽相干，等概率两结果时这段距离仍有 $1/2$。条件更新用到了「已知 $k$」。把它当作唯一结果的来历，就把所问的事提前借走了。参阅[退相干和测量问题综述](https://arxiv.org/abs/quant-ph/0312059)。

**从一个观察者到几个观察者。** 旧代码 `ProjectionTaxonomy.lean` 第 362–378 行把三种诠释做成三个标签，操作律没有读取标签。它只能说明同一组预测选不出额外的名字。[CFP4](../../history/pieces/physics-and-quantum/papers/multi-observer-local-friendliness/paper-en.md#L65)较强的一步是让朋友的记忆也参与后续干涉，算出一组固定测量下，记录的可辨度怎样限制联合相关。其阈值只管指定测量。[局域友好性定理](https://arxiv.org/abs/1907.05607)约束在观察者尺度上仍可控制量子演化时，哪些关于事件绝对性、局域性和选择的前提能一起留住。它并未替我们选出唯一应放弃的那条。

**从原因到可分的效应。** 旧档 `ObjectiveCollapseBounds.lean` 第 319–325 行证明每个固定 $\Gamma,t$ 的那条退相位信道，都能由 CZ 和随 $\Gamma,t$ 选择的环境复现。测互补方向能把理想无噪声演化与退相位分开，仍分不开两种完全匹配的局部信道。若另有根据保证 $0<v_{\rm obs}\le e^{-\Gamma t}$ 且 $t>0$，可得 $\Gamma\le-\log(v_{\rm obs})/t$。这没有证明 $\Gamma=0$，也没构造一个固定环境在一切干预和时刻都与坍缩模型相同。旧 CFP8 的干涉数据是模拟，外部基准是参数化对照。没有查到这条线测出了偏离标准量子力学的效应。

**从计数到玻恩规则。** 更早的《Born rule推导候选 · Markov桥S18》第 24–27 行把振幅概率等于归一化质量当作前提。后来有两条真正不同的条件推导。

1. [CFP6 有限维证明](../../history/pieces/physics-and-quantum/papers/beyond-copenhagen-ontic-foundations/paper-en.md#L133)从复矩阵的全体效应 $0\le E\le I$ 出发。每个效应有单一的概率，非负、归一，和仍是效应时可加。于是有唯一密度矩阵 $\rho$ 给出 $\Pr(E)=\operatorname{tr}(\rho E)$。仅给二维锐投影和补余可加时，旧包有非玻恩反例。对照 [Busch 的结果](https://arxiv.org/abs/quant-ph/9909073)。这一路固定了效应，求态。
2. 切仓后的[返回实验](../../history/explorations/direction-review-20261216/propagation/carriers/README.zh.md#return)把一件东西送出去再收回来，与旧伙伴联合检验。方向空间、足够的旋转、让每个输入平均方向清零的随机操作与替换在回访时相差至多 $\epsilon$，以及直通和替换接受率满足 $3p>8(q+\epsilon)$，合起来才选出三维方向球。再给[整个锥上的可加有界计数](../../history/explorations/direction-review-20261216/propagation/carriers/README.zh.md#effect)，可用二阶复厄米矩阵表示并得到唯一效应。这一路固定标签表示，求效应。方向的三维不能直接当成物理空间的三维。计数形式也没有指定复合系统如何组成。

**从复合规则到复数。** [CFP5](../../history/pieces/physics-and-quantum/papers/causal-flux-and-quantum-uniqueness/paper-en.md#L155)在另一组局域层析、特定态与效应的自对偶配对及归一化条件下选出三维。排除某些超量子关联也没有把所有其他理论排尽。[Renou 等的网络](https://www.nature.com/articles/s41586-021-04160-4)与 [Barrios Hita 等的实数表述](https://arxiv.org/abs/2503.17307)值得一起读，给复合系统用什么规则会改变结论。问题由此收紧到「什么独立制备和重逢操作迫使我们采用这种复合规则」。[已有信息论重构](https://arxiv.org/abs/1011.6451)也明确加入纯化等条件。

<a id="pbr"></a>
## 六　波函数只是我们不知道的一张表吗？

设两种纯态制备有时会产生完全相同的底层状态，测量只能依这份状态和测量装置决定统计。若独立制备两份时，底层也独立，偶尔两份都会落在重叠区。此时四种制备组合对同一底层状态都可能。可是可以安排一种联合测量，让四种结果各被一种制备严格禁止。四个结果都得以零概率发生，与总概率为一冲突。这是 [Pusey、Barrett、Rudolph](https://arxiv.org/abs/1111.3328) 在这对态上的论证。它限制怎样把波函数解释为未知状态的概率分布，没有证明波函数就是在三维空间中流动的物质，更没有选定一次结局。

[旧 CFP6](../../history/pieces/physics-and-quantum/papers/beyond-copenhagen-ontic-foundations/paper-en.md#L66)处理离散权重。CFP7 的 `MeasurePBR.lean` 第 500–507 行把结论推进到一般可测空间上的制备测度互奇异，仍需独立乘积及相应概率表。CFP8 则问，放松独立多少就能躲开这个反证？[Mansfield 的表 I、II 和第六节](https://arxiv.org/pdf/1412.0669#page=5)已有相关制备的例子，并强调怎样记入共同原因会改变结论。下面追问达到旧下界是否要牺牲单边分布。

### 旧下界与旧例子之间的距离

单份制备标签 $0,1$ 分别代表 $|0\rangle,|+\rangle$。两份输入 $x=(b_1,b_2)$，联合测量结果 $k$ 也写成二位。按旧 `PBRTheorem.lean` 第 257–265 行的四个基向量取内积再平方，目标概率 $T_x(k)$ 是两串二进制位不同的个数除以 4。第一行按 $00,01,10,11$ 排列是 $(0,1/4,1/4,1/2)$，其余行把列号与 $x$ 逐位异或。

用 $\mu_0,\mu_1$ 表示两种单份底层分布，$w$ 是两者重叠的质量，有限情形为 $\sum_\lambda\min(\mu_0(\lambda),\mu_1(\lambda))$。记 $J_x$ 为两份实际联合分布，$Q_x=\mu_{b_1}\otimes\mu_{b_2}$ 为独立参考。取 $\delta=\max_x\mathrm{TV}(J_x,Q_x)$，有限分布的总变差为差的绝对值之和的一半。四行都用同一随机响应 $K$，它只看收到的两份底层状态。规定每行输出与 $T_x$ 的总变差至多 $\varepsilon$。

旧 `RelaxedPBR.lean` 第 1553–1563 行给精确表的下界 $w^2\le4\delta$。第 2171–2185 行名为「Sharp Converse」的见证在 $w=1/2$ 时给出 $\delta\le1/4$。核对第 1485–1495、1786–1789、1820–1822 行，模型没有要求保边缘，旧例的 $11$ 行把两边各自取公共值的概率从 $1/2$ 变成 $1/4$。旧实验脚本另有保边缘的整表例子和 $1/16$ 的算术阈值，后者只计算搬移量和对角错误和。还要看整个响应能否同时做到。

<a id="sharp"></a>
### 这次补的手推，保留两边各自分布也能取等

固定 $w\in[0,1]$，允许选择有限底层状态空间和分布。只要求上述两种制备、两份、这一张联合测量表，同时要求 $J_x$ 有指定的两个边缘。对任意误差上限 $\varepsilon\ge0$，

$$
\boxed{\delta_{\min}(w,\varepsilon)=\max(0,w^2/4-\varepsilon).}
$$

**为什么不能更少？** 四个独立参考都含有同一个质量为 $w^2$ 的子分布，即单份重叠部分与自身的乘积。响应的四项相加为一，所以四个 $Q_x$ 各自输出本行禁格 $x$ 的概率之和至少是 $w^2$。换成 $J_x$，每个概率至多变动 $\delta$，禁格概率又至多是 $\varepsilon$。于是 $w^2\le4(\delta+\varepsilon)$。

**为什么能做到？** 让两边各自独立决定发哪类牌。以概率 $1-w$ 发一张私牌 $P_b$，上面记着自己的制备位。其余时候发一张公共牌，上面是四个等可能的两位数之一。每边共六种可能的牌，重叠恰为 $w$。公共牌的数字允许相关。取 $t\in[0,1]$。

- 两张都是公共牌时，先均匀取 $A$，再独立取 $L$，分布为 $tT_x+(1-t)U$，其中 $U$ 为四项均匀分布。两张牌为 $A$ 和 $A\oplus L$。每边仍均匀。仪器答两牌异或。
- 仅一张私牌时，翻转已知的那一位，另一位公平抽取。左右哪边拿私牌等可能，合起来恰为 $T_x$。
- 两张私牌时，输入可由牌读出，按相应的 $T_x$ 作答。后两类发牌均保持独立。

给定第一张公共牌，异或是置换。只有双公共块偏离独立，质量为 $w^2$，且 $\mathrm{TV}(T_x,U)=1/4$。所以 $\delta=tw^2/4$，每行实际误差为 $(1-t)w^2/4$。选满足误差上限的最小 $t$ 即可，$w=0$ 直接独立。特别是 $w=1/2$ 且要精确复现全部十六格时，最小偏离为 **$1/16$**。

这也能由两个各自只知道本地输入的制备端实现。共同随机源预给均匀两位 $R$ 和独立的 $N\sim tT_{00}+(1-t)U$。两边若发公共牌，分别写 $R\oplus(b_1,0)$ 和 $R\oplus(0,b_2)\oplus N$。不需通信。代价是制备端共享了随机源。这里的 $w$ 衡量发出来的牌。若把共同原因也写入完整底层状态，重叠需要重算。$\delta$ 属于模型内部，不能靠统计这十六格直接读出。

<a id="more"></a>
### 加什么问题会改变结论？

**只添一种单体测量就能推翻 $w=1/2$ 的例子。** 两单份底层分布的总变差是 $1-w$，任何同一读出都不能提高它。但 $|0\rangle,|+\rangle$ 的最优区分测量给 $1/\sqrt2$，可直接对两密度矩阵的差取正谱投影。因此要精确复现所有有限结局单体测量，必须 $w\le1-1/\sqrt2$。

反过来，在此范围内，对任一这样的测量，设两种量子预测为 $p_0,p_1$。令 $r$ 为两者逐项较小值归一化后的分布，其归一化前总质量至少为 $1-1/\sqrt2$。所有公共牌一律按 $r$ 作答，私牌 $P_b$ 按 $(p_b-wr)/(1-w)$ 作答。两边公私标志独立，公共数字不参与这些回答，所以任意一对分别做的局部测量也给出精确乘积统计。这里允许回答依赖整项测量。这个限制与第五节给同一效应单一赋值的条件不同。

**还可以覆盖哪些联合测量？** 固定这四种输入，当 $0<w\le1/10$ 时，取 $t=1$ 的同一组发牌分布，甚至能为每一项有限结局的双体 POVM 配上精确的随机响应。以下给出充分范围，尚未求最大范围。

设一项测量的四行预测为 $q_x$。输入只相差一位的两行，其共同质量至少为 $h=1-1/\sqrt2$，因为固定相同的那一份以后等效于单体测量。任删第 $k$ 行，余下三行的共同质量 $m_k=\sum_z\min_{x\ne k}q_x(z)$ 至少为 $c=(\sqrt2-1)^2/6$。为看清后一个界，对每一结果 $z$ 将三行概率的平方根排成 $a\ge b\ge r$。任两行平方根内积至少为输入态内积的绝对值，这由逐效应的柯西不等式和效应之和为单位阵得出。三对输入中两对相差一位，一对相差两位。故

$$
\sqrt2+\tfrac12\le\sum_z(ab+ar+br)
\le\tfrac32+\sqrt{6m_k}.
$$

末步用了 $2ab\le a^2+b^2$ 和 $\sum_z(a+b)^2\le6$。双公共牌若异或为 $k$，第 $k$ 行不可能，按剩下三行归一化的共同部分作答。仅一张私牌时按相容两行归一化的共同部分作答，这两行只相差一位。对输入 $x$，第 $k$ 类双公共牌的总权重为 $w^2 T_x(k)$，加遍所有 $k$ 只算一次 $w^2$。这样每行每格所用的质量至多是该格预测乘

$$
w^2/c+2w(1-w)/h\le0.965<1.
$$

双私牌知道两位，按该行未分配的余量归一化作答，余量总和恰为 $(1-w)^2$。原 PBR 测量可以沿用异或回答，乘积测量沿用上段回答。这里仅模拟四个输入到各次单项测量的概率，未提供连续测量的状态更新。

**同一构造不能无限复制。** 取 $w>0$，让 $n$ 个来源都输入 0，要求任意两张都按同一 $t=1$ 的联合律发牌。公共牌 00 记 $f=1$，公共牌 11 记 $-1$，其余记零。则 $\mathbb Ef=0$、$\mathbb Ef^2=w/2$、$\mathbb Ef_i f_j=-w^2/4$。求和的方差非负强迫 $n\le1+2/w$。这只排除了这一套发牌法的任意扩展。在有限个来源中后来才决定配哪一对，若允许更换底层分布和响应，最优代价仍待另求。

<a id="sources"></a>
## 七　停在什么地方，怎样接手

先保留两种相互制约的认识。**让观察者回到同一个世界里**，能把「看不见了」追问到哪种关联、哪个操作、哪一次相遇。**只说万物彼此关联**，不能代替独立性、混合律、读数规则和能做哪些控制的物理根据。过早把两者合成一个世界观，反而会抹掉这次最有用的两个区别。

若只继续一件事，我会保留第四节两种会给出相同条纹的装置，给两者同一套校准误差和可用控制。先问实际可达的读数区间还分不分开。再去实测，需要在读数前确定装置、误差和失败条件。若在这组控制下，普通随机翻相模型就能逐项重现全部记录，就停下用这些记录证明量子特有机制的尝试。已知[有限访问与恢复的研究](https://arxiv.org/abs/2611.26368)及[相关制备研究](https://arxiv.org/abs/1412.0669)已经走过一段。这里不以文献检索未遇到相同式子来主张首创。

### 怎样读回没有解包的原件

[物理存档说明](../../history/pieces/physics-and-quantum/PIECE.md)记录了不同版本。下面的路径相对于只读标签 `archive/v1-final` 所指的提交 `51a1415c67`。本地摘录的论文多来自另一修订 `add3cf5703`，历史标题、审阅和证明要分别读。可从仓库根直接运行

```sh
git show archive/v1-final:sources/15-codex-theory-conversations/2026-12-04-beyond-copenhagen-ontic-foundations.md
git show archive/v1-final:drafts/2026-12-06-cfp7-deep-quantum-foundations/POST-COPENHAGEN-UNIFIED-SYNTHESIS.zh.md
L=experiments/integrated-correction/general-framework/generative-basis/lean
git show "archive/v1-final:$L/inevitable-laws/InevitableLaws/WaveParticleComplementarity.lean" | cat -n
git show "archive/v1-final:$L/quantum-frontier-foundations/QuantumFrontierFoundations/RelaxedPBR.lean" | cat -n
```

| 线索 | 旧路径与行号 |
|---|---|
| 更早的两个判断 | `sources/07-shengsheng-buxi/ssbx-repo/义理/` 下的 `量子物理语言 · 从虚到测.md` 209–228 和 `Born rule推导候选 · Markov桥S18.md` 21–29 |
| Ren 的原问 | `sources/15-codex-theory-conversations/` 下的 `2026-10-06-nondual-me-world-intuition.md` 3–14、`2026-12-01-classical-from-quantum-no-hard-cut.md` 7、`2026-12-02-immanent-causal-flow-and-pass-through.md` 7、`2026-12-03-inevitable-laws-complementarity-planck-gravity-primes.md` 9、`2026-12-04-beyond-copenhagen-ontic-foundations.md` 9、`2026-12-04-causal-flux-quantum-uniqueness-cfp5.md` 13–19 |
| CFP1–3 | `theories/becoming/topics/CAUSAL-FLOW-PHYSICS.zh.md` 44、`$L/causal-space-projection/CausalSpaceProjection/ProjectionTaxonomy.lean` 230–236、362–400、上面波粒证明 23–64、344–410、478–588 |
| CFP4–6 | [多观察者](../../history/pieces/physics-and-quantum/papers/multi-observer-local-friendliness/paper-en.md#L103)、[自对偶前提](../../history/pieces/physics-and-quantum/papers/causal-flux-and-quantum-uniqueness/paper-en.md#L155)、[语境性与六条约束](../../history/pieces/physics-and-quantum/papers/beyond-copenhagen-ontic-foundations/paper-en.md#L119)。`$L/quantum-ontic-foundations/QuantumOnticFoundations/` 下的 `PBRTheorem.lean`、`BornRuleUniqueness.lean` 41–53、624–626、917–922、`ObjectiveCollapseBounds.lean` 319–325、588–604 |
| CFP7–9 | `$L/quantum-deep-foundations/QuantumDeepFoundations/MeasurePBR.lean` 500–507、上面放松独立的证明 1412–1414、1485–1563、1786–1822、2171–2185。`drafts/2026-12-07-cfp9-quantum-frontiers/CFP9-UNIFIED-FRONTIERS-SYNTHESIS.zh.md` 21 回顾前一轮，随后的场论工作另问 |
| 实验范围 | `experiments/quantum-frontier-foundations-lab/` 下的 `relaxed_pbr_lab.py` 171–226、300–334 与 `quantitative_firewall_csl_lab.py` 1–13 |

**本次核对。** 对 CFP1–8 的八份历史校验记录逐项比过，所列 40 个 Lean 模块的源码摘要均与标签内文件一致。旧记录标为通过，未重编。第四节从四阶矩阵直接算了六组 $(v,d)$ 在 0 至 90 度各整数角度的取等方案，共 546 项。第六节从原基向量另算目标表，对 $w,t$ 各取 $0,1/8,\ldots,1$ 和四种输入，以有理数核对 324 行的归一化、边缘、制备总变差与整行预测误差。以上是模型内复算。两项新推导及额外测量的边界均为纸笔论证，未作 Lean 机检或物理实验。
