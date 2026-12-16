# 提前测完，多留几个符号能补回来吗？

2026-12-13　⑥ · [原来的修复](../../contact-readout/README.zh.md) · [Lean 证明](LateRead.lean) · [聚焦重放](#check)

**补不回来。** 沿用原来的三种制备和两次相遇。测量时还不知道后来要分哪两路，测完只交一个经典符号，字母表可以任意大但有限。后来者拿到候选对，能按每个符号、每一对分别随机解码。六例等权，精确最优率为

$$
\boxed{P_{\rm 固定}^*(k)=\frac12+\frac{2\sqrt5}{15}k},\qquad 0\le k\le1.
$$

两个符号已经够取等。更能分清原因的对照是把一位信息从另一头送过来。**在测量前只告诉测量器「候选是不是 2 和 3？」** 让它仍旧只交一个二值结果。只要 $k>0$，就能超过所有上述固定测量。

| 决定测量时已知道什么 | 测完留下什么 | 六例平均修复成功率 | $k=1$ |
|---|---|---:|---:|
| 不知候选，允许任意固定有限结果测量 | 一个经典符号 | 最优 $1/2+2\sqrt5\,k/15$ | 约 79.81% |
| 只知是否为 2 和 3 | 一位 | 本文构造 $1/2+2k/5$ | 90% |
| 知道完整候选对 | 一位 | [原指定读法](../../contact-readout/ContactRepair.lean#L63) $1/2+32k/75$ | 约 92.67% |

后两行是可达到的值。$k=0$ 时三行都只有一半。差别来自选读法时能否用到问题的信息。这个结论只比较同一个量子比特的读出。

## 究竟算哪六次

甲写入时只有一路亮。沿 [ContactRepair.written](../../contact-readout/ContactRepair.lean#L22) 和 `beforeLoss`，三种相位的平面向量是

$$
v_0=(1,0),\qquad v_2=(-3,4)/5,\qquad v_3=(-3,-4)/5.
$$

同一路在两组候选中制备完全相同的态。候选为 $(0,2),(0,3),(2,3)$，每对的左、右各作一次真因。`h=false` 表示左路为真。原程序的 [finish](../../contact-readout/RepairVisit.lean#L68) 和 [win_eq](../../contact-readout/BitLimit.lean#L18) 把选中真因接到最后一次处置，成功事件是保护、余量 5、剩余步数 0。[repaired](LateRead.lean#L157) 仍以这件事评分，再用原 [meanSix](../../contact-readout/BitLimit.lean#L21) 平均。

两次相遇后只给测量器系统这一枚量子比特。保留原关联的概率 $k$ 对六例相同，保留与否独立于来历，币值不交出。允许依 $k$ 设计测量。测量器收不到样本、另一个副本、环境、端口名或候选提示。没有筛掉的分支。解码者此后只有符号和候选对，无可再测的余态。

## 从半正定效应到上界

**一、每个符号有多大区分力。** 令 $E_y$ 是给出符号 $y$ 的 $2\times2$ 复矩阵。只要求半正定及 $\sum_y E_y=I$，即有限结果的正算子值测量（POVM）。写成

$$
E_y=\begin{pmatrix}r&b-\mathrm i c\\ b+\mathrm i c&s\end{pmatrix},
\qquad a_y=(r+s)/2,\quad n_y=(b,c).
$$

[ContactEcho.recovered 和 erased](../../contact-readout/ContactEcho.lean#L89) 分别给回原相位态与 $I/2$。将效应乘上[原相位矩阵](../../contact-readout/Phases.lean#L49)取迹，再按 $k$ 混合，就有

$$
p_i(y)=a_y+k\,n_y\cdot v_i,\qquad
a_y\ge0,\qquad \sum_y a_y=1.
$$

对任意单位方向 $v$，两枚反向纯态给出的权重 $a_y\pm n_y\cdot v$ 都非负。若 $n_y\ne0$，取 $v=n_y/\|n_y\|$ 得 $\|n_y\|\le a_y$。所以在 $a_y>0$ 处可写 $m_y=n_y/a_y$。$a_y=0$ 的符号在三种制备下都不会出现。见 [bornForm、probForm 与 support](LateRead.lean#L33) 和 [radial](LateRead.lean#L132)。

**二、后来才知道候选。** 对候选 $(i,j)$，收到 $y$ 后以概率 $q_y$ 选左。两种真因的成功率之和，对这个符号的贡献为

$$
p_i(y)q_y+p_j(y)(1-q_y)\le\max\{p_i(y),p_j(y)\}.
$$

逐符号选概率较大的一方就能取等，平局任选。求和再除以二，该对最优率就是 $1/2+\sum_y|p_i(y)-p_j(y)|/4$。[pairBound](LateRead.lean#L178) 核了每一对的上界，未要求三个解码规则一致。

**三、同一个效应要同时服务三对。** 固定 $y$，三个实数 $n_y\cdot v_i$ 的两两绝对差之和正好是最大值减最小值的两倍。三点的最长边为 $D=4\sqrt5/5$，由 0 到 2 或由 0 到 3 都达到。于是

$$
\sum_{i<j}|p_i(y)-p_j(y)|\le 2k D\,a_y,\qquad
P_{\rm 六例}\le\frac12+\frac1{12}\sum_y 2kD\,a_y=\frac12+\frac{kD}{6}.
$$

拆出再多符号，$\sum_y a_y$ 仍为 1。[spread](LateRead.lean#L121) 逐边检验单位方向上的界，[upper](LateRead.lean#L195) 对任意有限结果类型与随机解码求和。

**四、取等。** 沿 $d=(2,-1)/\sqrt5$ 测量，两个效应是 [projective](../../contact-readout/Phases.lean#L62) 给出的正反投影。三个投影值依次满足

$$
d\cdot v_0=2/\sqrt5 > d\cdot v_3=-2/(5\sqrt5) > d\cdot v_2=-2/\sqrt5.
$$

两端正好是最长边的两点。对含 0 的两对，正就选左。对 $(2,3)$，正就选右。负号反过来。[attainedFixed](LateRead.lean#L231) 直接把该二值测量和解码代入六个原分支，达到上界。

## 改一项条件再看

[原账目](../../AfterLoss.lean#L99) 算出的候选是否等于 $[2,3]$，这是关于问题的一位，完全不要求知道真因。现在让测量器在选轴前收到它。若是，测 $Y$。否则测 $X$。三对都按正选左、负选右解码。三对沿各自轴的投影差都是 $8/5$，故平均成功率为 $1/2+2k/5$。[hintFromReceipts、oneHint 和 comparison](LateRead.lean#L245) 从旧收据核到这个严格差距。改变的是这位信息何时可用，原来的固定测量器没有它。

**保留另一项对照。** [旧的 5/6](../../contact-readout/FixedRead.lean#L38) 允许三个端口给出任意二值概率。这次固定了量子制备，受限的最优值在 $k=1$ 也[严格小于 5/6](LateRead.lean#L266)。但若在制备前从甲的原样本直接存下 0、2、3 三个记号之一，事后便能[六例全对](LateRead.lean#L277)。此时用到的信息入口变了。这里没有对齐硬件、保持时间或能耗，也没有给出等成本的优越性结论。

<a id="selective"></a>
## 如果下一位仍须有机会纠错，给测量器整个问题够吗？

把[守住入口的承诺](../../contact-readout/README.zh.md#room)交给测量器。初储 28、限 18 步，付一次读费，保留同一批旧样本。见到读数，接手者可以装一条，也可以两路都保护。**每一种可能出现的读数下，处理任意下一张图之后都得接得进新意见。** 在此前提下，比较准备结束时对所有处境都复原旧动作的平均概率。

现在测量器事先知道完整候选对。对每一对，可在同一枚量子比特上任选有限结果测量，只交出一个经典符号。保留率已知，更换环境没有标记。不允许再取样。原来的三种制备和六例权重不变。[所有这种测量和守约办法一起求最优](SelectiveRead.lean#L266)，结果为

$$
P^*_{\text{守约}}(k)=
\begin{cases}
0 & 0\le k<1,\\
\frac45-\frac{2\sqrt5}{15}\ \approx 50.19\% & k=1 .
\end{cases}
$$

直接在制备前留一位「第 0 路是否亮」可以达到 [2/3](../../contact-readout/RoomToCorrect.lean#L231)。平均猜得更准的相位方案在这里反而落后。制备前的一位用到了原信号。此处固定了三种相位，不能拿结果比较所有编码的优劣。

**为什么概率再小也会影响答案？** 两种原因都可能给出同一读数，程序就必须保护两路，多出来的保护使它无法完整复原。[接手者实际能做到的上限](SelectiveRead.lean#L24)恰是能排除另一种原因的那些结果的总概率。这也是两态无歧义判别允许回答「定不了」时的成功概率。凡是环境可能被换掉，每个有正概率的结果在两个来历下都能出现。[这时仍能保证准入](SelectiveRead.lean#L45)，只是在这份承诺下不能同时完整复原。

**完全保留时怎样取等？** 对一对单位向量 $v,w$，取中间方向 $u=(v+w)/\|v+w\|$，记 $c=u\cdot v=u\cdot w$。三对的 $c$ 依次为 $1/\sqrt5,1/\sqrt5,3/5$。以 $P_s$ 表示沿 $s$ 的纯态投影。[三个效应](SelectiveRead.lean#L166)为

$$
\frac{P_{-w}}{1+c},\qquad \frac{P_{-v}}{1+c},\qquad \frac{2c}{1+c}P_u .
$$

它们半正定且和为单位矩阵。第一项排除右边，第二项排除左边，第三项出现就两路都护。两种来历下都以 $1-c$ 的概率完整复原。[按三对等权平均](SelectiveRead.lean#L243)便得到上面的数。

**任意多结果为什么也过不去？** 沿用上节的 $a_y,n_y$，记 $p_s(y)=a_y+n_y\cdot s$。若 $p_w(y)=0$，由 $\|n_y\|\le a_y$ 得 $n_y=-a_y w$。于是 $p_v(y)=2(1-c^2)a_y=2(1-c)p_{-u}(y)$。反向同理。两边都可能出现时，完整复原的贡献为零。因此每个符号在两种来历的贡献之和至多 $2(1-c)p_{-u}(y)$。用[同一测量在方向 $-u$ 上的概率之和为一](SelectiveRead.lean#L139)，除以二就得到 $1-c$。这里沿用给定的操作和代价，通道的正概率表也需可信。[靠有限校准能否取得这份把握](../../contact-readout/README.zh.md#calibration)另有反例。

<a id="check"></a>
## 依据与复核

测量前后才得到部分问题信息的区别，可参照 [Ballester、Wehner、Winter](https://arxiv.org/abs/quant-ph/0608014) 和 [Carmeli、Heinosaari、Toigo](https://arxiv.org/abs/1804.09693)。本文按原项目的三种态、六个分支和成功事件直接证明数值，未把现成文献中的其他制备或先验移入本例。全部数字为数学推导，没有设备实验。

单线程重放时，`BUILD` 指向[原核验器](../../contact-readout/check.py) 以 `--save` 保留的可信本地构建，`FORMAL` 指向已有匹配工具链、锁文件和 Mathlib 的 `formal` 目录。从仓库根目录运行

```sh
python3 -B docs/design/direction-review/quantum-systems/late-read/check.py \
  --build "$BUILD" --formal "$FORMAL"
```

[核验器](check.py) 默认匹配含 `ContactRepair` 在内的 233 个模块，编译 `LateRead.lean`，检查 15 项。加 `--with-room` 需要含 `RoomToCorrect` 的构建，匹配 237 个模块，另编译 `SelectiveRead.lean`，合计 21 项。公理检查只列 `propext`、`Classical.choice`、`Quot.sound`。源码匹配不能为来历不明的编译对象背书。独立跨模型审阅只读，未跑测试。全量留阶段末。
