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

<a id="check"></a>
## 依据与复核

测量前后才得到部分问题信息的区别，可参照 [Ballester、Wehner、Winter](https://arxiv.org/abs/quant-ph/0608014) 和 [Carmeli、Heinosaari、Toigo](https://arxiv.org/abs/1804.09693)。本文按原项目的三种态、六个分支和成功事件直接证明数值，未把现成文献中的其他制备或先验移入本例。全部数字为数学推导，没有设备实验。

单线程重放时，`BUILD` 指向[原核验器](../../contact-readout/check.py) 以 `--save` 保留的可信本地构建，`FORMAL` 指向已有匹配工具链、锁文件和 Mathlib 的 `formal` 目录。从仓库根目录运行

```sh
python3 -B docs/design/direction-review/quantum-systems/late-read/check.py \
  --build "$BUILD" --formal "$FORMAL"
```

[核验器](check.py) 复用原模块布局，核对归档与当前源码后只编译 `LateRead.lean`。本次匹配包括 `ContactRepair` 在内的 233 个依赖模块，15 处公理检查只列 `propext`、`Classical.choice`、`Quot.sound`。源码匹配不能为来历不明的编译对象背书。独立跨模型审阅只读，未跑测试。全量留阶段末。
