# 一起放出两束光，数到什么时候就能判？

2026-12-15 · [为什么问钟尺](../README.zh.md#look) · [给定物理条件](RETURN.zh.md#fixed) · [固定路线的限制](SINGLE.zh.md) · [两次起发的限制](RACE.zh.md#gap)

让三个物体从同一事件放开。$Q$ 自由下落，$P$ 带电，与 $Q$ 同速起步。中性反射体 $B$ 逆着光束飞，速率大小未知，非零且小于光速。三者分开后，$Q$ 同时发出两束光。一束只经 $P$ 往返，一束只经 $B$ 往返。每次回来，当即沿原来的分工再发。都不用读钟。

**对这两个模型，单靠这两串到达记录就能认出钟尺怎样变了。** 速率固定后，所有足够早的正起点都能在有限次接收内完成。判别规则不含初速大小和起点数值。

<a id="rule"></a>
## 接收者怎样做

1. 从零开始数带电回声。第 $i$ 次中性回声回来时记下总数 $N_i$。两束同时回来，就先把这次带电回声计入。起发本身不计。
2. 每遇到偶数次中性回声 $2j$，取 $a=N_j$、$b=N_{2j}-N_j$。第一次出现 $a>64b$ 时，选定这个 $j$。
3. 接着数到第 $3j$ 次中性回声。取 $c=N_{3j}-N_{2j}$。比较 $b^2$ 和 $ac$。

| 这一次读数 | 在两解中认出哪一个 | 自由下落者的早期电磁能量密度 |
|---|---|---|
| $b^2>ac$ | $(1-u)^2G$ | 升 |
| $b^2<ac$ | $(1+u)^2G$ | 降 |

在保证的窗口内，选中段长后没有等号。表中的能量趋势是[同一解的另一项预测](RADIATION.zh.md#pair)，计数时不读能量。64 是一个够用的门槛，尚未求最小值。

这里有两个值得复查的地方。选择 $j$ 的时候，$c$ 还没有发生。到 $3j$ 那一刻，也没有等下一次带电回声来证明“没有漏数”。[CountCommit](CountCommit.lean) 和 [CountFinal](CountFinal.lean) 把三条轨迹分别截到这两次接收的因果过去。第一次截止保留了这次选择和前面的每一次拒绝。第二次截止保留了全部结果。底层可达关系仍允许整个区域内的绕行。

[PairedTrains](PairedTrains.lean) 的 `two_pulses` 把两次截止、同一串回声和最终判断放在一起。[PulseTrain](PulseTrain.lean) 要求每一步有直达的去、回两段光路，下一跳恰从前一跳的接收事件出发，所有前缀都最早到达。两条信号各自只沿一串这样的事件走。[TrainPair](TrainPair.lean) 在证明里多构造一次更晚的带电回声，用它界定最后的计数。[TrainReadout](TrainReadout.lean) 的 `Tally` 只读截至第三段末已到的事件。这里把反射与重发理想化，未模拟波的振幅或探测器。

<a id="why"></a>
## 为什么三个整数够用

以下用固有时推导。令 $s=\pm1$，度量为 $(1-su)^2G$。中性体的速度大小在光速单位下为 $v$，写 $M=(1+v)/(1-v)>1$。由[两次往返的光路](RACE.zh.md#derivation)，两路首次返回时刻是
$$
 F(t)=t+t^2+(1+s)t^3+o(t^3),\qquad M t .
$$
选取 $j$ 个中性往返作一段，令 $D=M^j$、$L=\log D$。三段右端是 $Dt,D^2t,D^3t$。带电信号从起点 $t$ 一直往返，在中性回声回来时也不重置。

### 单次差别怎样积累

当 $x$ 很小时，一次带电往返使时间倒数减少
$$
 x^{-1}-F(x)^{-1}=1+s x+o(x).
$$
又有 $\log F(x)-\log x=x+o(x)$。取 $H_z(x)=1/x+z\log x$，便得到
$$
 \frac{H_z(x)-H_z(F(x))-1}{x}\longrightarrow s-z .
$$
设 $\varepsilon=1/20$。往返一次，$H_{s-\varepsilon}$ 减少超过一，$H_{s+\varepsilon}$ 减少不到一。在这里用到的足够小的正时刻，两者都随时刻严格下降。

令 $N$ 是从同一个起点数到 $y$ 为止的累计次数。这个数必定有限。否则前一函数每次减少超过一，却始终不低于它在 $y$ 的值。对 $N$ 次完整往返求和，再看第 $N+1$ 次已经超过截止，得到
$$
 H_{s+\varepsilon}(t)-H_{s+\varepsilon}(y)-1 < N
 \le H_{s-\varepsilon}(t)-H_{s-\varepsilon}(y).
$$
见 [TurnCost](TurnCost.lean)、[TurnWindow](TurnWindow.lean) 和 [TurnBound](TurnBound.lean)。这一步同时控制了次数随起点变早而增加时的余项。

### 先决定何时停，再分辨符号

令 $A=(1-D^{-1})/t$。对三个截止分别套用累计界，再相减。每段次数都满足
$$
 \big|a-(A-sL)\big|,\qquad
 \big|b-(A/D-sL)\big|,\qquad
 \big|c-(A/D^2-sL)\big|\ \le L/4+1 .
$$
两个累计数相减，取整对差值的影响最多一次。第三段的两项近似误差各至多 $2\varepsilon L$ 和 $3\varepsilon L$，合计 $L/4$。见 [TurnBlocks](TurnBlocks.lean) 和 [TurnRounding](TurnRounding.lean)。

固定 $D>1$，$t$ 越早，$A$ 越大。由上界和下界直接比较，足够早时，$D<32$ 不会通过，$D>128$ 必通过。所有通过的候选都满足 $D\ge32$。在中间范围内无需猜它会不会通过。给定任意 $M>1$，总有某个整数 $J$ 使 $M^J>128$。只要取 $1$ 到 $J$ 这有限多个早期窗口的交集，实际选中的第一个 $j$ 必在其中。这正是[有限次核对](CountRun.lean)保证[实际停止](CountChoice.lean)的理由。$J$ 只在证明中使用。

因为 $L\ge2$，三个数
$$
 s(A-a),\qquad s(A/D-b),\qquad s(A/D^2-c)
$$
都在 $[L/4,2L]$ 内。于是 $s(b-a/D)\ge -2L$，而 $s(b/D-c)\ge L/8$。只要已有 $a>64b$，就有
$$
 s(b^2-ac)=b\,s(b-a/D)+a\,s(b/D-c)>0 .
$$
三段中按等比变化的主项相消，计数留下了偏差的方向。见 [TurnThreshold](TurnThreshold.lean)、[TurnSign](TurnSign.lean) 和 [TurnRule](TurnRule.lean)。

<a id="scope"></a>
## 这一步借了什么

- 一次起发仍须选在分开以后、足够早的时候。早期窗口可以依赖实际速度和具体解。上述门槛没有给出对任意起点都有效的自检。若恰在共同出发点就发信，三者重合，往返次数失去这个意义。
- 要能区分两路，立即重发，精确数数并保存前面用得上的计数。每次实验只用有限个事件。固定 $M$ 让 $t$ 趋向零，光是第一个中性回声抵达时的累计数 $N_1$ 就无界。因而这条路避开了[预设有限路线清单的限制](SINGLE.zh.md)。它也不需要让首次回信恰好触发[旧判据的第二发](RACE.zh.md#gap)。若换成[只有有限状态的接收者](MEMORY.zh.md)，同样的信号中有些区别无法一直保留。
- 固定开带、力学、荷质比和三者的初值方向。对标准解，在观察者任何正截止以前都能选到这样的早期窗口。对满足同样初值的任意局部运动解，[LaunchTrains](LaunchTrains.lean) 的 `launch_trains` 对所有足够早的正截止成立。未检验反应延迟、反冲、损耗、偏轴误差和漏计。
- 单纯改单位或重写事件标签会保留每个读数。[CountLabels](CountLabels.lean) 的 `count_change` 允许任何双向保持可达关系的映射。特别地，若把额外方向一并算进可能的光路，而所有共同事件的可达关系都原样保留，本实验仍可能完全看不见那些方向。

### 一次判断为什么仍不能确定维数

[ParallelTrials](ParallelTrials.lean) 的 `even_trials` 把上述实验放进任意 $4+2n$ 维的[扩展解](RACE.zh.md#extra)。耦合仍是 $4$，宇宙项仍是零，源仍是纯辐射。三种初值的探针都存在。对这些共同初值的任意局部解，两次决定和直接往返的光路都保留。高维的全部路径都可参加最早到达的比较。

理由分成两步。额外方向上初始位置和速度都为零时，[运动方程](SharedProbes.lean)使轨迹留在共同部分，因而可由低维运动得到。[WiderLight](WiderLight.lean) 又检查这些光路在大空间里仍满足零测地线方程。[ImageTrains](ImageTrains.lean) 和 [ImageTiming](ImageTiming.lean) 将每步接收、第二段末和第三段末的决定一起带过去。能够辨认两种物理变化，仍不足以辨认空间还有没有这些方向。


[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
