# 接收者能记住多少，会改变它能辨认什么吗？

2026-12-15 · [两束光的实验](COUNT.zh.md) · [给定物理条件](RETURN.zh.md#fixed) · [原问](../README.zh.md#look)

接收者握有两路信号。带电回声记为红，中性回声记为蓝，同时回来可以单独识别。每一路的信号一回来便重新发往同一反射体。接收者只看收到的颜色，在两次收信之间没有额外输入。

[上次的判据](COUNT.zh.md#rule)要记住越来越大的数。会不会有一种更省事的读法，让一台只有固定有限个状态的机器对所有初速都能判对？

**在下面的局部要求下，没有这样的机器。** 对任何一台机器，都能固定一个中性体初速，在两种物理条件下取相同起发时刻和相同末次接收时刻。两串信号确实不同，读完它们的机器却处在同一状态。一个允许逐渐增长的计数程序通过了同一个要求。

<a id="local"></a>
## 要求它什么时候判对

把三者交会的时刻记为零。固有时只用于检验机器。任选一个正截止 $z$。在两种解中取同一个中性体初速，只要起发充分早，就要求以下两件事一起成立。

1. 某一次蓝回声**确实在 $z$ 之前回来**，并且在这一次接收时给出正确答案。
2. 取这个起点上任一段以蓝回声结束的接收记录，逐个符号检查它的每个前缀。那一拍以前都还没有答案，从那一拍起答案始终正确。连空记录、两次蓝之间的单独红回声也检查。红蓝同时回来算一拍蓝。

这就是 [LocalAnswer](LocalAnswer.lean) 的 `Responds`。起发窗口可依赖解、初速和截止。程序拿不到这三个量。若机器只作一次不可撤销的回答，可以把两个最终答案各记为一个不再离开的状态。上面的正面要求把首次作答放在蓝回声处。下文的反例只用到更弱的要求。即使允许在红回声处作答，只要承诺此后答案稳定，反例仍然适用。

原先只检查 [FiniteReceiver](FiniteReceiver.lean) 的 `Settles`。它要求在某个小区间 $(0,\delta)$ 内，任选正截止 $z<\delta$，起发充分早时，$(z,\delta)$ 里的每个蓝回声处都已答对，且只看没有平局的记录。这个要求有一处缺陷。取很窄的区间，可能根本没有蓝回声落入。下文给出区间内一定有蓝回声的失败见证。单凭这项旧检查通过，还不能保证及时作答。`Responds.settles` 利用回声的因果次序从新要求推出旧要求，`no_finite` 把下面的反例带到新要求。

所排除的是**同一台有限状态机对所有允许的反向初速都做到这一点**。专为一个初速设计的机器、可改变发信方案的机器、另有时间输入或能把记录留在外部的机器，都在结论范围以外。

<a id="program"></a>
## 先让用得起计数器的一方真的读一遍

[CountProgram](CountProgram.lean) 的 `recorder` 从计数零和表 `[0]` 开始。红回一次，加一。蓝回一次，抄下红的总数。同时回来时先加一再抄。`selected` 在已到的表里找第一次满足两段条件的长度。`answer` 在第三段收齐以前返回 `none`，以后返回升或降。[LiveChoice](LiveChoice.lean) 和 [LiveAnswer](LiveAnswer.lean) 检查每一个前缀，包括较短的候选为什么还不能被选中。

[ReadEvents](ReadEvents.lean) 把每次到达写成红、蓝、同时三种输入之一。比如两段各有一次、两次红且都在末尾平局，接收到的是「同时，红，同时」。[TiedPulses](TiedPulses.lean) 和 [FirstDecision](FirstDecision.lean) 从同一对往返序列推出这种记录，再核对每个前缀的判定。[EveryReceipt](EveryReceipt.lean) 证明每个前缀都可拆成若干完整的蓝拍，再加上若干单独的红。这些红不改变答案。

怎样核对该到的都已到齐？[PulseTotals](PulseTotals.lean) 的 `Covered` 要求第 $m$ 次红往返已完成（$m=0$ 指共同起点），在这次接收前（含当下）再多走一个红往返不可能。证明某段记录能在给定模型里实现时，可以用下一声到达较晚来推出这件事，见 `truncate`。检验记录时，哪怕此后再没有红回来，这一条件仍有意义。程序只读已经到场的符号。

[WorkingReceiver](WorkingReceiver.lean) 的 `actual` 证明给定拍数的真实接收可以在任意正截止前完成。用[段长的有限上界](CountRun.lean)，可对所有候选段长同时做到这一点。`works` 于是保证同一程序在两解中都满足新要求。每次运行只处理有限个自然数和有限列表。不同起点所需的位数没有统一上界。这里假定能分辨颜色和平局、立即重发和精确计数。研究者给出了读法，也为每个解和初速证明了足够早的起发窗口。程序没有学到读法，也不会自行确认起发够早。没有计入运算、存储和响应的耗时。

可以在导入 `ReadEvents` 后用下面的合成输入核对程序。它们只检验整数计算，未要求由这里的物理过程实际产生。表中首个零在起发时放入。

```lean
open Radar.Radiation.Signal.Memory
#guard selected [0, 128, 130] == none
#guard selected [0, 129, 131] == some 1
#guard answer [0, 129, 131] == none
#guard answer [0, 129, 131, 131] == some true
#guard answer [0, 129, 131, 132] == some false
#guard (recorder.both recorder.init).totals == [0, 1]
#guard recorder.result (listen recorder (fun j => [129,2,1][j]?.getD 0) (fun _ => true) 3) == some false
```

<a id="collision"></a>
## 怎样让不同的两段回声把机器送到同一状态

设读一次红的状态转换为 $A$。状态有限，从状态集到自身的函数也只有有限多个。因此存在 $u<v$ 使 $A^u=A^v$，这个相等对每一个可能的起始状态都成立。此后多读 $v-u$ 个红不会改变状态。

取整数 $L=32(v-u)$，把蓝的往返倍率固定为 $M=\exp L$。它对应的初速大小 $(M-1)/(M+1)$ 小于光速，但可能极接近光速。现在只要能让每个蓝回声之前，两解收到的红回声数分别为 $k_i$ 和 $k_i+2L$，且每个 $k_i\ge u$，机器就会在每一段末进入相同状态。见 [EchoMachine](EchoMachine.lean) 的 `periodic` 和 `blind`。

### 物理过程真的能给出这些数吗？

任取正整数段数 $N$。从最后一段往前排，记 $x_i=1/(M^i t)$ 为蓝回声处的时间倒数。先定一个足够大的整数 $m_N=b$，尤其令 $b\ge u+L$。再依次取
$$
 m_i=\lceil M m_{i+1}\rceil,\qquad
 x_0=m_0+1/2,\qquad t=1/x_0 .
$$
由 $x_{i+1}=x_i/M$ 和 $M\ge32$，每步的进位误差缩小后都有 $m_i\le x_i\le m_i+1/8$，$1\le i\le N$。所以
$$
 1/(b+1)<M^N t\le 1/b .
$$
一开始就能选定 $b$，然后只增加 $N$，把起点推到任意早。[LoopGrid](LoopGrid.lean) 和 [ScheduleTurns](ScheduleTurns.lean) 核对这两端的约束。

[三段的误差界](COUNT.zh.md#why)会随段数增长，需要补算一阶。对 $H_s(y)=1/y+s\log y$，利用[四阶展开](RACE.zh.md#derivation)可得，所有足够小的 $y>0$ 都有
$$
 |H_s(y)-H_s(F(y))-1|\le32(F(y)-y).
$$
求和以后，右边只剩总耗时乘 32。[TurnRemainder](TurnRemainder.lean)、[StepperDrift](StepperDrift.lean) 和 [ExactTurns](ExactTurns.lean) 把最后一次可能越过截止的回声也计入误差估计。若 $H_s(t)-H_s(w)$ 落在 $k+[1/4,3/4]$，那么在足够早的 $w$ 处，恰好已经收到 $k$ 个红，而且没有平局。

代入 $w=M^i t$。$H_s(t)-H_s(w)$ 减去整数 $m_0-m_i-siL$，余数落在 $[3/8,1/2]$ 内。以此得到累计数，再相减，第 $i+1$ 段里的红数就是
$$
 m_i-m_{i+1}-sL .
$$
在 $s=1$ 一边它至少是 $u$，在 $s=-1$ 一边多出 $2L$。这里构造的是具有这种差的一对特定序列。任意给一串数，未必能实现。

[CountSequence](CountSequence.lean) 求出确切计数。[LightWindow](LightWindow.lean) 和 [EndlessBlocks](EndlessBlocks.lean) 用同一个早期区间支持任意长的有限前缀。两边每次都沿[一对实际光路](BlockTrace.lean)立即重发，期间没有同时到达。[TwinRecords](TwinRecords.lean) 还核对两边的起发和末次接收固有时相同。

现在令 $1/b$ 小于两个候选区间的上端，并让余项与直达光路的保证都生效。取固定正截止 $z=1/(b+1)$。两解中，机器都在越过这个截止后仍能读到同一状态，起发可以比两边要求的窗口都早。它无法从同一状态给出两个相反的答案。这里连首次判断落在红还是蓝上都不需要指定。见 [StateCollision](StateCollision.lean) 的 `ambiguity` 与 [FiniteReceiver](FiniteReceiver.lean) 的 `no_receiver`。

这个差别发生在同一对时空和同一套反馈操作里。哪些信号先到，和接收者在后来还留得住哪些区别，可以分开检验。


[核验入口](../README.zh.md#check) · [声明检查](AuditExamples.lean)

*Initial contributors / 初版贡献者 · Ren & AI collaborators*
