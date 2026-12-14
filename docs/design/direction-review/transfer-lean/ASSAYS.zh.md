# 解释得通的时候，还改得回来吗？

[原问](../ALIGNMENT-2026-12-14.zh.md#question) · [怎样解释选择记录](CHOICE.zh.md) · [核验和例子](#check)

同一段经历，开着原来的通路，怎样分流都给出相同的完整读数。把通路反置，有的分流仍追随原手段，有的跟着作用的方向走，还有一些两种解释都不通。**何时第一次有一种解释说得通，刚好也是来不及恢复平衡的时候？**

Lean 给出了这组变化律下的充要条件。只改取证强度，解释就能比失去纠正机会早出现，或晚出现。要拿后来的实际用途解释，还要查原先落选的一侧能不能沿另一条路做成同一件事。

<a id="law"></a>
## 先抽掉往返、手段和目标

设状态是整数 n，操作类型任取。每个操作有确定的更新律，选定任意一个可以反复用的操作集合。从 n 到 z，至多 k 步，何时能只查起点？

[答案对一切起点、终点、期限、操作子集都准确，当且仅当满足两条局部律](Reinforcement.lean#L129)。

1. 每次改变至多一格。
2. 同一操作连做两次，两次增量相同。

此时恰需距离不超过 k，且若要往上或往下走，在起点就有一步能往那个方向走。任意曲折都绕不过[第一步的限制](Reinforcement.lean#L31)。反过来，[重复那一步](Reinforcement.lean#L58)便能走到。只要这个判据对每个单操作集合的一步、两步都正确，[两条局部律就都成立](Reinforcement.lean#L98)。因此两个操作集合给出的可达终点有单向差别，任意相同的正步数预算下，[相邻的一格就能作证](Reinforcement.lean#L140)。若操作只能用一次，每次加一也不能保证从 0 到 2。

<a id="formed"></a>
## 这个差值从哪里来

沿用④的[实际往返](../formation-of-concern/ReturnPath.lean#L69)。两处不同。到出口的一侧为当轮多供给 w，记两侧新增供给之差为 e。经[相消与返回写入](../formation-of-concern/FirstReturn.lean#L61)，若原有痕迹差 n 加 e 为正，只有第一侧及时返回才加一。为负时只有第二侧及时返回才减一。平局不写。迟到仍能影响本轮交付，写入须在标记到期前。已写入的痕迹不自行消退。这里采用这一版写入律，[占用也会干预写入的版本](../formation-of-concern/Admission.lean#L75)另论。

[逐轮推出更新](FlightCount.lean#L29)，再[验证两条局部律](FlightCount.lean#L82)。所以同一组固定路线，无须输入中途的赢家，就能[从往返重算总差](FlightCount.lean#L57)。任意许可路线子集的[可达判据](FlightCount.lean#L110)还给出一条对一切守恒分流都到达同一末记录的路。算的是末差能否形成，不指定完整末记录。

从空白到 n 至少要 |n| 轮。正差恰需有第一侧单独送达且及时返回的机会，负差同理。[有路就能达到下界](FlightCount.lean#L153)。从此处起，两种相反的单独往返都可用，强度均取正整数。再由[任意起点的可达范围](FlightCount.lean#L166)得到

- |n| 小于 w 时，往两个方向都能走。达到 w 后，就只剩维持或继续往领先方向走。
- 给 d 轮调节，恰在 [|n| 小于 min(w, d+1)](Reopening.lean#L25) 时能把差调回 0。恢复只指两侧痕迹一样多，原有痕迹都还在。形成时的强度可以不同。

<a id="calibration"></a>
## 两条边界何时重合

把每一份旧痕迹[守恒地分在门外和门内](../formation-of-concern/SplitChannels.lean#L12)。每种分流是一条事先固定的规则，可以随历史变化。[原门打开时训练全程相同](../formation-of-concern/UseTransfer.lean#L123)。训练之后暂存这份记忆，把可交付的输入都试过，含正反摆放与通路反置。两边背景一样。严格反应才按[双方确实在场、一方确认入选、另一方明确排除](../formation-of-concern/Control.lean#L58)记一行。平局不记排除。

一种读法始终按原手段命名。另一种在通路反置时对调名字。给定强度 v，门外差 a，记 b = 2a − n。[每种读法各自能否用一个固定次序解释全部记录](FlightUse.lean#L84)，有如下判据。

| 痕迹差 | 按原手段 | 随作用反向 |
|---|---|---|
| n ≥ v | b ≥ v | b ≤ −v |
| n ≤ −v | b ≤ −v | b ≥ v |
| −v < n < v | 不通 | 不通 |

[有背景偏置的判据](GateReading.lean#L92)只需查可达的两个端点。保持同一背景交换摆放，两个门的偏置可以不同。

**至少一种守恒分流能支持其中一种读法**，恰在 [|n| ≥ v](Reopening.lean#L40)。对所有从空白可形成的记录，这件事与来不及恢复等价，[当且仅当 v = min(w, d+1)](Reopening.lean#L109)。强度偏小，就有[解释出现了还来得及](Reopening.lean#L79)的记录。偏大，就有[什么解释都没出现却已经晚了](Reopening.lean#L92)的记录。若换成每一种分流都有一种读法说得通，恰须 [v = 1 且 n 为奇数](Reopening.lean#L129)。实际采用哪种分流仍待查。

<a id="actual"></a>
## 换成真实可做的事

问[后果能否解释](DIAGRAMS.zh.md)这份取舍，即允许目标有多种实现，但整份记录使用同一组目标。严格二选记录还得满足一条。[胜方至少能做一件对方做不到的事](EffectReading.lean#L43)。

现在给每一侧一组可重复的往返路线。它能做成的事，是[从眼下这份记忆实际出发，在相同的正轮数内能形成哪些差值](FlightEnds.lean#L24)。路线组固定，每轮之后用途重算。这里使用的网络、出口、返回时限和强度都可以另选，两处起点与所读痕迹相同。

[作用也由路径生成后的充要定理](FlightEnds.lean#L110)给出，比上面的数值相等还多一项。对两侧各自，都须它有可让本侧从出口及时返回的路线，而对手的任何路线都不能让这一侧及时返回。对手能让两侧一起及时返回也足以破坏独有性。

必要性用到了**任意长的制备**。在两个方向各自形成[不小于调节和使用两种强度的差值](EffectReading.lean#L72)。这时连使用路线也无法缩小差值，独有的能力只能来自继续增大领先的方向。反过来，这项区别在[每一份非零差值上都能用](FlightEnds.lean#L70)。看一个处境，或把训练截短，不能照搬这个必要性。

[只改回程](DelayEffect.lean#L60)就能检验这个推导。差值为正，已达到调节和取证强度，使用和调节共用条件。把第一侧的路线也给第二侧。保留去程、回程网络和另一条路线，只换实际走的归途。当前所有门上的反应都一样。若第二侧也能让第一侧及时返回，两种标签纵有一种说得通，也无法用这批后果解释。若改到迟返，第一侧才有独到的作用。[其他按计数解释的假说](../formation-of-concern/SplitChannels.lean#L66)仍在。

<a id="minimum"></a>
## 存住同一份记忆，最少还要查几次

已从训练得到 n，分流未知。一次检查选一对往返和一个门，允许看两种摆放下的左胜、平局、右胜。两条旧路线可自由配成共同送达。目标是判准**实际分流**支持哪种标签解释，容许两种都不通。

| 条件 | 最少次数 | 试法 |
|---|---:|---|
| −v < n < v | 0 | 两种都不通 |
| 其余情形中 v = 1，或 v = 2 且 n 偶 | 1 | 共同送达，反置 |
| 剩余全部 | 2 | 第一侧和第二侧分别单独送达，各反置一次 |

[最少次数](ProbeCount.lean#L88)针对全部守恒分流。两次那一格，[任选一对往返和任一门都存在同答而结论不同的两种分流](AssaySize.lean#L147)。若能读出[有符号的精确差值](AssaySize.lean#L120)，一次反置已够。继续训练时，即使领先不再缩小，[只有强度 2 且新增领先侧及时返回为奇数次](DelayEffect.lean#L75)才会改变最少次数。这里训练和检查用同一强度。

[可运行判读](ReadAssay.lean#L137)只需正放的符号。它不读取隐藏分流。[输入检查](ReadAssay.lean#L75)恰好检验强度为正且存在某个整数门外差产生这串读数，不担保那份具体记忆有这么多痕迹。它也不替代对真实用途的检查。结论允许外部安排取证和冻结状态。撤去冻结后，[一次写入会决定能不能再查](MOVING.zh.md#same)。[谁能在现场发起试验](../formation-of-concern/SESSION-PLAN.zh.md#first)仍待追问。

<a id="check"></a>
## 复现

从仓库根运行 `docs/design/direction-review/transfer-lean/check.sh --assays`。把下段存作 `CheckFlights.lean` 并在命令末尾加上该文件路径，还能读到三组输出。演算给出往返和相应的末记录，门外最多分两单位第一侧的痕迹。第三次仍及时、第三次绕行到期、换成连续三次第二侧，分别得到两种都不通、只按手段、只随作用。

```lean
import ReadAssay

open Concern.Reaction.OldUse FlightCount ReadAssay ProbeCount DelayEffect

def edge (_ _ : Nat) := True
def r : Round edge 0 1 :=
  ⟨hop (v := 2) trivial, hop (v := 3) trivial⟩
def s : Round edge 0 1 :=
  ⟨hop (v := 3) trivial, hop (v := 2) trivial⟩
def slow : Round edge 0 1 :=
  rerun r (.step (.step (.stay _) (y := 2) (z := 3) trivial) trivial)
def gap := total (x := 0) (y := 1) (edge := edge) 2 2 2

example : FirstOnly 2 2 r := by decide
example : SecondOnly 2 2 s := by decide
#guard gap [r,r] == 2
#guard gap [r,r,r] == 3
#guard gap [r,r,slow] == 2
#guard gap [s,s,s] == -3
#guard (plan 2 (gap [r,r,r]) r s).length == 2
#guard (plan 2 (gap [r,r,slow]) r s).length == 1
def demo (rs : List (Round edge 0 1)) (h : Memory Nat) :=
  let n := gap rs
  let xs := (plan 2 n r s).map (observe (AssaySize.divert 0 1 2) 2 2 h)
  (n,xs,report 2 n xs)
#eval demo [r,r,r] (List.replicate 3 ((),0))
#eval demo [r,r,slow] (List.replicate 2 ((),0))
#eval demo [s,s,s] (List.replicate 3 ((),1))
#check ReadAssay.run
#check FlightEnds.calibration
#check Reinforcement.universal
```
