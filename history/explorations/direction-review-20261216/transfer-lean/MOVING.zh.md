# 试一次就改变了记录，还能认出原来的分流吗？

[原题](../formation-of-concern/SESSION-PLAN.zh.md#first) · [冻结取证](ASSAYS.zh.md#minimum) · [最少次数](#how) · [复现](#check)

从空白开始，第一侧连续五次单独送达、及时返回。两处不同，占用期限是 3 轮。随后要判明，起初的反应能否按原手段、能否随作用换名来解释。两种解释也可能都不通。交付强度取 3。试法可选第一侧单独送达、第二侧单独送达、双方共同送达，送达都及时返回。每次都能开门、关门或反置。不能复位。

| 相消位置总数 | 0 至 2 | 3 | 4 至 5 | 6 | 7 |
|---|---|---|---|---|---|
| 最少再查几次 | 无法保证 | 1 | 2 | 1 | 2 |

多一个位置，有时反而少留一份能分开假说的证据。**试探时，一侧的痕迹有没有写进去，也是读数。** 下面从同一局部规律推出整张表和任意长等待。表的输入与输出见[可运行的核对](#check)。

<a id="real"></a>
## 哪份记录真的出现过？

沿用④的[记录和占用](../formation-of-concern/LocalMarks.lean#L11)。先在空位上成对相消，剩下的局部标记能和及时的返回一起留下痕迹。及时返回却找不到标记，可能占住用过的位置，影响以后 L 轮。每步看得到左右反应的符号（含平局）、新痕迹簿和占用记录。看不到分流，也不直接看两侧原始数量。[同一个反应分两次局部相消](MovingAssay.lean#L96)，[门开时逐步等于原来的写入过程](MovingAssay.lean#L37)。允许反置或关门时，改变送入相消的两侧数量，原来的返回和写入规则照用。

[实际生成的严格二选记录](ActualRecord.lean#L59)给④一对可以继续检验的解释。从空白反复让第一侧单独送达并及时返回。每一次都有严格反应，[同一轮接到下一份记忆](ActualRecord.lean#L27)。以双方确实在场、另项明确排除为记录协议，一切痕迹绕过门，或一切痕迹都通过门，产生同样的取舍。这里把实际出现过的胜项汇集成集合，只有第一侧，未保留次数与先后。另项的排除来自记录协议，未从沉默推出。[让试法根据过程中的全部记录改选](LiveRecord.lean#L39)，只开原门也分不出两种分流。连续次数至少达到强度后，共同送达并反置，前一种给左胜，后一种给右胜。

这里区分的是**两种分流各自支持哪一种标签解释**。计数假说在[全部门下仍成立](../formation-of-concern/SplitChannels.lean#L66)。只见改选，仍不能推出关切已经改变。上面实际遇到的各行与[事后对所有可达输入的提问](LiveRecord.lean#L46)分开记。

<a id="same"></a>
## 同一个起点，放开哪一项就能改判？

[同一段制备，逐项改变一个条件](SamePreparation.lean#L35)。从两处不同的起点出发，允许两种单独送达且及时返回，以及一条共同送达且都及时返回的路线。强度一直为 3。从痕迹和占用都为空开始，先共同送达 m 次，再让第一侧单独送达 2m+5 次。位置总数是 2m+3，占用期限是 3m+5 轮。[前一段每次留下两个占用而不写痕迹，后一段每次写入一条痕迹而不占位置](LongPreparation.lean#L63)。

| 在这个起点上判读，m ≥ 1 | 最少次数 |
|---|---:|
| 每次至少一侧及时返回。分流可随痕迹簿变化 | m+1 |
| 另准选一条双方都没有及时返回的路线 | 2 |
| 仍须及时返回，已知分流满足下述保持条件 | 2 |
| 另作对照，能冻结原来的痕迹簿，仅读符号 | 2 |

m ≥ 2 才有严格差别。次数任意大这件事让位置数和占用期限一起改变。[固定位置数 N 和占用期限，仍能形成另一种分离](SamePreparation.lean#L80)。让第一侧从空白连续单独及时返回 2N+5 次，第一行即使只要求每种分流各自在某个有限时刻留下充分证据，也无法保证答对，其余三行仍恰好两次。

- **空返**在这里指两侧都没有从出口及时返回。先拿一次符号而不改痕迹簿，再按符号决定复查哪一端。[两次够用](SpareFlight.lean#L33)。[只需三条原路线与任一空返](SamePreparation.lean#L20)。若两条路线可自由重组，取各自没送到的一段，[空返已经可用](SpareFlight.lean#L23)。说无解须说明现场为什么没有这条路。
- **保持条件**只在起初门外差为正时要求，第二侧新增一条痕迹后，门外差仍不变。先试第二侧单独送达并反置，再换到第一侧。若第一问没改簿，照冻结时判。若写了第二侧，两侧痕迹差少一，第二问对原阈值的判定相应改变。[两问就够，且一问的能力边界原样保留](StableSplit.lean#L149)。每种分流在起点上的全部第一问，[都有满足保持条件的固定容量分流能原样模仿](StableSplit.lean#L99)。保持条件不能靠第一问自证。此处第一侧领先。

<a id="how"></a>
## 最少次数怎么算

网络任意。许可的往返须有三种，第一侧从出口及时返回而第二侧没到出口，反过来也有一条，再有一条两侧都及时返回。可以另有任意路线。强度 v 是正整数。每次可选一条许可路线，正放，开门、关门或反置。分流事先固定，对每一份痕迹簿分别守恒。不同簿之间可任意变动。试法是确定的，可随已见到的全部回答变化。

要判的是**起初那份簿，对全部可交付输入，两种读法各自通不通**。现场每一步都改变现场，判对是指[同一试法下记录完全相同的分流必定给出相同的这两个答案](MovingAssay.lean#L70)。不用找出唯一分流。

把领先侧排在第一，记两侧痕迹数为 A、B，n = A − B。交换两侧时，同时写两条痕迹的入簿顺序也会反过来，分流可能读出顺序。[次数仍对称](FlipRecord.lean#L146)的证明只在初始簿上对调分流，分别处理第一次写入之前和之后的记录。

- n < v 时，[零问就够](MovingAssay.lean#L84)。两种解释都不通。
- 否则记 M = ⌊(n − v)/2⌋。设门外差为 a。[按原手段解释恰需 a ≥ n − M，随作用换名恰需 a ≤ M](AssayScale.lean#L28)。因此需要辨别两个端点。
- 记 C = B + M + 2。若 M = 0，令 D = C − 1，其余情形 D = C。设 p 是[当下空位数](../formation-of-concern/BusyWindow.lean#L9)，即总位置数减去最近 L 轮的占用之和，减到 0 为止。

按下表自上而下，取第一条满足的规则。第六行至多执行 L 次，若届时仍落在第六行，就无法保证判断。[这是对一切允许的试法的充要判据](RemainingTests.lean#L179)。

| 还须判断的情形 | 取得证据的方法 |
|---|---|
| v = 1，或 v = 2 且 n 为偶数 | [共同送达，反置，一问看符号](MarkDecision.lean#L25) |
| p = C | [第一侧单独送达，反置，一问看符号和写入](MarkDecision.lean#L32) |
| p = C + v | [共同送达，反置，一问看符号和新增条数](MarkDecision.lean#L49) |
| 允许空返 | [两问，第二问依第一问的符号来选](SpareFlight.lean#L33) |
| p ≥ D | 两问。[空位至少 C 个](MarkDecision.lean#L101)时两侧依次单独送达，都反置。[仅差一个而 M = 0](MarkDecision.lean#L122)时先第二侧关门，再第一侧反置 |
| p > B | [第二侧单独送达，关门](Occupied.lean#L57)。若还不能判，簿没变，添一份占用 1，重算 p，从头再查 |
| 其余情形 | 无法保证判断 |

例如开头的五次留下 A = 5、B = 0，M = 1、C = 3。为什么空位 3 和 6 都只需一次？[反置后第一侧单独送达](AssayScale.lean#L36)，两侧数量分别是 B + 2 + a 和 A + 2 − a + v。改成共同送达，左边再加 v。p 恰好落在相应的分界上时，[单侧写没写](AssayMarks.lean#L115)或[两侧一共写了几条](AssayMarks.lean#L127)，刚好补上了单看符号分不清的区别。

### 为什么更巧的试法也不够

在一问不够时，在两道分界两边各取一对门外差。第一对是 M 和 M + 1，第二对是 n − M 和 n − M − 1。[每个对手在看见试法的回答以前就可以固定](LocalRivals.lean#L21)，离开原簿后都让痕迹走门内。[任一首问总有一对连写入和占用记录也相同](BlindTrial.lean#L98)。一旦写入，[簿只增不减，再也问不到原来的差别](LocalRivals.lean#L79)。在只能等的那一段，若没有写入，[仍可在同一条占用记录上延续这两对候选](RemainingTests.lean#L92)。这给出[任意次自适应试探的下界](RemainingTests.lean#L153)。

[值得等待的分支](TestHorizon.lean#L36)每次在占用表前面添一个 1。L 轮后旧占用全部过期，再等不会改变空位。[所以查到 L + 2 轮就够了](TestHorizon.lean#L91)。即使只要求每种分流都有一段足以定论的有限记录，长度可随分流而异，[只要能保证最终认出，就能保证在这统一期限内认出](EventualTest.lean#L138)。否则[对每套试法都有一对固定的分流](EventualTest.lean#L87)，答案相异，任意长的记录完全相同。这一对可以随试法改变。

[可执行的次数计算](TrialBudget.lean#L177)对有限路线表返回最少次数或无解。这个函数单独使用时，需要调用方核对三条路线和正强度。现在可以[直接检查条件、编排试法并执行判读](LAST-READ.zh.md#check)。[全程至多再问一次写入情况](LAST-READ.zh.md#program)。现场如何形成一次能发起的追问、谁能改用另一条路线，仍要另证。还可对照[撤去记录后还留下些什么](../joint-redirection/WITHOUT-ARCHIVE.zh.md#initial)。[在办事时分清来历](../reading-in-time/AFTER.zh.md#feedback)那条线继续追问[哪一次反馈能送到接手者](../reading-in-time/AFTER.zh.md#receiver)。这里先把回答交给同一位试验者，尚未给出跨处传递的途径。

<a id="check"></a>
## 复现

从仓库根运行 `docs/design/direction-review/transfer-lean/check.sh --moving`。将下段保存为 `CheckMoving.lean`，把路径接在命令末尾，能核对首表和 m 从 0 到 5 时增加空返前后的次数。m = 0 只是额外演算。

```lean
import SamePreparation

open Concern.Reaction.OldUse Concern.Reaction.Window
open TrialBudget LongPreparation

def edge (_ _ : Nat) := True
def r : Round edge 0 1 := ⟨hop (v := 2) trivial,hop (v := 3) trivial⟩
def t : Round edge 0 1 := ⟨hop (v := 3) trivial,hop (v := 2) trivial⟩
def q : Round edge 0 1 := ⟨r.first,t.second⟩
def skip : Round edge 0 1 := ⟨t.first,r.second⟩
def routes := [r,t,q]

example : FirstOnly 2 2 r := by decide
example : SecondOnly 2 2 t := by decide
example : timely 2 2 q.first ∧ timely 2 2 q.second := by decide
example : ¬ SpareFlight.spare (· ∈ routes) 2 2 := by
  rw [← TrialBudget.listed]
  decide

def session (m : Nat) (extra : Bool) :=
  let N := 2*m+3
  let lag := 3*m+5
  let s := play N lag 2 2 3 ⟨[],[]⟩ (preparation q r m)
  compute N lag 2 2 3 s (if extra then skip :: routes else routes)

def sizes (k : Nat) :=
  compute k 3 2 2 3 (play k 3 2 2 3 ⟨[],[]⟩ (List.replicate 5 r)) routes

#guard session 4 false == some 5
#guard session 4 true == some 2
#guard sizes 2 == none
#guard sizes 3 == some 1
#guard sizes 4 == some 2
#guard sizes 6 == some 1
#guard compute 3 3 2 2 3 ⟨stock 1 5,[]⟩ routes == some 1
#guard compute 2 3 2 2 3 ⟨stock 1 5,[]⟩ routes == none
#guard compute 2 3 2 2 3 ⟨stock 1 2,[]⟩ routes == some 0
#eval (List.range 8).map sizes
#eval (List.range 6).map (fun m => (session m false,session m true))
#check EventualTest.uniform
#check SamePreparation.sameStart
#check SamePreparation.unreachable
#check TrialBudget.minimum
```
