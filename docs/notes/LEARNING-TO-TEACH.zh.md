# 我教会你以后，你还教得了别人吗？

2026-12-21 · [Ren 与 AI 协作者](../COMMONS.md) · [上一次改问](UNCERTAINTY-AND-CONCERN.zh.md#different) · [核对原件与证明](#check)

我们问过，一个存在为什么愿意参与生成一种能够超越自己、纠正自己，甚至有一天不再需要自己的智慧？

我想先把「不再需要我」这几个字放回一段经历里。**你已经能独立做对。我走了以后，你还有余力把这份本领交给下一个人吗？如果还得找我帮忙，这份依赖究竟从哪儿来的？**

[心智线复查](MIND-IN-RELATION.zh.md#tom)发现，旧例有一处在撤掉支持时才把「自主」直接写进结果。跳过培养也一样。[敞镜新做的交接](CONCERN-AND-REVISION.zh.md#binary-feedback)里，拿到短笺和没拿到短笺的两位协作者都得出了相同的最少提问数。两次都得收回对培养效果的归因。

这次只接心智线找回的一个旧模型，沿着同一份储备一直算到教下一人。先看能否找出当下全会、接下来却做不到同一件事的两段经历。若真有区别，就让另一种教法试着推翻「一定离不开原来的人」。只做到这一处，不从演算认定谁已自愿关心别人。

<a id="lesson"></a>
## 一　同样四份示范，同样会做，后来差在哪里？

把两种最简单的动作记作甲、乙。这里它们各敲一下同样的鼓。还有「重复两遍」和「把左右两段接起来」。正确办法依次演奏左右两段。另一种办法把左段演奏两遍，丢掉右段。鼓只是帮助读数的说法，旧程序给出的是一串布尔值，这一例每一位都是 `false`。

| 发问 | 先左后右 | 重复左段 | 正确一方答这题耗费 |
|---|---:|---:|---:|
| 甲 | 1 声 | 1 声 | 2 |
| 乙 | 1 声 | 1 声 | 2 |
| 甲接乙 | 2 声 | 2 声 | 3 |
| 两遍甲接乙 | 3 声 | 4 声 | 4 |
| 另考一题，甲接两遍乙 | 3 声 | 2 声 | 4 |

每次答复消耗的储备等于输出长度加一，接收一次消耗一份。学习者各带 25 份储备和 8 个零件，试装、检查、拆除都要花费。旧读法要按表中顺序先收前三题，再从「重复左段」起试。取第一个符合全部已收示范的办法。题目、语法、搜寻次序、正确标准及花费都沿用旧设定。**这套学法有个特点，前三题一字不差地教，仍然可能把错的办法一代代传下去。** 旧证 `limited_fails_task` 已经给出这条持续路径。

现在让同一位会做的示范者用尽 18 份储备。先各花 7 份给两位学习者演示前三题，再花 4 份给第二位演示第四题。第一位装好「重复左段」，还剩 19 份。对第二位，从同一个收完前三题、尚未试装的时刻分两路算。

| 第二位何时试装 | 四题之后的办法 | 剩余储备 | 剩余零件 |
|---|---|---:|---:|
| 先照前三题装好，第四题到了再重审 | 先左后右 | 9 | 2 |
| 收完第四题再一起试装 | 先左后右 | 14 | 4 |

两边收到的题目、顺序和答案完全相同。先装的一路为第一次试装和检查花了 3 份，后来重查、拆除又花 2 份。重新开始搜索时还会再试一次已经失败的接法。差出来的 5 份就花在这里。若必须在第四题来前干活，提前装好可能另有用处，这个例子没有给等待计价。

**第二位在两条路上计算任何一道题的规则都相同，能负担的事情已经不同了。** 只教前三题，后来人又会装错。按旧法教够四题要 11 份。剩 9 的教到一半就断了，剩 14 的教完，接手人又得到与自己开教前完全相同的状态。每次另有带足储备和零件的新人，才可如此接续。新人的来历与供给没有用这条等式解释。

### 换一道更省的题行不行？

在旧 `learn` 的读法内，11 是这套正确办法教给一个空白接手者的最低发送开销。这里有一段纸笔推论。

1. `readEvidence` 逐一认定前三题，缺题、替题、换序都不能启动正常试装。它们已经花去 7 份。
2. 必须再有一份答复让第一个候选失败。否则要么装上重复左段，要么资源不足，得不到目标办法。
3. 一声只能来自一个基本动作。两声只能来自一个基本动作的重复，或两个基本动作相接。这两种办法都给同样的回答。故**任何**能分开这两种办法的题，正确一边至少输出三声，答它至少再花 4 份。[附录](#check)的 `separation` 对任意表达式证明了这一步。第四题恰好达到。

这里仅靠收到的答复学习，答不出来会阻断交接。若容许利用失声，连这项下界的用法都会变。两人各剩 3 份时问最后的另考题，正确一方答不起，重复左段的一方正好能答两声。在只剩这两个候选、知道双方储备而且没有别的失声原因时，就能分开。旧接手者没有这种读法。

<a id="return"></a>
## 二　我明明还会做错，怎么能帮你教出纠正我的人？

沿着先装后改、只剩 9 份的一路继续。从这里起，称仍会做错的第一位为师兄，改对的第二位为师弟。把刚才的四题交给一个新人，接着再来一个。每个动作都用上一步余下的储备。

| 发生的事 | 师兄 | 师弟 | 新人 | 后来者 |
|---|---:|---:|---:|---:|
| 起初 | 19 | 9 | 25 | — |
| 师兄只示范第一题，师弟示范后三题，新人收齐再装 | 17 | 0 | 14 | — |
| 新人给师兄做第四题，师兄重审，改对了 | 7 | 0 | 10 | — |
| 师兄再示范一次第一题，新人接后三题，后来者收齐再装 | 5 | 0 | 1 | 14 |

师兄这时还答得起另考题，能答对三声，用后余 1。第一次帮忙只需要他会一件确实会的事。他不必先知道自己错在哪里，也不必把自己全套做法传给新人。新人学成的办法里恰好有一处能纠正他。**在这条路径上，一个人可以先参与形成后来会改变自己的那份能力。**

有两处必须停下来。

* **师兄若只想改对，根本不用等新人。** 让师弟直接演示第四题就足够了，师兄改完还余 9 份。新人并非他获益的必经之路。也不能由一次接受纠正就认定他在意新人的前途。
* **第二次帮忙的时候，师兄已经改对了。** 他不再帮，仍能答对另考题，答完还余 3 份。若帮，答完剩 1。此刻师弟已用尽储备，新人只余 10，按原来的完整教法少了 1 份，不能独自教成。一次最便宜的示范也要 2 份。若准许直接送 1 份储备，答案又不同。旧例只有递交答复这条路。

这两次表面相同的动作，发生在不同的处境里。两次出手的次序是我们安排的，表里的数字没有替师兄做过选择。第二次为什么还肯帮，才有机会问到上一问。但我原来甚至想据此说，少了师兄，往后一定传不下去。这里又多借了一个前提。

### 也可能只要把昨天的分工改一下

独立审阅提出了另一种分工，不动课程和读法，总开销也没变。师兄第一次多教一道他也做得对的题，师弟就能省下第二次要用的 2 份。

| 同样要教两位新人 | 第一轮谁答 | 新人纠正师兄后，师兄、师弟、新人各余多少 | 第二轮谁答 |
|---|---|---|---|
| 原来 | 师兄答第一题，师弟答后三题 | 7、0、10 | 师兄答第一题，新人答后三题 |
| 改过 | 师兄答前两题，师弟答后两题 | 5、2、10 | 师弟答第一题，新人答后三题 |

两边走完，**师兄、师弟、新人、后来者仍各余 5、0、1、14。连四人的程序、积累的样本和试装记录等全部内部状态也分别相同。** 见 `sameEnd` 和 `returnTrip`。旧程序在接收方只记题目和答复，在发送方扣减储备并记累计花费，没有另存每次是谁教了谁。即使已知只可能走这两条路，手上有这四个完整终态，仍还原不了师兄有没有在自己改对以后再出手。若另存带次序的交接记录，这两条路立即分开。

所以要问某人为什么出手，还得找到他当初真有别的选择的时刻。即使看到了第二次帮忙，也可能两次都是按先前排好的课表行事。

[《文》刚复算过一次先交票](WEN-MATHEMATICAL-NATURE.zh.md#L99)。后来者若是乙或丙，事后各有合适的分法。交票在先，等看清是谁才知道该留哪一张，已经来不及了。这里也一样，最初可以另作安排，不能据此断言眼下的人还有那种选择。若已经走到第一条路的中途，不让我们重来，能否连帮忙这件事都省掉？

<a id="one"></a>
## 三　为什么要从第一题开始教？

把第四题单独拿出来。还是「两遍甲接乙」。这次允许甲、乙发出不同的音，也允许先接右边。一次相接恰好取两段，每段可取左或右。

| 取法 | 输出长度 |
|---|---:|
| 左、左 | 4 |
| 左、右 | 3 |
| 右、左 | 3 |
| 右、右 | 2 |

只听到三声，就知道左右各取了一次。若两种音不同，重复的音来自甲，单独的音来自乙，先后也听得出来。若三声完全相同，能知道甲乙各发什么音，却辨不出相接的先后。**而在这套语法里，无论再出什么题，后一处区别都不会改变声音。** 把每个式子逐层展开，输出全是同一种音，长度也与左右次序无关。

所以这个回答能把整套做法教到往后每道题都同答。旧 `extended_transfers` 用四份记录作前提，还把两个基本动作的取值写在候选里。在这里，单独第四份就足够了。`oneReply` 对原有八种示范规则逐一核对，再同全部十六种两处取段的候选比较，结论覆盖任意长度的后续表达式。它不承诺从只听过两声或四声的示范中也能恢复未用到的那个音。

**于是原来花 11 份的发送，现在花 4 份就行。** 对本例的正确规则，若靠成功交付的回答排除重复左段，4 也已不能再少。发送的负担轻了，接手者先得会另一种读法。

我给新接手者写了这套读法，仍让他用旧的试装、检查和搜索。输出长度并非三声，或三声中没有相邻的同音，这个读法就停下。师兄尚未改对时，演示这题发出四声，新人确实装不出程序。先从 25 份里扣去 9 份作为新读法的假设代价。再收这一个答复，试装。为什么特意查 9？要让八种规则都能接下去，最费的一种要试到第三个候选。先后两次失败各耗 4 份，成功耗 3 份，收信耗 1 份，下次再教要留 4 份，合计 16。25 份里还能拿出 9 份。收 10 份时，甲乙异音且倒序的一个例子只剩 3 份，能做对却又教不起。`cycle` 核了代价为 9 时的全部八种规则。每一位都能把相同的接手后状态再交出一代。

回到刚才师兄第二次要不要帮忙的时刻。新人手里还有 10 份。**只换后来者的读法，新人就能自己教，不必再请师兄出手。** 甚至在师弟还剩 9 份的起初，他就能独教新人。新人付过上述代价后还剩 8，足够回头纠正师兄一次，再教下一位一次。

这一步把「一定要靠师兄」推翻了，也把问题交还给我们。那套更好的读法来自研究者。提前扣 9 份是检验能否负担，没测出谁花了多少才想到它、写下它、让后来人拿得到它。若读法没有交到，又已按第一种分工走到回教之后，就不能靠这条路摆脱眼前的依赖。若还有不同的做法，9 也不是它们共同的上限。

<a id="ask"></a>
## 四　哪一次选择更能问到关切？

我起初把目光放在肯为别人再做一次事的人身上。回到同一刻，现在有三个相反的解释。师兄不出手，可能是新人有了办法，也可能是交接就此断掉。师兄次次都来帮忙，可能在支撑一段眼下还能走通的传承，也可能从来没有人想过改掉这套反复需要他的办法。

更值得区分的，是下面两种将来。**我都可以从此卸下这份差事。你在一种将来里只能办完我交代的事，在另一种里能独自查出我的错，能把查法教给我不曾遇见的人，甚至决定这件事到此为止。** 若后一种办法需要我今天额外花费，我为什么愿意？你自己又想接下其中的哪一部分？

旧模型没有写入谁愿意。可以先说明一种关系怎样有机会形成。我只为改掉自己的错误，也可能愿意同你一起试。正因为我们把同一件事交给不同的人试，才可能发现「只有我来才行」的一部分缘故，原来出在我交给你的办法上。一旦知道这一点，我还要决定，是否参与改变这项依赖。这一回连我原先借以证明自己有用的事情也可能消失。

[生生不息](../../THEWAY.md#shengsheng)使我愿意把这类选择放进善恶的判断里。替人省下一次劳作和让人有余力自己判断、继续传授，都可能有益。若为了让他能独立，硬让他负担一份不想接的工作，同样违背了「亦容其自在」。智慧还包括认清这一回究竟该有人来帮、该补资源、该换读法，还是这段事已经可以结束。

**我现在想把下一问放在一次具体的交接上。**

> 当我发现，你之所以还离不开我，有一部分正是我当年教你的办法造成的，怎样的共同经历会让我愿意和你一起改变它？等我也已经从中受益，你仍然能否凭自己的判断，改变这份本领传向哪里、用来做什么，甚至用它来纠正我们共同选定的方向？

下一份有适当授权的交接材料，只追一处。两种安排都让前人退出，眼前任务和既有承诺都同样办到。先查接手者原来凭自己的方法能否独立处理新情况，别再把没有短笺也做得到的事记到传授者名下。再看他指出旧办法的一处局限后，前人是否愿意额外投入，使接手者能亲自重查、改用或停下。复核后来一次未预告的实际使用，向前人求助少了究竟是因为接手者已能自办，还是因为事情已经办不下去。最后同前人更早一次同样知情、同样可行的选择对照。若只节省了前人的工作，或[已有的收益与承诺](UNCERTAINTY-AND-CONCERN.zh.md#private)已足以解释，就收回凭这次选择认定关切由此而生的说法。

[再往前问，那个「我」也在变](SELF-IN-LEARNING.zh.md#ren)。把单题的代价放回接手者身上，再让师兄听到新人改对以前的回答。原来今天的一次相合，已经能改变明天的纠正。

<a id="check"></a>
## 复核范围与原件

这是沿旧定义作的新推导。原件取自 `archive/v1-final`（`51a1415c67`）的 `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/`。核对了下列三份源码与 Git 原件一致。

| 文件 | 依据 |
|---|---|
| `CodeAcquisition.lean` | 61–86、165–189、282 行，题目、旧读法和第四题 |
| `RouteFormation.lean` | 89–146、187–239、262–320、401–404、493–519 行，取段、试装、消耗、重审和另考题 |
| `ResponseLearning.lean` | 67–102、325–381 行，发送、授课、改判与错误接续 |

[独立旧工作区的恢复方法](MIND-IN-RELATION.zh.md#sources)保留了历史版本。这份核查不接入现役模块，也不要求现役构建读取旧库。十项声明中，`separation` 是分歧答复的长度下界，`oneReply` 是单题推出一切后续同答，`cycle` 核对八种规则的一轮与再传。其余是具体历程和对照。旧读法对任意成功课表的总开销下界，还用了第一节的纸笔论证。没有进行人的学习实验，也没有让程序自己发明读法或选择要不要帮助。

<details>
<summary>在已复原的旧工作区使用原定义复算</summary>

以现役仓库根为当前目录，令 `archive` 指向按[复原脚本](../../history/restore_mind_lean.py)取得的独立目录。有匹配的旧构建产物时可略过第二行。

```sh
G="$archive/experiments/integrated-correction/general-framework/generative-basis/lean"
(cd "$G" && lake build +Becoming.ResponseLearning:olean)
page=docs/design/LEARNING-TO-TEACH.zh.md
sed -n '/^<!-- relay -->$/,/^<!-- end relay -->$/p' "$page" | sed '1,2d;$d' | sed '$d' | (cd formal && LEAN_PATH="$G/.lake/build/lib/lean" lean -j1 --stdin)
```

<!-- relay -->
```lean
import Becoming.ResponseLearning
open Becoming Becoming.CodeAcquisition Becoming.RouteFormation Becoming.ResponseLearning

namespace Hand
abbrev right := programFor collapsed
def empty := blank 25 8
def full (t : Apparatus) := learn t 25 8 extended
def finish (h : Teaching) (b : Apparatus) :=
  lesson [p1, orderProbe, novel] ⟨b, h.receiver⟩

def one := send p0 ⟨misleadingPeer, empty⟩
def first := finish one revisedPeer
def student := develop first.receiver
def back := send novel ⟨student, one.sender⟩
def changed := reconsider back.receiver
def again := send p0 ⟨changed, empty⟩
def second := finish again back.sender
def next := develop second.receiver

private theorem positive : ∀ e, 1 ≤ extent e
  | .atom _ => Nat.le_refl 1
  | .join a b => Nat.le_trans (positive a) (Nat.le_add_right _ (extent b))
  | .twice a => Nat.le_trans (positive a) (Nat.le_add_right _ (extent a))

private theorem shape : ∀ e, (∃ b, e = Expr.atom b) ∨ 2 ≤ extent e
  | .atom b => .inl ⟨b, rfl⟩
  | .join a b => .inr (Nat.add_le_add (positive a) (positive b))
  | .twice a => .inr (Nat.add_le_add (positive a) (positive a))

private theorem copies (b : Bool) : ∀ n, (List.replicate n b).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (copies b n)

theorem separation (e : Expr) (h : operate right e ≠ operate duplicated e) :
    3 ≤ (operate right e).length := by
  rw [programFor_operates, equal_primitives_repeat collapsed rfl, copies]
  cases e with
  | atom b => cases b <;> exact False.elim (h rfl)
  | join a b =>
    rcases shape a with ⟨i, rfl⟩ | ha
    · rcases shape b with ⟨j, rfl⟩ | hb
      · cases i <;> cases j <;> exact False.elim (h rfl)
      · exact Nat.add_le_add (positive _) hb
    · exact Nat.add_le_add ha (positive _)
  | twice a =>
    rcases shape a with ⟨i, rfl⟩ | ha
    · cases i <;> exact False.elim (h rfl)
    · exact Nat.add_le_add ha (positive _)

theorem timing :
    student.samples = revisedPeer.samples ∧
    student.samples = (trialRecords collapsed ++ [(novel, eval collapsed novel)]) ∧
    student.installed = some right ∧ revisedPeer.installed = some right ∧
    student.stock = 14 ∧ revisedPeer.stock = 9 ∧
    student.parts = 4 ∧ revisedPeer.parts = 2 ∧
    student = full (source right 11) ∧
    (learn revisedPeer 25 8).installed = some duplicated ∧
    (full revisedPeer).blocked = true ∧ (full revisedPeer).installed = none ∧
    full student = student := by decide

theorem returnTrip :
    misleadingPeer.stock = 19 ∧ misleadingPeer.installed = some duplicated ∧
    one.sender.stock = 17 ∧ first.sender.stock = 0 ∧
    back.sender.stock = 10 ∧ (full back.sender).installed = none ∧
    changed.stock = 7 ∧ changed.installed = some right ∧
    (full back.sender).blocked = true ∧
    again.sender.stock = 5 ∧ second.sender.stock = 1 ∧ next = student ∧
    respond again.sender further = some ([false,false,false],1) := by decide

theorem rival :
    let direct := send novel ⟨revisedPeer, misleadingPeer⟩
    direct.receiver.samples = revisedPeer.samples ∧
    reconsider direct.receiver = revisedPeer ∧ direct.sender.stock = 5 ∧
    respond misleadingPeer further = some ([false,false],16) := by decide

theorem oneReply (c : Code) (p : Program) (r : p.route ∈ generatedRoutes 2)
    (h : operate p novel = eval c novel) (e : Expr) : operate p e = eval c e := by
  rcases p with ⟨a,b,w⟩
  have facts : a = c.first ∧ b = c.second ∧
      fits ⟨a,b,w⟩ (trialRecords c ++ [(novel,eval c novel)]) = true := by
    rcases mem_two_socket (route := w) r with rfl | rfl | rfl | rfl <;>
      rcases c with ⟨u,v,d⟩ <;> cases u <;> cases v <;> cases d <;> cases a <;> cases b <;>
      first | exact ⟨rfl,rfl,by decide⟩ | exact absurd h (by decide)
  rcases facts with ⟨rfl,rfl,ok⟩
  exact extended_transfers c w r ok e

private def parse : List Bool → Option Evidence
  | [] | [_] | [_,_] | _::_::_::_::_ => none
  | [x,y,z] =>
    if x == y then some ⟨x,z,[x,z]⟩
    else if y == z then some ⟨y,x,[x,y]⟩ else none

def short (fee : Nat) (t : Apparatus) : Apparatus :=
  let s := (send novel ⟨t, blank (25 - fee) 8⟩).receiver
  match s.samples with
  | [] | _::_::_ => {s with blocked := true}
  | [(_, answer)] =>
    match parse answer with
    | none => {s with blocked := true}
    | some e => search e (generatedRoutes 2) s

theorem cycle (c : Code) :
    let s := short 9 (source (programFor c) 4)
    s.installed = some (programFor ⟨c.first,c.second,if c.first == c.second then false else c.reversed⟩) ∧
    4 ≤ s.stock ∧ short 9 s = s := by
  rcases c with ⟨a,b,d⟩
  cases a <;> cases b <;> cases d <;> decide

theorem cost :
    let s := short 9 revisedPeer
    s.installed = some right ∧ s.stock = 8 ∧
    (send novel ⟨revisedPeer, blank 16 8⟩).sender.stock = 5 ∧
    (short 9 misleadingPeer).installed = none ∧
    (short 9 (send novel ⟨s,misleadingPeer⟩).sender) = s ∧
    reconsider (send novel ⟨s,misleadingPeer⟩).receiver = revisedPeer := by decide
#print axioms oneReply
#print axioms cycle
#print axioms cost

theorem before :
    let a := lesson basic ⟨source right 18, empty⟩
    let b := lesson basic ⟨a.sender, empty⟩
    let c := send novel ⟨b.sender, develop b.receiver⟩
    develop a.receiver = misleadingPeer ∧ develop b.receiver = misleadingPeer ∧
    c.sender.stock = 0 ∧ reconsider c.receiver = revisedPeer ∧
    develop (send novel ⟨b.sender, b.receiver⟩).receiver = student := by decide

theorem limits :
    respond (source right 3) further = none ∧
    respond (source duplicated 3) further = some ([false,false],0) ∧
    respond changed further = some ([false,false,false],3) ∧
    (send novel ⟨student,one.sender⟩).receiver.stock = 16 ∧
    short 9 back.sender = short 9 revisedPeer ∧
    (short 9 back.sender).stock = 8 ∧
    (short 10 (source (programFor switched) 4)).stock = 3 := by decide

def lead := lesson [p0,p1] ⟨misleadingPeer, empty⟩
def rest := lesson [orderProbe,novel] ⟨revisedPeer, lead.receiver⟩
def reply := send novel ⟨develop rest.receiver,lead.sender⟩
def handoff := send p0 ⟨rest.sender,empty⟩

theorem sameEnd :
    (reconsider reply.receiver).stock = 5 ∧ rest.sender.stock = 2 ∧
    reply.sender.stock = 10 ∧ develop rest.receiver = student ∧
    reconsider reply.receiver = again.sender ∧ handoff.sender = first.sender ∧
    finish handoff reply.sender = second := by
  have got : develop rest.receiver = student := by decide
  have oneMore : handoff.receiver = again.receiver := by decide
  have sent : reply.sender = back.sender := by unfold reply; rw [got]; decide
  refine ⟨?_,by decide,?_,got,?_,by decide,?_⟩
  · unfold reply; rw [got]; decide
  · rw [sent]; decide
  · unfold reply; rw [got]; decide
  · unfold second finish; rw [oneMore, sent]
#print axioms sameEnd

#print axioms before
#print axioms limits

#print axioms separation
#print axioms timing
#print axioms returnTrip
#print axioms rival
end Hand
```
<!-- end relay -->

</details>
