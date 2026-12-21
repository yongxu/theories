# 从答复学出《文》的空位

## 本轮问题和停处

[上轮](../../../docs/design/WEN-GENERATION.zh.md#language)由人指出哪里共用，系统检验展开。这次先不给共用方式。以下是写学习器之前定下的有限问题。已读过仓库样例和判定源码，属于构造、穷举和软件接入检验，不能当作盲测或真人学习成效。

- 学习器只收位置数、允许的菜单宽度以及每次自己提出的匿名布尔菜单的一位答复。每列是一项可选的东西，某行的真值表示它适合该位置。输出表示整个安排能否办到。不给位置名、分组、每个位置的角色、真实判法或可挑的候选式。学习器负责决定哪些位置起作用、哪些位置要共用同一见证、有没有不同的可行安排。类型、能问什么、合取、析取、存在及下述保序性由我们给。
- 只从非空、完整、有限的菜单学习。若旧菜单每一列能满足的行，在新菜单中总有一列全能满足，成功不能转为失败。若证据反驳此条件，须指出原问与回答的冲突。若余下读法能在别处给不同答案，应给出两种读法和分叉菜单，不能取最短者充作已定。
- 先比较三处共同择一和三对各自择一。只许两个选项时要求保留两种可能，增加到三个时，由学习器找出能分开的问题。交换该次答复，用未用于询问的新对象检验结论是否跟着变。取三处的整个有限问题族核对，另与按固定顺序问、被动看现有表、只用两两关系的办法对照。没有证据就不声称少问。
- 接仓库已有的排练、转接线两份表。用敞镜判定器回答主动询问，保持各自的观察条件。核对未直接询问的情况与原表，在另一实现上对读。另看当可行方式必须取「或」及会违背保序时能否发现。机器生成的定义交给原生《文》，检查一次复用和错接。发现不了、不能排除的情形一起保留。
- 达到上述区分即收束。回答限于给定能力，不因通过而自动扩大到任意自然语言、无限制递归或现实效用。

## 一次失败后再走一步的根据

原定问题已经给出一处明确的否定。主动问题永远挑两种保序解释还有分歧的地方，收到哪一面都可以自洽。这种问法本身发现不了「一份东西不能交给两个人」。三人分票时，原来的七问竟然全部吻合「每两个人都有共同选择」，而一张人人能用的票还不够三个人分。旧记录中三张不同的票可以分妥，第八次只补问一张全能票，就与旧口径冲突。

下面只在一至三处、每题一至三个选项中重开这个反例。保留原始回答，撤去「几列可以合到同一列」的要求，仍要求逐列分别找到不差的替换时，旧可行在新处也可行。用所有不重用的分配逐题核对。能否重得正确用法，能否拒绝连新前提都不守的回答，是否真用回原来的记录，就在此处判。这个可选的新前提由人因反例提出，不能算机器自行发明另一种逻辑。

## 使用与结果

[研究稿](../../../docs/design/WEN-INDUCTION.zh.md)说明先前的败例、两种替换的边界，以及为什么每一次确认所需的复核都不可省。程序只用 Python 标准库，需 Python 3.10 或更新版本。复算网页对照还需仓库所用的 Node，核验源码需已有的 `wen_m0`。在仓库根运行。

```sh
python3 -B wen/examples/induction/discover.py --ask 3
python3 -B wen/examples/induction/discover.py --width 2
python3 -B wen/examples/induction/discover.py --axes
python3 -B wen/examples/induction/discover.py --audit
python3 -B wen/examples/induction/discover.py --tickets
python3 -B wen/examples/induction/discover.py --source wen/web/response-adapter.json --snapshot before --reuse wen/web/response-rehearsal.json --native
WEN_M0=wen/target/debug/wen_m0 python3 -B -m unittest discover -s wen/examples/induction -p 'test_*.py'
```

`--ask 3 --audit` 可以让自己藏在心里的判法再回答复核题。重学只对至多三个位置、一至三个选项开放。有冲突而新前提仍不能解释时不出字。自动读表固定可见条件，提交给敞镜的都是假设的选项，不能据此更改原表。加 `--native` 时只在标准输出交出源码，问答走标准错误。另见 [learn.py](learn.py) 和 [native.py](native.py)。

## 把票堆藏起来，改问动作

[从「取」推得「同」与六问的上下界](../../../docs/design/WEN-FROM-FEW.zh.md#try)。上面是给定不同的表学一条规则。这里给定一次一张的规则，只能问同一堆票能否满足不同的请求串。每问复原，串内不补。暗选至多三张，每张写 A、B、C 的非空子集。不能直接问三人各取一张能否办到，程序能否推回来？

```sh
python3 -B wen/examples/induction/ticket_words.py --ask
python3 -B wen/examples/induction/ticket_words.py
python3 -B -m unittest discover -s wen/examples/induction -p 'test_ticket_words.py'
```

交互用的是对 120 种堆搜索得到的提问方法。它相信答复遵守题设。纸面给出的另一种六问推法 `three`、逐层恢复 `recover` 和同票判断 `share` 不需要预知总张数。下面的原生证明覆盖逐次分票和同票判据，六问搜索及其最优性仍另算。

<a id="take"></a>
## 拿一张票试「取、争、同、再用」

在仓库根运行。`AB` 表示一张甲乙都能用的票，`--word AB` 表示先甲后乙各要一张。票号从 0 起，步号从 1 起。

```sh
cargo build --locked --manifest-path wen/Cargo.toml -p daoli-wen-m0 --bin wen_m0
python3 -B wen/examples/induction/take_replay.py AB --word AB
python3 -B wen/examples/induction/take_replay.py AB --word AB --keep 1
python3 -B wen/examples/induction/take_replay.py AB AB --word AB
python3 -B wen/examples/induction/take_replay.py AB AC BC --word ABC
wen/target/debug/wen_m0 explain --wenz wen/examples/induction/take.wenz --item 同票判 --split 0 --render zh
node --no-maglev wen/tests/run_wen4_all.mjs --only take-sharing
```

第一堆办不到。第二次让甲用后归还，就能先后用第 0 号。第三次有两张不同的票，按原规矩也能分。最后一例有两条路，依次交出 0、2、1 或 1、0、2。加 `--missing 1` 表示起初就缺第 1 号。另问「同票」「各取一张相争」时总从这次的初堆出发，逐张扣票，不沿用 `--keep`。

[复算器](take_replay.py)只收至多三张票、一至三步请求。Python 枚举票号元组，等[原生定义](take.wenz)对整串、各组指定票号和可能余堆逐一核过才打印。用 `--native` 只看待核的原生稿。改一次取为借，即使当次仍能领到，余堆也会泄露这个区别。[原生证明的改写检验](test_take_native.py)与[复算及换名再用](test_take_replay.py)还会故意接错资格、缩短上界、把余堆换回原堆。

一般结论见[原生「同票判」](take.wenz#L478)和[独立的 Lean 有限列表证明](../../proofs/TicketSharing.lean#L178)。前者须有覆盖存量的有限票号列，能逐项判断票号相异、存量及两人资格，并给出两人各自都取不到的共同次数上界。后者用列表位置区分同面票，可直接用列表长度覆盖所有可行次数。两者都允许先看完整请求再找分法。[原问与证明范围](../../../docs/design/WEN-MATHEMATICAL-NATURE.zh.md#take)。

<a id="handoff"></a>
## 能分妥，能提前把票交出去吗？

在仓库根构建上面的 `wen_m0`。下面的[交接实验](handoff.py)和[纸笔原题](ALLOCATION.zh.md)都从 **1 号** 开始报票。`213` 指甲拿第 2 张、乙拿第 1 张、丙拿第 3 张。原生定义内部和上一节的 `take_replay.py` 仍从 0 数起。

```sh
python3 -B wen/examples/induction/handoff.py --first AB AC
python3 -B wen/examples/induction/handoff.py --first AB AC A
python3 -B wen/examples/induction/handoff.py --first AB A
python3 -B wen/examples/induction/handoff.py --boards X Y Z
python3 -B wen/examples/induction/handoff.py --boards X Y
python3 -B wen/examples/induction/handoff.py --boards X Y --revoke A2
python3 -B wen/examples/induction/handoff.py --commit X
python3 -B wen/examples/induction/handoff.py --atlas --json
```

- `--first` 先给甲，接着才知道乙来还是丙来。依次试「各自能分，但消息来晚」「甲可先拿 3 号」「丙无票可取」。`--boards` 要一次交给三人。`--revoke A2` 公告甲失去 2 号资格，排除本来没有这一资格的处境，再按改过的表重算。
- `--commit X` 三人请求和原表全知道。甲的票一交出就不再更换。之后公开撤销乙或丙原有的一项资格，按原表决定可撤的项目，允许点名已经交给甲的票。输出的 B1 行指撤去乙用第 1 张的资格。补问 B1 则问公告**之后**乙还有没有这项资格。提前用到答案的选法都标为有条件。
- `--atlas --json` 枚举消息分组。`encode` 的每一组对应一种消息，`decode` 按公告给出与各组同序的分法，`null` 表示这项公告不可能和该消息同时出现。`before` 共用一套编码，`after.byEvent` 允许公告后重新编码。这里允许事先商量读法，发消息的人能看见原表，接手人也能听到公告。

### 只交问题，或交出有条件的选法

`--native` 打印原生问题，里面没有预填的判定。`--policy` 要先通过原生计算，才打印连同选法和「接手律」的稿子。`交第1票` 等函数只接收补问的布尔答案。核验时才用处境编号读票。遇到本来就没有行动的处境，不能导出成功选法。

```sh
python3 -B wen/examples/induction/handoff.py --boards X Y --revoke A2 --policy |
  wen/target/debug/wen_m0 read-bools --wenz wen/examples/induction/take.wenz \
    --wenz wen/examples/induction/take_handoff.wenz --wenz - \
    --item 逐境可行 --item 可先决定 --item 交后可行
```

三项分别为真、假、真。换句话说，分别有办法，不能直接交同一份分法，先知道甲能否用 1 号再选便可。把选法里的「否」也接到 132，旧的接手律过不了核。

[原生读数命令](../../crates/daoli-wen-m0/src/bin/wen_m0/read_bools.rs)接受已入核、公开透明、封闭的纯理 `然否` 定义。每个读数都要凭 `同反` 过核。任一项未定、错型或重复，整批不交答案。`source_sha256` 按顺序记各份显式输入，`root_hex` 仅指最后一个单元。读数时产生的临时证明不写回库。[调用方](handoff_native.py)展开所有候选号码，包括重复号码，按《文》给出的真假收集路径，另用 Python 元组做交叉核对。

在原命令上加 `--lean` 可从每行的可选动作复查诊断。先在仓库根运行 `./formal/lakew build Dao.Core.Kernel.ResponseDiagnosis`。Lean 检查三类诊断及一个见证，原始资格到动作表的转换和消息分组的最小性由别处核对。运行 `node --no-maglev wen/tests/run_wen4_all.mjs --only take-sharing,ticket-handoff` 可重走[一般证明与改写](test_take_handoff_native.py)、[选法、冲突、时序与码表](test_handoff.py)及下节检验。

<a id="challenge"></a>
## 沿原推导找值得重问的地方

运行 `python3 -B wen/examples/induction/inspect_reuse.py`。观察[旧学习器](learn.py)什么时候第一次推出某张表的答案。原来只留了推得哪些表，程序按原来从左往右的顺序重建一份逐列替换见证。旧答是可，就找这条见证实际合用了列的位置。旧答是不可，另试能合回去的复列。按列数再按位码排序，先排定问题，再让双方作答。候选数只计未问过的表，换序视为相同。

[检查](test_inspect_reuse.py)包含两人始终同答却同时推翻旧推断、双向问题漏掉的分歧，以及在三列以内穷举仍分不开的对手。[从旧推断到新问的范围](../../../docs/design/WEN-MATHEMATICAL-NATURE.zh.md#challenge)。

<a id="revise"></a>
## 从反例读回新的合用条件

从仓库根目录运行。第一行重走原来的七次同答、第八次反答，再分辨八种合用方式和删去资格的后果。最后给另一位只收问答的人一组例子。第二行把同一做法用在两张同面的乙票上。

```sh
python3 -B wen/examples/induction/revise.py
python3 -B wen/examples/induction/revise.py --second
python3 -B wen/examples/induction/revise.py --ask 2 --audit
```

`--ask 2` 让你自己决定甲、乙两行的规则。每个 `/` 隔开一张票，`无` 是一张谁也不能用的票。可就答 1，不可答 0。先按自己选的办法答完整题，试试「有甲且没有空票」。只问尚未推出的题时，怎样回答都会得到一种看起来自洽的解释。`--audit` 接着把其余小表也问一遍，发现矛盾会交还两张表和代入位置。全程假定换列同答。

### 用《文》作答，再读回学得的字

以下需要本工作树的 `wen_m0`。若尚未构建，在仓库根运行 `cargo build --locked --manifest-path wen/Cargo.toml -p daoli-wen-m0 --bin wen_m0`。

```sh
python3 -B wen/examples/induction/revise.py --native |
  wen/target/debug/wen_m0 read-bools --wenz wen/examples/induction/take.wenz --wenz - \
    --item 准5 --item 准7 --item 准11 --item 准16
python3 -B wen/examples/induction/revise.py --take 借取取
python3 -B wen/examples/induction/revise.py --take 取取取
python3 -B wen/examples/induction/revise.py --take 取取借
node --no-maglev wen/tests/run_wen4_all.mjs --only ticket-repair
```

第一条从实际问答生成 `分票新字`。`准` 从零起数，所选第 6、8、12、17 问应答真、假、真、真。`--take` 让甲乙丙按给出的次序取或借。输出的四列新题按 [`LARGER`](revise.py) 排列。最后再用三张专票试一次丙的第四次请求。给 `--take` 加 `--native` 时，标准输出里的 `准0` 到 `准6` 是这七张四列表。

[学习时的推论与猜测](collision.py) · [原生生成器](collision_native.py) · [重问与传授检验](test_collision.py) · [改动原生定义再读](test_collision_native.py) · [小表定理](../../proofs/SmallWitness.lean) · [研究记录](../../../docs/design/WEN-MATHEMATICAL-NATURE.zh.md#repair) · [为什么有时教八例，有时教四例](../../../docs/design/WEN-MATHEMATICAL-NATURE.zh.md#teach)

<a id="open"></a>
## 来得及查什么，怎样揭出漏掉的一种经过？

在仓库根运行。第一行只需 Python 和支持 `--no-maglev` 的 Node。第二行还需要上面构建的 `wen_m0` 和 `formal/` 指定的 Lean。

```sh
python3 -B wen/examples/induction/keep_open.py
node --no-maglev wen/tests/run_wen4_all.mjs --only inquiry-opportunity
```

先看两次投票和两柜领件的期限，再看[取件重放](replay_pause.mjs)。最后三条经过有完全相同的末包。先不给程序中间一条，它从另两条挑出要合看的两份稿子，再让三条分别给出实际读数。只有 `PARB` 推翻旧清单。

[《文》的尽查判](opportunity.wenz) · [Lean 的逐步判据](../../proofs/InquiryOpportunity.lean) · [查法与期限](keep_open.py) · [怎样保留原件](retain_originals.py) · [研究结论与前提](../../../docs/design/KEEPING-INQUIRY-OPEN.zh.md)
