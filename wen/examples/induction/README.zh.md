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

交互用的是对 120 种堆搜索得到的提问方法。它相信答复遵守题设。纸面给出的另一种六问推法 `three`、逐层恢复 `recover` 和同票判断 `share` 不需要预知总张数。没有为这个例子生成原生证明。
