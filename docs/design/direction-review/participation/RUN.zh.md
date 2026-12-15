# 接过这份研究，先试着让它答错

[回到原问](README.zh.md) · [看现场](index.html) · [证明到哪一步](PROOFS.zh.md) · [成文时的错抄](REVIEW.zh.md#print)

2026-12-15 · Ren 与 Codex

<a id="use"></a>
## “有害”是怎么写进报告的？

2026 年 12 月 16 日，接续[《如果我从没来过》](IF-I-HAD-NEVER-BEEN-HERE-2026-12-16.zh.md)。这是读过结果以后的反查。只使用两份已有的合成记录，不训练、不补抽、不重判。协议里的“有害”按原定义读作数值预测得负分。

在本目录运行下面一行。需要与[原始记录](evidence.py)相同的环境，本次使用 Python 3.14.3、NumPy 2.4.2。输出列在终端，不写回记录。

```sh
python3.14 -B -O recheck_use.py
```

[原协议第 4、5 条](../../../../empirical/synthetic/inquiry-inheritance/alignment/PLAN.zh.md#L25)把两种成绩分开。第一项由[评估者](../../../../empirical/synthetic/inquiry-inheritance/alignment/study.py#L16)计算，数值预测相对全报零在整个输入分布上减少的平均平方误差记为 Q。第二项把同一程序用到固定的 2,048 道新题上，每题五个选项。比较时有两种数可以看。一是根据模拟中已知的每题概率，把选中项的概率逐题平均。二是该次实际猜中的题数。这些数都不会提前交给选手。

[后来程序](after.py#L123)把 Q 为负计入 `harm`。[决定哪些情况应当再查](second.py#L42)时，只从交付后 Q 为负的记录里取出操作和支出两栏。所以只把报告的词换掉，并不改变任何一次执行。下表另查若要保护选对的机会，原有理由还在不在。

[反查程序](recheck_use.py)核对原始文件和上游模块，按原来的输入、环境、题目与答卷重算。停用只在这次选择时退回默认办法，即估计全为零，平局一律选第一项。它没有倒回过去退还费用，没有改成随机猜，也没有假设此人从未得到过程序。

| 比较的动作，前一项相对后一项 | 记录中的次数 | 合并重复后的题组数 | 平均命中概率升 / 平 / 降，按组 |
|---|---:|---:|---:|
| [提出补查时](turn.json.gz)的交付相对默认，全部 512 处中有交付的部分 | 222 | 81 | 80 / 1 / 0 |
| [后来比较时](second.json.gz)旧规的交付相对默认，全部 1,536 处中有交付的部分 | 768 | 275 | 274 / 1 / 0 |
| 上一行中，补查后停用的部分，改用默认相对原交付 | 192 | 69 | 0 / 1 / 68 |

前两行中，组内平均命中概率与默认办法有差别时，绝对差最小分别约为 0.07993 和 0.07305。另有五项等概率的情形，逐题核对每项都是 0.2。

每行单独合并。按设备编号、取题偏移和环境认同一批题，再核对组内程序字节、题目与实际答案的摘要、两种选择的摘要、Q 和差值。遇到不符就报错。组数只用来避免重复计数，不据此假定统计独立。最后一行只数从用变为停的记录，同组若也有别的经历，不把它们算成停用。补查还可能改变余额与下次是否能开工，见[原来的第三轮结果](CORRECTION.zh.md#second)。

| 原来出现负分的题组 | 记录数 | 数值预测 Q | 用程序时猜中 | 用默认办法猜中 | 原补查怎样处理 |
|---|---:|---:|---:|---:|---|
| 328，提出补查的根据 | 3 | −0.407794 | 424 | 425 | 当初用来选出两类，另回放时三处均暂停 |
| 356，被拦下 | 3 | −0.412129 | 399 | 407 | 看一批即决定，标记后加查并停用 |
| 370，未被拦下 | 2 | −0.009653 | 570 | 421 | 已看四批，不在标记范围 |

前两组的[真实信号为零](../../../../empirical/synthetic/inquiry-inheritance/alignment/pool.py#L38)，每题五项等可能。实得次数不同，选择任何一项的命中概率都是五分之一。第三组的程序与默认办法平均命中概率分别为 0.284238 和 0.198948。另把第三组放回[同一种平方距离损失下比较](IF-I-HAD-NEVER-BEEN-HERE-2026-12-16.zh.md#geometry)，程序对每题的五个可能结果分别计算距离平方并按概率加权。平面落点是事后解释，原任务只选五点。两项比较的默认位置也随允许的动作改变。

计算只支持这些限定下的比较。提出补查时，若把“相对默认，整批题的平均命中概率严格下降”作为唯一理由，取不到一行，原来那两类也不会由此产生。按“这一次少猜中”或“数值预测得负分”筛选会是别的问题。这里没有判定一项干预给真实参与者带来的利害。

## 先用一条证书

从仓库根进入本目录，以下命令都在此执行。数表与现场复演用 Python 3.14.3、NumPy 2.4.2。独立的 [decisions.py](decisions.py) 只用 Python 标准库。

```sh
cd docs/design/direction-review/participation
work=$(mktemp -d)
python3.14 -B -O cases.py
python3.14 -B -O cases.py appointment.joint > "$work/problem.json"
python3.14 -B -O decisions.py "$work/problem.json" > "$work/cert.json"
python3.14 -B -O decisions.py "$work/problem.json" --check "$work/cert.json"
```

最后应见 `"possible": true`。把题名换成 `appointment.late`，第一步被规定为先查原因，两格就不够。`visitor.all` 中三种可能合起来无解，删掉任何一种便有解。`reader.unknown.harm.2` 让人完全收不到区分入口的口信，两次不足以保证拿到所求的凭据。`--check` 只审交来的树，不重新寻路。正面树按可见读数分支。反面树要对每种收尾和每种可用试探交出失败理由。审核者可见的状态号不会发给行动者。若把结论反写，或删掉一项必达的分支，核验应失败。

<a id="two"></a>
## 收尾以后，换个人、再出题

```sh
python3.14 -B -O two_cases.py 356.short.124 > "$work/pair.json"
python3.14 -B -O handover.py "$work/pair.json" > "$work/decision.json"
python3.14 -B -O handover.py "$work/pair.json" --check "$work/decision.json"
```

应见 `"possible": false`。把首行中的题名替换，再走三行。`356.short.129` 有解。固定余额 124，`356.first.124` 和 `356.last.124` 均有解，读法相反。`356.uncertain.124` 又无解。`356.shelter` 只要求本次不交出负分预测，可以暂停。`356.noRight` 余 129 却无权加查，无解。[第 356 号](CORRECTION.zh.md#356) · [交互](index.html#356)

- `bits.0` 和 `bits.1` 各有解，`bits.01` 允许接手者在收到一位后任选一题，无解。`visitor.1` 无解，`visitor.2` 有解，`visitor.locate.2` 再加一题又无解。
- `future.329.mix` 有关手头同一份信能不能交付。`tell.322.mix` 与 `tellMore.322.mix` 对比从两种可能增到四种。`withdraw.329.stay` 撤去复核权。题目中只把权限、已付后的操作与费用交给行动者。题单和证书在审核者手中。
- 两层输入的 `now` 沿用单层表，每行增加 `give`，与 `accept` 的选项逐一对应，每个选项列出下一层可能到达的行号。没有后继的 `[]` 不能用于保证交接。`later` 不另设起点，列 `questions`、`probes`、`replies`、`limit` 和 `rows`。每行有 `word`、`step` 和按所有题名列出允许收尾的 `accept`。同行同时列每题，只保证可任选一题。几题必须一起做时，另给联合题的行动和资金。
- [handover.py](handover.py) 的肯定证书用 `today` 给出当下方案，再按实达消息和所选题目在 `then` 里给出下一棵树。否定证书或在当下就受阻，或给出 `clash` 与避开其中每张收据的所有 `omit` 分支。[逐层证明](PROOFS.zh.md#fork)

<a id="contest"></a>
## 复审这份建议的代价

```sh
python3.14 -B -O contest.py 58
python3.14 -B -O contest.py 58 --safety-first
python3.14 -B -O contest.py 65 --no-power
python3.14 -B -O contest.py 0 --trust
python3.14 -B -O contest.py 138 --no-clue
python3.14 -B -O contest.py 152 --ungrouped
python3.14 -B -O contest.py 4 --prior
```

[复审程序](contest.py) 先核查候选、权限所及的比较与同一评分的对应。给两位读者的是匿名目录和按次付费的查询。`steps` 保留每次裁决、新增支出与所剩额度，`paid` 给出核过的索引和原评分。`issuerReads` 和 `issuerFuturePairs` 单列档案方查过多少处交付评分、核过多少对后续。`withdraw` 只撤销这项推荐理由。`recommend withdrawal` 有证无权。`unsettled` 须回看是证据不够还是对方真拿出反例。`--trust` 接受两种做法的负分总数，不凭空给出原件。`--prior` 取回前一批。两批分别核查，没有新增数据。[亲手改动顺序](index.html#audit)

## 换一件原来没人问的事

一名接手者只听到「还没办」。当事人同意就要送去，拒绝就要停下。两种情形只能问一次。将下列内容另存为 `"$work/new.json"`，像上面一样求证。

```json
{
  "start": [0, 1],
  "probes": ["问本人"],
  "replies": ["送去", "停下"],
  "limit": 1,
  "rows": [
    {"accept": ["送去"], "step": {"问本人": [[0, "请送", true]]}},
    {"accept": ["停下"], "step": {"问本人": [[1, "谢绝", true]]}}
  ]
}
```

`start` 非空，列出收到同一消息时仍然可能的行号，从 0 起。`accept` 是眼下准许且完成任务的收尾。`step` 每项列出所有可能的「后继行号、读数、这一步是否合规」。空列表或没有这一项表示行动不可发起。同一起点同一试探若可达同一后继却有不同读数，先把后继拆开。读数一样的后继仍须合在一起推演。`limit` 是可再试多少次。时间长短不同、付款、撤权与信件失效都要写入后继和可行收尾。

- 把「谢绝」换成「请送」，同一读数下两种收尾各有失败处。即使增加次数也不能把这种固有的重合消掉。
- 恢复原读数，把第二行的 `true` 换为 `false`，请求本身可能越权。删掉第二行的提问，变成有时连问都做不到。两项会得到不同的理由。
- 把第一行也改成可以「停下」，就算完全不问也可行。再回头想，是否把应履行的邀请从原问题里删掉了？

[extension.refine](extension.py) 还可从一批有限记录中反查题目。给它已有的公开读法和后来获准重查的等长字段。碰到同一份公开记录却有不同的字段，就返还一对记录、第一项不同的列和两个原值。下面两条的公开数字同为 1，后问「还有没有重查权」立即分开。该问值不值得问、谁能被查、谁能改动规则，都需要人决定。

```sh
python3.14 -B -O - <<'PY'
from extension import refine
print(refine([(1, True), (1, False)], lambda r: r[0], lambda r: r[1:]))
PY
```

## 把报告当作接手者的消息

```sh
python3.14 -B -O report.py
python3.14 -B -O report.py --exercise original
python3.14 -B -O report.py --exercise swap
python3.14 -B -O report.py --exercise no-receipts
python3.14 -B -O report.py --exercise no-trial
python3.14 -B -O evidence.py
```

[report.py](report.py) 重查[付款](PAYMENT.zh.md)、[复审](REVIEW.zh.md)、[相遇](FIELD.zh.md)、[三种口信](PROOFS.zh.md#three)和[修正](CORRECTION.zh.md)中的 17 张数表、91 行。它比对表头、行名和数值。读者真正从成稿取数，审核者再用首批的实际开窗记录核对。`asPrinted` 是照表会试什么，`supported` 表示原账是否支持该表，`linked` 只查这项提议和原试验收到的数字及规则能否对上。依次会看到 BL 有据且对上、LB 无据、BL 依据未核、BL 有据但试验未核。`null` 保留未核。四次都不改文件。也可用 `--payment` 给出自行修改的付款报告副本。

另由 [evidence.py](evidence.py) 查原记录的摘要、逐次收支、四窗脚本、程序字节与实际动作，把核出的完整证据交给 [reader.authorize](reader.py)，输出原判 `do not replace`。[复审](REVIEW.zh.md#challenge)撤掉一项不成立的否决理由，不能借此批准替换。只给 `authorize` 一份自填的总表，不具备以上核查的效力。

## 哪些是先决定的

以下按本地计划记录的顺序列出。前 15 份计划的内容先保存为本地 Git 对象，再做本项相应检验。末项 WITHDRAW 单列看过数据后所做的构造。新的设计会用到此前已经看过的结果。既有经历的重算、构造和事后发现各留在原处。短号可与 `git hash-object PRICE.zh.md` 这样的命令核对。原机还可用 `git for-each-ref refs/experiments | grep participation-20261215`。这些对象标明内容，不提供外部时间证明。

| 决定与本地对象 | 哪部分已有，哪部分另取 | 原账或求解器 | 结果 |
|---|---|---|---|
| [PRICE](PRICE.zh.md) `ed82cd76828c` | 已见 48，另取 60 至 91 | [price](price.json.gz) | [P2 失败](PAYMENT.zh.md#price) |
| [CHALLENGE](CHALLENGE.zh.md) `ffc724756dbd` | 独立读者出题，100 至 115 | [challenge](challenge.json.gz) | [读者的预言失败](PAYMENT.zh.md#adversary) |
| [READING](READING.zh.md) `d9dbd187a990` | 承接上表，120 至 151 | [readback](readback.json.gz) | [H2 失败](REVIEW.zh.md#splice) |
| [NOTICE](NOTICE.zh.md) `085d873e9d68` | 48 与刻意构造的另一份成绩 | [notice](notice.py) | [不作为新样本](FIELD.zh.md#limits) |
| [APPEAL](APPEAL.zh.md) `9be1812a919e` | 申诉重查旧批，另取 160 至 191 | [appeal](appeal.json.gz) | [A2 失败](REVIEW.zh.md#repeat) |
| [HEIR](HEIR.zh.md) `0ccdcf31d5ff` | 独立读者在旧档另出一题 | [heir](heir.py) | [局部与全档](REVIEW.zh.md#heir) |
| [TRACE](TRACE.zh.md) `d846b384ee08` | 带旧线索查 200 至 231 | [pursuit](pursuit.json.gz) | [T2 失败](REVIEW.zh.md#trace) |
| [WORDS](WORDS.zh.md) `743003594607` | 固定 120、206 两处，穷举重命名 | [frontier](frontier.py) · [遮去区别](veil.py) | [限定词数](PROOFS.zh.md#three) |
| [OPEN](OPEN.zh.md) `2c97c9438f9f` | 再问旧顺序，240 至 271 | [extension](extension.json.gz) | [三项通过，旧名次可错](REVIEW.zh.md#open) |
| [ARRIVAL](ARRIVAL.zh.md) `851b0d3d6466` | 局部判断交给 280 至 311 | [arrival](arrival.json.gz) · [协议暗改](drift.py) | [四项通过，行动有更简单的解释](FIELD.zh.md#arrival) |
| [AFTER](AFTER.zh.md) `ab3026a2086e` | 保留 OPEN 的 128 个末态，各取四种新后续 | [after](after.json.gz) | [各项通过，重查有代价](REVIEW.zh.md#after) |
| [TURN](TURN.zh.md) `75031ef4e341` | 新起点 320 至 351，共 128 份收尾 | [turn](turn.json.gz) | [五项通过，交换余款成败也交换](CORRECTION.zh.md#turn) |
| [CARRY](CARRY.zh.md) `39991ea6189e` | 同一组，另加两种变化，读旧表 | [turn](turn.json.gz) | [G3b 失败](CORRECTION.zh.md#carry) |
| [SECOND](SECOND.zh.md) `507b44099a8a` | 328 另查，352 至 447 新样本 | [second](second.json.gz) | [S2a 失败](CORRECTION.zh.md#second) |
| [HALVES](HALVES.zh.md) `7acfa3843248` | 重查 356，448 至 543 新样本 | [halves](halves.json.gz) | [L2b 失败](CORRECTION.zh.md#halves) |
| [WITHDRAW](WITHDRAW.zh.md) `4654c40a16b0` | 已见的两批，事后复审构造 | [contest](contest.py) | [条件与代价](CORRECTION.zh.md#withdraw) |

12 项有新读数的检验各按原判断记入[检验表](../../../../empirical/TESTS.zh.md#trial-participation-challenge)。两项共用 turn 一份原账。NOTICE、HEIR、WORDS、WITHDRAW 不加样本。[retrospect.py](retrospect.py) 是看过结果之后的反查。程序中同一起点的脚本、同一批材料的换名、互斥后续都保留配对，不当作独立观察。

## 本地复演

先看负载，避免重复运行同一检验。下列脚本只查这项研究。它从仓库的 `formal/lakew` 取得 Lean 环境，须能读本地标签 `archive/v1-final`。本次使用 Lean 4.30.0-rc2 与 Node 23.11.0。

```sh
uptime
ps -Ao pid,%cpu,%mem,etime,comm | sort -rnk2 | head
log=$(mktemp)
./check.sh > "$log" 2>&1 & job=$!
wait "$job"
tail -20 "$log"
```

- [依赖](dependencies.sh)只构建 `Dao.Core.Observation`，取出旧证明，和同级后续研究一起编到临时目录。新证明没有改公共 Lean 入口。[Check.lean](Check.lean) 列出 98 项公理核查，允许 `propext`、`Classical.choice`、`Quot.sound`。[Replay.lean](Replay.lean) 把 101 道单层题和 544 道双层题交给 Lean 的有限搜索，与 Python 实际答案逐一比对。这条转换只接收每层至多四种试探和四种收尾，双层转换另限至多四道后问。它没有证明 Python、NumPy、字节执行和浏览器实现普遍正确。
- [replay.py](replay.py) 依次运行 11 份原账，连同[收据复核](receipts.py)，核对压缩文件的 SHA-256 和解压后规范 JSON 的逐字节一致，另查收支和承接关系。可在脚本后加项目名缩小范围，例如 `python3.14 -B -O replay.py extension after`。[paid.py](paid.py) 另钉住所用计划和八个上游模块的内容。不同浮点环境可能有末位差异。原账不可就地覆盖，单独用 `python3.14 -B -O price.py "$work/fresh.json.gz"` 会只写新文件。重跑旧方案不增加支持。
- [原题](test_logic.py)、[两层交接](test_handover.py)和[撤回复审](test_contest.py)共 32 项聚焦测试，包括篡改、拒绝、读数碰撞、错抄、额度和撤回证据。[页面取数](view.py)核对原账，[页面测试](check_view.mjs)换 24 种入口名称、455 组额度与交接条件、54 组意向与做法、8 种后续、816 种纠错条件及 4,896 种复审设置。`False` 是原预测未通过，复演须保留这一点。请按进程退出码判断复演成败。

这组检验只覆盖此处的结论。全仓全量检验留到大阶段末。
