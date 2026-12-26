# 合起来以后，还能问什么？从文言回看《文》的拓扑变换

先读[汉字与文言的组合地图](CHINESE-COMPOSITION.zh.md)。这里再拿同一批原句来问《文》。如果把几项合成一个可反复使用的整体，读者下一次换个问法、接一句话、换一个人，哪些判断仍然有根据？

**本轮有两个可重放的结果。** 在《采薇》里，两个「莫」能同时各有其义，原生覆盖检查也允许这两项共存。但只拿它导出的同名键摘要，已无法分别回答。再给两份原记录接上同一条注，检查结果却会分开。在《论语》里，字面相同的「聞斯行之」既出现在劝人做的答语里，也出现在劝人缓一缓的反问里。只看这四字，换再好的下游读法也救不回来。两处丢失发生在不同地方。前者在交出摘要时，后者在选择观察什么时。

[两个莫的实测](#cover) · [两次答话的重放](#reply) · [拓扑和后续](#topology) · [最少要保留什么](#minimum) · [系统逐层核对](#system) · [判断和止处](#verdict)

<a id="cover"></a>
## 一、两处各自成立，合并后能否分别找回？

给[《采薇》首尾](CHINESE-COMPOSITION.zh.md)两处「莫」编号 0、1。用半开区间 `[0,1)`、`[1,2)` 指这两次出现，和原诗的字符偏移无关。由人填「岁晚」「无人」，送入原生 `wen_m0 cover-check`。再改动第一项，另做两次对照，最后追加同一条复核。这里检查给定标注的保存性质，程序没有读诗。

| 输入变化 | 返回 | `retained_assignments` | 读者能知道什么 |
|---|---|---|---|
| 两处同键「莫」，值依次为岁晚、无人 | `Ding` | 莫 → 无人 | 能取末值 |
| 故意把第一处也改为无人 | `Ding` | 莫 → 无人 | **整份返回与上行相同** |
| 恢复两读，改用「莫@首、莫@尾」 | `Ding` | 莫@首 → 岁晚，莫@尾 → 无人 | 两个回答都在 |
| 恢复同键两读，让第二段从 0 起，造出交叠 | `Que` | 莫 → 岁晚 | 报交叠冲突。所列为冲突前已接纳的部分 |

**再接完全相同的一条。** 把前两行各自的原始片段列表取回来，在两份列表末尾都增加一条「第 0 处的莫标为岁晚」。重跑后，第一份仍是 `Ding`，第二份变成 `Que`，冲突落在原首处和新增注之间。此前两份完整返回逐项相同。**只存那份返回，即使下一次仍然只问有无冲突，也不可能总答对。** 接在列表末尾的是对旧处的复核。若只准补与旧文永不交叠的新片段，这个反例就不适用。

六次 `dropped_keys` 都为空。沿实现可定位三步。

1. [`CoverSite.add_patch`](../../wen/crates/daoli-wen-m0/src/stream.rs#L108)用跨度是否交叠决定是否比较同键。不交叠的两处都留在 `patches()` 中。
2. [`merged_bindings`](../../wen/crates/daoli-wen-m0/src/stream.rs#L151)按各片最早跨度等排序，逐个写入按键索引的表。同一键后写覆盖前写。
3. [命令行返回](../../wen/crates/daoli-wen-m0/src/bin/wen_m0/cmd_m3.rs#L268)取这张表，再叠加作用域中的赋值。`dropped_keys` 来自 [`ScopedCharts` 的显式封存](../../wen/crates/daoli-wen-m0/src/stream.rs#L223)，没有记录前一步的覆盖。

所以要先约定拿返回值做什么。若只要「此组标注有无同处冲突」或此例的末值，原结果够用。若要让接手人知道首处被标成了什么，前两行已经构成反例。取回原输入或仍在内存的局部片段都能补救。**分别给位置编号**适用于确实不同的出现。若两段谈的是同一所指，还要有共享的身份供比较。一律拆键会让第四行那样的冲突也消失。

<details>
<summary>在仓库根重放四项输入及两次续接</summary>

使用与源码匹配的本地调试版。缺少时先运行 `cargo build --manifest-path wen/Cargo.toml -p daoli-wen-m0 --bin wen_m0`。

```sh
python3 -B - <<'PY'
import json, subprocess
def run(first="岁晚", start=1, a="莫", b="莫", extra=False):
    spec={"schema":"m0-cover-check/v1","patches":[
        {"start":0,"end":1,"key":a,"value":first},
        {"start":start,"end":2,"key":b,"value":"无人"}]}
    if extra:
        spec["patches"].append({"start":0,"end":1,"key":"莫","value":"岁晚"})
    p=subprocess.run(["wen/target/debug/wen_m0","cover-check","-","--json"],
                     input=json.dumps(spec,ensure_ascii=False),capture_output=True,text=True)
    print(p.returncode,p.stdout.strip())
    return json.loads(p.stdout)
base=run()
changed=run(first="无人")
print("两份完整输出相同",base==changed)
run(a="莫@首",b="莫@尾")
run(start=0)
run(extra=True)
run(first="无人",extra=True)
PY
```

前四项先试本机已有二进制，再在独立工作树从源码构建，重放四项并加验两次续接。前四项结果一致，六项退出码依次为 0、0、0、2、0、2。第二行的「无人」是人为错标，第四行的跨度也由人改动。不得拿这两行充作历史语料。

</details>

<a id="reply"></a>
## 二、只读复述能答对，放回原话就错了

[《先进》本章](CHINESE-COMPOSITION.zh.md#advice)有两次问答，公西华又把两次答复各引一遍。只问「孔子的答复是否赞成这位问者立刻照做」。先看引语再加原句是本次对照的次序，原文先记原答。

| 这一次读到的片段 | 含「聞斯行之」 | 所答赞成立刻做 | 由前两行得到的查表规则 |
|---|---|---|---|
| 公西华引答由「有父兄在」 | 否 | 否 | 对 |
| 公西华引答求「聞斯行之」 | 是 | 是 | 对 |
| 孔子答由「有父兄在，如之何其聞斯行之？」 | 是 | 否 | **错** |
| 孔子答求「聞斯行之。」 | 是 | 是 | 对 |

[两版输入](reading-xianjin.json)可用[读法工作台](../../wen/web/reading.html)打开。答语范围、问者和答案是对照全章后人工给出的。程序只核对「按指定列能否恢复给定答案」。这是同两次问答的四处记录，无法估计未见材料的准确率。

```sh
python3 -B -m mirror reading --input-json docs/notes/reading-xianjin.json
python3 -B wen/bridges/replay_reading.py --input-json docs/notes/reading-xianjin.json
node --no-maglev --input-type=module <<'JS'
import {readFileSync} from "node:fs";
import {parseBundle, evaluate, alternatives} from "./wen/web/reading.mjs";
const t = parseBundle(readFileSync("docs/notes/reading-xianjin.json", "utf8"));
console.log(evaluate(t), alternatives(t.current));
JS
```

三处都从 `rule` 变到 `split`，给出的同读异答是第二、三行，旧读法错在第三行。用[已提交导出做的桥重放](../../wen/proofs/ReadingFromWen.lean)经 `ReadsOffIffFibers.daoFromWen` 核对这个反证。本次复用已有的 Dao 编译结果，没有从 `.wenz` 重新生成导出。[桥账](../../wen/bridges/README.md#L73)仍如实记录两边证明对前提的用法不同（`usage_agrees=false`）。命题可互推与证明路径相同是两件事。

在给出的四列「含聞斯行之、含父兄、原问者为求、此处是复述」里，[网页的纯函数](../../wen/web/reading.mjs#L179)枚举出按包含关系最小的充分列组，恰有两组。只读「含父兄」就能答，单看「原问者为求」也能答。前者甚至不必认人。**所以本章不能证明为了答这一个问题就必须建人物关系图。**

可以让两种解释再走一步。保留原对话，把给由的复述改写成「子不许由遽行」（本文试造）。人没换，父兄两字没了。按旧词面会改答，按人名不会。再设想孔子在另一次谈话中明说可以，姓名规则也可能失效。前者检验改写，后者换了事件。都没有当作新增观察。

<a id="topology"></a>
## 三、把「拓扑变换」拆成可检验的问题

[早期读法](../design/nature-of-wen/04-classical-text-anatomy.zh.md)用邻域、收口、折返讲语境变化。[随后对虚词多用的区分](../design/nature-of-wen/02-scope-and-multiscale.zh.md#L35)和[对几何措辞的收窄](../design/nature-of-wen/10-conclusions-and-native-wen.zh.md#L28)已经给出纠偏。沿[观察划分模型](../design/nature-of-wen/12-complete-topo-dynamics.zh.md)可以更精确地问下列四件事。

### 1. 在同一批可能情形中，哪些区别看得见？

给定情形集 X 和实际交出去的观察 q，把同一读数的情形归为一组。让这些组的任意并成为开集，得到划分拓扑。一个是非问题 P 可由 q 精确读出，当且仅当同组内答案相同，也就是 P 成立的集合是整组的并。这是 [`readsOffIffFibers`](../../formal/Dao/Core/Kernel/Observation.lean#L333) 的集合解释。Lean 的一般结论给命题层的读法，不自动给高效可执行算法。

对上面四行依次编号。读「含聞斯行之」得到 {1}、{2,3,4}。需要肯定的 {2,4} 无法由这两个块拼出。加读「含父兄」得到 {1}、{2,4}、{3}。单换成「含父兄」却得到 {1,3}、{2,4}。**加列是细化，换列可能同时拆开旧组和合并另一些组。** 新加的列若完全重复旧列，连一组也不会拆开。因此精化保证的是包含，要说严格变细，还得给出分开的一对。另把两行扩到四行是改了 X，不能和同一个 X 上加列混算。

### 2. 哪些局部读法能同时拼成全篇？

把原问、复述、解释三段中先谈到的弟子是否为由，依次记成 x、y、z。暂时遮住名字，只看顺序关系。前两段同序给 x = y，首尾倒序给 z = 非 x。若又把后两段按序号硬接成 y = z，任取两条约束都找得到解，三条合在一起却无解。恢复原名，第三条应为 z = 非 y，三段第一人分别是由、由、求。矛盾来自我们错连的那条边。

这是对 [`HorizonAtlas` 里的三环反例](../../formal/Dao/Core/Structure/HorizonAtlas.lean#L292)的人工实例化。要从局部推出整体，需[局部性、覆盖选择及同一组解在各交叠处都相合](../../formal/Dao/Core/Structure/HorizonAtlas.lean#L71)。逐对另挑解不够。上面的 Rust 检查会比较已给定的片段赋值，不能据此把它当成求任意约束全局解的算法。句法树加显式指代索引也能记这些关系。[交叉跨度反例](../../formal/Dao/Core/Communication/SerialStream.lean#L251)排除的是把这些交叉区间本身全当作嵌套括号。

### 3. 现在同答，能否当作同一个单位继续组合？

**先给一条可以推出来的组合律。** 固定版本、词典和所关心的问题。对两个同类片段 u、v，取同一族带一个空位的上下文 C，把填入后不合法也记作一种可区分结果。若每次填入 u 或 v 对所有所问都同答，记作 u ≈ v。再假定这族上下文对套用封闭，既能接在右边也能接在左边，替换时保持绑定、避免误捕获。那么

```text
u ≈ u′，v ≈ v′   ⇒   合(u,v) ≈ 合(u′,v′)
```

理由很短。任取外层 C。把 C[合(□,v)] 当成一个上下文，先换 u。再把 C[合(u′,□)] 当成另一个上下文，后换 v。两步都同答，首尾就同答。这里得到的是**相对于这族问题的可替换性**，没有得到合成可交换、任意括号可改或字义能从部件直接算出。逐字往下读时，这条律已由 [`alikeAppend`](../../formal/Dao/Core/Kernel/Expression.lean#L84) 证明，「同答」恰好等于「处处能互换」（[`alikeIffReplaceable`](../../formal/Dao/Core/Kernel/Expression.lean#L70)）。要判合法性、带绑定的一般上下文，仍是这里的纸面推导。

第一节就是用同一外层分开的实例。令空位装一份片段列表，外层统一追加那条首处复核，再读冲突判定。原先两份摘要相等，放入后却异答，所以「摘要相等」对这种组合不封闭。保留全文和只保留这份摘要，给接手人的能力不同。

另两个语言例子帮助找出边界，不充作上述同一外层的反例。若只考单独释义，「否｜则」和「否则」都能释成「不这样的话」。若还容许在条件末接「的话」，两种结构预测的接入点就分开了，见[词汇化例](CHINESE-COMPOSITION.zh.md#word)。同样，只问提没提到行动，「聞斯行之」在原答里都算提到。把外围的反问也纳入，就不能从提及直接推出赞成。

[仓库的 `Continuation.Same`](../../formal/Dao/Core/Kernel/Continuation.lean#L31)给的是固定状态空间、确定步骤下，接**同一串后续动作**再问同一问题的刻画，含空串。`exactSummaryIffSame` 要求所有同码状态满足它。`extensionIff` 还给出加动作或问题后保持原等价的条件。每一对旧等价状态都须对新问题当下同答，新动作也都得保持旧等价。直接套到任意双侧语言上下文前，还得交代左边怎样决定入境状态、组合怎样保持作用域。只在一个起点试了右续，得不到上面的双侧结论。

### 4. 只拿摘要，能否自己走下一步？

即使能解码任意后续的某个答案，也未必能逐步更新摘要自身。若要求只看 q(s) 和动作 a 就算出 q(step(s,a))，同码状态在同一步后还必须同码。给定各码代表时见 [`dynamicXiangExistsIffYunClosed`](../../formal/Dao/Core/Structure/ZiOperator.lean#L409)。

[现有反例](../../formal/Dao/Core/Structure/ZiOperator.lean#L665)把三位 (a,b,c) 存成 (a,b)。若一步变成 (非 a,c,b)，只问第一位，走任意多步都能答。可是下一次第二位要用没存的 c，更新不出整个两位摘要。只存第一位反而能自更新。若改为 (c,b,a)，连第一位也不保。对《文》而言，**一句可引用、可再问、可独立执行**要分别说明。

<a id="minimum"></a>
### 5. 那么两处「莫」至少要保留多少？

限定[覆盖检查](../../wen/crates/daoli-wen-m0/src/stream.rs#L103)中已通过的片段列表，不做作用域操作。位置是整数，允许续接任意格式合法的片段，也能给任一已覆盖位置单独补一条同键注释，且有两种以上可选的值。只问续接后仍相容还是冲突。

把每一个「键、位置」对应的值记下来，没标过就记空（区别于任何字符串）。交叠处已经核对过，所以每格至多一值。**两份已通过的记录对所有有限续接都同判，当且仅当这张对应表完全相同。**

- **够用。** 新片段只在同一格已有不同值时冲突。两表相同，便同时冲突或同时通过。通过后填入新值，两表仍相同。逐条重复即可。
- **必要。** 找一格差异。若两边各有不同的值，就在该位置追加一条长度为一的片段，取左边值。若只有一边有值，追加一个与它不同的值。两种情形都能让一份通过、一份冲突。

这给出按「必须分开的情况」衡量的最小区别，不规定存储格式和字节数。同键连续同值的位置可以压成一区间。若还问「哪条注先来」「两条跨度是否交叉」或要出具冲突出处，那就得保留别的材料。另用同键同值的 `[0,2)` 与 `[1,3)` 和合并后的 `[0,3)` 跑了两次，两次均通过，各位置的值都在，`crossing_spans` 却从真变为假。以上是对片段语义的纸面证明，未在 Lean 新增定理。

<a id="system"></a>
## 四、《文》在哪几层已经做到了？

这里按读者要做的事对照。各行是不同模块的能力，不能把它们首尾相接就算有了从古文原句到行动的完整编译器。

| 原问 | 可查到的机制 | 还需谁提供什么 |
|---|---|---|
| 换了词库，原句还只有一读吗？ | [原生文言读者](../../history/wen-legacy-archive-20261226/crates/daoli-wen-skin-legacy/src/readings.rs#L1)在预算内按受控语法搜索切分与推导，拒绝歧义和超限。[回归例](../../history/wen-legacy-archive-20261226/crates/daoli-wen-skin-legacy/tests/classical_gates.rs#L785)中，原来「幂大于己」是一个名字，加入「幂大」后还可读作把幂大施于己，最长匹配照样选得出，完整检查却拒绝 | 词典、语法、局部名字都已给定。增词会破坏旧句的唯一读法，需重验受影响的旧句 |
| 换人后，「其」「之」还能指对吗？ | [文4目标层用例](../../history/wen-legacy-archive-20261226/crates/daoli-wen4-goal/tests/wen4_goal_corpus.rs#L606)里「绝其粮道」的候选仅赵军时可定，两军同权时报歧义。[形式模型](../../formal/Dao/Core/WenSemantics/FocusCombinators.lean#L124)按给定提示、深度和权重选取 | 谁提出候选、把求和冉有认作同一人、知道公西华在引述？这些前提没有由挑选最高者的证明给出 |
| 「者、所、以、于、使」可以统一成缩小范围吗？ | [组合子定义](../../formal/Dao/Core/WenSemantics/FocusCombinators.lean#L829)分别用带证明的子类型、关系的像、中介条件、锚点不变和干预表示几种读法 | 「治人者、治於人者」仍须先给不同谓词。加条件只保证不扩大，恒真条件不缩小。干预的效果和隔离也各有前提 |
| 「而」连接的动作可以换序吗？ | [`situationNarrowComp`](../../formal/Dao/Core/WenSemantics/SituationOperator.lean#L536)在同一状态、同一假设下把准入条件取交。只看准入时交换两项仍同答 | 完整记录里 `mu` 取左项，引用跨度也有优先次序。更不能用同一时刻取交代替击鼓、消耗和下一次行动 |
| 同一结论，谁直接用了哪一条前提？ | [原生「闭蕴破证」的一面多证](../../wen/crates/daoli-wen-dong/tests/two_roots_one_face.rs#L68)中，两份证明共用一个陈述面。各分支的总前提集相同，甲直接引用两项前提各三处，乙经共享步骤各一处。调换证明根与用法会被拒绝 | 若只问结论可以共享。若问直接用法，要留证明根和相应证据。这是已经能「整用又能回查」的正例 |
| 从水流类推人性，能带过去什么？ | [《告子上》](https://ctext.org/mengzi/gaozi-i/zh)的辩论把东西与上下分开。[文4「喻」目标的一条路径](../../history/wen-legacy-archive-20261226/crates/daoli-wen4-goal/src/compiler.rs#L1904)只比较像或投影与自身 | 相等的自反性不能建立跨领域的对应。要把水的方向性带到善恶，还须另证两边为何共享这层关系 |
| 可以试改、撤回、再交出吗？ | [作用域与落刀](../../wen/crates/daoli-wen-m0/src/stream.rs#L215)把恢复假设和改变 `alive` 分开。[演化提案](../../wen/crates/daoli-wen-m0/src/evolve.rs#L24)带入新源码、前提、重获的键与代价，再受检查 | 提案从哪里来仍是单独的问题。[复用节省](../../wen/crates/daoli-wen-m0/src/genesis.rs#L46)不证明同义，撤回一次推演不能撤回已执行的行动 |

### 「我所欲」给出一项更细的检查

设甲只欲鱼，乙只欲熊掌。这是为检验作用域而造的例子，刻意区别于《孟子》说两者皆欲的原句。如果把「所」直接作用到关系 V(x,y) 上，[模型的 `suoPatientImage`](../../formal/Dao/Core/WenSemantics/FocusCombinators.lean#L831)给出「存在某个 x 欲 y」，鱼和熊掌都在里面。要回答甲的「我所欲」，应当先把关系限制在 x = 甲，再取像，或直接取 V(甲,y)。一旦只剩不分人的物品集合，便无法从中复原各人的愿望。原句碰巧两样都要，恰好遮住了这个区别。

[文4的组合式](../../history/wen-legacy-archive-20261226/crates/daoli-wen4-goal/src/combinator.rs#L683)确能保存「主君所见」里的施事。再往下查，[单绑定且无引语的特定目标分支](../../history/wen-legacy-archive-20261226/crates/daoli-wen4-goal/src/compiler.rs#L1943)从句中匹配已注册的「P者」或「所P」片段，单用该片段重建。对普通一元谓词，[辅助函数](../../history/wen-legacy-archive-20261226/crates/daoli-wen4-goal/src/combinator.rs#L1110)和[对应展开分支](../../wen/history/wen4-archive/crates/daoli-wen4-elab/src/elab.rs#L2640)可得到「对任意 x，由 P(x) 可得存在 y 使 P(y)」。[现成例子](../../wen/history/wen4-archive/crates/daoli-wen4-elab/tests/corpus_tests.rs#L1182)分别检查「同蕴者」和「所见」的存在见证。它们不足以证明人换了以后，欲求对象会跟着换。这是源码检查和纸面反例，本轮没有把「我所欲」送入该分支，也未发现原生解析器把它错译的实测证据。

[文4处置表](../design/nature-of-wen/30-wen4-vs-v5-disposition.zh.md)与[归档说明](../../wen/history/wen4-archive/README.md)区分保留的目标层、兼容用展开器、已归档执行器和原生路径。旧执行遗漏账不能算到今天的原生引擎头上，原生证明也不能反向担保旧文4每句保真。

<a id="verdict"></a>
## 五、这改变了哪一句判断？

可以保留「一段文字会改变下一步能读到什么」。要收窄「每个字都施行一种固定的拓扑变换」。一条字串怎样生效，至少要交代**这一次在哪里，和谁合成什么关系，谁会拿这个整体继续做什么**。位置调整、重新断词、改变指代、细化观察、撤回假设、真的行动，作用对象各不相同。若要称为同胚还需在指定拓扑下有连续的双向逆，合并两处不同答案的映射连单射都没有。

这也给[早期「完整图景」](../design/nature-of-wen/12-complete-topo-dynamics.zh.md)一个更窄的适用范围。[裸流定理](../../formal/Dao/Core/Communication/SerialStream.lean#L48)固定同一状态空间，要求从每一初态对所有外键和词串复现整个终态。其三位异或例单删哪一位都可能错，三位的奇偶却可合成一位。它不能证明三个字段分别存放是最小方案。[旧 24 则接入审计](../design/nature-of-wen/08-slice2-admission-test.zh.md)在当时的入口上没有一则落定，仍按原范围保留。这里手工给了标注，不能用重放成功改写那次结果。也遵守[红牌 DE-23](../../history/archaeology/ledgers/dead-ends-and-retractions.zh.md#L130)，文言形态不能替读法的可靠性作证。

**对现有系统的选择。** 若接手者只问末值，保持现有摘要即可。若承诺可逐处引用，优先把读者带回已经保存的局部片段或原输入，必要时再把位置和共享所指分别交出。验收用第一节的六个输入。要能分别查回两处，一样的追注要得到与保留原片段时相同的判断，重叠冲突也仍须被发现。若原文索引加普通表格已能做到这一点，就没有理由再添一层通用语法。对受控语法，则保留「新词加入后回查旧读法」和「同一陈述保留不同证明来路」这两项现成能力。

本轮到这里止。若要追问人如何学会重新切词，下一份有辨别力的材料须让固定词表和依据新上下文改切的读者给出不同预测，并记录后来能否迁移。这里没有观察学习过程，也没有改解析器、运行时、冻结清单或对齐总账。

*Ren 与 AI 协作者 · [共同署名](../COMMONS.md)。*

接着可以把四个读法的名字也擦掉。[《文》怎样从已有的理生出新字？](WEN-GENERATION.zh.md#birth)从追加标注会不会冲突，推回十个可复用的单位。它们怎样彼此作用，哪些信息靠它们仍然得不到，也一并说明。
