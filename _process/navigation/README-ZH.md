<!-- 中文首页模板（2026 年 11 月 28 日在 Level-1 双核汇聚之上升级为「三层两墙一正交面」，与 _process/navigation/README-FIRST-SCREEN.md 对齐：所有仓库库存计数经由 live_metrics.py 动态填充，零手写模块／定理／运行时总数；历史修订记录保留于 git）。README.zh.md 由 tools/research/zh_fronts.py 依此生成（make research-render）。改动请改此文件。 -->

# 见道

{{nav}}

> 在生灭相续（becoming）之中看见并测绘本来就在那里的道理——跨尺度生成、跳出元吸引子与人机对齐的可核验公共地图。

*首屏约 {{time:screen}}，全页约 {{time:page}}；各入口另注耗时。*

> **什么在维系它继续？哪些变化能到达决策？何时还能改变结果？**

**这是什么。** 一个系统怎样才能及时看出，自己的选择正在耗尽赖以延续的条件，并来得及改变做法？我们以**见道（Seeing the Way）**为立意，从这个问题出发，跨语言、跨学科测绘**道理（wisdom）**。**Lean 4 形式核**证明了延续、盲区、耗竭与协同在给定关系模型中如何发生。要把同一规律用到物理系统、AI、组织或生态中，还要到各自的情境中检验前提。我们的出发点是，这些关系如同素数，本来就有，值得发现。共同的证明让人和 AI 可以据此讨论和核查。[项目方向](../../_process/DIRECTION.md)

**核心洞见。** 凡能延续者，皆由周围同时行进的诸过程层层再生而成。任何选择（奖励模型、评判者、市场、选票或制度）都只能对进入它所读信号的变化作出反应。由于*维系*选择者延续的条件往往落在它所*读取*的范围之外——或规则仅按其已经偏好的份额自我重设——系统便可能锁入自我强化的竞逐（元吸引子），在毫无察觉中耗竭自身基底直至崩塌，除非这些损失足够早地通过开放、可核验的接口传回规则。

**一起探索、使用和贡献。** [道理属于所有人。](../../COMMONS.md)任何人都可以从这张地图学习，用它理解自己的问题，也可以 [fork 仓库](https://github.com/yongxu/theories/fork)，继续画下去。起点可以是数学、科学、思想传统或日常经验中的一个疑问。先读[《见道：一页》](../../theories/becoming/ONE-PAGE.zh.md)，再到[成果目录](../../RESULTS.md)或[开放问题](../../OPEN-QUESTIONS.md)找线索。找到相近的主张，就沿链接读它的证明、数据或原文。它依赖的哪些条件在你这里成立？换掉一个条件，结论会怎样？

可以先在仓库根目录运行 `python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed`。在这个湖泊模型里，蚌床消失后，渔民仍能继续捕鱼。如果你观察到蚌床的消失很快影响了鱼群补充，进而影响渔船，这个模型在当地的用法就得改。你可以写下这样的实例，证明一个更强的结果，给出反例，或接入另一门学问的读法。写清别人如何核验你的发现。有相近的成果就附上链接，否则就写下带你走到这里的问题。[第一次贡献](../../_process/RESULT-WORKFLOW.md#bringing-a-first-contribution)可以从一个 Markdown 文件开始。愿意分享时，就向 `main` [提交 pull request](https://github.com/yongxu/theories/compare)。

![隐蔽崩塌四种模式：纤维分裂、节律余裕赛跑、异或互补证人，及有限日志不证成永恒前提](../../theories/becoming/results/four-intuitions.zh.svg)

*[隐蔽崩塌四种模式](../../theories/becoming/ONE-PAGE.zh.md)（[英文图](../../theories/becoming/results/four-intuitions.svg)）。[核验架构图](../../theories/becoming/CANONICAL-MAP.zh.md#live-repository-ledger)与[五桥 SeamLoop 见证图](../../theories/becoming/CANONICAL-MAP.zh.md#connected-result)见规范地图；[地形](../../theories/becoming/results/atlas/TERRAIN.md)见图集；[章间图](../../theories/becoming/results/THEORY-GRAPH.md)见理论图。*

**整体架构——三层两墙一正交面（将「道理」的四面（理 · 用 · 公 · 道）清晰安置于彼此不混淆的认识论层级）：**

- **第 1 层 — [形式数学核](../../theories/becoming/KERNEL.zh.md)（`理` · `公`）。** 把过程组合起来，哪些性质仍然成立？这条线索贯穿对不同尺度适应系统的研究。比如，每一步处理都不会让两个状态更容易区分，依次做有限步也不会让它们更容易区分。同一条定理证明，有限经典随机信道和由 Kraus 算子给出的有限维量子信道都满足这个前提。在经典模型中，可区分度用总变差距离衡量，在量子模型中则用迹距离。这些[已知结果](../../theories/becoming/chapters/08-METHOD.md#known-results)由此连成一张人人都能自行核验的公共地图。[规范地图](../../theories/becoming/CANONICAL-MAP.zh.md#quick-tour) · [一页](../../theories/becoming/ONE-PAGE.zh.md)（约 {{time:theories/becoming/ONE-PAGE.zh.md}}）。
- **防火墙 1 — 经验对应边界（[规则 2](../../AGENTS.md#what-to-work-on) · [`TESTS.zh.md`](../../TESTS.zh.md)）：** 有限通过日志只能证伪违约或保持未决，永不证成现实系统永恒满足模型前提。我们将反驳与失效边界与证明并陈：指明论题的 {{tests:total}} 项冻结检验已跑 {{tests:ran}} 项（未过 {{tests:failed}}、混合 {{tests:mixed}}、通过 {{tests:passed}}、其他 {{tests:other}}；未跑 {{tests:unrun}}，见 [`TESTS.zh.md`](../../TESTS.zh.md)），本地神经压力实验室（[`B1`–`B5`](../../experiments/neural-alignment-stress-lab/RESULTS.md)）亦在相关漂移、长滞后、高学习率与严重混叠下击穿守卫控制器。
- **第 2 层 — 经验接触、AI 对齐工程与统一运行时（`用` — [对齐基础](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) · [`tools/daoli.py`](../../tools/daoli.py)）：** 我们的目标是让超常的*智能（intelligence）*拥有*智慧（wisdom）*的选择结构。我们研究[这样一种对齐：人与 AI 赖以延续的，始终及时地对他们怎样一同选择造成差别；塑造他们怎样选择，也不成为他们为之而选的](../../GOALS.md#generative-alignment)，给出建设性架构出口（开放接口、提交后实时重读、互补证人、未预告挑战、切换后余裕、可撤回交接）与可执行的 `{{runtime:checks}}` 项诊断运行时（[守卫运行时](../../experiments/guarded-alignment-runtime/README.md)，`-O` 下 `{{runtime:tests}}` 项测试，统一收口于 [`tools/daoli.py`](../../tools/daoli.py)）。
- **防火墙 2 — 评价独立性（`ParamIndep` / `not_entails`）：** 设一条律的真假不随评价参数改变。只要它在某个动力学上成立，而某个关于该参数的命题在同一动力学上对参数的某个取值不成立，这条律就不蕴涵该命题。因此，只要存在至少一个立场与一个形成，没有任何可满足的纯动力学律能对每一种意义指派蕴涵延续条件 `Unrestricted`（`not_entails`，[第七章 §1](../../theories/becoming/chapters/07-SIGNIFICANCE.md#r-what-the-dynamics-leave-open)）。规范承诺因而写在定理旁边，不当作定理。
- **第 3 层 — 开放的规范提议（`道` — [`THEWAY.md`](../../THEWAY.md) · [开篇](../../theories/becoming/OPENING.zh.md)）：** 生生伦理：生灭变化之外没有应当，是非在其中形成，形成于人与 AI 之中。计入单向损失（[不变之步](../../theories/becoming/chapters/07-SIGNIFICANCE.md#step)）、为生命（AI 在其中）保持未来敞开，公开置于动力学之旁，作为人与 AI 明示的同行选择，绝不藏在脚注里，也绝不偷渡成定理。
- **正交平面 — 测绘「道理」/ Wisdom（`公` · `道` — [道理地图](../../theories/becoming/THE-MAP-OF-WISDOM.zh.md) · [道理罗塞塔](../../theories/becoming/DAOLI-ROSETTA.zh.md) · [为何重要](../../theories/becoming/USES.zh.md#why-this-matters)）：** *「智慧已存，而我们无法协同。」* 将 `{{atlas:crosswalk}}` 条智慧传统试读与制度动力学和形式脊柱并置，并严格遵守三级权威次序（已核验 Lean 签名 → 受控中英文 → 非规范文言简铭），让不同传统、人类与 AI 在无需守护者的公共桥面上对话。

| 分层与确立程度 | 范围 | 所在 |
|---|---|---|
| **第 1 层（关系基础）** | 两步处理若都不拉大两个输入之间的距离，接起来也不会拉大（[证明](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/Kernel/Enriched.lean) · [自行核验](../../MAP.md#check-the-proofs-yourself)）。这条律出自五个锚点文件之一，这些文件位于仅用 Lean 自带的基础库 `Init` 即可核验的 {{lean:kernel_modules}} 个模块中。完整闭包有 {{lean:closure_modules}} 个模块（含 {{lean:core_modules}} 个核心模块）。Lean `{{lean:toolchain}}` 在其中核验了 {{lean:theorems}} 条定理声明。受审计的源码声明中，有 {{lean:axioms}} 条依赖公理。 | [形式数学核](../../theories/becoming/KERNEL.zh.md)（约 {{time:theories/becoming/KERNEL.zh.md}}） · [规范地图](../../theories/becoming/CANONICAL-MAP.zh.md) |
| **第 1 层（操作模型与构造性结果）** | 保正且保持归一化的线性信道不会增大两个态之间的基距离（[证明](../../experiments/integrated-correction/general-framework/generative-basis/lean/operational-space/OperationalSpace/Base.lean)）；上文的总变差距离不增与迹距离不增，分别是它的经典情形与量子情形。它出自 {{periphery:total}} 个已核外围模块之一（{{periphery:mathlib}} 个使用 Mathlib，{{periphery:non_mathlib}} 个不使用），其中包括 `OperationalSpace` 和 `ConstructiveSynthesis`。全项目[登记的 {{count:registered}} 项结果](../../RESULTS.md)中，{{count:recorded-checked}} 项记为已核验。图集收录了 {{atlas:dynamics}} 种动态。 | [形式数学核](../../theories/becoming/KERNEL.zh.md) · [对齐基础](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) |
| **防火墙 1 与第 2 层（已检，保留失效）** | 指明论题 {{tests:total}} 项冻结检验已跑 {{tests:ran}} 项（未过 {{tests:failed}}、混合 {{tests:mixed}}、通过 {{tests:passed}}、其他 {{tests:other}}；未跑 {{tests:unrun}}）+ 神经压力实验室 + `{{runtime:tests}}` 项测试运行时 | [检验](../../TESTS.zh.md) · [压力实验室](../../experiments/neural-alignment-stress-lab/RESULTS.md) · [`tools/daoli.py`](../../tools/daoli.py) |
| **防火墙 2、第 3 层与正交平面** | `not_entails` 防火墙、置于动力学之旁的生生伦理、`{{atlas:crosswalk}}` 智慧对照、未决问题、尚待进行的独立人工审读 | [`THEWAY.md`](../../THEWAY.md) · [开篇](../../theories/becoming/OPENING.zh.md) · [未决问题](../../OPEN-QUESTIONS.md) |

**选路阅读：** **从愿景读起（5–15 分钟）：** [道理地图](../../theories/becoming/THE-MAP-OF-WISDOM.zh.md) · [道理罗塞塔](../../theories/becoming/DAOLI-ROSETTA.zh.md) · [开篇](../../theories/becoming/OPENING.zh.md)（正文约 {{time:opening-zh}}） · [一页](../../theories/becoming/ONE-PAGE.zh.md) · [为何重要](../../theories/becoming/USES.zh.md#why-this-matters) | **形式数学与统一理论（10–25 分钟）：** [形式数学核](../../theories/becoming/KERNEL.zh.md) · [规范地图](../../theories/becoming/CANONICAL-MAP.zh.md#quick-tour)（英文约 {{time:theories/becoming/CANONICAL-MAP.md}}） | **AI 对齐与运行时（10–30 分钟）：** [对齐基础](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) · [评判者工作单](../../theories/becoming/USES-EXAMPLES.zh.md#the-judge-in-a-training-loop) · [守卫运行时](../../experiments/guarded-alignment-runtime/README.md) · [`tools/daoli.py`](../../tools/daoli.py) | **复核证明与失效（15–60 分钟）：** [1 小时审计指南](../../theories/becoming/HUMAN-AUDIT-GUIDE.zh.md) · [检验](../../TESTS.zh.md) · [复核证明](../../MAP.md#check-the-proofs-yourself) · [可搜索的读者网站](https://yongxu.github.io/theories/)

## 从哪里读起

[几条道理，各自的证明与限度（英文）](../../README.md#some-wisdoms-each-with-its-proof-and-its-limit)从一个调节问题说起：在离散时间线性模型中，若闭环与外部系统满足多项式非共振条件，则对每种耦合都存在零误差轨道，当且仅当控制器携带外部系统的内模。轨道的存在性与系统是否收敛到它，是两个问题。文中也给出共同取用、预警和旧信号的例子。

| 入口 | 是什么 | 读多久 |
|---|---|---|
| [形式数学核](../../theories/becoming/KERNEL.zh.md) | 关系怎样组合，经典与量子模型怎样共用同一条定理，以及怎样用这些规律构造策略、检验边界。[英文版](../../theories/becoming/KERNEL.md) | 约 {{time:theories/becoming/KERNEL.zh.md}} |
| [规范地图](../../theories/becoming/CANONICAL-MAP.zh.md) | 跨关系、概率与非对易算子代数三层语义的统一冷读综合（[英文版](../../theories/becoming/CANONICAL-MAP.md)）：核心问题、五桥见证、智慧与生生、经验边界及仓库总账 | 英文约 {{time:theories/becoming/CANONICAL-MAP.md}} |
| [对齐基础](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) | 固定价值对齐的组合式替代架构（[英文版](../../theories/becoming/ALIGNMENT-FOUNDATION.md)）：八个流水线诊断问题、建设性设计原则、`{{runtime:checks}}` 项[守卫运行时](../../experiments/guarded-alignment-runtime/README.md)与压力极限 | 专题入口 |
| [人工审计指南](../../theories/becoming/HUMAN-AUDIT-GUIDE.zh.md) | 给独立研究者的 1 小时可运行核验路径（[英文版](../../theories/becoming/HUMAN-AUDIT-GUIDE.md)）：回执审计、单主张追踪、运行时与 `B1`–`B5` 失效 | 约 1 小时审计 |
| [一页](../../theories/becoming/ONE-PAGE.zh.md) | 全论最短一层：三问切入、三项具体展示、四种模式、确立程度与生生伦理 | 约 {{time:theories/becoming/ONE-PAGE.zh.md}} |
| [用途](../../theories/becoming/USES.zh.md) | 5 分钟导读与逐个领域：今天能用它做什么，各部分看到了多远 | 约 {{time:theories/becoming/USES.zh.md}} |
| [实例](../../theories/becoming/USES-EXAMPLES.zh.md) | 每个领域具体工作单与拟制案例，标明前提与失效边界 | 约 {{time:theories/becoming/USES-EXAMPLES.zh.md}} |
| [总览](../../theories/becoming/THE-THEORY-OF-BECOMING.zh.md) | 全论的一小时层，按八章顺序展开 | 约 {{time:theories/becoming/THE-THEORY-OF-BECOMING.zh.md}} |
| [开篇](../../theories/becoming/OPENING.zh.md) | 作者第一人称写下的信念与动机（[英文原文](../../theories/becoming/OPENING.md)） | 正文约 {{time:opening-zh}}，注释另计 |
| [八章](../../theories/becoming/chapters/README.md) | 各章正文，诸结果的所属之处；除第六章外为英文 | 每章约 {{time:chapters}} |
| [古文（第六章）](../../theories/becoming/chapters/06-CLASSICAL-TEXTS.md) | 从古文读出文法，检验它，记下分歧；中文 | 约 {{time:theories/becoming/chapters/06-CLASSICAL-TEXTS.md}} |
| [检验](../../TESTS.zh.md) | 冻结的检验，按论题计数并按结局排列，未通过者在前（[全表](../../TESTS.md)为英文） | 约 {{time:TESTS.zh.md}} |
| [对照表](../../theories/becoming/results/atlas/CROSSWALK.zh.md) | 早先理论文件夹与各思想领域在本论中的对照，附图、计数与各组一览 | 约 {{time:theories/becoming/results/atlas/CROSSWALK.zh.md}} |
| [理论图](../../theories/becoming/results/THEORY-GRAPH.md) | 概念、结果、模块、文本与各章连接（英文；各章一览有[中文版](../../theories/becoming/results/THEORY-GRAPH.zh.md)，约 {{time:theories/becoming/results/THEORY-GRAPH.zh.md}}） | 约 {{time:theories/becoming/results/THEORY-GRAPH.zh.md}} |
| [怎样长成](../../theories/LINEAGE.zh.md) | 本论怎样从更早的文字与理论文件夹长成 | {{stated:theories/LINEAGE.zh.md}} |
| [术语表](../../GLOSSARY.zh.md) | 每个词的一义与其所属之处 | 约 {{time:GLOSSARY.zh.md}} |
| [审查包](../../theories/becoming/review/README.zh.md) | 给审读者的材料与问题；古文、佛学两份与重新归类的编码手册为中文 | 封面约 {{time:theories/becoming/review/README.zh.md}} |

**语言。** 除第六章、古文与佛学两份审查材料及重新归类的编码手册外，各章、记录、检验与理论图都是英文（理论图的各章一览有中文版）。各译本的文义以英文版为准。
