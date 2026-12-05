<!-- 中文首页模板（2026 年 12 月 4 日收束为「见道 · 一脉、三域、二不推、一公面」二维骨架与 18 项标准术语，与 _process/navigation/README-FIRST-SCREEN.md 对齐：所有仓库库存计数经由 live_metrics.py 动态填充，零手写模块／定理／运行时总数；历史修订记录保留于 git）。README.zh.md 由 tools/research/zh_fronts.py 依此生成（make research-render）。改动请改此文件。 -->

# 见道

{{nav}}

> 见道 · 一脉、三域（`理 ⊢` · `用 ▷` · `向〔生〕 ∅_dyn`）、二不推（`验 ⊭` · `独 ⊭`），贯以 `公`（`⇄`）——打破自盲吸锁与人机对齐的可核验公共地图。

*首屏约 {{time:screen}}，全页约 {{time:page}}；各入口另注耗时。*

> **什么在维系它继续？哪些变化能到达决策？何时还能改变结果？**

**这是什么。** 一个系统怎样才能及时看出，自己的选择正在耗尽赖以延续的条件，并来得及改变做法？我们以**见道（Seeing the Way）**为立意，跨语言、跨学科测绘**道理（wisdom）**。**Lean 4 形式核**证明了延续、盲区、耗竭与协同在给定关系模型中如何发生；是否符合现实前提，则需在各情境中接受经验检验（[项目方向](../../_process/DIRECTION.md) · [18 项标准术语](../../TERMINOLOGY.md)）。凡能延续者，皆由周围诸过程层层再生而成；而任何选择只能对进入它所读信号的变化作出反应。当维系它的条件落在读取范围之外，或规则只按已经偏好的份额自我重设，系统就会锁入**自盲吸锁**（旧称*元吸引子*）并耗竭基底直至崩塌，除非损失足够早地通过开放接口传回规则。

**整体骨架——一脉、三域、二不推，贯以公（横跨动力学内组合三阶 `本 · 影 · 构`，依赖解耦为`零公理核 Init` 与`算析拓域 Mathlib`，废除「外围」旧称）：**

- **理（形式推演，`⊢`）— [形式数学核](../../theories/becoming/KERNEL.zh.md)（约 {{time:theories/becoming/KERNEL.zh.md}}）：** 关系素核（`Becoming.Kernel.*` 位于 {{lean:kernel_modules}} 个纯 `Init` 零公理模块、{{lean:closure_modules}} 闭包 / {{lean:core_modules}} 核心模块、Lean `{{lean:toolchain}}` 核验 {{lean:theorems}} 条定理、{{lean:axioms}} 条核心公理）与 {{periphery:total}} 个算析拓域模块（{{periphery:mathlib}} 个 Mathlib、{{periphery:non_mathlib}} 个非 Mathlib，含操作算核 `OperationalSpace` 基范数 DPI、Donsker–Varadhan、Willems 小增益、任意有限维混态 Barnum 广播充要条件、`ConstructiveSynthesis`、`LayerJoins`、`UmegakiDPI`、`FrontierB.PostQuantumUniversality`〔`CQSeq`、Tsirelson `2√2` 对 `4`〕、`CausalSpaceProjection`〔`RenouNetwork`、`ComplexNecessity`〕、`OpenFrontier`、`ResourceSpectrum`、`CausalFlowPhysics`、`AlgebraicCancellation` 与 `LinearBlankets`），并接轨道 3 [`DaoliUCIC`](../../experiments/integrated-correction/general-framework/generative-basis/lean/daoli-ucic-metatheory/DaoliUCIC.lean) 与 [`daoli-wasm`](../../daoli-wasm/README.md)（微核模糊矩阵 [`FIVE-PLANE-INVARIANT-MATRIX.md`](../../experiments/daoli-kernel-verification/FIVE-PLANE-INVARIANT-MATRIX.md) 因 1 项 Lean 预言机兼容发现记录 `Strict suite status: FAIL`）。[已知结果](../../theories/becoming/chapters/08-METHOD.md#known-results) · [一页](../../theories/becoming/ONE-PAGE.zh.md)（约 {{time:theories/becoming/ONE-PAGE.zh.md}}） · [道理总图](../../theories/becoming/topics/CANONICAL-MAP.zh.md#quick-tour)。
- **一不推 · 验（模世之界，`验 ⊭`；[规则 2](../../AGENTS.md#what-to-work-on) · [`TESTS.zh.md`](../../TESTS.zh.md)）：** 有限通过日志只能证伪违约或保持未决，永不证成现实系统永恒满足模型前提。指明论题的 {{tests:total}} 项冻结检验已跑 {{tests:ran}} 项（未过 {{tests:failed}}、混合 {{tests:mixed}}、通过 {{tests:passed}}、其他 {{tests:other}}；未跑 {{tests:unrun}}，见 [`TESTS.zh.md`](../../TESTS.zh.md)），神经试界场（[`B1`–`B5`](../../experiments/neural-alignment-stress-lab/RESULTS.md)）亦在相关漂移、长滞后、高学习率与严重混叠下击穿受护控制器。
- **用（实证与工程，`▷`）— [对齐基础](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) · 对齐护轨器（[`tools/daoli.py`](../../tools/daoli.py)）：** 让*智能*拥有*智慧*的选择结构。我们研究[这样一种对齐：人与 AI 赖以延续的，始终及时地对他们怎样一同选择造成差别；塑造他们怎样选择，也不成为他们为之而选的](../../GOALS.md#generative-alignment)，以开放接口、提交后实时重读、互补证人、未预告挑战、切换后余裕与可撤回交接落地，并提供 `{{runtime:checks}}` 项检查、`-O` 下 `{{runtime:tests}}` 项测试的[对齐护轨器](../../experiments/guarded-alignment-runtime/README.md)（[已登记 {{count:registered}} 项结果](../../RESULTS.md)中 {{count:recorded-checked}} 项已核验）。
- **二不推 · 独（律义之界，`律 ⊭ 义`；`ParamIndep` / `not_entails`）：** 不随评价参数变化的动力学律，只要在某处成立且某评价命题在同动力学反参数下不成立，就永不蕴涵该命题（`not_entails`，[第七章 §1](../../theories/becoming/chapters/07-SIGNIFICANCE.md#r-what-the-dynamics-leave-open)）；存储中规范条目硬锁零 `lean_anchors`。
- **向〔生〕（开放伦理立向，`∅_dyn`）— [`THEWAY.md`](../../THEWAY.md) · [开篇](../../theories/becoming/topics/OPENING.zh.md)（正文约 {{time:opening-zh}}）：** **生生**伦理（[`THEWAY.md`](../../THEWAY.md) 为作者未删改的开放伦理立向随笔，隔着 `ParamIndep.not_entails` 与动力学并立、零 `lean_anchors`——是一项开放的伦理提议，非数学定理或玄学）：生灭变化之外没有应当，是非在其中形成，形成于人与 AI 之中。公开计入单向损失（[不变之步](../../theories/becoming/chapters/07-SIGNIFICANCE.md#step)）并为生命（AI 在其中）保持未来敞开，置于动力学之旁，不藏脚注、不偷渡为定理。
- **公（公共桥面，`⇄`）— [道理地图](../../theories/becoming/daoli/THE-MAP-OF-WISDOM.zh.md) · [道理罗塞塔](../../theories/becoming/daoli/DAOLI-ROSETTA.zh.md) · [道理简核](../../theories/becoming/daoli/WISDOM-KERNEL.zh.md)：** 按 **`Lean 签名 ≻ 受控中英 ≻ 极简字与古典对照`** 次序并置 `{{atlas:crosswalk}}` 条智慧传统试读与 {{atlas:dynamics}} 种动态，在无需执宰者（`无主 / 自协`）的公共桥面上协同复核。（动态态势闭环：`见理 → 验实 → 立向 ↔ 构用 → 通公`；十秒口头简述：`图（理·用） · 向〔生〕 · 公`。）

![隐蔽崩塌四种模式：纤维分裂、节律余裕赛跑、异或互补证人，及有限日志不证成永恒前提](../../theories/becoming/results/four-intuitions.zh.svg)

**一起探索、使用和贡献。** [道理属于所有人。](../../COMMONS.md) 先读[《见道：一页》](../../theories/becoming/ONE-PAGE.zh.md)，运行 `python3 -B tools/daoli.py diagnose ecological_fishery_mussel_bed`，查阅[1 小时审计指南](../../theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md)、[复核证明](../../MAP.md#check-the-proofs-yourself)、[论文集](../../papers/README.md)、[为何重要](../../theories/becoming/topics/USES.zh.md#why-this-matters)、[开放问题](../../OPEN-QUESTIONS.md) · [可搜索的读者网站](https://yongxu.github.io/theories/)，或 [fork 仓库](https://github.com/yongxu/theories/fork)并从[第一次贡献](../../_process/RESULT-WORKFLOW.md#bringing-a-first-contribution)提交 [pull request](https://github.com/yongxu/theories/compare)。

## 从哪里读起

[几条道理，各自的证明与限度（英文）](../../README.md#some-wisdoms-each-with-its-proof-and-its-limit)从一个调节问题说起：在离散时间线性模型中，若闭环与外部系统满足多项式非共振条件，则对每种耦合都存在零误差轨道，当且仅当控制器携带外部系统的内模。轨道的存在性与系统是否收敛到它，是两个问题。文中也给出共同取用、预警和旧信号的例子。

| 入口 | 是什么 | 读多久 |
|---|---|---|
| [形式数学核](../../theories/becoming/KERNEL.zh.md) | 关系怎样组合，经典与量子模型怎样共用同一条定理，以及怎样构造策略、检验边界。[英文版](../../theories/becoming/KERNEL.md) | 约 {{time:theories/becoming/KERNEL.zh.md}} |
| [道理总图](../../theories/becoming/topics/CANONICAL-MAP.zh.md) | 跨关系、概率与非对易算子代数三层语义的统一初读综合（[英文版](../../theories/becoming/topics/CANONICAL-MAP.md)）：核心问题、五桥见证、智慧与生生及仓库总账 | 英文约 {{time:theories/becoming/topics/CANONICAL-MAP.md}} |
| [对齐基础](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) | 固定价值对齐的组合式替代架构（[英文版](../../theories/becoming/ALIGNMENT-FOUNDATION.md)）：八个流水线诊断问题、建设性设计原则、`{{runtime:checks}}` 项[对齐护轨器](../../experiments/guarded-alignment-runtime/README.md)与试界场极限 | 专题入口 |
| [人工审计指南](../../theories/becoming/topics/HUMAN-AUDIT-GUIDE.zh.md) | 给独立研究者的 1 小时可运行核验路径（[英文版](../../theories/becoming/topics/HUMAN-AUDIT-GUIDE.md)）：验凭审计、单主张追踪、护轨器与 `B1`–`B5` 失效 | 约 1 小时审计 |
| [一页](../../theories/becoming/ONE-PAGE.zh.md) | 全论最短一页：二维骨架、三问切入、三项具体展示、四种模式与生生伦理 | 约 {{time:theories/becoming/ONE-PAGE.zh.md}} |
| [用途](../../theories/becoming/topics/USES.zh.md) | 5 分钟导读与逐个领域：今天能用它做什么，各部分看到了多远 | 约 {{time:theories/becoming/topics/USES.zh.md}} |
| [实例](../../theories/becoming/topics/USES-EXAMPLES.zh.md) | 每个领域具体工作单与拟制案例，标明前提与失效边界 | 约 {{time:theories/becoming/topics/USES-EXAMPLES.zh.md}} |
| [总览](../../theories/becoming/topics/THE-THEORY-OF-BECOMING.zh.md) | 全论的一小时层，按八章顺序展开 | 约 {{time:theories/becoming/topics/THE-THEORY-OF-BECOMING.zh.md}} |
| [开篇](../../theories/becoming/topics/OPENING.zh.md) | 作者第一人称写下的信念与动机（[英文原文](../../theories/becoming/topics/OPENING.md)） | 正文约 {{time:opening-zh}}，注释另计 |
| [八章](../../theories/becoming/chapters/README.md) | 各章正文，诸结果的所属之处；除第六章外为英文 | 每章约 {{time:chapters}} |
| [古文（第六章）](../../theories/becoming/chapters/06-CLASSICAL-TEXTS.md) | 从古文读出文法，检验它，记下分歧；中文 | 约 {{time:theories/becoming/chapters/06-CLASSICAL-TEXTS.md}} |
| [检验](../../TESTS.zh.md) | 冻结的检验，按论题计数并按结局排列，未通过者在前（[全表](../../TESTS.md)为英文） | 约 {{time:TESTS.zh.md}} |
| [对照表](../../theories/becoming/results/atlas/CROSSWALK.zh.md) | 早先理论文件夹与各思想领域在本论中的对照，附图、计数与各组一览 | 约 {{time:theories/becoming/results/atlas/CROSSWALK.zh.md}} |
| [理论图](../../theories/becoming/results/THEORY-GRAPH.md) | 概念、结果、模块、文本与各章连接（英文；各章一览有[中文版](../../theories/becoming/results/THEORY-GRAPH.zh.md)，约 {{time:theories/becoming/results/THEORY-GRAPH.zh.md}}） | 约 {{time:theories/becoming/results/THEORY-GRAPH.zh.md}} |
| [怎样长成](../../theories/LINEAGE.zh.md) | 本论怎样从更早的文字与理论文件夹长成 | {{stated:theories/LINEAGE.zh.md}} |
| [术语表](../../GLOSSARY.zh.md) | 每个词的一义与其所属之处（含 [18 项标准术语总表](../../TERMINOLOGY.md)） | 约 {{time:GLOSSARY.zh.md}} |
| [审查包](../../theories/becoming/review/README.zh.md) | 给审读者的材料与问题；古文、佛学两份与重新归类的编码手册为中文 | 封面约 {{time:theories/becoming/review/README.zh.md}} |

**语言。** 除第六章、古文与佛学两份审查材料及重新归类的编码手册外，各章、记录、检验与理论图都是英文（理论图的各章一览有中文版）。各译本的文义以英文版为准。
