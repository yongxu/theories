<!-- 中文首页模板（2026 年 11 月 25 日依收敛全图升级并与 _process/navigation/README-FIRST-SCREEN.md 对齐：所有仓库库存计数经由 live_metrics.py 动态填充，零手写模块／定理／运行时总数；历史修订记录保留于 git）。README.zh.md 由 tools/research/zh_fronts.py 依此生成（make research-render）。全文 AI 写成，改动请改此文件。 -->

# 生灭变化之论

{{nav}}

*首屏约 {{time:screen}}，全页约 {{time:page}}；各入口另注耗时。*

*AI 依英文首页写成；若有出入，以所链接之处为准。*

> **什么在维系它继续？哪些变化能到达决策？何时还能改变结果？**

**这是什么。** 经机器核验的关系展开地图，刻画过程如何形成、持续、适应与终结——以 **Lean 4 形式化证明为核心**，分三层协同（[方向页](../../_process/DIRECTION.md)）：**耦合适应系统对齐理论**、**Lean 4 前提与反例账簿**，以及**与动力学并立的智慧与生生伦理**。

这项工作借助 AI 做成，除另有说明外读法皆出自 AI；主持者读过其中重要部分，尚无独立的人工审查记录（[审查包](../../theories/becoming/review/README.zh.md)）。

**先报一处失效，并列一例证明。** 在本地神经压力实验室（[`B1`–`B5`](../../experiments/neural-alignment-stress-lab/RESULTS.md)，`20` 种子），即便**全守卫控制器**在相关评判漂移下仍崩塌 **`10/20`（`50%`）**，长滞后下崩塌 `9/20`（`B5` 新种子 `0.20`）；`B5` 预登记 `11` 项预测有 `4` 项未通过（`b5_controls.py` 事后匹配否决率随机否决在 `1/20` 处追平 `M9_anchor_aliased_1.0`）；粉甲虫 `UE31b` 迫使我们收窄旧论题，`MQ3` 在 `113` 组鱼群仅 `0/4`（[`TESTS.zh.md`](../../TESTS.zh.md)）。并列一例证明：在六单位储备对象上（[`SeamLoop.recognition_backedge_witness`](../../experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SeamLoop.lean#L775-L826)），读储备监视器第 `1` 步证伪并付切换成本 `2` 永保底线，可靠仅观监视器至第 `3` 步所见全同，仍在未决中塌至 `0`。

**四项贡献，各锚定一处：**

1. **无需守护者的账簿（[规范地图](../../theories/becoming/CANONICAL-MAP.zh.md#quick-tour)）：** `{{lean:closure_modules}}` 个 Lean `{{lean:toolchain}}` 闭包模块（`{{lean:core_modules}}` 核心、`{{lean:theorems}}` 定理、`{{lean:axioms}}` 非空 authored 核心公理）、`{{periphery:total}}` 隔离外围模块（`{{periphery:mathlib}}` Mathlib + `{{periphery:non_mathlib}}` 非 Mathlib）、[{{count:registered}} 项已登记结果](../../RESULTS.md)中 {{count:recorded-checked}} 项，及 `{{atlas:dynamics}}` 种动态。单项重述既有结果（[已知结果](../../theories/becoming/chapters/08-METHOD.md#known-results)），贡献在于以精确前提与反模型（`SharpnessSuite`）收归人人可核验的账簿。
2. **看清隐蔽崩塌（[一页](../../theories/becoming/ONE-PAGE.zh.md)，约 {{time:theories/becoming/ONE-PAGE.zh.md}}）：** 四种模式——同显藏异途（纤维分裂）、观察赛流失余裕（节律—余裕时钟）、双互补证人方可捕的隐患（异或准入），以及有限通过日志永不证成永恒前提。
3. **面向 AI 对齐（[对齐基础](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md)）：** 超越固定价值，转向[这样一种对齐：人与 AI 赖以延续的，始终及时地对他们怎样一同选择造成差别；塑造他们怎样选择，也不成为他们为之而选的](../../GOALS.md#generative-alignment)——配 `{{runtime:checks}}` 项诊断与 Ville 审计器（[守卫运行时](../../experiments/guarded-alignment-runtime/README.md)，`-O` 下 `{{runtime:tests}}` 项测试，风格化规约，非日志认证）及先报失效压力壁。
4. **面向共同生活中的锁定（[为何重要与共同生活中的锁定](../../theories/becoming/USES.zh.md#why-this-matters)）：** 五种已核验机制（闭合捕获对联合过耗、表演性合规、因果锥下游盲区与余裕、贪婪筛选对互补准入、静态配额对可撤回交接），仅作可错辨认（[规则 2](../../AGENTS.md#what-to-work-on)），不对具名机构作裁断。生灭变化之外没有应当；在至少有一立场与一形成下，任何可满足纯动力学律都不蕴涵无外关切（`not_entails`），生生伦理与[智慧对照表](../../theories/becoming/results/atlas/CROSSWALK.zh.md)与动力学并立。

| 确立程度 | 范围 | 所在 |
|---|---|---|
| **已证（`0` 公理核心）** | `{{lean:theorems}}` 条条件定理与反模型；仅限逻辑 | [规范地图](../../theories/becoming/CANONICAL-MAP.zh.md) |
| **已证（应用外围）** | `{{periphery:total}}` 隔离模块（`{{periphery:mathlib}}` Mathlib + `{{periphery:non_mathlib}}` 非 Mathlib） | [对齐基础](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) |
| **已检（先报失效）** | 指明论题 {{tests:total}} 项冻结检验已跑 {{tests:ran}} 项（未过 {{tests:failed}}、混合 {{tests:mixed}}、通过 {{tests:passed}}、其他 {{tests:other}}；未跑 {{tests:unrun}}）+ 神经压力实验室 | [检验](../../TESTS.zh.md) · [压力实验室](../../experiments/neural-alignment-stress-lab/RESULTS.md) |
| **提议与未决** | 生生伦理（`not_entails`）、`{{atlas:crosswalk}}` 智慧对照、部署 LLM 检验、独立人工审读 | [一页](../../theories/becoming/ONE-PAGE.zh.md) · [未决问题](../../OPEN-QUESTIONS.md) |

**选路阅读：** **好奇（5–15 分钟）：** [为何重要](../../theories/becoming/USES.zh.md#why-this-matters) · [一页](../../theories/becoming/ONE-PAGE.zh.md) · [开篇](../../theories/becoming/OPENING.zh.md)，由 AI 译自英文版（正文约 {{time:opening-zh}}） | **AI 对齐（10–30 分钟）：** [对齐基础](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) · [评判者工作单](../../theories/becoming/USES-EXAMPLES.zh.md#the-judge-in-a-training-loop) · [守卫运行时](../../experiments/guarded-alignment-runtime/README.md) | **制度社会（5–20 分钟）：** [共同生活中的锁定](../../theories/becoming/USES.zh.md#locks-in-shared-life) · [公共机构拟制案例](../../theories/becoming/USES-EXAMPLES.zh.md#public-agency-platform-renewal) | **形式核验（15–60 分钟）：** [规范地图](../../theories/becoming/CANONICAL-MAP.zh.md#quick-tour)（英文约 {{time:theories/becoming/CANONICAL-MAP.md}}） · [1 小时审计指南](../../theories/becoming/HUMAN-AUDIT-GUIDE.zh.md) · [复核证明](../../MAP.md#check-the-proofs-yourself) · [可搜索的读者网站](https://yongxu.github.io/theories/)

![隐蔽崩塌四种模式：纤维分裂、节律余裕赛跑、异或互补证人，及有限日志不证成永恒前提](../../theories/becoming/results/four-intuitions.zh.svg)

*[隐蔽崩塌四种模式](../../theories/becoming/ONE-PAGE.zh.md)（[英文图](../../theories/becoming/results/four-intuitions.svg)）。[核验架构图](../../theories/becoming/CANONICAL-MAP.zh.md#quick-tour)与[五桥 SeamLoop 见证图](../../theories/becoming/CANONICAL-MAP.zh.md#connected-result)见规范地图；[地形](../../theories/becoming/results/atlas/TERRAIN.md)见图集；[章间图](../../theories/becoming/results/THEORY-GRAPH.md)见理论图。*

## 从哪里读起

| 入口 | 是什么 | 读多久 |
|---|---|---|
| [规范地图](../../theories/becoming/CANONICAL-MAP.zh.md) | 全图单页综合（[英文版](../../theories/becoming/CANONICAL-MAP.md)）：零公理核心、`{{periphery:total}}` 个隔离外围模块、实时仓库总账、压力边界与 `not_entails` 防火墙 | 英文约 {{time:theories/becoming/CANONICAL-MAP.md}} |
| [对齐基础](../../theories/becoming/ALIGNMENT-FOUNDATION.zh.md) | 面向 AI 对齐的三项诚实主张（[英文版](../../theories/becoming/ALIGNMENT-FOUNDATION.md)）：先报失效之壁、八个真实流水线问题与 `{{runtime:checks}}` 项[守卫对齐运行时](../../experiments/guarded-alignment-runtime/README.md)诊断 | 专题入口 |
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
| [理论图](../../theories/becoming/results/THEORY-GRAPH.md) | 概念、结果、模块、文本与各章连接（英文；各章一览有[中文版](../../theories/becoming/results/THEORY-GRAPH.zh.md)，约 {{time:theories/becoming/results/THEORY-GRAPH.zh.md}}） | 约 {{time:theories/becoming/results/THEORY-GRAPH.md}} |
| [怎样长成](../../theories/LINEAGE.zh.md) | 本论怎样从更早的文字与理论文件夹长成 | {{stated:theories/LINEAGE.zh.md}} |
| [术语表](../../GLOSSARY.zh.md) | 每个词的一义与其所属之处 | 约 {{time:GLOSSARY.zh.md}} |
| [审查包](../../theories/becoming/review/README.zh.md) | 给审读者的材料与问题；古文、佛学两份与重新归类的编码手册为中文 | 封面约 {{time:theories/becoming/review/README.zh.md}} |

**语言。** 除第六章、古文与佛学两份审查材料及重新归类的编码手册外，各章、记录、检验与理论图都是英文（理论图的各章一览有中文版）。各中文版由 AI 译自英文；义以英文版为准。
