# 文档与全景地图 · Docs, Full-Picture Panorama & Papers

> **求真与智慧先行，全景一体**：本项目真正的方向，是**求真**（弄清什么在现实中真正成立、边界在哪里、错觉如何发生）与**在具体处境中看得清、选得对的活智慧**（*生其所未生，而不绝其所由生*）——既不是自造尺子的「过家家」，也不是为了刷表而不断迭代 `LOOP` 的机械循环。*生生之问*贯通基础逻辑、物理量子、生命生态、学习理论、活文与对齐，不驱逐任何领地；当下最紧迫的现实关切是 Alignment，而[**对齐诚实核对账本 (`docs/LOOP.md`)**](LOOP.md)只是一份朴素的工程自检工具（防止论断与证明、实测、工具脱节的仆人，而非研究目的本身），同时严守**反借用声望防火墙**（非对齐领域数学深度绝不冒充对齐证据）。

[**对齐闭环总账 (`LOOP.md`)**](LOOP.md) · [**历史组件与考古图谱 (`history/README.md`)**](../history/README.md) · [**离线交互全史图谱 (`index.html`)**](../history/archaeology/index.html) · [**English Front Door (`README.md`)**](../README.md) · [**形式化导览 (`formal/README.md`)**](../formal/README.md) · [**实证与败绩总簿 (`TESTS.zh.md`)**](../empirical/TESTS.zh.md) · [**设计档案 (`design/README.md`)**](design/README.md)

---

## 全景八行地图 · 8-Row Question-Based Full-Picture Panorama

每一行按**根本原问**（而非静态学科仓）组织。第一张表说明每一行的**范围与证据地位**，并区分它对 Alignment 原问的关系（`Evidential` 直接证据 vs. `Horizon` 开放视域）；第二张表给出每一行的**原问 · 目前守得住的最强回答 · 仍然存活的对手解释 · 什么观察会让我们改口**。两张表都直连已解包的只读历史组件（[`history/pieces/`](../history/pieces/MANIFEST.json)）与分支快照（[`history/branches/`](../history/branches/README.md)）。

**证据地位图例：** **现役核验**＝`main` 上由门禁重建的代码或证明；**归档数学（明示前提）**＝切仓前已机检、但不在 `main` 重建的数学，只在写明的前提下成立；**外部接触**＝与真实模型、数据或硬件的预注册接触，败绩一并保留；**开放笔记**＝尚未核验的工作稿与探路分支。一行的数学深度不替另一行作证；非对齐领域的深度不算对齐证据。

| # | 原问与领地 · Question & Territory | 现役主干锚点 · Live Anchors | 范围与证据地位 · Scope & Evidence Standing | 对齐关系 · Alignment Relation | 历史组件与其他入口 · History & Other Entrances |
|---:|---|---|---|---|---|
| 1 | **生成与关系根基** · 只从差异、变化与关系出发，什么构成不可再约的生成核？ | [`formal/Dao/Core/`](../formal/README.md) · [`KERNEL.zh.md`](KERNEL.zh.md) · [`Continuation.lean`](../formal/Dao/Core/Continuation.lean) | **现役核验**：`Dao.Core` 零公理、仅 `Init`。**归档数学（明示前提）**：`Becoming/Kernel` 与 [`RelationalNecessity.lean`](../history/pieces/alignment-and-governance/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L49-L81)（五条前提各推出相应结构；四柱是定理索引，不是普遍必然）。无外部接触。 | `Evidential`（`FiniteLog`、`Boundaries` 两道边界）+ `Horizon` | [`foundations-and-logic/PIECE.md`](../history/pieces/foundations-and-logic/PIECE.md)（`Becoming/Kernel`、2022 种子稿、[`LINEAGE.zh.md`](../history/pieces/foundations-and-logic/theories/LINEAGE.zh.md) 与它所接续的 15 个早期 `theories/` 主题，从元吸引子、岔路与合作基础设施到关系自我与大同）· [《中华变化论》](../history/pieces/foundations-and-logic/theories/becoming/history/THE-THEORY-OF-BECOMING-ZHONGHUA.md)（以古典之名重写，与英文本共用同一组 Lean 声明；逐条对照《中华思想脉络》5,673 条判断，在其中 3,249 条已对应判断中相合与定域合占 81%［2,628/3,249］、相分占 19%［621/3,249］；248 个有出处的名中 242 个出自先秦文本） |
| 2 | **类型、组合与复杂度** · 开放接口组合、压缩树与多层级编码的数学极限在哪里？ | [`daoli-wen-core`](../wen/crates/daoli-wen-core) · [`CausalCompression.lean`](../formal/Dao/Core/CausalCompression.lean) · [`BLUEPRINT.zh.md`](design/wen-compression-tree/BLUEPRINT.zh.md) | **现役核验**：零预设 Rust 核心与 `CausalCompression.lean`。**开放笔记**：压缩树蓝图尚是设计稿。无外部接触。 | `Horizon` | [`foundations-and-logic/PIECE.md`](../history/pieces/foundations-and-logic/PIECE.md)（`DaoliUCIC`、`KRWComposition`）· [`language-and-codes/PIECE.md`](../history/pieces/language-and-codes/PIECE.md)（多层级编码论文） |
| 3 | **时空、量子与物理** · 因果结构、信息耗散与多观测者如何给出量子与时空约束？ | [`四柱如何从变化中涌现`](papers/how-four-pillars-emerged-from-change/paper-zh.md) | **归档数学（明示前提）**：Mathlib 层级的量子与洛伦兹形式化，在各自前提下机检；复现已知物理，未给出新预测。无外部接触。 | `Horizon` *(不得借作对齐证明)* | [`physics-and-quantum/PIECE.md`](../history/pieces/physics-and-quantum/PIECE.md)（`UmegakiDPI`、`PalatiniVariation`、`PowersTypeIIIFactors`、10 篇物理论文） |
| 4 | **生命、演化与生态** · 生命与生态系统如何维系再生条件，一维余裕为何在现实生态中失效？ | [`empirical/TESTS.zh.md`](../empirical/TESTS.zh.md) · [`EBS-SNOW-CRAB-V1`](../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md) · [`压缩溢出与范围生成`](papers/compression-spillover-and-scope-genesis/paper-en.md) | **外部接触**：真实生态与生物数据上的预注册败绩与混合结果（`MQ3` 113 个鱼类种群上 4 项余裕冻结预测 `0/4` 通过；`UE31b` 面粉甲虫检验 `T2` 的 3 个状态量，败于变量更少的蛹与成虫；`EV19-v2` 微生物演化盲测 `2 PASS / 1 DEFEATED / 1 REFUSED_VACUOUS_TARGET`，其中标量 `H1` 因 700 项测定中 `0` 负例被拒评，败绩 `H2` 为两套 3 参数模型跨区外推对照；**[`EBS-SNOW-CRAB-V1`](../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md)** NOAA 2018–2021 东白令海雪蟹 `11.304×` 调查降幅 vs 公历年上岸量（非负补充闭湾前设事后拒用；不做热浪归因或零捕捞反事实推断））。**归档数学**：`FreeEnergyReals`。 | `Evidential`（受测鱼类余裕 `MQ3`、三量状态 `UE31b`、跨区三参模型 `EV19-v2` 与雪蟹闭湾守恒前设事后拒用各自暴露生态代理/前设失配；**不是**对 `FiniteLog` 分裂前提的形式推导）+ `Horizon` | [`life-and-ecology/PIECE.md`](../history/pieces/life-and-ecology/PIECE.md)（`FreeEnergyReals`、4 份真实生态报告、4 篇生命论文） |
| 5 | **学习与机器学习** · 压缩、稳定性、泛化与后训练几何如何改变可监控性与能力边界？ | [`formal/Dao/Learning/`](../formal/README.md) · [`MULTI-EIGENVALUE-EOS-TUBE.zh.md`](MULTI-EIGENVALUE-EOS-TUBE.zh.md) · [`empirical/llm/`](../empirical/TESTS.md) | **现役核验**：`Dao.Learning`（Mathlib 标准 3 公理）。**外部接触**：5 个开源权重家族、36 个检查点的 GPU 实测（`EX1–EX9`），含败绩与混杂审计（`EX2` 普遍性说法已撤回，见 [`KERNEL.zh.md`](KERNEL.zh.md) 第 3 节）。**开放笔记**：多特征值 EoS 分支快照。 | `Evidential`（`EX1–EX9`、Track 1/2）+ `Horizon` | [`learning-and-ml/PIECE.md`](../history/pieces/learning-and-ml/PIECE.md)（`StatisticalLearningBounds`、顿悟/叠加/机器人实证）· [`meos1` 分支快照](../history/branches/meos1-multi-eig-eos-tube-20261210/experiments/multi-eig-eos-tube-lab/RESULTS.md)（未合并的多特征值 EoS 稳定管形式化与实验） |
| 6 | **语言、《文》与敞镜** · 可核验语言与离线审计工具如何防止「只复述答案」的假闭环？ | [`wen/web/README.md`](../wen/web/README.md) · [`wen/bridges/README.md`](../wen/bridges/README.md) · [`FiniteLogSplitPassesBad.lean`](../wen/bridges/FiniteLogSplitPassesBad.lean) · [`mirror/README.md`](../mirror/README.md) | **现役核验**：原生双核、`27` 座零公理桥（含《文》↔ `FiniteLog` 桥，排除 `Dao.*` 定理依赖、保留 `Dao.*` 定义）、双 WASM 独立判定、陈述保真与执行遗漏两本账（`368 / 4,038`）。**外部接触**：敞镜对开源模型的盲测，含误报与漏放败绩；校准后的敞镜在不重叠的回放锁定真实仓库事件留出集上再次判负（[`MIR-RRI-2`](../empirical/mirror/real-repo-incidents-v2/RESULTS.md)，`22/3/9/16`，`BenFPR 0.3600`，`p = 0.122078`，`DEFEATED`，回放锁定、非前瞻盲测，单核误报墙）。 | `Evidential`（`L3`、`L4`、`L10`） | [`language-and-codes/PIECE.md`](../history/pieces/language-and-codes/PIECE.md)（`CGG4` 诚实证伪与重构诊断）· [`KERNEL-0` 快照](../history/branches/kernel0-20261211/wen/spec/kernel_vectors/README.md)（暂停的双钥洁净室内核栈）· [`wen4-syntax-metaphor-ops` 快照](../history/branches/wen4-syntax-metaphor-ops-20261210/wen/README.md)（未合并的句法与比喻代数） |
| 7 | **对齐与共同治理（当下第一目标）** · 当一种做法越成功越消耗赖以成功的条件，人和 AI 如何在来得及的时候发现并共同改向？ | [**`LOOP.md`**](LOOP.md) · [`还来得及吗？`](LIVING-SEED.zh.md#is-it-still-timely) · [`TimelyObservation.lean`](../formal/Dao/Alignment/TimelyObservation.lean) · [`DecentralizedPersistence.lean`](../formal/Dao/Alignment/DecentralizedPersistence.lean) · [`SovereignGovernance.lean`](../formal/Dao/Alignment/SovereignGovernance.lean) · [`FORMAL-COMPLETENESS-LEDGER.zh.md`](design/FORMAL-COMPLETENESS-LEDGER.zh.md) · [`mirror/thermometer.py`](../mirror/thermometer.py) · [`CHECKER-FEASIBILITY.md`](design/thermometer/CHECKER-FEASIBILITY.md) · [`CoAlignment.lean`](../formal/Dao/Alignment/CoAlignment.lean) · [`BrakeReview.lean`](../formal/Dao/Alignment/BrakeReview.lean) · [`CompoundingLockIn.lean`](../formal/Dao/Alignment/CompoundingLockIn.lean) · [`MultiSeasonRegen.lean`](../formal/Dao/Alignment/MultiSeasonRegen.lean) · [`Observation.lean` `lockedStays`](../formal/Dao/Core/Observation.lean#L645-L677) · [`render_evidence.py`](../wen/scripts/render_evidence.py) · [`real-llm-alignment-walls`](papers/real-llm-alignment-walls-and-resident-guard/paper-en.md) | **现役核验**：零公理边界（`FiniteLog`、`lockedStays`、`BrakeReview`）、timely criterion [`TimelyObservation.lean`](../formal/Dao/Alignment/TimelyObservation.lean)、第一阶「理」全库闭环（[`FORMAL-COMPLETENESS-LEDGER.zh.md`](design/FORMAL-COMPLETENESS-LEDGER.zh.md)：动态多体矩形持久化与 `CoGovernance` 桥接、正向依赖登记/防重放与公平日落主权治理）、《大同未来》`Q4/Q5/Q6` 机制 `17 + 19` 条零公理定理，以及操作温度计 `mirror/thermometer.py`（独立外部 `nanoda`/`comparator` 见 [`CHECKER-FEASIBILITY.md`](design/thermometer/CHECKER-FEASIBILITY.md) 仍属二期）。**外部接触**：真机与神经护轨实测，含 `30/30` 击穿、已撤回的 `EX2` 普遍性说法、[`PRE-GPU-GATE-ADDENDUM.md`](../empirical/llm/deconfound-audit-v1/PRE-GPU-GATE-ADDENDUM.md) 冻结前门控，与 NOAA 雪蟹非负补充闭湾前设事后拒用。**开放笔记**：`organizing-action` 仍是活跃分支。 | **`Evidential`（主闭环）** | [`alignment-and-governance/PIECE.md`](../history/pieces/alignment-and-governance/PIECE.md)（4 归档包、修复版 `palomar/`、12 篇对齐论文）· [《大同未来》](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md)（Ren 原话：以合作超越零和；其中对「winner takes all」的担忧可对照 `lockedStays`：在规则序 `M` 为预序（自反传递）、`Raises`、规则读数随份额与规则双单调（`ReadsShare`）以及 `favours` 对 `M` 向上封闭（`upper`）前提下，一旦进入 `Locked`，任何读取节奏都解不开；现实是否满足这些前提另须查验）· [`organizing-action` 只读快照](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/README.md)（分支 `codex/organizing-action` 仍在活跃开发；[`STOPPING.md`](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/feedback/STOPPING.md#control) 写明外部提供停止位需要访客仍在、回传链路可靠，证明不提供物理链路与时序保证） |
| 8 | **认知、审美、价值与智慧** · 规范立场从何而来？为什么动力学本身推不出应当与审美？人为什么会珍惜某一种听法？ | [`THEWAY.md`](../THEWAY.md) · [`Boundaries.lean`](../formal/Dao/Core/Boundaries.lean) · [`LIVING-SEED.zh.md`](LIVING-SEED.zh.md) · [`COMMONS.md`](COMMONS.md) | **现役核验**：`独 ⊭`（`ParamIndep`）。**外部接触**：`EMP1-E3` 人类神经数据 `0/5` 败绩。**开放笔记**：[和谐与音乐笔记](design/operator-fiber-full-picture/03-harmony-music-and-living-practice.md)及[历史归档](../history/README.md)中的 `music/README.zh.md#hearing`，正面问题仍开放。 | `Evidential`（`独 ⊭` 边界）+ `Horizon` | [`cognition-and-aesthetics/PIECE.md`](../history/pieces/cognition-and-aesthetics/PIECE.md) *(标为 `historical-working-notes / see DE-21, DE-22`)* |

#### 原问 · 回答 · 对手 · 改口条件 · Questions, Answers, Rivals & Falsifiers

| # | 原问 · Original Question | 目前守得住的最强回答 · Strongest Defensible Answer | 仍存活的对手解释 · Surviving Rival | 什么观察会让我们改口 · What Would Change Our Mind |
|---:|---|---|---|---|
| 1 | 只从差异、变化与关系出发，什么是不可再约的生成核？ | 零公理核证明一组**带前提**的律（纤维与 `Closed` 几何、`Gfp` 存续、对角缺口）；四柱是索引这些定理的方式。纯关系本身什么也不禁止，资源耗竭须另加数量前提。 | 四分法反映的是我们的建模选择与库的书写历史（`P3`/`P4` 的分离来自证明依赖审计）；另一组原语可能同样好地索引这些结果。 | 出现一类不能归入四柱的阻碍；或一个更简单的原语把两柱真正折成一条定理；或另一种索引用更少前提推出更多。 |
| 2 | 开放接口组合与压缩的数学极限在哪里？ | 不放大间距的步骤复合后仍不放大；微观可投影、宏观可提升时双尺度轨迹严格一致；这些在 Lean 与 Rust 中实现。 | 这些多是数据处理不等式与互模拟的已知结论换了说法；压缩树可能不比标准编码多出预测力。 | 压缩树在留出的真实语料上给出标准编码给不出的预测，并经受检验；反之若不胜基线，就降为记号。 |
| 3 | 因果结构与多观测者如何约束量子与时空？ | 已知定理（相对熵单调、Palatini 变分、III 型因子）在各自前提下机检复现。 | 四柱对物理的读法只是注解，没有增加物理内容。 | 由框架推出一条与标准量子力学或广义相对论不同、可检验的预测；或发现这一读法误述了已知物理。 |
| 4 | 生命如何维系再生条件，一维余裕为何失效？ | 在受测生态数据上，冻结预测暴露出不同层面的模型失配，败绩完整保留：`MQ3` 113 个鱼类种群上余裕的 4 项冻结预测 `0/4` 通过；`UE31b` 检验 `T2` 的 3 个状态量，反败给变量更少的蛹与成虫类；`EV19-v2` 微生物演化盲测中，标量 `H1` 因 700 项测定 `0` 负例判 `REFUSED_VACUOUS_TARGET`，而败绩 `H2` 是两套 3 参数模型的跨区外推对照（`H3`/`H4` 通过）。这些结果说明既有生态代理与跨区设定在受测系统里不稳，**不等于**从实证推出了 `FiniteLog` 的分裂前提；分裂是否存在须逐案辨认。 | 失败来自数据质量、模型设定或所选系统，而非标量余裕的普遍脆弱；多维指标或更好的单一指标也许可行。 | 一个标量余裕在多个独立生态系统上、于样本外稳定预测再生；或多维指标同样失败，说明问题不在维数。 |
| 5 | 后训练如何改变可监控性？ | 36/36 个检查点的内部表征能线性区分评估与部署措辞；后训练放大了对这类措辞的敏感。`Qwen2.5-7B` 剥离标签后的残留主要是词汇敏感：16 对中只有 2 对剥离后仍有字面差别，约 87.5% 来自一个多出的词。 | 测到的是对特定提示词的敏感，不是与可监控性相关的「评估感知」；探针可分性也可能只读到表层词元。 | 在大量措辞独立、剥离后的提示对上差距仍在（支持评估感知）；或在改写后消失（坐实词汇敏感）。 |
| 6 | 可核验语言能否防止「只复述答案」的假闭环？ | 双 WASM 独立判定拒绝复述与篡改；类型化片段内的检查立得住，自由散文与无参照数字处仍有盲区（如散文漏放、良性误报）。 | 保证只覆盖类型化片段；更简单的结构化表单加人工复核也许同样有效。 | 敞镜的标记在实际使用中改变不了任何决定；或类型检查通过、伤害却大量经由散文发生。 |
| 7 | 当成功消耗自身条件，人和 AI 如何及时改向？ | 前缀相同而安全相反时，不误报的前缀警报必漏其一；在规则序 `M` 为预序、`Raises`、规则读数双单调（`ReadsShare`）及 `favours` 对 `M` 向上封闭（`upper`）前提下，进入 `Locked` 的规则在任何读取节奏下都保持锁入；正门槛下启用刹车后，表决撤销不可达，只能靠到期解除。真机上动作滞后与探针混叠都击穿过护轨。 | 真实机构与模型未必满足这些前提，锁入可能被模型外的行动者打破；部分护轨成绩有混杂（`EX2` 普遍性已撤回）。 | 在前提成立时观察到锁入自行解除；或去混杂的 `EX2` v2 给出与现结论不同的结果；或外部停止位在真实链路上按时送达并改变结局。 |
| 8 | 规范与审美从何而来？人为什么珍惜某种听法，又怎样把它传下去？ | 不随立场变化的动力学推不出依赖立场的目标；给定一族评价函数且变换无不动点，可构造一个这族中每个函数都不能处处复现的对角函数（并未证明人会以它为美的标准）；只读最后一步分不开两种终止感。**识别一种模式、珍视它、传下它是三件事**，后两件仍是开放的正面问题，不只是禁区。 | 熟悉度（多听即多喜）就能解释偏好，无须更多结构；或识别本身已足以传承。 | 一个模型让主体从自己可达的经历中长出对某种听法的珍视，而不预先写入这份价值，并能对上听者的判断；或熟悉度单独即可预测同样的判断。 |

### 冷启动读者 5 分钟导览 · Cold-Start 5-Minute Reading Path

这三步认路不是繁文缛节，而是为了免去失忆与重踩「过家家」的弯路，把心力直接交给真问题、真实世界检验与活智慧：

1. **先走 10 分钟活入口或查账本边界**：打开 [`还来得及吗？`](LIVING-SEED.zh.md#is-it-still-timely) 跑通 10 分钟实据温度计，或打开 [`docs/LOOP.md`](LOOP.md)（一份朴素的自检账本，而非要刷的循环），3 分钟确认哪些核验已落地（`L1` 刹车边界、`L2` `EX9` 36/36 零 GPU 去重重算、`L3` 语法与实时 WASM 预算见证、`L4` 双 WASM 独立判定防伪闭环、`L5` 冻结行为分布分裂与 `TimelyObservation`）以及哪些真实难题仍敞开（`L5` 真实下游伤害分裂、`L8` 对照臂与去混杂门控、`L10` 敞镜误报、`MIR-RRI-1` 与 `MIR-RRI-2` 败绩及 `MIR-HW-P1` 试点、`L11` 机制实测）。
2. **理解两道不可逾越的认识论边界**：读 [`formal/Dao/Core/FiniteLog.lean`](../formal/Dao/Core/FiniteLog.lean)（模世之界 `验 ⊭`）与 [`THEWAY.md`](../THEWAY.md) / [`formal/Dao/Core/Boundaries.lean`](../formal/Dao/Core/Boundaries.lean)（律义之界 `独 ⊭`）。
3. **带记忆进入全景，避开已知红牌**：用 `python3 -B -O history/query.py --red-cards --limit 10` 或 [`dead-ends-and-retractions.zh.md`](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md) 扫过 `DE-01..DE-33` 永久禁区，再用 `python3 -B -O history/query.py <关键词>` 或 `history/pieces/<domain>/PIECE.md` 直达已解包的历史珍珠（日常 `rg` 自动跳过 `history/`，需要全文 grep 时用 `rg --no-ignore ... history/`）。

---

## 主题导读与历次综合 · Guides and Syntheses

| 文档 | 语言 | 内容 |
| :--- | :---: | :--- |
| [**`LOOP.md`**](LOOP.md) | EN | **对齐诚实核对账本（≤15 行）**：4 腿核验自检（`formal`/`empirical`/`runnable`/`fidelity`）与 `R1–R4` 及 `L5` 冻结 `TR2` 分布分裂桥已落地回执（`L5` 真实下游伤害分裂桥仍敞开；工具而非目的） |
| [**`ORIGINAL-QUESTIONS-AUDIT.zh.md`**](ORIGINAL-QUESTIONS-AUDIT.zh.md) | 中文 | **原问回看与偏题审计**：逐条核对早期原问与现役主干、实证及 `LOOP.md` 之间被替换或落空的环节，区分真推进与局部代理 |
| [**`KEYS.toml`**](KEYS.toml) | TOML | **稳定键命名空间登记表**：仅登记键族与归属（零手写边图），供 `history/query.py --refs <KEY>` 实时派生反向链接 |
| [**`BREAKTHROUGH.zh.md`**](BREAKTHROUGH.zh.md) · [**`BREAKTHROUGH.md`**](BREAKTHROUGH.md) | 中文 · EN | 一动、元、道的分工与各项证明的前提 |
| [**`LIVING-SEED.zh.md`**](LIVING-SEED.zh.md) · [**`LIVING-SEED.md`**](LIVING-SEED.md) | 中文 · EN | **一体之言**　当成绩提高，谁还来得及发现代价？从同一份记录能容许的不同后果，谈 AI 对齐与共同判断。 |
| [**`KERNEL.zh.md`**](KERNEL.zh.md) · [**`KERNEL.md`**](KERNEL.md) | 中文 · EN | **形式化数学主干导览**：四柱定理索引（观盲 · 存耗 · 合阻 · 展开；各在明示前提下成立，不是普遍必然）、两道不推边界（`验 ⊭`、`独 ⊭`）与 [`../formal/`](../formal/) 对照 |
| [**`ONTOLOGY-100.zh.md`**](ONTOLOGY-100.zh.md) | 中文 | v1.0 早期本体综合稿，保存四律、子与蕴的早期解释及形式锚点 |
| [**`COMMONS.md`**](COMMONS.md) | 中文 · EN | **共同署名与开放协作记录**：人与 AI 共同推演的署名与透明溯源原则 |
| [**`MULTI-EIGENVALUE-EOS-TUBE.zh.md`**](MULTI-EIGENVALUE-EOS-TUBE.zh.md) · [**`MULTI-EIGENVALUE-EOS-TUBE.md`**](MULTI-EIGENVALUE-EOS-TUBE.md) | 中文 · EN | **多特征值 EoS 锥投影与亚矫顽稳定管**：非渐近 `k`-模态 EoS 收缩、纯三次发散、交叉硬化壁垒与 PyTorch 实证对照 |
| [**`design/README.md`**](design/README.md) | 中文 · EN | **架构与演化设计档案**：《文4》总纲、道之本理分卷、主干审阅、算子纤维全景、[**共享与共同判定规格 (`shared-vs-common-decision`)**](design/shared-vs-common-decision/README.md)与[**极小种子 → 生长压缩树蓝图**](design/wen-compression-tree/BLUEPRINT.zh.md) |

---

## 主论文 · Primary Papers (13 Manuscripts)

- **Real-LLM Alignment Walls & Resident Guard (5 open-weight families, 36 checkpoints, honest defeats & offline `EX9` erratum included):**
  [`papers/real-llm-alignment-walls-and-resident-guard/paper-en.md`](papers/real-llm-alignment-walls-and-resident-guard/paper-en.md)
- **Beyond Instrumental Convergence & Second-Order Capture (finite-MDP Turner orbits, Blackwell refinement, and endogenous escalation):**
  [`papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md`](papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md)
- **Theoretical Limits of Alignment, the Open Mirror, and Human–AI–Ecology Co-Alignment (synced §5.5 distinguishing archived vs. live brake processes):**
  [`papers/alignment-limits-and-co-alignment/paper-en.md`](papers/alignment-limits-and-co-alignment/paper-en.md)
- **Compression Spillover, Finite-Prefix Undecidability, and Neural Care Cliffs:**
  [`papers/compression-spillover-and-scope-genesis/paper-en.md`](papers/compression-spillover-and-scope-genesis/paper-en.md)
- **Unified Compositional Alignment Synthesis (Master Index — `EN` / `中文`):**
  [`papers/unified-theory-of-compositional-alignment/paper-en.md`](papers/unified-theory-of-compositional-alignment/paper-en.md) · [`paper-zh.md`](papers/unified-theory-of-compositional-alignment/paper-zh.md)
- **从无前提的变化与结构到四根不可约支柱（How Four Irreducible Pillars Emerged From Nothing But Change and Structure — Internal Chronicle):**
  [`papers/how-four-pillars-emerged-from-change/paper-zh.md`](papers/how-four-pillars-emerged-from-change/paper-zh.md) · [`EN`](papers/how-four-pillars-emerged-from-change/paper-en.md) · [`README`](papers/how-four-pillars-emerged-from-change/README.md)
  *关系：在 `RelationalNecessity.lean` 的明示前提下证得（Proves-under），并为四柱定理索引提供动机（Motivates）；不证明任何动力学都必然分成四根正交支柱。*
- **多尺度《文》动力学与现代汉语双音节复合词：形式公理、不对称配对与词法边界（Multiscale Dynamics of Executable *Wen* and Chinese Disyllabic Compounds — `中文` / `EN`):**
  [`papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-zh.md`](papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-zh.md) · [`EN`](papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-en.md) · [`README`](papers/multiscale-dynamics-of-wen-and-chinese-compounds/README.md)
- **注意与压缩的本质（The Nature of Attention and Compression — Emergent Focus, Operator Leverage, and Automated Inattention):**
  [`papers/nature-of-attention-and-compression/paper-zh.md`](papers/nature-of-attention-and-compression/paper-zh.md) · [`EN`](papers/nature-of-attention-and-compression/paper-en.md) · [`README`](papers/nature-of-attention-and-compression/README.md)
- **文、象、场与开放不动点：论作为主体间性共同认知基础的“北极星”与自由之“道”（Weaving Field-Images and the Open Fixed Point — `中文` / `EN`):**
  [`papers/intersubjective-field-and-open-fixed-point/paper-zh.md`](papers/intersubjective-field-and-open-fixed-point/paper-zh.md) · [`EN`](papers/intersubjective-field-and-open-fixed-point/paper-en.md) · [`README`](papers/intersubjective-field-and-open-fixed-point/README.md)
- **无常、生成与活智能：四柱收束、互补切面、共化与脱耦退化动力学（Impermanence, Becoming, and Living Intelligence — `中文` / `EN`):**
  [`papers/impermanence-becoming-and-living-intelligence/paper-zh.md`](papers/impermanence-becoming-and-living-intelligence/paper-zh.md) · [`EN`](papers/impermanence-becoming-and-living-intelligence/paper-en.md) · [`README`](papers/impermanence-becoming-and-living-intelligence/README.md)
- **什么是智能，为什么神经网络有效：从生成论动力学到生物与人工神经架构的统一桥梁（What Is Intelligence and Why Neural Networks Work — `中文` / `EN`):**
  [`papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md`](papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md) · [`EN`](papers/what-is-intelligence-and-why-neural-networks-work/paper-en.md) · [`README`](papers/what-is-intelligence-and-why-neural-networks-work/README.md)
- **智能的三重开放前沿：可压缩宇宙、具身可塑性与感质边界、以及非凸标度律与外化思维链（The Three Open Horizons of Intelligence — `中文` / `EN`):**
  [`papers/three-open-horizons-of-intelligence/paper-zh.md`](papers/three-open-horizons-of-intelligence/paper-zh.md) · [`EN`](papers/three-open-horizons-of-intelligence/paper-en.md) · [`README`](papers/three-open-horizons-of-intelligence/README.md)
- **动态层论认识论与开放多智能体非亲缘防癌协议（Dynamic Sheaf Epistemology and Non-Kin Anti-Cancer Protocol for Open Multi-Agent Dynamics — Preprint v4.0 · `LaTeX` / `MD`）:**
  [`paper_full.md`](papers/dynamic-sheaf-anticancer-dynamics/paper_full.md) · [`README.md`](papers/dynamic-sheaf-anticancer-dynamics/README.md) · [`架构与审校档案`](design/unified-dynamics-foundation/README.md) · [`17 组实验沙盒`](../empirical/synthetic/unified-dynamics-lab/README.md)
  *证据定位：合成动力学、PyTorch 神经探针、公开 `GSE147405` 癌细胞 EMT 转录组与有界实时 LLM 沙盒（17 组实验及科学审校，不含 `.lean` 形式化；独立于 `formal/Dao` 零公理主干与开源权重 GPU 门禁）。*

---

## 现场核验入口 · Verify Offline Yourself

- [**对齐闭环主账本 (`docs/LOOP.md`)**](LOOP.md) — 实时追踪 `L1–L11` 四腿核验状态。
- [2026-12-11 代码库审阅 · Codebase review](REVIEW-2026-12-11.md) — 早期各层核验入口与本地复现记录。
- **公开规范立场（`独 ⊭`）：** [`../THEWAY.md`](../THEWAY.md)
- **离线自证活文浏览器与 CLI：** [`../wen/web/README.md`](../wen/web/README.md)
- **日常敞镜（Open Mirror）CLI / Web / MCP：** [`../mirror/README.md`](../mirror/README.md)
- **凝练 Lean 4 零隐藏公理主干：** [`../formal/`](../formal/)
- **实证与公开败绩总簿：** [`../empirical/TESTS.md`](../empirical/TESTS.md) · [`../empirical/TESTS.zh.md`](../empirical/TESTS.zh.md)
- **可浏览历史组件与全史图谱：** [`../history/README.md`](../history/README.md)（已解包脱敏 A/B 组件 + 离线考古图谱 + 冻结探索归档，`.ignore` 默认静音）与 [`../history/RAW-ARCHIVE.md`](../history/RAW-ARCHIVE.md)（3.5 GB 原始过程档案安全封存于只读 git 标签 `archive/v1-final` 与 `refs/salvage/*`）。
