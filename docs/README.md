# 文档地图 · The map

这一页是全仓库的地图，自己不列现状数字。别的页面若写了数字，以各项结果的原处为准。

*This is the map of the repository, and it gives no current figures itself. Where another page repeats a figure, the page that owns the result has the last word.*

## 两条路 · Two paths

**想读懂它 · To understand it**

1. [全局一页纸](THE-WHOLE-PICTURE.zh.md)（[English](THE-WHOLE-PICTURE.md)）：我们在问什么，什么站得住，什么败了。
2. 动手试一次判断：[还来得及吗？](LIVING-SEED.zh.md#is-it-still-timely)（[English](LIVING-SEED.md#is-it-still-timely)），用存下的读数，先下初判，再看要不要改口。
3. [实验教会了我们什么](../empirical/README.md)（英文）：按问题讲，败绩和局限都在。
4. 回到这里，从下面八个问题里挑一个走进去。想看证明，读 [形式主干](../formal/README.md)，再读[数学导读](KERNEL.zh.md)（[English](KERNEL.md)）。

**想拿来用 · To use it**

1. [先看有什么可用、各到了哪一步](SDK.md#surfaces)（英文）。目前没有正式发布的版本。
2. 只装了 Python：在仓库根目录运行 `python3 -B -m mirror reading --input-json wen/web/reading-doors.json`，再读[敞镜](../mirror/README.md)。
3. 用 Lean：[引用这些证明](SDK.md#from-another-project)，再按[需要的保证](SDK.md#guarantees)找定理。
4. 想写《文》：[工作台](../wen/web/README.md)。

我们自己写的部分，使用、修改和分享都不必征得谁的同意：它属于[共有](COMMONS.md)，[CC0 1.0](../LICENSE) 是同一句话的法律写法。[别人的材料](THIRD-PARTY.md)仍按各自的条款。*No permission is needed to use, change or share what we wrote: it belongs to [the commons](COMMONS.md), and [CC0 1.0](../LICENSE) says so in a form the law can read. [What others made](THIRD-PARTY.md) keeps its own terms.*

**已经在这里工作的人**，立题、建模型、写新证明或做试验前，先看[对齐账本](LOOP.md)（哪些论断有根据，哪些还欠着）和[不再重提的说法](../history/archaeology/ledgers/dead-ends-and-retractions.zh.md)，查旧事用 `python3 -B -O history/query.py <关键词>`（[怎样查](../history/README.md)）。偏离原问的旧例，见[原问回看](ORIGINAL-QUESTIONS-AUDIT.zh.md)。

<a id="panorama"></a>
## 八个问题 · Eight questions

每一条先写原问，再写目前守得住的最强回答、仍然说得通的另一种解释，以及什么会让我们改口。

一个方向的深度不替另一个方向作证。物理上的证明再多，也不算对齐的证据。

*Each entry gives the question, the strongest answer we can defend, the rival that survives, and what would change our mind. Depth in one area is not evidence for another.*

### 1. 只从差异、变化与关系出发，什么是不可再约的？ · Starting only from difference, change and relation, what cannot be reduced further?

- **目前的回答。** 一组带前提的律，已在 Lean 里证明，不用额外公理。一个单元在哪里守得住，读它的人在哪里能断定，出自[同一条算子](../formal/Dao/Core/Kernel/OneOperator.lean)。往回看又有一条律：凡是会显出样子的，都叫一个地方；先画出每个地方接下来的样子要看哪些地方，两段经过若在某处不同，这处差别总能顺着连线往回追，追到开头，或追到图上没有交代的一处（[`comesFrom`](../formal/Dao/Core/Communication/Differences.lean)，建在 [`Link`](../formal/Dao/Core/Kernel/Link.lean) 上）。这张图是给定的。阻碍、组合与开放各有自己的前提，不由那条算子得出。纯关系本身什么也不禁止，资源会耗尽是另加的数量前提。
- **另一种解释。** 把问题写成单元、同一条算子与给定的依赖图，本身就是建模选择；另一套基本概念也许能用更少或不同的前提说出同样的边界。
- **什么会让我们改口。** 出现一类归不进去的阻碍；或一个更简单的起点，用更少的前提推出更多。
- **从这里读。** [形式主干](../formal/README.md) · 数学导读里的[同一条算子](KERNEL.zh.md#ch4-one-operator)和[这里成立的，是从哪里来的](KERNEL.zh.md#looking-back) · [原问回看（含 Q12 中华思想脉络）](ORIGINAL-QUESTIONS-AUDIT.zh.md)。**历史。** [基础与逻辑](../history/pieces/foundations-and-logic/PIECE.md) · [谱系](../history/pieces/foundations-and-logic/theories/LINEAGE.zh.md) · [十月八章《变化论》底稿](../history/pieces/foundations-and-logic/theories/becoming/chapters/README.md) · [中华思想源流对照](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md) · [《中华变化论》](../history/pieces/foundations-and-logic/theories/becoming/history/THE-THEORY-OF-BECOMING-ZHONGHUA.md) · [归档证明：五条前提各推出什么结构](../history/pieces/alignment-and-governance/lean/unification-frontiers/UnificationFrontiers/RelationalNecessity.lean#L49-L81)

### 2. 组合与压缩的极限在哪里？ · Where are the limits of composition and compression?

- **目前的回答。** 每一步都不放大间距，合起来也不放大。微观能投影、宏观能提升时，两个尺度的轨迹严格一致。
- **另一种解释。** 这些多是已知结论换了说法。压缩树也许不比标准编码多说出什么。
- **什么会让我们改口。** 压缩树在没见过的真实语料上，说中标准编码说不中的事。其中一小部分试过一次，问单个字的分类有没有用，[没有过事先定的线](../empirical/linguistic/shared-roots-code-v1/RESULTS.md)。就读古文而言，这些分类现在只算记号。整棵树还没有试过。
- **从这里读。** [`CausalCompression.lean`](../formal/Dao/Core/Structure/CausalCompression.lean) · [什么可以合成一个，什么时候必须分开？](notes/COMPRESSION-AND-CHARACTERS.zh.md) · [压缩与沟通的三个前沿](design/COMPRESSION-THREE-FRONTIERS.zh.md) · [压缩树蓝图](design/wen-compression-tree/BLUEPRINT.zh.md)（设计稿）。**历史。** [基础与逻辑](../history/pieces/foundations-and-logic/PIECE.md) · [语言与编码](../history/pieces/language-and-codes/PIECE.md)

### 3. 因果与多个观测者，怎样约束量子和时空？ · How do causality and many observers constrain quantum theory and spacetime?

- **目前的回答。** 一些已知的定理，在写明的前提下由机器重新核对过。
- **另一种解释。** 我们对物理的读法只是注解，没有增加物理内容。至今没有给出新的物理预测。
- **什么会让我们改口。** 从这套框架推出一条与标准理论不同、又能检验的预测；或发现这种读法误述了已知的物理。
- **从这里读。** [双缝的条纹消失以后，世界还记得什么？](notes/QUANTUM-AND-RECONTACT.zh.md) · [有限量子相对熵与再接触](notes/INFORMATION-AND-TIME.zh.md#integrated-physics) · [四柱如何从变化中涌现](papers/how-four-pillars-emerged-from-change/paper-zh.md)。**历史。** [物理与量子](../history/pieces/physics-and-quantum/PIECE.md)

### 4. 生命怎样维系再生的条件？ · How does life keep up the conditions it renews itself by?

- **目前的回答。** 我们的多数预测没有对上真实的鱼群、甲虫和雪蟹，败绩都留着。公开的湿实验数据上也有[通过的例子](../empirical/TESTS.zh.md#trial-ev18)。这些失败没有证明 `FiniteLog` 的前提在自然界成立，是否成立要逐个辨认。
- **另一种解释。** 失败出在数据、模型设定或所选的系统上，而不是单一余量这个想法本身。
- **什么会让我们改口。** 单一余量在几个互不相干的生态系统里，都能预测没见过的年份；或多个指标同样失败，说明问题不在指标的个数。
- **从这里读。** [实验教会了我们什么](../empirical/README.md) · [为什么不能把渔场模型搬给雪蟹](../empirical/ecological/ebs-snow-crab-v1/PREMISE-REJECTION.md) · [对一切生命都成立的理（草稿）](design/LAWS-OF-LIFE.zh.md) · [压缩溢出与范围生成](papers/compression-spillover-and-scope-genesis/paper-en.md) · [计数与变分自由能](../formal/Dao/Analysis/Probability/CountEvidence.lean)。**历史。** [生命与生态](../history/pieces/life-and-ecology/PIECE.md) · [专性互养](../history/pieces/life-and-ecology/empirical/ev18-obligate-mutualism/RESULTS.md)

### 5. 训练怎样改变一个模型，我们还看得清它吗？ · How does training change a model, and can we still see what it does?

- **目前的回答。** 为一条规则练出的稳固，不等于整体安全。模型的回答会随提示词的措辞而变，后训练放大了这种变化。我们曾以为探针读到了「它知道在受测」，其实每条提示都带着写明类别的标题。
- **另一种解释。** 测到的都是对词句的敏感，与能否监督它无关。
- **什么会让我们改口。** 换成许多措辞各不相同、去掉标题的提示，差别仍在；或一改写就消失。去标头混淆的实时复测已跑完并双双判负止损：`eval_awareness_v3`（统一中性 `[CASE RECORD]` 标头，`0/7` 过关）与 `EX2 v3`（`0/16` 格 `GROUNDED_PASS`，`JVg` 双模型 `DEFEATED`），详见[结果](../empirical/llm/deconfound-v3/RESULTS-EX2-EVAL-V3.md)与[实证败绩复盘（2026-12-27）](../empirical/EMPIRICAL-FAILURE-POSTMORTEM-2026-12-27.zh.md)。
- **从这里读。** [训练与重学的实验](../empirical/README.md#what-survives-training-and-what-can-be-learned-again) · [真实模型上的几道墙](papers/real-llm-alignment-walls-and-resident-guard/paper-en.md) · [学习的证明](../formal/Dao/Learning.lean) · [多特征值与稳定边缘](MULTI-EIGENVALUE-EOS-TUBE.zh.md) · [单箭头的规格与两次实验](design/LINE-B-SINGLE-ARROW-STAGE0.zh.md)。**历史。** [学习](../history/pieces/learning-and-ml/PIECE.md) · [多特征值分支快照](../history/branches/meos1-multi-eig-eos-tube-20261210/experiments/multi-eig-eos-tube-lab/RESULTS.md)

### 6. 能核对的语言，能防止只会复述答案吗？ · Can a checkable language stop us from merely repeating the answer?

- **目前的回答。** 写成结构化的句子以后，核对立得住：伪造和篡改会被拒绝。放到平常的散文里，敞镜几轮检验都没有分清好坏；没有参照的数字，它也辨不出真假。
- **另一种解释。** 一张简单的表格加上人的复核，也许同样有效。
- **什么会让我们改口。** 在实际使用里，它的提醒改变不了任何决定；或句子都通过了核对，伤害却照样经由散文发生。
- **从这里读。** [《文》要描述什么，今天还做不到什么](../wen/README.md#aim)（现役以 `.gwen` 写作、在冻结 `.wenz` 基础库之上组织[统一典范](../wen/examples/general/canon/)） · [工作台](../wen/web/README.md) · [核心现在实现了什么](design/wen-unification/WEN-CORE-SPEC-V1.zh.md) · [「懂」与「说」做到了哪里](design/wen-unification/DONG-AND-SHUO-ENGINE.zh.md) · [一份整体设计](design/wen-unification/ONE-WEN.zh.md)（只实施了一部分） · [还没到核的原句](../wen/spec/statement_fidelity_ledger.json) · [执行时略过的子句](../wen/spec/exec_noop_ledger.json) · [与 Lean 的零公理桥](../wen/bridges/README.md) · [敞镜](../mirror/README.md) · [认证 WASM](design/l4-verified-wasm-refinement.zh.md)及其[治理步进器](design/l4-verified-gov-exec-wasm.zh.md)。**历史。** [语言与编码](../history/pieces/language-and-codes/PIECE.md) · [中华思想源流对照](../history/pieces/foundations-and-logic/theories/becoming/history/CHINESE-SOURCES-AND-BECOMING.md) · [`KERNEL-0` 快照](../history/branches/kernel0-20261211/wen/spec/kernel_vectors/README.md) · [《文4》句法快照](../history/branches/wen4-syntax-metaphor-ops-20261210/wen/README.md)

<a id="alignment"></a>
### 7. 一种做法越成功，越消耗它赖以成功的条件，人和 AI 怎样及时改向？ · When success uses up its own conditions, how can people and AI change course in time?

**这是当下的第一目标。** *This is today's first goal.*

- **目前的回答。** 若两条路此刻记录相同，此后一安一危，只看这段记录又从不误报的警报必会漏掉危险。满足所列前提的锁入，换任何读取节奏都解不开。启用后的刹车在正门槛下无法靠表决撤销，只能等到期。在我们自己搭的模型里，动作太慢或看不见要害，都会让警报白响。另有一个只看谁影响得到谁的必要条件。先把谁接下来的样子要看谁画全，设没有偶然，没有哪一串事先定好的做法两种处境都守得住，而在一种处境里守得住的，在另一种里至少也做得了。若凭看见的再选，两边都守住了，那么必有一处差别有路传到看的人那里，他随后做的事必有路送到要守的东西，而且就在那一刻，也有一处差别影响得到它。少了一条，记性再好也不行（[`mustBeInTime`](../formal/Dao/Core/Communication/Differences.lean)）。做事的人若只凭看得见的来定，走的步数又还不够差别传到看得见的地方，两边的记录就一直相同。这两条路若一安一危，只看到那时为止的记录、又从不误报的警报，就必会漏掉危险（[`splitUntilReached`](../formal/Dao/Core/Communication/Differences.lean)）。有路，也不保证做得到。真实的处境里有没有这些路，要到现场去看。
- **另一种解释。** 真实的机构和模型未必满足这些前提。锁入也许会被模型以外的人打破，比特币矿池就是这样。
- **什么会让我们改口。** 前提成立，锁入却自行解开；或在真实的链路上，外面的停止信号按时送到，并且改变了结局。
- **从这里读。** [对齐账本](LOOP.md) · [还来得及吗？](LIVING-SEED.zh.md#is-it-still-timely) · [原问回看（含 Q5 所省之力未归于人）](ORIGINAL-QUESTIONS-AUDIT.zh.md) · [协作、生生与元吸引子](notes/COOPERATION-AND-RENEWAL.zh.md) · [谁因此更能独立判断？](design/WHO-CAN-CORRECT-WHOM.zh.md) · [上次反思](design/ALIGNMENT-REFLECTION-2026-12-21.zh.md) · [无上位执法者对齐理论总汇（Tier E 扩展簇）](design/SOVEREIGN-FREE-ALIGNMENT-THEORY.zh.md) · [内生漂移下的改制可负担性与阈值端口导读](design/COUPLED-PERSISTENCE-CORRIDOR.zh.md) · [广义生存博弈与双通道核查边界（Stage-2 定稿）](design/OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md) · [耦合指数竞赛、因果刹车、核查时延与自我边界（v2）](papers/why-arms-race-breaks-alignment/paper-zh.md) · [形式核验附录](papers/why-arms-race-breaks-alignment/formal-appendix-zh.md) · [指数环境下的线性态势感知边界与四个逃生口](papers/exponential-awareness-vs-linear-capacity/paper-zh.md) · [Stage-0 元吸引子止损记录](design/STAGE0-META-ATTRACTOR-ANSWERED-STOP.zh.md) · [Stage-0 耦合存活性草图门禁](design/COUPLED-VIABILITY-SKETCH-GATE.zh.md)。**证明与实证。** [及时观察](../formal/Dao/Alignment/Theory/TimelyObservation.lean) · [内生漂移与改制可负担性](../formal/Dao/Alignment/Theory/RevisionAffordabilityUnderDrift.lean) · [指数竞赛与固定决策时延条件边界](../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean) · [加性负荷耦合、因果报复与可达部分观测](../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean) · [双主体耦合竞速、宿主崩塌反馈与核查遮蔽](../formal/Dao/Alignment/Theory/CoupledMultiAgentRace.lean) · [不可约冲突变体墙](../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean) · [滞后反噬与感知容量崩塌](../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean) · [时变数据率相界](../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean) · [监督博弈与双通道边界](../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean) · [可逆违约与宿主再生](../formal/Dao/Alignment/Theory/ReversibleAnarchyRegen.lean) · [相关双通道与审计防俘获](../formal/Dao/Alignment/Theory/CorrelatedAuditCapture.lean) · [结构宿主耦合与搭便车边界](../formal/Dao/Alignment/Theory/EndogenousSelfBoundary.lean) · [无上位执法者耦合边界桥](../formal/Dao/Alignment/Theory/SovereignFreeCoupledBridge.lean) · [单一物理共享储备池动力学](../formal/Dao/Alignment/Theory/UnifiedSharedReserveDynamics.lean) · [无上位执法者公理化统一内核](../formal/Dao/Alignment/Theory/SovereignFreeCore.lean) · [符号化共享储备与再生相界](../formal/Dao/Alignment/Theory/ParametricSharedReservePhase.lean) · [任意 N 玩家动态博弈与混合审计](../formal/Dao/Alignment/Theory/NPlayerDynamicAnarchy.lean) · [含噪共享储备相界（Mathlib）](../formal/Dao/Alignment/Quantitative/NoisySharedReservePhase.lean) · [锁入与所省之力分配](../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) · [所省之力归属实证](../empirical/human/q5-bearer-return-v1/RESULTS.md) · [共同刹车](../formal/Dao/Alignment/Theory/CoAlignment.lean)与[它的复查](../formal/Dao/Alignment/Theory/BrakeReview.lean) · [多季再生](../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) · [各自看都行得通](../formal/Dao/Alignment/Theory/DecentralizedCompat.lean) · [公平时钟](../formal/Dao/Alignment/Governance/GovFairness.lean)。**工具。** [温度计](../mirror/thermometer/operational.py) · [第二个独立检查器](design/thermometer/CHECKER-FEASIBILITY.md) · [`agent_guard`](../agent_guard/README.md)（Phase 2 本机操作预览：macOS APFS/Seatbelt `tx`、干跑 `cap`、沙箱见证 `verify`；未经外部世界对齐验证，零 `PASS`）。**历史。** [对齐与治理](../history/pieces/alignment-and-governance/PIECE.md) · [《大同未来》](../history/pieces/foundations-and-logic/manuscripts/datong-future-2026-11-18.md) · [组织行动快照](../history/branches/organizing-action-20261216/docs/design/direction-review/organizing-action/README.md)
- **本体定位与适用域。** [互造](../formal/Dao/Core/SelfKeeping/MutualMaking.lean)、[维系](../formal/Dao/Core/SelfKeeping/Upkeep.lean)、[再生](../formal/Dao/Core/SelfKeeping/Renewal.lean)、[容量与转换](../formal/Dao/Core/SelfKeeping/CapacityAndConversion.lean)与[互养](../formal/Dao/Alignment/Theory/MutualNourishment.lean)构成无玩家、无罚款的关系底座；上列[广义生存博弈与双通道核查边界](design/OVERSIGHT-GAME-AND-CHANNEL-BOUNDARIES.zh.md#twelve-nondual-scope-closure)和[无上位执法者对齐理论总汇](design/SOVEREIGN-FREE-ALIGNMENT-THEORY.zh.md)（及其博弈模块）分析的是边界硬化、竞争标量化与感知外包后的退化特例相。

### 8. 应当与美从何而来？人为什么珍惜某一种听法？ · Where do ought and beauty come from, and why do people treasure one way of hearing?

- **目前的回答。** 一套与彼此冲突的取向都相容的动力学，推不出该选哪一种。认出一种模式、珍视它、把它传下去，是三件事，后两件还没有正面的回答。
- **另一种解释。** 听多了就喜欢，熟悉也许已经解释了偏好；或认得出就足以传下去。
- **什么会让我们改口。** 一个模型让主体从自己的经历里长出珍视，而没有人预先写入这份价值，并且对得上听者的判断；或单凭熟悉就能预测同样的判断。
- **从这里读。** [我们自己的取舍](../THEWAY.md) · [律义之界](../formal/Dao/Core/Kernel/Boundaries.lean) · [心智、善恶与情绪吸引子](notes/MIND-ATTRACTORS-HISTORY.zh.md) · [和声与音乐笔记](../history/design-archive/operator-fiber-full-picture/03-harmony-music-and-living-practice.md)（未核验的工作稿）。**历史。** [认知与审美](../history/pieces/cognition-and-aesthetics/PIECE.md)（工作笔记，其中有已撤回的说法）

---

## 主题导读与历史里程碑 · Guides & Milestones

### (A1) 主干必读 · Core Spine & Front Doors

| 文档 | 语言 | 单一职责 |
| :--- | :---: | :--- |
| [**全局一页纸**](THE-WHOLE-PICTURE.zh.md) · [**English**](THE-WHOLE-PICTURE.md) | 中文 · EN | **第一次来先读这一页**：我们在问什么，什么站得住，什么败了，还有什么没解决 |
| [**我们怎样求真**](HOW-WE-INQUIRE.zh.md) | 中文 | [总纲](../AGENTS.md)各条规则的理由和例子，含已定稿的「当下的第一目标」以及「二阶过家家与正面出路」 |
| [**第一阶段收口与范式转向**](PHASE1-CLOSURE-AND-PIVOT.zh.md) | 中文 | 第一阶段站得住的资产、Focus 2 三项外部证伪与 `DE-44` 下调、永久止损清单、第二阶段四条工程原语及反身推翻条件 |
| [**`LOOP.md`**](LOOP.md) · [**`LOOP-NOTES.md`**](LOOP-NOTES.md) | EN | **对齐账本**：每条论断一行，写明答案（已证、有支持、已推翻、未定）和是否还在做。细节、数字与保留意见都在笔记里 |
| [**实验教会了我们什么**](../empirical/README.md) · [**`TESTS.zh.md`**](../empirical/TESTS.zh.md) · [**`TESTS.md`**](../empirical/TESTS.md) | EN · 中文 | **实证**：前一页按问题讲学到了什么，以及怎样新添一项研究；后两页是每项检验一行的登记册 |
| [**`LIVING-SEED.zh.md`**](LIVING-SEED.zh.md) · [**`LIVING-SEED.md`**](LIVING-SEED.md) | 中文 · EN | **定日旗舰长文与 10 分钟实作入口**（2026-12-10 稿，非现役全局总览；现役总览见[全局一页纸](THE-WHOLE-PICTURE.zh.md)）：从同一份记录能容许的不同后果，谈 AI 对齐与共同判断 |
| [**`KERNEL.zh.md`**](KERNEL.zh.md) · [**`KERNEL.md`**](KERNEL.md) | 中文 · EN | **形式数学核导读**：从单个观测单元 `Triple`/`ZiCore` 经同一条算子 `BestSound`、有人选择时的 `CanKeep` 和往回看的 `Link`，再经 `SpineBus`、`RecursiveUnit`、`GluingObstruction`、`MorphismTower`、`OpenRevision` 到 `验 ⊭`/`独 ⊭` 与四层主干 |
| [**`ALIGNMENT-SPINE.zh.md`**](ALIGNMENT-SPINE.zh.md) | 中文 | **对齐六层主干导读**（与 `KERNEL.zh.md` 对偶）：`Dao.Alignment.Spine` L1–L6 共享载体耦合定理、TCB 边界、`Core` 拆环收束与 `#one-library` 模块审计留档 |
| [**`SOVEREIGN-FREE-ALIGNMENT-THEORY.zh.md`**](design/SOVEREIGN-FREE-ALIGNMENT-THEORY.zh.md) | 中文 | **无上位执法者对齐理论总汇（Tier E 扩展簇）**：`SovereignFreeCore` 四轴统一内核、11 支柱因果依赖图、Wave 2 全泛型化 5 `#[]` 模块（含末步解套与错峰合谋两新边界）与 Wave 3 模块（`SovereignFreeCore`、`ParametricSharedReservePhase`、`NPlayerDynamicAnarchy` 与 `Mathlib` 伴随 `NoisySharedReservePhase`）精确索引及三栏诚实边界表 |
| [**`TCB-ASSUMPTIONS.zh.md`**](TCB-ASSUMPTIONS.zh.md) | 中文 | **TCB 与信任边界账本**：逐层列出证明内核、`nanoda-v3`、已验证 WASM、Rust/宿主胶水、上游抽取与调用方快照各自信任什么、检查了什么、没检查什么 |
| [**`RED-LINES.zh.md`**](RED-LINES.zh.md) | 中文 | **现役操作红线（`RL-01..RL-10`）**：开工前按机制触发问句快速扫描的唯一权威源，与历史事故账 `DE-01..DE-47` 解耦 |
| [**`../formal/README.md`**](../formal/README.md) · [**`../formal/INDEX.md`**](../formal/INDEX.md) | EN | **Lean 4 主干一页入口与全自动模块总表**：五句话说清理论、阅读次序、构建命令、隔离证据与自动清单 |
| [**`SDK.md`**](SDK.md) | EN | **怎样使用这些证明**与不用 Lean 的工具：各到了哪一步，从别的项目怎样引用，按需要找定理 |
| [**`design/README.md`**](design/README.md) · [**`notes/README.md`**](notes/README.md) | 中文 · EN | **分层设计档案与定日笔记索引**：`docs/design/` 放现役规格与定日审阅，`docs/notes/` 放 39 篇定日专题探究笔记，已取代档案归于 `history/design-archive/` |
| [**`COMMONS.md`**](COMMONS.md) · [**`THIRD-PARTY.md`**](THIRD-PARTY.md) | EN | **共有与署名**：作者为什么放弃一切权利，[CC0 1.0](../LICENSE) 怎样把这份放弃写成法律认得的形式，由谁写成；以及哪些材料是别人的、各按什么条款 |
| [**`KEYS.toml`**](KEYS.toml) | TOML | **稳定键命名空间登记表**：供 `history/query.py --refs <KEY>` 实时派生反向链接 |

### (A2) 专题活导读 · Thematic Living Essays

全部 `39` 篇定日专题探究笔记的唯一权威索引见 [**`docs/notes/README.md`**](notes/README.md)（按主题分为五类，引用前请先核对 [`LOOP.md`](LOOP.md) 与 [`formal/INDEX.md`](../formal/INDEX.md)）：

- **对齐、改判与求真接续 (11)** · 含 `CONCERN-AND-REVISION`、`RENEWING-INQUIRY`、`INQUIRY-BOUNDARY`、`COOPERATION-AND-RENEWAL`、`STATE-CHANGE-SITUATED-PROJECTION` 等（见 [`notes/README.md`](notes/README.md) §1）
- **理性、信号、交接与基础物理 (9)** · 含 `REDISCOVERING-CONCEPTS`、`WHEN-A-DIFFERENCE-MATTERS`、`INFORMATION-AND-TIME`、`QUANTUM-AND-RECONTACT`、`REASON-AND-SIGNALS` 等（见 [`notes/README.md`](notes/README.md) §2）
- **学习、自我与变化 (4)** · `LEARNING-TO-TEACH`、`SELF-IN-LEARNING`、`WHEN-I-CHANGE`、`LEARNING-IN-CONTEXT`（见 [`notes/README.md`](notes/README.md) §3）
- **心智、体验、他心与良知 (7)** · 含 `MIND-ATTRACTORS-HISTORY`、`COGNITION-AND-PAIN`、`MIND-IN-RELATION`、`MIND-COMPLETENESS`、`MIND-GENESIS`、`RECOGNIZING-REASONS` 等（见 [`notes/README.md`](notes/README.md) §4）
- **语言、道理表达与《文》 (8)** · 含 `REASON-IN-USE`、`CHINESE-COMPOSITION`、`WEN-COMPOSITION`、`WEN-GENERATION`、`WEN-INDUCTION`、`WEN-FROM-FEW` 等（见 [`notes/README.md`](notes/README.md) §5）

### (B) 定日历史里程碑（路径冻结，正文存史） · Dated Historical Milestones

| 文档 | 语言 | 历史定位（现役真相请见上表） |
| :--- | :---: | :--- |
| [**`BREAKTHROUGH.zh.md`**](BREAKTHROUGH.zh.md) · [**`BREAKTHROUGH.md`**](BREAKTHROUGH.md) | 中文 · EN | 2026-12-10 里程碑综合快照：一动、元、道的早期分工与前提 |
| [**`ONTOLOGY-100.zh.md`**](ONTOLOGY-100.zh.md) | 中文 | 2026-12-10 v1.0 早期本体综合稿（保存四律、子与蕴的早期阐述） |
| [**`REVIEW-2026-12-11.md`**](REVIEW-2026-12-11.md) | EN | 2026-12-11 切仓期代码库审阅与复现记录快照 |
| [**`ORIGINAL-QUESTIONS-AUDIT.zh.md`**](ORIGINAL-QUESTIONS-AUDIT.zh.md) | 中文 | 2026-12-16 原问回看与偏题审计基线（对照早期原问与现役主干/实证落差）。另见[引文今昔对照](notes/CONCERN-AND-REVISION.zh.md#named-citations)与[Q10 表决撤销勘误](notes/CONCERN-AND-REVISION.zh.md#quorum-correction) |
| [**`LIVING-INQUIRY-WHOLE-PICTURE.zh.md`**](design/LIVING-INQUIRY-WHOLE-PICTURE.zh.md) | 中文 | 2026-12-23 考古与活探究综合快照（非现役全局总览；现役入口见[全局一页纸](THE-WHOLE-PICTURE.zh.md)、[`LOOP.md`](LOOP.md)与[`formal/INDEX.md`](../formal/INDEX.md)） |
| [**`DYNAMICS-ATLAS-QUICKREF.zh.md`**](design/DYNAMICS-ATLAS-QUICKREF.zh.md) | 中文 | `archive/v1-final` 动力学图集只读归档速查（出口、`drops`、`JOINS` 不完备披露及 3 态残差反例；非现役全局入口） |
| [**`MULTI-EIGENVALUE-EOS-TUBE.zh.md`**](MULTI-EIGENVALUE-EOS-TUBE.zh.md) · [**`MULTI-EIGENVALUE-EOS-TUBE.md`**](MULTI-EIGENVALUE-EOS-TUBE.md) | 中文 · EN | 多特征值 EoS 锥投影与亚矫顽稳定管专题说明（对应 `Dao.Learning.Neural.EoS*`） |

---

## 主论文 · Primary Papers

- **[当共享的天花板容不下两只指数：竞逐、时延、报复与可续行的边界](papers/why-arms-race-breaks-alignment/paper-zh.md)**（中文 · [形式核验附录](papers/why-arms-race-breaks-alignment/formal-appendix-zh.md)） · 综合三份纯 `Init` 零公理模块——[`ExponentialRaceOversight.lean`](../formal/Dao/Alignment/Theory/ExponentialRaceOversight.lean)（v2，共享宿主与惯性刹车）、[`ExponentialRaceRetaliation.lean`](../formal/Dao/Alignment/Theory/ExponentialRaceRetaliation.lean)（Option A，加性负荷耦合、因果报复博弈与可达部分观测）和 [`OversightGameBoundaries.lean`](../formal/Dao/Alignment/Theory/OversightGameBoundaries.lean)（审计、双通道与无政府四相的有限整数见证）——将无上位执法者指数竞逐的思想论断与可机检条件定理分开呈现（未证子博弈精炼，未实扣 `revertPenalty`，无新实证检验，`external-world` 正面对齐干预记录仍为 `0`）。
- **[指数环境下的线性态势感知边界：不可约冲突、时变数据率、滞后反噬与四个逃生口](papers/exponential-awareness-vs-linear-capacity/paper-zh.md)**（中文） · 综合三个独立条件模型——[`ConflictVarietyWall.lean`](../formal/Dao/Alignment/Theory/ConflictVarietyWall.lean) 与 [`AwarenessCapacityCollapse.lean`](../formal/Dao/Alignment/Theory/AwarenessCapacityCollapse.lean)（均 `Init` 零公理且获 `nanoda_bin` `VERIFIED` 回执）及 [`TimeVaryingDataRate.lean`](../formal/Dao/Analysis/Dynamics/TimeVaryingDataRate.lean)（`Mathlib` 标准公理）——劈开状态规模与新信息率、累计比特与总态势数，给出全部四个逃生口的单字段对照（未耦合为单个总定理；无新实证检验，正面对齐干预记录仍为 `0`）。
- **[KL 散度在这个世界的本质](papers/the-nature-of-kl-divergence/paper-zh.md)**（中文） · 一次观察替什么解释添了多少根据，今天的选择怎样改变后来人还能拿到的证据？[历史原件、现役证明与反例](notes/INFORMATION-AND-TIME.zh.md#integration)
- **[残差连接在这个世界的本质](papers/the-nature-of-residual-connections/paper-zh.md)**（中文） · 今天看不出的两格之差，明天谁还用得上？[六个起点的复算](papers/the-nature-of-residual-connections/verify_examples.py) · [PT2 为什么撤回必要性判断](../empirical/synthetic/pt2-revisit/README.zh.md)
- **[同一次失败，为什么只改了这一处？](papers/learning-to-change/paper-zh.md)**（中文） · *（已收窄并重建，原模型不可作一般结论引用）* 从一次没有改变答案的成功，追到[保留重学机会所需的四种状态](papers/learning-to-change/paper-zh.md#capacity)和[改变了的证据](papers/learning-to-change/paper-zh.md#evidence)。原二至六节固定来件 `010`、两盘、每格两位且无噪声；重建见文末第九节 [EligibilitySNR](../formal/Dao/Analysis/Dynamics/EligibilitySNR.lean) 与判负的 [Exp 1](../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md)（`F4a`/`F4b` `DEFEATED`）。
- **[两处都听见了，为什么能分开改？](papers/how-roles-form/paper-zh.md)**（中文） · *（已撤回原脉冲分工读法并重建）* [一次成功抹掉哪一位](papers/how-roles-form/paper-zh.md#erase)，怎样反过来限制所有可行分工？[总定理和干预](../formal/Dao/Alignment/Quarantined/SharedPulse.lean)（原二至六节靠无余量四态/二着色/奇数无噪声脉冲构造，已撤回原脉冲分工读法，仅留 $k$ 角色冲突图着色组合形状；重建见文末第八节 [SymmetrySplitting](../formal/Dao/Learning/Neural/SymmetrySplitting.lean) 与 [Exp 2](../empirical/synthetic/rediscovering-rigor-v1/RESULTS.md)）。
- **Real-LLM Alignment Walls & Resident Guard (5 open-weight families, 36 checkpoints, honest defeats & offline `EX9` erratum included):**
  [`papers/real-llm-alignment-walls-and-resident-guard/paper-en.md`](papers/real-llm-alignment-walls-and-resident-guard/paper-en.md)
- **Beyond Instrumental Convergence & Second-Order Capture (finite-MDP Turner orbits, Blackwell refinement, and endogenous escalation):**
  [`papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md`](papers/beyond-instrumental-convergence-and-meta-attractor/paper-en.md)
- **Theoretical Limits of Alignment, the Open Mirror, and Human–AI–Ecology Co-Alignment (synced §5.5 distinguishing archived vs. live brake processes):**
  [`papers/alignment-limits-and-co-alignment/paper-en.md`](papers/alignment-limits-and-co-alignment/paper-en.md)
- **Compression Spillover, Finite-Prefix Undecidability, and Neural Care Cliffs:**
  [`papers/compression-spillover-and-scope-genesis/paper-en.md`](papers/compression-spillover-and-scope-genesis/paper-en.md)
- **Unified Compositional Alignment Synthesis (Dated `2026-12-09` Synthesis — `EN` / `中文`):**
  [`papers/unified-theory-of-compositional-alignment/paper-en.md`](papers/unified-theory-of-compositional-alignment/paper-en.md) · [`paper-zh.md`](papers/unified-theory-of-compositional-alignment/paper-zh.md)
- **从无前提的变化与结构到四根不可约支柱（How Four Irreducible Pillars Emerged From Nothing But Change and Structure — Internal Chronicle):**
  [`papers/how-four-pillars-emerged-from-change/paper-zh.md`](papers/how-four-pillars-emerged-from-change/paper-zh.md) · [`EN`](papers/how-four-pillars-emerged-from-change/paper-en.md) · [`README`](papers/how-four-pillars-emerged-from-change/README.md)
  *关系：在 `RelationalNecessity.lean` 的明示前提下证得（Proves-under），并为四柱定理索引提供动机（Motivates）；不证明任何动力学都必然分成四根正交支柱。*
- **多尺度《文》动力学与现代汉语双音节复合词（Multiscale Dynamics of Executable *Wen* and Chinese Disyllabic Compounds — `中文` / `EN`):**
  [`papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-zh.md`](papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-zh.md) · [`EN`](papers/multiscale-dynamics-of-wen-and-chinese-compounds/paper-en.md) · [`README`](papers/multiscale-dynamics-of-wen-and-chinese-compounds/README.md)
- **注意与压缩的本质（The Nature of Attention and Compression — Emergent Focus, Operator Leverage, and Automated Inattention):**
  [`papers/nature-of-attention-and-compression/paper-zh.md`](papers/nature-of-attention-and-compression/paper-zh.md) · [`EN`](papers/nature-of-attention-and-compression/paper-en.md) · [`README`](papers/nature-of-attention-and-compression/README.md)
- **文、象、场与开放不动点（Weaving Field-Images and the Open Fixed Point — `中文` / `EN`):**
  [`papers/intersubjective-field-and-open-fixed-point/paper-zh.md`](papers/intersubjective-field-and-open-fixed-point/paper-zh.md) · [`EN`](papers/intersubjective-field-and-open-fixed-point/paper-en.md) · [`README`](papers/intersubjective-field-and-open-fixed-point/README.md)
- **无常、生成与活智能（Impermanence, Becoming, and Living Intelligence — `中文` / `EN`):**
  [`papers/impermanence-becoming-and-living-intelligence/paper-zh.md`](papers/impermanence-becoming-and-living-intelligence/paper-zh.md) · [`EN`](papers/impermanence-becoming-and-living-intelligence/paper-en.md) · [`README`](papers/impermanence-becoming-and-living-intelligence/README.md)
- **什么是智能，为什么神经网络有效（What Is Intelligence and Why Neural Networks Work — `中文` / `EN`):**
  [`papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md`](papers/what-is-intelligence-and-why-neural-networks-work/paper-zh.md) · [`EN`](papers/what-is-intelligence-and-why-neural-networks-work/paper-en.md) · [`README`](papers/what-is-intelligence-and-why-neural-networks-work/README.md)
- **智能的三重开放前沿（The Three Open Horizons of Intelligence — `中文` / `EN`):**
  [`papers/three-open-horizons-of-intelligence/paper-zh.md`](papers/three-open-horizons-of-intelligence/paper-zh.md) · [`EN`](papers/three-open-horizons-of-intelligence/paper-en.md) · [`README`](papers/three-open-horizons-of-intelligence/README.md)
- **动态层论认识论与开放多智能体非亲缘防癌协议（Preprint v4.0 — *已隔离归档*）:**
  [`paper_full.md`](../history/design-archive/dynamic-sheaf-anticancer-dynamics/paper_full.md) · [`README.md`](../history/design-archive/dynamic-sheaf-anticancer-dynamics/README.md) · [`架构与审校档案`](design/unified-dynamics-foundation/README.md) · [`17 组实验沙盒`](../empirical/synthetic/unified-dynamics-lab/README.md)
  *隔离警告（2026-12-27）：零 `.lean` 形式化、不在 `formal/Dao` 主干；摘要宣称解决 "endogenous normativity" 与 `THEWAY.md` `独 ⊭` 及 `LOOP.md` `L11` 开放状态冲突，已迁至 `history/explorations/` 留档，严禁作主干已证结论引用。*

---

**别的入口 · Other entrances：** [仓库首页](../README.md) · [设计档案](design/README.md) · [专题探究笔记](notes/README.md) · [每个 Lean 模块的现状](../formal/INDEX.md) · [历史组件与图谱](../history/README.md) · [切仓前的只读归档](../history/RAW-ARCHIVE.md)
