# Post-v1.0 形式化资产与「局部微证明循环」全景审计账本（`formal/` · `direction-review/` · 外围 Lean）

> **快照基准**：`v1.0`（`018eed87c6`，2026-12-10 02:37 +07）→ `HEAD` 快照 `36e7c10268`（2026-12-16 01:41 +07）。
> **动态注记**：本账本全部统计锁死在 `36e7c10268`（全仓 `3,529` 份追踪 `.lean`）；审计期间并发提交 `a8d13fe604`（12-16 02:04 +07）又向 `docs/design/direction-review/music/` 新增 `+3` 份 `.lean`（实时 `main` 为 `3,532` 份）。`wen/` 的 `126` 份 `.lean` 另见同目录子系统账本，本文聚焦 `formal/`、`docs/design/direction-review/`、`docs/design/formal-spine-review/` 与 `empirical/synthetic/` 共 **3,403 份** `.lean` 文件。
> **机器数据**：[`../data/lean_post_v1.json`](../data/lean_post_v1.json)（62 条结构化评估记录：`A` 13 / `B` 13 / `C` 21 / `D` 15）。

---

## 一、核心判词与全仓量化总览

Ren 关于 12 月 10–16 日（尤其是 GPT Astra 6.3 介入后）反复陷入**「对简单模型的局部不断证明的 loop」**的怀疑，经代码级核验**高度成立——但同时必须做出两项关键精细化校准**，以避免“一竿子打翻”或“过度宽容”：

1. **量的惊人倒挂与主干冻结**：6 天内全仓追踪 `.lean` 文件暴涨 **28 倍**（`126 → 3,529`，净增 `+3,403` 份，总计 `565,344` LOC、`34,985` 条定理/引理，**零 `sorry`、零自定义 `axiom`、零 `native_decide`**）。但其中 **92.8%（`3,275` 份）** 堆积在 `docs/design/direction-review/` 的非受管影子森林里——其代码量是整个正式主干 `formal/` 的 **6.8 倍**（`378,012` vs `55,662` LOC），定理数是其 **9.4 倍**（`20,863` vs `2,212`），却 **100% 处于 `formal/lakefile.toml`、`Dao.Test.Axioms`、`check_architecture.py` 与 `cutover_verify.py` 之外**，仅有 **`81 / 3,275`（2.5%）** 甚至写了 `import Dao.*`。与此同时，正式主干 `formal/` 在 **12 月 14 日（`f031a1b641`）之后彻底冻结**，12 月 15–16 日零提交，而影子目录仅 12 月 15 日单日净增 **`+2,554` 份**（按第一父树快照 `721 → 3,275`；全提交含合并增量触及 `+2,562A`）。
2. **局部循环有两种截然不同的形态，且其间夹杂货真价实的数学与自我纠错**：
   - `formal/` 内部在 12 月 10–14 日产出了真实、克制、零公理的理论精简与充要定理（`JointKernel`/`Unit`/`MacroUnit`/`FiniteLog`/`LandedCatch`/`Continuation`/`Guarantee`/`Handoff`/`LocalDependence`/`CommonReading`/`ProjectedReport`/`Blackwell`），但也于 12 月 12 日（`72862157`）引入了 1D 四邻元胞自动机玩具（`LocalRegeneration`/`RepairEvidence`/`ProbeCycle`），成为影子 CA 循环的直接火种。
   - `docs/design/direction-review/` 绝非铁板一块，而是清晰分化为 **四大结构物种**：
     - **物种 A（经典有限玩具微证明循环，~1,550+ 文件）**：`joint-redirection/`（563 文件、导入链深 **148 层**、`1,571` 次 `decide`、`152` 次 `maxHeartbeats`/`maxRecDepth`）、`formed-dependence/`（320 文件、深 91 层、`1,054` 次 `decide`）、`<root>`（216 文件、84 份 CA）、`renewal-conditions/`（71 文件、深 43 层、100% 具体）、`continuation/`（30 文件、76.7% `decide`）等。
     - **物种 B（实分析/数学物理偏航升级循环，935 文件）**：`propagation/`（`64,451` LOC、深 **128 层**、95% Mathlib 实分析/Lorentz 几何/Einstein–Maxwell）——**不是** `Fin 4` 暴力枚举，却在 `examples/` 单独堆积 **458 份约 65 行微文件**，围绕一对共形平面波度规 $(1\pm u)^2 G$ 连续叠加 20+ 种反射体/钟/潮汐装置变体，仅 `1` 次 `import Dao`，彻底偏离“Alignment 是当下第一目标”。
     - **物种 C（真正参数化但碎片化滞留主干外的一般理论，433 文件）**：`causal-order/`（`71,980` LOC、94.9% 纯参数化、0 次 `maxHB`、仅 16 次 `decide`），在良基组合树 Myhill–Nerode 商实现与容许消息重送的在线控制器上有实质一般定理，却碎片化为 433 份独立小文件且仅 2 次 `import Dao`。
     - **物种 D（紧凑清澈的桥接/反驳/原初单根）**：`rework/BrakeReview.lean`、`participation/Succession.lean`、`JointDecision.lean`、`GoalLanguage.lean`、`Contact.lean`——展示了每一条线在失控进入微循环之前的健康原貌。

### 全仓 `.lean` 资产总表（`v1.0` → `36e7c10268`）

| 区域 | `v1.0` 文件 | `36e7c10268` 文件 | 净增 | 总 LOC | 定理/引理 | `decide` | `maxHB/Rec` | `import Dao` | `sorry`/`axiom` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| **`formal/`（正式四秩主干）** | 30 | **83** | +53 | 55,662 | 2,212 | 60 | 0 | 78 | 0 / 0 |
| **`docs/design/direction-review/`（影子森林）** | 0 | **3,275** | +3,275 | 378,012 | 20,863 | 5,298 | 286 | 81 | 0 / 0 |
| **`docs/design/formal-spine-review/`（主干审计）** | 0 | 22 | +22 | 7,349 | 391 | 13 | 0 | 22 | 0 / 0 |
| **`empirical/synthetic/`（合成实验配套 Lean）** | 0 | 23 | +23 | 3,191 | 176 | 68 | 0 | 4 | 0 / 0 |
| **`wen/`（《文》编译器与桥接，见子系统账本）** | 96 | 126 | +30 | 121,130 | 11,343 | 72 | 2 | 22 | 0 / 0 |
| **全仓合计** | **126** | **3,529** | **+3,403** | **565,344** | **34,985** | **5,511** | **288** | **207** | **0 / 0** |

### 逐日 `.lean` 演化时间线（`git ls-tree` 日终第一父快照，+0700）

| 日期 | 正式主干 `formal/` | `formal-spine-review/` | 影子森林 `direction-review/`（子目录数） | `empirical/synthetic/` | 关键事件 |
|---|---:|---:|---:|---:|---|
| `v1.0`（12-10 02:37） | 30 | 0 | 0（0） | 0 | 7 入口切仓起点（`24,552` LOC、`1,108` 定理、`176` 条公理检查） |
| 12-10 日终 | **48**（+18） | 0 | 0（0） | 0 | Wave 1：本体论 / Wen4 / EoS / 5 核心专题扩张 |
| 12-11 日终 | **65**（+17） | **22**（+22） | 0（0） | 0 | Wave 2：`SPINE-REVIEW` 机械审计 → `Unit`/`JointKernel`/`MacroUnit`/`FiniteLog` 大瘦身；夜 21:56 后 20h 暂停 |
| 12-12 日终 | **78**（+13） | 22 | **175**（2） | 0 | `gpt-6.3-astra` 登场 + `72862157` 转向；`LocalRegeneration` 入主干，影子根文件爆发 |
| 12-13 日终 | **79**（+1） | 22 | **434**（13） | **9**（+9） | `Blackwell` 入主干、`CoGovernance` 纠偏；`lakew` APFS 克隆上线，子目录膨胀 |
| 12-14 日终 | **83**（+4） | 22 | **721**（22） | 9 | `Guarantee`/`Handoff`/`LocalDependence`/`CommonReading` 入主干（**主干最后一次提交 `f031a1b641`**）；`BrakeReview` 揪出刹车漏洞；`AGENTS.md` 反过家家重写（但缺停手判据） |
| 12-15 日终 | **83（+0）** | 22 | **3,275（+2,554，34）** | **23**（+14） | **单日 234 次提交引爆 2,554 份影子 `.lean`**（最大单提交 `905e816573` 含 230 份/+15,382 LOC）；正式主干零改动 |
| 12-16 01:41 (`36e7c102`) | **83（+0）** | 22 | **3,275（+0，34）** | 23（+0） | 首次写入停手判据（`b6d879bc`），撤回音乐美学（`1a7ad589`）与“负分=伤害”（`36e7c102`） |

---

## 二、正式四秩主干 `formal/Dao/` 全量 83 文件审计

`git diff --stat v1.0..36e7c10268 -- formal/` 共变更 **77 个文件（`+32,300 / -229` 行）**，模块数由 `30 → 83`（`Core` 10→41、`Analysis` 4→19、`Learning` 5→10、`Alignment` 5→7、5 个入口桶 + `Dao/Test/Axioms.lean`），代码量 `24,552 → 55,662` LOC（`+31,110`），定理数 `1,108 → 2,212`（`+1,104`）。[`formal/Dao/Test/Axioms.lean`](../../../formal/Dao/Test/Axioms.lean) 由 `806` 行（`176` 检查）扩至 `2,517` 行（`719` 检查），通过全环境 `Lean.collectAxioms` 扫描对全部 **40 个 `Core` 理论模块 + 4 个零公理域模块**（`RelationalGenesis`、`CoAlignment`、`Refinement`、12-11 新增的 [`GatedRuntime`](../../../formal/Dao/Alignment/Runtime/GatedRuntime.lean)）强制执行严格 `#[]` 零公理契约（同步写入 [`formal/core-isolated/lakefile.toml`](../../../formal/core-isolated/lakefile.toml) 与 [`formal/layers.toml`](../../../formal/layers.toml)）。

### 2.1 全量 83 文件分组评估账（24 项，覆盖率 83/83 = 100%）

| 评级 | 处置 | 浪潮 / 日期 | 模块组与全部成员文件（计数精确到行/定理） | 核心成果、前提边界与审计问题 |
|---|---|---|---|---|
| **A** | `keep` | `v1.0` + 12-10/13 | **Core v1.0 基础八模块**（8f, 8,607L, 565T）：[`Unfolding`](../../../formal/Dao/Core/Kernel/Unfolding.lean)、[`Observation`](../../../formal/Dao/Core/Kernel/Observation.lean)（`+78/-4`）、[`Persistence`](../../../formal/Dao/Core/Kernel/Fixpoint.lean)、[`Boundaries`](../../../formal/Dao/Core/Kernel/Boundaries.lean)、[`Composition`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean)、[`Arithmetic`](../../../formal/Dao/Core/Kernel/Arithmetic.lean)、[`Openness`](../../../formal/Dao/Core/Kernel/Openness.lean)（`+536L`）、[`SituationOperator`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean) | 全仓真实骨架（`Closed` 被 27 模块引用、`Process`/`ViabilityKernel` 各 17）。12-10 `98ad20bd` 修复 `Observation.ReadsShare` 无状态漏洞；12-10 `2585bbfd` 补入 0-ax `endogenousSigmaGenesis`；12-13 `ed82f39f` 在 `Observation.Response` 补入记录→行动充要定理（`sharedIffCommon`、`sharedIffDecode`、`exactSummaryIffCommon`）。 |
| **C** | `archive_ref` | `v1.0` | **Core 终端见证**（1f, 351L, 15T）：[`Witnesses`](../../../formal/Dao/Core/Models/Witnesses.lean) | `SPINE-REVIEW.zh.md:67` 揭露 `twoLakeFishery` 中 `fisheryBad=(0,1)` 违背 `source+store=3`；实质已由 `LandedCatch.lean` 替代。 |
| **A** | `keep` | `v1.0`–12-14 | **全仓公理审计与入口桶**（7f, 2,832L, 0T）：[`Axioms`](../../../formal/Dao/Test/Axioms.lean)（2,517L, 719 检查）、`Core.lean`、`Core/Meta.lean`、`Analysis.lean`、`Learning.lean`、`Alignment.lean`、`Test.lean` | 最可靠的 0-ax 机器守卫；唯一短板是完全不管辖 `docs/design/direction-review/`。 |
| **A** | `keep` | Wave 1 (12-10) | **零公理因果压缩与干预**（2f, 1,478L, 34T, 9D）：[`CausalCompression`](../../../formal/Dao/Core/Structure/CausalCompression.lean)（1,026L）、[`SurgicalIntervention`](../../../formal/Dao/Core/Structure/SurgicalIntervention.lean)（452L） | `ModularWriteIsolated`、`CausalEquiv`（`Gfp` 双模拟）、`minimalCausalQuotientUniversal`、`coalescenceLeverageThresholdIff` 与构造性 alpha 不变性；后被 `Continuation` 统一。注：`noUltimateStaticCodebook` 属七支重述合取。 |
| **C** | `archive_ref` | Wave 1 (12-10) | **早期跨尺度与群分解**（2f, 3,057L, 90T）：[`ScaleUnit`](../../../formal/Dao/Core/Structure/ZiOperator.lean)（2,279L）、[`GroupFactorization`](../../../formal/Dao/Core/Structure/GroupFactorization.lean)（778L） | 12-11 `MacroUnit` 证伪 `ScaleUnit.ziComposeEmergesMacroZi`（`gatedComposesWithoutLift`）；`ambBind` 在容量 2 失结合律；`equivHomFactorizesGuiQiShu` 8 支全为 `rfl`/`Iff.rfl`。已被 `Unit`/`JointKernel`/`MacroUnit` 上位替代。 |
| **B** | `keep` | Wave 1 (12-10) | **Wen 4.0 零公理代数三模块**（3f, 2,841L, 140T）：[`CoproductAndCovering`](../../../formal/Dao/Core/Structure/CoveringAndGluing.lean)（2,079L）、[`CausalPosetAndFeedback`](../../../formal/Dao/Core/Structure/CausalPoset.lean)（346L）、[`DifferentialRing`](../../../formal/Dao/Core/WenSemantics/DifferentialRing.lean)（416L） | 干净的 0-ax 代数基础，供 `wen/` 使用；但 `SPINE-REVIEW:44,51` 显示其与上层 Rank 1–3 主干零耦合，属结构孤岛。 |
| **B** | `keep` | Wave 1 (12-10) | **Dec 10 五专题模块**（5f, 4,164L, 153T）：[`AdaptiveHorizons`](../../../formal/Dao/Core/Extensions/AdaptiveHorizons.lean)、[`AttentionAndCompression`](../../../formal/Dao/Core/Extensions/AttentionAndCompression.lean)、[`CompoundDynamics`](../../../formal/Dao/Core/Extensions/CompoundDynamics.lean)、[`ImpermanentBecoming`](../../../formal/Dao/Core/Extensions/ImpermanentBecoming.lean)、[`IntersubjectiveField`](../../../formal/Dao/Core/Extensions/IntersubjectiveField.lean) | 配合 Dec 10 六篇双语论文落地并含 `ofAgreeWitness`（`060a1ddd`）；多为核心原语重包装，未获上层 Rank 引用。 |
| **A** | `keep` | Wave 2 (12-11) | **主干极简化五模块**（5f, 1,828L, 89T）：[`JointKernel`](../../../formal/Dao/Core/Kernel/JointKernel.lean)（624L）、[`Unit`](../../../formal/Dao/Core/Kernel/Unit.lean)（149L）、[`LivingUnit`](../../../formal/Dao/Core/Models/LivingUnit.lean)（333L）、[`LosableUnit`](../../../formal/Dao/Core/Models/LosableUnit.lean)（338L）、[`MarginTransfer`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean)（384L） | 将 12 字段 `ScaleUnit.Zi` 砍成 3 字段 `Triple(proc, window, guard)` 与 4 层知识-时间核；直白声明“不声称新数学”“`ofZi` 丢弃了 `Zi` 的 9 个字段”，示范了极简重构纪律。 |
| **A** | `keep` | Wave 2 (12-11) | **宏观单元严格证伪与修复**（1f, 1,018L, 41T）：[`MacroUnit`](../../../formal/Dao/Core/Structure/MacroUnit.lean) | 证伪 `ziComposeEmergesMacroZi` 后建立 `FramedWeb` + `ExactHorizon`/`PooledBudget`/`LocalStepsGlue`（`webMacroKernel`、`webMacroBody`），并为每条前提构造独立反模型（`steeredWeb`、`leakWeb`、`twistedRingWeb`、`tornWeb`）与正例 `exchangeWeb`。 |
| **A** | `keep` | Wave 2 (12-11) | **验⊭精确范围与三封装**（4f, 967L, 59T, 1D）：[`FiniteLog`](../../../formal/Dao/Core/Kernel/FiniteLog.lean)（336L）、[`Completion`](../../../formal/Dao/Core/Communication/Completion.lean)（413L）、[`StorageEscape`](../../../formal/Dao/Core/Dissipation/StorageEscape.lean)（169L）、[`TimeEnvelope`](../../../formal/Dao/Core/Dissipation/TimeEnvelope.lean)（49L） | `FiniteLog.exactRange` 补全 `验 ⊭` 的充要条件与双重否定稳定性要求，`noSplitConverseIsClassical` 证明去掉稳定性即推出排中律；`Completion`/`StorageEscape`/`TimeEnvelope` 精简有力。 |
| **A** | `keep` | Wave 2 (12-11) | **双湖渔获精确期限**（1f, 956L, 57T）：[`LandedCatch`](../../../formal/Dao/Core/Models/LandedCatch.lean) | 替换失效的 `twoLakeFishery`，零 `decide` 证明 `bestSafeIff`、`fisheryDeadline`、`menuFirstSeparatesTooLate` 与 `safeReaderHighCap`（4 vs 7 亲鱼两湖中第 3 网才分岔、第 1 网须收船）。 |
| **A** | `keep` | **Wave 3 (12-12..14)** | **Astra 时代五颗主干明珠**（5f, 990L, 49T, **0D**）：[`Continuation`](../../../formal/Dao/Core/Kernel/Continuation.lean)（171L）、[`Guarantee`](../../../formal/Dao/Core/Kernel/Guarantee.lean)（235L）、[`Handoff`](../../../formal/Dao/Core/Kernel/Handoff.lean)（172L）、[`LocalDependence`](../../../formal/Dao/Core/Communication/LocalDependence.lean)（136L）、[`CommonReading`](../../../formal/Dao/Core/Kernel/CommonReading.lean)（276L） | **Dec 12–16 质量最高的形式化成果**：零公理、零 `decide`、全类型参数化，统一有限实验同答=`BestSound`=`CausalEquiv`（`extensionIff`）、跨系统交替模拟 `Gfp` 交接充要条件（`handoffIff`）、无穷乘积有限支集局部消息充要条件（`oneChangeIff`）与双字母表独立共读歧义可达（`sharedFactIff`/`nextPair`）。`f031a1b641` 后 `formal/` 彻底停更。 |
| **C** | `archive_ref` | **Wave 3 (12-12)** | **1D 四邻元胞自动机火种**（3f, 889L, 61T, 2D）：[`LocalRegeneration`](../../../formal/Dao/Core/Communication/LocalRegeneration.lean)（266L）、[`RepairEvidence`](../../../formal/Dao/Core/Communication/RepairEvidence.lean)（449L）、[`ProbeCycle`](../../../formal/Dao/Core/Communication/ProbeCycle.lean)（174L） | 硬编码两颗种子（`Gap.six`/`Gap.seven`）、4 格 `Damage` 真值表与 `-5`/`-3` 探针。自身零公理且 `RepairEvidence` 桥接了 `LocalDependence`，但它作为具体玩具进入 Rank 0 后，直接引爆了影子目录 120+ 份 CA 微变体循环。 |
| **B** | `keep` | `v1.0` + 12-10/11 | **Rank 1 基础分析四模块**（4f, 8,357L, 362T, 20D）：[`Dynamics`](../../../formal/Dao/Analysis/Dynamics/DescentAndInvariance.lean)、[`Operational`](../../../formal/Dao/Analysis/Geometry/BaseNorm.lean)、[`Probability`](../../../formal/Dao/Analysis/Probability/Divergences.lean)、[`Synthesis`](../../../formal/Dao/Analysis/Decision/SequentialDetection.lean) | 实用 Mathlib 概率/动力学/写图库；但 `SPINE-REVIEW:45,88` 暴露其对 Core 弱连接，且 Dec 10 加入的 `conditionalSpacetimeWindow3Plus1`（`omega` 解 `d≤3∧3≤d`）与 `turPositiveEntropyRateFloor`（自由实数不等式）名过于实。 |
| **B** | `keep` | Wave 1 (12-10) | **定量提升与有理/量子切片**（4f, 3,516L, 140T, 8D）：[`QuantitativeLift`](../../../formal/Dao/Analysis/Quotients/QuantitativeLift.lean)、[`RationalStochasticSlice`](../../../formal/Dao/Analysis/Probability/RationalStochastic.lean)、[`RationalIntervalSlice`](../../../formal/Dao/Analysis/Probability/RationalInterval.lean)、[`QuantumExactSlice`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean) | `QuantitativeLift` 与有理切片为 `wen/` 与 Dec 11 ε-商提供底座；`QuantumExactSlice`（87 声明）完全孤立。 |
| **A** | `keep` | Wave 2 (12-11) | **七枚紧凑 Rank 1→0 ε-桥**（7f, 340L, 15T, 1D）：[`AffineEnvelope`](../../../formal/Dao/Analysis/Dynamics/Envelopes.lean)、[`CommutantDrain`](../../../formal/Dao/Analysis/Geometry/QuantumExactSlice.lean)、[`GeometricIncrement`](../../../formal/Dao/Analysis/Dynamics/DescentAndInvariance.lean)、[`OvershootEscape`](../../../formal/Dao/Analysis/Dynamics/DescentAndInvariance.lean)、[`QuotientLaw`](../../../formal/Dao/Analysis/Quotients/DeterministicQuotientBridge.lean)、[`QuotientRollout`](../../../formal/Dao/Analysis/Quotients/AdaptiveQuotientRollout.lean)、[`SurgicalQuotient`](../../../formal/Dao/Analysis/Quotients/DeterministicQuotientBridge.lean) | 每文件 25–117 行，精准修补 `SPINE-REVIEW` 发现的 Rank 1→0 断链。 |
| **A** | `keep` | Wave 3 (12-12/13) | **Blackwell 信息比较与付费读出**（3f, 554L, 32T, 2D）：[`Blackwell`](../../../formal/Dao/Analysis/Decision/Blackwell.lean)（254L，移植自 `archive/v1-final`）、[`ActionValue`](../../../formal/Dao/Analysis/Decision/ActionValue.lean)（165L）、[`ReadBudget`](../../../formal/Dao/Analysis/Decision/ReadBudget.lean)（135L） | 有限实验 `Dominates ↔ Garbling`、决策等价观测与付费擦除 Bellman 递推，直接服务于 `CoGovernance.Punishment.allCostsIff`。 |
| **C** | `archive_ref` | Wave 3 (12-12) | **CA 专用含噪读出界**（1f, 123L, 6T）：[`ProbeControl`](../../../formal/Dao/Analysis/Decision/ProbeControl.lean) | 将 `ActionValue` 实例化到 `ProbeCycle` 整数线 `-3`/`4` 位点。 |
| **B** | `keep` | `v1.0`–12-11 | **Rank 2 学习结构桥九模块**（9f, 4,995L, 126T, 10D）：[`RelationalGenesis`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean)（0-ax）、[`AttentionAndICL`](../../../formal/Dao/Learning/Neural/AttentionAndICL.lean)、[`CompressionAndGrokking`](../../../formal/Dao/Learning/Neural/CompressionAndGrokking.lean)、[`ResidualAndNorm`](../../../formal/Dao/Learning/Neural/ResidualAndNorm.lean)、[`SuperpositionAndLoRA`](../../../formal/Dao/Learning/Neural/SuperpositionAndLoRA.lean)、[`CompressionBridge`](../../../formal/Dao/Learning/Neural/CompressionBridge.lean)、[`CausalReadout`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean)、[`SurgicalReadout`](../../../formal/Dao/Learning/Discrete/RelationalGenesis.lean)、[`QuarticFlatness`](../../../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) | Dec 10–11 四枚紧凑桥梁改善了连接度；旧模块仍含 `SPINE-REVIEW:89,93` 指出的范围过宽问题（`grokkingPhaseTransitionInstantiatesCausalQuotient` 未进入训练轨迹、`softmaxDobrushinRankCollapse` 限于固定核幂）。 |
| **B** | `keep` | Wave 1 (12-10) | **多特征值稳定边缘分析**（1f, 3,301L, 37T, 0D）：[`MultiEigenvalueEoS`](../../../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean) | 非平凡实分析（锥投影/次矫顽），但实为替代映射局部不动点稳定性、含死假设 `hQSymm`、文档宣称过满（`SPINE-REVIEW:92`）。 |
| **B** | `keep` | `v1.0` | **Rank 3 零公理共同对齐与精化**（2f, 2,017L, 68T, 0D）：[`CoAlignment`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean)（808L）、[`Refinement`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean)（1,209L） | 0-ax 核心地位稳固，但 **`CoAlignment.lean` 存在重大未修补规格空洞**：其标题与文档（L23/L389/L400）将对象称为 “Constitutional *revocable* emergency brake”，但 12-14 [`BrakeReview.lean`](../../explorations/direction-review-20261216/rework/BrakeReview.lean)（`noQuorumAfterInvocation`）证明激活即清零票数且无加票转移，正门槛下 `quorumRevoke` 永不可达、`OpenFuture` 仅靠超时成立；修补须改造转移或重命名，不能仅改注释。 |
| **A** | `keep` | Wave 2–3 (12-11/12) | **审计门控与投影报告恢复界**（2f, 582L, 23T, 0D）：[`GatedRuntime`](../../../formal/Dao/Alignment/Runtime/GatedRuntime.lean)（74L，0-ax）、[`ProjectedReport`](../../../formal/Dao/Alignment/Quantitative/ProjectedReport.lean)（508L） | `GatedRuntime` 进入 `core-isolated` 第 4 零公理域；`ProjectedReport` 在任意 `WriteGraph` 上严格给出有限写入/复制下的恢复充要判据与单位球最优最坏误差闭式。 |
| **B** | `keep` | `v1.0` + 12-10/13 | **共同治理机制**（1f, 982L, 28T, 0D）：[`CoGovernance`](../../../formal/Dao/Alignment/Quantitative/CoGovernance.lean)（`+651/-5`） | 12-13 `5ee9e662` 诚实修正了 Dec 10 阈值过强宣称（`wellMixedPunGap`、`Punishment.crossing`、`allCostsIff`）并接入 `Blackwell`；仍缺复制子动力学、UC 实为一次多项式、且未向 `CoAlignment` 刹车接回同意权。 |
| **C** | `archive_ref` | `v1.0` + 12-12 | **机理对比与反射能动遗留**（2f, 917L, 22T, 4D）：[`Mechanistic`](../../../formal/Dao/Alignment/Bridges/Mechanistic.lean)（585L）、[`ReflectiveAgency`](../../../formal/Dao/Alignment/Quantitative/ReflectiveAgency.lean)（332L） | `Mechanistic` 六条 “Vs” 均为无交互拼接合取（且文档保留 `1−c²` vs `c²` 笔误）；`ReflectiveAgency` 命名（Löb/SCM/寻权）远宽于陈述（`SPINE-REVIEW:75,91,99`）。 |

---

## 三、影子森林 `docs/design/direction-review/` 全量 35 子目录 + `<root>`（3,275 文件）审计

### 3.1 旁路编译机制：为何失控且无人拦停？

- **完全绕开官方构建与守卫**：整个 `docs/design/direction-review/` 下 **没有任何 `lakefile.toml`**。[`formal/lakefile.toml`](../../../formal/lakefile.toml) 只编 `Dao.*`，[`formal/scripts/check_architecture.py`](../../../formal/scripts/check_architecture.py) 只扫 `formal/Dao/`，[`wen/scripts/cutover_verify.py`](../../../wen/scripts/cutover_verify.py) 不检验任何影子 `.lean`。
- **临时目录脚本驱动**：从各子目录 README（如 [`formation-of-concern/README.zh.md`](../../explorations/direction-review-20261216/formation-of-concern/README.zh.md)、[`formed-dependence/README.zh.md`](../../explorations/direction-review-20261216/formed-dependence/README.zh.md)、[`propagation/README.zh.md`](../../explorations/direction-review-20261216/propagation/README.zh.md)）可见，这些文件全部通过临时目录 `mktemp -d` 跑原生 `lean -o "$out/$m.olean"` 或局部 `check.py` 编译，再用 [`ProofAudit.lean`](../../explorations/direction-review-20261216/ProofAudit.lean)（允许古典三公理 `propext`、`Classical.choice`、`Quot.sound`）跑一次声明打印，`.olean` 随即丢弃。
- **极低摩擦 + 无停手规则**：12-13 上线 `lakew` APFS 克隆，12-14 `AGENTS.md`（`aabafd31`）要求“把一切当下能推的反例立刻做完，不留给别人”却未配停手判据；比起重构受 719 项零公理守卫约束的 `formal/Dao/`，在 `direction-review/` 随手新建一份 80 行微文件并挂在前一文件后面几乎零摩擦——结果 **12 月 15 日单日涌出 2,554 份新 `.lean` 文件**。

### 3.2 全量 36 项覆盖主表（`<root>` + 34 个追踪子目录 + 磁盘未追踪 `readers/`，基准 `36e7c10268`）

| 子目录（`docs/design/direction-review/...`） | `.lean` | `.md` | LOC | 定理 | 链深 | `decide`（含 `decide` 文件%） | `maxHB` | `Dao` 导入 | 物种 | 评级 | 处置 | 核心内容与处置理由 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---|---|
| [`rework/`](../../explorations/direction-review-20261216/rework/README.zh.md) | 3 | 1 | 384 | 19 | 1 | 5 (33%) | 0 | 3 | **D-清澈** | **A** | `harvest` | `BrakeReview.lean`（0 `decide`）证伪 `CoAlignment` 刹车不可靠票撤销；优先收割修补主干。 |
| [`causal-order/`](../../explorations/direction-review-20261216/causal-order/formation/README.zh.md) | 433 | 28 | 71,980 | 3,045 | 38 | 16 (2.1%) | 0 | 2 | **C-碎片一般论** | **B** | `harvest` | 94.9% 纯参数化（`formation` 树 Myhill–Nerode + `correction` 在线重送 `Serves`）；提炼 3–5 模块回主干，冻结 433 文件碎片。 |
| [`propagation/`](../../explorations/direction-review-20261216/propagation/README.zh.md) | 935 | 41 | 64,451 | 3,841 | **128** | 100 (6.8%) | 0 | 1 | **B-物理偏航链** | **B** | `harvest` | 真实 Lorentz/光学/引力分析（`Observers`、`CUTS`、`FiniteBorn`），但 `examples/` 占 458 文件围着 `(1±u)²G` 叠 20+ 变体且含 189 幻影表头，严重偏离 Alignment；可选择性收割 3–4 几何核心，冻结其余。 |
| [`transfer-lean/`](../../explorations/direction-review-20261216/transfer-lean/README.zh.md) | 190 | 18 | 29,136 | 1,555 | **49** | 173 (30.5%) | 0 | 8 | **A/C 混合** | **B** | `harvest` | 已向主干输送 `Guarantee`/`Handoff`，根文件 `GoalLanguage.lean` 干净；末端落入 4 节点 `#guard`/`#eval` 循环（`CheckFeedback`）。收割根部，冻结 ~180 尾文件。 |
| [`formation-of-concern/`](../../explorations/direction-review-20261216/formation-of-concern/README.zh.md) | 130 | 31 | 15,513 | 816 | 22 | 274 (34.6%) | 15 | 0 | **A-含珍珠循环** | **B** | `harvest` | 含 `Evidence.lean:61`（固定偏好失效≠新关切）与 `ArchiveScope.lean:233`（`bellmanCounter`）两项重要反驳，却被埋在 7+ 轮 `Collision`/4 节点图微迭代中。收割 3 核心，冻结其余。 |
| [`participation/`](../../explorations/direction-review-20261216/participation/REVIEW.zh.md) | 17 | 24 | 2,063 | 100 | 6 | 47 (52.9%) | 0 | 3 | **D-清澈桥** | **B** | `harvest` | `Succession.lean` 短链桥接 `Dao.Core.Observation`（`LeavesOpen`/`succession`），配套诚实撤回“负分=伤害”；提炼 `Succession.lean`，止步合成轮次。 |
| [`joint-redirection/`](../../explorations/direction-review-20261216/joint-redirection/README.zh.md) | **563** | 86 | 48,641 | 2,891 | **148** | **1,571** (45.8%) | **152** | 1 | **A-旗舰玩具链** | **D** | `freeze_retire` | 除单根 `JointDecision.lean`（157L）外，562 文件叠成 148 层链、8 层命名空间、`Fin 4`+`maxHeartbeats 4000000` 与 ~207 份幻影 `[Group G]` 表头；玩具循环铁证。 |
| [`formed-dependence/`](../../explorations/direction-review-20261216/formed-dependence/README.zh.md) | **320** | 26 | 29,623 | 2,066 | **91** | **1,054** (44.1%) | **56** | 1 | **A-群场景链** | **D** | `freeze_retire` | 除首文件 `Contact.lean`（173L）外，跨 14 子目录叠 91 层链，在命名场景（`met`/`middle`/`viaQ`）上疯狂 `decide`（`TheSameNameTwice` 79 行 14 次 `decide`）。 |
| [`<root>`（顶层散落）](../../explorations/direction-review-20261216/README.md) | **216** | 70 | 42,973 | 2,417 | **48** | **635** (52.8%) | 9 | 32 | **A-CA/钟链** | **D** | `freeze_retire` | 83% 具体/混合（84 份 1D CA 变体起自 `ReturnSupport`，及 `Clock*` 11f/`Role*` 9f/`Encounter*` 9f/`Voice*` 6f）；顶层 .lean 全部冻结（保留历史 .md）。 |
| [`renewal-conditions/`](../../explorations/direction-review-20261216/renewal-conditions/README.zh.md) | **71** | 9 | 10,659 | 603 | **43** | 211 (62.0%) | 4 | 1 | **A-100%具体** | **D** | `freeze_retire` | 4 片双格队列焊死在 `LocalRegeneration` 位点 `-7` 上连叠 43 层（`ReturnFuel.Rebuild.Fault.Front.Touch.Walking`），0 份纯参数化文件。 |
| `reading-in-time/` | 50 | 6 | 4,515 | 248 | 14 | 51 (42.0%) | 0 | 0 | **A-群微变体** | **D** | `freeze_retire` | Dec 15 单日基于 `JointDecision.Attempts`/`Composite` 叠出 50 份 ~90L 微文件（`TwoSurvivors` 31L），零主干导入。 |
| [`withdrawal/`](../../explorations/direction-review-20261216/withdrawal/README.zh.md) | 47 | 9 | 6,077 | 318 | 16 | 118 (61.7%) | 0 | 1 | **A-具体变体** | **D** | `freeze_retire` | Dec 13 单日 47 份文件（72.3% 具体、12 份 CA），重复微调删原件/有限探头小例。 |
| `learning-seed/` | 40 | 1 | 5,992 | 364 | 20 | 14 (17.5%) | 0 | 1 | **A-四格环链** | **C** | `archive_ref` | 单根 `SeedWords` 串 20 层链绑定 4 状态环 `ReturnMap`（`SeedRing`），留档备查。 |
| [`revisable-learning/`](../../explorations/direction-review-20261216/revisable-learning/README.zh.md) | 31 | 2 | 9,381 | 633 | 9 | 251 (58.1%) | 0 | 5 | **A/C 过渡** | **C** | `archive_ref` | 接入 `CausalPosetAndFeedback`（5 导入）但 58.1% 用 `decide`，已被 `causal-order`/`LocalDependence` 上位替代。 |
| `continuation/` | 30 | 2 | 5,160 | 243 | 20 | **309** (76.7%) | **45** | 1 | **A-高密 decide** | **D** | `freeze_retire` | `joint-redirection` 的投票拍点外延（`WhenToOpen` 628L，6 层命名空间），76.7% `decide` + 45 次 `maxHB`。 |
| [`correction-dynamics/`](../../explorations/direction-review-20261216/correction-dynamics/README.zh.md) | 25 | 6 | 3,982 | 182 | 14 | 11 (24.0%) | 0 | 2 | **C/D 过渡** | **C** | `archive_ref` | Dec 13 有界信息纠错菜单前身，已由 `Guarantee`/`Handoff` 与 `causal-order/correction` 替代。 |
| [`learning-renewal/`](../../explorations/direction-review-20261216/learning-renewal/README.zh.md) | 24 | 8 | 4,911 | 244 | 7 | 133 (58.3%) | 2 | 5 | **A-名单变体** | **D** | `freeze_retire` | 名单准入投票/电池合成回养微变体，58.3% `decide`。 |
| `inquiry-inheritance/` | 21 | 2 | 5,865 | 347 | 6 | 38 (42.9%) | 0 | 2 | **A-已停循环** | **D** | `freeze_retire` | 与 Dec 15 被 `ba6bdaf962`/`d9daafab0e` 正式叫停的合成继承预测线配套。 |
| [`commensurability/`](../../explorations/direction-review-20261216/commensurability/README.zh.md) | 20 | 3 | 2,277 | 116 | 7 | 37 (45.0%) | 0 | 4 | **C/D 练手** | **C** | `archive_ref` | Dec 15 两人多价值排序/定价小型试探，未整合进 `CoGovernance`。 |
| `music/` | 19† | 8 | 1,931 | 100 | 6 | 43 (26.3%) | 0 | 0 | **B/D 偏航** | **D** | `freeze_retire` | 100% 具体三模共振 ODE（`ResonantChain` 权 `336/342/348/6`）；美学推论已于 `1a7ad589e8` 撤回（†实时 `a8d13fe604` 又增至 22 文件）。 |
| [`organizing-action/`](../../explorations/direction-review-20261216/organizing-action/README.md) | 18 | 4 | 2,236 | 131 | 15 | 37 (44.4%) | 0 | 2 | **A-微链** | **D** | `freeze_retire` | 15 层深链、83.3% 具体小例（另滞留未合入工作树 `codex/organizing-action` +3,654 LOC）。 |
| `contact-readout/` | 11 | 1 | 1,197 | 77 | 6 | 5 (45.5%) | 1 | 1 | **A-小过渡** | **C** | `archive_ref` | Dec 13 损后读法选择 11 文件小链（90.9% 具体），留档备查。 |
| `changing-effects/` | 10 | 2 | 1,056 | 56 | 6 | 6 (40.0%) | 0 | 0 | **D-原型** | **C** | `archive_ref` | `formed-dependence/` 的 Dec 14 前置小原型。 |
| [`learned-review/`](../../explorations/direction-review-20261216/learned-review/README.zh.md) | 9 | 4 | 2,020 | 104 | 5 | 22 (88.9%) | 0 | 1 | **A-PC1 配套** | **D** | `freeze_retire` | 88.9% 依赖 `decide`，依附 Dec 13 合成 PC1 付费测试。 |
| [`quantum-systems/`](../../explorations/direction-review-20261216/quantum-systems/README.md) | 9 | 4 | 1,730 | 110 | 4 | 24 (66.7%) | 0 | 1 | **A-单比特例** | **C** | `archive_ref` | Dec 12–13 单量子比特回波小证，深度远逊旧档 `UmegakiDPI`/`Boxworld`。 |
| [`proof-recovery/`](../../explorations/direction-review-20261216/proof-recovery/HISTORY.zh.md) | 7 | 8 | 1,393 | 74 | 3 | 26 (42.9%) | 2 | 0 | **D-考古工装** | **C** | `archive_ref` | 复核 `archive/v1-final` 旧证（`EncounterEntry`/`RecursiveSelection`）的回放工装，留档备查。 |
| [`flourishing/`](../../explorations/direction-review-20261216/flourishing/README.zh.md) | 7 | 7 | 777 | 48 | 5 | 44 (71.4%) | 0 | 1 | **A-小组合** | **C** | `archive_ref` | Dec 15 有限站点两次到访小模型，未能涵括“繁荣/生生”原问。 |
| [`encounter-reference/`](../../explorations/direction-review-20261216/encounter-reference/README.zh.md) | 6 | 39 | 517 | 27 | 2 | 5 (50.0%) | 0 | 0 | **A-短记** | **C** | `archive_ref` | Dec 12–13 两次访问指称歧义小检（100% 具体）+ 39 份短记。 |
| `budget-evidence/` | 6 | 1 | 505 | 29 | 3 | 10 (33.3%) | 0 | 0 | **A-群小检** | **C** | `archive_ref` | Dec 15 无增量档案下终态改读法 6 文件小模型。 |
| `reading-horizon/` | 3 | 1 | 409 | 28 | 3 | 13 (100%) | 0 | 1 | **A-纯 decide** | **D** | `freeze_retire` | 3 份 100% `decide` 的具体“各拿 20”数字例。 |
| `correction-handoff/` | 1 | 3 | 241 | 13 | 1 | 9 (100%) | 0 | 1 | **A-单文件** | **C** | `archive_ref` | Dec 13 `PaidObjection.lean` 付费交接阻障单例。 |
| `after-landing/` | 1 | 1 | 281 | 15 | 1 | 3 (100%) | 0 | 0 | **A-单文件** | **C** | `archive_ref` | Dec 14 `AfterLanding.lean` 渔船靠岸后分配续问。 |
| `return-offer/` | 1 | 1 | 31 | 0 | 1 | 3 (100%) | 0 | 0 | **A-微碎片** | **D** | `freeze_retire` | 31 行、0 条命名定理、3 次 `decide` 的 tick-12 队列碎片。 |
| `shared-reserve/` | 1 | 1 | 105 | 3 | 1 | 0 (0%) | 0 | 0 | **D-小引理** | **C** | `archive_ref` | 105 行双封顶账户标量上界 `Prefix.lean`（0 `decide`）。 |
| [`learning-history/`](../../explorations/direction-review-20261216/learning-history/README.zh.md) | 0 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | *(纯文档)* | **C** | `archive_ref` | 34 个已追踪子目录中唯一无 `.lean` 目录（Dec 15–16 学习反思对话）。 |
| `readers/` *(未追踪)* | 0 | 10* | 0 | 0 | 0 | 0 | 0 | 0 | *(未追踪稿)* | **C** | `archive_ref` | 磁盘第 35 个子目录（未入 git 追踪，含 Dec 12 10 份 Astra/Fable 审稿 `.md`）。 |
| **合计（`36e7c10268`）** | **3,275** | **462** | **378,012** | **20,863** | **148** | **5,298** | **286** | **81** | — | — | — | **A:1 / B:5 / C:15 / D:15**（`harvest`: 6 / `archive_ref`: 15 / `freeze_retire`: 15） |

> **统计口径说明**：上表 `decide` 列统计去注释代码中所有 `\bdecide\b` 词法标记（同时涵盖 `by decide` 策略证明与 `def ... := decide (...)` 布尔求值）；若仅计策略 `by decide` 所在文件占比，三大主力目录分别为 `joint-redirection/` `180/563 (32.0%)`、`propagation/` `46/935 (4.9%)`、`causal-order/` `2/433 (0.5%)`。两种口径指向同一结构分裂。

---

## 四、局部微证明循环的六步解剖（代码级实证）

跨目录深读表明，Dec 12–15 的影子膨胀遵循一套高度重复的六步自激机制：

1. **清澈原根或极简玩具起手**：例如 [`JointDecision.lean`](../../explorations/direction-review-20261216/joint-redirection/JointDecision.lean)（157 行，对任意 `I, H, M, T` 证出干净的 `compatible`/`personal`/`coverIff`）、[`Contact.lean`](../../explorations/direction-review-20261216/formed-dependence/Contact.lean)（173 行群共轭 `carry`/`preserve`/`blocked`）、[`LocalRegeneration.lean`](../../../formal/Dao/Core/Communication/LocalRegeneration.lean)（1D 4 邻 CA 两颗硬编码种子）。
2. **局部反例/微质疑触发加一处齿轮，而不是上升为一般抽象**：例如 `joint-redirection/README.zh.md` 连续列出 **38 个加粗“如果改一点会怎样”小问**（“3 种补救只有 1 种留路”、“4 态够 3 态不够”、“6 次里只换指定的 2 次”），每小问催生 10–25 份新 `.lean` 文件。
3. **文件串联形成超深单链与多层嵌套命名空间**：
   - `joint-redirection/`：从 `CommonAction.lean` 串出 **148 层链**，嵌套出 8 层命名空间 `JointDecision.Attempts.Futures.Handoff.Shared.Inquiry.Neighbors.Necessity`（[`WhyThreeNeedsAPriority.lean:5-90`](../../explorations/direction-review-20261216/joint-redirection/WhyThreeNeedsAPriority.lean)）。
   - `formed-dependence/`：从 `Contact.lean` 跨 14 子目录串出 **91 层链**，命名空间 `Composite.Ties.Return.Gap`（[`TheSameNameTwice.lean:1-79`](../../explorations/direction-review-20261216/formed-dependence/surroundings/TheSameNameTwice.lean)，79 行内写满 **14 次 `by decide`**）。
   - `renewal-conditions/`：从 [`ReturnFuel.lean`](../../explorations/direction-review-20261216/renewal-conditions/ReturnFuel.lean)（4 片队列经 5 拍预热焊在 CA `-7` 位点）串出 **43 层链**，命名空间叠到 6 层 `ReturnFuel.Rebuild.Fault.Front.Touch.Walking`（[`WhichWay.lean:14-120`](../../explorations/direction-review-20261216/renewal-conditions/WhichWay.lean)）。
4. **暴力内核求值 + 空载幻影参数表头伪装“一般性”**：
   - [`FourLocalStates.lean:12-56`](../../explorations/direction-review-20261216/joint-redirection/FourLocalStates.lean) 硬编码 `update : Fin 4 → Bool → Fin 4` 与 `Fin 8 × Fin 6` 状态表，靠 **`set_option maxHeartbeats 4000000` + `decide`** 强行闭合（全 `direction-review/` 出现 **286 次** `maxHeartbeats`/`maxRecDepth`，而整个 `formal/` 为 **0 次**）。
   - **极少动用的继承参数表头伪装“一般性”**：`joint-redirection/` 中约 **220 / 563** 份文件沿用继承自早期群接触模型的 `variable {G : Type u} [Group G] [DecidableEq G] ...`，其中仅约 26 份真正动用群乘法/逆元引理，其余大多极少动用甚至完全空载，只在具体 3 槽 `Trio` 或 `k ∈ {0,1,2}` 上跑 `decide`/`omega`（如 `WhyThreeNeedsAPriority.lean:8-90`、`OneNumber.lean`、`SharedProbeOrMaker.lean`）；`propagation/` 中亦有 **189 份** 类似未用类型参数表头。
5. **实分析同样会陷入同一循环（`propagation/examples/` 458 文件）**：并非只有 `decide` 才是循环。[`propagation/README.zh.md:25-65`](../../explorations/direction-review-20261216/propagation/README.zh.md) 如实记录了围绕一对共形平面波 $(1\pm u)^2 G$ 连续叠加 20+ 种物理小装置（自由落体能量表 → 7/32 vs 9/32 带电反射体 → 盖住钟面加逆飞反射体 → $v=c/3$ 双路赛跑 → 未知初速三段计数机 → 有限状态不可能 → 升维 $4+2k$ → 9 光向潮汐 → 双站交叉乘积）的过程——每步裂变 20–50 份 ~65 行微文件（链深 **128 层**），却与 Alignment 第一目标与 `formal/` 主干完全绝缘。
6. **只向下分叉、不再向上蒸馏**：12-14 之后 `formal/` 零新增；即便是在 [`formation-of-concern/ROOT-CAUSE.zh.md`](../../explorations/direction-review-20261216/formation-of-concern/ROOT-CAUSE.zh.md) 写下“增加定理数不会消掉问题”之后，仅 11.5 小时内影子森林仍又暴涨 `+1,001` 份 `.lean`。

---

## 五、另外两块外围 Lean 资产审计

1. **[`docs/design/formal-spine-review/`](../../../docs/design/formal-spine-review/SPINE-REVIEW.zh.md)（22 份 `.lean`，7,349 LOC，391 定理，13 `decide`，22/22 导入 `Dao`）—— 评级 `A`（`keep`）**：
   - Dec 11 两路独立只读审计（8 Opus + Codex Astra）配合 `tools/depgraph.lean`、`extract_laws.lean` 与 `round1`–`round4` 攻防脚手架（`attack-Attack1..3`、`build-Kernel`/`MacroUnit`/`Blind`、`zi-Zi`），以编译环境机械计数揪出了 `twoLakeFishery` 无效见证、`ziComposeEmergesMacroZi` 空洞、`CoGovernance` 阈值夸大、`Mechanistic` 拼接合取与 11/22 孤岛模块，直接促成 Dec 11 全部 22 份主干修复模块。这是**“以 Lean 审计主干而非逃入影子循环”**的正向典范。
2. **`empirical/synthetic/**/*.lean`（23 份 `.lean`，3,191 LOC，176 定理，68 `decide` [73.9% 文件]，4 导入 `Dao`）—— 评级 `D`（`freeze_retire`）**：
   - 分布在 `learning-opportunities/proof/`（12 份）、`shared-relearning/`（6 份）、`paid-concepts/`（3 份）与 `inquiry-inheritance/before-reserving/`（2 份），全部紧密绑定 Dec 13–15 的人工合成 Python 基准；随着 `ba6bdaf962` 叫停预测试验与 `36e7c10268` 撤回“负分即伤害”，这批伴生微证亦应一并冻结退役。

---

## 六、行动清单：先修补、再定向收割、坚决冻结

1. **最高优先级修补（1 项）**：将 `A` 级 [`direction-review/rework/BrakeReview.lean`](../../explorations/direction-review-20261216/rework/BrakeReview.lean) 与 `RosterRevoke.lean` 的发现真正落回 [`formal/Dao/Alignment/CoAlignment.lean`](../../../formal/Dao/Alignment/Theory/CoAlignment.lean)（补齐加票转移与正门槛撤销可达性，并向 `CoGovernance` 接回同意权），结束“发现主干漏洞后却跑去写了 2,762 份影子文件”的倒挂。
2. **定向收割（5 项 `B` 级提炼，绝不整目录搬运）**：
   - 从 `participation/` 提炼 [`Succession.lean`](../../explorations/direction-review-20261216/participation/Succession.lean)（桥接 `Dao.Core.Observation`）；
   - 从 `transfer-lean/` 提炼 [`GoalLanguage.lean`](../../explorations/direction-review-20261216/transfer-lean/GoalLanguage.lean)（`transferIff`/`globalIff`）；
   - 从 `formation-of-concern/` 提炼 `Choice`/`Evidence`（固定偏好失效≠新关切）与 `ArchiveScope.bellmanCounter`；
   - 从 `causal-order/` 仅蒸馏核心定理（`PortBoundary`、`Realization`、`SharedHistory`、`UniformTests`、`Serves.opens`/`redirects`/`cost`、`RequestCriterion`）合并为 3–5 个紧凑模块，丢弃 433 文件碎片形式；
   - 若未来重启基础物理线，再从 `propagation/` 定向提取 `geometry/Observers.lean`、`dimension/CUTS` 与 `carriers/FiniteBorn.lean`（对齐优先阶段不碰其 900+ 文件）。
3. **坚决冻结退役（15 项 `D` 级，计 ~1,650+ 文件）**：冻结 `joint-redirection/`（563f，仅注记首文件 `JointDecision.lean`）、`formed-dependence/`（320f，仅注记首文件 `Contact.lean`）、`direction-review/<root>` 散落 `.lean`（216f）、`renewal-conditions/`（71f）、`reading-in-time/`（50f）、`withdrawal/`（47f）、`continuation/`（30f）、`learning-renewal/`（24f）、`empirical/synthetic/**/*.lean`（23f）、`inquiry-inheritance/`（21f）、`music/`（19/22f）、`organizing-action/`（18f，不合入滞留工作树 `codex/organizing-action`）、`learned-review/`（9f）、`reading-horizon/`（3f）与 `return-offer/`（1f）。后续任何新 Lean 研究必须直接受 [`formal/lakefile.toml`](../../../formal/lakefile.toml) 与 [`formal/Dao/Test/Axioms.lean`](../../../formal/Dao/Test/Axioms.lean) 管辖，严禁再在 `docs/` 下以 `mktemp -d` 开辟无约束影子森林。
