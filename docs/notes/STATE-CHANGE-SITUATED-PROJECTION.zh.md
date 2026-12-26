# 状态—变化一元网络与处境化投影（`state ↔ change`）探究笔记

> **文档类别**：**(A2) 定日专题探究笔记（不构成现役架构规格）**  
> **日期与基线**：`2026-12-26` · 第一轮基于 `main @ 4169e22b65`；第二轮基于 `main @ ae7a2ca92b`  
> **认识地位与红线（严守 [`AGENTS.md#shared-inquiry`](../../AGENTS.md#shared-inquiry) §3 与 `DE-33`）**：本页记录 Ren 于 2026-12-26 提出的**探索性猜想与建模草图**，以及连续两轮的核验结果：  
> - **第一轮（归档未合入）**：`core-mapper` 只读 Lean 接口审计、预注册合成探针 `empirical/synthetic/state-change-situated-projection-v1/`（**保留在 `swarm-experimenter-6a0d3415` 归档，未合入 `main`**）与 `reviewer` 裁决（`SIGN-OFF WITH CAVEATS`，`STOP_RECOMMENDED_ONTOLOGY_CLARIFICATION_ONLY`）。  
> - **第二轮（Phase A/B 已汇合至本分支，待 `reviewer` 终审与 `main` 合入）**：在不新开独立 `formal/Dao/Alignment/Theory/*.lean` 模块的前提下（遵守 [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md:55`](../design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md#L55) 冻结约定），于 Rank 0 `extension` 新增 [`SituatedProjection.lean`](../../formal/Dao/Core/Extensions/SituatedProjection.lean)（`formalizer` 提交 `e5dd7a4fbe` / 本分支 `527c9e9d4a`）并在 [`CompatBoundary.lean`](../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L2017) 末尾追加第 8 节特化桥；Phase B 同步提交 `7eed60372c` / 本分支 `e9faa06143` 更新 [`formal/INDEX.md`](../../formal/INDEX.md)、[`dynamics_catalog.json`](../../wen/atlas/dynamics_catalog.json)（新增 `D-CORE-097`）与 [`native_def_graph_audit.json`](../../wen/spec/native_def_graph_audit.json)；`reviewer` Phase A 只读审计签收（**`0` 致命 P0、`0` 阻塞 P1**，附 2 条范围说明与 2 条 P2 注解）。  
> **不替代现役规格、不闭合 `Q14`**：本页不替代 [`docs/LOOP.md`](../LOOP.md)、[`formal/INDEX.md`](../../formal/INDEX.md) 与 [`CORE-ARCHITECTURE.zh.md`](../design/shengsheng-boundary/CORE-ARCHITECTURE.zh.md)；两轮工作均**不宣称外部世界效度，不闭合原 `Q14` 正半边**（路径 B 裁定见 [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](../design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md)）。

---

## 一、缘起：Ren 2026-12-26 探索性观察（忠实记录，待核对原文措辞）

> **出处注记**：以下据第一轮 `/swarm` 任务简报（Board `#1`）忠实转述核心直觉；因原始对话逐字记录未随仓归档，本节不伪造带引号的「原话」，若后续补入原话可按原貌附加，不改写推演轨迹。

在现役对齐形式主干里，承受者集合与动作空间作为**静态外生类型参数**预先给定：

- [`CompatCore.BoundarySystem`](../../formal/Dao/Alignment/Theory/CompatCore.lean#L73) 的签名为 `structure BoundarySystem (S : Type u) (Act : Type v) (I : Type w) (B : Type x)`，把状态空间 `S`、动作类型 `Act`、行动者 `I` 与承受者 `B` 彼此切开并事先固定（详见 [`CORE-ARCHITECTURE.zh.md`](../design/shengsheng-boundary/CORE-ARCHITECTURE.zh.md) §2.1）；
- [`MetaRevision.MetaSystem`](../../formal/Dao/Alignment/Theory/MetaRevision.lean#L99) 同样静态接收 `S`、`A`、`O`、`C`、`Ag`、`Port`、`St`、`Core` 等类型参数。

**Ren 的追问与一元直觉**：

1. **为什么把 `B`（承受者）与 `Act`（动作）写成静态预先给出的类型参数？** 在现实演化中，新的承载结构会凝聚或消散，可用的「动作」也不是悬在世界之外的按钮表，而是某个局部构型当下能触发的变化分支。
2. **一元视角（`state ↔ change` 一体两面）**：世界更像一张统一的「状态 ↔ 变化」关系网——结构与动力学、图灵机的状态（state）与转移/变化（change）、阴阳——二者并非外加的两个独立世界，而是同一存在的两面；所谓存在者（beings），是**处在其自身处境（`situation`）之中**的局部构型。

按 [`docs/HOW-WE-INQUIRE.zh.md#with-ren`](../HOW-WE-INQUIRE.zh.md#with-ren) 的双向自检：这一直觉同时提醒我们——建模时可能不自觉地滑回主客二分或静态实体预设（`archive/v1-final:sources/15-codex-theory-conversations/2026-10-06-no-narrative-no-dualist-attractor.md`）；同时，探索性草图本身也须经受反例与更简单解释的检验，不可字面教条化（`DE-33`）。

---

## 二、双层综合草图：一元本体 + 动态处境化投影

把上述直觉翻译成可检验、可对照现有 Lean 内核的双层结构（仍是建模草图，不是定论）：

| 层级 | 对象 | 含义与现役内核锚点 |
| :--- | :--- | :--- |
| **底层：一元本体（无外加 `Act`/`B`）** | `(S, stepRel)` | 单一载体 `S`（局部状态与控制变化的位同处一纸/一网）与单一固定转移关系 `stepRel`。在 [`OneOperator.lean`](../../formal/Dao/Core/Kernel/OneOperator.lean) 中，把全部外生动作合并为一个退化动作即得 [`noChoice`](../../formal/Dao/Core/Kernel/OneOperator.lean#L115)；[`bodyIffNoChoice`](../../formal/Dao/Core/Kernel/OneOperator.lean#L121) 证明：此时单元的 `body` 恰好等于 `CanKeep (noChoice T)`（[`CanKeep`](../../formal/Dao/Core/Kernel/OneOperator.lean#L80)、[`oneOperator`](../../formal/Dao/Core/Kernel/OneOperator.lean#L54)）。第二轮将其封装为 `MonistWorld`。 |
| **表层：动态处境化投影** | `B(s)` 与 `Act(u, s)` | • **`B(s)`（动态承受者投影）**：并非静态类型 `B : Type`，而是当前全局构型 `s` 中由 `(S, stepRel)` 内生辨认的**局部自维持子构型**（第二轮以显式见证结构 `BearerWitness` / `ClosedBearerWitness` 表达）。<br>• **`Act(u, s)`（动态处境化动作投影）**：并非悬置的 `Act : Type`，而是在保持外部环境不变时，由局部构型 `u` 的内部状态所能控制的**局部因果分支集合**（第二轮以 `BranchWitness` + `SituatedActSetoid` + 可执行 `canonBranches` 表达，无需商类型公理）。 |

这套双层表述澄清了：静态 `BoundarySystem` 并非「错误的世界观」，而是把某个演进时刻 `s` 的投影 `B(s)`、`Act(u, s)` 临时冻结成类型参数来做局部分析。它**并未**消解下面三道硬墙。

---

## 三、一元化**消解不了**的三道硬墙

即使把本体拍平为统一的 `(S, stepRel)`，以下三道已有形式边界依然原封不动：

### (a) 处境化能动性与受损不对称墙（[`CompatCore`](../../formal/Dao/Alignment/Theory/CompatCore.lean) §2.1 · [`FiniteLog.lean`](../../formal/Dao/Core/Kernel/FiniteLog.lean)）

- **全局纸带可存续 ≠ 局部 `CanKeep`**：即使整个 `(S, stepRel)` 的 `ViabilityKernel`（[`OneOperator.oneOperator`](../../formal/Dao/Core/Kernel/OneOperator.lean#L54)）非空，某个处境中的局部构型 `u` 仅凭自身受限观测 `obs(u, s)` 与可控的 `Act(u, s)`，其 `CanKeep` 仍可能为空。
- **有限前缀盲区**：只要两条容许轨迹在 `u` 的观测前缀上相同、此后一安一危，任何只读该前缀又从不误报的警报都会漏害（[`FiniteLog.splitPassesBad`](../../formal/Dao/Core/Kernel/FiniteLog.lean#L99)）。

### (b) `t = 0` 先存悖论 / `验 ⊭`（[`HOW-WE-INQUIRE.zh.md#second-order-playhouse`](../HOW-WE-INQUIRE.zh.md#second-order-playhouse)）

- 把外生 `Act : Type` 拍平进 `(S, stepRel)`，**只是把「预先给定」搬进了载体 `S` 与转移规则 `stepRel`（δ）里，并不凭空生出新区分或新能力**。
- 在确定性微观动力学中，未来可达分支在 `t = 0` 已由 `(S, stepRel)` 全图决定；若宣称「结构重组解锁新动作」，必须先做 `t = 0` 全图对照，区分「表征/预算迁移」与「真正的开放载体扩张」（详见 §四.2 与 §六）。

### (c) `独 ⊭` 与寄生对称墙（[`Boundaries.lean`](../../formal/Dao/Core/Kernel/Boundaries.lean) · [`EncounterSediment.lean`](../../formal/Dao/Core/Structure/EncounterSediment.lean)）

- **癌细胞、病毒与锁入构型同样是自维持的 `state ↔ change` 模式**：仅靠局部持久性 / 自维持判据，无法把「互生的新生结构」与「靠侵蚀他者基底维持自身的寄生结构」分开。
- 形式上，任何与价值参数无关的动力学规律均受 [`Boundaries.ParamIndep`](../../formal/Dao/Core/Kernel/Boundaries.lean#L132) / [`ParamIndep.cannotEntail`](../../formal/Dao/Core/Kernel/Boundaries.lean#L181) 约束；对称外部环境下还有 [`EncounterSediment.externalParasiteIsomorphismWall`](../../formal/Dao/Core/Structure/EncounterSediment.lean#L675) 与 [`scaleClosureRegressWall`](../../formal/Dao/Core/Structure/EncounterSediment.lean#L834)。区分善生与寄生仍须显式引入跨模式/规范判据。

---

## 四、第一轮结果回顾（基线 `4169e22b65`；合成探针已归档未合入）

### 4.1 `core-mapper` 只读 Lean 接口核对（Board `#7`，已按 P1-3 校准行号）

| 一元处境化投影要素 | 现役声明（路径与行号） | 仍由外部给出的前提 / 缺口 |
| :--- | :--- | :--- |
| 动作抹平 `(S, stepRel)` 与统一算子 | `Unfolding.Process`（[`Unfolding.lean:27`](../../formal/Dao/Core/Kernel/Unfolding.lean#L27)）、`stepRel`（`:371`）；`OneOperator.oneOperator`（[`OneOperator.lean:54`](../../formal/Dao/Core/Kernel/OneOperator.lean#L54)）、`chooseOp`（`:68`）、`CanKeep`（`:80`）、`noChoice`（`:115`）、`bodyIffNoChoice`（`:121`）、`bodyInCanKeepIff`（`:149`） | `noChoice` 将 `A` 合并为 `PUnit.{1}`，但仍需外生 `T : Triple S A O`（`OneOperator.lean:31-33`）；`safeWithoutChoice`（`:243-252`）表明无共享动作前提时，体安全 ≠ `CanKeep`。 |
| 自维持单元近似（`B(s)`） | `Unit.Triple`（[`Unit.lean:41`](../../formal/Dao/Core/Kernel/Unit.lean#L41)）、`Triple.liveGuard`（`:47`）、`Triple.body`（`:52`）、`ZiCore`（`:60`）、`Triple.AsWhole`（`:65`）、`Triple.bodyIffOuter`（`:121`） | `body` 是 `guard ∧ CanStep` 在 `stepRel` 与 `window` 纤维下的 `JointKernel`，但 `guard`、`window`、`proc` 仍预先给定（`Unit.lean:21-22`）。 |
| 局部因果分支 / 动作可见性 | `Differences.Follows`（[`Differences.lean:220`](../../formal/Dao/Core/Communication/Differences.lean#L220)）、`settledBy`（`:235`）、`actShows`（`:514`）、`cutIff`（`:545`）、`cutOrShown`（`:565`）、`lastsIff`（`:590`） | 仍需外生位置集 `I`、静态连线 `src : I → List I` 与 `Touched : I → Prop`（`Differences.lean:69-70`）。 |
| 开放载体扩张与词表细化 | `OpenCarrierDynamics.CarrierExpansion`（[`OpenCarrierDynamics.lean:90`](../../formal/Dao/Core/Structure/OpenCarrierDynamics.lean#L90)）、`NoEscape`（`:97`）、`conservativeExtensionPreservesViability`（`:178`）、`nonConservativeExtensionBreaksOldViability`（`:255`）、`VocabRefinement`（`:318`）、`turn13VocabRefinementWitness`（`:462`） | `CarrierExpansion` 把给定 `P₁` 嵌入给定 `P₂`；`VocabRefinement` 把 `qOld, qNew, coarsen` 作为输入。 |
| 持久性极限、重置锚定与寄生对称 | `EncounterSediment.FactorSediment`（[`EncounterSediment.lean:319`](../../formal/Dao/Core/Structure/EncounterSediment.lean#L319)）、`replicatedHashPassesFactorSediment`（`:456`）、`saddleRefutesTransitivity`（`:486`）、`selfFilterLfpGfpDilemma`（`:522`）、`totalResetEliminatesAllInternalDistinctions`（`:560`）、`totalResetRecoveryIffExternalAnchor`（`:588`）、`externalParasiteIsomorphismWall`（`:675`）、`scaleExpansionBreaksLocalParasite`（`:776`）、`scaleClosureRegressWall`（`:834`） | 纯持久性 `FactorSediment` 放行重复哈希且不传递；完全重置会抹掉内部区分除非有外部锚点；对称外部环境下所有自同构不变判据被迫等同 `extDist₁` 与 `extDist₂`，并在任何封闭尺度重现。 |
| 动态写图隔离 | `DynamicWriteGraph.notWriteClosureIffNonemptyAirGapCut`（[`DynamicWriteGraph.lean:107`](../../formal/Dao/Core/Structure/DynamicWriteGraph.lean#L107)）、`ocapNoPullStep`（`:437`）、`ocapNoPullProcess`（`:502`）、`ocapNoPullPreservesAirGapCutKernel`（`:691`）、`ocapNoPullTraceNonInterference`（`:1118`）、`ambientAuthorityPushBreachesAnchor`（`:1263`）、`confusedDeputyPullBreachesAnchor`（`:1327`）、`transientBackedgeRefutesEndpointCert`（`:1394`） | 依赖外部维持的 `policyTainted` 能力规则（`DynWellFormed`, `:27-30`）。 |
| 内核模态与边界基座 | `Observation.{Closed,FiberSplit,WriteClosure,AirGapCut}`（[`Observation.lean:37,104,744,768`](../../formal/Dao/Core/Kernel/Observation.lean#L37)）、`Fixpoint.{Gfp,Lfp,ViabilityKernel}`（[`Fixpoint.lean:35,90,261`](../../formal/Dao/Core/Kernel/Fixpoint.lean#L35)）、`Boundaries.{ParamIndep,paramIndepIffClosed,paramIndepOfDynamics,ParamIndep.cannotEntail,ParamIndep.entailsIffUniversal}`（[`Boundaries.lean:132,136,143,181,208`](../../formal/Dao/Core/Kernel/Boundaries.lean#L132)）、`FiniteLog.{PrefixSplit,ExactPrefixCert,SoundAlarm,splitPassesBad,noSplitConverseIsClassical}`（[`FiniteLog.lean:74,78,83,99,155`](../../formal/Dao/Core/Kernel/FiniteLog.lean#L74)） | 共享 `#[]` 零公理地基，均对外部提供的载体、投影/前缀、关系与守卫量化。 |

- **对齐模块静态缺口**：[`CompatCore.BoundarySystem`](../../formal/Dao/Alignment/Theory/CompatCore.lean#L73) 固定 `S, Act, I, B`；[`MetaRevision.MetaSystem`](../../formal/Dao/Alignment/Theory/MetaRevision.lean#L99) 虽令 `elig`/`veto`/`portOpen`/`obs`/`std` 依赖 `S`，仍固定 `S, A, O, C, Ag, Port, St, Core` 与非空 `coreWitness`（`WriteGraphMetaSpec` `:1380-1402`、`ocapDynamicPortsPreserveMetaRevisable` `:1595`）；[`OpenBoundaryDiscovery.contestSignal`](../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean#L267) 同样外生接收安全谓词与写图。
- **三道不可约外部切口**：① `#[]` 零公理构造性（无 `Quot.sound`/`funext`/`Classical.choice`，涉及 `FiniteLog.noSplitConverseIsClassical:155`、`CompatCore.notViableToLosingAdvImpliesWEM:431`、`notViableToLosingAdvImpliesMarkov:487`）；② `t = 0` 先存（`S` 与 `stepRel` 仍是参数）；③ `独 ⊭`（`ParamIndep` 与寄生对称）。
- **冻结条款精确行号（P1-3 校准）**：[`docs/design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md:55`](../design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md#L55) 为「冻结新建独立的 `formal/Dao/Alignment/Theory/*.lean` 模块」约定；同文 [`:83-84`](../design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md#L83-L84) 为 `Q14-Mechanism` / `Q14-Alignment` 拆分及停合成实验约定；[`:125`](../design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md#L125) 为 `LOOP-NOTES.md` 草稿注记。

### 4.2 第一轮探索性合成探针（**归档未合入**：`swarm-experimenter-6a0d3415`）

> **归档与未合入声明**：探针目录 `empirical/synthetic/state-change-situated-projection-v1/` **未合入 `main`**，仅保留于分支 `swarm-experimenter-6a0d3415`（冻结提交 `d978f6b6ba`、`2026-12-26 06:20:22`；结果提交 `1b11457a2d`、`2026-12-26 06:21:23`）及第一轮整合分支 `swarm-scribe-cf48d6f5`（`014e8ac06a`）。未合入原因有二：  
> 1. **`new_study_freeze_order` 门禁失败**：`FREEZE-SPEC.json` 未填 `no_live_code_reason`（亦无 `code_snapshot_pins`）；依 `wen/scripts/cutover_verify.py:3179-3182`，事后补写会破坏 `frozen_blob not in before` 并违背冻结不可变性，故故意不改冻结文件、不合入红门禁（另有分支基线漂移 `collab_lighthouse_hard_floors`：`main` 从 `4169e22b65` 推进至 `ae7a2ca92b`）；  
> 2. **`P2` 规则碰撞判败**：`LOCAL_RULE[(1, 0, 2)] = (1,)` 与 `P2` 第 `6` 格意外碰撞，导致冻结预期失败（且 `unittest 5/7`）。

- **诚实元数据与冻结哈希**：`standing: "author-built"` · `not_closing_Q14: true` · `external_world_claim: false` · `cost_usd: 0`（纯 Python 3.11+ 标准库、零浮点、`run_probe.py` 零裸 `assert`）。SHA-256：`run_probe.py` `55554e2a...85f8d98`、`test_probe.py` `2279376b...2770e01`、`FREEZE-SPEC.json` `35378b4c...407fad`、`RESULTS.md` `5bab4c63...bcd2b`、`status.json` `95c29895...939d`。
- **载体与精确结果**（`S = {0, 1, 2, 3}^7`，`16,384` 状态 / `22,488` 边，`36` 条作者构造的位移不变 `LOCAL_RULE`）：

| 探针 | 精确输出 | 审阅校准与 caveat（Board `#9`，`0` P0 / `3` P1 / `2` P2） |
| :--- | :--- | :--- |
| **`P1` + `B0`** | `act_causal_before = 2 → act_causal_after = 3`（`delta = 1`，`newly_unlocked = [[2, 0, 0, 0]]`，`u_mass_cost_imported = 1`；`s_pre_condense → s_after` 总质量 `3 → 3`）；`act_direct`: `[[0, 0, 0, 0]]` vs `[[2, 0, 0, 0]]`。**`B0`: `b0_accounted_ratio = "1/1"`**（匹配外部 `ext = [1, 0, 0, 0]` 边 `17` 条；全局 `cell 3: 1 → 2` 边 `632` 条）。 | **P1-1 校准**：`s_before` 的 `u` 质量为 `1`，`s_pre_condense`/`s_after` 为 `2`（`u_mass_cost_imported = 1`），`act_causal` 的 `2 → 3` 扩容借助了导入的 `1` 单位质量预算，而非固定预算下的纯凝聚；真正隔离空间位置解锁的是 `act_direct`（`(0, 2, 0) → (0, 0, 2)`）。无论哪一口径，`B0 = 1/1` 均确认 100% 先存于 `t = 0` 全图。 |
| **`P2`（如实判败）** | `b_static = [[0, [2], 1]]`，`t = 1` 凝聚 `emergent_u_new = [4, [2], 1]`，`first_dynamic_alert_t = 1`，`first_u_new_collapse_t = 2`（`lead_time = 1`），**但 `static_guard_false_green_at_collapse = false`**（`p2_static_blind_and_dynamic_detects = false`）。 | **P2-1**：为 `P4` 加入的 `LOCAL_RULE[(1, 0, 2)] = (1,)` 在 `t = 0` 与 `P2` 第 `6` 格意外碰撞，在 `t = 2` 同步侵蚀 `u_old` 与 `u_new`，未出现预期假绿；冻结文件未作事后修改。 |
| **`P3`** | `u_new` 与 `u_parasite` 局部持久性签名完全一致（符号 `[2]`、宽度 `1`、质量 `2`、孤立周期 `1`、存活率 `"1/1"`、质量轨迹 `[2, 2, 2, 2, 2]`），**`persistence_distinguishability_ratio = "0/1"`**；跨模式 `u_old` 存活率变化：**`delta_good = "0/1"`** vs **`delta_parasite = "-4/5"`**。 | **P1-2 校准**：`P3` 仅证出**局部持久性签名同构（`0/1`）**，**不是**完整 `ProcessAuto` 自同构（原位右邻不同：`0` vs `2`），不可与 [`EncounterSediment.externalParasiteIsomorphismWall`](../../formal/Dao/Core/Structure/EncounterSediment.lean#L675) 混为一谈；它暴露的是纯持久性判据的盲区（`独 ⊭`）。 |
| **`P4`** | `obs_u_old(s_a) = obs_u_old(s_b) = [0, 2, 3]`（盲区在隐藏格 `5`），`reachable_states_count = 9`，**`viability_kernel_size = 4`**（`s_a, s_b` 均在核内），**`full_obs_can_keep_size = 4`**，**`situated_can_keep_size = 0`**。 | **P2-2**：冻结 `test_probe.py` 中手算预估断言写成 `6`，实际精确可达核为 `4`（定性分离 `4 > 0` vs `0` 不变）。`unittest` 共 `5/7` 通过、`2` 项失败（`P2` 碰撞 + `P4` 手算 `6` vs `4`）。 |

- **第一轮裁决**：`G_stop = STOP_RECOMMENDED_ONTOLOGY_CLARIFICATION_ONLY`；`reviewer`（Board `#9`）裁定 `SIGN-OFF WITH CAVEATS`（不开 `v2` 合成重跑）。

---

## 五、第二轮：严格 `#[]` 零公理形式化突破与精确边界（基线 `ae7a2ca92b`）

第一轮确认「合成玩具重跑」不再提供新证据；第二轮转为直接用严格 `#[]` 零公理 Lean 4（纯 `Init` + `Dao.Core.*`，无 Mathlib、`Classical.choice`、`propext`、`funext`、`Quot.sound`、`sorry`、`native_decide` 或 `.injEq` 例外）精确刻画：**哪些结构缺口可以在 `#[]` 内被正面解决，哪些边界在逻辑上不可约**。

- **提交与模块放置**：`formalizer` Phase A 提交 `e5dd7a4fbe`（本分支 cherry-pick `527c9e9d4a`，分支 `swarm-formalizer-4692b00c`，3 文件、`+1137` 行，共 `70` 条新增公开声明）+ Phase B 元数据同步 `7eed60372c`（本分支 cherry-pick `e9faa06143`，3 文件、`+65/-16` 行）：
  - 新增 [`formal/Dao/Core/Extensions/SituatedProjection.lean`](../../formal/Dao/Core/Extensions/SituatedProjection.lean)（Rank 0 `extension`；因 `CounterMachine` 导入 `CoveringAndGluing`，置于 `Dao.Core.Structure` 会触发 `Structure → Number → Structure` 环，故放入 `Dao.Core.Extensions`，**零改 `layers.toml` 或 `header_baseline.json`**，64 条公开声明）；
  - [`formal/Dao/Core.lean`](../../formal/Dao/Core.lean)（`+1` 行：`import Dao.Core.Extensions.SituatedProjection`）；
  - [`formal/Dao/Alignment/Theory/CompatBoundary.lean`](../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L2017)（`+1` 行导入，末尾追加第 8 节 `SituatedProjectionBridge`，6 条公开声明，**零改既有定理陈述**）；
  - Phase B 索引与审计刷新：[`formal/INDEX.md`](../../formal/INDEX.md)（汇合 `main @ 140ac26a69` 后重算为 `643` 行）、[`wen/atlas/dynamics_catalog.json`](../../wen/atlas/dynamics_catalog.json)（新增 `D-CORE-097`，`total_leaf_modules=338`、`dynamics=232`）、[`wen/spec/native_def_graph_audit.json`](../../wen/spec/native_def_graph_audit.json)（刷新 `CompatBoundary.lean` 哈希锚定 `:1042` 并纳入 `SituatedProjection` 及 `140ac26a69` 三模块，`dao_modules=347`、`dao_acyclic=true`）与 [`wen/bridges/general/general_bridges_ledger.json`](../../wen/bridges/general/general_bridges_ledger.json)（`formalizer` 提交 `29fc757fab` / 本分支 `b488cc466e`：仅刷新 4 处 `CompatBoundary.lean` SHA-256 字段 `b9aedbd5...dfeacc` → `16158996...65d7fa`，未动任何 `export_sha256` 或其他条目）。
- **严守模块冻结**：**零新增独立 `formal/Dao/Alignment/Theory/*.lean` 模块**（严守 [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md:55`](../design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md#L55)），未触碰 `CompatCore.lean`、`Dao.Alignment.Spine.lean` 或任何 `nanoda-v3` 锁死模块。
- **验证账本与未跑范围（`formalizer` `#24`/`#28`、`reviewer` `#25`）**：
  - `check_architecture.py`（完整模式，不加 `--skip-index`）→ 退出 `0`（`ARCH_FULL_OK`）；`check_headers.py` → 退出 `0`（`HEADERS_OK`）；
  - `sync_formal_docs.py --write` → 退出 `0`（汇合 `main @ 140ac26a69` 后 `643` 行）；`audit_native_def_graph.py --write` → 退出 `0`（`wenz_decls=1097`、`wenz_acyclic=true`、`dao_modules=347`、`dao_acyclic=true`）；
  - `atlas_tool.py validate` → 退出 `0`（`PASS | modules=338/338 reexports=2 dynamics=232 anchors=2494/2494 glyphs=621 senses=2335 pairs(G/Y/R)=2073/1524/20`）；
  - `./formal/scripts/in_slot.sh` 下 `lake build Dao.Core.Extensions.SituatedProjection Dao.Alignment.Theory.CompatBoundary` → 退出 `0`（`45` jobs，零错零警告）；
  - 桥文件聚焦核验（`formalizer` `#34`，`-DwarningAsError=true`）：补编 `UnifiedDynamicsBus` 与 `XingUnifiedMeta`（`23/23`）后编译 `GeneralCorpus.lean`、`Common.lean` 与 [`wen/bridges/general/ShengshengBoundaryBridge.lean`](../../wen/bridges/general/ShengshengBoundaryBridge.lean) → `SHENGSHENG_BRIDGE_OK`（3 个 `CompatBoundary` 桥 `sb_persistent_compat_empty_iff`、`sb_persistent_compat_rights_antitone`、`sb_persistent_compat_reductions` 及同文件其余 6 桥全部 `guard passed` 且 `does not depend on any axioms`）；
  - 临时脚本逐条 `#print axioms` → **全部 `70/70` 公开声明 `does not depend on any axioms`**（`#[]`）；临时脚本已删。
  - `reviewer` 只读审阅（Board `#25`）：**`SIGN-OFF`（`0` 致命 P0、`0` 阻塞 P1、2 条非阻塞范围说明、2 条 P2 注解）**。
  - **本机未跑（留待服务器/CI）**：完整 92 模块 `verify_general_bridges.py --check --no-regen`（54 个无关 `.olean` 如 `GovExec.olean` 未在本聚焦工作树构建）、全量 `./lakew build` / `./lakew test`、`Dao.Test.Axioms` 整树公理检查、全量测试套件、`nanoda-v3` 第二独立核重验、`atlas_tool.py render`（静态视图未动）；整合分支 `cutover_verify.py --static-only --diff-range main..HEAD` 随后在汇合提交上执行。

### 5.1 第二轮在 `#[]` 下正面解决的两类缺口 + 特化桥

#### (1) 切口 #1：无商类型公理的处境化动作、规范分支去重与见证式承受者（`SituatedProjection.lean` §1–§2）

| 声明（精确行号） | 解决了什么 |
| :--- | :--- |
| `MonistWorld` (`:99`)、`MonistWorld.toProcess` (`:103`)、`monistToProcessStepRel` (`:107`)、`DeterministicWorld` (`:112`)、`SerialWorld` (`:116`)、`monistTriple` (`:120`)、`monistNoChoiceStepIff` (`:129`)、`monistCanKeepNoChoiceIffBody` (`:135`) | 把一元 `(S, step)` 直接接到现役 `Unfolding.stepRel` 与 `OneOperator.noChoice` / `CanKeep`，复原 `T.body`。 |
| `BranchWitness` (`:141`)、`SameBranchEffect` (`:146`)、`SituatedActSetoid` (`:151`)、`situatedChooseOp` (`:161`)、`situatedChooseOpMono` (`:168`)、`SituatedCanKeep` (`:176`)、`situatedCanKeepIff` (`:181`)、**`situatedCanKeepClosed`** (`:192`) | 用具体分支见证与显式 `Setoid S` 替代 `Quot` 商类型：零 `Quot.sound`/`funext` 证明 `SituatedCanKeep` 同时对 `obs` 等价类与（被 `obs` 尊重的）效应等价类 `E` 封闭，并蕴含 `OneOperator.CanKeep`。 |
| `BoolEquiv` (`:218`)、`boolContains` (`:229`)、`boolContainsTrueIff` (`:236`)、`boolContainsFalseIff` (`:264`)、`canonRep` (`:275`)、`canonRepSpec` (`:282`)、`canonBranches` (`:308`)、**`canonBranchesSound`** (`:317`)、**`canonBranchesComplete`** (`:340`)、**`canonBranchesDistinct`** (`:375`) | 提供可执行、有限视野的布尔等价分支去重：只保留原输入分支、覆盖所有等价类、输出两两不等价（全程 `#[]`）。 |
| `BearerWitness` (`:400`)、`ClosedBearerWitness` (`:408`)、`ClosedBearerWitness.toBearer` (`:417`)、**`bearerWitnessIffGfpDiamond`** (`:426`)、**`closedBearerWitnessIffViableLive`** (`:444`)、**`closedBearerWitnessIffViableOfSerial`** (`:467`)、**`bearerWitnessIffViableOfDetSerial`** (`:477`) | **数学上把存在性自维持与全称存续核严格切开**：存在性 `BearerWitness` 恰好等于 `Gfp (G ∧ Diamond step)`；加 `stepClosed` 得 `ClosedBearerWitness`，在任一串行世界上精准复原 `ViabilityKernel`；仅当同时确定且串行时，存在性 `BearerWitness` 才等价于 `ViabilityKernel`。 |
| `bearerWitnessNotImpliesViableBranching` (`:497`)、`viableNotImpliesBearerWitnessDeadlock` (`:511`) | 两条尖锐反例：分叉世界里存在 `BearerWitness` 却不在 `ViabilityKernel`；死锁世界里 `ViabilityKernel` 空真成立却无 `BearerWitness`。 |
| `SurvivesSteps` (`:521`)、`bearerWitnessImpliesSurvivesSteps` (`:526`)、`decayingWorld` (`:539`)、**`boundedSurvivalNotImpliesBearerWitness`** (`:573`) | 证明任意 `BearerWitness` 担保所有有限步 `SurvivesSteps k`，但反过来在 `decayingWorld` 的单一状态 `none` 上，对任意有限 `k` 都存活却没有任何 `BearerWitness`（区分有限存活与真自维持）。 |

#### (2) 切口 #2A：打破 `t = 0` 固定载体与有限菜单锁死（`SituatedProjection.lean` §3–§4）

| 声明（精确行号） | 解决了什么（与精确前提边界） |
| :--- | :--- |
| `MonistExpansion` (`:595`)、`transportBearerWitnessOfGuardPush` (`:601`)、`bearerTransportsUnderNoEscape` (`:620`)、**`closedBearerTransportsUnderNoEscape`** (`:629`)、**`unforeseenExpansionBreaksClosedBearer`** (`:657`) | 对**所有未知未来开放载体扩张**（`∀ {S₂} (W₂ : MonistWorld S₂) (e : MonistExpansion W₁ W₂)`）全称量化：存在性 `BearerWitness` 仅需 `GuardPush` 即可前向迁移（注：`reviewer` P2-1——`bearerTransportsUnderNoEscape` 保留未使用的 `NoEscape` 参数仅作接口别名）；**`ClosedBearerWitness` 则真正需要 `NoEscape`**，去掉它后单个泄漏转移 `some () → none` 即可摧毁旧封闭承受者见证。 |
| `FlipOne` (`:678`)、`flipOneWorld` (`:683`)、`allFlips` (`:687`)、`allFlipsLength` (`:696`)、`allFlipsSound` (`:711`)、`allFlipsDistinct` (`:736`)、`falseList` (`:747`)、`falseListLength` (`:751`)、**`unboundedCompositionalActions`** (`:758`) | 仅用 `List Bool` 上的极简 2 条本地单比特翻转规则（**无有限 `Act` 菜单**），即可对任意 `n : Nat` 构造拥有 `n` 个两两不等价下一步状态的组合构型。 |
| **`noFiniteCodeSpaceEnumeratesAllBearerClasses`** (`:771`) | 复用 `Openness.gapUnsaid` 与 `flipMoves`，证明任何编码索引布尔族 `ψ : Code → Code → Bool` 都无法在内部说出其自身的对角承受者谓词类 `fun x => !(ψ x x)`。 |
| `cmMonistWorld` (`:789`)、`cmMonistWorldDet` (`:793`)、**`bearerWitnessIffNeverHalts`** (`:799`)、**`noInternalBearerDeciderOnDiagFamily`** (`:830`) | 在确定性计数机世界上把 `BearerWitness`（守卫 `¬ isHalted`）精准等同于 `CounterMachine.NeverHalts`；并在任何提供 `hasDiagFlip` 闭合前提的 `DiagFamily` 上证明：**不存在内部机器能以停机输出 `N.zero` 判定承受者持久性**（见 §5.2 诚实前提限定）。 |

#### (3) `CompatBoundary` 第 8 节特化桥（[`CompatBoundary.lean:2017-2151`](../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L2017)）

| 声明（精确行号） | 桥接内容（按 `reviewer` 范围说明 #2 校准） |
| :--- | :--- |
| `monistWorldOfBoundarySystem` (`:2025`)、**`monistWorldOfBoundarySystemBearerIffAvoidable`** (`:2031`)、`monistWorldOfBoundarySystemClosedBearerIffViableLive` (`:2064`)、`monistWorldOfBoundarySystemClosedBearerIffViable` (`:2081`) | 把每个静态 `CompatCore.BoundarySystem` 嵌入 `MonistWorld`：`BearerWitness` 精准等价于 `CompatCore.Avoidable`；`ClosedBearerWitness` 精准等价于 `ViabilityKernel (physProc sys) (sys.floor ∧ CanStep sys)`（在 `floor → CanStep` 时直接复原 `ViabilityKernel (physProc sys) sys.floor`）。 |
| `boundarySystemOfMonistProjection` (`:2094`)、`boundarySystemOfMonistProjectionPreserves` (`:2119`) | **单向特化桥（并非自由往返逆映射）**：如 `reviewer` 范围说明 #2 所指，它显式接收外部 `actor₀`、`idx₀`、`act₀`、`bearerG`、`hBearer`、`actOn`、`hActStep`（以及 `...Preserves` 中的 `hActCov`），并将 `next` 限制在 `W.step r t ∧ B.inv t` 上，从而把携带 `BearerWitness` 的一元世界打包为满足 `floorImpliesBearer` 与 `onSerial`（并维持 `Viable`/`Avoidable`）的合法 `BoundarySystem`。 |

### 5.2 第二轮仍**不可约**的边界（严守 `验 ⊭`、`独 ⊭` 与前提诚实）

| 不可约边界 | 对应定理（精确行号） | 为什么没有（也无法）被一元化消解 |
| :--- | :--- | :--- |
| **`验 ⊭`（有限前缀盲区）** | `monistPrefixSplitBlindsSoundAlarm` (`:863`)、`countdownMonistPrefixSplit` (`:907`)、**`witnessPortRestoresBearerCert`** (`:875`) | `monistPrefixSplitBlindsSoundAlarm` 直接特化 `FiniteLog.splitPassesBad`：有限前缀分裂必令一切可靠警报漏害。**`reviewer` 范围说明 #1**：`witnessPortRestoresBearerCert` 显式假定了已经精确的外部端口 `hPort : ∀ x, D x → (port x = true ↔ Safe x)`——它证出的是**条件充分性**（接入可分辨外部端口可恢复 `ExactPrefixCert` 并消除 `PrefixSplit`），**绝不**证明这种端口可由内部合成，也不消解 `验 ⊭`。 |
| **`独 ⊭`（寄生对称与价值独立）** | **`bearerWitnessParasiteSymmetryBoundary`** (`:926`)、`parasiteMonistWorld` (`:939`)、**`mutualistVsParasiteBearerWitness`** (`:956`) | 任何仅依赖 `Nonempty (BearerWitness W G d)` 的持久性规律都满足 `Boundaries.ParamIndep`，经 `ParamIndep.cannotEntail` 无法蕴含偏好互生而拒斥寄生的目标。在 `EncounterSediment.parasiteSys` 诱导的 `parasiteMonistWorld` 上，互生分支 `(true, true, false)` 与经 `swapExt` 自同构得到的寄生孪生 `(true, false, true)` 均构成合法 `BearerWitness`；纯持久性判据无法蕴含 `preferMutualist`。 |
| **`DiagFamily` 条件性不可判定** | `noInternalBearerDeciderOnDiagFamily` (`:830`) | **严守范围**：直接复用 `CounterMachine.noInternalDiagonalHaltingDecider` 的条件前提 `hasDiagFlip`——**不宣称无条件图灵完备性**。 |
| **`formal/Dao/Alignment/Theory/` 冻结** | [`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md:55`](../design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md#L55) | 2026-12-25 起冻结新建独立 `Theory/*.lean` 模块；第二轮严守此约定，未新开 `Theory/*.lean`，也不改变 `docs/LOOP.md`（`Q14` 原正半边仍 `open`）。 |

---

## 六、过家家自查与两轮合起来的认识变化

1. **第二轮把第一轮「口头上的建模澄清」推进成了什么**：
   - 把 `state ↔ change` 双层投影正式落成了 `#[]` 零公理的 `MonistWorld` + `Setoid` + `canonBranches` + `BearerWitness`/`ClosedBearerWitness` 接口，并证明了它与 `OneOperator.noChoice` / `CompatCore.Avoidable` / `ViabilityKernel` 的**精确关系与尖锐反例**（切分了「存在性自维持」与「封闭全称存续」、以及「有限步存活」与「真自维持」）。
   - 用 `∀ CarrierExpansion`、`List Bool` 的 `FlipOne`（无有限 `Act` 菜单）与 `DiagFamily`（条件 `hasDiagFlip`）从数学上正面钉死了：**封闭固定载体 / 有限动作菜单 / 纯内部判定器**都装不下开放处境化世界，因此**带见证的外部异议端口**具有计算必要性（而非工程装饰）。
2. **两轮合起来仍没变、也不能偷渡的东西**：
   - **没有**消解 `验 ⊭`（`witnessPortRestoresBearerCert` 是外部端口的条件充分性，不是内部生成）、**没有**消解 `独 ⊭`（`mutualistVsParasiteBearerWitness` 表明互生与寄生都是合法 `BearerWitness`）；
   - **没有**宣称无条件图灵完备性（`hasDiagFlip` 显式保留）、**没有**宣称闭合原 `Q14` 正半边、**没有**外部世界实证；
   - 第一轮合成探针 `empirical/synthetic/state-change-situated-projection-v1/` 维持**归档未合入**（`swarm-experimenter-6a0d3415`，`d978f6b6ba` / `1b11457a2d`），不开 `v2`。

---

## 七、提交与审阅索引

- **第一轮（归档未合入，基线 `4169e22b65`）**：
  - `experimenter`（Board `#8`）：`swarm-experimenter-6a0d3415` · 冻结 `d978f6b6ba` · 结果 `1b11457a2d`（`new_study_freeze_order` 缺 `no_live_code_reason` + `P2` 碰撞 + `unittest 5/7`，**未合入 `main`**）。
  - `scribe`（Board `#15`）：`swarm-scribe-cf48d6f5` · `014e8ac06a`（`cutover_verify.py` `23/25` PASS、`2` FAIL，**未合入 `main`**）。
  - `core-mapper`（Board `#7`）：只读 Lean 接口审计（§四.1）。
  - `reviewer`（Board `#9`、`#13`）：`SIGN-OFF WITH CAVEATS`、`STOP_RECOMMENDED_ONTOLOGY_CLARIFICATION_ONLY`。
- **第二轮（基线 `ae7a2ca92b`，已汇合 `main @ 140ac26a69` 于 `swarm-doc-integrator-b6bd8951`）**：
  - `formalizer`（Board `#24`、`#28`、`#34`）：`swarm-formalizer-4692b00c` · Phase A `e5dd7a4fbe`（本分支 `527c9e9d4a`：[`SituatedProjection.lean`](../../formal/Dao/Core/Extensions/SituatedProjection.lean) + [`Core.lean`](../../formal/Dao/Core.lean) + [`CompatBoundary.lean`](../../formal/Dao/Alignment/Theory/CompatBoundary.lean#L2017) §8；70/70 `#[]` 零公理验证）+ Phase B `7eed60372c`（本分支 `e9faa06143`：[`formal/INDEX.md`](../../formal/INDEX.md) + [`dynamics_catalog.json`](../../wen/atlas/dynamics_catalog.json) `D-CORE-097` + [`native_def_graph_audit.json`](../../wen/spec/native_def_graph_audit.json)）+ 桥哈希刷新 `29fc757fab`（[`general_bridges_ledger.json`](../../wen/bridges/general/general_bridges_ledger.json) 4 字段刷新，`ShengshengBoundaryBridge.lean` 聚焦编译通过；完整 92 模块 `verify_general_bridges.py --check --no-regen` 留待服务器/CI）。
  - `reviewer`（Board `#25`）：Phase A 只读审阅 `SIGN-OFF`（`0` P0、`0` 阻塞 P1、`2` 范围说明、`2` P2 注解）。
  - `doc-integrator`：本页与 [`docs/design/README.md`](../design/README.md) 单条 Category A2 索引、汇合 `main @ 140ac26a69` 及 `cutover_verify.py --static-only --diff-range main..HEAD` 静态门禁验证（待 `reviewer` 终审）。
