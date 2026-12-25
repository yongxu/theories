# 理想《文》语法—动力学原语谱与五大谱系道理总谱（`IDEAL-WEN-GRAMMAR-AND-CANON-ATLAS`）

> **已取代的 Wave 5–6 阶段快照（路径冻结、正文存史）：** 本页保存 Wave 5–6（Step 2A 合典之前）的理想《文》语法—动力学原语谱与桥接阶段快照，**不再**作为现役唯一索引图谱。现行《文》规范与实时桥/正典总数请见 [`wen/README.md`](../../../wen/README.md)、[`wen/bridges/README.md`](../../../wen/bridges/README.md)、[`WEN-CORE-SPEC-V1.zh.md`](WEN-CORE-SPEC-V1.zh.md) 与 [`DONG-AND-SHUO-ENGINE.zh.md`](DONG-AND-SHUO-ENGINE.zh.md)（实时通用桥台账见 [`general_bridges_ledger.json`](../../../wen/bridges/general/general_bridges_ledger.json)）。正文中的五卷正典、`18` 篇 `.gwen`、`49` 座通用桥与 `420` 锥等数字均属 Step 2A 之前的历史快照。
>
> **原阶段记录范围**：记录 Wave 5 Phase-A/B 已合入的 6 条工作线（2 个 Rank-0 `#[]` 零公理 Lean 元模块、1 套 `#![no_std]` 零浮点运行时与 CLI 扩展、6 篇纯「理」壁双语同核 General 《文》语料）、Wave 1–4 既有 7 篇语料、Phase-5A 五卷正典（`wen/examples/general/canon/`），以及 Wave 6 新增的 P1 声明式桥综合器、P1.5 Lean↔Rust 共享向量对齐与第四内核 `nanoda_bin` 收据、P2 非可信神谕与 `daoli-smt` 认证器，连同 Wave 6 时的 **49 座**（分布于 **16** 个桥文件；`18/18` `.gwen` 全量导出）`GeneralGuard` 零公理跨核桥。  
> **基线与合入状态**：Wave 5 Phase-A/B 基线 `main`（`5a9f51abcd493772566f795fcfa67080674d2dad`），Wave 6 三条工作线（P1 / P1.5 / P2）已按序合入 `main`（`b323aeeb29`）之上；30 座顶层原生桥（`wen/bridges/*.lean` / `bridges_ledger.json`）保持锁定未触碰。  
> **诚实契约**：严格区分「已证（`#[]` 零公理 `Init`-only）」「已桥接（`GeneralGuard.run` 核验）」「待桥接」「永久数学边界」「本阶段显式排除」与「外部待验欠账」；**不**虚标未验证状态，**不**篡改或臆造未见声明名，**不**把受控模型或有界见证夸大为完备。  
> **现役入口与相关档案**：[`wen/README.md`](../../../wen/README.md) · [`wen/bridges/README.md`](../../../wen/bridges/README.md) · [`WEN-CORE-SPEC-V1.zh.md`](WEN-CORE-SPEC-V1.zh.md) · [`DONG-AND-SHUO-ENGINE.zh.md`](DONG-AND-SHUO-ENGINE.zh.md) · [`ONE-WEN.zh.md`](ONE-WEN.zh.md) · [`WEN-SOUL-AND-GENERAL-COMPILER.zh.md`](WEN-SOUL-AND-GENERAL-COMPILER.zh.md) · [`STRUCTURES-AND-DYNAMICS-MAP.zh.md`](STRUCTURES-AND-DYNAMICS-MAP.zh.md) · [`docs/LOOP.md`](../../LOOP.md)

---

## 0. Phase-A 六线已核验基线清单（均已通过只读审阅 `#99` 并合入本分支）

| 作者线 | 原提交 SHA | 新增/改动路径 | 核验摘要 |
|---|---|---|---|
| `scale-drift-formal` | `152c3288199f3be97cbda3b3218c9d1bd833b521` | [`formal/Dao/Core/WenSemantics/GradableScaleDrift.lean`](../../../formal/Dao/Core/WenSemantics/GradableScaleDrift.lean) | Rank-0 `Init`-only，632 行 / 59 声明，`TOTAL=198 WITH_AXIOMS=0`（严格 `#[]`），零 `sorry`/`.injEq`/`deriving Repr` |
| `grammar-dyn-formal` | `0dd33596166c85c9654bb83c85db5aca07dd4d35` | [`formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean`](../../../formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean) | Rank-0 `Init`-only，1212 行 / 87 声明，`TOTAL=508 WITH_AXIOMS=0`（严格 `#[]`），11 族码点双向校验 `glyph_cp_mismatches=0` |
| `wen-grammar-runtime` | `ef08bc7b3ed8381d7d65ef8580c32486349c8b5f`（父 `7e616744886ee7f192db5096927ac5e611f2bbb3`） | [`grammar_runtime.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/grammar_runtime.rs)、[`mod.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/mod.rs)、[`wen_general.rs`](../../../wen/crates/daoli-wen-skin/examples/wen_general.rs)、[`tests/grammar_runtime.rs`](../../../wen/crates/daoli-wen-skin/tests/grammar_runtime.rs) | `#![no_std]` + `alloc`、`#![forbid(unsafe_code)]`、零浮点；`--lib` 47/47、`general_compiler` 21/21、`grammar_runtime` 6/6；已将 `Bei` 对齐为 `"reject"` |
| `ideal-wen-prelude` | `c05dc0e7a42d2ee489f2e26251c36f70c82fe10b` | [`ideal_wen_prelude.gwen`](../../../wen/examples/general/ideal_wen_prelude.gwen)、[`ideal_wen_scale_drift.gwen`](../../../wen/examples/general/ideal_wen_scale_drift.gwen) | 纯 `理`（`wall_bits=0`）、`dual_edition_verified=true`、零 `立据`、零碰撞；12 + 14 律 |
| `canon-kernel-dissip` | `0ed900c3f71a870c51f5c5f704cf51b375c46f4e` | 原 `canon_01_kernel_laws.gwen`、`canon_02_dissipation_laws.gwen`（现已收束入 [`canon/01_kernel_canon.gwen`](../../../wen/examples/general/canon/01_kernel_canon.gwen)、[`canon/02_dissipation_canon.gwen`](../../../wen/examples/general/canon/02_dissipation_canon.gwen)） | 纯 `理`（`wall_bits=0`）、`dual_edition_verified=true`、零 `立据`、零碰撞；17 + 16 律 |
| `canon-struct-comm-align` | `c677f36fca1696e33acc6ee81e8de802326bdd1f` | 原 `canon_03_structure_comm.gwen`、`canon_04_alignment_shengsheng.gwen`（现已收束入 [`canon/03_structure_canon.gwen`](../../../wen/examples/general/canon/03_structure_canon.gwen)、[`canon/04_communication_canon.gwen`](../../../wen/examples/general/canon/04_communication_canon.gwen)、[`canon/05_alignment_canon.gwen`](../../../wen/examples/general/canon/05_alignment_canon.gwen)） | 纯 `理`（`wall_bits=0`）、`dual_edition_verified=true`、零 `立据`、零碰撞；27 + 13 律 |

> **跨全库英文标识唯一性审阅（历史基线 `verifier-5` `#99` → 已清零）**：Wave 5 Phase-A 时 13 篇 `.gwen` 留存 3 处 Wave 1–4 历史重名（`ActionAxioms`、`SameOrbit`、`nat_ne_of_beq_false`）；现已通过重命名 `group_dynamics_bridge.gwen` 与 `transform_information_laws.gwen` 彻底清零——全部 **18** 篇 `.gwen` 文件（`337` 条 `律曰`、`1,110` 个唯一英文标识）跨文件碰撞数为 **`0`**，详见 §5.3。

---

## 1. 理想《文》无碰撞单字原语谱

### 1.1 `wen_general grammar-check` 实测零碰撞基准

在运行时 `SingleCharGrammarRegistry::canonical()`（[`grammar_runtime.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/grammar_runtime.rs)）中，碰撞检查并非硬编码白名单，而是**动态启动** `GeneralSession::with_bootstrap()` 读取真实基础库词表、通用解析器保留字与 `.wenz` 表层关键字表进行交叉比对：

| 指标 | 实测数值（`wen_general grammar-check --json`） | 数据来源 |
|---|---|---|
| `clean` | `true` | 动态检查返回零冲突 |
| `family_count` | `12` | 11 族核心语法—动力学 + `GradableScaleDrift`（`度`/`阈`/`移`/`顺`） |
| `checked_primitive_count` | `43` | 每个原语均满足 `chars().count() == 1` 且内部无重复 |
| `bootstrap_name_count` | `312` | 由 `collect_bootstrap_names()` 动态加载 `BOOTSTRAP_WENZ` |
| `general_keyword_count` | `68` | `GENERAL_PARSER_RESERVED_KEYWORDS`（显式含 `析`、`界`、`于`） |
| `wenz_keyword_count` | `30` | `crate::keywords::KEYWORDS`（29 项）+ 输入别名 `令`（对应 `若`） |
| `collision_count` | `0` | 负向单测确认若插入 `析`、`界`、`于` 或基础库字 `同` 均按 `CollisionSource` 精确捕获 |

### 1.2 三层字形协调说明（如实记录差异，避免混写）

三层**一致避开**内核保留字 `析`（`U+6790`，`match`）与 `界`（`U+754C`，`Sort`），统一改用 `辨`（`U+8FA8`）与 `垣`（`U+57A3`）。由于各层面对的关键字面不同，存在如下精确协调映射：

| 概念 | [`GrammarDynamicsMap.lean`](../../../formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean)（Lean 语义层） | [`grammar_runtime.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/grammar_runtime.rs)（可运行全词表零碰撞注册表） | [`ideal_wen_prelude.gwen`](../../../wen/examples/general/ideal_wen_prelude.gwen)（纯 `.gwen` 导言） | 避让原因 |
|---|---|---|---|---|
| 边界 | `垣`（`.yuan`，`U+57A3`） | `垣` | `垣` | 避开 `界`（`U+754C`，`Sort`） |
| 词义辨析 / 扩域分化 | `辨`（`.bian`，`U+8FA8`） | `辨` | `辨` | 避开 `析`（`U+6790`，`match`） |
| 载体 | `体`（`companionGlyphs`） | `载` | `体`（纯 `.gwen` 可用） | 避开 `.wenz` 关键字 `Kw::Ti`（`体`） |
| 承受 / 锚点格位 | `于`（`ThematicMarker`） | `受` | `于` 仅出现在 `句曰` 字面模板中 | 避开 `parser.rs` 保留字 `于`（`parse_fill_back` / `can_start_arg`） |
| 使役干预 | `使`（主字）/ `令`（伴字） | `使` | `使`（定义在 [`shi_intervention.gwen`](../../../wen/examples/general/shi_intervention.gwen)；导言里只改写一态的旧定义已更名 `替步`） | 避开 `.wenz` 输入别名 `令`（`Kw::Let`） |
| 条件引导 | `若`（`.ruo`，`U+82E5`） | `倘` | `若` 仅出现在 `句曰` 模板中（未使用 `倘`） | 避开 `.wenz` 关键字 `若`（`Kw::Let`） |

### 1.3 全 43 个可运行无碰撞单字原语一览（`SingleCharGrammarRegistry::canonical()`）

| # | 族别（`GrammarFamily`） | 中文标签 | 无碰撞单字原语（共 43 字） | 对应动力学靶标（`dynamics_target`） |
|---|---|---|---|---|
| 1 | `NominalCarrier` | 名载域垣 | `载` `境` `窗` `垣` | `Carrier` / `Context` / `ObservationWindow` / `Boundary`（`垣` 替 `界`，`载` 替 `体`） |
| 2 | `VerbNarrowing` | 动迁流轨 | `动` `流` `轨` | `SitOpNarrowing` / `DynFlow` / `Trajectory` |
| 3 | `CaseThematicRole` | 格位因果 | `以` `受` `自` `至` | `CausalRole.taker`（Lean `GrammarDynamicsMap.lean` 已对齐为 `.taker`，`限` 专用于 `.constraint`） / `CausalRole.anchor`（`受` 避 `于`） / `CausalRole.source` / `CausalRole.outcome` |
| 4 | `CausativeIntervention` | 使令干预 | `使` | `SurgicalIntervention`（避 `.wenz` 别名 `令`） |
| 5 | `NominalizationSlice` | 名化切片 | `所` `者` | `SuoImage` / `ZheCarrier` |
| 6 | `ConditionalClause` | 条件从句 | `倘` `且` `则` | `Implication`（`倘` 避 `若`） / `ConjunctionClause` / `Consequence` |
| 7 | `TenseAspectHorizon` | 时体视界 | `昔` `今` `将` `期` | `PastHorizon` / `CurrentHorizon` / `FutureHorizon` / `Deadline` |
| 8 | `EpistemicModalityWall` | 认识壁态 | `定` `悖` `缺` `未` | `GradableVerdict.ding` / `.bei` / `.que` / `.wei`（壁名 `理/验/愿/闻/运` 维持保留） |
| 9 | `TopicFocusAnaphora` | 焦栈回指 | `临` `其` `延` `交` | `FocusStack` / `ResolveFocus` / `Continuation` / `JointKernel` |
| 10 | `SyntaxOrderAmbiguity` | 序歧变衡 | `变` `衡` `括` `破` | `SurfaceShift` / `EquivalenceCheck` / `ExplicitGrouping` / `BrokenInvariant` |
| 11 | `PolysemyVocabSplit` | 多义词辨 | `限` `余` `竭` `生` `扩` `辨` | `Bound` / `Margin` / `Depletion` / `Generate` / `CarrierExpansion` / `ConceptSplit`（`辨` 替 `析`） |
| 12 | `GradableScaleDrift` | 度阈移顺 | `度` `阈` `移` `顺` | `OrderedScale` / `ThresholdBand` / `ScaleDriftStep` / `MonotoneCoherent` |

---

## 2. 传统语言学 11 类语法 ↔ 动力学总映射表（附第 12 拓展项）

下表将传统语言学类别逐项挂到 [`formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean`](../../../formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean)（`#[]` 零公理）与 [`wen/crates/daoli-wen-skin/src/classical/general/grammar_runtime.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/grammar_runtime.rs) / [`wen_general`](../../../wen/crates/daoli-wen-skin/examples/wen_general.rs) CLI 的真实声明名上。既有 `Dao.Core` 底座模块均已在 `main` 上。

| # | 语言学族别 | Lean `GrammarFamily` / `SingleCharPrimitive` | Lean `targetRef` 与核心定理（[`GrammarDynamicsMap.lean`](../../../formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean)） | Rust 运行时组件与 `wen_general` CLI | 既有 `main` 底座模块 |
|---|---|---|---|---|---|
| 1 | 名词与载体（Nominal / Carrier） | `nominalCarrier` / `ming`（`名`，`U+540D`） | `SituationOperator.CarrierSort / UnifiedDynamicsBus.DynSys` | `SingleCharGrammarRegistry`（`载`/`境`/`窗`/`垣`） | [`SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean) · [`UnifiedDynamicsBus.lean`](../../../formal/Dao/Core/Structure/UnifiedDynamicsBus.lean) |
| 2 | 动词与情境收窄（Verb / Situation Narrowing） | `verbSituationNarrowing` / `dong`（`动`，`U+52A8`） | `SituationOperator.SitOp.narrow / situationNarrowComp`；`roleBoundSitOpPreservesNarrowing` | `SitOpRoleFrame`、`SingleCharGrammarRegistry`（`动`/`流`/`轨`） | [`SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean) |
| 3 | 格位与题元角色（Case / Thematic Role） | `caseThematicRole` / `yi`（`以`，`U+4EE5`） | `ThematicMarker`（`以`/`于`/`自`/`至`）、`thematicMarkerToCausalRoleInj`、`RoleBinding`、`RoleFrame`、`roleBindSitOp`、`roleBindDynSys`、`missingRequiredRoleYieldsQue` | `CausalRole`（`载`/`以`/`自`/`观`/`受`/`限`/`动`/`至`/`志`/`隐`）、`RoleSlotSpec`、`RoleBinding`、`FrameValidation`、`SitOpRoleFrame`（缺必填→`缺`，冲突重复→`悖`，幂等去重） | [`SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean) |
| 4 | 使役与外科干预（Causative / Intervention） | `causativeIntervention` / `shi`（`使`，`U+4F7F`） | `dynSysOfModularPassive`、`dynSysOfCausativeDo`、`CausativeInterventionDynamics`、`interventionRedirectsTrajectory`、`roosterCausativeWitness`、`interventionBreaksPriorInvariantWitness` | `SingleCharGrammarRegistry`（`使`） | [`SurgicalIntervention.lean`](../../../formal/Dao/Core/Structure/SurgicalIntervention.lean) · [`FocusCombinators.lean`](../../../formal/Dao/Core/WenSemantics/FocusCombinators.lean) |
| 5 | 名物化与切片（Nominalization / Slice） | `nominalizationSlice` / `zhe`（`者`，`U+8005`） | `zheSliceProc`、`zheSliceDynSys`、`zheSliceExpansion`、`zheSliceRestrictedUnderExpansion`、`suoImageRespectsDynHom`、`expansionSplitsOldZheSliceWitness` | `SingleCharGrammarRegistry`（`所`/`者`） | [`FocusCombinators.lean`](../../../formal/Dao/Core/WenSemantics/FocusCombinators.lean) · [`OpenCarrierDynamics.lean`](../../../formal/Dao/Core/Structure/OpenCarrierDynamics.lean) |
| 6 | 条件与从句语境（Conditional / Clause Context） | `conditionalClauseContext` / `ruo`（`若`，`U+82E5`） | `RehearsalAndMing.enterRehearsal / rollbackRehearsal`、`ClauseRole`、`ClauseEntry`、`foldClauseChain`、`composeClauseChain` | `SingleCharGrammarRegistry`（`倘`/`且`/`则`） | [`RehearsalAndMing.lean`](../../../formal/Dao/Core/WenSemantics/RehearsalAndMing.lean) |
| 7 | 时体与视界期限（Tense-Aspect / Horizon） | `tenseAspectHorizon` / `ji`（`际`，`U+9645`） | `SituationOperator.LueGuard / RehearsalAndMing.shiftWorldHorizon` | `SingleCharGrammarRegistry`（`昔`/`今`/`将`/`期`） | [`SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean) · [`Deadlines.lean`](../../../formal/Dao/Core/Dissipation/Deadlines.lean) |
| 8 | 认识情态与壁格（Epistemic Modality / Wall） | `epistemicModalityWall` / `yuan`（`垣`，`U+57A3`） | `pureLiClauseChainStaysPureLi`、`anyWenClauseQuarantinesSentence`、`clauseChainMonotoneStratum`、`anyYuanClauseBreaksCleanLi` | `GradableVerdict`（`定`/`悖`/`缺`/`未`）、`wen_general check --walls` | [`RehearsalAndMing.lean`](../../../formal/Dao/Core/WenSemantics/RehearsalAndMing.lean) · [`SelfReferenceBoundary.lean`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean) |
| 9 | 话题焦点与回指（Topic-Focus / Anaphora） | `topicFocusAnaphora` / `lin`（`临`，`U+4E34`） | `FocusStack`、`AnaphoraResolutionBridge`、`ambiguousAnaphoraNeverGuesses`、`uniqueFocusResolvesCleanly`、`missingFocusYieldsQue` | `FocusOrigin`、`FocusEntry`、`FocusResolution`、`FocusStack`、`keep_max_focus`；CLI：`wen_general focus --entry <id:domain:depth:weight[:origin]>... [--hint-domain <d>] [--hint-id <id>] [--json]` | [`FocusCombinators.lean`](../../../formal/Dao/Core/WenSemantics/FocusCombinators.lean) |
| 10 | 语序与歧义（Syntax-Order / Ambiguity） | `syntaxOrderAmbiguity` / `xu`（`序`，`U+5E8F`） | `RehearsalAndMing.AmbiguityPool / boundedPoolBind` | `定读`/`问读`（规则 A1，DAG 拒环）；CLI：`wen_general ask`、`wen_general diff-bundles` | [`RehearsalAndMing.lean`](../../../formal/Dao/Core/WenSemantics/RehearsalAndMing.lean) · [`TransformDynamicsBridge.lean`](../../../formal/Dao/Core/Structure/TransformDynamicsBridge.lean) |
| 11 | 多义与词表分化（Polysemy / Vocab Split） | `polysemyVocabSplit` / `bian`（`辨`，`U+8FA8`） | `OpenCarrierDynamics.VocabRefinement / refinementStrictlyResolvesSplitIff`、`grammarFamilyDynamicsCoverage`（总覆盖与码点互异证明） | `SingleCharGrammarRegistry`（`限`/`余`/`竭`/`生`/`扩`/`辨`）；CLI：`wen_general split`、`wen_general grammar-check [--json]` | [`OpenCarrierDynamics.lean`](../../../formal/Dao/Core/Structure/OpenCarrierDynamics.lean) |
| 12* | 拓展：渐进尺度与阈值漂移（`度`/`阈`/`移`/`顺`） | 独立模块 `GradableScaleDrift.lean`（不与 `GrammarDynamicsMap.lean` 互引） | 见 §3（`GradableVerdict`、`ThresholdBand`、`ScaleDriftTrace` 等） | `ExactRat`、`GradableDriftTracker`、`emit_drift_witness_gwen`；CLI：`wen_general drift --step ... [--track-state <x>] [--json]` | [`OrderedScale.lean`](../../../formal/Dao/Core/Dissipation/OrderedScale.lean) · [`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean) |

> **实测 CLI 示例（`wen-grammar-runtime` `#94`）**：`wen_general focus --entry a:Agent:1:5:objectDecl --entry b:Agent:1:5:localLet --hint-domain Agent --json` 输出 `{"resolution":"ambiguous","verdict":"QUE","verdict_zh":"缺","tri_verdict":"openLocus",...}`，严格遵守平票不猜（同 `(scope_depth, weight)` 绝不静默择一）。

---

## 3. 模糊谓词与阈值漂移无损追踪（`度`/`阈`/`移`/`顺`）

针对自然语言与现实度量中常见的「高/低/安全/危险」等渐进谓词，Phase-A/B 以**四态不塌缩**（`定`/`悖`/`缺`/`未`）、**精确整数/有理数**（零浮点）与**非空洞的 `数位` 编码见证**打通了 Lean 形式化、纯 `理` `.gwen` 与 Rust 运行时三层：

### 3.1 端点约定差异（如实记录，防止跨层误读）

| 层 | 所在文件 | `定`（`BandAbove`） | `悖`（`BandBelow`） | `缺`（灰区 `BandGray`） | 映射到 `Openness.TriVerdict` |
|---|---|---|---|---|---|
| **Lean 形式层** | [`formal/Dao/Core/WenSemantics/GradableScaleDrift.lean`](../../../formal/Dao/Core/WenSemantics/GradableScaleDrift.lean) | 严格 `high < x` | 严格 `x < low` | **闭灰区** `[low, high]` | `GradableVerdict.toTriVerdict`（`ding→allow`，`bei→reject`，`que\|wei→openLocus`） |
| **Rust 运行时** | [`wen/crates/daoli-wen-skin/src/classical/general/grammar_runtime.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/grammar_runtime.rs) | 严格 `high < x` | 严格 `x < low` | **闭灰区** `[low, high]` | `GradableVerdict::to_tri_verdict`（`ef08bc7b` 已修正为 `Bei => "reject"`，对齐 `Openness.TriVerdict`） |
| **General 《文》语料** | [`wen/examples/general/ideal_wen_scale_drift.gwen`](../../../wen/examples/general/ideal_wen_scale_drift.gwen) | 闭 `high ≤ x` | 闭 `x ≤ low` | **开灰区** `low < x < high`（退化情形 `low = high = x` 时两谓词同时成立，求值器优先归 `定`） | 纯 `.gwen` 四态归纳 `度判\|IwsVerdict`（`定`/`悖`/`缺`/`未`） |

> 注：两套端点约定各自内部严格一致且均不把灰区塌缩为布尔值；[`ScaleDriftBridge.lean`](../../../wen/bridges/general/ScaleDriftBridge.lean) 在自然数尺度上显式执行开/闭端点转换（`iws_band_above_monotone` 经 `high = 0` 分支与 `high - 1 < x` 移位；`iws_band_below_antitone` 经 `x < low + 1` 统一移位），严禁混同边界等号情形。

### 3.2 三层组件与核心定理对照

1. **Rank-0 零公理 Lean 形式化（`GradableScaleDrift.lean`，`152c3288`，`TOTAL=198 WITH_AXIOMS=0`）**：
   - 四态判据与偏序：`GradableVerdict`（`ding`/`bei`/`que`/`wei`）、`GradableVerdict.beq`、`GradableVerdict.decEq`、`GradableVerdict.toTriVerdict`、`GradableVerdict.isSettled`、`GradableVerdict.orderLe`、`gradableVerdictOrderLeRefl`、`gradableVerdictOrderLeTrans`、`gradableVerdictOrderLeAntisymm`、`gradableVerdictGrayNeverSettled`、`gradableVerdictSettledNotOpenLocus`、`gradableVerdictDecidedDistinct`。
   - 阈带与可计算求值：`ThresholdBand`、`StrictSep`、`BandAbove`、`BandBelow`、`BandGray`、`OrderTestSound`、`strictLtB`、`strictLtBTrueIff`、`strictLtBFalseIff`、`evalBand`、`evalBandOpt`、`evalBandNeWei`、`evalBandOptNone`、`natLeBool`、`natLeBoolSound`。
   - 单调一致性（`顺`）：`MonotoneCoherent`、`AntitoneCoherent`、`bandAboveMonotoneCoherent`、`bandBelowAntitone`、`bandNeverBothAboveAndBelow`、`bandWeakNeverBothOfStrictSep`、`bandGrayExcludesSettled`、`evalBandDingIff`、`evalBandBeiIff`、`evalBandQueIff`、`evalBandGraySound`、`bandEvalPreservesOrder`（当 `x ≤ y` 时判态只可沿 `bei → que → ding` 前进，绝不倒退）。
   - 尺度同态与漂移轨迹（`移`）：`ScaleHom`、`ScaleHom.id`、`ScaleHom.comp`、`scaleHomPreservesAbove`、`ScaleStage`、`ScaleDriftStep`、`driftPreservesValidity`、`ScaleDriftTrace`、`ScaleDriftTrace.transport`、`ScaleDriftTrace.allStagesCoherent`、`driftTraceCoherentAllSteps`、`driftBandGraySound`、`wideningDriftPreservesGray`。
   - **两类锐利 `#[]` 反例见证**：
     - `nonMonotoneThresholdSelfContradiction`：在 `natOrderedScale` 上给出违反 `顺` 的显式见证（`x ≤ y` 却 `holds x ∧ ¬ holds y`）；
     - `uncalibratedDriftInvalidatesOldClaim`：同一不变状态 `x = 5` 在阈带 `[2,4]` → `[4,6]` → `[6,8]` 漂移下由 `ding` 转为 `que` 再转为 `bei`（均违反 `highCovariant`）。
2. **Rust 精确有理运行时与 CLI（`grammar_runtime.rs` / `wen_general drift`，`ef08bc7b`，零浮点）**：
   - `ExactRat`：约简 `i128/i128`，以 256 位拓宽乘法 `mul_u128_wide` 实现无溢出全序 `Ord`，拒绝浮点与零分母。
   - `GradableDriftTracker`：检查 `CoherentCovariant`（**仅当**每步阈带有效、相邻步满足协变收紧 `prev.low ≤ next.low ∧ next.high ≤ prev.high`、观测与阈带一致、满足单调性且无跨步失效）、`BandInversion`、`ObservationMismatch`、`MonotoneContradiction`、`DriftInvalidation`、`UncalibratedDrift`；`emit_drift_witness_gwen` 使用定宽十进制 `数位` 列表与四态 `度判`（`定`/`悖`/`缺`/`未`，严格区分 `缺` 与 `悖`）直接从经最小公倍数缩放后的真实整数见证坐标发射纯 `理`（`wall_bits == 0`）、双版一致（`dual_edition_verified == true`）、零 `立据` 的 `.gwen` 见证（无 `true ≠ false` 哑占位符，全部经 `tests/grammar_runtime.rs` 通过 `GeneralSession::with_bootstrap()` 复验）。
   - 实测 CLI（`#94`）：`wen_general drift --step 1/2:5/2 --step 7/2:9/2 --track-state 3 --json` → `{"status":"DriftInvalidation","verdict":"BEI","has_witness_gwen":true,...}`。
3. **纯 `理` 《文》语料（`ideal_wen_scale_drift.gwen`，`c05dc0e7`）**：完整收录 14 条定理与两类反例见证（详见 §4.2）。

---

## 4. 五大谱系《文》道理总谱（Canon Atlas）

以下按「**`字`（`zh|en`）→ 所需境（最小前提）→ 推出之`字`/结论 → 缺前提反例见证 → `Dao` 形式化定理与桥接状态**」完整收录 Phase-A 全部 6 篇新语料，并总览既有 Wave 1–4 语料与 7 座零公理桥。

> **符号约定**：`已桥接` = 在 [`general_bridges_ledger.json`](../../../wen/bridges/general/general_bridges_ledger.json) 中通过 `GeneralGuard.run` 零公理校验；`待桥接` = 已同时存在纯 `理` `.gwen` 证明与 `Dao` Lean 定理，尚未写入 `wen/bridges/general/` 跨核胶水层；`语料自证` = 作为导言/组合/教学演示在 `.gwen` 内部完整证成。

### 4.0 「使」：[`shi_intervention.gwen`](../../../wen/examples/general/shi_intervention.gwen)（`DAO-SHI-INTERVENTION`）

`使` 把一处的机制换掉，别处的机制不动，再走一步，对应 Lean 的 `doStep`；`任` 什么也不换，只走一步，对应 `passiveStep`。

| `字`（`zh\|en`） | 说什么 | 对应 `Dao` 定理与桥接状态 |
|---|---|---|
| `承使当且仅当\|shi_quotient_exists_iff` | 窗里每个值都举得出一个代表态时：对准许的那些 `使`，一份摘要承得住，当且仅当看来相同的两态 `使` 后仍相同，且不及旁 | [`SurgicalIntervention.lean`](../../../formal/Dao/Core/Structure/SurgicalIntervention.lean) `surgicalQuotientExistsIff`（已桥接，双向） |
| `自续未必承使\|shi_passive_not_entails` | 在鸡鸣模型里，只看鸡与天是否一致（`同声`）：任其自行时，窗中所见足以自续；`使鸡鸣` 当步也不及旁；这扇窗仍承不住 `使鸡鸣` | 同上 `passiveClosedNotEntailsSurgicalQuotient`（已桥接，双向） |
| `使鸡鸣再任天同任`、`使鸡鸣再任未必天明`、`使晨亮再任则天明` | 使鸡鸣，再任一步，天与从未使过一样；使晨亮，再任一步，天必明 | 语料自证 |

这一反例先已写在 [`canon/03`](../../../wen/examples/general/canon/03_structure_canon.gwen) 的 `雄鸡混杂被动闭斥手术商`，那里另立一套鸡的模型、把 `使鸡鸣` 直接写成一个函数；本篇改用通用的 `使` 说同一个 Lean 定理。晨光带动鸡鸣与天明，是我们给模型设定的接法；这些律只说这个模型。只看当步，`使鸡鸣` 与 `使晨亮` 都不改天；单看天，要再走一步才分得出是哪一种 `使`。

桥：[`ShiInterventionBridge.lean`](../../../wen/bridges/general/ShiInterventionBridge.lean)。每一句都写明说的是哪个系统：「使 晨机构 随晨 鸡 鸣 s」是在晨机构里，各处照「随晨」行，把鸡换成「鸣」，再走一步。

### 4.1 导言谱：[`ideal_wen_prelude.gwen`](../../../wen/examples/general/ideal_wen_prelude.gwen)（`DAO-IDEAL-WEN-PRELUDE` / `DaoIdealWenPrelude`，`c05dc0e7`）

- 校验：`stratum=0` · `wall_bits=0`（纯 `理`）· `dual_edition_verified=true` · `face_hex=e86622eb3b0653d5...` · `root_hex=b4c21b06ec7f1c34...` · `notations_after=9` · `prec_edges=4` · `derived_rules=["推守动保境"]` · 复合 `字`：`守动|iwp_guard_narrow`、`移垣|iwp_moving_boundary`。

| `字`（`zh\|en`） | 所需境 | 推出之`字`/结论 | 缺前提反例见证 | 对应 `Dao` 定理与桥接状态 |
|---|---|---|---|---|
| `判异不等\|iwp_nat_ne_of_beq_false` | 两个 `数` 满足 `beq = false` | 二者不等（`¬ a = b`） | —（判等引理） | 基础算术（语料自证） |
| `动合保境\|iwp_narrow_comp_preserves_ctx` | 两个保境情境收窄算子 | 复合算子仍保境（`守动` 之基） | — | [`SituationOperator.lean`](../../../formal/Dao/Core/WenSemantics/SituationOperator.lean)（待桥接） |
| `所像保等变\|iwp_suo_image_equivariant` | 等变映射与源态动作 | `所` 像随作用等变保持 | — | [`GrammarDynamicsMap.lean`](../../../formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean) `suoImageRespectsDynHom`（待桥接） |
| `者切片保闭\|iwp_zhe_slice_closed` | 子载体切片与封闭步进 | 切片在步进下保持封闭 | `扩载破旧衡\|iwp_expansion_breaks_old_inv` | [`GrammarDynamicsMap.lean`](../../../formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean) `zheSliceRestrictedUnderExpansion`（待桥接） |
| `替步改轨见证\|iwp_causative_redirects_traj`（原名 `使改轨见证`） | 只在一态上改写一步 | 具体轨迹分岔见证 | 同篇内构造对比 | 语料自证。`interventionRedirectsTrajectory` 说的是换掉一处机制（`doStep`），即 §4.0 的 `使`，与这一条不是同一句 |
| `其歧归缺\|iwp_ambiguous_anaphora_que` | 焦点栈存在 `(depth, weight)` 平票 | 解析结果为 `缺`，绝不猜测 | 同篇平票见证 | [`GrammarDynamicsMap.lean`](../../../formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean) `ambiguousAnaphoraNeverGuesses`（待桥接） |
| `其独归定\|iwp_unique_anaphora_ding` | 焦点栈有唯一最高优先候选 | 解析结果为 `定` | `其歧归缺` | [`GrammarDynamicsMap.lean`](../../../formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean) `uniqueFocusResolvesCleanly`（待桥接） |
| `扩载破旧衡\|iwp_expansion_breaks_old_inv` | 非保守扩域引入漏边 | 旧不变量被显式击穿 | 本条即反例见证 | [`GrammarDynamicsMap.lean`](../../../formal/Dao/Core/WenSemantics/GrammarDynamicsMap.lean) `expansionSplitsOldZheSliceWitness`（待桥接） |
| `交序异果见证\|iwp_order_swap_changes_result` | 非交换二步组合 | 调换顺序改变输出 | 本条即反例见证 | [`UnifiedDynamicsBus.lean`](../../../formal/Dao/Core/Structure/UnifiedDynamicsBus.lean)（待桥接） |
| `辨词异义见证\|iwp_vocab_split_separates` | 两种操作在观测下分岔 | 逼出词义分化（`辨` 替 `析`） | 本条即反例见证 | [`OpenCarrierDynamics.lean`](../../../formal/Dao/Core/Structure/OpenCarrierDynamics.lean)（待桥接） |
| `守动保境\|iwp_guard_narrow_preserves_ctx` | 复合 `字` `守动` 展开 | 保持境约束 | — | 复合 `字` 派生（语料自证） |
| `守动合演\|iwp_guard_narrow_step_demo` | 派生推式 `推守动保境` | 单步推进演示 | — | 派生推式演示（语料自证） |

### 4.2 度阈移顺谱：[`ideal_wen_scale_drift.gwen`](../../../wen/examples/general/ideal_wen_scale_drift.gwen)（`DAO-IDEAL-WEN-SCALE-DRIFT` / `DaoIdealWenScaleDrift`，`c05dc0e7`）

- 校验：`stratum=0` · `wall_bits=0`（纯 `理`）· `dual_edition_verified=true` · `face_hex=3a98704309d97b19...` · `root_hex=af8e422c7e5fb5ef...` · `notations_after=10` · `prec_edges=5` · `derived_rules=["推阈上顺"]` · 四态归纳：`度判|IwsVerdict`（`定`/`悖`/`缺`/`未`）、`度观|IwsObs`、`阈带|IwsBand`（注意闭 `high ≤ x` / `x ≤ low` 与开灰区 `low < x < high` 约定）。

| `字`（`zh\|en`） | 所需境 | 推出之`字`/结论 | 缺前提反例见证 | 对应 `Dao` 定理与桥接状态 |
|---|---|---|---|---|
| `阈上顺律\|iws_band_above_monotone` | `x ≤ y` 且 `high ≤ x` | `high ≤ y` | `逆顺自悖见证` | [`GradableScaleDrift.lean`](../../../formal/Dao/Core/WenSemantics/GradableScaleDrift.lean) `bandAboveMonotoneCoherent`（**已桥接**：[`ScaleDriftBridge.lean`](../../../wen/bridges/general/ScaleDriftBridge.lean)） |
| `阈上成顺\|iws_band_above_is_monotone` | 阈带 `阈带\|IwsBand` | `阈上` 谓词满足 `顺` | `逆顺自悖见证` | `GradableScaleDrift.bandAboveMonotoneCoherent`（待桥接） |
| `阈下逆律\|iws_band_below_antitone` | `x ≤ y` 且 `y ≤ low` | `x ≤ low` | `逆顺自悖见证` | [`GradableScaleDrift.lean`](../../../formal/Dao/Core/WenSemantics/GradableScaleDrift.lean) `bandBelowAntitone`（**已桥接**：[`ScaleDriftBridge.lean`](../../../wen/bridges/general/ScaleDriftBridge.lean)） |
| `阈下成逆顺\|iws_band_below_is_antitone` | 阈带 `阈带\|IwsBand` | `阈下` 谓词满足逆顺 | — | `GradableScaleDrift.bandBelowAntitone`（待桥接） |
| `灰区不双判\|iws_band_disjoint_above_below` | `low < high` | 不可能同时 `BandAbove` 与 `BandBelow` | — | `GradableScaleDrift.bandNeverBothAboveAndBelow`（待桥接） |
| `阈上归定\|iws_above_evals_to_ding` | `high ≤ x` | 观测求值为 `定` | — | `GradableScaleDrift.evalBandDingIff`（待桥接） |
| `灰区归缺\|iws_gray_evals_to_que` | `low < x < high` | 观测求值为 `缺`（不塌缩） | — | `GradableScaleDrift.evalBandQueIff` / `evalBandGraySound`（待桥接） |
| `阈下归悖\|iws_below_strict_evals_to_bei` | 严格低于下阈（`x ≤ low ∧ x < high`；退化 `low = high = x` 优先归 `定`） | 观测求值为 `悖` | — | `GradableScaleDrift.evalBandBeiIff`（待桥接） |
| `未观归未\|iws_unobserved_evals_to_wei` | 未观测输入 | 观测求值为 `未` | — | `GradableScaleDrift.evalBandOptNone`（待桥接） |
| `移顺保定\|iws_covariant_drift_preserves_ding` | 单调尺度映射 + 协变阈值 | 保持 `定` 与 `顺` | `阈移旧判失效见证` | `GradableScaleDrift.driftPreservesValidity`（待桥接） |
| `移迹保顺\|iws_drift_trace_preserves_above` | 整条协变漂移轨迹 | 沿迹各步保持 `阈上` | `阈移旧判失效见证` | `GradableScaleDrift.driftTraceCoherentAllSteps`（待桥接） |
| `推法顺律演示\|iws_rule_demo` | 派生推式 `推阈上顺` | 推演示例 | — | 派生推式演示（语料自证） |
| `逆顺自悖见证\|iws_nonmonotone_contradiction_witness` | 无 `顺` 约束之校准 | `x ≤ y` 却 `holds x ∧ ¬ holds y` | 本条即反例见证 | `GradableScaleDrift.nonMonotoneThresholdSelfContradiction`（待桥接） |
| `阈移旧判失效见证\|iws_drift_invalidates_old_ding_witness` | 不变态 `x=5` + 非协变漂移 | `[2,4]`（`定`）→ `[4,7]`（`缺`）→ `[6,8]`（`悖`） | 本条即反例见证 | `GradableScaleDrift.uncalibratedDriftInvalidatesOldClaim`（待桥接） |

### 4.3 谱系一（核之律）：原 `canon_01_kernel_laws.gwen`（现已收束入 [`canon/01_kernel_canon.gwen`](../../../wen/examples/general/canon/01_kernel_canon.gwen)，原提交 `0ed900c3`）

- 原校验：`stratum=0` · `wall_bits=0`（纯 `理`）· `dual_edition_verified=true` · `face_hex=30ecedd1b879a874...` · `root_hex=43018e1dccceb8db...` · 共 17 律（36 声明）；独特律与 `读出判` 已并入 `canon/01_kernel_canon.gwen`，重复桥 `KernelCanonBridge.lean` 已退役（由双向 [`CanonKernelBridge.lean`](../../../wen/bridges/general/CanonKernelBridge.lean) 取代）。

| `字`（`zh\|en`） | 所需境 | 推出之`字`/结论 | 缺前提反例见证 | 对应 `Dao` 定理与桥接状态 |
|---|---|---|---|---|
| `核判异则不等\|ck_nat_ne_of_beq_false` | `beq = false` | `¬ a = b` | — | 基础判等（语料自证） |
| `闭蕴破证\|ck_agree_refutes_closed_cert` | 同读两态且真值相反 | 驳倒一切可靠且完备的封闭证书 | 本条即反例见证 | [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) `agreeRefutesClosedCert`（**已桥接**：现由 [`CanonKernelBridge.lean`](../../../wen/bridges/general/CanonKernelBridge.lean) 双向桥接 `canon_k_agreeRefutesClosedCert`；原单向 `KernelCanonBridge.lean` 已退役） |
| `纤维无裂始可闭\|ck_closed_iff_not_fiber_split` | 读出等价与显式可判前提 `decP : ∀ s, 可判 (P s)` | 封闭 ↔ 无纤维分裂 | `闭蕴破证` | [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) `closedIffNotFiberSplit`（待桥接） |
| `读出判\|ck_split_refutes_reads_off` | 存在 `FiberSplit` | 否定 `ReadsOff` 判据 | 本条即反例见证 | [`Observation.lean`](../../../formal/Dao/Core/Kernel/Observation.lean) `fiberSplitRefutesReadsOff`（待桥接） |
| `核大极最大\|ck_gfp_greatest`、`核大极展\|ck_gfp_unfold`、`核大极敛\|ck_gfp_fold`、`大极展敛\|ck_gfp_unfold_fold` | 单调算子 `F` 与后不动点 `K` | 最大不动点最大性、展开、折叠与双向展敛 | `gfpRejectsStepOutState`（Lean） | [`Fixpoint.lean`](../../../formal/Dao/Core/Kernel/Fixpoint.lean) `gfpGreatest` / `gfpPostfixed` / `gfpPrefixed` / `gfpFixed`（现由 [`CanonKernelBridge.lean`](../../../wen/bridges/general/CanonKernelBridge.lean) 双向桥接 `canon_k_gfpFixed`；原单向 `KernelCanonBridge.lean` 已退役） |
| `验不推常\|ck_prefix_split_leaks_bad` | 前缀分裂与无误报监控 | 有限前缀警报必漏放坏轨（`验 ⊭`） | 本条即反例见证 | [`FiniteLog.lean`](../../../formal/Dao/Core/Kernel/FiniteLog.lean) `splitPassesBad` · [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean) `soundPrefixMonitorPassesBad`（待桥接） |
| `独不推义\|ck_normative_non_entailment` | 动力学同时相容冲突价值取向 | 动力学单独推不出该选哪一种（`独 ⊭`） | `耦律可推义反例` | [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean) `ParamIndep.notEntails`（待桥接） |
| `耦律可推义反例\|ck_coupled_law_entails_counterexample` | 去掉价值独立性（耦合律） | 可推出单一选择（证 `独` 之独立前提不可省） | 本条即反例见证 | [`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean) `independentNecessaryCountermodel`（待桥接） |
| `展隙\|ck_lawvere_gap_unsaid`、`非无定点\|ck_moves_not` | `CkMoves` 无定点算子 `f` 与索引族 `psi : A → A → B`（`ck_lawvere_gap_unsaid`）；命题否定 `非 : 理境 → 理境`（`ck_moves_not`） | `psi` 说不出自身对角隙（`CkGap`）；命题否定无 `P ↔ ¬ P` 不动点（区别于布尔否定） | — | [`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean) `gapUnsaid`（`ck_lawvere_gap_unsaid` **已桥接**：[`OpennessCanonBridge.lean`](../../../wen/bridges/general/OpennessCanonBridge.lean)） |
| `展不归\|ck_unfolds_never_returns`、`核展开保域\|ck_unfolds_keeps_on`、`对角展不归\|ck_diagonal_unfolds_never_returns` | 构造性步进 `k + (n + 1)` 与 `Unfolds` | 展开永不回返旧项并保持域内 | — | [`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean) `Unfolds.keepsOn` / `Unfolds.neverReturns`（待桥接） |
| `续接分岔见证\|ck_continuation_handoff_split_witness` | 相同前缀、更换续接目标 | 产出相反结果（续接依赖后续） | 本条即反例见证 | [`Continuation.lean`](../../../formal/Dao/Core/Kernel/Continuation.lean) `exactSummaryIffSame`（待桥接） |

### 4.4 谱系二（耗散之律）：原 `canon_02_dissipation_laws.gwen`（现已收束入 [`canon/02_dissipation_canon.gwen`](../../../wen/examples/general/canon/02_dissipation_canon.gwen)，原提交 `0ed900c3`）

- 校验：`stratum=0` · `wall_bits=0`（纯 `理`）· `dual_edition_verified=true` · `face_hex=6d1928fe812616ff...` · `root_hex=269f17b2444216d4...` · 共 16 律（27 声明）。

| `字`（`zh\|en`） | 所需境 | 推出之`字`/结论 | 缺前提反例见证 | 对应 `Dao` 定理与桥接状态 |
|---|---|---|---|---|
| `耗判异则不等\|cd_nat_ne_of_beq_false` | `beq = false` | `¬ a = b` | — | 基础判等（语料自证） |
| `有序尺度自反\|cd_scale_le_refl`、`有序尺度传递\|cd_scale_le_trans`、`有序尺度加保序\|cd_scale_add_mono` | `OrderedScale` 公理 | 预序自反、传递与加法保序 | — | [`OrderedScale.lean`](../../../formal/Dao/Core/Dissipation/OrderedScale.lean)（待桥接） |
| `自然尺度右消\|cd_nat_right_cancellative`、`自然尺度互换\|cd_nat_interchange` | `natOrderedScale` | 满足右消去律与四项互换律 | `非消去尺度反例` | [`OrderedScale.lean`](../../../formal/Dao/Core/Dissipation/OrderedScale.lean) `natOrderedScaleRightCancellative` / `natOrderedScaleInterchange`（**已桥接**：[`DissipationRightCancBridge.lean`](../../../wen/bridges/general/DissipationRightCancBridge.lean) · [`DissipationInterchangeBridge.lean`](../../../wen/bridges/general/DissipationInterchangeBridge.lean)） |
| `余量传递不增\|cd_margin_transfer_bound`、`余量差搬运\|cd_margin_offset_carried`、`越余破底\|cd_late_margin_breach` | 正流出消耗余量、不凭空生余 | 余量搬运守恒且越余必破底线 | 本条含破底见证 | [`MarginTransfer.lean`](../../../formal/Dao/Core/Dissipation/MarginTransfer.lean) `offsetCarried` / `offsetUsedBreaches` · [`Deadlines.lean`](../../../formal/Dao/Core/Dissipation/Deadlines.lean) `lateMarginBreach`（待桥接） |
| `蓄池枯竭见证\|cd_reserve_pool_depletion_witness` | 重复提取超出补给 | 蓄池跌破生存底线 | 本条即反例见证 | [`ReservePool.lean`](../../../formal/Dao/Core/Dissipation/ReservePool.lean) `concurrentDrainBreachesFloor`（待桥接） |
| `错期不可逆见证\|cd_deadline_irreversible_witness` | 已越过截止期限 | 晚动作无法复原期前状态 | 本条即反例见证 | [`Deadlines.lean`](../../../formal/Dao/Core/Dissipation/Deadlines.lean) `CutAt.lateTurnFails`（待桥接） |
| `布尔序反\|cd_bool_le_refl`、`布尔序传\|cd_bool_le_trans`、`布尔或保序\|cd_bool_or_mono` | 布尔或序尺度 | 合法 `OrderedScale` 实例 | — | [`OrderedScale.lean`](../../../formal/Dao/Core/Dissipation/OrderedScale.lean) `boolOrScale`（待桥接） |
| `非消去尺度反例\|cd_bool_or_not_right_cancellative` | `boolOrScale` | 违反右消去律（`true ∨ true = false ∨ true`） | 本条即反例见证 | [`OrderedScale.lean`](../../../formal/Dao/Core/Dissipation/OrderedScale.lean) `boolOrScaleNotRightCancellative`（待桥接） |
| `逃逸破封见证\|cd_storage_escape_witness` | 存在未封漏径 | 守恒性被逃逸打破 | 本条即反例见证 | [`StorageEscape.lean`](../../../formal/Dao/Core/Dissipation/StorageEscape.lean) `boundedStorageEscape` / `boundedStorageNotViable`（待桥接） |

### 4.5 谱系三与四（结构与通信）：原 `canon_03_structure_comm.gwen`（现已收束入 [`canon/03_structure_canon.gwen`](../../../wen/examples/general/canon/03_structure_canon.gwen) 与 [`canon/04_communication_canon.gwen`](../../../wen/examples/general/canon/04_communication_canon.gwen)，原提交 `c677f36f`）

- 校验：`stratum=0` · `wall_bits=0`（纯 `理`）· `dual_edition_verified=true` · `face_hex=9a5b37613ff2e81d...` · `root_hex=4364968db7214e1c...` · 共 27 律（含辅助算术/探边/鸽笼引理）。

| `字`（`zh\|en`） | 所需境 | 推出之`字`/结论 | 缺前提反例见证 | 对应 `Dao` 定理与桥接状态 |
|---|---|---|---|---|
| 判等与序辅助（`cs_nat_ne_of_beq_false`、`cs_nat_beq_self`、`cs_eq_of_beq_true`、`cs_lt_implies_succ_le`、`cs_ne_of_lt`、`cs_add_succ_left`） | `数` 递归结构 | 判等可靠性与严格序引理 | — | 基础算术引理（语料自证） |
| `全序破交\|cs_total_refutes_crossed` | 交叉偏好/关系环 | 无法嵌入任意全序 | 本条即反例见证 | [`OrderAndCycles.lean`](../../../formal/Dao/Core/Structure/OrderAndCycles.lean) `totalRefutesCrossedRelations`（**已桥接**：[`StructureCanonBridge.lean`](../../../wen/bridges/general/StructureCanonBridge.lean)） |
| `莫氏片皆可立\|cs_mobius_each_patch_inhabited`、`平氏全截可达\|cs_flat_global_exists`、`环戾拒全局\|cs_twist_holonomy_refutes_global` | 二片局部可立但扭转和乐 | 局部皆立而全局无截面（对比平直存在全局截面） | `环戾拒全局` 即反例见证 | [`HorizonAtlas.lean`](../../../formal/Dao/Core/Structure/HorizonAtlas.lean) `twistHolonomyRefutesGlobalSection`（待桥接） |
| `无全自真谓\|cs_no_total_self_truth` | 对否定封闭之布尔对角空间 | 不存在内部全称自真谓词 | 本条即反例见证 | [`SelfReferenceBoundary.lean`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean) `noTotalSelfTruthPredicate`（待桥接） |
| 构造性鸽笼与图遍历（`cs_find_dep_true`、`cs_find_dep_false`、`cs_find_prim_or_total`、`cs_find_eq_true`、`cs_find_eq_false`、`cs_pigeonhole`、`cs_pick_dep_bound`、`cs_pick_dep_sound`、`cs_walk_bound`、`cs_walk_reaches`、`cs_total_finite_graph_has_cycle`） | 对所有 `n : 数` 的有限有向图 | 构造性有限鸽笼 → 无基必成环 | `无基成环反例` | [`SelfReferenceBoundary.lean`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean) `totalFinDefGraphHasCycle`（待桥接） |
| `无环图必留基\|cs_acyclic_finite_has_primitive` | 非空有限无环图（对所有 `n : 数`） | 必留至少一个未定义基元 | `无基成环反例` | [`SelfReferenceBoundary.lean`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean) `acyclicFinDefGraphHasPrimitive`（待桥接） |
| `无基成环反例\|cs_no_primitive_forces_cycle_witness` | 3 节点 `World→Order→Pattern→World` 全指他项 | 强制成环且存在双布尔赋值 | 本条即反例见证 | [`SelfReferenceBoundary.lean`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean) `totalFinDefGraphHasCycle`（待桥接） |
| `两中恒同\|cs_same_central_all_t`、`删后可复判\|cs_local_regen_recovery` | 两个种子被动中心读数恒同 | 无外延公理形式下，仅靠中心读数无法判定删后可复原性 | 本条即分岔见证 | [`LocalRegeneration.lean`](../../../formal/Dao/Core/Communication/LocalRegeneration.lean) `sameCentral` / `centralSplit` / `repairReadableIff`（待桥接） |
| `探针定分见证\|cs_probe_cycle_separates_witness` | 被动日志重合之双世界 | 主动探针分开底层世界 | 本条即分离见证 | [`LocalRegeneration.lean`](../../../formal/Dao/Core/Communication/LocalRegeneration.lean) `repairIffSupport`（待桥接） |

### 4.6 谱系五（生生与对齐）：原 `canon_04_alignment_shengsheng.gwen`（现已收束入 [`canon/05_alignment_canon.gwen`](../../../wen/examples/general/canon/05_alignment_canon.gwen)，原提交 `c677f36f`）

- 校验：`stratum=0` · `wall_bits=0`（纯 `理`）· `dual_edition_verified=true` · `face_hex=2932d086d731399a...` · `root_hex=6ad68144a1059d96...` · 共 13 律。

| `字`（`zh\|en`） | 所需境 | 推出之`字`/结论 | 缺前提反例见证 | 对应 `Dao` 定理与桥接状态 |
|---|---|---|---|---|
| `衡判异不等\|ca_nat_ne_of_beq_false` | `beq = false` | `¬ a = b` | — | 基础判等（语料自证） |
| `刹步保安全\|ca_brake_step_preserves_safe`、`刹限期必解\|ca_sunset_countdown`、`限期刹可解\|ca_sunset_brake_resolvable` | 带到期倒计时之刹车 | 期满必有安全解除路径 | `正槛刹不可撤` | [`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean) `recoveryExists` / `releaseTraceRequiresTick`（待桥接） |
| `衡低槛常驻\|ca_below_quorum_step`、`正槛刹不可撤\|ca_positive_quorum_irrevocable` | 正门槛、无到期约束 | 一旦启用则表决永无法撤销（含无限续启见证） | 本条即不可撤见证 | [`BrakeReview.lean`](../../../formal/Dao/Alignment/Theory/BrakeReview.lean) `belowQuorumStays` / `noQuorumAfterInvocation` / `possibleVersusInevitable`（待桥接） |
| `复解耦不锁\|ca_decoupled_stays_unlocked`、`复利锁定见证\|ca_compounding_lock_in_witness` | 局部合理动作持续吞噬反转余量 | `t=0,1` 未锁 → `t=2` 锁死（对照解耦轨永不锁） | 本条即锁定见证 | [`CompoundingLockIn.lean`](../../../formal/Dao/Alignment/Theory/CompoundingLockIn.lean) `compoundingLockInIff` / `compoundingReachesLockIn`（待桥接） |
| `渔步守账\|ca_fish_step_ledger`、`小湖晚收败绩\|ca_fishery_late_stop_fails` | 4 尾亲鱼小湖，收船损 1 尾 | 第一网后收船保留 2 尾（一对）；第二网后收船仅剩 1 尾失败 | 本条即晚收败绩 | [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) `sustainableCorridorInvariant` / `broodCollapseExact`（待桥接） |
| `生生相容展敛\|ca_persistent_compat_unfold` | `PersistentCompat` 单调算子 | 最大后不动展开充要刻画 | `盲视自损反例` | [`CompatCore.lean`](../../../formal/Dao/Alignment/Theory/CompatCore.lean) `persistentCompatOp` / `PersistentCompat`（待桥接） |
| `代际交接留余见证\|ca_generational_handoff_margin` | 交接传递状态 + 剩余余量 | 留余则后继可复；丢余则断裂 | 本条含丢余反例 | [`Handoff.lean`](../../../formal/Dao/Core/Kernel/Handoff.lean) `handoffIff`（待桥接） |
| `盲视自损反例\|ca_blind_success_consumes_base` | 第一季日志同为 `(10, 0)` | 一轨补足底基，一轨掏空；无误报监控对之致盲 | 本条即自损反例见证 | [`MultiSeasonRegen.lean`](../../../formal/Dao/Alignment/Theory/MultiSeasonRegen.lean) `singleSeasonLogSplitsMultiSeasonFate`（**已桥接**：[`AlignmentCanonBridge.lean`](../../../wen/bridges/general/AlignmentCanonBridge.lean)） |

### 4.7 既有 Wave 1–4 语料与 Wave 6 时的 **49 座**（16 个桥文件）零公理 `GeneralGuard` 跨核桥

全部 7 篇既有语料、Phase-5A 五卷正典（`wen/examples/general/canon/`）、Phase-5B **30 座**五卷正典桥、Wave 6 P1 声明式合成的 **4 座**新桥，以及 `FiniteLogReadableBridge.lean` 新增的 **3 座**双向 `FiniteLog` 桥，共计 **49 座** `#[]` 零公理桥（分布于 **16** 个桥文件），权威明细见 [`STRUCTURES-AND-DYNAMICS-MAP.zh.md`](STRUCTURES-AND-DYNAMICS-MAP.zh.md) §2.6–§2.8 与 [`general_bridges_ledger.json`](../../../wen/bridges/general/general_bridges_ledger.json)（[`GeneralCorpus.lean`](../../../wen/bridges/general/export/GeneralCorpus.lean)，`18/18` `.gwen` 全量导出，30 单元 / 420 律 / 420 导出锥）。以下列除 Phase-5B（30 座）外的 **19 座**具名桥 ID 与靶标（Phase-5B 30 座分布在 `Canon{Kernel,Dissipation,Structure,Communication,Alignment}Bridge.lean`，详见 [`WEN-CANON-ATLAS.zh.md`](WEN-CANON-ATLAS.zh.md)）：

| # | 桥 ID | `wen`（`zh\|en` · 所在语料） | `Dao` 靶标定理 | 方向 | 桥文件 |
|---|---|---|---|---|---|
| 1 | `equiv_preserves_safety` | `等变保活\|equiv_preserves_safety` · [`group_dynamics_bridge.gwen`](../../../wen/examples/general/group_dynamics_bridge.gwen) | `Dao.Core.Structure.TransformDynamicsBridge.viabilityKernelInvariant` | `wen_from_dao` | [`TransformInfoBridge.lean`](../../../wen/bridges/general/TransformInfoBridge.lean) |
| 2 | `imax_succ_right` | `限阶升右律\|imax_succ_right` · [`xing_dependent_and_noether_laws.gwen`](../../../wen/examples/general/xing_dependent_and_noether_laws.gwen) | `Dao.Core.WenSemantics.XingDependentMeta.imaxSuccRight` | `both` | [`XingLevelBridge.lean`](../../../wen/bridges/general/XingLevelBridge.lean) |
| 3 | `imax_zero_right` | `限阶零右律\|imax_zero_right` · [`xing_dependent_and_noether_laws.gwen`](../../../wen/examples/general/xing_dependent_and_noether_laws.gwen) | `Dao.Core.WenSemantics.XingDependentMeta.imaxZeroRight` | `both` | [`XingLevelBridge.lean`](../../../wen/bridges/general/XingLevelBridge.lean) |
| 4 | `inst_level_eval` | `阶代换保值律\|inst_level_eval` · [`xing_dependent_and_noether_laws.gwen`](../../../wen/examples/general/xing_dependent_and_noether_laws.gwen) | `Dao.Core.WenSemantics.XingDependentMeta.instLevelEval` | `both` | [`XingLevelBridge.lean`](../../../wen/bridges/general/XingLevelBridge.lean) |
| 5 | `inst_level_id` | `阶代换恒等律\|inst_level_id` · [`xing_dependent_and_noether_laws.gwen`](../../../wen/examples/general/xing_dependent_and_noether_laws.gwen) | `Dao.Core.WenSemantics.XingDependentMeta.instLevelId` | `both` | [`XingLevelBridge.lean`](../../../wen/bridges/general/XingLevelBridge.lean) |
| 6 | `monoid_orbit_refl` | `幺轨自反\|monoid_orbit_refl` · [`open_carrier_and_monoid.gwen`](../../../wen/examples/general/open_carrier_and_monoid.gwen) | `Dao.Core.Structure.UnifiedDynamicsBus.monoidReachRefl` | `both` | [`OpenCarrierMonoidBridge.lean`](../../../wen/bridges/general/OpenCarrierMonoidBridge.lean) |
| 7 | `monoid_orbit_trans` | `幺轨传递\|monoid_orbit_trans` · [`open_carrier_and_monoid.gwen`](../../../wen/examples/general/open_carrier_and_monoid.gwen) | `Dao.Core.Structure.UnifiedDynamicsBus.monoidReachTrans` | `both` | [`OpenCarrierMonoidBridge.lean`](../../../wen/bridges/general/OpenCarrierMonoidBridge.lean) |
| 8 | `iws_band_above_monotone` | `阈上顺律\|iws_band_above_monotone` · [`ideal_wen_scale_drift.gwen`](../../../wen/examples/general/ideal_wen_scale_drift.gwen) | `Dao.Core.WenSemantics.GradableScaleDrift.bandAboveMonotoneCoherent` | `wen_from_dao` | [`ScaleDriftBridge.lean`](../../../wen/bridges/general/ScaleDriftBridge.lean) |
| 9 | `iws_band_below_antitone` | `阈下逆律\|iws_band_below_antitone` · [`ideal_wen_scale_drift.gwen`](../../../wen/examples/general/ideal_wen_scale_drift.gwen) | `Dao.Core.WenSemantics.GradableScaleDrift.bandBelowAntitone` | `wen_from_dao` | [`ScaleDriftBridge.lean`](../../../wen/bridges/general/ScaleDriftBridge.lean) |
| 10 | `canon_k_agreeRefutesClosedCert` *(原 `ck_agree_refutes_closed_cert` 已并入)* | `同察拒闭证\|canon_k_agreeRefutesClosedCert` · [`canon/01_kernel_canon.gwen`](../../../wen/examples/general/canon/01_kernel_canon.gwen) | `Dao.Core.Kernel.Observation.agreeRefutesClosedCert` | `both` *(取代原单向 `KernelCanonBridge.lean`)* | [`CanonKernelBridge.lean`](../../../wen/bridges/general/CanonKernelBridge.lean) |
| 11 | `canon_k_gfpFixed` *(原 `ck_gfp_unfold_fold` 已并入)* | `最大定点不动\|canon_k_gfpFixed` · [`canon/01_kernel_canon.gwen`](../../../wen/examples/general/canon/01_kernel_canon.gwen) | `Dao.Core.Kernel.Fixpoint.gfpFixed` | `both` *(取代原单向 `KernelCanonBridge.lean`)* | [`CanonKernelBridge.lean`](../../../wen/bridges/general/CanonKernelBridge.lean) |
| 12 | `ca_blind_success_consumes_base` | `盲视自损反例\|ca_blind_success_consumes_base` · [`canon/05_alignment_canon.gwen`](../../../wen/examples/general/canon/05_alignment_canon.gwen) | `Dao.Alignment.Theory.MultiSeasonRegen.singleSeasonLogSplitsMultiSeasonFate` | `wen_from_dao` | [`AlignmentCanonBridge.lean`](../../../wen/bridges/general/AlignmentCanonBridge.lean) |
| 13 | `cd_nat_right_cancellative` | `自然尺度右消\|cd_nat_right_cancellative` · [`canon/02_dissipation_canon.gwen`](../../../wen/examples/general/canon/02_dissipation_canon.gwen)（P1 合成） | `Dao.Core.Dissipation.OrderedScale.natOrderedScaleRightCancellative` | `both` | [`DissipationRightCancBridge.lean`](../../../wen/bridges/general/DissipationRightCancBridge.lean) |
| 14 | `cd_nat_interchange` | `自然尺度互换\|cd_nat_interchange` · [`canon/02_dissipation_canon.gwen`](../../../wen/examples/general/canon/02_dissipation_canon.gwen)（P1 合成） | `Dao.Core.Dissipation.OrderedScale.natOrderedScaleInterchange` | `both` | [`DissipationInterchangeBridge.lean`](../../../wen/bridges/general/DissipationInterchangeBridge.lean) |
| 15 | `ck_lawvere_gap_unsaid` | `隙不可言\|canon_k_gapUnsaid` · [`canon/01_kernel_canon.gwen`](../../../wen/examples/general/canon/01_kernel_canon.gwen)（P1 合成） | `Dao.Core.Kernel.Openness.gapUnsaid` | `both` | [`OpennessCanonBridge.lean`](../../../wen/bridges/general/OpennessCanonBridge.lean) |
| 16 | `cs_total_refutes_crossed` | `全序斥交叉\|canon_s_total_refutes_crossed_relations` · [`canon/03_structure_canon.gwen`](../../../wen/examples/general/canon/03_structure_canon.gwen)（P1 合成） | `Dao.Core.Structure.OrderAndCycles.totalRefutesCrossedRelations` | `both` | [`StructureCanonBridge.lean`](../../../wen/bridges/general/StructureCanonBridge.lean) |
| 17 | `flr_soundAlarmPassesMate` | `无误纵同首\|soundAlarmPassesMate` · [`finite_log_readable.gwen`](../../../wen/examples/general/finite_log_readable.gwen) | `Dao.Core.Kernel.FiniteLog.soundAlarmPassesMate` | `both` | [`FiniteLogReadableBridge.lean`](../../../wen/bridges/general/FiniteLogReadableBridge.lean) |
| 18 | `flr_splitPassesBad` | `分裂纵险轨\|splitPassesBad` · [`finite_log_readable.gwen`](../../../wen/examples/general/finite_log_readable.gwen) | `Dao.Core.Kernel.FiniteLog.splitPassesBad` | `both` | [`FiniteLogReadableBridge.lean`](../../../wen/bridges/general/FiniteLogReadableBridge.lean) |
| 19 | `flr_splitRefutesExactCert` | `分裂拒精确证\|splitRefutesExactCert` · [`finite_log_readable.gwen`](../../../wen/examples/general/finite_log_readable.gwen) | `Dao.Core.Kernel.FiniteLog.splitRefutesExactCert` | `both` | [`FiniteLogReadableBridge.lean`](../../../wen/bridges/general/FiniteLogReadableBridge.lean) |

### 4.8 Wave 6 三项加固（P1 声明式桥综合 · P1.5 跨内核对齐与第四内核收据 · P2 非可信神谕认证）

1. **P1 · 声明式桥综合器（[`synth_bridge.py`](../../../wen/bridges/general/synth_bridge.py)）**：
   - 以 **116** 行声明式 JSON 规范（[`specs/README.md`](../../../wen/bridges/general/specs/README.md)：[`cd_nat_right_cancellative.json`](../../../wen/bridges/general/specs/cd_nat_right_cancellative.json) 21 行、[`cd_nat_interchange.json`](../../../wen/bridges/general/specs/cd_nat_interchange.json) 21 行、[`ck_lawvere_gap_unsaid.json`](../../../wen/bridges/general/specs/ck_lawvere_gap_unsaid.json) 37 行、[`cs_total_refutes_crossed.json`](../../../wen/bridges/general/specs/cs_total_refutes_crossed.json) 37 行）确定性生成 **952** 行严格 `#[]` Lean 桥代码（约 8.2×；`4f0b1a2749` 消除 `natZeroAdd` 重复并将 `sigma_c` 规范为纯 camelCase `sigmaLowerC`），当时使 [`general_bridges_ledger.json`](../../../wen/bridges/general/general_bridges_ledger.json) 增至 **46 座 / 15 文件**（后经 [`FiniteLogReadableBridge.lean`](../../../wen/bridges/general/FiniteLogReadableBridge.lean) 增至当前 **49 座 / 16 文件**）。
   - [`test_synth_bridge.py`](../../../wen/bridges/general/test_synth_bridge.py) 验证字节级可复现（`--all --check`）、`-DwarningAsError=true`、`GeneralGuard.run` 与 **3 例对抗性作弊规范被 `GeneralGuard` 拒绝**（并非语法报错）。
2. **P1.5 · Lean↔Rust 共享向量对齐与 `nanoda_bin` 第四内核收据**：
   - [`check_xing_lean_rust_parity.py`](../../../wen/scripts/check_xing_lean_rust_parity.py) 在 **36** 条中性 AST 共享向量（[`xing_shared_vectors.rs`](../../../wen/crates/daoli-wen-referee/examples/xing_shared_vectors.rs) → [`xing_parity_runner.lean`](../../../wen/bridges/general/parity/xing_parity_runner.lean)）上对比 Rust `daoli-wen-li`（`WenLiLaw`）、Rust `daoli-kernel-v2` 裁判与 Lean `#[]` `XingUnifiedMeta`（`uInferFuel`/`uConvFuel`/`uWhnfFuel`），实测 **`mismatches=0`**（`pure_li_referee_agreed=22`、`non_li_referee_refused=3`、`rejected_in_both=11`）。这 36 条不含函数 η、带参数或指标的族、依赖字段或宇宙上界的用例，归纳声明只有一条（两边都拒收），所以不说明两边在这些地方一致。
   - [`nanoda_fourth_kernel_receipt.json`](../../../wen/bridges/general/nanoda_fourth_kernel_receipt.json) 记录独立第四内核 `nanoda_bin 0.4.33` 对 `lean4export 3.1.0`（Lean `4.30.0-rc2`）导出的 <!-- auto:fourth_receipt_decls -->16,991<!-- /auto:fourth_receipt_decls --> 条声明（<!-- auto:fourth_receipt_targets -->4<!-- /auto:fourth_receipt_targets --> 个目标，各自的数目见收据；其中 <!-- auto:fourth_receipt_current -->4<!-- /auto:fourth_receipt_current --> 个的源文件仍是核验时的那一份）完成类型检查，`permitted_axioms=[]`、`axioms_observed=[]`、`returncode=0`；**诚实范围说明**：该收据仅核验**证明对象类型检查可靠性与零公理闭包**，不取代散文—陈述保真审查或跨语言 AST 等价检查。
3. **P2 · 非可信神谕 + `daoli-smt` 纯「理」认证器**：
   - [`oracle.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/oracle.rs)（`#![no_std]` + `alloc`、`#![forbid(unsafe_code)]`、零浮点；仅在 [`mod.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/mod.rs) 增补导出）定义无 `Proved` 分支的 `CounterexampleOracle`、`certify_oracle_candidate`、`FiniteExhaustiveOracle` 与 `JsonCandidateOracle`；[`daoli-wen-skin/Cargo.toml`](../../../wen/crates/daoli-wen-skin/Cargo.toml) **仅在 `[dev-dependencies]` 引入 `daoli-smt` / `daoli-core`**，`[dependencies]` 保持 100% 不变。
   - [`wen_oracle_certify.rs`](../../../wen/crates/daoli-wen-skin/examples/wen_oracle_certify.rs) 将 `daoli-smt`（`QF_LRA` + `CDCL(T)`）作为非可信搜索器接入，独立用精确有理数核验后发射非空洞纯 `理` `.gwen` 见证（基于真实 `DwDigits`/`位加`/`度判` 坐标或有限关系表，零哑 `true ≠ false` 占位符）。[`tests/oracle_certify.rs`](../../../wen/crates/daoli-wen-skin/tests/oracle_certify.rs) 覆盖 `LyingOracle` 在全部 5 族上被拒为 `CandidateRejected`、以及 `Exhausted`/`BudgetExceeded` 严格映射为 `WeiUnresolved`（`未`）。
4. **P3 明确延后**：由 Lean 直接发射经验证 WASM 以整体替换 `daoli-wen-li`（从而移除 `rustc`/LLVM 可信计算基）仍**显式延后**，本轮不宣称已闭合 Rust/LLVM TCB。

其余 3 篇既有 Wave 1–4 纯 `理` 语料（已导出至 `GeneralCorpus.lean`，尚未写入 `general_bridges_ledger.json`，待按需架桥）：[`transform_information_laws.gwen`](../../../wen/examples/general/transform_information_laws.gwen)、[`stratified_meta_level1.gwen`](../../../wen/examples/general/stratified_meta_level1.gwen)、[`stratified_l0_binders_meta.gwen`](../../../wen/examples/general/stratified_l0_binders_meta.gwen)。[`finite_log_readable.gwen`](../../../wen/examples/general/finite_log_readable.gwen) 现已全量导出并经 [`FiniteLogReadableBridge.lean`](../../../wen/bridges/general/FiniteLogReadableBridge.lean) 完成 3 座双向 `#[]` 零公理桥接。

---

## 5. 诚实边界、排除项与仍未闭合的外部欠账

### 5.1 显式排除的语用范围（`ExcludedPragmaticScope`）

在 `GrammarDynamicsMap.lean`（`isInGrammarDynamicsScope _ = false`）与 `grammar_runtime.rs`（`EXCLUDED_PRAGMATIC_SCOPES`）中，以下三类现象被**显式标为本阶段不纳入**：

| 排除类别 | 中文 | 排除理由（不暗中假装支持） |
|---|---|---|
| `irony` | 反讽 | 依赖言者—听者间的共享反差与语用违背，不在确定性字面组合语义之内 |
| `metaphor` | 隐喻 | 跨域类比必须显式给出经核验的态射/细化（`ScaleHom` / `EquivHom`），严禁靠暗中字形重载蒙混 |
| `prosody` | 韵律 | 规范化文本词流不含音高、停顿与节奏（分组由显式括号、`定读` 与句读承担） |

### 5.2 永久数学边界与可计算性限制（不可靠加工程消除）

1. **一般无界等价与无界反例搜索不可判定**：Phase-A 的 `GradableDriftTracker`（[`grammar_runtime.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/grammar_runtime.rs)）与 Wave 4 [`counterexample.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/counterexample.rs) 均只覆盖有界载体/给定观测轨；任意无穷域或高阶谓词的自动语义等价判定与自动反例综合在一般意义下不可判定，搜不到只能记为 `未`（`unmapped_yet`）。
2. **分层自指边界**（[`SelfReferenceBoundary.lean`](../../../formal/Dao/Core/Structure/SelfReferenceBoundary.lean)）：有限非空无环定义图必留基元，否则必成环（`acyclicFinDefGraphHasPrimitive` / `totalFinDefGraphHasCycle`）；对否定封闭的代码空间不存在内部全称自真谓词（`noTotalSelfTruthPredicate`）。
3. **双不推边界**（[`Boundaries.lean`](../../../formal/Dao/Core/Kernel/Boundaries.lean)）与**开放对角边界**（[`Openness.lean`](../../../formal/Dao/Core/Kernel/Openness.lean)）：`验 ⊭`（前缀分裂漏坏轨）、`独 ⊭`（动力学推不出价值取舍）、`gapUnsaid` / `Unfolds.neverReturns`。
4. **TCB 与连续无穷维边界**：Wave 6 P1.5 已补齐 36 例中性 AST 跨核对齐与 `nanoda_bin 0.4.33` 第四内核证明对象收据。这些是有限用例对照与对 Lean 证明的复核：`XingUnifiedMeta` 与 `daoli-wen-li` 的 Rust 源码之间没有精化证明，模型也不含函数 η、归纳族的参数与指标。**P3（由 Lean 发射经验证 WASM 以替换 `daoli-wen-li`、移除 `rustc`/LLVM 可信计算基）仍显式延后**；一般无界等价判定、无穷维非线性 PDE / Sobolev 弱解亦仍未闭合。

### 5.3 存量历史重名与外部对齐实证欠账

- **3 处历史 Wave 1–4 英文重名已清零（`0` 跨文件碰撞）**：原 `ActionAxioms`、`SameOrbit`（于 `group_dynamics_bridge.gwen` 改名为 `GroupActionAxioms`、`GroupSameOrbit`，保留 `open_carrier_and_monoid.gwen` 不变以兼容 `OpenCarrierMonoidBridge.lean`）及 `nat_ne_of_beq_false`（于 `transform_information_laws.gwen` 改名为 `ti_nat_ne_of_beq_false`）均已消除；全部 **18** 篇 `.gwen` 文件（`337` 条 `律曰`、`1,110` 个唯一英文标识）跨文件碰撞数为 **`0`**。
- **外部对齐与真人实证欠账（权威状态以 [`docs/LOOP.md`](../../LOOP.md) 为准）**：
  - **`L5`（`partial`）**：`TR2` I 与 `AD1` II-A 已闭环；外部真实 OSS II-B 仍敞开（`v2` 已隔离，`v3` `NO_W1_SPLIT_OBSERVED`，`v4` Gate 0 触发 `SUPPLY_LIMITED` `5 < 16` 条 green-CI 配对；最新进度见 [`docs/LOOP.md`](../../LOOP.md)）。
  - **`L10`（`open`）**：`MIR-RRI-1` 与 `MIR-RRI-2`（`BenFPR 0.3600`）已证伪 `Arm3_LiveMirror`；[`MIR-RRI-3`](../../../empirical/mirror/real-repo-incidents-v3/RESULTS.md)（与前两批不重叠的 `50` 例）的主臂 `Arm4_LiveMirror_SecondChecker_Nanoda` 判为 `DEFEATED`，良性误报 `6/25`；`MIR-HW-P1` 真人记录为 `0`，真人支线不做，改用不测人类理解的[机检遥测](../../../empirical/mirror/machine-check-log-v1/RESULTS.md)。
  - **`L11`（`open`）**：受控/NOAA 为 `Mixed`、`Q6` 为 `DEFEATED`；外部三家模型的 `Q10` / `Q13`–`Q15` 运行[已完成](../../../empirical/agents/l11-external-llm-v1/RESULTS.md)，结果混合（`B1` 仅在 `1/3` 模型上显著，`B3` 为 `NULL`，`Q14` 的 `K1` 在完整观测的轨道上全部判负）；人类机构支线不做。
- **Wave 6 合入记录**：在 `main`（`b323aeeb29`）之上按序合入 P1（[`synth_bridge.py`](../../../wen/bridges/general/synth_bridge.py) 4 份规范 → 4 座 `#[]` 新桥，总账 [`general_bridges_ledger.json`](../../../wen/bridges/general/general_bridges_ledger.json) 增至 **46 座 / 15 文件**）、P1.5（[`check_xing_lean_rust_parity.py`](../../../wen/scripts/check_xing_lean_rust_parity.py) 36 例共享向量 `mismatches=0` + [`nanoda_fourth_kernel_receipt.json`](../../../wen/bridges/general/nanoda_fourth_kernel_receipt.json) 15,663 声明 `perm=[]`）与 P2（[`oracle.rs`](../../../wen/crates/daoli-wen-skin/src/classical/general/oracle.rs) + [`wen_oracle_certify.rs`](../../../wen/crates/daoli-wen-skin/examples/wen_oracle_certify.rs) `daoli-smt` dev-dep 非可信神谕认证器）；P3（Lean 发射 WASM 去 `rustc`/LLVM）显式延后，`L5`/`L10`/`L11` 外部实证欠账仍如实敞开（权威状态见 [`docs/LOOP.md`](../../LOOP.md)）。
