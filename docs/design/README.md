# 架构与演化设计档案 · Design & Architecture Dossiers

> **现行导航**：日常全景请从[**全景八行地图 (`docs/README.md`)**](../README.md)、[**对齐闭环总账 (`docs/LOOP.md`)**](../LOOP.md) 与[**形式主干总图 (`formal/README.md`)**](../../formal/README.md)出发；历史组件与红牌禁区见 [`history/README.md`](../../history/README.md)。  
> **已冻结 `2026-12-12–16` 探索档案**：原 `direction-review/` 已整库冻结至 [**`history/explorations/direction-review-20261216/README.md`**](../../history/explorations/direction-review-20261216/README.md)（只读；本目录仅留墓碑 [`direction-review/README.md`](direction-review/README.md)）。

---

## (A) 现役规格与在用设计 · Active Specs

### (A1) 现役核心架构与工具规格 · Core Architecture & Tooling Specs

| 目录 / 文档 | 入口文档 | 职责与现役锚点 |
| :--- | :--- | :--- |
| **`shengsheng-boundary/`** | [`README.zh.md`](shengsheng-boundary/README.zh.md) · [`CORE-ARCHITECTURE.zh.md`](shengsheng-boundary/CORE-ARCHITECTURE.zh.md) · [`UNIFICATION-ARCHITECTURE.zh.md`](shengsheng-boundary/UNIFICATION-ARCHITECTURE.zh.md) · [`WEN-BRIDGE-MAP.zh.md`](shengsheng-boundary/WEN-BRIDGE-MAP.zh.md) · [`COLLAB-LIGHTHOUSE.zh.md`](shengsheng-boundary/COLLAB-LIGHTHOUSE.zh.md) · [`OPEN-BOUNDARY-DISCOVERY.zh.md`](shengsheng-boundary/OPEN-BOUNDARY-DISCOVERY.zh.md) · [`EXECUTED-UNDO-VERIFICATION.zh.md`](shengsheng-boundary/EXECUTED-UNDO-VERIFICATION.zh.md) · [`MIRROR-OPERATOR-GUIDE.zh.md`](shengsheng-boundary/MIRROR-OPERATOR-GUIDE.zh.md) | **生生不息之界（v2.0 核心架构、统一核与解耦门控）**：对应零公理形式化 [`CompatCore.lean`](../../formal/Dao/Alignment/Theory/CompatCore.lean) · [`VortexAndRepair.lean`](../../formal/Dao/Alignment/Theory/VortexAndRepair.lean) · [`CompatBoundary.lean`](../../formal/Dao/Alignment/Theory/CompatBoundary.lean) · [`OpenBoundaryDiscovery.lean`](../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean)，及解耦工具 [`action_boundary_gate.py`](../../mirror/action_boundary_gate.py) · [`reversible_undo_verifier.py`](../../mirror/reversible_undo_verifier.py) · [`collab_lighthouse.py`](../../mirror/collab_lighthouse.py)（冻结 `boundary_gate.py` 对自由文本仍为 `DEFEATED`） |
| **`MIRROR-SCOPE-AND-CLOSURE.zh.md`** | [`MIRROR-SCOPE-AND-CLOSURE.zh.md`](MIRROR-SCOPE-AND-CLOSURE.zh.md) | **敞镜（`mirror/`）永久定位收口规格与 `L10` 结案口径**：将 `mirror/` 永久收窄为五大确定性结构化审计器与执行护栏（动作守界、摘要与引用、执行撤销、双投影审计、`P25/P26` 结构化多源聚合与省略披露 [`attention_aggregation.py`](../../mirror/attention_aggregation.py)），正式撤回自由散文 Track 2B 语义门控（`WITHDRAW / OUT_OF_SCOPE`），对齐 [`docs/LOOP.md`](../LOOP.md) Row `L10` 与 [`mirror/README.md`](../../mirror/README.md)（15 MCP tools） |
| **`GENESIS-FOUNDATION.zh.md`** | [`GENESIS-FOUNDATION.zh.md`](GENESIS-FOUNDATION.zh.md) | **透明从零 Genesis 地基总账（防 `DE-32` 失忆 / `DE-09` 怀旧）**：收编 6 块历史基石与隔离栅栏，对应零公理 [`CompressionSpillover.lean`](../../formal/Dao/Alignment/Theory/CompressionSpillover.lean) · [`CompositionalBottleneck.lean`](../../formal/Dao/Alignment/Theory/CompositionalBottleneck.lean) · [`GenesisSeamBridge.lean`](../../formal/Dao/Alignment/Theory/GenesisSeamBridge.lean) 及预注册实证 [`genesis-seam-a-v1`](../../empirical/synthetic/genesis-seam-a-v1/RESULTS.md)（`MIXED: 3 PASS / 2 DEFEATED`；Opus/Astra 审阅勘误见 [`ERRATUM.md`](../../empirical/synthetic/genesis-seam-a-v1/ERRATUM.md)；`LOOP.md` `L11` 停机线生效，`Q14` 正半边仍 `open`） |
| **`PROJECTION-LOSS-AUDIT.zh.md`** | [`PROJECTION-LOSS-AUDIT.zh.md`](PROJECTION-LOSS-AUDIT.zh.md) | **同一形式来源的双投影表达损失审计（`T1-20` / `PRC3`）**：纯 `Init` `#[]` `extension` [`ProjectionAudit.lean`](../../formal/Dao/Core/Communication/ProjectionAudit.lean)（修复 [`online_monitor.py`](../../wen/bridge/online_monitor.py#L60) 悬空锚点）、纯标准库审计器 [`projection_audit.py`](../../mirror/projection_audit.py)（直读 `daoli-wen-dong` JSON，`Unread→WEI`，`CALLER_DECLARED`，非自由散文 `DE-34`）与 `author-built` 受控夹具 [`projection-loss-audit-v1`](../../empirical/mirror/projection-loss-audit-v1/RESULTS.md)（`N=27`，`PASS`；`B`/`C06`/`D` 记 `N/A`） |
| **`LIVING-INQUIRY-WHOLE-PICTURE.zh.md`** | [`LIVING-INQUIRY-WHOLE-PICTURE.zh.md`](LIVING-INQUIRY-WHOLE-PICTURE.zh.md) | **活探究完整图景（六环回收与真断口总账）**：以非目的论 `"behave as if"` 工作框架串联 2022–2026 六环（严分 `[REN 原话]`/`[REN 原意·转述]`/`[REN 确认]`/`[AI 阐发]`）、三线加过渡期谱系与 SHA 纠偏（`b13d8d6a67` vs `b086b024d2`+`3266dcb0d6`）、反借用声望脚注及内外严分的 Path-A 判定 |
| **`LAWS-OF-LIFE.zh.md`** | [`LAWS-OF-LIFE.zh.md`](LAWS-OF-LIFE.zh.md) | **对一切生命都成立的理（草稿）**：三条根、相遇时的「来得及」、活着就会改变自己靠着的地方，写明前提、到哪里为止、怎样认；不新增 `.lean` |
| **`CLOCK-FAIRNESS-AND-SUNSET.zh.md`** | [`CLOCK-FAIRNESS-AND-SUNSET.zh.md`](CLOCK-FAIRNESS-AND-SUNSET.zh.md) | **外部时钟公平性与日落必然释放**：三计数器解耦与 `#[]` 零公理 `fairClockSunsetInevitable` / `boundedFairSunsetDeadline`（[`GovFairness.lean`](../../formal/Dao/Alignment/Governance/GovFairness.lean)） |
| **`VoluntaryRelease.lean` · `CCH-V1`** | [`VoluntaryRelease.lean`](../../formal/Dao/Alignment/Theory/VoluntaryRelease.lean) · [`CCH-V1 RESULTS.md`](../../empirical/external/crossed-context-harmony-v1/RESULTS.md) | **三时钟主动松开相界与跨处境和/同实证边界**：`#[]` 零公理 `extension`（`causalVoluntaryReleaseIff`；含 `.shifted` 自 `t=0` 与预设 `prematureDrain` 前提边界，不作超出前提的推论）；[`CCH-V1`](../../empirical/external/crossed-context-harmony-v1/RESULTS.md) 单次预注册总评 **`MIXED`**（`H1 DEFEATED`、`H2a FAIL`；仅内生描述性校验 `H2b` 通过，`B_invvar`/`B_eq` 复现常规分散收益） |
| **`l4-lock-a-decoupling.zh.md`** | [`l4-lock-a-decoupling.zh.md`](l4-lock-a-decoupling.zh.md) | **`L4` Lock A 解耦规格**：独立 `#![no_std]` WASM32 微核 [`daoli-verdict-wasm`](../../wen/crates/daoli-verdict-wasm/src/lib.rs) 与 [`AuditGuard.lean`](../../formal/Dao/Alignment/Runtime/AuditGuard.lean) 对齐 |
| **`l4-verified-wasm-refinement.zh.md`** | [`l4-verified-wasm-refinement.zh.md`](l4-verified-wasm-refinement.zh.md) | **`L4` 认证 WASM32 与提取精化闭环**：Lean `#[]` WASM32 发射器（[`WasmCodec.lean`](../../formal/Dao/Alignment/Runtime/WasmCodec.lean) · [`VerdictWasmModule.lean`](../../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)）与 [`ExtractorRefinement.lean`](../../formal/Dao/Alignment/Runtime/ExtractorRefinement.lean) |
| **`thermometer/`** | [`CHECKER-FEASIBILITY.md`](thermometer/CHECKER-FEASIBILITY.md) | **`L10` 第二独立 Lean 核（`nanoda_bin` + `lean4export`）与操作温度计**：[`mirror/second_checker.py`](../../mirror/second_checker.py) 接入与 `MIR-RRI-2` 分析 |
| **`nature-of-wen/`** | [`README.zh.md`](nature-of-wen/README.zh.md) · [`34-scheme-b-plus-convergence.zh.md`](nature-of-wen/34-scheme-b-plus-convergence.zh.md) · [`30-wen4-vs-v5-disposition.zh.md`](nature-of-wen/30-wen4-vs-v5-disposition.zh.md) · [`prw_phi_intake/README.zh.md`](nature-of-wen/prw_phi_intake/README.zh.md) | **「文」的本质、原生 V5 收敛与 `PRW-Φ` 伴随裁决套件**：[`PhiExport.lean`](../../formal/Dao/Tools/PhiExport.lean)、[`mirror/lean_obligations.py`](../../mirror/lean_obligations.py) 与 `(C)` 处置矩阵 |
| **`wen-compression-tree/`** | [`BLUEPRINT.zh.md`](wen-compression-tree/BLUEPRINT.zh.md) | **极小种子 → 生长压缩树蓝图**：表示无关 Core Compression DAG 与 [`compression_tree_v1.json`](../../wen/spec/compression_tree_v1.json) |
| **懂与说引擎（Wave 7）** | [`wen-unification/DONG-AND-SHUO-ENGINE.zh.md`](wen-unification/DONG-AND-SHUO-ENGINE.zh.md) | 现役 Wave 7 引擎：[`BeliefFilter.lean`](../../formal/Dao/Core/Kernel/BeliefFilter.lean) `#[]` · `ablate`/`probe_split` · `wen_dong_shuo` CLI |
| **`shared-vs-common-decision/`** | [`README.md`](shared-vs-common-decision/README.md) | **共享与共同判定规格**：多主体共同决策与可分辨边界规格 |
| **代价下的生成性对齐（统一总汇）** | [有限预算、零错误信道支配、多层次选择与 Bonfire 架构桥](GENERATIVE-ALIGNMENT-UNIFIED.zh.md) | 汇总零公理模块 [`CostlyGenerativity.lean`](../../formal/Dao/Alignment/Theory/CostlyGenerativity.lean)（预算可加界、受限环境失效、Witsenhausen 混淆图零错误支配与三态穷尽、持续维护费线性上限）、[`reason-genesis-v1`](../../empirical/agents/reason-genesis-v1/RESULTS.md) 诚实判负与失败边界、[`THEWAY.md`](../../THEWAY.md) `独 ⊭` 分界及 Bonfire SDK/Manifold 架构映射 |
| **`number-from-li/`** | [`number-from-li/README.zh.md`](number-from-li/README.zh.md) | **数之所由生（Phase 1–3 与跨线对称复合对照）**：第一阶 [`NumberGenesis.lean`](../../formal/Dao/Core/Number/NumberGenesis.lean)、[`ScaleObstructions.lean`](../../formal/Dao/Core/Number/ScaleObstructions.lean)、[`UnitFormation.lean`](../../formal/Dao/Alignment/Theory/UnitFormation.lean)；第二阶五模块（`ZeroBoundary`–`CounterMachine`）；第三阶从理生复数 [`ComplexAlgebra.lean`](../../formal/Dao/Core/Number/ComplexAlgebra.lean)、[`ComplexGenesis.lean`](../../formal/Dao/Core/Number/ComplexGenesis.lean) 及对齐相位/手性失明桥 [`PhaseAlignmentWalls.lean`](../../formal/Dao/Alignment/Theory/PhaseAlignmentWalls.lean)；[跨线对称复合对照与对齐三分叉](number-from-li/README.zh.md#unification-round)（[`SymmetryComposition.lean`](../../formal/Dao/Core/Structure/SymmetryComposition.lean) · [`MultiBodyChirality.lean`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean) · [`RelativeAlignmentArchitecture.lean`](../../formal/Dao/Alignment/Theory/RelativeAlignmentArchitecture.lean)） |
| **`q14-q15-genesis-and-followability.zh.md`** | [`q14-q15-genesis-and-followability.zh.md`](q14-q15-genesis-and-followability.zh.md) | **Direction B `Q14`/`Q15` 形式化、受控压力测试与 `v2` 零泄漏孪生套件**：[`DistinctionGenesis.lean`](../../formal/Dao/Alignment/Theory/DistinctionGenesis.lean)、[`OnlineDistinctionGenesis.lean`](../../formal/Dao/Alignment/Theory/OnlineDistinctionGenesis.lean)、[`GenerationalHandoff.lean`](../../formal/Dao/Alignment/Theory/GenerationalHandoff.lean)、[`q14-q15-genesis-followability-v1`](../../empirical/agents/q14-q15-genesis-followability-v1/RESULTS.md)（author-built PARTIAL，见 [ERRATUM.md](../../empirical/agents/q14-q15-genesis-followability-v1/ERRATUM.md)） 与 [`q14-genesis-v2`](../../empirical/agents/q14-genesis-v2/README.md)（Gate 0 冻结；[三家外部模型实跑](../../empirical/agents/l11-external-llm-v1/RESULTS.md)已完成，`K1` 在完整观测的轨道上全部判负） |
| **接手 `01a296fd` 的收口与实证** | [合取超图再生与模型外共识探针](OPEN-INQUIRY-AND-HYPERGRAPH.zh.md) | 2026-12-21 · 零公理 `HypergraphRegen.lean` 与 `MisspecifiedInquiry.lean` · 两项预注册 `$0` GPU 外部实证 [`dep-cut-resilience-v1`](../../empirical/external/dep-cut-resilience-v1/RESULTS.md) 与 [`consensus-probe-audit-v1`](../../empirical/external/consensus-probe-audit-v1/RESULTS.md)（均如实 **`DEFEATED`**，触发 Wave 1 止损） |
| **动力学图集速查** | [`DYNAMICS-ATLAS-QUICKREF.zh.md`](DYNAMICS-ATLAS-QUICKREF.zh.md) | 八族 272 条动力学归档速查、四级出口与 `drops`、`JOINS` 不完备披露，及 `LinearBlankets`/3 态残差结构反例（纯检索索引，不要求在 `main` 逐族重建） |
| **`chinese-compound-dynamics/`** | [`COMPOUND-DYNAMICS-SYSTEM.zh.md`](chinese-compound-dynamics/COMPOUND-DYNAMICS-SYSTEM.zh.md) | **现代汉语双音节复合词多尺度动力学**：[`CompoundDynamics.lean`](../../formal/Dao/Core/Extensions/CompoundDynamics.lean) 与 [`compound_dynamics_v1.json`](../../wen/spec/compound_dynamics_v1.json) |
| **`unified-dynamics-foundation/`** | [`README.md`](unified-dynamics-foundation/README.md) · [`08_forensic_bug_and_rigor_audit.md`](unified-dynamics-foundation/docs/08_forensic_bug_and_rigor_audit.md) | **动态层论与多动力学防癌统一框架（Preprint v4.0）**：配套 [`dynamic-sheaf-anticancer-dynamics`](../papers/dynamic-sheaf-anticancer-dynamics/README.md) 与 [`unified-dynamics-lab`](../../empirical/synthetic/unified-dynamics-lab/README.md)（独立合成/转录组研究线，不替代 `formal/Dao`） |

### (A2) 专题深潜与推演笔记 · Thematic Inquiry Notes

#### 对齐、改判与求真接续 · Alignment, Revision & Renewing Inquiry

| 目录 / 文档 | 入口文档 | 职责与现役锚点 |
| :--- | :--- | :--- |
| **从独不推义再问一步** | [愿何以生，又何以自更？](CONCERN-AND-REVISION.zh.md) | 五个研究问题与[一张旧票](CONCERN-AND-REVISION.zh.md#ballot)。[动手撤回，重送旧票，再交给下一人](CONCERN-AND-REVISION.zh.md#review)。[使用前重查原件，找回历稿删去的反例](CONCERN-AND-REVISION.zh.md#at-use)。[Q10 勘误与 Q11 旧命题复算](CONCERN-AND-REVISION.zh.md#named-citations)。[从示范与反例找回共同选法](CONCERN-AND-REVISION.zh.md#choice-examples)，以及[只听成否还要问什么](CONCERN-AND-REVISION.zh.md#binary-feedback)。 |
| **求真的接续** | [这一回查清了，下一回还靠什么求真？](RENEWING-INQUIRY.zh.md) | [主动选问](RENEWING-INQUIRY.zh.md#acquire)、[共同失实](RENEWING-INQUIRY.zh.md#pool)与[逐轮正确交接](RENEWING-INQUIRY.zh.md#renew)。含 Lean 证明、敞镜求解与[Q10 重放](RENEWING-INQUIRY.zh.md#return) |
| **求真的边界** | [在什么意义上，越过认知边界就无法求真？](INQUIRY-BOUNDARY.zh.md) | 从[暂缓时的那一句](INQUIRY-BOUNDARY.zh.md#packet)到[逐问的成败判据](INQUIRY-BOUNDARY.zh.md#finite)和[反复改判的充要条件](INQUIRY-BOUNDARY.zh.md#limit)。含 Lean 证明与敞镜重放 |
| **改判的机会** | [还来得及改，为什么已经查不清了？](REVISION-WINDOW.zh.md) | 从[行动抹去辨认机会](REVISION-WINDOW.zh.md#loss)，到[最后还能等多久](REVISION-WINDOW.zh.md#deadline)和[纠错怎样交给下一人](REVISION-WINDOW.zh.md#again)。含 Lean 证明、失效反例与程序重放 |
| **掌握的边界** | [还能查什么，谁来得及查？](KEEPING-INQUIRY-OPEN.zh.md) | [漏掉一种经过](KEEPING-INQUIRY-OPEN.zh.md#gap) · [保住原有机会的判据](KEEPING-INQUIRY-OPEN.zh.md#certificate) · [期限未知](KEEPING-INQUIRY-OPEN.zh.md#time) · [留给后来人的原件](KEEPING-INQUIRY-OPEN.zh.md#originals) |
| **尺度与时间** | [谁是「我们」，共同的未来有多长？](SHARED-HORIZONS.zh.md) | 从关系中的我到共同改向。分开预见、兑现与后来者的纠错能力。 |
| **协作、生生不息与元吸引子** | [怎样让这一次合作，养得起下一次共同改错？](COOPERATION-AND-RENEWAL.zh.md) | [旧问与改判](COOPERATION-AND-RENEWAL.zh.md#roots) · [博弈与制度过渡](COOPERATION-AND-RENEWAL.zh.md#transition) · [实验与败绩](COOPERATION-AND-RENEWAL.zh.md#tests) · [原件回查](COOPERATION-AND-RENEWAL.zh.md#sources) |
| **处境中的共同体** | [当我们说「受到了损害」，这个「我们」是谁？](SITUATED-SELF.zh.md) | 追到[改道的那一夜](SITUATED-SELF.zh.md#ports)，从[各自需要知道什么](SITUATED-SELF.zh.md#messages)问到[何时共同决定，何时可以交还权力](SITUATED-SELF.zh.md#govern) |
| **生生与共同选择** | [生生之界，也有平常的位置](BEING-AND-POSSIBILITY.zh.md) | 局部表合成与重复履约的 Lean 判据、轮值与两港的复算、暂缓后的恢复路径。总余量与各人机会分别判断 |
| **长期数学主线建议** | [今天的选择，给后来者留下什么？](MATHEMATICAL-DIRECTION.zh.md) | 从分票、渔场和取件交接，推到撤项、重查、改变优先权与共同执行的条件 |

#### 理性、信号、交接与基础物理 · Signals, Handoff, Information & Quantum

| 目录 / 文档 | 入口文档 | 职责与现役锚点 |
| :--- | :--- | :--- |
| **重新发现基本概念** | [变化何以保留生成的可能](REDISCOVERING-CONCEPTS.zh.md) | [残差连接](../papers/the-nature-of-residual-connections/paper-zh.md) · [记忆与读权](REDISCOVERING-CONCEPTS.zh.md#memory) · [究竟改了哪一格](REDISCOVERING-CONCEPTS.zh.md#feedback) · [学会以后还能重学吗？](REDISCOVERING-CONCEPTS.zh.md#change) · [同一次失败，为什么只改了这一处？](../papers/learning-to-change/paper-zh.md)（已收窄，原模型不可作一般结论引用） · [分开改写的条件](REDISCOVERING-CONCEPTS.zh.md#roles) · [多记一期成虫，能代替今天的蛹数吗？](WHEN-A-DIFFERENCE-MATTERS.zh.md) |
| **信息、系统与通信** | [消息没有透露答案，为什么能改变结局？](INFORMATION-AND-TIME.zh.md) | [KL 散度在这个世界的本质](../papers/the-nature-of-kl-divergence/paper-zh.md) · [从原件到现役证明与复算](INFORMATION-AND-TIME.zh.md#integration) · [逐拍等价与按时交付](INFORMATION-AND-TIME.zh.md#timing) · [三灯的方向与熵](INFORMATION-AND-TIME.zh.md#arrow) · [从早期草稿到现役证明](INFORMATION-AND-TIME.zh.md#history) · [回到交接](INFORMATION-AND-TIME.zh.md#next) |
| **量子与测量** | [双缝的条纹消失以后，世界还记得什么？](QUANTUM-AND-RECONTACT.zh.md) | [Lean 证明](QUANTUM-AND-RECONTACT.zh.md#lean) · [再次接触](QUANTUM-AND-RECONTACT.zh.md#echo) · [控制代价](QUANTUM-AND-RECONTACT.zh.md#control) · [哥本哈根与玻恩规则](QUANTUM-AND-RECONTACT.zh.md#why) · [从复合规则到复数](QUANTUM-AND-RECONTACT.zh.md#complex-from-composition)（[`ComplexNecessity.lean`](../../formal/Dao/Analysis/Geometry/ComplexNecessity.lean) · [`RenouNetwork.lean`](../../formal/Dao/Analysis/Geometry/RenouNetwork.lean) · [`ComplexGenesisBridge.lean`](../../formal/Dao/Analysis/Geometry/ComplexGenesisBridge.lean) · [`MultiBodyChirality.lean`](../../formal/Dao/Analysis/Geometry/MultiBodyChirality.lean)） · [制备独立性](QUANTUM-AND-RECONTACT.zh.md#sharp) · [固定分布的反例](QUANTUM-AND-RECONTACT.zh.md#fixed) · [论文线索](QUANTUM-AND-RECONTACT.zh.md#papers) · [旧问和证明原件](QUANTUM-AND-RECONTACT.zh.md#sources) |
| **信号与理性** | [理性怎样在彼此之间生出来？](REASON-AND-SIGNALS.zh.md) | [Ren 的改判](REASON-AND-SIGNALS.zh.md#ren) · [相遇怎样留下再查的条件](REASON-AND-SIGNALS.zh.md#walk) · [顾客看不到的事由谁补](REASON-AND-SIGNALS.zh.md#receive) · [修好与失声](REASON-AND-SIGNALS.zh.md#silent) |
| **理性五问的证明** | [我们办到了，后来的人还等得到吗？](FIVE-QUESTIONS.zh.md) | [任意起点的最短期限](FIVE-QUESTIONS.zh.md#retry) · [五问的 Lean 证明、前提与反例](FIVE-QUESTIONS.zh.md#five) · [谁想到还会有第二个人](FIVE-QUESTIONS.zh.md#left) · [改了航表，改过所求吗](FIVE-QUESTIONS.zh.md#scope) |
| **关切与不确定性** | [不必知道永远，今天能辨到哪一步？](UNCERTAINTY-AND-CONCERN.zh.md) | [允许失误的航表](UNCERTAINTY-AND-CONCERN.zh.md#scope) · [预先付费](UNCERTAINTY-AND-CONCERN.zh.md#private) · [关切从何而来](UNCERTAINTY-AND-CONCERN.zh.md#origin) · [当你能自己判断](UNCERTAINTY-AND-CONCERN.zh.md#different) · [待写论文，预测与纠正](UNCERTAINTY-AND-CONCERN.zh.md#paper) |
| **无预警下的接续** | [雷落下以前，只剩一种，还能有后来吗？](UNFORESEEN.zh.md) | [从起点逆推](UNFORESEEN.zh.md#founders)、[两种损失下的分叉下界](UNFORESEEN.zh.md#price)、[四邻旧例](UNFORESEEN.zh.md#site)与[三路撤件复核](UNFORESEEN.zh.md#routes)（§2/§4/§5 已收窄边界） |
| **从失败里找问题** | [接手时，哪一句值得问？](ONE-REPLY.zh.md) | Q15 四条赛程里的固定轮换、一次答复及其代价。用敞镜和 Lean 核对同一行动表 |

#### 学习、自我与变化 · Learning, Self & Change

| 目录 / 文档 | 入口文档 | 职责与现役锚点 |
| :--- | :--- | :--- |
| **关切与传授** | [我教会你以后，你还教得了别人吗？](LEARNING-TO-TEACH.zh.md) | [反过来教前人](LEARNING-TO-TEACH.zh.md#return) · [一问能传多远](LEARNING-TO-TEACH.zh.md#one) · [旧定义上的十项 Lean 核查](LEARNING-TO-TEACH.zh.md#check) |
| **学习中的自我** | [我在学习，那个「我」又怎样改变？](SELF-IN-LEARNING.zh.md) | [Ren 的提醒](SELF-IN-LEARNING.zh.md#ren) · [今天同答，明天怎样学](SELF-IN-LEARNING.zh.md#today) · [关切与自我的变化](SELF-IN-LEARNING.zh.md#self) · [十项 Lean 核查](SELF-IN-LEARNING.zh.md#check) |
| **反思与改变** | [连我也在变，凭什么说我变得更好了？](WHEN-I-CHANGE.zh.md) | [旧答何时过期](WHEN-I-CHANGE.zh.md#time) · [三次相遇](WHEN-I-CHANGE.zh.md#replay) · [被跳过的反例](WHEN-I-CHANGE.zh.md#blind) · [不同评分与共同后果](WHEN-I-CHANGE.zh.md#progress) |
| **多种理解与行动** | [在什么情形下，我凭什么说自己学得更好了？](LEARNING-IN-CONTEXT.zh.md) | [分不清仍能行动](LEARNING-IN-CONTEXT.zh.md#choice) · [各有标准的共同进步](LEARNING-IN-CONTEXT.zh.md#better) · [两组训练的复算](LEARNING-IN-CONTEXT.zh.md#test) · [同奖异果与季末界](LEARNING-IN-CONTEXT.zh.md#season) · [训练要教什么](LEARNING-IN-CONTEXT.zh.md#train) |

#### 心智、体验、他心与良知 · Mind, Experience & Intersubjectivity

| 目录 / 文档 | 入口文档 | 职责与现役锚点 |
| :--- | :--- | :--- |
| **体验与比较** | [听见一句「停一下」，我们知道了什么？](EXPERIENCE-AND-EVIDENCE.zh.md) | [两次定义的困难](EXPERIENCE-AND-EVIDENCE.zh.md#attempt) · [同值与降幅的充要条件](EXPERIENCE-AND-EVIDENCE.zh.md#ordinal) · [何时能决定谁先发船](EXPERIENCE-AND-EVIDENCE.zh.md#return) |
| **心智与情绪吸引子** | [心智、善恶与情绪吸引子，我们已经走到哪里？](MIND-ATTRACTORS-HISTORY.zh.md) | [关切怎样学来](MIND-ATTRACTORS-HISTORY.zh.md#learn) · [九族和吸引域](MIND-ATTRACTORS-HISTORY.zh.md#basin) · [神经网络与人体数据](MIND-ATTRACTORS-HISTORY.zh.md#network) · [切仓前原件](MIND-ATTRACTORS-HISTORY.zh.md#sources) |
| **疼痛与情境学习** | [当世界和预想不同，什么在痛，什么在学？](COGNITION-AND-PAIN.zh.md) | [脑回路](COGNITION-AND-PAIN.zh.md#brain) · [贝叶斯与 Markov](COGNITION-AND-PAIN.zh.md#belief) · [元吸引子](COGNITION-AND-PAIN.zh.md#meta) · [报告沉默](COGNITION-AND-PAIN.zh.md#silence) · [复原](COGNITION-AND-PAIN.zh.md#read) |
| **相互作用与他心** | [两个人都在改变，怎样知道自己懂了对方？](MIND-IN-RELATION.zh.md) | [重新看这次相遇](MIND-IN-RELATION.zh.md#web) · [他心新证](MIND-IN-RELATION.zh.md#tom) · [情绪与防御](MIND-IN-RELATION.zh.md#drives) · [恶、饿与元吸引子](MIND-IN-RELATION.zh.md#meta) · [形式化复原](MIND-IN-RELATION.zh.md#sources) |
| **心智与对齐的完备性** | [当对方可以不回答，我们还能及时照顾到谁？](MIND-COMPLETENESS.zh.md) | [行动期限](MIND-COMPLETENESS.zh.md#time) · [对话与拒答](MIND-COMPLETENESS.zh.md#read) · [退出与改组](MIND-COMPLETENESS.zh.md#voice) · [互知深度](MIND-COMPLETENESS.zh.md#depth) · [反馈归宿](MIND-COMPLETENESS.zh.md#cycle) · [历史接续](MIND-COMPLETENESS.zh.md#map) |
| **心智如何形成** | [当我一直在想同一个问题，究竟是什么延续了下来？](MIND-GENESIS.zh.md) | [撤回旧图的理由](MIND-GENESIS.zh.md#ren) · [从接触到选择](MIND-GENESIS.zh.md#emergence) · [持续时间的反例](MIND-GENESIS.zh.md#duration) · [身体与他人](MIND-GENESIS.zh.md#body) · [自我与情绪](MIND-GENESIS.zh.md#self) · [对齐](MIND-GENESIS.zh.md#alignment) |
| **良知、无我与生生** | [别人只点了一下，我怎么自己就看出了道理？](RECOGNIZING-REASONS.zh.md) | [自己辨理](RECOGNIZING-REASONS.zh.md#recognition) · [儿童研究](RECOGNIZING-REASONS.zh.md#children) · [两稿重放](RECOGNIZING-REASONS.zh.md#packet) · [两条充要条件](RECOGNIZING-REASONS.zh.md#theorem) · [共同体](RECOGNIZING-REASONS.zh.md#support) · [无我](RECOGNIZING-REASONS.zh.md#world) |

#### 语言、道理表达与《文》 · Language, Reason-in-Use & *Wen*

| 目录 / 文档 | 入口文档 | 职责与现役锚点 |
| :--- | :--- | :--- |
| **让道理自己表达道理** | [从两块门牌到一次交接](REASON-IN-USE.zh.md) | [亲手补一行](REASON-IN-USE.zh.md#try)，检查旧牌、消息与行动的区别。含可重放的两版输入和投票交接证明 |
| **文字怎样组合** | [汉字与文言](CHINESE-COMPOSITION.zh.md) · [《文》的拓扑变换](WEN-COMPOSITION.zh.md) | 辨构形、用字、词界与作用域。重放[《先进》的两次问答](reading-xianjin.json)，检查合并后能否逐处追问 |
| **新字怎样从理中生出** | [由作用取回结构](WEN-GENERATION.zh.md) · [原生《文》](../../wen/examples/iteration.wenz) | 由守步还原唯一迭代，区分三种接法。再从两处「莫」推得十个可相互作用的名，辨明旧接法的界限 |
| **从答复里找出共用的位置** | [什么该一起变](WEN-INDUCTION.zh.md) · [本地试问](../../wen/examples/induction/README.zh.md) | 由匿名答复生成可复用的原生字。分票反例揭出旧判法遗漏的复核，并重放当时全部答复 |
| **从少数字生出整门《文》** | [生成目标、推导与路线](WEN-FROM-FEW.zh.md) · [亲手试六问](WEN-FROM-FEW.zh.md#try) | 从「取」推得「同」，再拿「同」误判「争」。辨别全部匿名票堆为何仍不够交接，怎样从「生」检验「生生」 |
| **《文》的数学本性** | [原问、反例与复算](WEN-MATHEMATICAL-NATURE.zh.md) | 从读出判回查程序、单句和余票，记录研究边界与暂缓论文的理由 |

---

## (B) 定日审阅与阶段审计（正文存史） · Dated Reviews & Audits

| 目录 / 文档 | 入口文档 | 审阅时点与范围（现役清单见 [`formal/INDEX.md`](../../formal/INDEX.md)） |
| :--- | :--- | :--- |
| **研究协作与 Alignment** | [我能把「不要过家家」讲得很清楚，为什么又犯了？](ALIGNMENT-REFLECTION-2026-12-21.zh.md) | [研究报告 · 谁因此更能独立判断？](WHO-CAN-CORRECT-WHOM.zh.md) · 2026-12-21 · 对话原文与[改掉的一次派工建议](ALIGNMENT-REFLECTION-2026-12-21.zh.md#choice) · [删去一项仍然存活的两种原因](COOPERATION-AND-RENEWAL.zh.md#seedbed) |
| **`FORMAL-COMPLETENESS-LEDGER.zh.md`** | [`FORMAL-COMPLETENESS-LEDGER.zh.md`](FORMAL-COMPLETENESS-LEDGER.zh.md) | **Stage 1–2 形式完备性历史审计总账（2026-12-16–19）**：记录跨模型迁移（[`CrossModelTransfer.lean`](../../formal/Dao/Core/Communication/CrossModelTransfer.lean)）、去中心持久（[`DecentralizedCompat.lean`](../../formal/Dao/Alignment/Theory/DecentralizedCompat.lean)）、主权治理（[`GovState.lean`](../../formal/Dao/Alignment/Governance/GovState.lean)）与 `VerdictKernel`（[`VerdictKernel.lean`](../../formal/Dao/Alignment/Runtime/VerdictKernel.lean)）闭环签收 |
| **`formal-spine-review/`** | [`SPINE-REVIEW.zh.md`](formal-spine-review/SPINE-REVIEW.zh.md) · [`SPINE-AUDIT-2026-12-22.zh.md`](formal-spine-review/SPINE-AUDIT-2026-12-22.zh.md) · [`ISLANDS-AND-RELEASE-CLOSURE.zh.md`](formal-spine-review/ISLANDS-AND-RELEASE-CLOSURE.zh.md) | **形式主干审阅、静态审计与收口档案**：2026-12-11 八路审阅、2026-12-22 导入闭包/原语/契约只读审计，以及 2026-12-23 **17 个 `Dao.Analysis.*` 独立 Rank-1 模块定性收口与 `full-release-verify` 服务器发布门禁核查/补丁清单** |

---

## (C) 已取代 / 历史设计档案 · Superseded & Historical Designs

| 目录 | 入口文档 | 历史定位 |
| :--- | :--- | :--- |
| **`direction-review/`** *(墓碑)* | [`direction-review/README.md`](direction-review/README.md) | 指向冻结归档 [`history/explorations/direction-review-20261216/README.md`](../../history/explorations/direction-review-20261216/README.md) |
| **`wen-unification/`** | [`WEN-CANON-ATLAS.zh.md`](wen-unification/WEN-CANON-ATLAS.zh.md) · [`IDEAL-WEN-GRAMMAR-AND-CANON-ATLAS.zh.md`](wen-unification/IDEAL-WEN-GRAMMAR-AND-CANON-ATLAS.zh.md) · [`STRUCTURES-AND-DYNAMICS-MAP.zh.md`](wen-unification/STRUCTURES-AND-DYNAMICS-MAP.zh.md) · [`ONE-WEN.zh.md`](wen-unification/ONE-WEN.zh.md) · [`ROUTE.zh.md`](wen-unification/ROUTE.zh.md) · [`KERNEL-0.zh.md`](wen-unification/KERNEL-0.zh.md) · [`KERNEL-0-PLAN.zh.md`](wen-unification/KERNEL-0-PLAN.zh.md) | **《文》五谱系道理总谱**（5 卷纯 `理` 正典 / 135 条 `律曰` / 20 个反例 `字`）与**理想《文》语法—动力学原语谱**（30 单元 / 420 锥导出；现役 `wen/bridges/general/` 合计 **61 座**通用 `#[]` 桥，457 锥）；`KERNEL-0` 新核推进已暂停；现役 Wave 7 引擎 [`DONG-AND-SHUO-ENGINE.zh.md`](wen-unification/DONG-AND-SHUO-ENGINE.zh.md) 已列于上表 `(A)`，跨核桥与保真账本见 [`wen/bridges/README.md`](../../wen/bridges/README.md) |
| **`wen4-master-plan/`** *(已归档)* | [`history/design-archive/wen4-master-plan/`](../../history/design-archive/wen4-master-plan/WEN4-MASTER-PLAN.zh.md) | 早期《文4》总纲与架构设计（8 篇，已归档至 `history/design-archive/`；`(C)` 栈另见 `wen/history/wen4-archive/`） |
| **`dao-ontology-100/`** *(已归档)* | [`history/design-archive/dao-ontology-100/`](../../history/design-archive/dao-ontology-100/04-whole-system-map-and-paradigm-purification.md) · [`../ONTOLOGY-100.zh.md`](../ONTOLOGY-100.zh.md) | v1.0 道之本理分卷稿与审计（7 篇，已归档至 `history/design-archive/`） |
| **`deep-comb-probe/`** *(已归档)* | [`history/design-archive/deep-comb-probe/`](../../history/design-archive/deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md) | 深层因果梳与光学坍缩探索（5 篇，已归档至 `history/design-archive/`） |
| **`wen-bootstrapping-seed-design/`** *(已归档)* | [`history/design-archive/wen-bootstrapping-seed-design/`](../../history/design-archive/wen-bootstrapping-seed-design/DESIGN.zh.md) | 活文自举种机早期设计（5 篇，已归档至 `history/design-archive/`） |
| **`wenli-4-plus-k-study/`** *(已归档)* | [`history/design-archive/wenli-4-plus-k-study/`](../../history/design-archive/wenli-4-plus-k-study/REPORT.zh.md) | 文理 4+k 字符集与完备性研究（4 篇，已归档至 `history/design-archive/`） |
| **`operator-fiber-full-picture/`** | [`FULL-PICTURE.zh.md`](operator-fiber-full-picture/FULL-PICTURE.zh.md) | 算子纤维全景图与和声实践笔记（6 篇） |
| **`wenli-ultimate-form/`** *(已归档)* | [`history/design-archive/wenli-ultimate-form/`](../../history/design-archive/wenli-ultimate-form/ULTIMATE-FORM.zh.md) | 文理终极形态早期推演笔记（1 篇，已归档至 `history/design-archive/`） |
| **`radical-operator-compendium/`** *(已归档)* | [`history/design-archive/radical-operator-compendium/`](../../history/design-archive/radical-operator-compendium/RADICAL-OPERATOR-SYSTEM.zh.md) | 214 部首算子映射字典（2 篇，已归档至 `history/design-archive/`；现役规格见 [`kangxi_214_operators.json`](../../wen/spec/kangxi_214_operators.json)） |

---

*历史链接说明：精选的切仓前 A/B 级 Lean 证明库、实证与论文现已解包并可直接浏览于 [`history/pieces/`](../../history/pieces/MANIFEST.json)（总览见 [`history/README.md`](../../history/README.md)）；其余未解包原始记录仍按 v1.0 规范标注为 `` `archive/v1-final:<path>` `` 或 `` `refs/salvage/...:<path>` ``，可通过 `git show <ref>:<path>` 随时调阅原文。*
