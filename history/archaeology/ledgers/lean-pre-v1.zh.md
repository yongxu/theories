# 前 v1.0 形式化资产全量审计台账（`archive/v1-final` Lean 代码库与跨领域桥接实查）

> **审计基准：** `archive/v1-final`（`51a1415c6735`，2026-12-10 02:17:44 +07）对照 `v1.0`（`018eed87c6`）及 `HEAD`（`36e7c10268`），外加前 v1.0 抢救区 `refs/salvage/*`。  
> **数据同步源：** [lean_pre_v1.json](../data/lean_pre_v1.json)（36 条结构化估值项，100% 覆盖 `archive/v1-final` 全部 `4,664` 个 `.lean` 文件与 `periphery-manifest.json` 全部 `139` 个注册包） · 评级标尺见 [schema.md](../data/schema.md)。  
> **审计铁律：** 严禁凭模块名、论文标题或代码行数判定价值；以下所有 `A`/`B`/`C`/`D` 评级均建立在对真实 Lean 定理语句、证明体长度与导入位置逐行核验之上。

---

<a id="sync-2026-12-27"></a>
## 2026-12-27 现状同步勘误（对照现役 `main`）

> **说明（保留历史快照，不做破坏性重写）：** 本文件下方第一节至第四节为 **2026-12-16**（`36e7c10268`）的冻结审计快照，原文与表格完整保留。配套机读快照 [lean_pre_v1.json](../data/lean_pre_v1.json) 同为该冻结快照（供 `build_atlas.py` / `atlas.json` / `lean.json` 消费），**本次未修改**。查询现役 `formal/Dao/` 模块与公理层级的唯一实时权威源为 [formal/INDEX.md](../../../formal/INDEX.md)（自动生成；本勘误初审时点为 `391` 个 `.lean` 文件，本次合入 `AsyncDecentralizedCompat`、`StrategicDecentralizedCompat`、`CausalAbstraction`、`CatalyticBlock` 与 `AnchorFreeCalibration` 后更新为 **`396` 个 `.lean` 文件**：`249` 严格 `#[]`、`7` Init 3-ax、`118` Mathlib 3-ax、`12` 隔离严格 `#[]`；生命周期 `94` spine / `281` extension / `12` quarantined / `9` tooling）。

### 1. 原标「100% 归档 / `main` 缺失」、现已在现役 `main` 落实的 5 处高峰

| 原归档簇 / ID | 原快照状态（2026-12-16） | 现役 `main` 已核验落点（2026-12-27） |
|---|---|---|
| `UmegakiDPI` (`lean-pre-quantum-operator-umegaki`) | 「v1.0 100% 归档」 | [QuantumRelativeEntropy.lean](../../../formal/Dao/Analysis/Quantum/QuantumRelativeEntropy.lean#L1130) — `umegakiRelEntDpiKraus`（L1130，有限维 CPTP 通道 Umegaki 相对熵 DPI） |
| `Renou` real-vs-complex (`lean-pre-quantum-foundations-renou-boxworld`) | 「v1.0 100% 归档」 | [RenouNetwork.lean](../../../formal/Dao/Analysis/Geometry/RenouNetwork.lean#L903) — `renouComplexStrictlyBeatsEveryRealNetwork`（L903，实数 vs 复数量子网络分离） |
| `DaoliUCIC` Aczel 宇宙 (`lean-pre-daoli-ucic-metatheory`) | 未迁入 `main` | [AczelUniverse.lean](../../../formal/Dao/Analysis/Logic/AczelUniverse.lean#L1830) — `zBeta`（L1830，`zApp (zLam A f) a = f a` 无条件 β-归约；文件 3,831 行） |
| `APS` 自生成 (`lean-pre-constructive-synthesis`) | 「APS/民间定理仍留归档」 | [GameEquilibrium.lean](../../../formal/Dao/Analysis/Decision/GameEquilibrium.lean#L465) — `memSelfGenIffPpe`（L465，`SelfGenSet` 等价于单期联盟 PPE），并扩展至独立模块 [ViablePublicGame.lean](../../../formal/Dao/Analysis/Decision/ViablePublicGame.lean)（`memViableSelfGenIffViableCoalitionPpe`，1,392 行） |
| `Item12` 谱毯 / `Q14-Mechanism` (`lean-pre-item12-scope-phase-boundary`) | 未迁入 / 仅留归档 | [SpectralBlanketCheeger.lean](../../../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean)（含取代已退役 `GenesisChain.lean` 的 `equivariantHebbianFlowDecayExpanderFloor`；原 `twoSidedDiscreteCheeger`、`equivariantHebbianFlowCondensation` 等）、[WorldCoupledGenesisBridge.lean](../../../formal/Dao/Alignment/Bridges/WorldCoupledGenesisBridge.lean)、[NonlinearSpectralDiscovery.lean](../../../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean)（2,580 行：`secondOrderSteinRotateLaw`、`driftVelocityCadenceOutrunsGapMargin`） |

### 2. 经核验仍未迁回的归档真金 vs. 预设块陷阱与 `D` 级隔离

**高价值未迁回目标（仅列经源码与回执复核者）：**
- **因果抽象与 Goodhart 见证：** `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/CausalAbstraction.lean`（`#[]`）。
- **共享编码反例：** `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/SharedCodes.lean` 第 **1609** 行 `never_agree` 与第 **1648** 行 `Gloss.taken_up_locks`（`#[]`）。
- **催化组合 / 块存续 / 级联：** `Becoming/CatalyticOpenComposition.lean`、`Becoming/CatalyticDiagonal.lean`、`Becoming/CatalyticBlockViability.lean`、`Becoming/Cascade.lean`（同上 `becoming/` 目录，`#[]`）。
- **FEP 马尔可夫毯批评组（须显式标注近定义性质）：**
  - `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/free-energy/LinearBlankets.lean`（Mathlib 3-ax）；
  - `Becoming/BlanketWeights.lean`（包含 `LagRelay` 等非平凡边界见证，但源码 L46–L49 明言 `crossForm_of_detailedBalance` / `ratio_of_crossForm` 属 **near-definitional**，系 Kelly 1979 定理 9.3 仅在内部位点以速率比表述）；
  - `Becoming/BlanketCouplings.lean`（源码 L14–L16 明言 **"Every law in it is near-definitional"**，价值在于三层约束分类与沿单条轨迹的 `World` 案例）。
- **实数仿射校准更新：** `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/universal-ethics/evolution-connectionism/CalibrationRenewal.lean`（实数仿射 `all_signs_transfer_iff`，Mathlib 3-ax `['propext', 'Classical.choice', 'Quot.sound']`，对照现役离散 XOR 域）。
- **拓扑可验证性与绝缘性：** `Becoming/Verification.lean`（Scott-open / `insulates_iff_dense` / 双重否定消去分离，`#[]`）。
- **科学探询定量界（公理层级特别提醒）：** `inquiry-root/ScientificInquiryNecessity.lean`、`Becoming/TimedResponse.lean` 与 `Becoming/FallibleInquiry.lean`——**注意：`Becoming.FallibleInquiry` 不是 `#[]` 零公理**，其核验回执显示 `37` 条审计声明中 `17` 条非空（如 `coverage_le_errors_add_reach`、`coverage_le_errors_add_timed_reach`、`closed_with_imbalance`、`Witness.common_nonzero_imbalance` 均依赖 **`['Quot.sound', 'propext']`**）。

**明确陷阱与红牌隔离（严禁混入「归档真金」）：**
- **预设块陷阱：** `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/item12-scope-phase-boundary/Item12ScopePhaseBoundary/DynamicGraphSpectralEmergence.lean` 第 **1388** 行 `def dynGraph_plasticityStep (G : OpenCouplingGraph) (B : Finset ℕ) (κ τ : ℝ)` 与第 **2159–2160** 行 `dynGraph_postHorizonMixingTrace`（硬编码 `{1, 2}`）携带**预设块陷阱**，现役 `main` 的 [SpectralBlanketCheeger.lean](../../../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean) 已移除该预设块写法；如将来移植，只考虑其 `Equiv.Perm ℕ` 不变算子，不得照搬 `dynGraph_plasticityStep`。
- **`D` 级 `freeze_retire` 维持不变：** `MindGenesisChain`、`ProtoValenceGenesis` 与 `ImmanentChain` 仍属本台账**原 2026-12-16 快照第 94 行（现第 136 行）**（`lean-pre-deadend-affect-cognition-mind-toys`）`D` 级 `freeze_retire` 隔离区（对照 [dead-ends-and-retractions.zh.md](dead-ends-and-retractions.zh.md) `DE-21` / `EMP1-E3`）。

**已核验的 `archive/v1-final` 审计回执精确路径：**
- `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/fallible-inquiry-verification.json`
- `_process/research/2026-10-05-generative-foundation-review/root-foundation/development/pe2-propext-uses/out/fallible-inquiry-verification.json`
- `experiments/integrated-correction/general-framework/generative-basis/lean/universal-ethics/evolution-connectionism/calibration-renewal-verification.json`

**合入更新（2026-12-27 集成）：** 本次集成已合入 [CausalAbstraction.lean](../../../formal/Dao/Core/Structure/CausalAbstraction.lean)、[SharedSigns.lean](../../../formal/Dao/Core/Communication/SharedSigns.lean)（含 `Path.neverAgree` / `Gloss.takenUpLocks`）、[CatalyticBlock.lean](../../../formal/Dao/Core/Dissipation/CatalyticBlock.lean)（含 `Cascade`）与 [AnchorFreeCalibration.lean](../../../formal/Dao/Alignment/Theory/AnchorFreeCalibration.lean)；`CatalyticOpenComposition` 与 `CatalyticDiagonal` 仍未迁回，现行状态以合入后的 [formal/INDEX.md](../../../formal/INDEX.md) 为准。

**二轮合入更新（2026-12-27 Round 2 集成）：** 已合入 [CatalyticComposition.lean](../../../formal/Dao/Core/Dissipation/CatalyticComposition.lean)（`#[]`，迁回 `CatalyticOpenComposition`/`CatalyticDiagonal`）、[FallibleInquiryBounds.lean](../../../formal/Dao/Core/Communication/FallibleInquiryBounds.lean)（`#[]`，无公理版 `FallibleInquiry` 定量界）、[MarkovBlanketCritique.lean](../../../formal/Dao/Analysis/Dynamics/MarkovBlanketCritique.lean)（Mathlib 3-ax，含近定义/纯代数注记）、[AffineCalibrationRenewal.lean](../../../formal/Dao/Analysis/Dynamics/AffineCalibrationRenewal.lean)（Mathlib 3-ax，实数仿射校准更新）与新桥 [MicroToPublicSignBridge.lean](../../../formal/Dao/Alignment/Theory/MicroToPublicSignBridge.lean)（`#[]`，附设计稿）；同时刷新 7 个旧 `nanoda-v3-stale` 与 6 个 Round 1/2 严格 `#[]` 模块回执（`formal/INDEX.md` 现为 `403` 个 `.lean` 文件：`252` 严格 `#[]`、`7` Init 3-ax、`122` Mathlib 3-ax、`12` 隔离严格 `#[]`；`94` spine / `288` extension / `12` quarantined / `9` tooling；`275` `nanoda-v3`，模块行 `0` `nanoda-v3-stale`）。

---

## 一、全景盘点：前 v1.0 的 Lean 资产究竟在哪里？

一个极易被误解的历史事实是：**现行 `formal/Dao/` 在 2026 年 12 月 9 日之前根本不存在**。它是在 Dec 9 切仓前夜（`DAO1`–`DAO3` 与 `FRZ1` `20198ff4cd`）从庞大的旧实验室内临时精炼出的 `30` 文件、Height-4 门面。而前 v1.0 整整三个月（95 天、14,083 次提交）积累的真正形式化主体，全部沉睡在 `archive/v1-final` 的以下七大树中（经校验 **0 个 `.lake/` 或 Mathlib 副本混入**，全为项目原创 `.lean` 文件，**0 个自定义 `axiom`**）：

| `archive/v1-final` 路径 | `.lean` 文件数 | 总行数 (LOC) | `theorem`/`lemma` | `def`/`structure` | `sorry` | 切仓命运与性质定位 |
|---|---:|---:|---:|---:|---:|---|
| `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/` | **622** (+1 入口) | **494,471** | **29,013** | 12,003 | 0 | `Init`-only 零公理主库（`Kernel/` 6 文件 + 13 母核提炼入 `formal/Dao/Core/`，其余 604 文件归档） |
| `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/`（147 其余 `lean_lib` 与 `history/`） | **2,176** | **952,159** | **44,833** | 30,616 | 26† | `lakefile.toml` 150 目标与 `periphery-manifest.json` **139 注册包**主体（Mathlib 统计学习、量子、引力、机制设计、UCIC 元理论等），**切仓时几乎整片遗留** |
| `archive/v1-final:_process/research/2026-10-05-generative-foundation-review/` | 762 | 412,896 | 27,177 | 9,760 | 0 | Oct–Nov 根基复审与过渡期草稿快照（切仓正确减负） |
| `archive/v1-final:experiments/shared-renewal-capability/` & `market-generativity/` | 717 | 215,266 | 16,414 | 14,558 | 0 | 十月约定模型组合算例库（含 1 颗 A 级明珠 `RecursiveSelection.lean:285-369`） |
| `archive/v1-final:daoli-wasm/{wen-equivalence,proofs,scripts,tests}/` | 96 | 66,809 | 5,506 | 3,853 | 0 | 《文》等价性与导出证明（**唯一大块留存并迁入 `HEAD:wen/`**） |
| `archive/v1-final:formal/Dao/` | **30** | **24,552** | **1,108** | 695 | 0 | Dec 9 FRZ1 精炼主干（成为 `v1.0` 唯一保留的 `formal/` 基础） |
| 其他（`sources/ai-formal-proofs-2026`、`sources/20-codex-*`、`palomar/`、`mathematical-abstraction/` 等） | 260 | 34,850 | 1,210 | 1,613 | 59† | 外部公开难题题干、`palomar/Challenge.lean` 与零散小实验附带证明 |
| **合计（`archive/v1-final` 全量）** | **4,664** | **2,201,003** | **125,261** | **73,048** | **85†** | **0 自定义公理**；全部 150 个活跃 `lakefile.toml` 库均为 **0 `sorry`** |

*†全仓 85 处 `sorry` 全部位于非活跃挑战题干与旧快照：`sources/ai-formal-proofs-2026`（43）、`becoming-spec-check/Challenge.lean`（26）、`palomar/Challenge.lean`（12，其配对 `Solution.lean` 为 0 `sorry`）、2 份十月 `NatTrans.lean` 快照（2）及 `tools/lean_to_dcert`（2）。另：抢救区 `refs/salvage/20261210-pre-v1-0505` 存有 1 个未入归档也未入 `HEAD` 的独立小包 `wen-fib-taxonomy`（4 文件、667 LOC、35 定理、0 `sorry`）。*

---

## 二、四级估值总表：真数学高峰 vs. 风格化模型 vs. 历史脚手架 vs. 红牌禁区

下表将全部 **36 个估值条目**（覆盖 139/139 个 `periphery-manifest.json` 模块与 4,664/4,664 个 `.lean` 文件）按 `A` / `B` / `C` / `D` 四级归档，给出精确规模、核心定理实查与处置建议。

### 2.1 `A` 级：真珍珠（15 项 · 经源码核验的非平凡数学与承重核心）

> **核心发现：** 前 v1.0 绝不是一堆空壳定义；它在 **统计学习测度论、有限维/Type III 量子算子代数、高维概率、Perron–Frobenius、Palatini 微分变分、KRW 线路复合、Aczel/Carneiro 类型论元理论、Myerson/BBM/Ely–Välimäki 机制设计、APS 重复博弈与零公理自由能计数桥** 上达到了极高数学水准——而其中绝大部分在 `v1.0` 切仓时被整体留在了 `archive/v1-final`，甚至连 Dec 12–15 的 GPT Astra 6.3 桌面会话也几乎完全失忆。

| ID | 簇/包名 | 规模 (文件 / LOC / 定理) | 经源码核验的非平凡数学实质（含具体定理名与行数） | 处置 |
|---|---|---|---|---|
| `lean-pre-becoming-kernel` | `Becoming.Kernel.*` + 13 母核枢纽（含 `Becoming.FallibleInquiry`） | 19f / 15,011L / 1,010 thm / 0 ML | 仅用 `Init` 零公理确立 `Modal`、`DissipativeOpen`、`Enriched`、`Diagonal`、`FiniteCounting`、`PredicateIteration` 及双铁律 `FinitePrefixFirewall`（验⊭）、`EvaluativeIndependence`（独⊭）、`ClosedCapture`、`Viability`。已精炼至 [FiniteLog.lean](../../../formal/Dao/Core/Kernel/FiniteLog.lean) 与 [Boundaries.lean](../../../formal/Dao/Core/Kernel/Boundaries.lean)。（`FallibleInquiry` 公理层级见 [2026-12-27 勘误](#sync-2026-12-27)） | `keep` |
| `lean-pre-statistical-learning-bounds` | `StatisticalLearningBounds` | 29f / **33,017L** / 597 thm (55.3 L/thm) / 28 ML | **前 v1.0 最高技术峰值**：`infoGen_steinke_zakynthinou_cmi_bound`（518L，完整 `IsMarkovKernel`+`Measure.pi` 超样本 CMI 界）、`hrs_nonconvex_sgd_burnin_stability`（474L，Hardt–Recht–Singer 非凸 SGD 稳定性）、`attnTrain_locally_optimal_token_svm_kkt`（521L，Tarzanagh Attention-SVM KKT）、`nagarajanKolter_uniform_convergence_vacuous_wall`（418L）、`VCRademacher`（Sauer–Shelah ↔ `Becoming.FreeMass.shattering_wall`）、EoS/PAC-Bayes/AdamW。**v1.0 仅留 4.1k LOC 极简碎片！** | `harvest` |
| `lean-pre-quantum-operator-umegaki` | `QuantumOperatorLayer` + `UmegakiDPI` + `QuantumMultiBody` + `UniversalKernel` | 33f / **23,433L** / 995 thm / 12 ML | **第二高峰**：`kadison_schwarz`（96L）、有限维 CPTP 通道 `umegakiRelEntMat_dpi_kraus`（L1020，经谱分解与预解积分 `antiderivG`，Phase 2 独立复核确认）、量子 Pinsker（97L）、`commute_of_spectralSplit_family`（541L）/`exists_spectralSplit`（529L）、Petz 恢复与 `EvaluativeFirewallBridge`（92 处 `Becoming.*` 实质调用）。**v1.0 100% 归档。**（[2026-12-27 勘误](#sync-2026-12-27)） | `harvest` |
| `lean-pre-quantum-foundations-renou-boxworld` | `QuantumUniqueness` + `CausalSpaceProjection` + `Quantum{Ontic,Deep,Frontier}Foundations` | 31f / **24,204L** / 806 thm / 16 ML | **真凸几何与量子基础分离**：Boxworld 动力学平凡性（`gbit_revAuto_is_d4` 175L、`gbitBip_zeroRayCount_twelve_eq_prodVertex` 292L 对照 Bloch 球连续可逆性）；Renou 等（2021）实数 vs 复数量子网络分离（`renou_real_network_lt_six_sqrt_two` 206L vs `renou_complex_network_attains_six_sqrt_two` 80L）；宽松 PBR 逆见证。**v1.0 100% 归档。**（[2026-12-27 勘误](#sync-2026-12-27)） | `harvest` |
| `lean-pre-powers-typeiii-connes-qnec` | `CFP9AnalyticFrontiers`（剔除 D 级 JT/Page）+ `TypeIIIQNEC` | 12f / **11,718L** / 318 thm / 9 ML | Powers $R_\lambda$ Type III 因子归纳极限构造：`powers_no_kms_compatible_finite_trace`（217L）、模自同构共轭 `deltaPowIt_conj_gnsOp`（200L）、截断无关 Connes 上循环 `powersConnesCocycle_cutoff_independent`（189L）、张量 Kraus 偏迹（406L）。**v1.0 100% 归档。** | `harvest` |
| `lean-pre-palatini-and-lorentzian-radar` | `LorentzianSpacetimeGravity` 真几何三文件（`PalatiniVariation` + `LorentzianLengthAndRadar` + `BusemannAndEllipticSplitting`） | 3f / **4,026L** / 77 thm / 3 ML | `palatini_conn_stationarity_derives_metricity`（560L，分部积分导出度规兼容性、Levi-Civita 与非线性 Einstein 方程，Phase 2 复核确认）；Kunzinger–Sämann `LorentzianLengthSpace` 与 Sormani–Vega `realRadarDist` 桥接 `OperationalSpace`；2D de Sitter $R_{tt}=-1$ 严格 Busemann 间隙（252L）。*(与同目录 B 级风格化文件严格剥离)* | `harvest` |
| `lean-pre-infinite-dim-operational-perron-dynamics` | 通用分析底座 13 包（`OperationalSpace`、`InfiniteDimOperational`、`ProbabilityCore`、`ObservationalChannels`、`RealDynamics`、`Representation`、`DualGluing` 等） | 56f / **33,958L** / 1,293 thm / 41 ML | **68 条跨领域导入边的共享分析轮毂**：Lindeberg 高斯平滑（247L）、McDiarmid MGF（235L）、Berry–Esseen（226L）、Perron–Frobenius 正特征向量与非正规瞬态放大墙（95L）、Geshkovski 连续 Softmax 注意力能量单调（107L）与 $O(e^{-\beta\delta})$ 梯度窒息（130L）、Donsker–Varadhan 对偶。v1.0 仅在 [Operational.lean](../../../formal/Dao/Analysis/Geometry/BaseNorm.lean) 等中提炼子集。 | `harvest` |
| `lean-pre-free-energy-and-fold-bifurcation` | `FreeEnergyReals` + `SlowingDown` + `EntropyProduction` | 7f / 5,593L / 322 thm / 5 ML | **最干净的 L1↔L2 承重桥**：`FreeEnergyReals.lean`（1,379L，105 处 `Becoming.*` 实质引用）直接对 0 公理 `Becoming.FreeEnergyCounting.bound` 取对数证出 Gibbs 变分自由能不等式并认同极小化者为 `ConditionalWeights.posterior`；`FoldBifurcation` 证一维鞍结瓶颈；`EntropyProduction` 证 `conserved_not_balanced`。**v1.0 100% 归档。** | `harvest` |
| `lean-pre-krw-composition` | `KRWComposition` + `KolmogorovCodes` | 7f / 5,327L / 156 thm / 5 ML | 硬核通信与线路复杂度推演：`compat_bilinear_compose_leaves_bound`（518L）、`relaxed_strong_compose_mi_decay`（410L）、`strong_compose_kappa_lower_bound`（407L）、前缀码与停机配对。0 处装饰性 `Becoming` 导入。 | `harvest` |
| `lean-pre-daoli-ucic-metatheory` | `DaoliUCIC` | 15f / **17,408L** / **1,225 thm** / 0 ML | **被严重遗忘的纯逻辑明珠**：在 0 Mathlib、0 公理纯 `Init` 中从零搭建 Aczel 良基集合模型 `AczelV`（940L）与 **4,835 行 Carneiro 风格依赖类型论语义可靠性证明**（`CarneiroSoundness.lean`）及宇宙层级一致性。（[2026-12-27 勘误](#sync-2026-12-27)） | `harvest` |
| `lean-pre-alignment-deep-frontiers` | `AlignmentDeepFrontiers` + `Alignment{Reals,Frontiers,Limits}` | 27f / **24,229L** / 579 thm / 18 ML | 对齐主线硬核机制设计：`bbm_myerson_virtual_surplus_identity`（340L）、`bbm_independent_type_bribe_wall`（293L，Bergemann–Brooks–Morris 防贿不可能墙）、`pmbf_ely_valimaki_belief_free_cogov`（244L，Ely–Välimäki 私人监控无信念共治均衡）。v1.0 `CoGovernance.lean` 仅保留极小切片。 | `harvest` |
| `lean-pre-constructive-synthesis` | `ConstructiveSynthesis` | 27f / 12,719L / 469 thm / 10 ML | Abreu–Pearce–Stacchetti（APS）自生成算子（`folk_carrot_in_apsOp` 225L）、Fudenberg–Maskin 民间定理（155L）、耦合局部获胜充要条件（228L）与随时 Ville 鞅（后者已提炼入 [Synthesis.lean](../../../formal/Dao/Analysis/Decision/SequentialDetection.lean)，APS/民间定理仍留归档）。（[2026-12-27 勘误](#sync-2026-12-27)） | `harvest` |
| `lean-pre-compression-spillover` | `CompressionSpillover` | 5f / 2,038L / 47 thm / 0 ML | 纯 `Init` 零公理真承重桥：借 `Becoming.Kernel.Modal.merged_reads_alike` 证明容量受限迫使 `FiberSplit` 溢出照料单向承担者，扩容反而触发「缩放反泛化反转」（`scaling_reversal_restores_exactFeeder_and_drops_oneWay`），并与 GPU Grokking `EMP1-E2c` 闭环；核心推论留存于 [Mechanistic.lean](../../../formal/Dao/Alignment/Bridges/Mechanistic.lean)。 | `keep` |
| `lean-pre-daoli-wasm-wen-equivalence` | `daoli-wasm/{wen-equivalence,proofs,scripts,tests}` | 96f / **66,809L** / **5,506 thm** / 0 ML | 《文》导出项、污点非干涉、三面往返与 Becoming 核心等价性机器证明链；唯一完整幸存并演化为 `HEAD:wen/` 验证层的庞大旧 Lean 资产。 | `keep` |
| `lean-pre-formal-dao-frz1` | `archive/v1-final:formal/Dao/`（Dec 9 FRZ1） | 30f / 24,552L / 1,108 thm / 11 ML | 切仓前夜提炼的 4 层 30 模块基线，奠定 7 秒编译核心与黑盒公理测试；虽含若干 Dec 11 `SPINE-REVIEW` 暴露的赶工债务（如 [BrakeReview.lean](../../explorations/direction-review-20261216/rework/BrakeReview.lean) 指出之 `quorumRevoke` 不可达），但作为架构收束起点站得住。 | `keep` |

---

### 2.2 `B` 级：有真核但有病灶（12 项 · 可定向提炼，严禁整包照搬）

| ID | 簇/包名（含覆盖的 `periphery-manifest.json` 成员） | 规模 | 真核所在 | 病灶 / 前提边界 | 处置 |
|---|---|---|---|---|---|
| `lean-pre-lorentzian-stylized-and-causal-sets` | `LorentzianSpacetimeGravity` 非核心部分 + `DiscreteCausalSpacetime` + `CFP9DiscreteGaugeGravity` + `CausalFlowPhysics` + `InevitableLaws` + `GravityAttractionBridge` + `Wall2QuantumGravityNoGo` + `ApproxHSMIAndEffectiveQNEC`（8 包） | 46f / 27,787L / 926 thm | 离散 Bianchi 六面抵消（112L）、Duhamel 微扰缺陷界（273L）、偏序同构保链、Kronecker 熵（108L）。 | `FourDimAndSyntheticTCD` 把 KR 熵直接写死为多项式 `(log 2/4)n^2 + C n^{3/2}` 比较阶数、1D ODE 包装 TCD、Weyl 计数选 4D；`PGA4` 实测 0/6 证伪朴素 4D 涌现。 | `archive_ref` |
| `lean-pre-quantum-circuits-and-multi-observer` | `QuantumShallowAdvantage` + `QuantumAC0Advantage` + `FaultTolerantShallowQuantum` + `MultiObserverQRFGluing` + `MultiObserverNoGo`（5 包） | 33f / 26,601L / 863 thm | GHZ 融合幅值闭式（167L）、AC0 切换墙、SU(2) BCH 二阶曲率（215L）与 Pauli 三角非阿贝尔和乐障碍（201L）。 | 混入低维引力反弹/BMS 玩具；严重偏离 Alignment 第一目标。 | `harvest` |
| `lean-pre-item12-scope-phase-boundary` | `Item12ScopePhaseBoundary` + `EndogenousOrderEscape` + `OrderCondensation` + `ScopeOrderFormation` + `IntersubjectiveScopeWidening` + `AttentionCommonsFraming` + `BatchCoordination`（7 包） | 57f / 39,607L / 1,239 thm | 离散耦合图解耦陷阱 `WALL_IT12_1`（实质调用 `Modal.Closed`/`Gfp`）、交叠世代 Crux、连续菜单唯一 Nash（148L）、谱毯 Cheeger 分岔。 | 19 模块高度臃肿且标榜「Item 12 全面正式闭合」，部分连续随机/Volterra 方程高度参数化。（[2026-12-27 勘误](#sync-2026-12-27)） | `harvest` |
| `lean-pre-coalignment-governance-and-legitimacy` | `CoAlignmentGrandUnification` + `EvaluativeLegitimacy` + `InstitutionalDynamics` + `HumanAICoLearning` + `EpistemicConcernUnification`（5 包） | 28f / 15,362L / 463 thm | 运行时精化定理（`vgr_runtime_pass_refines_kernel_viability` 185L）、事后背书不可能墙、退出-发声反馈。 | 两处已知实质缺陷：① 刹车 `quorumRevoke` 不可达（遗留至 [CoAlignment.lean](../../../formal/Dao/Alignment/Theory/CoAlignment.lean)）；② `PrivateMonitoringBayesianCoGov.lean:278` 把 `3c < n` 算术包装为 `c < n` 激励保证。 | `harvest` |
| `lean-pre-generative-viability-and-open-ontology` | `GenerativeViability` + `ScaleIrreducibility` + `OpenOntology` + `OpenConcern` + `OverlappingBoundaries` + `OpenFrontier` + `FrontierB` + `OpenCarrier{Emergence,Identity}` + `BipolarOpenTower{,Continuous}`（11 包） | 116f / 59,452L / 1,695 thm | 催化层级近似比特下界、抑制性停顿换余量（204L）、多尺度接口损耗。 | 11 套重叠分类学并行堆叠；配套 `scale-irreducibility-lab` 因自身参数无可行解 0/40 失败。 | `archive_ref` |
| `lean-pre-complexity-and-oversight-barriers` | `PnPFrontierBridge` + `ComplexityBarriers` + `OverlapGapGluing` + `PolyTimeOversight` + `CompositionalDepth` + `ComputationalArrow` + `{Crypto,InfoTheory,Probability,Cat}Closure`（10 包） | 63f / 42,570L / 1,903 thm | BGS 相对化、PHP 证明复杂度、Hoeffding 冻结界、多项式监督壁垒与重叠间隙黏合。 | 「P vs NP 前沿桥」「四域闭合」命名过度宏大；仅边缘挂载 `OperationalSpace`。 | `harvest` |
| `lean-pre-learning-extensions-and-internal-models` | `NeuralCognitiveDynamics` + `FiniteSampleNonlinearDiscovery` + `MovingFeatureCone` + `ResourceSpectrum` + `ScaleRenormalization` + `CrossScaleUnification` + `ProbabilisticLearning` + `LinearInternalModel` + `RobustInternalModelStability` + `ContinuousConceptEmergence` + `EndogenousDiscovery` + `TransitionEscape` + `AlgebraicCancellation` + `StructuralRecurrence`（14 包） | 84f / 39,013L / 1,355 thm | 3-XOR 零线性梯度壁垒（211L）、Welch 拥挤界（136L）、漂移速率跑赢谱隙（127L）、2×2 特征锥 Schur 约化、鲁棒内模型。 | 14 个零散小包碎片化严重；部分「认知/概念涌现」夸大低维模型外推力。 | `harvest` |
| `lean-pre-unification-and-meta-architecture` | `UnificationFrontiers`（含 `UF2` `DynamicCutCore.lean` 732L）+ `MetamathematicalMinimalBasis` + `ExchangeLawRepresentation`（`EXR1`）+ `TransitionGluingSplit` + `RemainingFormalClosures` + `Tier1UnifiedSpine` + `NativeStructuralBridges` + `StructuralBasis` + `ProjectionAudit` + `BoundaryCalculus` + `SeeingTheWay`（11 包） | 71f / 36,530L / 1,379 thm | **`UF2` `DynamicCutCore.lean`**（四柱反演必要性探索）与 **`EXR1` 六大障碍墙**——切仓后 `formal/Dao/` 缺失的关键拼图。 | 11 个「大统一」门面叠床架屋、概念命名反复翻新；仅应定向摘取 `DynamicCutCore` 与 `EXR1`。 | `harvest` |
| `lean-pre-wen-grammar-and-language-dynamics` | `DaoliGrammar` + `WorldModelLanguage` + `WenLi` + `WenLiAbduce` + `DaoliL2` + `CompilerTarget` + `LightweightRuntimeTheory` + `MultiLevelCodes` + `SymbolicFlow` + `CharacterPolymorphism` + `LanguageEmergenceGrounding` + `LivingLanguageDynamics` + `CorpusCoevolution`（13 包） | 117f / 54,083L / 2,294 thm | `WorldModelLanguage` 锚定直通防秩塌缩（178L）、`MultiLevelCodes` 组合编码阈值与同音棘轮。 | `CGG4` 证伪古汉语单映射绝对主义（62.5% 分歧、76.6% 逃逸舱口）；多数文法设计已被 `HEAD:wen/` 4.0 替代。 | `archive_ref` |
| `lean-pre-becoming-midtier-developments` | `Becoming/` 非母核 604 文件 + `RenewalBridge`（13f） | 617f / 484,617L / 28,319 thm | 独创前提独立性账本（`World.independent`）、`WhatLasts`、`EncounterEntry`、`PremiseRecognition`。 | `08-METHOD.md#known-results` 坦承多数中心结果为近定义或重写；444 中层 + 106 孤立模块极其臃肿。 | `archive_ref` |
| `lean-pre-palomar-facade` | `palomar/{Challenge,Solution}.lean` + `BecomingPalomarFacade` + `becoming-spec{,-check}` | 11f / 2,469L / 154 thm / 38 题干 sorry | 优秀的外部盲审解耦架构设计。 | 归档版含无记忆 `ReadsShare` 漏洞（已在 `refs/salvage/37papers-remediated-20261210` 修复）；`enable_nanoda: false` 且无人审。 | `archive_ref` |
| `lean-pre-salvage-wen-fib-taxonomy` | `refs/salvage/20261210-pre-v1-0505`：`wen-fib-taxonomy`（`WENFIB2`） | 4f / 667L / 35 thm | 简洁无 `sorry` 的《文》四纤维法分类与铁链案例（未入 `archive/v1-final` 亦未入 `HEAD`）。 | 已被 `HEAD:wen/` 后续架构绕过；仅作抢救区备查。 | `archive_ref` |

---

### 2.3 `C` 级：阶段脚手架 / 已被上位替代（5 项 · 留档备查，切勿再投入）

| ID | 覆盖范围 | 规模 | 历史定位与替代去向 | 处置 |
|---|---|---|---|---|
| `lean-pre-inquiry-root-and-deeper` | `inquiry-root`（341f）、`deeper`（95f）、`systems-complexity`（85f）、`mathematical-abstraction`（107f）、`lean/history/`（271f）、`ecological-selection/Driver.lean` 等 | 986f / 286,564L / 18,987 thm | 9–10 月第一代构造脚手架与历史迁移快照；已被 `Becoming.Kernel` 与 `formal/Dao/Core/` 上位覆盖。 | `archive_ref` |
| `lean-pre-universal-ethics-corpus` | `universal-ethics/` 全部验证子套（剔除 D 级 `GoalFormationRevision.lean`） | 345f / 75,102L / 5,043 thm | Nov 9「伦理转向」前试图推出普遍伦理的早期尝试；转向后已被 `EvaluativeIndependence`（独⊭）上位替代。 | `archive_ref` |
| `lean-pre-shared-renewal-and-market` | `experiments/shared-renewal-capability/`（609f）+ `experiments/market-generativity/`（108f） | 717f / 215,266L / 16,414 thm | 约定模型组合算例库。**单点特例明珠：** `market-generativity/meta-attractor/RecursiveSelection.lean:285-369`（`delayed_escape_budget`/`one_round_closes_budget`）是一颗清晰搞懂「延误一轮即永闭出口」的真动力学构造。 | `archive_ref` |
| `lean-pre-process-research-scratch` | `_process/research/2026-10-05-generative-foundation-review/`（762f） | 762f / 412,896L / 27,177 thm | 10–11 月根基复审落地前草稿、合并树与探针；有效结论均已进库，切仓清理高度正确。 | `archive_ref` |
| `lean-pre-external-sources-and-misc` | `sources/ai-formal-proofs-2026`（51f/43 sorry）、`sources/20-codex-*`（20f）、`drafts/`、`tools/` 及 8 个小实验附带 Lean | 136f / 34,406L / 1,175 thm / 47 sorry | 外部公开难题基准题干、原始会话记录与局部实验核验脚本。 | `archive_ref` |

---

### 2.4 `D` 级：红牌禁区（4 项 · 过家家 / 预设结论 / 被现实证伪 · 禁止重踩）

| ID | 精确路径与锚点 | 规模 | 源码核验暴露的致命病灶（防怀旧反例！） | 处置 |
|---|---|---|---|---|
| `lean-pre-deadend-jt-page-curve` | `archive/v1-final:...cfp9-analytic-quantum-frontiers/CFP9AnalyticFrontiers/NonPerturbative2DJTAndPageCurve.lean:114-168` | 1f / 892L / 54 thm | 直接定义 `jtTotalBHBound := S₀ + phi_h/(4G) + s_qes` 与线性函数 `hawkingSaddleEntropy t := S_rad0 + alpha_H * t`，用 `ring`/`linarith` 算两直线交点却冠名「非微扰 2D JT 引力与 Page 曲线」。 | `freeze_retire` |
| `lean-pre-deadend-sd6-sd9-reflexive-game` | `archive/v1-final:...reflexive-epistemic-game/`（`LoopUnificationAndNucleation.lean:233,338,1288`、`RelationalReversalOfInstrumentalConvergence.lean:288,337`、`InstrumentalConvergenceAndMindFormation.lean:168`） | 18f / 13,966L / 361 thm | **`SD6`–`SD9` 系统性过家家：** `grandLoopDynamicsLaw:1288` 直接忽略两个入参合取 4 个静态见证；`nucleationStep:233` 硬编码护盾恒真与质量递增；`mutualExceedsCollapsed:337` 直接用 `3 < 6` 推出关系逆转；SD8 Bellman 推导已被 [ArchiveScope.lean](../../explorations/direction-review-20261216/formation-of-concern/ArchiveScope.lean) L233 `bellmanCounter` 揭穿暗含既有奖励。 | `freeze_retire` |
| `lean-pre-deadend-goal-formation-decide-toys` | `archive/v1-final:...universal-ethics/generative-capacity/GoalFormationRevision.lean:433-465` | 1f / 487L / 43 thm | **反怀旧重锤：** L433–465 每一条被后世误赞为「系统智慧」的定理（如 `unchanged_selection_exhausts_revised_practice`）实为硬编码有限状态机上的 1 行 `:= by decide`——证明 `by decide` 玩具模式早在十月就已埋根。 | `freeze_retire` |
| `lean-pre-deadend-affect-cognition-mind-toys` | `AffectiveAttractors`、`CognitiveAttractors`、`InterconnectedBecoming`、`SocietalAllostasis`、`EvolutionaryWay`、`ImmanentChain`、`HarmonyAesthetics`、`AestheticCognitionMirror`、`AestheticMirror{Deepening,HA4}`、`ProtoValenceGenesis`、`NeuroBoundaryBridges`、`MindGenesisChain`、`LivingMindMap`（14 包） | 58f / 29,291L / 909 thm | 离散状态机/低维 ODE 自我回声室：配套合成实验打出 10/10，却在 `EMP1-E3` 面对真实人类皮肤电（SCR）与瞳孔盲测数据时 **`0/5 DEFEATED`（v3 `2/2 VOID`）**。严禁再用有限玩具吸引子冒充人类心智或神经定律。 | `freeze_retire` |

---

## 三、跨领域桥接解剖：哪些连接真正承重，哪些只是「尾章盖章」或词汇重命名？

对 `archive/v1-final` 全部 `179` 个活跃 Lean 包（剔除 `history/`）执行静态导入图 + 符号出现行号扫描后，揭示了极其清晰的三层连接结构：

### 3.1 叙事/词汇级桥接（**非承重演绎桥**）
- 早期根概念 `Becoming.Grammar`（`缘`/`类`）与 `Becoming.Continuation`（`«续»`）在整个外围库中仅分别被 **9 个 / 8 个** 包导入。
- 这与 `archive/v1-final:theories/becoming/chapters/08-METHOD.md#what-would-defeat-the-reading` 自己的诚实自查完全吻合：在 75 条通向守恒、更新、阈值与自由能的核心桥接定理中，**0 条触及「续」，74 条未触及任何语法常量**。「按类延续」提供了统一发问框架，但并非推导物理或机器学习定理的公理源泉。

### 3.2 「尾章防火墙盖章」（**系统性认识论卫生，非数学推导桥**）
- 表面上，`133 / 179` 个包导入了 `Becoming.*`，前三名分别是 `Becoming.Kernel.Modal`（99 包）、`Becoming.FinitePrefixFirewall`（66 包）、`Becoming.EvaluativeIndependence`（57 包）。
- **但逐行代码审计揭示了一个关键真相：** 在大批物理、统计学习与机制设计大文件中，`Becoming.*` 仅出现在**文件最后 3%–7% 的尾章**，用于给独立完成的 Mathlib 定理补盖 `验 ⊭`（有限前缀不可证永安）或 `独 ⊭`（动力学不蕴含规范）的边界印章：
  - `PowersTypeIIIFactors.lean`（3,643L）：`Becoming.Kernel.Modal` 仅在 **L3470 与 L3627** 出现；前 3,450 行是完全独立的算子代数。
  - `BayesianBriberyMechanism.lean`（2,421L）：`Becoming.*` 仅在 **L2344**（最后 77 行）出现；主体是独立 Myerson/BBM 机制设计。
  - `FourDimAndSyntheticTCD.lean`（1,019L）：`Becoming.Kernel.Modal.ParamIndep` 仅在 **L722 与 L1002** 出现。
  - `InformationTheoreticCMI.lean`（1,352L）与 `QuantumL3.lean`（1,123L）：**0 处** `Becoming.*` 导入。
- **诚实判断：** 这种「尾章防火墙」体现了极佳的系统性克制（防止任何单域定理被过度解释为规范性结论或永安证书），但它**不是**「用统一母律推出物理与 ML」的证明证据。

### 3.3 六座真正承重的跨领域数学与工程桥（及切仓后的存亡状态）

| # | 承重桥接 | 源码级实证依据（非尾章装饰） | `v1.0` 切仓后状态 |
|---|---|---|---|
| **桥 1** | **L1 零公理计数 ↔ L2 实数变分自由能** | `free-energy/FreeEnergyReals.lean` 全文 **105 处 `Becoming.*` 引用**：直接对 0 公理 `Becoming.FreeEnergyCounting.bound` 取 `Real.log` 导出 Gibbs 变分自由能不等式，并将极小化者直接等同于 `Becoming.ConditionalWeights.posterior`。 | **已切断**（整包留在 `archive/v1-final`） |
| **桥 2** | **L1 零公理打散墙 ↔ L2 VC/Rademacher 统计学习** | `statistical-learning-bounds/StatisticalLearningBounds/VCRademacher.lean:1157-1267`（21 处引用）：将 Mathlib Sauer–Shelah 引理实质桥接至 `Becoming.FreeMass.shattering_wall`，从核内打散壁垒直接还原精确 `1/4` 风险下界。 | **已切断**（整包留在 `archive/v1-final`） |
| **桥 3** | **L1 模态 `FiberSplit` ↔ 压缩溢出与缩放反泛化（↔ GPU Grokking）** | `compression-spillover/CompressionSpillover/FiberSpilloverGenesis.lean` 全文以 `Becoming.Kernel.Modal.merged_reads_alike`、`EvaluativeIndependence.ScopeLt` 与 `Boundaries.StandpointInvariant` 为**核心证明引擎**推出有限容量溢出与扩容反泛化，并由 `EMP1-E2c` GPU 实验闭环验证。 | **部分留存**（精简推论留在 [Mechanistic.lean](../../../formal/Dao/Alignment/Bridges/Mechanistic.lean)，完整 4 相模型留在归档） |
| **桥 4** | **L1 核心评估/基范数分析轮毂 ↔ L3 量子算子与 Lorentz 几何** | `quantum-operator-layer/QuantumOperatorLayer/EvaluativeFirewallBridge.lean`（**92 处 `Becoming.*` 引用**）将 `EvaluativeIndependence` 抬升到非交换 Kraus 通道；同时 `OperationalSpace`/`ProbabilityCore`/`ObservationalChannels` 构成 **68 条跨领域导入边**（对齐 25、量子 20、学习 13、复杂度 6、生命热力学 5、时空 4，例如 `realRadarDistToDistinguishability` 直接将 Sormani–Vega 雷达距离映入 `OperationalSpace.Distinguishability`）。 | **物理/量子/热力学/复杂度侧已切断**；仅对齐与学习侧通过 [Operational.lean](../../../formal/Dao/Analysis/Geometry/BaseNorm.lean) 留存 |
| **桥 5** | **L1 存续核 `Closed`/`Gfp` ↔ 内生范围演化、APS 治理与运行时精化** | `item12-scope-phase-boundary/Item12ScopePhaseBoundary/EndogenousCouplingEvolution.lean`（从 L156 起全篇实例化 `Modal.Closed`/`Gfp`/`ReachesAlong`）、`ConstructiveSynthesis/APSSelfGeneration` 与 `CoAlignmentGrandUnification`（`vgr_runtime_pass_refines_kernel_viability`）把内核存续不动点真正连到多主体博弈与运行时守卫精化。 | **核心留存**（精炼入 `formal/Dao/Alignment/` 与 [Synthesis.lean](../../../formal/Dao/Analysis/Decision/SequentialDetection.lean)，Item 12 连续层与 APS 完整层留归档） |
| **桥 6** | **双防火墙（`验 ⊭`/`独 ⊭`）+ 随时 Ville 鞅 ↔ 《文》与实证审计闭环** | `Becoming.FinitePrefixFirewall` + `daoli-wasm/wen-equivalence`（96f 66.8k LOC）+ `tools/daoli.py audit-trajectory`（精确分数 Ville e-process 与四桶台账 `NEVER_CERTIFIED_BY_FINITE_LOGS`）贯通了形式证明、语言执行器与所有 GPU/生物实证脚本。 | **完整留存**（核心进 `formal/Dao/Core/`、`wen/`、`mirror/` 与 `empirical/`） |

---

## 四、按需唤醒与定向提炼指南（零污染只读操作）

如后续需要从 `archive/v1-final` 定向回收某一 `A` 级数学珍珠（强烈建议**单模块/单定理带着明确前提边界移植**，绝不要整仓恢复 49,176 文件或混入同目录 `B`/`D` 级文件），请严格使用只读 git 命令检视与摘取：

```bash
# 1. 核对旧实验室工具链与 Mathlib 锁定版本（与当前 HEAD Lean 4 版本比对后再决定是否迁移语法）
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/periphery-manifest.json | head -n 12
# -> toolchain: leanprover/lean4:v4.30.0-rc2
# -> mathlib_revision: ea11ccc0c5c7c4c562742e918fe2e0b2814a58aa

# 2. 按需只读查看首选 A 级提炼候选（对齐 & 学习主线优先级最高）
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/statistical-learning-bounds/StatisticalLearningBounds/InformationTheoreticCMI.lean | head -n 80
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/alignment-deep-frontiers/AlignmentDeepFrontiers/BayesianBriberyMechanism.lean | head -n 80
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/constructive-synthesis/ConstructiveSynthesis/APSSelfGenerationTheory.lean | head -n 80
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/free-energy/FreeEnergyReals.lean | head -n 80
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/unification-frontiers/UnificationFrontiers/DynamicCutCore.lean | head -n 80
git show archive/v1-final:experiments/market-generativity/meta-attractor/RecursiveSelection.lean | sed -n '280,375p'

# 3. 物理 / 量子 / 逻辑高地（仅当明确重启对应研究支线时提取；注意剥离同目录 D 级文件！）
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/umegaki-dpi/UmegakiDPI/Core.lean | head -n 80
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/quantum-uniqueness/QuantumUniqueness/BoxworldDynamicalTriviality.lean | head -n 80
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/lorentzian-spacetime-gravity/LorentzianSpacetimeGravity/PalatiniVariation.lean | head -n 80
git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/daoli-ucic-metatheory/DaoliUCIC/AczelModel.lean | head -n 80

# 4. 查看两个唯一抢救区补丁（切勿遗漏修复后的 palomar 与 WENFIB2）
git show refs/salvage/37papers-remediated-20261210:palomar/Challenge.lean
git show refs/salvage/20261210-pre-v1-0505:experiments/integrated-correction/general-framework/generative-basis/lean/wen-fib-taxonomy/WenFibTaxonomy/Taxonomy.lean | head -n 80
```

### 提炼排序建议（紧扣 `AGENTS.md` 当前 Alignment 第一目标）
1. **第一梯队（直接补强对齐与学习主干）：** `AlignmentDeepFrontiers`（Myerson/BBM 防贿墙、Ely–Välimäki 无信念共治）→ `ConstructiveSynthesis`（APS 自生成与民间定理）→ `StatisticalLearningBounds`（Steinke–Zakynthinou CMI、HRS 非凸 SGD 稳定性、Tarzanagh Attention-SVM KKT、VCRademacher↔`FreeMass` 桥）→ `UnificationFrontiers/DynamicCutCore`（补齐 `formal/Dao/` 缺失的四柱反演）→ `FreeEnergyReals`（恢复最干净的 L1↔L2 计数-实数桥）。
2. **第二梯队（按需在独立支线启用，绝不塞进 `formal/Dao/Core/`）：** `DaoliUCIC`（如需为《文》内核补全自洽元理论）、`UmegakiDPI` + `QuantumOperatorLayer` + `Boxworld`/`Renou`/`PowersTypeIII` + `PalatiniVariation`（如需重启物理/量子支线）、`KRWComposition`（如需深挖线路下界）。
3. **永久禁区（绝不唤醒）：** 全部 4 项 `D` 级红牌条目（`NonPerturbative2DJTAndPageCurve`、`ReflexiveEpistemicGame` SD6–SD9、`GoalFormationRevision.lean:433-465`、`LivingMindMap`/心智吸引子 14 包）。
