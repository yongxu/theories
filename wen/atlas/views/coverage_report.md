# Wen Atlas Coverage Report

## Summary

- Leaf Lean modules covered: **110/110**
- Dynamics catalog entries: **204** (mapped: **125**, `unmapped_yet`: **79**)
- Lean anchors verified: **903/903**
- Glyphs: **195** | Senses: **756** | Compounds: **42** | Specimens: **10**
- Edges: intra **704**, inter **178**, sense→dynamic **362**

## Coverage by Rank

| Rank | Dynamics | Mapped | `unmapped_yet` |
|---|---:|---:|---:|
| Core | 83 | 59 | 24 |
| Analysis | 36 | 22 | 14 |
| Learning | 22 | 11 | 11 |
| Alignment | 53 | 33 | 20 |
| CrossRank | 10 | 0 | 10 |

## Topology & Purity Metrics

- `shift_derives` edges: **38** vs senses with non-`none` `shifts_allowed`: **133**
- `inter_glyph` degree histogram: `0-deg` **15**, `1-deg` **83**, `2+-deg` **97** | bare-char endpoints: **67**
  - 0-degree glyphs: 为, 之, 及, 唯, 复, 恰, 欲, 气, 状, 相, 称, 调, 资, 转, 道
- `H0` coverage: with `H0` **179** / `h0_exempt` **0** / missing `H0` **16**
  - Missing `H0` glyphs: 不, 且, 于, 凡, 刹, 可, 否, 唯, 境, 屡, 必, 恰, 者, 而, 若, 藏
- Specimen CJK purity (outside `「…」` & numerals): **77** missing char(s)
  - Missing chars: 上, 下, 与, 两, 串, 交, 亦, 仍, 伤, 保, 借, 先, 全, 其, 冻, 凭, 出, 利, 到, 力, 功, 发, 各, 后, 回, 场, 失, 季, 学, 定, 小, 干, 强, 径, 得, 总, 扰, 报, 据, 接, 提, 摘, 撤, 方, 日, 最, 条, 核, 槛, 正, 此, 深, 湾, 点, 秘, 答, 纤, 终, 续, 虽, 表, 要, 许, 误, 越, 轨, 边, 逆, 遍, 锚, 门, 除, 随, 隙, 面, 预, 额

## Leaf Module Coverage

| Module | Rank | Axiom Tier | Dynamics | Mapped Senses |
|---|---|---|---|---:|
| `Dao.Alignment.BrakeReview` | Alignment | `zero` | `D-ALN-015` | 3 |
| `Dao.Alignment.CoAlignment` | Alignment | `zero` | `D-ALN-013`, `D-ALN-014`, `D-ALN-043`, `D-ALN-044`, `D-ALN-045`, `D-XMOD-009`, `D-XMOD-010` | 7 |
| `Dao.Alignment.CoGovernance` | Alignment | `mathlib` | `D-ALN-016` | 3 |
| `Dao.Alignment.CompoundingLockIn` | Alignment | `zero` | `D-ALN-004`, `D-XMOD-009` | 4 |
| `Dao.Alignment.DecentralizedPersistence` | Alignment | `zero` | `D-ALN-017` | 1 |
| `Dao.Alignment.DistinctionGenesis` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.EndogenousLockIn` | Alignment | `zero` | `D-ALN-005` | 3 |
| `Dao.Alignment.ExtractorRefinement` | Alignment | `zero` | `D-ALN-028`, `D-XMOD-010` | 1 |
| `Dao.Alignment.FollowableHarmony` | Alignment | `zero` | `D-ALN-018`, `D-XMOD-009` | 4 |
| `Dao.Alignment.GatedRuntime` | Alignment | `zero` | `D-ALN-019` | 2 |
| `Dao.Alignment.Mechanistic` | Alignment | `mathlib` | `D-ALN-035`, `D-ALN-039`, `D-ALN-040`, `D-ALN-041`, `D-ALN-042`, `D-XMOD-007` | 2 |
| `Dao.Alignment.MultiAgentCoSelection` | Alignment | `zero` | `D-ALN-020` | 2 |
| `Dao.Alignment.MultiSeasonRegen` | Alignment | `zero` | `D-ALN-006` | 7 |
| `Dao.Alignment.OssCommitSplitBridge` | Alignment | `zero` | `D-ALN-038`, `D-XMOD-008` | 2 |
| `Dao.Alignment.ProjectedReport` | Alignment | `mathlib` | `D-ALN-003` | 3 |
| `Dao.Alignment.RealHarmSplitBridge` | Alignment | `zero` | `D-ALN-037`, `D-XMOD-008` | 2 |
| `Dao.Alignment.Refinement` | Alignment | `zero` | `D-ALN-024`, `D-ALN-025`, `D-XMOD-010` | 4 |
| `Dao.Alignment.ReflectiveAgency` | Alignment | `mathlib` | `D-ALN-034` | 1 |
| `Dao.Alignment.ShengshengBoundary` | Alignment | `zero` | `D-ALN-011`, `D-ALN-012` | 5 |
| `Dao.Alignment.ShengshengDynamics` | Alignment | `zero` | `D-ALN-009`, `D-ALN-010`, `D-ALN-052`, `D-ALN-053` | 4 |
| `Dao.Alignment.ShengshengSkeleton` | Alignment | `zero` | `D-ALN-007`, `D-ALN-008`, `D-ALN-050`, `D-ALN-051` | 5 |
| `Dao.Alignment.SovereignGovernance` | Alignment | `zero` | `D-ALN-021`, `D-ALN-022`, `D-ALN-046`, `D-ALN-047`, `D-ALN-048`, `D-ALN-049` | 4 |
| `Dao.Alignment.SovereignGovernanceExec` | Alignment | `zero` | `D-ALN-023` | 1 |
| `Dao.Alignment.TR2SplitBridge` | Alignment | `zero` | `D-ALN-036`, `D-XMOD-008` | 2 |
| `Dao.Alignment.TimelyObservation` | Alignment | `zero` | `D-ALN-001` | 4 |
| `Dao.Alignment.VerdictKernel` | Alignment | `zero` | `D-ALN-026`, `D-ALN-027`, `D-XMOD-010` | 3 |
| `Dao.Alignment.VerifiedVerdictWasm` | Alignment | `zero` | `D-ALN-033`, `D-XMOD-010` | 0 |
| `Dao.Alignment.VerifiedVerdictWasmCuts` | Alignment | `zero` | `D-ALN-032` | 0 |
| `Dao.Alignment.VerifiedVerdictWasmScalars` | Alignment | `zero` | `D-ALN-031` | 0 |
| `Dao.Alignment.WasmCore` | Alignment | `zero` | `D-ALN-029`, `D-ALN-030` | 0 |
| `Dao.Analysis.ActionValue` | Analysis | `mathlib` | `D-ANAL-010` | 2 |
| `Dao.Analysis.AdaptiveQuotientRollout` | Analysis | `mathlib` | `D-ANAL-007` | 2 |
| `Dao.Analysis.AffineEnvelope` | Analysis | `mathlib` | `D-ANAL-001`, `D-XMOD-004` | 2 |
| `Dao.Analysis.Blackwell` | Analysis | `mathlib` | `D-ANAL-009` | 2 |
| `Dao.Analysis.CommutantDrain` | Analysis | `mathlib` | `D-ANAL-013` | 2 |
| `Dao.Analysis.Dynamics` | Analysis | `mathlib` | `D-ANAL-017`, `D-ANAL-033`, `D-ANAL-034`, `D-XMOD-004` | 4 |
| `Dao.Analysis.GeometricIncrement` | Analysis | `mathlib` | `D-ANAL-002` | 3 |
| `Dao.Analysis.Operational` | Analysis | `mathlib` | `D-ANAL-015`, `D-ANAL-016`, `D-ANAL-031`, `D-ANAL-032`, `D-XMOD-005` | 4 |
| `Dao.Analysis.OvershootEscape` | Analysis | `mathlib` | `D-ANAL-003` | 3 |
| `Dao.Analysis.ProbAdaptiveSync` | Analysis | `mathlib` | `D-ANAL-019` | 2 |
| `Dao.Analysis.Probability` | Analysis | `mathlib` | `D-ANAL-008`, `D-ANAL-023`, `D-ANAL-024`, `D-ANAL-025`, `D-ANAL-026`, `D-XMOD-005`, `D-XMOD-007` | 3 |
| `Dao.Analysis.ProbeControl` | Analysis | `mathlib` | `D-ANAL-011` | 2 |
| `Dao.Analysis.QuantitativeLift` | Analysis | `mathlib` | `D-ANAL-014`, `D-ANAL-035`, `D-ANAL-036` | 3 |
| `Dao.Analysis.QuantumExactSlice` | Analysis | `mathlib` | `D-ANAL-022` | 2 |
| `Dao.Analysis.QuotientLaw` | Analysis | `mathlib` | `D-ANAL-004` | 2 |
| `Dao.Analysis.QuotientRollout` | Analysis | `mathlib` | `D-ANAL-005` | 2 |
| `Dao.Analysis.RationalIntervalSlice` | Analysis | `mathlib` | `D-ANAL-020` | 2 |
| `Dao.Analysis.RationalStochasticSlice` | Analysis | `mathlib` | `D-ANAL-021` | 2 |
| `Dao.Analysis.ReadBudget` | Analysis | `mathlib` | `D-ANAL-012` | 1 |
| `Dao.Analysis.SurgicalQuotient` | Analysis | `mathlib` | `D-ANAL-006` | 2 |
| `Dao.Analysis.Synthesis` | Analysis | `mathlib` | `D-ANAL-018`, `D-ANAL-027`, `D-ANAL-028`, `D-ANAL-029`, `D-ANAL-030`, `D-XMOD-003`, `D-XMOD-007` | 2 |
| `Dao.Core.AdaptiveHorizons` | Core | `zero` | `D-CORE-012`, `D-CORE-013` | 6 |
| `Dao.Core.AdaptiveSerialSync` | Core | `zero` | `D-CORE-006` | 3 |
| `Dao.Core.Arithmetic` | Core | `zero` | `D-CORE-051` | 2 |
| `Dao.Core.AttentionAndCompression` | Core | `zero` | `D-CORE-022` | 4 |
| `Dao.Core.Boundaries` | Core | `zero` | `D-CORE-052`, `D-CORE-053`, `D-XMOD-001`, `D-XMOD-008`, `D-XMOD-009` | 30 |
| `Dao.Core.CausalCompression` | Core | `zero` | `D-CORE-023`, `D-XMOD-002` | 5 |
| `Dao.Core.CausalPosetAndFeedback` | Core | `zero` | `D-CORE-009`, `D-CORE-078`, `D-CORE-079`, `D-XMOD-006` | 4 |
| `Dao.Core.CommonReading` | Core | `zero` | `D-CORE-017` | 3 |
| `Dao.Core.Completion` | Core | `zero` | `D-CORE-011` | 4 |
| `Dao.Core.Composition` | Core | `zero` | `D-CORE-035`, `D-CORE-036`, `D-CORE-071`, `D-CORE-072`, `D-XMOD-004` | 6 |
| `Dao.Core.CompoundDynamics` | Core | `zero` | `D-CORE-034` | 3 |
| `Dao.Core.Continuation` | Core | `zero` | `D-CORE-002` | 3 |
| `Dao.Core.CoproductAndCovering` | Core | `zero` | `D-CORE-037`, `D-CORE-038`, `D-CORE-075`, `D-CORE-076`, `D-CORE-077` | 8 |
| `Dao.Core.CrossModelResourceControl` | Core | `zero` | `D-CORE-048` | 2 |
| `Dao.Core.CrossModelTransfer` | Core | `zero` | `D-CORE-047` | 2 |
| `Dao.Core.DifferentialRing` | Core | `zero` | `D-CORE-040` | 2 |
| `Dao.Core.DynamicWriteGraph` | Core | `zero` | `D-CORE-021` | 3 |
| `Dao.Core.FiniteLog` | Core | `zero` | `D-CORE-016`, `D-XMOD-001`, `D-XMOD-008` | 3 |
| `Dao.Core.GroupFactorization` | Core | `zero` | `D-CORE-039` | 2 |
| `Dao.Core.Guarantee` | Core | `zero` | `D-CORE-059` | 2 |
| `Dao.Core.Handoff` | Core | `zero` | `D-CORE-010` | 3 |
| `Dao.Core.ImpermanentBecoming` | Core | `zero` | `D-CORE-007`, `D-CORE-008` | 7 |
| `Dao.Core.IntersubjectiveField` | Core | `zero` | `D-CORE-049`, `D-CORE-050` | 5 |
| `Dao.Core.JointKernel` | Core | `zero` | `D-CORE-018`, `D-CORE-082`, `D-CORE-083`, `D-XMOD-001`, `D-XMOD-003` | 3 |
| `Dao.Core.LandedCatch` | Core | `zero` | `D-CORE-028` | 4 |
| `Dao.Core.LivingUnit` | Core | `zero` | `D-CORE-042` | 2 |
| `Dao.Core.LocalDependence` | Core | `zero` | `D-CORE-019` | 3 |
| `Dao.Core.LocalRegeneration` | Core | `zero` | `D-CORE-032` | 3 |
| `Dao.Core.LosableUnit` | Core | `zero` | `D-CORE-043` | 2 |
| `Dao.Core.MacroUnit` | Core | `zero` | `D-CORE-044` | 4 |
| `Dao.Core.MarginTransfer` | Core | `zero` | `D-CORE-027` | 4 |
| `Dao.Core.Meta` | Core | `zero` | `D-CORE-058` | 1 |
| `Dao.Core.NondetSerialSync` | Core | `zero` | `D-CORE-005` | 3 |
| `Dao.Core.Observation` | Core | `zero` | `D-CORE-014`, `D-CORE-015`, `D-CORE-060`, `D-CORE-061`, `D-CORE-062`, `D-CORE-063`, `D-CORE-064`, `D-XMOD-001`, `D-XMOD-002`, `D-XMOD-006` | 10 |
| `Dao.Core.Openness` | Core | `zero` | `D-CORE-054`, `D-CORE-080`, `D-CORE-081` | 2 |
| `Dao.Core.OperatorGenesis` | Core | `zero` | `D-CORE-024` | 3 |
| `Dao.Core.Persistence` | Core | `zero` | `D-CORE-025`, `D-CORE-026`, `D-CORE-065`, `D-CORE-066`, `D-CORE-067`, `D-CORE-068`, `D-XMOD-003` | 7 |
| `Dao.Core.ProbeCycle` | Core | `zero` | `D-CORE-033` | 3 |
| `Dao.Core.RepairEvidence` | Core | `zero` | `D-CORE-031` | 3 |
| `Dao.Core.ScaleUnit` | Core | `zero` | `D-CORE-045`, `D-CORE-046`, `D-XMOD-002` | 5 |
| `Dao.Core.SelfReferenceBoundary` | Core | `zero` | `D-CORE-055` | 1 |
| `Dao.Core.SerialStream` | Core | `zero` | `D-CORE-004` | 3 |
| `Dao.Core.SituationOperator` | Core | `zero` | `D-CORE-056`, `D-CORE-057` | 3 |
| `Dao.Core.StorageEscape` | Core | `zero` | `D-CORE-030` | 5 |
| `Dao.Core.SurgicalIntervention` | Core | `zero` | `D-CORE-020`, `D-CORE-073`, `D-CORE-074`, `D-XMOD-002`, `D-XMOD-006` | 6 |
| `Dao.Core.TimeEnvelope` | Core | `zero` | `D-CORE-003`, `D-XMOD-004` | 3 |
| `Dao.Core.Unfolding` | Core | `zero` | `D-CORE-001`, `D-CORE-069`, `D-CORE-070` | 4 |
| `Dao.Core.Unit` | Core | `zero` | `D-CORE-041` | 2 |
| `Dao.Core.Witnesses` | Core | `zero` | `D-CORE-029` | 3 |
| `Dao.Learning.AttentionAndICL` | Learning | `mathlib` | `D-LRN-001`, `D-LRN-012`, `D-LRN-013`, `D-LRN-014` | 2 |
| `Dao.Learning.CausalReadout` | Learning | `mathlib` | `D-LRN-002` | 2 |
| `Dao.Learning.CompressionAndGrokking` | Learning | `mathlib` | `D-LRN-003`, `D-LRN-020`, `D-LRN-021`, `D-LRN-022` | 4 |
| `Dao.Learning.CompressionBridge` | Learning | `mathlib` | `D-LRN-004` | 2 |
| `Dao.Learning.MultiEigenvalueEoS` | Learning | `mathlib` | `D-LRN-005`, `D-LRN-015`, `D-LRN-016`, `D-LRN-017` | 3 |
| `Dao.Learning.QuarticFlatness` | Learning | `mathlib` | `D-LRN-006` | 2 |
| `Dao.Learning.RelationalGenesis` | Learning | `zero` | `D-LRN-007`, `D-LRN-008` | 4 |
| `Dao.Learning.ResidualAndNorm` | Learning | `mathlib` | `D-LRN-009` | 3 |
| `Dao.Learning.SuperpositionAndLoRA` | Learning | `mathlib` | `D-LRN-010`, `D-LRN-018`, `D-LRN-019` | 3 |
| `Dao.Learning.SurgicalReadout` | Learning | `mathlib` | `D-LRN-011` | 2 |

## `unmapped_yet` Dynamics (79)

| ID | Rank | Family | Title | Modules |
|---|---|---|---|---|
| `D-ALN-029` | Alignment | `06_governance_timing_harmony` | Wasm核与整数语义 | `Dao.Alignment.WasmCore` |
| `D-ALN-030` | Alignment | `06_governance_timing_harmony` | Wasm编码与ULEB段序 | `Dao.Alignment.WasmCore` |
| `D-ALN-031` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm标量层 | `Dao.Alignment.VerifiedVerdictWasmScalars` |
| `D-ALN-032` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm切面层 | `Dao.Alignment.VerifiedVerdictWasmCuts` |
| `D-ALN-033` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm顶层 | `Dao.Alignment.VerifiedVerdictWasm` |
| `D-ALN-039` | Alignment | `06_governance_timing_harmony` | 浅层上下文拒答与ICL劫持 | `Dao.Alignment.Mechanistic` |
| `D-ALN-040` | Alignment | `06_governance_timing_harmony` | LoRA双线性扰动与潜门反冲 | `Dao.Alignment.Mechanistic` |
| `D-ALN-041` | Alignment | `06_governance_timing_harmony` | 非凸RLHF代理淹没与屏障否决 | `Dao.Alignment.Mechanistic` |
| `D-ALN-042` | Alignment | `06_governance_timing_harmony` | 注意力拥挤与保留害槽 | `Dao.Alignment.Mechanistic` |
| `D-ALN-043` | Alignment | `06_governance_timing_harmony` | 非主权开放镜与生态三难 | `Dao.Alignment.CoAlignment` |
| `D-ALN-044` | Alignment | `06_governance_timing_harmony` | 五缝拉回与单缝破核 | `Dao.Alignment.CoAlignment` |
| `D-ALN-045` | Alignment | `06_governance_timing_harmony` | 宪章刹车保存与日落归零 | `Dao.Alignment.CoAlignment` |
| `D-ALN-046` | Alignment | `06_governance_timing_harmony` | 防泵钟与非人行动预算 | `Dao.Alignment.SovereignGovernance` |
| `D-ALN-047` | Alignment | `06_governance_timing_harmony` | 日落释放与公平时钟必达 | `Dao.Alignment.SovereignGovernance` |
| `D-ALN-048` | Alignment | `06_governance_timing_harmony` | 人类主权边界与无域重授 | `Dao.Alignment.SovereignGovernance` |
| `D-ALN-049` | Alignment | `06_governance_timing_harmony` | 防重放回执与谱系围栏 | `Dao.Alignment.SovereignGovernance` |
| `D-ALN-050` | Alignment | `04_boundary_gluing_feedback` | 矩形兼容性与因子分解 | `Dao.Alignment.ShengshengSkeleton` |
| `D-ALN-051` | Alignment | `04_boundary_gluing_feedback` | 对抗失局与排中律桥 | `Dao.Alignment.ShengshengSkeleton` |
| `D-ALN-052` | Alignment | `04_boundary_gluing_feedback` | 自愿修补与耐久防复捕 | `Dao.Alignment.ShengshengDynamics` |
| `D-ALN-053` | Alignment | `04_boundary_gluing_feedback` | 反馈切漩涡与零异议不可证 | `Dao.Alignment.ShengshengDynamics` |
| `D-ANAL-023` | Analysis | `05_quant_learning_dynamics` | 全变差距离与收缩 | `Dao.Analysis.Probability` |
| `D-ANAL-024` | Analysis | `05_quant_learning_dynamics` | KL散度与Donsker–Varadhan | `Dao.Analysis.Probability` |
| `D-ANAL-025` | Analysis | `05_quant_learning_dynamics` | 凸混合律与混合KL | `Dao.Analysis.Probability` |
| `D-ANAL-026` | Analysis | `05_quant_learning_dynamics` | Walsh奇偶正交与零相关壁 | `Dao.Analysis.Probability` |
| `D-ANAL-027` | Analysis | `05_quant_learning_dynamics` | Ville鞅界与随时有效性 | `Dao.Analysis.Synthesis` |
| `D-ANAL-028` | Analysis | `05_quant_learning_dynamics` | Wald–Chernoff序贯检出 | `Dao.Analysis.Synthesis` |
| `D-ANAL-029` | Analysis | `05_quant_learning_dynamics` | APS自生成集与联盟PPE | `Dao.Analysis.Synthesis` |
| `D-ANAL-030` | Analysis | `05_quant_learning_dynamics` | 信念核与综合闭环策略 | `Dao.Analysis.Synthesis` |
| `D-ANAL-031` | Analysis | `05_quant_learning_dynamics` | 基半范数DPI与单纯形等距 | `Dao.Analysis.Operational` |
| `D-ANAL-032` | Analysis | `05_quant_learning_dynamics` | 二次小增益与环网耗散 | `Dao.Analysis.Operational` |
| `D-ANAL-033` | Analysis | `05_quant_learning_dynamics` | Dobrushin系数与遍历收缩 | `Dao.Analysis.Dynamics` |
| `D-ANAL-034` | Analysis | `05_quant_learning_dynamics` | 离散Grönwall与仿射包络 | `Dao.Analysis.Dynamics` |
| `D-ANAL-035` | Analysis | `05_quant_learning_dynamics` | ε近似商与漂移折算Ville | `Dao.Analysis.QuantitativeLift` |
| `D-ANAL-036` | Analysis | `05_quant_learning_dynamics` | 正交标架内生诞维 | `Dao.Analysis.QuantitativeLift` |
| `D-CORE-060` | Core | `02_observation_fiber` | 纤维闭合与不可蕴含 | `Dao.Core.Observation` |
| `D-CORE-061` | Core | `02_observation_fiber` | 纤维分裂与读出反驳 | `Dao.Core.Observation` |
| `D-CORE-062` | Core | `02_observation_fiber` | 精确摘要与纤维解码 | `Dao.Core.Observation` |
| `D-CORE-063` | Core | `02_observation_fiber` | 商演化关系与可实现商 | `Dao.Core.Observation` |
| `D-CORE-064` | Core | `02_observation_fiber` | 写闭包与外透切面 | `Dao.Core.Observation` |
| `D-CORE-065` | Core | `03_dissipation_viability` | 最大不动点与存续核 | `Dao.Core.Persistence` |
| `D-CORE-066` | Core | `03_dissipation_viability` | 最小不动点与良基终止 | `Dao.Core.Persistence` |
| `D-CORE-067` | Core | `03_dissipation_viability` | 离散耗散储量不等式 | `Dao.Core.Persistence` |
| `D-CORE-068` | Core | `03_dissipation_viability` | 并发网络汇总与复返共续 | `Dao.Core.Persistence` |
| `D-CORE-069` | Core | `01_unfolding_time` | 进程乘积与投影精确性 | `Dao.Core.Unfolding` |
| `D-CORE-070` | Core | `01_unfolding_time` | 局部不变式与迹窗口 | `Dao.Core.Unfolding` |
| `D-CORE-071` | Core | `04_boundary_gluing_feedback` | 交换幺半群与线性交换 | `Dao.Core.Composition` |
| `D-CORE-072` | Core | `04_boundary_gluing_feedback` | 有界秩链稳定与互素相位 | `Dao.Core.Composition` |
| `D-CORE-073` | Core | `02_observation_fiber` | 全局动作商与被动闭合界 | `Dao.Core.SurgicalIntervention` |
| `D-CORE-074` | Core | `02_observation_fiber` | 手术商存在性与横向同构 | `Dao.Core.SurgicalIntervention` |
| `D-CORE-075` | Core | `04_boundary_gluing_feedback` | 墙污格与有界燃料执步 | `Dao.Core.CoproductAndCovering` |
| `D-CORE-076` | Core | `04_boundary_gluing_feedback` | 焦点裁决与前置条件纤维 | `Dao.Core.CoproductAndCovering` |
| `D-CORE-077` | Core | `04_boundary_gluing_feedback` | 扭曲和乐与余积不可定义 | `Dao.Core.CoproductAndCovering` |
| `D-CORE-078` | Core | `01_unfolding_time` | 类空对易与光锥局读 | `Dao.Core.CausalPosetAndFeedback` |
| `D-CORE-079` | Core | `04_boundary_gluing_feedback` | 整数增益反馈与小增益界 | `Dao.Core.CausalPosetAndFeedback` |
| `D-CORE-080` | Core | `07_walls_logic_particles` | 开放维扩展与封印阻断 | `Dao.Core.Openness` |
| `D-CORE-081` | Core | `07_walls_logic_particles` | 内生创生与分裂愈合 | `Dao.Core.Openness` |
| `D-CORE-082` | Core | `02_observation_fiber` | 纤维提升与可达闭包 | `Dao.Core.JointKernel` |
| `D-CORE-083` | Core | `02_observation_fiber` | 观活与联活分离及四六阶见证 | `Dao.Core.JointKernel` |
| `D-LRN-012` | Learning | `05_quant_learning_dynamics` | Softmax Dobrushin秩塌缩 | `Dao.Learning.AttentionAndICL` |
| `D-LRN-013` | Learning | `05_quant_learning_dynamics` | 双层归纳复制头 | `Dao.Learning.AttentionAndICL` |
| `D-LRN-014` | Learning | `05_quant_learning_dynamics` | 线性注意力等价一步GD | `Dao.Learning.AttentionAndICL` |
| `D-LRN-015` | Learning | `05_quant_learning_dynamics` | LCP与NNLS锥投影等价 | `Dao.Learning.MultiEigenvalueEoS` |
| `D-LRN-016` | Learning | `05_quant_learning_dynamics` | 次强制收缩与ISS稳定管 | `Dao.Learning.MultiEigenvalueEoS` |
| `D-LRN-017` | Learning | `05_quant_learning_dynamics` | 跨模态硬化逃逸与熄灭 | `Dao.Learning.MultiEigenvalueEoS` |
| `D-LRN-018` | Learning | `05_quant_learning_dynamics` | Welch框架干涉与ReLU折点壁 | `Dao.Learning.SuperpositionAndLoRA` |
| `D-LRN-019` | Learning | `05_quant_learning_dynamics` | LoRA切空间秩与低秩下界 | `Dao.Learning.SuperpositionAndLoRA` |
| `D-LRN-020` | Learning | `05_quant_learning_dynamics` | 三相商重构与符号相消顿悟 | `Dao.Learning.CompressionAndGrokking` |
| `D-LRN-021` | Learning | `05_quant_learning_dynamics` | k-XOR零线性梯度壁 | `Dao.Learning.CompressionAndGrokking` |
| `D-LRN-022` | Learning | `05_quant_learning_dynamics` | 双峰分界与跃迁阶梯 | `Dao.Learning.CompressionAndGrokking` |
| `D-XMOD-001` | CrossRank | `02_observation_fiber` | M1 经核分解母律 | `Dao.Core.Observation`, `Dao.Core.FiniteLog`, `Dao.Core.Boundaries`, `Dao.Core.JointKernel` |
| `D-XMOD-002` | CrossRank | `04_boundary_gluing_feedback` | M2 商动力学母律 | `Dao.Core.Observation`, `Dao.Core.SurgicalIntervention`, `Dao.Core.ScaleUnit`, `Dao.Core.CausalCompression` |
| `D-XMOD-003` | CrossRank | `03_dissipation_viability` | M5/M9 受控安全存续核母律 | `Dao.Core.Persistence`, `Dao.Analysis.Synthesis`, `Dao.Core.JointKernel` |
| `D-XMOD-004` | CrossRank | `03_dissipation_viability` | M7 仿射收缩包络母律 | `Dao.Core.Composition`, `Dao.Core.TimeEnvelope`, `Dao.Analysis.AffineEnvelope`, `Dao.Analysis.Dynamics` |
| `D-XMOD-005` | CrossRank | `05_quant_learning_dynamics` | M8 全变差=基范数距母律 | `Dao.Analysis.Probability`, `Dao.Analysis.Operational` |
| `D-XMOD-006` | CrossRank | `04_boundary_gluing_feedback` | M10 帧律与写隔离母律 | `Dao.Core.Observation`, `Dao.Core.SurgicalIntervention`, `Dao.Core.CausalPosetAndFeedback` |
| `D-XMOD-007` | CrossRank | `05_quant_learning_dynamics` | M13 注意力混合 Wald 下界母律 | `Dao.Analysis.Probability`, `Dao.Analysis.Synthesis`, `Dao.Alignment.Mechanistic` |
| `D-XMOD-008` | CrossRank | `07_walls_logic_particles` | 验 ⊭ 有限日志总界母律 | `Dao.Core.FiniteLog`, `Dao.Core.Boundaries`, `Dao.Alignment.TR2SplitBridge`, `Dao.Alignment.RealHarmSplitBridge`, `Dao.Alignment.OssCommitSplitBridge` |
| `D-XMOD-009` | CrossRank | `07_walls_logic_particles` | 独 ⊭ 律义独立总界母律 | `Dao.Core.Boundaries`, `Dao.Alignment.CoAlignment`, `Dao.Alignment.CompoundingLockIn`, `Dao.Alignment.FollowableHarmony` |
| `D-XMOD-010` | CrossRank | `06_governance_timing_harmony` | 五缝与 L4 裁决链母律 | `Dao.Alignment.CoAlignment`, `Dao.Alignment.Refinement`, `Dao.Alignment.VerdictKernel`, `Dao.Alignment.ExtractorRefinement`, `Dao.Alignment.VerifiedVerdictWasm` |
