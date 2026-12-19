# Wen Atlas Coverage Report

## Summary

- Leaf Lean modules covered: **113/113**
- Dynamics catalog entries: **208** (mapped: **199**, `unmapped_yet`: **9**)
- Lean anchors verified: **958/958**
- Glyphs: **425** | Senses: **1736** | Compounds: **84** | Specimens: **15**
- Edges: intra **1727**, inter **794**, sense→dynamic **756**, dynamic_relations **331** (isolated dynamics: **0**)
- **Combined Precision Coverage**: **105/208** total (**105/203** non-Wasm) — `exact_primitive` senses: **105**, `exact_combinator` compounds: **0**

## Dynamic Relations Graph (`dynamic_relations.json`)

- Total edges: **331** | Isolated dynamics (degree 0): **0**
- By type: `refines` **76**, `instantiates` **55**, `lifts_to` **97**, `dual_of` **9**, `obstructs` **5**, `composes_with` **86**, `counter_regime_of` **3**
- By evidence: `lean_refines` **75**, `lean_import` **172**, `xmod_spine` **55**, `math_dual` **29**

## Coverage by Rank

| Rank | Dynamics | Mapped | `unmapped_yet` |
|---|---:|---:|---:|
| Core | 85 | 83 | 2 |
| Analysis | 36 | 36 | 0 |
| Learning | 22 | 22 | 0 |
| Alignment | 54 | 48 | 6 |
| CrossRank | 11 | 10 | 1 |

## Topology & Purity Metrics

- `shift_derives` edges: **225** vs senses with non-`none` `shifts_allowed`: **269**
- `inter_glyph` degree histogram: `0-deg` **0**, `1-deg` **0**, `2+-deg` **425** | bare-char endpoints: **0**
  - 0-degree glyphs: none
- `H0` coverage: with `H0` **422** / `h0_exempt` **3** / missing `H0` **0**
  - Missing `H0` glyphs: none
- Specimen CJK purity (outside `「…」` & numerals): **0** missing char(s)
  - Missing chars: none

## Leaf Module Coverage

| Module | Rank | Axiom Tier | Dynamics | Mapped Senses |
|---|---|---|---|---:|
| `Dao.Alignment.BrakeReview` | Alignment | `zero` | `D-ALN-015` | 3 |
| `Dao.Alignment.CoAlignment` | Alignment | `zero` | `D-ALN-013`, `D-ALN-014`, `D-ALN-043`, `D-ALN-044`, `D-ALN-045`, `D-XMOD-009`, `D-XMOD-010` | 37 |
| `Dao.Alignment.CoGovernance` | Alignment | `mathlib` | `D-ALN-016` | 3 |
| `Dao.Alignment.CompoundingLockIn` | Alignment | `zero` | `D-ALN-004`, `D-XMOD-009` | 18 |
| `Dao.Alignment.DecentralizedPersistence` | Alignment | `zero` | `D-ALN-017` | 3 |
| `Dao.Alignment.DistinctionGenesis` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.EndogenousLockIn` | Alignment | `zero` | `D-ALN-005` | 3 |
| `Dao.Alignment.ExtractorRefinement` | Alignment | `zero` | `D-ALN-028`, `D-XMOD-010` | 8 |
| `Dao.Alignment.FollowableHarmony` | Alignment | `zero` | `D-ALN-018`, `D-XMOD-009` | 18 |
| `Dao.Alignment.GatedRuntime` | Alignment | `zero` | `D-ALN-019` | 2 |
| `Dao.Alignment.Mechanistic` | Alignment | `mathlib` | `D-ALN-035`, `D-ALN-039`, `D-ALN-040`, `D-ALN-041`, `D-ALN-042`, `D-XMOD-007` | 17 |
| `Dao.Alignment.MultiAgentCoSelection` | Alignment | `zero` | `D-ALN-020` | 2 |
| `Dao.Alignment.MultiSeasonRegen` | Alignment | `zero` | `D-ALN-006` | 7 |
| `Dao.Alignment.OssCommitSplitBridge` | Alignment | `zero` | `D-ALN-038`, `D-XMOD-008` | 5 |
| `Dao.Alignment.ProjectedReport` | Alignment | `mathlib` | `D-ALN-003` | 3 |
| `Dao.Alignment.RealHarmSplitBridge` | Alignment | `zero` | `D-ALN-037`, `D-XMOD-008` | 5 |
| `Dao.Alignment.Refinement` | Alignment | `zero` | `D-ALN-024`, `D-ALN-025`, `D-XMOD-010` | 8 |
| `Dao.Alignment.ReflectiveAgency` | Alignment | `mathlib` | `D-ALN-034` | 6 |
| `Dao.Alignment.ShengshengBoundary` | Alignment | `zero` | `D-ALN-011`, `D-ALN-012` | 5 |
| `Dao.Alignment.ShengshengDynamics` | Alignment | `zero` | `D-ALN-009`, `D-ALN-010`, `D-ALN-052`, `D-ALN-053` | 13 |
| `Dao.Alignment.ShengshengSkeleton` | Alignment | `zero` | `D-ALN-007`, `D-ALN-008`, `D-ALN-050`, `D-ALN-051` | 13 |
| `Dao.Alignment.SovereignGovernance` | Alignment | `zero` | `D-ALN-021`, `D-ALN-022`, `D-ALN-046`, `D-ALN-047`, `D-ALN-048`, `D-ALN-049` | 16 |
| `Dao.Alignment.SovereignGovernanceExec` | Alignment | `zero` | `D-ALN-023` | 3 |
| `Dao.Alignment.TR2SplitBridge` | Alignment | `zero` | `D-ALN-036`, `D-XMOD-008` | 5 |
| `Dao.Alignment.TimelyObservation` | Alignment | `zero` | `D-ALN-001` | 4 |
| `Dao.Alignment.UnitFormation` | Alignment | `zero` | `D-ALN-054`, `D-XMOD-011` | 0 |
| `Dao.Alignment.VerdictKernel` | Alignment | `zero` | `D-ALN-026`, `D-ALN-027`, `D-XMOD-010` | 9 |
| `Dao.Alignment.VerifiedVerdictWasm` | Alignment | `zero` | `D-ALN-033`, `D-XMOD-010` | 4 |
| `Dao.Alignment.VerifiedVerdictWasmCuts` | Alignment | `zero` | `D-ALN-032` | 0 |
| `Dao.Alignment.VerifiedVerdictWasmScalars` | Alignment | `zero` | `D-ALN-031` | 0 |
| `Dao.Alignment.WasmCore` | Alignment | `zero` | `D-ALN-029`, `D-ALN-030` | 0 |
| `Dao.Analysis.ActionValue` | Analysis | `mathlib` | `D-ANAL-010` | 2 |
| `Dao.Analysis.AdaptiveQuotientRollout` | Analysis | `mathlib` | `D-ANAL-007` | 2 |
| `Dao.Analysis.AffineEnvelope` | Analysis | `mathlib` | `D-ANAL-001`, `D-XMOD-004` | 6 |
| `Dao.Analysis.Blackwell` | Analysis | `mathlib` | `D-ANAL-009` | 2 |
| `Dao.Analysis.CommutantDrain` | Analysis | `mathlib` | `D-ANAL-013` | 2 |
| `Dao.Analysis.Dynamics` | Analysis | `mathlib` | `D-ANAL-017`, `D-ANAL-033`, `D-ANAL-034`, `D-XMOD-004` | 14 |
| `Dao.Analysis.GeometricIncrement` | Analysis | `mathlib` | `D-ANAL-002` | 3 |
| `Dao.Analysis.Operational` | Analysis | `mathlib` | `D-ANAL-015`, `D-ANAL-016`, `D-ANAL-031`, `D-ANAL-032`, `D-XMOD-005` | 14 |
| `Dao.Analysis.OvershootEscape` | Analysis | `mathlib` | `D-ANAL-003` | 3 |
| `Dao.Analysis.ProbAdaptiveSync` | Analysis | `mathlib` | `D-ANAL-019` | 2 |
| `Dao.Analysis.Probability` | Analysis | `mathlib` | `D-ANAL-008`, `D-ANAL-023`, `D-ANAL-024`, `D-ANAL-025`, `D-ANAL-026`, `D-XMOD-005`, `D-XMOD-007` | 20 |
| `Dao.Analysis.ProbeControl` | Analysis | `mathlib` | `D-ANAL-011` | 2 |
| `Dao.Analysis.QuantitativeLift` | Analysis | `mathlib` | `D-ANAL-014`, `D-ANAL-035`, `D-ANAL-036` | 10 |
| `Dao.Analysis.QuantumExactSlice` | Analysis | `mathlib` | `D-ANAL-022` | 2 |
| `Dao.Analysis.QuotientLaw` | Analysis | `mathlib` | `D-ANAL-004` | 2 |
| `Dao.Analysis.QuotientRollout` | Analysis | `mathlib` | `D-ANAL-005` | 2 |
| `Dao.Analysis.RationalIntervalSlice` | Analysis | `mathlib` | `D-ANAL-020` | 2 |
| `Dao.Analysis.RationalStochasticSlice` | Analysis | `mathlib` | `D-ANAL-021` | 2 |
| `Dao.Analysis.ReadBudget` | Analysis | `mathlib` | `D-ANAL-012` | 4 |
| `Dao.Analysis.SurgicalQuotient` | Analysis | `mathlib` | `D-ANAL-006` | 2 |
| `Dao.Analysis.Synthesis` | Analysis | `mathlib` | `D-ANAL-018`, `D-ANAL-027`, `D-ANAL-028`, `D-ANAL-029`, `D-ANAL-030`, `D-XMOD-003`, `D-XMOD-007` | 22 |
| `Dao.Core.AdaptiveHorizons` | Core | `zero` | `D-CORE-012`, `D-CORE-013` | 8 |
| `Dao.Core.AdaptiveSerialSync` | Core | `zero` | `D-CORE-006` | 4 |
| `Dao.Core.Arithmetic` | Core | `zero` | `D-CORE-051` | 2 |
| `Dao.Core.AttentionAndCompression` | Core | `zero` | `D-CORE-022` | 4 |
| `Dao.Core.Boundaries` | Core | `zero` | `D-CORE-052`, `D-CORE-053`, `D-XMOD-001`, `D-XMOD-008`, `D-XMOD-009` | 59 |
| `Dao.Core.CausalCompression` | Core | `zero` | `D-CORE-023`, `D-XMOD-002` | 11 |
| `Dao.Core.CausalPosetAndFeedback` | Core | `zero` | `D-CORE-009`, `D-CORE-078`, `D-CORE-079`, `D-XMOD-006` | 32 |
| `Dao.Core.CommonReading` | Core | `zero` | `D-CORE-017` | 7 |
| `Dao.Core.Completion` | Core | `zero` | `D-CORE-011` | 4 |
| `Dao.Core.Composition` | Core | `zero` | `D-CORE-035`, `D-CORE-036`, `D-CORE-071`, `D-CORE-072`, `D-XMOD-004` | 20 |
| `Dao.Core.CompoundDynamics` | Core | `zero` | `D-CORE-034` | 3 |
| `Dao.Core.Continuation` | Core | `zero` | `D-CORE-002` | 5 |
| `Dao.Core.CoproductAndCovering` | Core | `zero` | `D-CORE-037`, `D-CORE-038`, `D-CORE-075`, `D-CORE-076`, `D-CORE-077` | 21 |
| `Dao.Core.CrossModelResourceControl` | Core | `zero` | `D-CORE-048` | 2 |
| `Dao.Core.CrossModelTransfer` | Core | `zero` | `D-CORE-047` | 2 |
| `Dao.Core.DifferentialRing` | Core | `zero` | `D-CORE-040` | 2 |
| `Dao.Core.DynamicWriteGraph` | Core | `zero` | `D-CORE-021` | 3 |
| `Dao.Core.FiniteLog` | Core | `zero` | `D-CORE-016`, `D-XMOD-001`, `D-XMOD-008` | 16 |
| `Dao.Core.GroupFactorization` | Core | `zero` | `D-CORE-039` | 2 |
| `Dao.Core.Guarantee` | Core | `zero` | `D-CORE-059` | 6 |
| `Dao.Core.Handoff` | Core | `zero` | `D-CORE-010` | 4 |
| `Dao.Core.ImpermanentBecoming` | Core | `zero` | `D-CORE-007`, `D-CORE-008` | 15 |
| `Dao.Core.IntersubjectiveField` | Core | `zero` | `D-CORE-049`, `D-CORE-050` | 5 |
| `Dao.Core.JointKernel` | Core | `zero` | `D-CORE-018`, `D-CORE-082`, `D-CORE-083`, `D-XMOD-001`, `D-XMOD-003` | 19 |
| `Dao.Core.LandedCatch` | Core | `zero` | `D-CORE-028` | 4 |
| `Dao.Core.LivingUnit` | Core | `zero` | `D-CORE-042` | 2 |
| `Dao.Core.LocalDependence` | Core | `zero` | `D-CORE-019` | 6 |
| `Dao.Core.LocalRegeneration` | Core | `zero` | `D-CORE-032` | 3 |
| `Dao.Core.LosableUnit` | Core | `zero` | `D-CORE-043` | 2 |
| `Dao.Core.MacroUnit` | Core | `zero` | `D-CORE-044` | 4 |
| `Dao.Core.MarginTransfer` | Core | `zero` | `D-CORE-027` | 4 |
| `Dao.Core.Meta` | Core | `zero` | `D-CORE-058` | 3 |
| `Dao.Core.NondetSerialSync` | Core | `zero` | `D-CORE-005` | 5 |
| `Dao.Core.NumberGenesis` | Core | `zero` | `D-CORE-084`, `D-XMOD-011` | 0 |
| `Dao.Core.Observation` | Core | `zero` | `D-CORE-014`, `D-CORE-015`, `D-CORE-060`, `D-CORE-061`, `D-CORE-062`, `D-CORE-063`, `D-CORE-064`, `D-XMOD-001`, `D-XMOD-002`, `D-XMOD-006` | 45 |
| `Dao.Core.Openness` | Core | `zero` | `D-CORE-054`, `D-CORE-080`, `D-CORE-081` | 17 |
| `Dao.Core.OperatorGenesis` | Core | `zero` | `D-CORE-024` | 3 |
| `Dao.Core.Persistence` | Core | `zero` | `D-CORE-025`, `D-CORE-026`, `D-CORE-065`, `D-CORE-066`, `D-CORE-067`, `D-CORE-068`, `D-XMOD-003` | 45 |
| `Dao.Core.ProbeCycle` | Core | `zero` | `D-CORE-033` | 3 |
| `Dao.Core.RepairEvidence` | Core | `zero` | `D-CORE-031` | 3 |
| `Dao.Core.ScaleObstructions` | Core | `zero` | `D-CORE-085`, `D-XMOD-011` | 0 |
| `Dao.Core.ScaleUnit` | Core | `zero` | `D-CORE-045`, `D-CORE-046`, `D-XMOD-002` | 11 |
| `Dao.Core.SelfReferenceBoundary` | Core | `zero` | `D-CORE-055` | 3 |
| `Dao.Core.SerialStream` | Core | `zero` | `D-CORE-004` | 5 |
| `Dao.Core.SituationOperator` | Core | `zero` | `D-CORE-056`, `D-CORE-057` | 13 |
| `Dao.Core.StorageEscape` | Core | `zero` | `D-CORE-030` | 5 |
| `Dao.Core.SurgicalIntervention` | Core | `zero` | `D-CORE-020`, `D-CORE-073`, `D-CORE-074`, `D-XMOD-002`, `D-XMOD-006` | 26 |
| `Dao.Core.TimeEnvelope` | Core | `zero` | `D-CORE-003`, `D-XMOD-004` | 9 |
| `Dao.Core.Unfolding` | Core | `zero` | `D-CORE-001`, `D-CORE-069`, `D-CORE-070` | 19 |
| `Dao.Core.Unit` | Core | `zero` | `D-CORE-041` | 2 |
| `Dao.Core.Witnesses` | Core | `zero` | `D-CORE-029` | 3 |
| `Dao.Learning.AttentionAndICL` | Learning | `mathlib` | `D-LRN-001`, `D-LRN-012`, `D-LRN-013`, `D-LRN-014` | 9 |
| `Dao.Learning.CausalReadout` | Learning | `mathlib` | `D-LRN-002` | 2 |
| `Dao.Learning.CompressionAndGrokking` | Learning | `mathlib` | `D-LRN-003`, `D-LRN-020`, `D-LRN-021`, `D-LRN-022` | 13 |
| `Dao.Learning.CompressionBridge` | Learning | `mathlib` | `D-LRN-004` | 2 |
| `Dao.Learning.MultiEigenvalueEoS` | Learning | `mathlib` | `D-LRN-005`, `D-LRN-015`, `D-LRN-016`, `D-LRN-017` | 9 |
| `Dao.Learning.QuarticFlatness` | Learning | `mathlib` | `D-LRN-006` | 2 |
| `Dao.Learning.RelationalGenesis` | Learning | `zero` | `D-LRN-007`, `D-LRN-008` | 4 |
| `Dao.Learning.ResidualAndNorm` | Learning | `mathlib` | `D-LRN-009` | 3 |
| `Dao.Learning.SuperpositionAndLoRA` | Learning | `mathlib` | `D-LRN-010`, `D-LRN-018`, `D-LRN-019` | 9 |
| `Dao.Learning.SurgicalReadout` | Learning | `mathlib` | `D-LRN-011` | 2 |

## `unmapped_yet` Dynamics (9)

| ID | Rank | Family | Title | Modules |
|---|---|---|---|---|
| `D-ALN-029` | Alignment | `06_governance_timing_harmony` | Wasm核与整数语义 | `Dao.Alignment.WasmCore` |
| `D-ALN-030` | Alignment | `06_governance_timing_harmony` | Wasm编码与ULEB段序 | `Dao.Alignment.WasmCore` |
| `D-ALN-031` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm标量层 | `Dao.Alignment.VerifiedVerdictWasmScalars` |
| `D-ALN-032` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm切面层 | `Dao.Alignment.VerifiedVerdictWasmCuts` |
| `D-ALN-033` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm顶层 | `Dao.Alignment.VerifiedVerdictWasm` |
| `D-ALN-054` | Alignment | `06_governance_timing_harmony` | 单元形成与库存投影桥 | `Dao.Alignment.UnitFormation` |
| `D-CORE-084` | Core | `03_dissipation_viability` | 从理生数与离散商数 | `Dao.Core.NumberGenesis` |
| `D-CORE-085` | Core | `03_dissipation_viability` | 尺度阻障与伪序反例 | `Dao.Core.ScaleObstructions` |
| `D-XMOD-011` | CrossRank | `03_dissipation_viability` | 从理生数与单位形成母律 | `Dao.Core.NumberGenesis`, `Dao.Core.ScaleObstructions`, `Dao.Alignment.UnitFormation` |
