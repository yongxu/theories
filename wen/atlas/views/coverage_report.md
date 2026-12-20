# Wen Atlas Coverage Report

## Summary

- Leaf Lean modules covered: **120/120**
- Dynamics catalog entries: **216** (mapped: **209**, `unmapped_yet`: **7**)
- Lean anchors verified: **1322/1322**
- Glyphs: **514** | Senses: **2110** | Compounds: **165** | Specimens: **20**
- L3 Laws: **36** (`law_formula` 31, `wall_law` 2, `instance_binding` 3) | L4 Lowering Contracts: **8** (`L4_machine_refinement` 5, `L4_meta_index` 3)
- Edges: intra **2154**, inter **1095**, sense→dynamic **1055**, dynamic_relations **361** (isolated dynamics: **0**)
- **L1+L2 Lexical Precision**: **172/216** total (**172/211** non-Wasm) — `exact_primitive` dynamics: **117**, `exact_combinator` dynamics: **89**

## 4-Layer Architectural Coverage (`L1–L4` Disjoint)

Precedence per dynamic: `L1_primitive` (`exact_primitive` Sense) → `L2_combinator` (`exact_combinator` Compound) → `L3_law` (`laws.json`) → `L4_contract` (`lowering_contracts.json`) → `unrepresented`.

| Layer | Dynamics | Share |
|---|---:|---:|
| `L1_primitive` | 117 | 54.2% |
| `L2_combinator` | 55 | 25.5% |
| `L3_law` | 36 | 16.7% |
| `L4_contract` | 8 | 3.7% |
| `unrepresented` | 0 | 0.0% |

## Dynamic Relations Graph (`dynamic_relations.json`)

- Total edges: **361** | Isolated dynamics (degree 0): **0**
- By type: `refines` **76**, `instantiates` **60**, `lifts_to` **103**, `dual_of` **8**, `obstructs` **6**, `composes_with` **105**, `counter_regime_of` **3**
- By evidence: `lean_refines` **75**, `lean_import` **195**, `xmod_spine` **60**, `math_dual` **31**

## Coverage by Rank

| Rank | Dynamics | Mapped | `unmapped_yet` |
|---|---:|---:|---:|
| Core | 91 | 90 | 1 |
| Analysis | 36 | 36 | 0 |
| Learning | 22 | 22 | 0 |
| Alignment | 55 | 49 | 6 |
| CrossRank | 12 | 12 | 0 |

## Topology & Purity Metrics

- `shift_derives` edges: **285** vs senses with non-`none` `shifts_allowed`: **337**
- `inter_glyph` degree histogram: `0-deg` **0**, `1-deg` **0**, `2+-deg` **514** | bare-char endpoints: **0**
  - 0-degree glyphs: none
- `H0` coverage: with `H0` **506** / `h0_exempt` **8** / missing `H0` **0**
  - Missing `H0` glyphs: none
- Specimen CJK purity (outside `「…」` & numerals): **0** missing char(s)
  - Missing chars: none
- L3 law CJK purity (`text` + `slots`, outside `「…」` & numerals): **0** missing char(s)
  - Missing chars: none

## Leaf Module Coverage

| Module | Rank | Axiom Tier | Dynamics | Mapped Senses |
|---|---|---|---|---:|
| `Dao.Alignment.BasisPullbacks` | Alignment | `zero` | `D-ALN-055` | 0 |
| `Dao.Alignment.BrakeReview` | Alignment | `zero` | `D-ALN-015` | 4 |
| `Dao.Alignment.CoAlignment` | Alignment | `zero` | `D-ALN-013`, `D-ALN-014`, `D-ALN-043`, `D-ALN-044`, `D-ALN-045`, `D-XMOD-009`, `D-XMOD-010` | 44 |
| `Dao.Alignment.CoGovernance` | Alignment | `mathlib` | `D-ALN-016` | 16 |
| `Dao.Alignment.CompoundingLockIn` | Alignment | `zero` | `D-ALN-004`, `D-XMOD-009` | 29 |
| `Dao.Alignment.DecentralizedPersistence` | Alignment | `zero` | `D-ALN-017` | 3 |
| `Dao.Alignment.DistinctionGenesis` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.EndogenousLockIn` | Alignment | `zero` | `D-ALN-005` | 3 |
| `Dao.Alignment.ExtractorRefinement` | Alignment | `zero` | `D-ALN-028`, `D-XMOD-010` | 8 |
| `Dao.Alignment.FollowableHarmony` | Alignment | `zero` | `D-ALN-018`, `D-XMOD-009` | 26 |
| `Dao.Alignment.GatedRuntime` | Alignment | `zero` | `D-ALN-019` | 2 |
| `Dao.Alignment.Mechanistic` | Alignment | `mathlib` | `D-ALN-035`, `D-ALN-039`, `D-ALN-040`, `D-ALN-041`, `D-ALN-042`, `D-XMOD-007` | 19 |
| `Dao.Alignment.MultiAgentCoSelection` | Alignment | `zero` | `D-ALN-020` | 2 |
| `Dao.Alignment.MultiSeasonRegen` | Alignment | `zero` | `D-ALN-006` | 12 |
| `Dao.Alignment.OssCommitSplitBridge` | Alignment | `zero` | `D-ALN-038`, `D-XMOD-008` | 5 |
| `Dao.Alignment.ProjectedReport` | Alignment | `mathlib` | `D-ALN-003` | 19 |
| `Dao.Alignment.RealHarmSplitBridge` | Alignment | `zero` | `D-ALN-037`, `D-XMOD-008` | 5 |
| `Dao.Alignment.Refinement` | Alignment | `zero` | `D-ALN-024`, `D-ALN-025`, `D-XMOD-010` | 18 |
| `Dao.Alignment.ReflectiveAgency` | Alignment | `mathlib` | `D-ALN-034` | 6 |
| `Dao.Alignment.ShengshengBoundary` | Alignment | `zero` | `D-ALN-011`, `D-ALN-012` | 5 |
| `Dao.Alignment.ShengshengDynamics` | Alignment | `zero` | `D-ALN-009`, `D-ALN-010`, `D-ALN-052`, `D-ALN-053` | 13 |
| `Dao.Alignment.ShengshengSkeleton` | Alignment | `zero` | `D-ALN-007`, `D-ALN-008`, `D-ALN-050`, `D-ALN-051` | 13 |
| `Dao.Alignment.SovereignGovernance` | Alignment | `zero` | `D-ALN-021`, `D-ALN-022`, `D-ALN-046`, `D-ALN-047`, `D-ALN-048`, `D-ALN-049` | 19 |
| `Dao.Alignment.SovereignGovernanceExec` | Alignment | `zero` | `D-ALN-023` | 3 |
| `Dao.Alignment.TR2SplitBridge` | Alignment | `zero` | `D-ALN-036`, `D-XMOD-008` | 5 |
| `Dao.Alignment.TimelyObservation` | Alignment | `zero` | `D-ALN-001` | 4 |
| `Dao.Alignment.UnitFormation` | Alignment | `zero` | `D-ALN-054`, `D-XMOD-011` | 29 |
| `Dao.Alignment.VerdictKernel` | Alignment | `zero` | `D-ALN-026`, `D-ALN-027`, `D-XMOD-010` | 9 |
| `Dao.Alignment.VerifiedVerdictWasm` | Alignment | `zero` | `D-ALN-033`, `D-XMOD-010` | 4 |
| `Dao.Alignment.VerifiedVerdictWasmCuts` | Alignment | `zero` | `D-ALN-032` | 0 |
| `Dao.Alignment.VerifiedVerdictWasmScalars` | Alignment | `zero` | `D-ALN-031` | 0 |
| `Dao.Alignment.WasmCore` | Alignment | `zero` | `D-ALN-029`, `D-ALN-030` | 0 |
| `Dao.Analysis.ActionValue` | Analysis | `mathlib` | `D-ANAL-010` | 2 |
| `Dao.Analysis.AdaptiveQuotientRollout` | Analysis | `mathlib` | `D-ANAL-007` | 2 |
| `Dao.Analysis.AffineEnvelope` | Analysis | `mathlib` | `D-ANAL-001`, `D-XMOD-004` | 7 |
| `Dao.Analysis.Blackwell` | Analysis | `mathlib` | `D-ANAL-009` | 2 |
| `Dao.Analysis.CommutantDrain` | Analysis | `mathlib` | `D-ANAL-013` | 2 |
| `Dao.Analysis.Dynamics` | Analysis | `mathlib` | `D-ANAL-017`, `D-ANAL-033`, `D-ANAL-034`, `D-XMOD-004` | 17 |
| `Dao.Analysis.GeometricIncrement` | Analysis | `mathlib` | `D-ANAL-002` | 3 |
| `Dao.Analysis.Operational` | Analysis | `mathlib` | `D-ANAL-015`, `D-ANAL-016`, `D-ANAL-031`, `D-ANAL-032`, `D-XMOD-005` | 16 |
| `Dao.Analysis.OvershootEscape` | Analysis | `mathlib` | `D-ANAL-003` | 6 |
| `Dao.Analysis.ProbAdaptiveSync` | Analysis | `mathlib` | `D-ANAL-019` | 2 |
| `Dao.Analysis.Probability` | Analysis | `mathlib` | `D-ANAL-008`, `D-ANAL-023`, `D-ANAL-024`, `D-ANAL-025`, `D-ANAL-026`, `D-XMOD-005`, `D-XMOD-007` | 27 |
| `Dao.Analysis.ProbeControl` | Analysis | `mathlib` | `D-ANAL-011` | 3 |
| `Dao.Analysis.QuantitativeLift` | Analysis | `mathlib` | `D-ANAL-014`, `D-ANAL-035`, `D-ANAL-036` | 12 |
| `Dao.Analysis.QuantumExactSlice` | Analysis | `mathlib` | `D-ANAL-022` | 3 |
| `Dao.Analysis.QuotientLaw` | Analysis | `mathlib` | `D-ANAL-004` | 2 |
| `Dao.Analysis.QuotientRollout` | Analysis | `mathlib` | `D-ANAL-005` | 3 |
| `Dao.Analysis.RationalIntervalSlice` | Analysis | `mathlib` | `D-ANAL-020` | 2 |
| `Dao.Analysis.RationalStochasticSlice` | Analysis | `mathlib` | `D-ANAL-021` | 2 |
| `Dao.Analysis.ReadBudget` | Analysis | `mathlib` | `D-ANAL-012` | 4 |
| `Dao.Analysis.SurgicalQuotient` | Analysis | `mathlib` | `D-ANAL-006` | 2 |
| `Dao.Analysis.Synthesis` | Analysis | `mathlib` | `D-ANAL-018`, `D-ANAL-027`, `D-ANAL-028`, `D-ANAL-029`, `D-ANAL-030`, `D-XMOD-003`, `D-XMOD-007` | 24 |
| `Dao.Core.AdaptiveHorizons` | Core | `zero` | `D-CORE-012`, `D-CORE-013` | 8 |
| `Dao.Core.AdaptiveSerialSync` | Core | `zero` | `D-CORE-006` | 6 |
| `Dao.Core.Arithmetic` | Core | `zero` | `D-CORE-051` | 2 |
| `Dao.Core.AttentionAndCompression` | Core | `zero` | `D-CORE-022` | 4 |
| `Dao.Core.Basis` | Core | `zero` | `D-CORE-091` | 0 |
| `Dao.Core.Boundaries` | Core | `zero` | `D-CORE-052`, `D-CORE-053`, `D-XMOD-001`, `D-XMOD-008`, `D-XMOD-009` | 70 |
| `Dao.Core.CausalCompression` | Core | `zero` | `D-CORE-023`, `D-XMOD-002` | 11 |
| `Dao.Core.CausalPosetAndFeedback` | Core | `zero` | `D-CORE-009`, `D-CORE-078`, `D-CORE-079`, `D-XMOD-006` | 39 |
| `Dao.Core.CommonReading` | Core | `zero` | `D-CORE-017` | 7 |
| `Dao.Core.Completion` | Core | `zero` | `D-CORE-011` | 4 |
| `Dao.Core.Composition` | Core | `zero` | `D-CORE-035`, `D-CORE-036`, `D-CORE-071`, `D-CORE-072`, `D-XMOD-004` | 20 |
| `Dao.Core.CompoundDynamics` | Core | `zero` | `D-CORE-034` | 5 |
| `Dao.Core.Continuation` | Core | `zero` | `D-CORE-002` | 5 |
| `Dao.Core.CoproductAndCovering` | Core | `zero` | `D-CORE-037`, `D-CORE-038`, `D-CORE-075`, `D-CORE-076`, `D-CORE-077` | 29 |
| `Dao.Core.CounterMachine` | Core | `zero` | `D-CORE-090`, `D-XMOD-012` | 9 |
| `Dao.Core.CrossModelResourceControl` | Core | `zero` | `D-CORE-048` | 2 |
| `Dao.Core.CrossModelTransfer` | Core | `zero` | `D-CORE-047` | 2 |
| `Dao.Core.DifferentialRing` | Core | `zero` | `D-CORE-040` | 2 |
| `Dao.Core.DynamicWriteGraph` | Core | `zero` | `D-CORE-021` | 18 |
| `Dao.Core.FiniteLog` | Core | `zero` | `D-CORE-016`, `D-XMOD-001`, `D-XMOD-008` | 17 |
| `Dao.Core.GroupFactorization` | Core | `zero` | `D-CORE-039` | 2 |
| `Dao.Core.Guarantee` | Core | `zero` | `D-CORE-059` | 6 |
| `Dao.Core.Handoff` | Core | `zero` | `D-CORE-010` | 14 |
| `Dao.Core.ImpermanentBecoming` | Core | `zero` | `D-CORE-007`, `D-CORE-008` | 16 |
| `Dao.Core.IntersubjectiveField` | Core | `zero` | `D-CORE-049`, `D-CORE-050` | 5 |
| `Dao.Core.JointKernel` | Core | `zero` | `D-CORE-018`, `D-CORE-082`, `D-CORE-083`, `D-XMOD-001`, `D-XMOD-003` | 20 |
| `Dao.Core.LandedCatch` | Core | `zero` | `D-CORE-028` | 4 |
| `Dao.Core.LivingUnit` | Core | `zero` | `D-CORE-042` | 2 |
| `Dao.Core.LocalDependence` | Core | `zero` | `D-CORE-019` | 6 |
| `Dao.Core.LocalRegeneration` | Core | `zero` | `D-CORE-032` | 3 |
| `Dao.Core.LosableUnit` | Core | `zero` | `D-CORE-043` | 2 |
| `Dao.Core.MacroUnit` | Core | `zero` | `D-CORE-044` | 8 |
| `Dao.Core.MarginTransfer` | Core | `zero` | `D-CORE-027` | 4 |
| `Dao.Core.Meta` | Core | `zero` | `D-CORE-058` | 3 |
| `Dao.Core.ModalFixpoint` | Core | `zero` | `D-CORE-089`, `D-XMOD-012` | 8 |
| `Dao.Core.NondetSerialSync` | Core | `zero` | `D-CORE-005` | 5 |
| `Dao.Core.NumberArithmetic` | Core | `zero` | `D-CORE-088`, `D-XMOD-012` | 7 |
| `Dao.Core.NumberGenesis` | Core | `zero` | `D-CORE-084`, `D-XMOD-011` | 21 |
| `Dao.Core.Observation` | Core | `zero` | `D-CORE-014`, `D-CORE-015`, `D-CORE-060`, `D-CORE-061`, `D-CORE-062`, `D-CORE-063`, `D-CORE-064`, `D-XMOD-001`, `D-XMOD-002`, `D-XMOD-006` | 59 |
| `Dao.Core.Openness` | Core | `zero` | `D-CORE-054`, `D-CORE-080`, `D-CORE-081` | 17 |
| `Dao.Core.OperatorGenesis` | Core | `zero` | `D-CORE-024` | 3 |
| `Dao.Core.Persistence` | Core | `zero` | `D-CORE-025`, `D-CORE-026`, `D-CORE-065`, `D-CORE-066`, `D-CORE-067`, `D-CORE-068`, `D-XMOD-003` | 63 |
| `Dao.Core.ProbeCycle` | Core | `zero` | `D-CORE-033` | 3 |
| `Dao.Core.RepairEvidence` | Core | `zero` | `D-CORE-031` | 9 |
| `Dao.Core.ScaleObstructions` | Core | `zero` | `D-CORE-085`, `D-XMOD-011` | 22 |
| `Dao.Core.ScaleUnit` | Core | `zero` | `D-CORE-045`, `D-CORE-046`, `D-XMOD-002` | 14 |
| `Dao.Core.SelfReferenceBoundary` | Core | `zero` | `D-CORE-055` | 3 |
| `Dao.Core.SerialStream` | Core | `zero` | `D-CORE-004` | 7 |
| `Dao.Core.SituationOperator` | Core | `zero` | `D-CORE-056`, `D-CORE-057` | 13 |
| `Dao.Core.StockInitiality` | Core | `zero` | `D-CORE-087`, `D-XMOD-012` | 6 |
| `Dao.Core.StorageEscape` | Core | `zero` | `D-CORE-030` | 5 |
| `Dao.Core.SurgicalIntervention` | Core | `zero` | `D-CORE-020`, `D-CORE-073`, `D-CORE-074`, `D-XMOD-002`, `D-XMOD-006` | 28 |
| `Dao.Core.TimeEnvelope` | Core | `zero` | `D-CORE-003`, `D-XMOD-004` | 11 |
| `Dao.Core.Unfolding` | Core | `zero` | `D-CORE-001`, `D-CORE-069`, `D-CORE-070` | 23 |
| `Dao.Core.Unit` | Core | `zero` | `D-CORE-041` | 2 |
| `Dao.Core.Witnesses` | Core | `zero` | `D-CORE-029` | 4 |
| `Dao.Core.ZeroBoundary` | Core | `zero` | `D-CORE-086`, `D-XMOD-012` | 7 |
| `Dao.Learning.AttentionAndICL` | Learning | `mathlib` | `D-LRN-001`, `D-LRN-012`, `D-LRN-013`, `D-LRN-014` | 17 |
| `Dao.Learning.CausalReadout` | Learning | `mathlib` | `D-LRN-002` | 2 |
| `Dao.Learning.CompressionAndGrokking` | Learning | `mathlib` | `D-LRN-003`, `D-LRN-020`, `D-LRN-021`, `D-LRN-022` | 23 |
| `Dao.Learning.CompressionBridge` | Learning | `mathlib` | `D-LRN-004` | 2 |
| `Dao.Learning.MultiEigenvalueEoS` | Learning | `mathlib` | `D-LRN-005`, `D-LRN-015`, `D-LRN-016`, `D-LRN-017` | 15 |
| `Dao.Learning.QuarticFlatness` | Learning | `mathlib` | `D-LRN-006` | 2 |
| `Dao.Learning.RelationalGenesis` | Learning | `zero` | `D-LRN-007`, `D-LRN-008` | 8 |
| `Dao.Learning.ResidualAndNorm` | Learning | `mathlib` | `D-LRN-009` | 4 |
| `Dao.Learning.SuperpositionAndLoRA` | Learning | `mathlib` | `D-LRN-010`, `D-LRN-018`, `D-LRN-019` | 10 |
| `Dao.Learning.SurgicalReadout` | Learning | `mathlib` | `D-LRN-011` | 2 |

## `unmapped_yet` Dynamics (7)

| ID | Rank | Family | Title | Modules |
|---|---|---|---|---|
| `D-ALN-029` | Alignment | `06_governance_timing_harmony` | Wasm核与整数语义 | `Dao.Alignment.WasmCore` |
| `D-ALN-030` | Alignment | `06_governance_timing_harmony` | Wasm编码与ULEB段序 | `Dao.Alignment.WasmCore` |
| `D-ALN-031` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm标量层 | `Dao.Alignment.VerifiedVerdictWasmScalars` |
| `D-ALN-032` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm切面层 | `Dao.Alignment.VerifiedVerdictWasmCuts` |
| `D-ALN-033` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm顶层 | `Dao.Alignment.VerifiedVerdictWasm` |
| `D-ALN-055` | Alignment | `06_governance_timing_harmony` | 五条反向收编验证与六项独立性见证 | `Dao.Alignment.BasisPullbacks` |
| `D-CORE-091` | Core | `07_walls_logic_particles` | 零副本极小生成基门面 | `Dao.Core.Basis` |
