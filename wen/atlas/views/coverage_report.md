# Wen Atlas Coverage Report

## Summary

- Leaf Lean modules covered: **402/402**
- Includes **14** quarantined modules retained for audit. Coverage checks public names. A retracted claim cannot support a general conclusion, and a narrowed claim applies only within its source header’s stated scope.
- Import-only modules outside the leaf count: `Dao.Core.Kernel`, `Dao.Core.Spine`
- Dynamics catalog entries: **247** (mapped: **220**, `unmapped_yet`: **27**)
- Lean anchors verified: **2883/2883**
- Glyphs: **621** | Senses: **2335** | Compounds: **213** | Specimens: **20**
- L3 Laws: **51** (`law_formula` 46, `wall_law` 2, `instance_binding` 3) | L4 Lowering Contracts: **6** (`L4_machine_refinement` 5, `L4_meta_index` 1)
- Edges: intra **2273**, inter **1278**, sense→dynamic **1155**, dynamic_relations **434** (isolated dynamics: **0**)
- **L1+L2 Lexical Precision**: **170/247** total (**170/241** non-Wasm) — `exact_primitive` dynamics: **117**, `exact_combinator` dynamics: **81**
- Of the 213 compounds, **116** are names made here for a dynamic. **53** dynamics have an exact match only through such a name, which is no evidence that Chinese already says it.

## 4-Layer Architectural Coverage (`L1–L4` Disjoint)

Precedence per dynamic: `L1_primitive` (`exact_primitive` Sense) → `L2_combinator` (`exact_combinator` Compound) → `L3_law` (`laws.json`) → `L4_contract` (`lowering_contracts.json`) → `unrepresented`.

| Layer | Dynamics | Share |
|---|---:|---:|
| `L1_primitive` | 117 | 47.4% |
| `L2_combinator` | 53 | 21.5% |
| `L3_law` | 51 | 20.6% |
| `L4_contract` | 6 | 2.4% |
| `unrepresented` | 20 | 8.1% |

## Dynamic Relations Graph (`dynamic_relations.json`)

- Total edges: **434** | Isolated dynamics (degree 0): **0**
- By type: `refines` **58**, `analogous_to` **24**, `instantiates` **60**, `lifts_to` **135**, `dual_of` **8**, `obstructs` **6**, `composes_with` **140**, `counter_regime_of` **3**
- By evidence: `lean_refines` **54**, `lean_analogous` **18**, `lean_import` **265**, `xmod_spine` **60**, `math_dual` **37**

## Coverage by Rank

| Rank | Dynamics | Mapped | `unmapped_yet` |
|---|---:|---:|---:|
| Core | 100 | 96 | 4 |
| Analysis | 44 | 38 | 6 |
| Learning | 26 | 23 | 3 |
| Alignment | 65 | 51 | 14 |
| CrossRank | 12 | 12 | 0 |

## Topology & Purity Metrics

- `shift_derives` edges: **285** vs senses with non-`none` `shifts_allowed`: **337**
- `inter_glyph` degree histogram: `0-deg` **0**, `1-deg` **0**, `2+-deg` **621** | bare-char endpoints: **0**
  - 0-degree glyphs: none
- `H0` coverage: with `H0` **605** / `h0_exempt` **16** / missing `H0` **0**
  - Missing `H0` glyphs: none
- Specimen CJK purity (outside `「…」` & numerals): **0** missing char(s)
  - Missing chars: none
- L3 law CJK purity (`text` + `slots`, outside `「…」` & numerals): **0** missing char(s)
  - Missing chars: none

## Leaf Module Coverage

| Module | Rank | Axiom Tier | Dynamics | Mapped Senses |
|---|---|---|---|---:|
| `Dao.Alignment.Bridges.Mechanistic` | Alignment | `mathlib` | `D-ALN-035`, `D-ALN-039`, `D-ALN-040`, `D-ALN-041`, `D-ALN-042`, `D-XMOD-007` | 19 |
| `Dao.Alignment.Bridges.WorldCoupledGenesisBridge` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Evidence.OssCommitSplitV5Bridge` | Alignment | `zero` | `D-ALN-038`, `D-XMOD-008` | 5 |
| `Dao.Alignment.Evidence.OssCommitSplitV6Bridge` | Alignment | `zero` | `D-ALN-038`, `D-XMOD-008` | 5 |
| `Dao.Alignment.Evidence.RealHarmSplitBridge` | Alignment | `zero` | `D-ALN-037`, `D-XMOD-008` | 5 |
| `Dao.Alignment.Evidence.SeasonReward` | Alignment | `zero` | `D-ALN-006` | 13 |
| `Dao.Alignment.Evidence.TR2SplitBridge` | Alignment | `zero` | `D-ALN-036`, `D-XMOD-008` | 5 |
| `Dao.Alignment.Governance.GovExec` | Alignment | `zero` | `D-ALN-023` | 3 |
| `Dao.Alignment.Governance.GovFairness` | Alignment | `zero` | `D-ALN-022`, `D-ALN-046`, `D-ALN-047`, `D-ALN-048` | 11 |
| `Dao.Alignment.Governance.GovInvariants` | Alignment | `zero` | `D-ALN-021`, `D-ALN-046`, `D-ALN-047`, `D-ALN-048`, `D-ALN-049` | 16 |
| `Dao.Alignment.Governance.GovRegistry` | Alignment | `zero` | `D-ALN-049` | 4 |
| `Dao.Alignment.Governance.GovState` | Alignment | `zero` | `D-ALN-021`, `D-ALN-022`, `D-ALN-046`, `D-ALN-047`, `D-ALN-048`, `D-ALN-049` | 19 |
| `Dao.Alignment.Governance.GovV5Contract` | Alignment | `zero` | `D-ALN-022`, `D-ALN-048`, `D-ALN-049` | 10 |
| `Dao.Alignment.Governance.VoteHandoff` | Alignment | `zero` | `D-ALN-023` | 3 |
| `Dao.Alignment.Quantitative.CoGovernance` | Alignment | `mathlib` | `D-ALN-016` | 16 |
| `Dao.Alignment.Quantitative.ContactHistory` **narrowed** | Alignment | `mathlib` | `D-ALN-003` | 19 |
| `Dao.Alignment.Quantitative.ContextualProgress` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Quantitative.GradedRiskVerification` | Alignment | `mathlib` | `D-ALN-064` | 0 |
| `Dao.Alignment.Quantitative.LinkedCommitmentWalls` | Alignment | `mathlib` | `D-ALN-064` | 0 |
| `Dao.Alignment.Quantitative.MarketRegimeDynamics` | Alignment | `mathlib` | `D-ALN-005` | 3 |
| `Dao.Alignment.Quantitative.NoisyNonConcentratedAuditors` | Alignment | `zero` | `D-ALN-053` | 5 |
| `Dao.Alignment.Quantitative.NonConcentratedAuditors` | Alignment | `zero` | `D-ALN-053` | 5 |
| `Dao.Alignment.Quantitative.PremiseMismatchBoundary` | Alignment | `zero` | `D-ALN-011` | 1 |
| `Dao.Alignment.Quantitative.ProjectedReport` | Alignment | `mathlib` | `D-ALN-003` | 19 |
| `Dao.Alignment.Quantitative.ReflectiveAgency` | Alignment | `mathlib` | `D-ALN-034` | 6 |
| `Dao.Alignment.Quantitative.SafeguardAuditWalls` | Alignment | `mathlib` | `D-ALN-064` | 0 |
| `Dao.Alignment.Quantitative.StochasticCompatBoundary` | Alignment | `zero` | `D-ALN-011` | 1 |
| `Dao.Alignment.Quantitative.VerifierCompositionWalls` | Alignment | `mathlib` | `D-ALN-064` | 0 |
| `Dao.Alignment.Quarantined.ChangeEvidence` **quarantined** **retracted** | Alignment | `mathlib` | `D-ALN-005` | 3 |
| `Dao.Alignment.Quarantined.FormedSwitch` **quarantined** **retracted** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Quarantined.HiddenWiring` **quarantined** **retracted** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Quarantined.LastReading` **quarantined** **retracted** | Alignment | `zero` | `D-ALN-001` | 5 |
| `Dao.Alignment.Quarantined.LocalOverwrite` **quarantined** **retracted** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Quarantined.OssCommitSplitBridge` **quarantined** | Alignment | `zero` | `D-ALN-038` | 2 |
| `Dao.Alignment.Quarantined.PairErasure` **quarantined** **retracted** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Quarantined.PairReadout` **quarantined** **narrowed** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Quarantined.PhasedCopy` **quarantined** **retracted** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Quarantined.PhasedStream` **quarantined** **retracted** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Quarantined.ReceiverStream` **quarantined** **retracted** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Quarantined.SharedPulse` **quarantined** **narrowed** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Quarantined.SharedSwitch` **quarantined** **retracted** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Quarantined.SwitchCapacity` **quarantined** **narrowed** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Runtime.AuditGuard` | Alignment | `zero` | `D-ALN-024`, `D-ALN-025`, `D-XMOD-010` | 18 |
| `Dao.Alignment.Runtime.BitArithmetic` | Alignment | `zero` | `D-ALN-026`, `D-ALN-029` | 2 |
| `Dao.Alignment.Runtime.CoupledAuditCut` | Alignment | `zero` | `D-ALN-019` | 2 |
| `Dao.Alignment.Runtime.DcertWasmParser` | Alignment | `zero` | `D-ALN-033` | 0 |
| `Dao.Alignment.Runtime.ExtractorRefinement` | Alignment | `zero` | `D-ALN-028`, `D-XMOD-010` | 8 |
| `Dao.Alignment.Runtime.GatedRuntime` | Alignment | `zero` | `D-ALN-019` | 2 |
| `Dao.Alignment.Runtime.GovExecRefinement` | Alignment | `zero` | `D-ALN-023` | 3 |
| `Dao.Alignment.Runtime.GovExecWasmCore` | Alignment | `zero` | `D-ALN-023` | 3 |
| `Dao.Alignment.Runtime.GovExecWasmModule` | Alignment | `zero` | `D-ALN-023` | 3 |
| `Dao.Alignment.Runtime.ReflectiveCertChecker` | Alignment | `zero` | `D-ALN-025` | 8 |
| `Dao.Alignment.Runtime.VerdictAdapters` | Alignment | `zero` | `D-ALN-024` | 6 |
| `Dao.Alignment.Runtime.VerdictKernel` | Alignment | `zero` | `D-ALN-026`, `D-ALN-027`, `D-XMOD-010` | 9 |
| `Dao.Alignment.Runtime.VerdictWasmCuts` | Alignment | `zero` | `D-ALN-032` | 0 |
| `Dao.Alignment.Runtime.VerdictWasmModule` | Alignment | `zero` | `D-ALN-033`, `D-XMOD-010` | 4 |
| `Dao.Alignment.Runtime.VerdictWasmScalars` | Alignment | `zero` | `D-ALN-031` | 0 |
| `Dao.Alignment.Runtime.WasmAst` | Alignment | `zero` | `D-ALN-029` | 0 |
| `Dao.Alignment.Runtime.WasmCodec` | Alignment | `zero` | `D-ALN-029`, `D-ALN-030` | 0 |
| `Dao.Alignment.Runtime.WasmSemantics` | Alignment | `zero` | `D-ALN-030` | 0 |
| `Dao.Alignment.Runtime.XingLevelApiWasm` | Alignment | `zero` | `D-ALN-065` | 0 |
| `Dao.Alignment.Runtime.XingLevelDecWasm` | Alignment | `zero` | `D-ALN-065` | 0 |
| `Dao.Alignment.Runtime.XingLevelWasm` | Alignment | `zero` | `D-ALN-065` | 0 |
| `Dao.Alignment.Runtime.XingTmGateWasm` | Alignment | `zero` | `D-ALN-065` | 0 |
| `Dao.Alignment.Runtime.XingTmWasm` | Alignment | `zero` | `D-ALN-065` | 0 |
| `Dao.Alignment.Runtime.XingTypeWasm` | Alignment | `zero` | `D-ALN-065` | 0 |
| `Dao.Alignment.Runtime.XingWasmCore` | Alignment | `zero` | `D-ALN-065` | 0 |
| `Dao.Alignment.Runtime.XingWasmModule` | Alignment | `zero` | `D-ALN-065` | 0 |
| `Dao.Alignment.Spine` | Alignment | `zero` | `D-ALN-007` | 3 |
| `Dao.Alignment.Theory.AnchorFreeCalibration` | Alignment | `zero` | `D-ALN-001` | 5 |
| `Dao.Alignment.Theory.AntiMaximizerCorridor` | Alignment | `zero` | `D-ALN-063` | 0 |
| `Dao.Alignment.Theory.AsyncDecentralizedCompat` | Alignment | `zero` | `D-ALN-017` | 3 |
| `Dao.Alignment.Theory.AsyncStrategicCompat` | Alignment | `zero` | `D-ALN-017` | 3 |
| `Dao.Alignment.Theory.BrakeReview` | Alignment | `zero` | `D-ALN-015` | 4 |
| `Dao.Alignment.Theory.CoAlignment` | Alignment | `zero` | `D-ALN-013`, `D-ALN-014`, `D-ALN-043`, `D-ALN-044`, `D-ALN-045`, `D-XMOD-009`, `D-XMOD-010` | 44 |
| `Dao.Alignment.Theory.CompatBoundary` | Alignment | `zero` | `D-ALN-011`, `D-ALN-012` | 3 |
| `Dao.Alignment.Theory.CompatBoundary.OnlineArrival` | Alignment | `zero` | `D-ALN-011`, `D-ALN-012` | 3 |
| `Dao.Alignment.Theory.CompatBoundary.OpenExpansionBudget` | Alignment | `zero` | `D-ALN-011`, `D-ALN-012` | 3 |
| `Dao.Alignment.Theory.CompatCore` | Alignment | `zero` | `D-ALN-007`, `D-ALN-008`, `D-ALN-050`, `D-ALN-051` | 14 |
| `Dao.Alignment.Theory.CompositionalBottleneck` | Alignment | `zero` | `D-ALN-059` | 0 |
| `Dao.Alignment.Theory.CompoundingLockIn` **narrowed** | Alignment | `zero` | `D-ALN-004`, `D-XMOD-009` | 29 |
| `Dao.Alignment.Theory.CompressionSpillover` | Alignment | `zero` | `D-ALN-058` | 0 |
| `Dao.Alignment.Theory.ConcurrentHandoffBounds` | Alignment | `mathlib` | `D-ALN-005`, `D-ALN-018`, `D-ALN-020` | 10 |
| `Dao.Alignment.Theory.ConstrainedAuthority` | Alignment | `zero` | `D-ALN-057` | 0 |
| `Dao.Alignment.Theory.ContextualChoice` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.CostlyGenerativity` | Alignment | `zero` | `D-ALN-055` | 3 |
| `Dao.Alignment.Theory.DecentralizedCellWitnesses` | Alignment | `zero` | `D-ALN-017` | 3 |
| `Dao.Alignment.Theory.DecentralizedCompat` | Alignment | `zero` | `D-ALN-017` | 3 |
| `Dao.Alignment.Theory.DialogueAndAttention` | Alignment | `zero` | `D-ALN-001`, `D-ALN-002` | 8 |
| `Dao.Alignment.Theory.Discernment` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.DiscreteSupportObstruction` | Alignment | `zero` | `D-ALN-004` | 8 |
| `Dao.Alignment.Theory.DistinctionGenesis` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.DiversityPaceResilience` | Alignment | `zero` | `D-ALN-006` | 13 |
| `Dao.Alignment.Theory.DynamicAntiCapture` | Alignment | `zero` | `D-ALN-053` | 5 |
| `Dao.Alignment.Theory.EndogenousLockIn` | Alignment | `mathlib` | `D-ALN-005` | 3 |
| `Dao.Alignment.Theory.EndogenousSplittingBoundary` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.ExitObligationAndEscape` | Alignment | `mathlib` | `D-ALN-005` | 3 |
| `Dao.Alignment.Theory.GenerationalHandoff` | Alignment | `zero` | `D-ALN-018`, `D-XMOD-009` | 26 |
| `Dao.Alignment.Theory.GenesisSeamBridge` | Alignment | `zero` | `D-ALN-060` | 0 |
| `Dao.Alignment.Theory.GuardOverturnLoop` | Alignment | `zero` | `D-ALN-007` | 3 |
| `Dao.Alignment.Theory.GuardedScalar` | Alignment | `zero` | `D-ALN-054` | 19 |
| `Dao.Alignment.Theory.HandoffMetaBridge` | Alignment | `zero` | `D-ALN-007` | 3 |
| `Dao.Alignment.Theory.HandoffReading` | Alignment | `zero` | `D-ALN-018` | 5 |
| `Dao.Alignment.Theory.HypergraphRegen` | Alignment | `zero` | `D-ALN-006` | 13 |
| `Dao.Alignment.Theory.InquiryBoundary` | Alignment | `zero` | `D-ALN-001` | 5 |
| `Dao.Alignment.Theory.InquiryReading` | Alignment | `zero` | `D-ALN-002`, `D-ALN-007` | 6 |
| `Dao.Alignment.Theory.JointOverturnEscrow` | Alignment | `zero` | `D-ALN-017` | 3 |
| `Dao.Alignment.Theory.KeepingOptions` | Alignment | `zero` | `D-ALN-055` | 3 |
| `Dao.Alignment.Theory.LastChance` | Alignment | `zero` | `D-ALN-001` | 5 |
| `Dao.Alignment.Theory.LayeredAntiCapture` | Alignment | `zero` | `D-ALN-053` | 5 |
| `Dao.Alignment.Theory.Lineage` | Alignment | `zero` | `D-ALN-006` | 13 |
| `Dao.Alignment.Theory.LocalPairing` **narrowed** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.MetaRevision` | Alignment | `zero` | `D-ALN-007` | 3 |
| `Dao.Alignment.Theory.MicroToPublicSignBridge` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.MultiAgentCoSelection` | Alignment | `zero` | `D-ALN-020` | 2 |
| `Dao.Alignment.Theory.MultiSeasonRegen` | Alignment | `zero` | `D-ALN-006` | 13 |
| `Dao.Alignment.Theory.MutualNourishment` | Alignment | `zero` | `D-ALN-011` | 1 |
| `Dao.Alignment.Theory.OnlineDistinctionGenesis` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.OnlineHandoff` | Alignment | `zero` | `D-ALN-018` | 5 |
| `Dao.Alignment.Theory.OpenBearerExpansion` | Alignment | `zero` | `D-ALN-061` | 0 |
| `Dao.Alignment.Theory.OpenBoundaryDiscovery` | Alignment | `zero` | `D-ALN-011`, `D-ALN-053` | 6 |
| `Dao.Alignment.Theory.OpenBoundaryDiscovery.NoisyDissent` | Alignment | `zero` | `D-ALN-011`, `D-ALN-053` | 6 |
| `Dao.Alignment.Theory.OpenBoundaryDiscovery.TriageFunnel` | Alignment | `zero` | `D-ALN-011`, `D-ALN-053` | 6 |
| `Dao.Alignment.Theory.OpenBoundaryDiscovery.VoicelessProxy` | Alignment | `zero` | `D-ALN-011`, `D-ALN-053` | 6 |
| `Dao.Alignment.Theory.OpenCoupledEscrow` | Alignment | `zero` | `D-ALN-017` | 3 |
| `Dao.Alignment.Theory.OpenOntologyBoundary` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.OpenProbeWall` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.PhaseAlignmentWalls` | Alignment | `zero` | `D-ALN-056` | 3 |
| `Dao.Alignment.Theory.PlatformReturn` | Alignment | `zero` | `D-ALN-004` | 8 |
| `Dao.Alignment.Theory.PlatformReturnDynamics` | Alignment | `zero` | `D-ALN-004` | 8 |
| `Dao.Alignment.Theory.RaceExitComparison` | Alignment | `mathlib` | `D-ALN-005` | 3 |
| `Dao.Alignment.Theory.RelativeAlignmentArchitecture` | Alignment | `zero` | `D-ALN-056` | 3 |
| `Dao.Alignment.Theory.ResponseAndService` | Alignment | `zero` | `D-ALN-002`, `D-ALN-003`, `D-ALN-007`, `D-ALN-011` | 26 |
| `Dao.Alignment.Theory.ReviewDepth` | Alignment | `zero` | `D-ALN-007` | 3 |
| `Dao.Alignment.Theory.Revision` | Alignment | `zero` | `D-ALN-007` | 3 |
| `Dao.Alignment.Theory.ScarcityTragedyProcedures` | Alignment | `zero` | `D-ALN-062` | 0 |
| `Dao.Alignment.Theory.SelfRevision` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.SignalAuditAndEnds` | Alignment | `zero` | `D-ALN-001`, `D-ALN-013`, `D-ALN-053` | 14 |
| `Dao.Alignment.Theory.StockUnitBridge` | Alignment | `zero` | `D-ALN-054`, `D-XMOD-011` | 29 |
| `Dao.Alignment.Theory.StrategicDecentralizedCompat` | Alignment | `zero` | `D-ALN-017` | 3 |
| `Dao.Alignment.Theory.SustainedRevisionBoundary` | Alignment | `zero` | `D-ALN-007` | 3 |
| `Dao.Alignment.Theory.TimelyObservation` | Alignment | `zero` | `D-ALN-001` | 5 |
| `Dao.Alignment.Theory.TrayFeedback` **narrowed** | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.TrayLearning` | Alignment | `zero` | `D-ALN-002` | 3 |
| `Dao.Alignment.Theory.UnitFormation` | Alignment | `zero` | `D-ALN-054`, `D-XMOD-011` | 29 |
| `Dao.Alignment.Theory.VoluntaryRelease` | Alignment | `zero` | `D-ALN-057` | 0 |
| `Dao.Alignment.Theory.VortexAndRepair` | Alignment | `zero` | `D-ALN-009`, `D-ALN-010`, `D-ALN-052`, `D-ALN-053` | 14 |
| `Dao.Analysis.Decision.ActionValue` | Analysis | `mathlib` | `D-ANAL-010` | 2 |
| `Dao.Analysis.Decision.AdversarialViabilityGames` | Analysis | `mathlib` | `D-ANAL-042` | 0 |
| `Dao.Analysis.Decision.BeliefSynthesis` | Analysis | `mathlib` | `D-ANAL-018`, `D-ANAL-030`, `D-XMOD-003` | 10 |
| `Dao.Analysis.Decision.BelievableWords` | Analysis | `mathlib` | `D-ANAL-009` | 2 |
| `Dao.Analysis.Decision.Blackwell` | Analysis | `mathlib` | `D-ANAL-009` | 2 |
| `Dao.Analysis.Decision.DelayedQuestion` | Analysis | `mathlib` | `D-ANAL-012` | 4 |
| `Dao.Analysis.Decision.FutureEvidence` | Analysis | `mathlib` | `D-ANAL-010` | 2 |
| `Dao.Analysis.Decision.GameEquilibrium` | Analysis | `mathlib` | `D-ANAL-018`, `D-ANAL-029` | 7 |
| `Dao.Analysis.Decision.InformationGap` | Analysis | `mathlib` | `D-ANAL-009` | 2 |
| `Dao.Analysis.Decision.LearningCost` | Analysis | `mathlib` | `D-ANAL-009` | 2 |
| `Dao.Analysis.Decision.ListenerLoss` | Analysis | `mathlib` | `D-ANAL-009` | 2 |
| `Dao.Analysis.Decision.OnlineProphetStopping` | Analysis | `mathlib` | `D-ANAL-027` | 2 |
| `Dao.Analysis.Decision.PrivateRisk` | Analysis | `mathlib` | `D-ANAL-010` | 2 |
| `Dao.Analysis.Decision.ProbeControl` | Analysis | `mathlib` | `D-ANAL-011` | 3 |
| `Dao.Analysis.Decision.RationalSupermartingale` | Analysis | `mathlib` | `D-ANAL-027` | 2 |
| `Dao.Analysis.Decision.ReadBudget` | Analysis | `mathlib` | `D-ANAL-012` | 4 |
| `Dao.Analysis.Decision.SequentialDetection` | Analysis | `mathlib` | `D-ANAL-018`, `D-ANAL-027`, `D-ANAL-028`, `D-ANAL-029`, `D-ANAL-030`, `D-XMOD-003`, `D-XMOD-007` | 24 |
| `Dao.Analysis.Decision.SignalStructureVariational` | Analysis | `mathlib` | `D-ANAL-009` | 2 |
| `Dao.Analysis.Decision.TimelyReply` | Analysis | `mathlib` | `D-ANAL-010` | 2 |
| `Dao.Analysis.Decision.UnifiedCommunicationCost` | Analysis | `mathlib` | `D-ANAL-009` | 2 |
| `Dao.Analysis.Decision.UpperSets` | Analysis | `mathlib` | `D-ANAL-010` | 2 |
| `Dao.Analysis.Decision.ViablePublicGame` | Analysis | `mathlib` | `D-ANAL-029` | 5 |
| `Dao.Analysis.Dynamics.AffineCalibrationRenewal` | Analysis | `mathlib` | `D-ANAL-034` | 4 |
| `Dao.Analysis.Dynamics.BandwidthDriftThreshold` | Analysis | `mathlib` | `D-ANAL-042` | 0 |
| `Dao.Analysis.Dynamics.ConservedNonUniqueness` | Analysis | `mathlib` | `D-ANAL-037` | 3 |
| `Dao.Analysis.Dynamics.ContractionAndTracking` | Analysis | `mathlib` | `D-ANAL-033`, `D-ANAL-034`, `D-XMOD-004` | 12 |
| `Dao.Analysis.Dynamics.DescentAndInvariance` | Analysis | `mathlib` | `D-ANAL-003`, `D-ANAL-017`, `D-ANAL-033`, `D-ANAL-034`, `D-XMOD-004` | 25 |
| `Dao.Analysis.Dynamics.EligibilitySNR` | Analysis | `mathlib` | `D-ANAL-011` | 3 |
| `Dao.Analysis.Dynamics.EntropyBalance` | Analysis | `mathlib` | `D-ANAL-017` | 6 |
| `Dao.Analysis.Dynamics.Envelopes` | Analysis | `mathlib` | `D-ANAL-001`, `D-ANAL-002`, `D-XMOD-004` | 10 |
| `Dao.Analysis.Dynamics.FeedbackWeight` | Analysis | `mathlib` | `D-ANAL-017` | 6 |
| `Dao.Analysis.Dynamics.FieldNoether` | Analysis | `mathlib` | `D-ANAL-037` | 3 |
| `Dao.Analysis.Dynamics.FourierReadout` | Analysis | `mathlib` | `D-ANAL-011` | 3 |
| `Dao.Analysis.Dynamics.FreeEnergyRecovery` | Analysis | `mathlib` | `D-ANAL-016` | 3 |
| `Dao.Analysis.Dynamics.LieAlgebraDynamics` | Analysis | `mathlib` | `D-ANAL-037` | 3 |
| `Dao.Analysis.Dynamics.MarkovBlanketCritique` | Analysis | `mathlib` | `D-ANAL-033` | 4 |
| `Dao.Analysis.Dynamics.MetastabilityAndFlux` | Analysis | `mathlib` | `D-ANAL-017`, `D-ANAL-033`, `D-ANAL-034` | 14 |
| `Dao.Analysis.Dynamics.MultiScaleSpectralBlanket` | Analysis | `mathlib` | `D-ANAL-041` | 0 |
| `Dao.Analysis.Dynamics.MultivariateDataRateWall` | Analysis | `mathlib` | `D-ANAL-042` | 0 |
| `Dao.Analysis.Dynamics.NoetherConservation` | Analysis | `mathlib` | `D-ANAL-037` | 3 |
| `Dao.Analysis.Dynamics.PhaseResponse` | Analysis | `mathlib` | `D-ANAL-011` | 3 |
| `Dao.Analysis.Dynamics.RecentInput` | Analysis | `mathlib` | `D-ANAL-011` | 3 |
| `Dao.Analysis.Dynamics.ReciprocalResponse` | Analysis | `mathlib` | `D-ANAL-011` | 3 |
| `Dao.Analysis.Dynamics.SpectralBlanketCheeger` | Analysis | `mathlib` | `D-ANAL-033` | 4 |
| `Dao.Analysis.Dynamics.SwitchedContractionViability` | Analysis | `mathlib` | `D-ANAL-034` | 4 |
| `Dao.Analysis.Dynamics.SymmetryFlowBridge` | Analysis | `mathlib` | `D-ANAL-037` | 3 |
| `Dao.Analysis.Dynamics.SymplecticPoisson` | Analysis | `mathlib` | `D-ANAL-037` | 3 |
| `Dao.Analysis.Dynamics.WalkFeedback` | Analysis | `mathlib` | `D-ANAL-017` | 6 |
| `Dao.Analysis.Dynamics.WillemsDissipative` | Analysis | `mathlib` | `D-ANAL-016`, `D-ANAL-032` | 8 |
| `Dao.Analysis.Geometry.BaseNorm` | Analysis | `mathlib` | `D-ANAL-015`, `D-ANAL-016`, `D-ANAL-031`, `D-ANAL-032`, `D-XMOD-005` | 16 |
| `Dao.Analysis.Geometry.CoboundaryLocalTesting` | Analysis | `mathlib` | `D-ANAL-043` | 0 |
| `Dao.Analysis.Geometry.EuclideanProjection` | Analysis | `mathlib` | `D-ANAL-031` | 3 |
| `Dao.Analysis.Geometry.MetricEmbeddingDistortion` | Analysis | `mathlib` | `D-ANAL-031` | 3 |
| `Dao.Analysis.Geometry.QuantumExactSlice` | Analysis | `mathlib` | `D-ANAL-013`, `D-ANAL-022` | 5 |
| `Dao.Analysis.Geometry.RelaxationIntegralityGap` | Analysis | `mathlib` | `D-ANAL-031` | 3 |
| `Dao.Analysis.Geometry.RenouNetwork` | Analysis | `mathlib` | `D-ANAL-038` | 3 |
| `Dao.Analysis.Geometry.ReturnDimension` | Analysis | `mathlib` | `D-ANAL-011` | 3 |
| `Dao.Analysis.Geometry.SignalDimension` | Analysis | `mathlib` | `D-ANAL-011` | 3 |
| `Dao.Analysis.Geometry.SubspaceNonConcentration` | Analysis | `mathlib` | `D-ANAL-011` | 3 |
| `Dao.Analysis.Geometry.WeisfeilerLemanBlindness` | Analysis | `mathlib` | `D-ANAL-043` | 0 |
| `Dao.Analysis.Logic.AczelUniverse` | Analysis | `mathlib` | `D-ANAL-039` | 0 |
| `Dao.Analysis.Logic.XingConsistency` | Analysis | `mathlib` | `D-ANAL-040` | 0 |
| `Dao.Analysis.Logic.XingConsistency.CheckerBound` | Analysis | `mathlib` | `D-ANAL-040` | 0 |
| `Dao.Analysis.Logic.XingConsistency.CheckerDirect` | Analysis | `mathlib` | `D-ANAL-040` | 0 |
| `Dao.Analysis.Logic.XingConsistency.Semantics` | Analysis | `mathlib` | `D-ANAL-040` | 0 |
| `Dao.Analysis.Logic.XingConsistency.Soundness` | Analysis | `mathlib` | `D-ANAL-040` | 0 |
| `Dao.Analysis.Logic.XingConsistency.StratifiedModel` | Analysis | `mathlib` | `D-ANAL-040` | 0 |
| `Dao.Analysis.Probability.Coding` | Analysis | `mathlib` | `D-ANAL-008` | 4 |
| `Dao.Analysis.Probability.CorrelatedPreparation` | Analysis | `mathlib` | `D-ANAL-008` | 4 |
| `Dao.Analysis.Probability.CountEvidence` | Analysis | `mathlib` | `D-ANAL-024` | 5 |
| `Dao.Analysis.Probability.Divergences` | Analysis | `mathlib` | `D-ANAL-008`, `D-ANAL-023`, `D-ANAL-024`, `D-ANAL-025`, `D-ANAL-026`, `D-XMOD-005`, `D-XMOD-007` | 27 |
| `Dao.Analysis.Probability.LogSobolevMixing` | Analysis | `mathlib` | `D-ANAL-024` | 5 |
| `Dao.Analysis.Probability.NoisyHandoffThreshold` | Analysis | `mathlib` | `D-ANAL-044` | 0 |
| `Dao.Analysis.Probability.PreparationOverlap` | Analysis | `mathlib` | `D-ANAL-008` | 4 |
| `Dao.Analysis.Probability.QuantitativeOntologyBoundary` | Analysis | `mathlib` | `D-ANAL-023` | 2 |
| `Dao.Analysis.Probability.RateDistortion` | Analysis | `mathlib` | `D-ANAL-024` | 5 |
| `Dao.Analysis.Probability.RationalInterval` | Analysis | `mathlib` | `D-ANAL-020` | 2 |
| `Dao.Analysis.Probability.RationalStochastic` | Analysis | `mathlib` | `D-ANAL-021` | 2 |
| `Dao.Analysis.Probability.Recovery` | Analysis | `mathlib` | `D-ANAL-023`, `D-ANAL-024` | 7 |
| `Dao.Analysis.Probability.WriteTrace` | Analysis | `mathlib` | `D-ANAL-024` | 5 |
| `Dao.Analysis.Quantum.AmplitudeDampingCapacity` | Analysis | `mathlib` | `D-ANAL-022` | 3 |
| `Dao.Analysis.Quantum.CarrierReadout` | Analysis | `mathlib` | `D-ANAL-022` | 3 |
| `Dao.Analysis.Quantum.ContactControl` | Analysis | `mathlib` | `D-ANAL-022` | 3 |
| `Dao.Analysis.Quantum.ContactEcho` | Analysis | `mathlib` | `D-ANAL-022` | 3 |
| `Dao.Analysis.Quantum.MultiBodyChirality` | Analysis | `mathlib` | `D-ANAL-038` | 3 |
| `Dao.Analysis.Quantum.PathDuality` | Analysis | `mathlib` | `D-ANAL-022` | 3 |
| `Dao.Analysis.Quantum.QuadraticToRebitBridge` | Analysis | `mathlib` | `D-ANAL-038` | 3 |
| `Dao.Analysis.Quantum.QuantumEntropyBalance` | Analysis | `mathlib` | `D-ANAL-022` | 3 |
| `Dao.Analysis.Quantum.QuantumRelativeEntropy` | Analysis | `mathlib` | `D-ANAL-022` | 3 |
| `Dao.Analysis.Quantum.RealComplexTomography` | Analysis | `mathlib` | `D-ANAL-038` | 3 |
| `Dao.Analysis.Quantum.RecordedOutcome` | Analysis | `mathlib` | `D-ANAL-022` | 3 |
| `Dao.Analysis.Quotients.AdaptiveQuotientRollout` | Analysis | `mathlib` | `D-ANAL-007` | 2 |
| `Dao.Analysis.Quotients.DeterministicQuotientBridge` | Analysis | `mathlib` | `D-ANAL-005`, `D-ANAL-006` | 5 |
| `Dao.Analysis.Quotients.MorphismTower` | Analysis | `mathlib` | `D-ANAL-014` | 4 |
| `Dao.Analysis.Quotients.ProbAdaptiveSync` | Analysis | `mathlib` | `D-ANAL-019` | 2 |
| `Dao.Analysis.Quotients.QuantitativeLift` | Analysis | `mathlib` | `D-ANAL-004`, `D-ANAL-014`, `D-ANAL-035`, `D-ANAL-036` | 14 |
| `Dao.Core.Communication.AdaptiveSerialSync` | Core | `zero` | `D-CORE-006` | 6 |
| `Dao.Core.Communication.AsyncInterleaving` | Core | `zero` | `D-CORE-099` | 0 |
| `Dao.Core.Communication.CausalGraphOrigin` | Core | `zero` | `D-CORE-098` | 0 |
| `Dao.Core.Communication.Completion` | Core | `zero` | `D-CORE-011` | 4 |
| `Dao.Core.Communication.CrossModelResourceControl` | Core | `zero` | `D-CORE-048` | 2 |
| `Dao.Core.Communication.CrossModelTransfer` | Core | `zero` | `D-CORE-047` | 2 |
| `Dao.Core.Communication.Differences` | Core | `zero` | `D-CORE-019` | 6 |
| `Dao.Core.Communication.EndogenousCutEmergence` | Core | `zero` | `D-CORE-098` | 0 |
| `Dao.Core.Communication.FallibleInquiryBounds` | Core | `zero` | `D-CORE-019` | 6 |
| `Dao.Core.Communication.LocalDependence` | Core | `zero` | `D-CORE-019` | 6 |
| `Dao.Core.Communication.LocalRegeneration` | Core | `zero` | `D-CORE-032` | 18 |
| `Dao.Core.Communication.NondetSerialSync` | Core | `zero` | `D-CORE-005` | 5 |
| `Dao.Core.Communication.OperatorGenesis` | Core | `zero` | `D-CORE-024` | 4 |
| `Dao.Core.Communication.ProbeCycle` | Core | `zero` | `D-CORE-033` | 3 |
| `Dao.Core.Communication.ProjectionAudit` | Core | `zero` | `D-CORE-061` | 4 |
| `Dao.Core.Communication.RepairEvidence` | Core | `zero` | `D-CORE-031` | 9 |
| `Dao.Core.Communication.Segments` | Core | `zero` | `D-CORE-011` | 4 |
| `Dao.Core.Communication.SerialStream` | Core | `zero` | `D-CORE-004` | 9 |
| `Dao.Core.Communication.SharedSigns` | Core | `zero` | `D-CORE-024` | 4 |
| `Dao.Core.Communication.SignalCapacityAndWires` | Core | `zero` | `D-CORE-014` | 14 |
| `Dao.Core.Communication.SignalOrigin` | Core | `zero` | `D-CORE-018` | 9 |
| `Dao.Core.Communication.SubsystemFactorization` | Core | `zero` | `D-CORE-098` | 0 |
| `Dao.Core.Communication.TotalCostPhaseMap` | Core | `zero` | `D-CORE-023` | 7 |
| `Dao.Core.Communication.TribalCutAlignment` | Core | `zero` | `D-CORE-024` | 4 |
| `Dao.Core.Communication.TwoSpeedCompression` | Core | `zero` | `D-CORE-023` | 7 |
| `Dao.Core.Dissipation.CatalyticBlock` | Core | `zero` | `D-CORE-026` | 10 |
| `Dao.Core.Dissipation.CatalyticComposition` | Core | `zero` | `D-CORE-026` | 10 |
| `Dao.Core.Dissipation.Deadlines` | Core | `zero` | `D-CORE-026` | 10 |
| `Dao.Core.Dissipation.MarginTransfer` | Core | `zero` | `D-CORE-027` | 4 |
| `Dao.Core.Dissipation.OrderedScale` | Core | `zero` | `D-CORE-026`, `D-CORE-067`, `D-CORE-068` | 42 |
| `Dao.Core.Dissipation.QuasiMetric` | Core | `zero` | `D-CORE-035`, `D-XMOD-004` | 10 |
| `Dao.Core.Dissipation.ReservePool` | Core | `zero` | `D-CORE-036`, `D-CORE-071` | 6 |
| `Dao.Core.Dissipation.StorageEscape` | Core | `zero` | `D-CORE-030` | 5 |
| `Dao.Core.Dissipation.TimeEnvelope` | Core | `zero` | `D-CORE-003`, `D-XMOD-004` | 11 |
| `Dao.Core.Extensions.AdaptiveHorizons` | Core | `zero` | `D-CORE-012`, `D-CORE-013` | 8 |
| `Dao.Core.Extensions.AttentionAndCompression` | Core | `zero` | `D-CORE-022` | 4 |
| `Dao.Core.Extensions.CompoundDynamics` | Core | `zero` | `D-CORE-034` | 5 |
| `Dao.Core.Extensions.ImpermanentBecoming` | Core | `zero` | `D-CORE-007`, `D-CORE-008` | 17 |
| `Dao.Core.Extensions.IntersubjectiveField` | Core | `zero` | `D-CORE-049`, `D-CORE-050` | 5 |
| `Dao.Core.Extensions.SituatedProjection` | Core | `zero` | `D-CORE-097` | 0 |
| `Dao.Core.Extensions.StrategicMultiAgent` | Core | `zero` | `D-CORE-100` | 0 |
| `Dao.Core.Kernel.Arithmetic` | Core | `zero` | `D-CORE-051` | 2 |
| `Dao.Core.Kernel.BeliefFilter` | Core | `zero` | `D-CORE-018` | 9 |
| `Dao.Core.Kernel.Boundaries` | Core | `zero` | `D-CORE-052`, `D-CORE-053`, `D-XMOD-001`, `D-XMOD-008`, `D-XMOD-009` | 71 |
| `Dao.Core.Kernel.ChoiceExamples` | Core | `zero` | `D-CORE-014` | 14 |
| `Dao.Core.Kernel.CommonReading` | Core | `zero` | `D-CORE-017` | 8 |
| `Dao.Core.Kernel.Continuation` | Core | `zero` | `D-CORE-002`, `D-CORE-023` | 14 |
| `Dao.Core.Kernel.Expression` | Core | `zero` | `D-CORE-002` | 7 |
| `Dao.Core.Kernel.FiniteLog` | Core | `zero` | `D-CORE-016`, `D-XMOD-001`, `D-XMOD-008` | 18 |
| `Dao.Core.Kernel.FiniteReading` | Core | `zero` | `D-CORE-062` | 5 |
| `Dao.Core.Kernel.FiniteResponse` | Core | `zero` | `D-CORE-014` | 14 |
| `Dao.Core.Kernel.Fixpoint` | Core | `zero` | `D-CORE-025`, `D-CORE-026`, `D-CORE-065`, `D-CORE-066`, `D-CORE-067`, `D-CORE-068`, `D-XMOD-003` | 66 |
| `Dao.Core.Kernel.Guarantee` | Core | `zero` | `D-CORE-059` | 6 |
| `Dao.Core.Kernel.Handoff` | Core | `zero` | `D-CORE-010` | 14 |
| `Dao.Core.Kernel.JointKernel` | Core | `zero` | `D-CORE-018`, `D-CORE-082`, `D-CORE-083`, `D-XMOD-001`, `D-XMOD-003` | 22 |
| `Dao.Core.Kernel.Link` | Core | `zero` | `D-CORE-041` | 3 |
| `Dao.Core.Kernel.Observation` | Core | `zero` | `D-CORE-014`, `D-CORE-015`, `D-CORE-060`, `D-CORE-061`, `D-CORE-062`, `D-CORE-063`, `D-CORE-064`, `D-XMOD-001`, `D-XMOD-002`, `D-XMOD-006` | 63 |
| `Dao.Core.Kernel.OneOperator` | Core | `zero` | `D-CORE-041` | 3 |
| `Dao.Core.Kernel.Openness` | Core | `zero` | `D-CORE-054`, `D-CORE-080`, `D-CORE-081` | 17 |
| `Dao.Core.Kernel.ResponseDiagnosis` | Core | `zero` | `D-CORE-014` | 14 |
| `Dao.Core.Kernel.Unfolding` | Core | `zero` | `D-CORE-001`, `D-CORE-069`, `D-CORE-070` | 30 |
| `Dao.Core.Kernel.Unit` | Core | `zero` | `D-CORE-041`, `D-CORE-045` | 8 |
| `Dao.Core.Meta` | Core | `zero` | `D-CORE-058` | 3 |
| `Dao.Core.Models.LandedCatch` | Core | `zero` | `D-CORE-028` | 4 |
| `Dao.Core.Models.LivingUnit` | Core | `zero` | `D-CORE-042` | 2 |
| `Dao.Core.Models.LosableUnit` | Core | `zero` | `D-CORE-043` | 2 |
| `Dao.Core.Models.Witnesses` | Core | `zero` | `D-CORE-029` | 4 |
| `Dao.Core.Number.ComplexAlgebra` | Core | `zero` | `D-CORE-093` | 3 |
| `Dao.Core.Number.ComplexGenesis` | Core | `zero` | `D-CORE-093` | 3 |
| `Dao.Core.Number.CounterMachine` | Core | `zero` | `D-CORE-090`, `D-XMOD-012` | 9 |
| `Dao.Core.Number.ModalFixpoint` | Core | `zero` | `D-CORE-089`, `D-XMOD-012` | 8 |
| `Dao.Core.Number.NumberArithmetic` | Core | `zero` | `D-CORE-088`, `D-XMOD-012` | 7 |
| `Dao.Core.Number.NumberGenesis` | Core | `zero` | `D-CORE-084`, `D-XMOD-011` | 21 |
| `Dao.Core.Number.ScaleObstructions` | Core | `zero` | `D-CORE-085`, `D-XMOD-011` | 23 |
| `Dao.Core.Number.StockInitiality` | Core | `zero` | `D-CORE-087`, `D-XMOD-012` | 6 |
| `Dao.Core.Number.ZeroBoundary` | Core | `zero` | `D-CORE-086`, `D-XMOD-012` | 8 |
| `Dao.Core.SelfKeeping.ComingBack` | Core | `zero` | `D-CORE-032` | 18 |
| `Dao.Core.SelfKeeping.GoingOn` | Core | `zero` | `D-CORE-032` | 18 |
| `Dao.Core.SelfKeeping.MutualMaking` | Core | `zero` | `D-CORE-032` | 18 |
| `Dao.Core.SelfKeeping.Rebuilding` | Core | `zero` | `D-CORE-032` | 18 |
| `Dao.Core.SelfKeeping.Renewal` | Core | `zero` | `D-CORE-032` | 18 |
| `Dao.Core.SelfKeeping.RunningDown` | Core | `zero` | `D-CORE-032` | 18 |
| `Dao.Core.SelfKeeping.SelfKeeping` | Core | `zero` | `D-CORE-032` | 18 |
| `Dao.Core.SelfKeeping.Upkeep` | Core | `zero` | `D-CORE-032` | 18 |
| `Dao.Core.Structure.Carrier` | Core | `zero` | `D-CORE-056` | 9 |
| `Dao.Core.Structure.CausalAbstraction` | Core | `zero` | `D-CORE-023` | 7 |
| `Dao.Core.Structure.CausalCompression` | Core | `zero` | `D-CORE-023`, `D-XMOD-002` | 13 |
| `Dao.Core.Structure.CausalPoset` | Core | `zero` | `D-CORE-009`, `D-CORE-078`, `D-CORE-079`, `D-XMOD-006` | 41 |
| `Dao.Core.Structure.ChoiceAfterExtension` | Core | `zero` | `D-CORE-092` | 4 |
| `Dao.Core.Structure.ChoiceScope` | Core | `zero` | `D-CORE-002` | 7 |
| `Dao.Core.Structure.CompositionalRefinementCost` | Core | `zero` | `D-CORE-026` | 10 |
| `Dao.Core.Structure.CoupledEndogenousRevision` | Core | `zero` | `D-CORE-092` | 4 |
| `Dao.Core.Structure.CoupledWeb` | Core | `zero` | `D-CORE-045` | 5 |
| `Dao.Core.Structure.CoveringAndGluing` | Core | `zero` | `D-CORE-038`, `D-CORE-075`, `D-CORE-076`, `D-CORE-077` | 29 |
| `Dao.Core.Structure.DynamicWriteGraph` | Core | `zero` | `D-CORE-021` | 21 |
| `Dao.Core.Structure.EncounterSediment` | Core | `zero` | `D-CORE-091` | 4 |
| `Dao.Core.Structure.FalsifiabilityBoundary` | Core | `zero` | `D-CORE-016` | 12 |
| `Dao.Core.Structure.GaugeAndCompositionalAtlas` | Core | `zero` | `D-CORE-091` | 4 |
| `Dao.Core.Structure.GluingObstruction` | Core | `zero` | `D-CORE-077` | 8 |
| `Dao.Core.Structure.GroupFactorization` | Core | `zero` | `D-CORE-039` | 4 |
| `Dao.Core.Structure.HandoffQuery` | Core | `zero` | `D-CORE-010` | 14 |
| `Dao.Core.Structure.HeytingCoproduct` | Core | `zero` | `D-CORE-037`, `D-CORE-077` | 11 |
| `Dao.Core.Structure.HorizonAtlas` | Core | `zero` | `D-CORE-045`, `D-CORE-046`, `D-XMOD-002` | 14 |
| `Dao.Core.Structure.HypergraphGluing` | Core | `zero` | `D-CORE-077` | 8 |
| `Dao.Core.Structure.JointChoice` | Core | `zero` | `D-CORE-044` | 8 |
| `Dao.Core.Structure.MacroUnit` | Core | `zero` | `D-CORE-044` | 8 |
| `Dao.Core.Structure.OpenCarrierDynamics` | Core | `zero` | `D-CORE-092` | 4 |
| `Dao.Core.Structure.OpenInterfaceContracts` | Core | `zero` | `D-CORE-044` | 8 |
| `Dao.Core.Structure.OpenRevision` | Core | `zero` | `D-CORE-092` | 4 |
| `Dao.Core.Structure.OrderAndCycles` | Core | `zero` | `D-CORE-035`, `D-CORE-036`, `D-CORE-071`, `D-CORE-072`, `D-XMOD-004` | 24 |
| `Dao.Core.Structure.ProcessTransfer` | Core | `zero` | `D-CORE-047` | 2 |
| `Dao.Core.Structure.RecordedFeeding` | Core | `zero` | `D-CORE-032` | 18 |
| `Dao.Core.Structure.RecursiveUnit` | Core | `zero` | `D-CORE-044` | 8 |
| `Dao.Core.Structure.RefinementDelayPhase` | Core | `zero` | `D-CORE-026` | 10 |
| `Dao.Core.Structure.ReserveDuration` | Core | `zero` | `D-CORE-032` | 18 |
| `Dao.Core.Structure.SelfReferenceBoundary` | Core | `zero` | `D-CORE-055` | 3 |
| `Dao.Core.Structure.SpineBus` | Core | `zero` | `D-CORE-091` | 4 |
| `Dao.Core.Structure.StandardSoundness` | Core | `zero` | `D-CORE-092` | 4 |
| `Dao.Core.Structure.SurgicalIntervention` | Core | `zero` | `D-CORE-020`, `D-CORE-073`, `D-CORE-074`, `D-XMOD-002`, `D-XMOD-006` | 28 |
| `Dao.Core.Structure.SymmetryComposition` | Core | `zero` | `D-CORE-095` | 3 |
| `Dao.Core.Structure.TransformDynamicsBridge` | Core | `zero` | `D-CORE-091` | 4 |
| `Dao.Core.Structure.UnifiedDynamicsBus` | Core | `zero` | `D-CORE-091` | 4 |
| `Dao.Core.Structure.Vocabulary` | Core | `zero` | `D-CORE-055` | 3 |
| `Dao.Core.Structure.ZiOperator` | Core | `zero` | `D-CORE-045`, `D-CORE-046`, `D-XMOD-002` | 14 |
| `Dao.Core.WenSemantics.DifferentialRing` | Core | `zero` | `D-CORE-040` | 3 |
| `Dao.Core.WenSemantics.FocusCombinators` | Core | `zero` | `D-CORE-076` | 3 |
| `Dao.Core.WenSemantics.GradableScaleDrift` | Core | `zero` | `D-CORE-096` | 4 |
| `Dao.Core.WenSemantics.GrammarDynamicsMap` | Core | `zero` | `D-CORE-056`, `D-CORE-076` | 12 |
| `Dao.Core.WenSemantics.RehearsalAndMing` | Core | `zero` | `D-CORE-046` | 3 |
| `Dao.Core.WenSemantics.SituationOperator` | Core | `zero` | `D-CORE-056`, `D-CORE-057` | 13 |
| `Dao.Core.WenSemantics.XingConvSound` | Core | `zero` | `D-CORE-094` | 3 |
| `Dao.Core.WenSemantics.XingDesc` | Core | `zero` | `D-CORE-094` | 3 |
| `Dao.Core.WenSemantics.XingDescCheck` | Core | `zero` | `D-CORE-094` | 3 |
| `Dao.Core.WenSemantics.XingDescTyping` | Core | `zero` | `D-CORE-094` | 3 |
| `Dao.Core.WenSemantics.XingEnvBoundary` | Core | `zero` | `D-CORE-094` | 3 |
| `Dao.Core.WenSemantics.XingInferSound` | Core | `zero` | `D-CORE-094` | 3 |
| `Dao.Core.WenSemantics.XingNbeCheck` | Core | `zero` | `D-CORE-094` | 3 |
| `Dao.Core.WenSemantics.XingUnifiedMeta` | Core | `zero` | `D-CORE-094` | 3 |
| `Dao.Learning.Discrete.FiniteBudgetGenesis` | Learning | `zero` | `D-LRN-024` | 0 |
| `Dao.Learning.Discrete.FiniteCapacityDilution` | Learning | `zero` | `D-LRN-024` | 0 |
| `Dao.Learning.Discrete.OpenCompositionalGenesis` | Learning | `zero` | `D-LRN-024` | 0 |
| `Dao.Learning.Discrete.RelationalGenesis` | Learning | `zero` | `D-LRN-007`, `D-LRN-008` | 8 |
| `Dao.Learning.Discrete.SlackPersistencePhase` | Learning | `zero` | `D-LRN-024` | 0 |
| `Dao.Learning.Neural.AttentionAndICL` | Learning | `mathlib` | `D-LRN-001`, `D-LRN-012`, `D-LRN-013`, `D-LRN-014` | 17 |
| `Dao.Learning.Neural.BooleanFourierSensitivity` | Learning | `mathlib` | `D-LRN-021` | 3 |
| `Dao.Learning.Neural.BoundedMemorySampleWall` | Learning | `mathlib` | `D-LRN-026` | 0 |
| `Dao.Learning.Neural.CompressionAndGrokking` | Learning | `mathlib` | `D-LRN-003`, `D-LRN-006`, `D-LRN-020`, `D-LRN-021`, `D-LRN-022` | 25 |
| `Dao.Learning.Neural.CompressionBridge` | Learning | `mathlib` | `D-LRN-002`, `D-LRN-004`, `D-LRN-011` | 6 |
| `Dao.Learning.Neural.DepthCircuitSeparation` | Learning | `mathlib` | `D-LRN-021` | 3 |
| `Dao.Learning.Neural.EoSConeProjection` | Learning | `mathlib` | `D-LRN-005`, `D-LRN-015`, `D-LRN-017` | 12 |
| `Dao.Learning.Neural.EoSHypocoerciveTube` | Learning | `mathlib` | `D-LRN-005`, `D-LRN-015`, `D-LRN-016`, `D-LRN-017` | 15 |
| `Dao.Learning.Neural.GenesisChainGeneralizations` | Learning | `mathlib` | `D-LRN-025` | 0 |
| `Dao.Learning.Neural.NonConcentratedSpectralDiscovery` | Learning | `mathlib` | `D-LRN-023` | 3 |
| `Dao.Learning.Neural.NonlinearSpectralDiscovery` | Learning | `mathlib` | `D-LRN-023` | 3 |
| `Dao.Learning.Neural.ResidualAndNorm` | Learning | `mathlib` | `D-LRN-009` | 4 |
| `Dao.Learning.Neural.ResidualReadout` | Learning | `mathlib` | `D-LRN-009` | 4 |
| `Dao.Learning.Neural.SuperpositionAndLoRA` | Learning | `mathlib` | `D-LRN-010`, `D-LRN-018`, `D-LRN-019` | 10 |
| `Dao.Learning.Neural.SymmetrySplitting` | Learning | `mathlib` | `D-LRN-023` | 3 |
| `Dao.Learning.Neural.SymmetrySplittingDynamics` | Learning | `mathlib` | `D-LRN-023` | 3 |

## `unmapped_yet` Dynamics (27)

| ID | Rank | Family | Title | Modules |
|---|---|---|---|---|
| `D-ALN-029` | Alignment | `06_governance_timing_harmony` | Wasm核与整数语义 | `Dao.Alignment.Runtime.WasmCodec`, `Dao.Alignment.Runtime.BitArithmetic`, `Dao.Alignment.Runtime.WasmAst` |
| `D-ALN-030` | Alignment | `06_governance_timing_harmony` | Wasm编码与ULEB段序 | `Dao.Alignment.Runtime.WasmCodec`, `Dao.Alignment.Runtime.WasmSemantics` |
| `D-ALN-031` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm标量层 | `Dao.Alignment.Runtime.VerdictWasmScalars` |
| `D-ALN-032` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm切面层 | `Dao.Alignment.Runtime.VerdictWasmCuts` |
| `D-ALN-033` | Alignment | `06_governance_timing_harmony` | 验证裁决Wasm顶层 | `Dao.Alignment.Runtime.VerdictWasmModule`, `Dao.Alignment.Runtime.DcertWasmParser` |
| `D-ALN-057` | Alignment | `06_governance_timing_harmony` | 迟滞放开之三时界 | `Dao.Alignment.Theory.VoluntaryRelease`, `Dao.Alignment.Theory.ConstrainedAuthority` |
| `D-ALN-058` | Alignment | `03_dissipation_viability` | 压缩溢出与四相三壁 | `Dao.Alignment.Theory.CompressionSpillover` |
| `D-ALN-059` | Alignment | `02_observation_fiber` | 窄道分拆与零样本组合 | `Dao.Alignment.Theory.CompositionalBottleneck` |
| `D-ALN-060` | Alignment | `04_boundary_gluing_feedback` | 扩容承接与二付偿界 | `Dao.Alignment.Theory.GenesisSeamBridge` |
| `D-ALN-061` | Alignment | `04_boundary_gluing_feedback` | 开放承体扩容与准入余量 | `Dao.Alignment.Theory.OpenBearerExpansion` |
| `D-ALN-062` | Alignment | `03_dissipation_viability` | 稀缺轮替、亏欠账与硬底界 | `Dao.Alignment.Theory.ScarcityTragedyProcedures` |
| `D-ALN-063` | Alignment | `03_dissipation_viability` | 多方抑极廊道与误伤自由界 | `Dao.Alignment.Theory.AntiMaximizerCorridor` |
| `D-ALN-064` | Alignment | `06_governance_timing_harmony` | 加密护栏审计四壁：探针提取、审查遗漏、事后滞后与披露边界 | `Dao.Alignment.Quantitative.SafeguardAuditWalls`, `Dao.Alignment.Quantitative.LinkedCommitmentWalls`, `Dao.Alignment.Quantitative.VerifierCompositionWalls`, `Dao.Alignment.Quantitative.GradedRiskVerification` |
| `D-ALN-065` | Alignment | `06_governance_timing_harmony` | 验证Xing核校验Wasm模块 | `Dao.Alignment.Runtime.XingWasmCore`, `Dao.Alignment.Runtime.XingLevelWasm`, `Dao.Alignment.Runtime.XingLevelDecWasm`, `Dao.Alignment.Runtime.XingLevelApiWasm`, `Dao.Alignment.Runtime.XingTmWasm`, `Dao.Alignment.Runtime.XingTmGateWasm`, `Dao.Alignment.Runtime.XingTypeWasm`, `Dao.Alignment.Runtime.XingWasmModule` |
| `D-ANAL-039` | Analysis | `07_walls_logic_particles` | 商化 Aczel 集合宇宙与索引归纳族 | `Dao.Analysis.Logic.AczelUniverse` |
| `D-ANAL-040` | Analysis | `07_walls_logic_particles` | 有界纯理形演算相对一致性模型 | `Dao.Analysis.Logic.XingConsistency`, `Dao.Analysis.Logic.XingConsistency.Semantics`, `Dao.Analysis.Logic.XingConsistency.Soundness`, `Dao.Analysis.Logic.XingConsistency.StratifiedModel`, `Dao.Analysis.Logic.XingConsistency.CheckerBound`, `Dao.Analysis.Logic.XingConsistency.CheckerDirect` |
| `D-ANAL-041` | Analysis | `05_quant_learning_dynamics` | 多簇多尺度与切换活动之谱毯凝聚 | `Dao.Analysis.Dynamics.MultiScaleSpectralBlanket` |
| `D-ANAL-042` | Analysis | `03_dissipation_viability` | 对抗存续博弈、平均收益漂移与并行重复衰减间隙 | `Dao.Analysis.Decision.AdversarialViabilityGames`, `Dao.Analysis.Dynamics.BandwidthDriftThreshold`, `Dao.Analysis.Dynamics.MultivariateDataRateWall` |
| `D-ANAL-043` | Analysis | `04_boundary_gluing_feedback` | 定量上边缘扩张与有限复形局域三角检测 | `Dao.Analysis.Geometry.CoboundaryLocalTesting`, `Dao.Analysis.Geometry.WeisfeilerLemanBlindness` |
| `D-ANAL-044` | Analysis | `05_quant_learning_dynamics` | 含噪交接阈值：串行收缩、Kesten-Stigum 树重建与删失盲区 | `Dao.Analysis.Probability.NoisyHandoffThreshold` |
| `D-CORE-097` | Core | `01_unfolding_time` | 在位投射与见证承载者 | `Dao.Core.Extensions.SituatedProjection` |
| `D-CORE-098` | Core | `02_observation_fiber` | 因果写图与观测窗口之内生诱导 | `Dao.Core.Communication.CausalGraphOrigin`, `Dao.Core.Communication.SubsystemFactorization`, `Dao.Core.Communication.EndogenousCutEmergence` |
| `D-CORE-099` | Core | `01_unfolding_time` | 异步交错、马祖尔凯维奇迹与构造性 FLP 阻障 | `Dao.Core.Communication.AsyncInterleaving` |
| `D-CORE-100` | Core | `06_governance_timing_harmony` | 博弈均衡坍塌、布雷斯悖论、机制赤字与隔离托管重对齐 | `Dao.Core.Extensions.StrategicMultiAgent` |
| `D-LRN-024` | Learning | `05_quant_learning_dynamics` | 开放组合区分创生账本与笨基线等价 | `Dao.Learning.Discrete.OpenCompositionalGenesis`, `Dao.Learning.Discrete.FiniteBudgetGenesis`, `Dao.Learning.Discrete.FiniteCapacityDilution`, `Dao.Learning.Discrete.SlackPersistencePhase` |
| `D-LRN-025` | Learning | `05_quant_learning_dynamics` | 高阶正交不变多线性矩与样本下界 | `Dao.Learning.Neural.GenesisChainGeneralizations` |
| `D-LRN-026` | Learning | `05_quant_learning_dynamics` | 有限记忆流式学习器之样本与假设权衡壁 | `Dao.Learning.Neural.BoundedMemorySampleWall` |
