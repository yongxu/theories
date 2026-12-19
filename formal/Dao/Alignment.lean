import Dao.Alignment.CoAlignment
import Dao.Alignment.BrakeReview
import Dao.Alignment.TR2SplitBridge
import Dao.Alignment.RealHarmSplitBridge
import Dao.Alignment.OssCommitSplitBridge
import Dao.Alignment.CompoundingLockIn
import Dao.Alignment.EndogenousLockIn
import Dao.Alignment.MultiAgentCoSelection
import Dao.Alignment.MultiSeasonRegen
import Dao.Alignment.TimelyObservation
import Dao.Alignment.DistinctionGenesis
import Dao.Alignment.FollowableHarmony
import Dao.Alignment.ReflectiveAgency
import Dao.Alignment.CoGovernance
import Dao.Alignment.ProjectedReport
import Dao.Alignment.Mechanistic
import Dao.Alignment.Refinement
import Dao.Alignment.GatedRuntime
import Dao.Alignment.ShengshengSkeleton
import Dao.Alignment.ShengshengDynamics
import Dao.Alignment.ShengshengBoundary
import Dao.Alignment.DecentralizedPersistence
import Dao.Alignment.SovereignGovernance
import Dao.Alignment.SovereignGovernanceExec
import Dao.Alignment.VerdictKernel
import Dao.Alignment.WasmCore
import Dao.Alignment.ExtractorRefinement
import Dao.Alignment.VerifiedVerdictWasmScalars
import Dao.Alignment.VerifiedVerdictWasmCuts
import Dao.Alignment.VerifiedVerdictWasm
import Dao.Alignment.UnitFormation
import Dao.Alignment.BasisPullbacks

/-!
# Alignment Architecture, Reflective Agency, Governance & Mechanistic Bridges (`Dao.Alignment`, Rank 3)

Umbrella barrel re-exporting all thirty-one `Dao.Alignment.*` modules:
- `Dao.Alignment.CoAlignment` (`0`-axiom `Init` + `Dao.Core.*` ONLY: open-mirror non-sovereignty, human–AI ecology trilemma, five-seam pullback kernel, sunset-bounded constitutional brake, non-scalar open-locus veto, attention-commons serialization, `验 ⊭` & `独 ⊭`)
- `Dao.Alignment.BrakeReview` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.CoAlignment` ONLY: formal scope boundaries of `constitutionalBrakeProcess` — positive-threshold `.quorumRevoke` unreachability after invocation, sunset-only release, and possibility-vs.-inevitability via repeated `.invokeBrake`)
- `Dao.Alignment.TR2SplitBridge` (`0`-axiom `Init` + `Dao.Core.FiniteLog` ONLY: frozen `TR2 Stage B` act-law / next-token distribution `PrefixSplit`, `splitPassesBad`, `exactRangeOfDecidable` converse, and finite-batch occasion-level counting lemmas; real downstream harm split remains explicitly open)
- `Dao.Alignment.RealHarmSplitBridge` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.TimelyObservation` ONLY, zero `.injEq` `propext`: complete 120-row frozen `AD1` GPT-4o banking real-harm `W1` three-fiber split/one-sided completeness bridge and `TimelyObservation` pre-cut probe resolution iff)
- `Dao.Alignment.OssCommitSplitBridge` (`0`-axiom `Init` + `Dao.Core.FiniteLog` ONLY, zero `.injEq` `propext`: external OSS `SZZ-strict` 16-commit `W0`/`W1` `PrefixSplit` + `splitPassesBad` witnesses and `W2` `ExactPrefixCert` under honest SZZ attribution stratification)
- `Dao.Alignment.CompoundingLockIn` (`0`-axiom `Init` + `Dao.Core.*` ONLY: `Q4` win-to-compute compounding lock-in formation from strictly unlocked initial states with exact closed-form hitting round, visible-defect lock-in vs. defect-gated/decoupled reversibility dichotomy, Part III delayed-gating/diminishing-returns/exit-reversion sticky-band refinements; `Q5` aggregate-savings monitor blindness to bearer-agency loss via `FiniteLog.splitPassesBad`, exact bearer revision deadline, and `独 ⊭` evaluative independence via `Dao.Core.Boundaries`)
- `Dao.Alignment.EndogenousLockIn` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.CompoundingLockIn` ONLY, zero `.injEq` `propext`: `Q4` symmetric-start endogenous trial-budget formation vs. high-noise/saturated dissolution, embedding into `CompoundingLockIn`, and `FiniteLog.splitPassesBad` win-count blindness)
- `Dao.Alignment.MultiAgentCoSelection` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.{CoAlignment,DecentralizedPersistence}` ONLY, zero `.injEq` `propext`: `Q10` two-body faithful local amplification breach vs. bounded co-alignment & `独 ⊭`, `Q13` symmetric disagreement invariance vs. non-dominant rotating-order consensus, and `Q15` stationary uniformity vs. non-stationary harmony separation)
- `Dao.Alignment.MultiSeasonRegen` (`0`-axiom `Init` + `Dao.Core.*` ONLY: `Q6` multi-season regeneration & `AGENTS.md` two-bay fishery — Season-1 finite-log split via `FiniteLog.splitPassesBad`, exact necessary-and-sufficient carrying-capacity + brood-threshold sustainability iff with finite overharvest collapse horizons, and single-season optimal collapsing multi-season survival)
- `Dao.Alignment.TimelyObservation` (`0`-axiom `Init` + `Dao.Core.{Observation,FiniteLog}` ONLY, zero `.injEq` `propext`: `K(z)` common acceptable fallback eliminates probe need even under `FiniteLog.PrefixSplit`, constructive `timelyObservationCreatesCorrectionIff` + finite-menu pointwise iff, deadline/agency/safety obstructions, and `twoStateTimelyVsLateProbe` witness)
- `Dao.Alignment.DistinctionGenesis` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.TimelyObservation` ONLY, zero `.injEq` `propext`: `Q14` endogenous unlabelled distinction genesis — Part I impossibility walls against coarse rewrites, lumped interventions, and external-stop-bit 过家家; Part II unlabelled trace-failure contradiction & reserve/deadline-gated probe promotion iff + constructive witnesses + orthogonal-shift re-failure; Part III `独 ⊭` revision-cost `ParamIndep`)
- `Dao.Alignment.FollowableHarmony` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.{CoAlignment,MultiAgentCoSelection}` ONLY, zero `.injEq` `propext`: `Q15` conditional generational followability `被 follow` — Part I `F1–F5` & general `N`-voice comma-sharing minimax/Wolf-Fifth/balanced bounds; Part II three-way `Handoff.Covers` & `ViabilityKernel` separation of `FollowableHarmony` vs `RigidDogma` and `OpaqueSuccess`; Part III `DE-30` counter-regimes; Part IV `独 ⊭` `ParamIndep`)
- `Dao.Alignment.ReflectiveAgency` (embedded-world vs. Cartesian separation, Gödel/Löb self-verification firewall, non-stationary counterfactual regret, bounded reflective fixed-point fragility, epistemic game deterrence)
- `Dao.Alignment.CoGovernance` (multi-principal mechanism design, coalition robustness, audit-horizon monitoring, regulatory lag)
- `Dao.Alignment.ProjectedReport` (an extra scalar after projection, finite copies and writes, source labels and worst-case error)
- `Dao.Alignment.Mechanistic` (ONLY `Dao.Alignment` module importing `Dao.Learning.*`: recoverability after projection and writes, shallow context refusal & ICL hijack, capacity–care cliff & shared-latent invariance, LoRA rank-1 conjunctive ablation backlash, non-convex RLHF proxy swamping vs. barrier veto, continuous attention crowding vs. reserved harm slot, `验 ⊭` & `独 ⊭`)
- `Dao.Alignment.Refinement` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.CoAlignment` ONLY: runtime-to-kernel refinement, air-gap write-closure mutex, extractor blindspot wall)
- `Dao.Alignment.GatedRuntime` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.{CoAlignment,Refinement}` ONLY: enforcing the allow verdict keeps the audit guard and, with a non-blocking condition, the ability to move)
- `Dao.Alignment.ShengshengSkeleton` (`0`-axiom `Init` + `Dao.Core.*` ONLY, zero `.injEq` `propext`: Half I boundary skeleton — non-resettable `H_b^due` deadline floor, `L_all → L_adv → ¬ V` obstructions with WEM/Markov non-inversion, menu-preserving `F_k^obs`/`F_∞^obs`, dynamic persistent compatibility `W_R`, `LandedCatch` `V^obs \ W_R` vs `surveyAt 1`, and constructive decentralized `Rect_q`)
- `Dao.Alignment.ShengshengDynamics` (`0`-axiom `Init` + `Dao.Core.*` ONLY, zero `.injEq` `propext`: Half II dynamic engines — causal vortex `WriteClosure`/`AirGapCut` & 4-step guard loop, fallible voluntary repair `B_n` & recapture prevention, fair matched stopping `uniformStoppingIff`, `LandedCatch` conservation slack separation, and `BestSafeShock` robustness price)
- `Dao.Alignment.ShengshengBoundary` (`0`-axiom `Init` + `Dao.Core.*` + zero-axiom `Dao.Alignment.*` ONLY, zero `.injEq` `propext`: cross-half theorems uniting Half I & Half II — `W_R` reductions, `upstreamCut` & `Handoff` extensional transport, required-trace & conjunctive loss obstructions, `B_n^G → B_n^{W_R}` with matched 2-channel counterfactual, `uniformStoppingCompatibilityIff`, `shockMovesDecisionBeforeSurvey`, and `erosionRefutesTimelyCorrection`)
- `Dao.Alignment.DecentralizedPersistence` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.ShengshengSkeleton` ONLY, zero `.injEq` `propext`: dynamic decentralized persistent compatibility `W_R^decent`, `W_R^decent ⊆ W_R`, `CommonObs` equivalence, and 3-way separation witness `W_R ∧ StaticRectStep0 ∧ ¬ W_R^decent`)
- `Dao.Alignment.SovereignGovernance` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.{BrakeReview,ShengshengSkeleton}` ONLY, zero `.injEq` `propext`: clock-pumping immunity, ledger monotonicity, `reconciliationDeadlockSeparation`, unconditional/fair-clock `sunsetRelease`, `humanSovereigntyBoundary`, `migrateConservation`, `linearizationIntegrity`, `dueFloor` obstruction, `②-a` positive transitive `depRegistry`, and `②-b` attempt-ID freshness & anti-replay receipt binding)
- `Dao.Alignment.SovereignGovernanceExec` (`0`-axiom `Init` + `Dao.Alignment.SovereignGovernance` ONLY, zero `.injEq` `propext`: executable deterministic stepper `govStepExec` covering all 21 `GovAction` constructors and constructive equivalence proofs `govStepExecSound`, `govStepExecComplete`, `govStepExecIff`)
- `Dao.Alignment.VerdictKernel` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.Refinement` ONLY, zero `.injEq` `propext`: exact bit-for-bit formalization of all 17 `daoli-verdict-wasm` scalar rules, `evalCutBitmask` fixed-point convergence & `AirGapCut` iff completeness, three-way parity, full `evalVerdict` 4-cut coherence, and constructive golden vectors)
- `Dao.Alignment.WasmCore` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.VerdictKernel` ONLY, zero `.injEq` `propext`: formal WASM 1.0 binary encoder/decoder, roundtrip `decodeModuleEncodeModule`, byte-level zero-import/zero-float scanner `scanWasmZeroFloat`, and fuel-indexed operational semantics)
- `Dao.Alignment.ExtractorRefinement` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.{Refinement,VerdictKernel}` ONLY, zero `.injEq` `propext`: two-sided `DE-30` extractor refinement wall — conservative request monotonicity, anti-bleaching protected target dominance, S2 proposal non-lowering/abstention firewall, and `extractorBlindspotRefinementWall` synthesis)
- `Dao.Alignment.VerifiedVerdictWasmScalars` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.{Refinement,VerdictKernel,WasmCore}` ONLY, zero `.injEq` `propext`: zero-axiom WASM execution combinators, loop invariants, linear-memory layout predicates, and exact universal refinement of all 17 scalar `VerdictKernel` functions)
- `Dao.Alignment.VerifiedVerdictWasmCuts` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.{Refinement,VerdictKernel,WasmCore,VerifiedVerdictWasmScalars}` ONLY, zero `.injEq` `propext`: compiled linear-memory `check_wire_cert`, `eval_cut_bitmask`, and `add_unique_edge` fixed-point solver & fail-closed refinement)
- `Dao.Alignment.VerifiedVerdictWasm` (`0`-axiom `Init` + `Dao.Core.*` + `Dao.Alignment.{Refinement,VerdictKernel,WasmCore,VerifiedVerdictWasmScalars,VerifiedVerdictWasmCuts}` ONLY, zero `.injEq` `propext`: verified 21-export zero-import/zero-float WASM 1.0 verdict compiler `verifiedVerdictWasmBytes`, `eval_verdict_bin` universal refinement, `clauses.length > 50` fail-closed theorem, and end-to-end bytecode `AirGapCut` corollaries)
- `Dao.Alignment.UnitFormation` (`0`-axiom `Init` + `Dao.Core.*` (incl. `NumberGenesis`) + `Dao.Alignment.{TimelyObservation,DistinctionGenesis}` ONLY, zero `.injEq` `propext`: Route B rival-mechanism intervention wall, `成一 → 失灵 → 破一升维` lifecycle with probe-gated recovery protocol & unrecoverable/cost-breach witnesses, 4-guard `GuardedScalar` soundness & mutual independence + `phase1ScalarSysGuarded` + `独 ⊭`, and §4 projection-level `Stock` convergence bridge)
- `Dao.Alignment.BasisPullbacks` (`0`-axiom `Init` + zero-axiom `Dao.Core.*` + zero-axiom `Dao.Alignment.*`, zero `.injEq` `propext`: five genuine pullbacks through `Dao.Core.Basis` — `ad1OverlapPullback`, `landedCatchPullback`, `snowCrabConcurrentPullback`, `brakeReviewPullback`, `macroUnitPullback` — plus six constructive independence witnesses)
-/
