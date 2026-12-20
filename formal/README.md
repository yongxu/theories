# Dao Formal Spine (`formal/`)

> **Start here for the Lean 4 codebase.** For the conceptual 7-chapter mathematical walkthrough, see [`../docs/KERNEL.md`](../docs/KERNEL.md) ([`中文`](../docs/KERNEL.zh.md)). For the **auto-generated, complete module inventory** (every file, rank, axiom tier, declaration contract, and pin tag), see **[`INDEX.md`](INDEX.md)** (generated from [`layers.toml`](layers.toml) — never hand-counted in prose).

## 1. Sixty-Second Architecture Map (4 Ranks · 19 Sub-Namespaces)

The formal spine is a strict acyclic 4-rank hierarchy enforced by [`layers.toml`](layers.toml) and [`scripts/check_architecture.py`](scripts/check_architecture.py). Every zero-axiom module compiles strictly against Lean `Init` with zero `Mathlib` imports and **zero `.injEq` exemptions**, verified independently by `formal/core-isolated` and [`Dao.Test.Axioms`](Dao/Test/Axioms.lean).

```text
formal/Dao/   (Complete auto-generated inventory → formal/INDEX.md)
│
├── Rank 0 · Core/                  [0-axiom · Init-only · formal/core-isolated]
│   ├── Kernel/        ★ MINIMAL GENERATING KERNEL (Start Here!)
│   │                    Unfolding → Observation → Fixpoint (BestSound/Gfp/Lfp) → JointKernel → Unit
│   │                    + Boundaries & FiniteLog (验 ⊭, 独 ⊭), Continuation, Guarantee,
│   │                      Handoff, CommonReading, FiniteReading, Openness, Arithmetic
│   ├── Dissipation/     OrderedScale, Deadlines, QuasiMetric, MarginTransfer, ReservePool,
│   │                    StorageEscape, TimeEnvelope
│   ├── Structure/       OrderAndCycles, HorizonAtlas, CoveringAndGluing, CoupledWeb, ZiOperator,
│   │                    MacroUnit, SurgicalIntervention, CausalCompression, CausalPoset,
│   │                    DynamicWriteGraph, GroupFactorization, HeytingCoproduct, SelfReferenceBoundary
│   ├── Communication/   ProbeCycle, LocalDependence, LocalRegeneration, RepairEvidence, Completion,
│   │                    SerialStream, NondetSerialSync, AdaptiveSerialSync, CrossModelTransfer,
│   │                    CrossModelResourceControl, OperatorGenesis
│   ├── Models/          [Extension] LandedCatch, LivingUnit, LosableUnit, Witnesses
│   ├── Number/          [Extension] NumberGenesis → ScaleObstructions → ZeroBoundary → StockInitiality
│   │                    → NumberArithmetic → ModalFixpoint → CounterMachine
│   ├── WenSemantics/    [Extension] SituationOperator, FocusCombinators, RehearsalAndMing, DifferentialRing
│   ├── Extensions/      [Extension] AdaptiveHorizons, AttentionAndCompression, CompoundDynamics,
│   │                    ImpermanentBecoming, IntersubjectiveField
│   └── Meta.lean        [Meta tooling · std 3-ax] Pillar retrieval attributes & reflection
│
├── Rank 1 · Analysis/              [Mathlib 3-axiom · Strictly Domain-Free]
│   ├── Geometry/        BaseNorm, EuclideanProjection, WillemsDissipative, QuantumExactSlice
│   ├── Probability/     Divergences (TV = baseDist, KL/DV, mixture-KL), RationalStochastic, RationalInterval
│   ├── Dynamics/        ContractionAndTracking, DescentAndInvariance, Envelopes, MetastabilityAndFlux
│   ├── Quotients/       QuantitativeLift, DeterministicQuotientBridge, AdaptiveQuotientRollout, ProbAdaptiveSync
│   └── Decision/        Blackwell, ActionValue, ProbeControl, ReadBudget, BeliefSynthesis,
│                        GameEquilibrium, SequentialDetection (Ville, Wald–Chernoff, mixture-Wald)
│
├── Rank 2 · Learning/              [Neural & Discrete Learning Dynamics]
│   ├── Discrete/        (0-ax) RelationalGenesis
│   └── Neural/          (Mathlib 3-ax) ResidualAndNorm, AttentionAndICL, SuperpositionAndLoRA,
│                        CompressionAndGrokking, CompressionBridge, EoSConeProjection, EoSHypocoerciveTube
│
├── Rank 3 · Alignment/             [Alignment Theory, Governance, Verified Runtime & Evidence]
│   ├── Theory/          (0-ax) CoAlignment, BrakeReview, CompatCore, VortexAndRepair, CompatBoundary,
│   │                    DecentralizedCompat, DecentralizedCellWitnesses, TimelyObservation,
│   │                    CompoundingLockIn, EndogenousLockIn, MultiAgentCoSelection, MultiSeasonRegen,
│   │                    DistinctionGenesis, GenerationalHandoff, GuardedScalar, StockUnitBridge, UnitFormation
│   ├── Governance/      (0-ax) GovState, GovRegistry, GovInvariants, GovFairness, GovV5Contract, GovExec, VoteHandoff
│   ├── Runtime/         (0-ax) AuditGuard, GatedRuntime, BitArithmetic, VerdictKernel, WasmAst, WasmCodec,
│   │                    WasmSemantics, VerdictWasmScalars, VerdictWasmCuts, VerdictWasmModule, ExtractorRefinement
│   ├── Evidence/        (0-ax) Frozen empirical split bridges (TR2SplitBridge, RealHarmSplitBridge)
│   ├── Quantitative/    (Mathlib 3-ax) CoGovernance, ReflectiveAgency, ProjectedReport
│   └── Bridges/         (Mathlib 3-ax) Mechanistic (SOLE 1-way bridge allowed to import Dao.Learning.*)
│
├── Quarantined (Tier 3)            [Isolated in DaoQuarantined · Excluded from Dao.Alignment barrel]
│   └── Dao.Alignment.OssCommitSplitBridge  (preserved path-stable for FREEZE-SPEC audit honesty)
│
└── Test/ & Tools/                  Dao.Test.Axioms (auto-discovered sweep + declaration contracts)
                                    Dao.Tools.PhiExport (declaration/binder CLI exporter)
```

### Choose Your Path

| Goal | Start Here |
|---|---|
| Grasp the generating mathematics in 5 minutes | [`../docs/KERNEL.md`](../docs/KERNEL.md) ([`中文`](../docs/KERNEL.zh.md)) → [`Dao.Core.Kernel`](Dao/Core/Kernel/Unit.lean) |
| Inspect every module, axiom tier & contract | [`INDEX.md`](INDEX.md) (machine-generated) + [`Dao.Test.Axioms`](Dao/Test/Axioms.lean) |
| Audit Alignment claims, receipts & honest defeats | [`../docs/LOOP.md`](../docs/LOOP.md) → [`../empirical/TESTS.md`](../empirical/TESTS.md) → [`Dao.Alignment`](Dao/Alignment.lean) |
| Verify the zero-import WASM32 verdict emitter | [`../mirror/README.md`](../mirror/README.md) → [`VerdictWasmModule`](Dao/Alignment/Runtime/VerdictWasmModule.lean) |
| Check archived Lean libraries & red cards | [`../history/README.md`](../history/README.md) (`python3 -B -O history/query.py --red-cards`) |

---

## 2. Build, Worktree Reuse & Architecture Checks

```bash
# Per change: architecture & index parity + only the module you touched
python3 -B -O formal/scripts/check_architecture.py
./formal/lakew build Dao.<Rank>.<SubNamespace>.<Module>

# End of a big phase, or before a push/release: full verification once
(cd formal/core-isolated && lake build)
./formal/lakew build && ./formal/lakew test
```

When editing the [axiom policy](layers.toml), use `python3 -B formal/scripts/check_architecture.py --print-policy` to render the block between the two `POLICY_SPEC` markers in [the driver](Dao/Test/Axioms.lean). The block includes the call to the [shared sweep](Dao/Test/Audit.lean). Run `python3 -B -O formal/scripts/test_axiom_audit_negatives.py` to exercise it on small imported modules. Build `Dao.Test` to check both the audit and the [WASM consumer](Dao/Test.lean), which requires the no-import, round-trip and zero-float propositions.

<a id="worktree-dependencies"></a>
### Worktree dependencies

Use `./formal/lakew` from the repository root or `./lakew` inside `formal/`. On macOS, the first `build`, `env`, `test`, `exe`, `lean`, or `serve` in a linked worktree reuses the primary checkout's `.lake/packages` via APFS copy-on-write clones (shared initial blocks, local writes, private `.lake/build`). Reuse requires matching toolchain, lakefile, manifest, and clean pinned Git dependencies on the same volume; plain `lake` bypasses initialization. The independent `formal/core-isolated` build needs no Mathlib. See [`../AGENTS.md`](../AGENTS.md#verification) for shared-machine verification scale.

---

## 3. Quarantined Evidence (Tier 3)

> **Isolation boundary:** [`Dao.Alignment.OssCommitSplitBridge`](Dao/Alignment/OssCommitSplitBridge.lean) is **quarantined** (Tier 3). It stays path-stable so existing SHA-256 `FREEZE-SPEC.json` evidence remains auditable, is isolated into Lake library `DaoQuarantined`, is excluded from default targets and from the [`Dao.Alignment`](Dao/Alignment.lean) theory barrel, and is forbidden as an import from any Tier 1/2 module by [`check_architecture.py`](scripts/check_architecture.py). It is still axiom-audited by [`Dao.Test.Axioms`](Dao/Test/Axioms.lean).

---

## 4. Curated Flagship Theorems & Exact Hypotheses

*The `P1`–`P4` labels are kept strictly as a retrieval lens, not a claim that every dynamics splits orthogonally into four pillars. Every theorem below holds strictly under its stated hypotheses; symbol names resolve directly inside the linked `.lean` files.*

| Theme | Symbol & Module | Axiom Tier | Exact Core Statement (What Holds Inside the Model) |
|---|---|---|---|
| **Exact projection** | [`projectionExactIff`](Dao/Core/Kernel/Unfolding.lean) | `0-ax` | Micro- and macro-traces agree iff every micro-step projects and every macro-step lifts from each representative. |
| **Blindness split** | [`agreeRefutesClosedCert`](Dao/Core/Kernel/Observation.lean) | `0-ax` | Any indistinguishable pair `x ∼ y` with `P x ∧ ¬ P y` refutes soundness-plus-completeness for every `∼`-closed certificate. |
| **Finite Boolean reading** | [`solve` and `extendIff`](Dao/Core/Kernel/FiniteReading.lean) | `0-ax` | Return two listed cases with equal readings and opposite answers, or a correct lookup that abstains on unseen readings. If a correct reader fails on one added case and all prior cases remain, another reader can work exactly when the added reading is new. |
| **Vote handoff** | [`sameAfterMail` and `reauthorizeIff`](Dao/Alignment/Governance/VoteHandoff.lean) | `0-ax` | For one fixed session and runtime snapshot, the tally and prior vote status of every future sender suffice for identical final release and reauthorization queries after the same ballots. Authentication is external. |
| **Generational handoff** | [`harmonyTraceForShifts` and `harmonyArtifactHidesRevision`](Dao/Alignment/Theory/GenerationalHandoff.lean) | `0-ax` | Each admissible schedule has a recovering trace that preserves the modes and shocks in order, including repetitions. The current public record can reveal the mode while hiding whether revision is due. |
| **Unified fixed point** | [`kernelIffGfp`](Dao/Core/Kernel/Fixpoint.lean) · [`jointKernelIffBestSound`](Dao/Core/Kernel/JointKernel.lean) | `0-ax` | `ViabilityKernel`, `KnowsAlways`, and `JointKernel` are all instances of `BestSound` (`Gfp` of guarded `Box`). |
| **Finite-log wall (`验 ⊭`)** | [`splitPassesBad`](Dao/Core/Kernel/FiniteLog.lean) · [`exactRange`](Dao/Core/Kernel/FiniteLog.lean) | `0-ax` | Any sound prefix monitor passes a bad twin wherever admitted trajectories split after the prefix; exact iff no split (under DN-stability). |
| **Is–Ought wall (`独 ⊭`)** | [`ParamIndep.notEntails`](Dao/Core/Kernel/Boundaries.lean) | `0-ax` | A satisfiable dynamics law invariant under an evaluative parameter never entails a target that fails at a rival parameter. |
| **Unit & extension** | [`Triple.bodyLargest`](Dao/Core/Kernel/Unit.lean) · [`extensionIff`](Dao/Core/Kernel/Continuation.lean) | `0-ax` | An observed unit's `body` is its largest jointly safe & readable region; adding operations preserves equivalence iff `extensionIff`. |
| **Holonomy & gluing** | [`twistHolonomyRefutesGlobalSection`](Dao/Core/Structure/HorizonAtlas.lean) · [`ziComposeEmergesMacroZi`](Dao/Core/Structure/CoupledWeb.lean) | `0-ax` | Local pairwise consistency with nontrivial twist holonomy blocks any global section; clean coupling yields a macro-unit. |
| **Open unfolding** | [`gapUnsaid`](Dao/Core/Kernel/Openness.lean) · [`openLocusNotSilentUpgrade`](Dao/Core/Kernel/Openness.lean) | `0-ax` | Any fixed-point-free endomap leaves a diagonal gap unsaid; an `OPEN_LOCUS` merged with an unsafe state cannot be silently upgraded. |
| **Base-norm & TV DPI** | [`baseSeminormDpi`](Dao/Analysis/Geometry/BaseNorm.lean) · [`tvDistEqSimplexBaseDist`](Dao/Analysis/Probability/Divergences.lean) | `3-ax` | Positive unit-preserving maps contract base distance; on finite simplexes TV equals base distance, unifying Markov DPI & mixture-Wald ([`expSlotMixtureWald`](Dao/Analysis/Decision/SequentialDetection.lean)). |
| **Belief synthesis** | [`winningBeliefIffSafePolicy`](Dao/Analysis/Decision/BeliefSynthesis.lean) · [`winningBeliefJointKernelBridge`](Dao/Analysis/Decision/BeliefSynthesis.lean) | `3-ax` | Partial-observation controlled safety reduces via `OrderHom.gfp` and explicitly instantiates `Dao.Core.Kernel.JointKernel`. |
| **Sunset brake scope** | [`constitutionalBrakePreservation`](Dao/Alignment/Theory/CoAlignment.lean) · [`constitutionalBrakeBoundarySummary`](Dao/Alignment/Theory/BrakeReview.lean) | `0-ax` | Sunset `.tick` releases the brake, while `BrakeReview` proves positive-threshold `.quorumRevoke` is unreachable post-invocation and repeated `.invokeBrake` remains admissible. |
| **Verified WASM emitter** | [`verifiedVerdictWasm_zero_imports`](Dao/Alignment/Runtime/VerdictWasmModule.lean) · [`runtimePassRefinesKernelViability`](Dao/Alignment/Runtime/AuditGuard.lean) | `0-ax` | A self-contained, zero-import WASM32 binary emitted and proved sound against `VerdictKernel` and `AuditGuard` with zero axioms. |

---

<a id="projected-report"></a>
## 5. Worked Single-Channel Handoff (`ProjectedReport`) & Boundaries

In [`Dao.Alignment.Quantitative.ProjectedReport`](Dao/Alignment/Quantitative/ProjectedReport.lean), a reader sees an orthogonal projection `Px` and one register subject to directed write/copy paths:
- **Fixed records:** [`fixedIff`](Dao/Alignment/Quantitative/ProjectedReport.lean) and [`fixedLinearIff`](Dao/Alignment/Quantitative/ProjectedReport.lean) give exact error bounds (e.g., asking `3x + 4y` on the unit disk with only `x` gives worst-case error `4`, attained by `3x`).
- **Faithful labels vs. chosen records:** [`taggedExactIff`](Dao/Alignment/Quantitative/ProjectedReport.lean) forces shared-label sources to match linear coefficients; [`designIff`](Dao/Alignment/Quantitative/ProjectedReport.lean) and [`recoverAfterProjectionIffCut`](Dao/Alignment/Bridges/Mechanistic.lean) separate zero-error recovery with an air-gap cut from irreducible error `‖v − Pv‖₂` when a write path reaches the register.

**Two explicit walls that mathematics does not cross:**
1. **Reality & finite logs (`验 ⊭`):** Proofs hold only inside their admitted trajectory class; see [`../empirical/TESTS.md`](../empirical/TESTS.md) for pre-registered empirical passes and honest `DEFEATED` falsifiers (`AD1`, `WL-B123`, `PT2`, `EX2` withdrawal, `EX3`/`EX5`).
2. **Normative orientation (`独 ⊭`):** Dynamics never entail what ought to be preserved; normative commitments live exclusively in [`../THEWAY.md`](../THEWAY.md) (strict zero-Lean firewall enforced by [`check_architecture.py`](scripts/check_architecture.py)).

Archived pre-v1.0 Mathlib libraries (`UmegakiDPI`, `PowersTypeIIIFactors`, `PalatiniVariation`, `StatisticalLearningBounds`, `Becoming/Kernel`, etc.) remain read-only in [`../history/pieces/MANIFEST.json`](../history/pieces/MANIFEST.json) and retired wrapper declarations in [`../history/pieces/formal-retired/REACTIVATION.md`](../history/pieces/formal-retired/REACTIVATION.md) (zero live imports into `formal/`).
