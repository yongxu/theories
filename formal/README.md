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

## 4. Which guarantee do you need?

Use `P1`–`P4` to find related results. Follow the links for the full hypotheses. Import the module you use directly. For example, [`Completion`](Dao/Core/Communication/Completion.lean) now depends only on the pool model. Clients of [`MacroUnit`](Dao/Core/Structure/MacroUnit.lean) should import it explicitly.

| Theme | Symbol & Module | Axiom tier | What the theorem gives you |
|---|---|---|---|
| **Exact projection** | [`projectionExactIff`](Dao/Core/Kernel/Unfolding.lean) | `0-ax` | For every start `s` and finite action list, the reachable readings equal the endpoints reachable from `q s` under that list iff every step projects and every displayed step lifts from each representative. |
| **Reading a live unit** | [`Triple.bodyLargest` and `outerExactIff`](Dao/Core/Kernel/Unit.lean) · [pool](Dao/Core/Models/LosableUnit.lean) | `0-ax` | The body is the largest region inside the live guard closed under steps and equal readings. For a readable guard the outer live kernel recovers it exactly iff every underlying state at an accepted reading can take some step. |
| **Extending an interface** | [`extensionIff`](Dao/Core/Kernel/Continuation.lean) | `0-ax` | Agreement after all finite continuations survives an extension iff every old equivalent pair agrees on each new question and stays equivalent under each new operation. |
| **Blindness split** | [`agreeRefutesClosedCert`](Dao/Core/Kernel/Observation.lean) | `0-ax` | Any indistinguishable pair `x ∼ y` with `P x ∧ ¬ P y` refutes soundness-plus-completeness for every `∼`-closed certificate. |
| **Finite Boolean reading** | [`solve` and `extendIff`](Dao/Core/Kernel/FiniteReading.lean) | `0-ax` | Return two listed cases with equal readings and opposite answers, or a correct lookup that abstains on unseen readings. If a correct reader fails on one added case and all prior cases remain, another reader can work exactly when the added reading is new. |
| **Vote handoff** | [`sameAfterMail` and `reauthorizeIff`](Dao/Alignment/Governance/VoteHandoff.lean) | `0-ax` | For one fixed session and runtime snapshot, the tally and prior vote status of every future sender suffice for identical final release and reauthorization queries after the same ballots. Authentication is external. |
| **Generational handoff** | [`harmonyTraceForShifts` and `harmonyArtifactHidesRevision`](Dao/Alignment/Theory/GenerationalHandoff.lean) | `0-ax` | From a recoverable state each admissible finite schedule has a recovering trace, allowing replenishment and preserving modes and shocks in order. This leaves online choice open. The same public record can reveal the mode while hiding whether revision is due. |
| **Unified fixed point** | [`kernelIffGfp`](Dao/Core/Kernel/Fixpoint.lean) · [`jointKernelIffBestSound`](Dao/Core/Kernel/JointKernel.lean) | `0-ax` | `ViabilityKernel`, `KnowsAlways`, and `JointKernel` are all instances of `BestSound` (`Gfp` of guarded `Box`). |
| **Finite logs (`验 ⊭`)** | [`splitPassesBad` and `exactRange`](Dao/Core/Kernel/FiniteLog.lean) | `0-ax` | A sound prefix alarm misses a bad twin when safety splits. For safety stable under double negation, an exact prefix predicate exists iff there is no split among the admitted trajectories. |
| **Values (`独 ⊭`)** | [`ParamIndep.notEntailsDep`](Dao/Core/Kernel/Boundaries.lean) | `0-ax` | If a law holds and is invariant under a change of values, a target that fails at the same dynamics under other values cannot follow from the law. |
| **Holonomy & gluing** | [`twistHolonomyRefutesGlobalSection`](Dao/Core/Structure/HorizonAtlas.lean) · [`ziComposeEmergesMacroZi`](Dao/Core/Structure/CoupledWeb.lean) | `0-ax` | A loop without a fixed point rules out a global section. The [composition result](../docs/KERNEL.md#ch6-larger-units) takes a global section as an input alongside conditions on observation, supply, stratum and initial storage. |
| **Open unfolding** | [`gapUnsaid` and `openLocusNotSilentUpgrade`](Dao/Core/Kernel/Openness.lean) | `0-ax` | With the same index set for questions and inputs, a fixed-point-free change of answer yields a diagonal gap. A sound rule must separate an open case from its unsafe twin before allowing it. |
| **Base norm & total variation** | [`baseSeminormDpi`](Dao/Analysis/Geometry/BaseNorm.lean) · [`tvDistEqSimplexBaseDist`](Dao/Analysis/Probability/Divergences.lean) | `3-ax` | Positive unit-preserving maps contract the base seminorm. On finite simplexes total variation equals base distance. [Sequential testing](Dao/Analysis/Decision/SequentialDetection.lean) requires additional distributional and error hypotheses. |
| **Belief synthesis** | [`winningBeliefIffSafePolicy` and `winningBeliefJointKernelBridge`](Dao/Analysis/Decision/BeliefSynthesis.lean) | `3-ax` | Winning is equivalent to existence of a guard-preserving policy on observation histories. Its runs connect to the joint kernel. |
| **Sunset brake scope** | [`constitutionalBrakePreservation`](Dao/Alignment/Theory/CoAlignment.lean) · [`constitutionalBrakeBoundarySummary`](Dao/Alignment/Theory/BrakeReview.lean) | `0-ax` | After invocation with a positive threshold, release requires a tick and quorum revocation stays disabled. One example admits both release by a tick and a run that stays active forever. |
| **WASM and runtime safety** | [`verifiedVerdictWasm_zero_imports` and `verifiedVerdictWasm_refines_evalVerdict`](Dao/Alignment/Runtime/VerdictWasmModule.lean) · [`runtimePassRefinesKernelViability`](Dao/Alignment/Runtime/AuditGuard.lean) | `0-ax` | The emitted bytes have no import section. Lean’s `execModule` agrees with `evalVerdict` under the stated request, memory and fuel bounds. Host engines are outside this proof. To infer `AuditSafe` throughout a process, prove `stepVerdict (obs s) = .allow` initially and preserve it at every step. |

---

<a id="projected-report"></a>
## 5. Worked Single-Channel Handoff (`ProjectedReport`) & Boundaries

On the unit disk, estimate `3x + 4y` knowing only `x`. The points `(0, 1)` and `(0, −1)` already force worst-case error at least `4`. Returning `3x` attains it. In [`ProjectedReport`](Dao/Alignment/Quantitative/ProjectedReport.lean), the reader independently sees an orthogonal projection `Px` and one register after any finite sequence of unreported writes and copies allowed by the model. How much does the register help?

- **Fixed records.** `fixedIff` bounds disagreement between indistinguishable cases. For linear records with a common coefficient on the shielded sources of a cut, `fixedLinearIff` gives the error left after using the register.
- **Labels.** For linear initial records, a tag identifies the original source up to a label. If the projection already determines the target, `taggedExactIff` needs no cut. Otherwise exact recovery requires a cut with calibrated shielded sources, and those sharing a label must have equal coefficients. In `twoConventions`, try merging the labels for `v` and `−v` when `Pv ≠ v`. All threshold questions can be recovered exactly iff the labels differ.
- **Choosing the records.** For a nonnegative tolerance, `designIff` allows zero error with a cut. Without one, the best possible error is `‖v − Pv‖₂`. [`recoverAfterProjectionIffCut`](Dao/Alignment/Bridges/Mechanistic.lean) supplies a sufficient condition for the requested tolerance to be below that bound.

Which paths exist in practice, and whose error matters? See the [empirical record](../empirical/TESTS.md) and [our commitments](../THEWAY.md).

Archived pre-v1.0 Mathlib libraries (`UmegakiDPI`, `PowersTypeIIIFactors`, `PalatiniVariation`, `StatisticalLearningBounds`, `Becoming/Kernel`, etc.) remain read-only in [`../history/pieces/MANIFEST.json`](../history/pieces/MANIFEST.json) and retired wrapper declarations in [`../history/pieces/formal-retired/REACTIVATION.md`](../history/pieces/formal-retired/REACTIVATION.md) (zero live imports into `formal/`).
