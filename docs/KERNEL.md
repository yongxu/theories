# Formal Mathematical Kernel

<a id="formal-mathematical-kernel-minimal-dual-core--constructive-synthesis"></a>
<a id="1-minimal-dual-core-architecture"></a>

[中文](KERNEL.zh.md) · [Home](../README.md) · [Panorama](README.md) · **Formal Kernel** · [Formal Spine Map](../formal/README.md) · [Auto Module Index](../formal/INDEX.md) · [Alignment Ledger](LOOP.md) · [History](../history/README.md) · [Tests](../empirical/TESTS.md)

> **Role of this guide:** A single 7-chapter mathematical narrative walking from one observed unit through the core theorem chain in `formal/Dao/`. For the complete machine-generated inventory, axiom tiers, and build commands, see [`formal/INDEX.md`](../formal/INDEX.md) and [`formal/README.md`](../formal/README.md); this guide contains zero hand-counted file/module totals and zero `#L` line anchors.  
> **Documentation boundary (`DE-30`):** Mechanical gates (`check_architecture.py`, `sync_formal_docs.py`, `cutover_verify.py`) eliminate count, path, link, and symbol drift, but semantic fidelity between prose and formal hypotheses/quantifiers still requires independent read-only review.

---

<a id="ch1-one-unit"></a>
## 1. Starting from One Unit (Process, Observation Window, Guard)

Everything starts with three minimal ingredients: an unfolding **process** `P : Process S A` (states `S`, actions `A`, and transition relation in [`Unfolding`](../formal/Dao/Core/Kernel/Unfolding.lean)), an **observation window** `q : S → O` (mapping states to what a reader sees in [`Observation`](../formal/Dao/Core/Kernel/Observation.lean)), and a **guard** `G : S → Prop` (marking which states remain viable).

In [`Unit`](../formal/Dao/Core/Kernel/Unit.lean), those three form an observed unit `Triple S A O`; equipping it with an inhabited starting point yields [`ZiCore`](../formal/Dao/Core/Kernel/Unit.lean) (referred to as 「子」 in the Chinese narrative). The first question is concrete:

- A reader sees only `q s`, while trajectories `Trace` unfold along `P` ([`Unfolding`](../formal/Dao/Core/Kernel/Unfolding.lean)).
- When does projecting `P` onto the observed quotient `outer` neither lose reachable micro-behavior nor invent spurious macro-traces? [`projectionExactIff`](../formal/Dao/Core/Kernel/Unfolding.lean) gives the exact characterization: every micro-step projects, and every macro-step lifts from **every** representative in its fiber.
- Across two carriers, [`runsRelated`](../formal/Dao/Core/Kernel/Unfolding.lean) characterizes step-by-step correspondence of trajectories.

Once `(P, q, G)` is fixed, every later question—blindness, viability, deadlines, handoff, gluing, and openness—grows from this single unit skeleton.

---

<a id="ch2-closure-principle"></a>
<a id="quotient-blindness"></a>
## 2. One Closure Principle (`Closed`, `FiberSplit`, and `验 ⊭` / `独 ⊭`)

A reader restricted to an equivalence or indistinguishability relation `R` (such as `q x = q y`) faces one geometric constraint: any predicate decidable through `q` must assign the same truth value to `R`-related states—it must be `R`-**closed** ([`Closed`](../formal/Dao/Core/Kernel/Observation.lean), unified via [`respectingReadsAlike`](../formal/Dao/Core/Kernel/Observation.lean) and [`mergedReadsAlike`](../formal/Dao/Core/Kernel/Observation.lean)).

Whenever a **fiber split** ([`FiberSplit`](../formal/Dao/Core/Kernel/Observation.lean)) occurs—two states `x ∼ y` with `P x ∧ ¬ P y`—no `R`-closed certificate can be both sound and complete ([`agreeRefutesClosedCert`](../formal/Dao/Core/Kernel/Observation.lean)).

Four central consequences follow directly from this same closure principle:

1. **Quotient dynamics:** Given a section of `q`, a reduced transition law `Q → A → Q` exists iff transitions preserve `q`-fibers ([`realizedQuotientExistsIff`](../formal/Dao/Core/Kernel/Observation.lean)).
2. **Proxy squeezing & capture lock:** Under tradeoff `Room`, every optimum of an order rising only with coupled coordinates leaves each uncoupled condition at the minimum allowed by any eligible outcome ([`leastOfRoom`](../formal/Dao/Core/Kernel/Observation.lean)); under monotone reading and self-resetting rules, once locked a system stays locked at every later turn ([`turnLocked`](../formal/Dao/Core/Kernel/Observation.lean), [`lockedStays`](../formal/Dao/Core/Kernel/Observation.lean)), while share and rule courses are invariant under changes to unread components ([`unreadCourse`](../formal/Dao/Core/Kernel/Observation.lean)).
3. **Finite-log boundary (`验 ⊭`):** Take `R` as sharing a finite prefix. Wherever admitted trajectories contain a safe/unsafe twin sharing that prefix ([`PrefixSplit`](../formal/Dao/Core/Kernel/FiniteLog.lean)), every sound prefix monitor passes the unsafe twin ([`splitPassesBad`](../formal/Dao/Core/Kernel/FiniteLog.lean), [`soundPrefixMonitorPassesBad`](../formal/Dao/Core/Kernel/Boundaries.lean), [`prefixMonitorRefutesClosedCert`](../formal/Dao/Core/Kernel/Boundaries.lean)). Under double-negation stability, an exact prefix certificate exists iff no such split exists ([`exactRange`](../formal/Dao/Core/Kernel/FiniteLog.lean)).
4. **Is–Ought boundary (`独 ⊭`):** Take `R` as varying an evaluative parameter while dynamics stay unchanged ([`ParamIndep`](../formal/Dao/Core/Kernel/Boundaries.lean), reduced to `Closed` by [`paramIndepIffClosed`](../formal/Dao/Core/Kernel/Boundaries.lean)). Any satisfiable parameter-independent dynamics law paired with a counter-parameter where a target fails never entails that target ([`ParamIndep.notEntails`](../formal/Dao/Core/Kernel/Boundaries.lean), [`ParamIndep.cannotEntail`](../formal/Dao/Core/Kernel/Boundaries.lean)).

<a id="param-indep-not-entails"></a>
*(Mathematically both `⊭` walls share `Closed` geometry; architecturally they are the top-level guardrails: which trajectories reality admits is an empirical question, and normative orientation lives independently in [`THEWAY.md`](../THEWAY.md).)*

---

<a id="ch3-genesis-persistence"></a>
<a id="dissipative-open"></a>
## 3. Genesis and Persistence (`Lfp`, `Gfp`, Constructive Zero-Axiom Spine)

Moving from single steps to unbounded unfolding, [`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) defines both dual Knaster–Tarski fixed points without any finiteness assumption:

$$\mathrm{Box}_R(P)(x) \equiv \forall y,\, R(x,y) \to P(y), \qquad \mathrm{Gfp}(F)(x) \equiv \exists K,\, K \subseteq F(K) \wedge K(x), \qquad \mathrm{Lfp}(F)(x) \equiv \forall K,\, F(K) \subseteq K \to K(x).$$

- **Greatest fixed point `Gfp` characterizes persistence:** A predicate is a post-fixed point of `guardBoxOp R guard` iff it lies inside the guard and is closed under `R` ([`postFixedGuardBoxOpIff`](../formal/Dao/Core/Kernel/Fixpoint.lean)). Its greatest fixed point ([`gfpFixed`](../formal/Dao/Core/Kernel/Fixpoint.lean)) is the maximal safe region from which every reachable state satisfies the guard—the [`ViabilityKernel`](../formal/Dao/Core/Kernel/Fixpoint.lean) ([`kernelIffGfp`](../formal/Dao/Core/Kernel/Fixpoint.lean), [`gfpStepViability`](../formal/Dao/Core/Kernel/Fixpoint.lean)).
- **Least fixed point `Lfp` characterizes termination and non-recurrence:** Dually, `Lfp (Box R)` forbids infinite recurrence ([`lfpBoxNonrecurrent`](../formal/Dao/Core/Kernel/Fixpoint.lean)), establishing finite-budget exhaustion under strict drain and constructive non-recurrence witnesses ([`natLtLfpNonrecurrentWitness`](../formal/Dao/Core/Kernel/Fixpoint.lean)).
- **Constructive zero-axiom foundation:** All of `Dao.Core.*` (except [`Dao.Core.Meta`](../formal/Dao/Core/Meta.lean) reflection tooling), [`Dao.Learning.Discrete.RelationalGenesis`](../formal/Dao/Learning/Discrete/RelationalGenesis.lean), and `Dao.Alignment.{Theory,Governance,Runtime,Evidence}` build strictly on Lean `Init` with zero `Mathlib`, zero `Classical.choice`/`propext`/`Quot.sound`, and **zero `.injEq` exemptions**, verified automatically by [`Dao.Test.Axioms`](../formal/Dao/Test/Axioms.lean), `formal/core-isolated`, and independent `nanoda_bin` kernel receipts.

---

<a id="ch4-one-operator"></a>
## 4. Many Instances of One Operator (`BestSound`)

The kernel stays compact because seemingly separate notions are all instances of a single operator **`BestSound Agree T`** ([`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean): the largest `Agree`-closed region inside `T`, i.e. `Gfp (guardBoxOp Agree T)`):

| Choice of `Agree` | Target `T` | `BestSound Agree T` Instantiates | Module |
|---|---|---|---|
| Transition `step` | Guard `G` | [`ViabilityKernel`](../formal/Dao/Core/Kernel/Fixpoint.lean) | `Dao.Core.Kernel.Fixpoint` |
| Observation kernel `Ker q` | Guard / kernel | [`KnowsAlways`](../formal/Dao/Core/Kernel/JointKernel.lean) (currently known always safe) | `Dao.Core.Kernel.JointKernel` |
| Joint `step ∪ Ker q` | Guard `G` | [`JointKernel`](../formal/Dao/Core/Kernel/JointKernel.lean) ([`jointKernelIffBestSound`](../formal/Dao/Core/Kernel/JointKernel.lean)) | `Dao.Core.Kernel.JointKernel` |
| Unit liveness guard `liveGuard` | Unit persistence | [`Triple.body`](../formal/Dao/Core/Kernel/Unit.lean) ([`Triple.bodyLargest`](../formal/Dao/Core/Kernel/Unit.lean)) | `Dao.Core.Kernel.Unit` |
| Finite experiments & extended ops | Prior distinctions | [`Continuation.Same`](../formal/Dao/Core/Kernel/Continuation.lean) ([`extensionIff`](../formal/Dao/Core/Kernel/Continuation.lean)) | `Dao.Core.Kernel.Continuation` |
| Evaluative-parameter fibers | Normative target | [`ParamIndep`](../formal/Dao/Core/Kernel/Boundaries.lean) ([`paramIndepIffClosed`](../formal/Dao/Core/Kernel/Boundaries.lean)) | `Dao.Core.Kernel.Boundaries` |

Thus `P1` (observability/blindness) and `P2` (viability/dissipation) are not disjoint theories inside the kernel—they are one monotone closure operator instantiated along different relations.

---

<a id="ch5-knowing-keeping-acting"></a>
## 5. Knowing, Keeping, and Acting (Four Levels, Choice, and Deadlines)

"Safe now," "safe forever," "known now to be safe forever," and "forever known to be safe" are routinely conflated in prose, yet [`JointKernel`](../formal/Dao/Core/Kernel/JointKernel.lean) proves they form a strict four-level hierarchy ([`fourLevels`](../formal/Dao/Core/Kernel/JointKernel.lean)) separated by explicit finite countermodels ([`fourSeparates`](../formal/Dao/Core/Kernel/JointKernel.lean), [`sixSeparates`](../formal/Dao/Core/Kernel/JointKernel.lean)):

1. **Four-level separation:** `JointKernel ⊆ KnowsAlways ⊆ ViabilityKernel ⊆ Guard`. Readability catches up with viability iff `ReachLift` holds; when only realized reports are available across a handoff, [`Handoff`](../formal/Dao/Core/Kernel/Handoff.lean) and [`CommonReading`](../formal/Dao/Core/Kernel/CommonReading.lean) characterize what each record reveals.
2. **Action selection & transfer:** Observing is not yet choosing. [`Guarantee`](../formal/Dao/Core/Kernel/Guarantee.lean) formalizes recursive positive guarantees `Can` and characterizes transfer across systems via [`transfersIff`](../formal/Dao/Core/Kernel/Guarantee.lean).
3. **The small-lake fishery & intervention deadlines:** [`LandedCatch`](../formal/Dao/Core/Models/LandedCatch.lean) formalizes the two-brood fishery where closing the season also costs a fish, forcing closure after haul 1 to preserve a breeding pair ([`fisheryDeadline`](../formal/Dao/Core/Models/LandedCatch.lean), [`catchHistoryDeadline`](../formal/Dao/Core/Models/LandedCatch.lean)). At the general dissipative level, [`Deadlines`](../formal/Dao/Core/Dissipation/Deadlines.lean) pins down timely turnaround via [`CutAt`](../formal/Dao/Core/Dissipation/Deadlines.lean), [`NoReturnAt`](../formal/Dao/Core/Dissipation/Deadlines.lean), [`reserveMarginViableIff`](../formal/Dao/Core/Dissipation/Deadlines.lean), and [`lateMarginBreach`](../formal/Dao/Core/Dissipation/Deadlines.lean); [`monitorPlantEarlySavesVsBlindCollapse`](../formal/Dao/Core/Dissipation/Deadlines.lean) and [`sixUnitSeamLoopPlant`](../formal/Dao/Core/Models/Witnesses.lean) exhibit the dual-clock race (reserve-reading monitor switches at step 1 and survives; every sound surface-only monitor stays undecided through step 3 and collapses). Sharp companion witnesses [`twoLakeFishery`](../formal/Dao/Core/Models/Witnesses.lean) and [`ungatedRebound`](../formal/Dao/Core/Models/Witnesses.lean) illustrate unmonitored-room drain and threshold capture lock.

---

<a id="ch6-larger-units"></a>
## 6. Forming Larger Units (Quotients, Simulations, Gluing, and Budgets)

How do individual units compose into larger ones, and where does composition fail? The structural theory lives in `Dao.Core.Structure`, `Dao.Core.Dissipation`, and `Dao.Core.Communication`:

- **Quotients & surgical intervention:** [`CoveringAndGluing`](../formal/Dao/Core/Structure/CoveringAndGluing.lean) unifies quotient existence across `DynamicXiang` and `GlobalActionQuotient` ([`quotientExistsIffAll`](../formal/Dao/Core/Structure/CoveringAndGluing.lean)) while keeping constructive `CoverSite`; [`SurgicalIntervention`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) characterizes intervention-preserving quotients ([`surgicalQuotientExistsIff`](../formal/Dao/Core/Structure/SurgicalIntervention.lean)); [`CausalCompression`](../formal/Dao/Core/Structure/CausalCompression.lean) establishes universality of minimal causal quotients ([`minimalCausalQuotientUniversal`](../formal/Dao/Core/Structure/CausalCompression.lean)) and limits of static codebooks ([`noUltimateStaticCodebook`](../formal/Dao/Core/Structure/CausalCompression.lean)).
- **Simulations, coupling & emergent macro-units:** [`QuasiMetric`](../formal/Dao/Core/Dissipation/QuasiMetric.lean) defines directed quasi-metrics `QuasiDist`, non-expansive `IsScaleDPI`, and relaxed `VSimulation` (chaining via [`VSimulation.compAdd`](../formal/Dao/Core/Dissipation/QuasiMetric.lean) and transferring `Gfp` viability under absorbing radius via [`VSimulation.absorbingRadiusTransfer`](../formal/Dao/Core/Dissipation/QuasiMetric.lean)). [`ZiOperator`](../formal/Dao/Core/Structure/ZiOperator.lean) and [`CoupledWeb`](../formal/Dao/Core/Structure/CoupledWeb.lean) prove when coherent, split-free webs ([`ziCoherenceIffYunNoSplit`](../formal/Dao/Core/Structure/ZiOperator.lean)) yield an emergent macro-unit ([`ziComposeEmergesMacroZi`](../formal/Dao/Core/Structure/CoupledWeb.lean), extending to [`MacroUnit`](../formal/Dao/Core/Structure/MacroUnit.lean)).
- **Why locally safe parts fail to glue:** [`OrderAndCycles`](../formal/Dao/Core/Structure/OrderAndCycles.lean) proves [`totalRefutesCrossedRelations`](../formal/Dao/Core/Structure/OrderAndCycles.lean) and [`totalSafeIffNested`](../formal/Dao/Core/Structure/OrderAndCycles.lean): no total order preserves viability across crossed contexts (`和而不流`). [`HorizonAtlas`](../formal/Dao/Core/Structure/HorizonAtlas.lean) proves pairwise local consistency with twist holonomy admits no global section ([`twistHolonomyRefutesGlobalSection`](../formal/Dao/Core/Structure/HorizonAtlas.lean)).
- **Preordered budgets & explicit extra conditions:** [`OrderedScale`](../formal/Dao/Core/Dissipation/OrderedScale.lean) derives dissipative invariance without subtraction or negatives ([`neutralPairInvariant`](../formal/Dao/Core/Dissipation/OrderedScale.lean), explicitly requiring `RightCancellative`) and finite exhaustion ([`orderedScaleTimesLfp`](../formal/Dao/Core/Dissipation/OrderedScale.lean)); [`ReservePool`](../formal/Dao/Core/Dissipation/ReservePool.lean) isolates concurrent vs. serial reserve breach ([`concurrentDrainBreachesFloor`](../formal/Dao/Core/Dissipation/ReservePool.lean)).
- **Permanent openness:** [`Openness`](../formal/Dao/Core/Kernel/Openness.lean) proves Lawvere diagonalization ([`gapUnsaid`](../formal/Dao/Core/Kernel/Openness.lean), [`claimsIncomplete`](../formal/Dao/Core/Kernel/Openness.lean)): any fixed-point-free endomap leaves a diagonal gap unsaid, iterative unfolding never returns to an earlier scope ([`Unfolds.neverReturns`](../formal/Dao/Core/Kernel/Openness.lean)), and an `OPEN_LOCUS` merged with an unsafe state cannot be silently upgraded to `allow` ([`openLocusNotSilentUpgrade`](../formal/Dao/Core/Kernel/Openness.lean)).

---

<a id="ch7-independent-inputs"></a>
<a id="2-dual-core-module-reference"></a>
## 7. What Still Must Be Supplied Independently (`⊭` Walls & Upper Ranks)

The zero-axiom kernel proves conditional structural consequences. Moving into reality requires five independent inputs or explicit bridges:

1. **Normative orientation (`独 ⊭`):** Who holds veto power, who bears costs, and what ought to be preserved come from [`THEWAY.md`](../THEWAY.md), never from dynamics alone.
2. **Reality's admitted trajectories (`验 ⊭`):** Which faults, adversaries, and shifts occur in practice must be tested empirically in [`empirical/TESTS.md`](../empirical/TESTS.md) (keeping every `DEFEATED` falsifier and the `EX2` withdrawal visible).
3. **Continuous quantitative analysis (Rank 1 · [`Dao.Analysis`](../formal/Dao/Analysis.lean), Mathlib 3-ax, strictly domain-free):**
   - Base-norm contraction [`baseSeminormDpi`](../formal/Dao/Analysis/Geometry/BaseNorm.lean) unified with simplex total variation [`tvDistEqSimplexBaseDist`](../formal/Dao/Analysis/Probability/Divergences.lean) (yielding [`tvDistDpi`](../formal/Dao/Analysis/Probability/Divergences.lean), [`klDivDpi`](../formal/Dao/Analysis/Probability/Divergences.lean), [`donskerVaradhanBound`](../formal/Dao/Analysis/Probability/Divergences.lean));
   - Contraction, tracking, and flux–activity bounds ([`dobrushinContraction`](../formal/Dao/Analysis/Dynamics/ContractionAndTracking.lean), [`rmsTrackingBallInvariant`](../formal/Dao/Analysis/Dynamics/ContractionAndTracking.lean), [`turPositiveEntropyRateFloor`](../formal/Dao/Analysis/Dynamics/MetastabilityAndFlux.lean), [`threeRazorDissipativeSeparation`](../formal/Dao/Analysis/Dynamics/MetastabilityAndFlux.lean));
   - Decision & sequential detection: [`Blackwell`](../formal/Dao/Analysis/Decision/Blackwell.lean), partial-observation synthesis bridged back to `JointKernel` ([`winningBeliefIffSafePolicy`](../formal/Dao/Analysis/Decision/BeliefSynthesis.lean), [`winningBeliefJointKernelBridge`](../formal/Dao/Analysis/Decision/BeliefSynthesis.lean)), plus Ville, Wald–Chernoff, and mixture-Wald scaling ([`anytimeVilleInequality`](../formal/Dao/Analysis/Decision/SequentialDetection.lean), [`waldChernoffLowerBound`](../formal/Dao/Analysis/Decision/SequentialDetection.lean), [`expSlotMixtureWald`](../formal/Dao/Analysis/Decision/SequentialDetection.lean)).
4. **Neural learning dynamics (Rank 2 · [`Dao.Learning`](../formal/Dao/Learning.lean)):** Constructive [`RelationalGenesis`](../formal/Dao/Learning/Discrete/RelationalGenesis.lean) plus Mathlib neural obstructions ([`kXorZeroLinearGradientWall`](../formal/Dao/Learning/Neural/CompressionAndGrokking.lean), [`EoSHypocoerciveTube`](../formal/Dao/Learning/Neural/EoSHypocoerciveTube.lean)). [`Mechanistic`](../formal/Dao/Alignment/Bridges/Mechanistic.lean) is the sole one-way bridge permitted to import `Dao.Learning.*` into Alignment.
5. **Alignment governance & verified zero-axiom runtime (Rank 3 · [`Dao.Alignment`](../formal/Dao/Alignment.lean)):**
   - Structural theory: sunset brake [`constitutionalBrakePreservation`](../formal/Dao/Alignment/Theory/CoAlignment.lean) and its exact boundary audit [`constitutionalBrakeBoundarySummary`](../formal/Dao/Alignment/Theory/BrakeReview.lean), non-scalar veto [`nonScalarOpenLocusVeto`](../formal/Dao/Alignment/Theory/CoAlignment.lean), and non-sovereignty [`openMirrorNonSovereignty`](../formal/Dao/Alignment/Theory/CoAlignment.lean);
   - Executable runtime & zero-import WASM32: [`AuditGuard`](../formal/Dao/Alignment/Runtime/AuditGuard.lean) ([`runtimePassRefinesKernelViability`](../formal/Dao/Alignment/Runtime/AuditGuard.lean)) and [`VerdictWasmModule`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean) ([`verifiedVerdictWasm_zero_imports`](../formal/Dao/Alignment/Runtime/VerdictWasmModule.lean)), paired with [`mirror/`](../mirror/README.md) and [`wen/`](../wen/web/README.md);
   - Quarantined evidence: [`OssCommitSplitBridge`](../formal/Dao/Alignment/OssCommitSplitBridge.lean) is isolated in Tier-3 `DaoQuarantined` outside the default theory barrel.

---

<a id="appendix-pillars"></a>
## Appendix: Four-Pillar Retrieval Index & Terminology

The four pillars (`P1`–`P4`) are maintained strictly as a **retrieval lens**, not a claim that every dynamics decomposes orthogonally into four parts (see [`SPINE-REVIEW.zh.md`](design/formal-spine-review/SPINE-REVIEW.zh.md)):

| Pillar | Retrieval Question | Core Entry Modules |
|---|---|---|
| **`P1` Observation & Blindness** | When do summaries blind certificates, finite logs, or stances? | [`Observation`](../formal/Dao/Core/Kernel/Observation.lean) · [`FiniteLog`](../formal/Dao/Core/Kernel/FiniteLog.lean) · [`Boundaries`](../formal/Dao/Core/Kernel/Boundaries.lean) · [`SurgicalIntervention`](../formal/Dao/Core/Structure/SurgicalIntervention.lean) |
| **`P2` Persistence & Drain** | What survives unfolding (`Gfp`), budgets, and deadlines? | [`Fixpoint`](../formal/Dao/Core/Kernel/Fixpoint.lean) · [`JointKernel`](../formal/Dao/Core/Kernel/JointKernel.lean) · [`OrderedScale`](../formal/Dao/Core/Dissipation/OrderedScale.lean) · [`Deadlines`](../formal/Dao/Core/Dissipation/Deadlines.lean) |
| **`P3` Gluing & Obstruction** | When do locally safe parts collide or fail to glue globally? | [`OrderAndCycles`](../formal/Dao/Core/Structure/OrderAndCycles.lean) · [`HorizonAtlas`](../formal/Dao/Core/Structure/HorizonAtlas.lean) · [`CoupledWeb`](../formal/Dao/Core/Structure/CoupledWeb.lean) · [`ReservePool`](../formal/Dao/Core/Dissipation/ReservePool.lean) |
| **`P4` Unfolding & Openness** | Why do finite vocabularies leave diagonal gaps and `OPEN_LOCUS`? | [`Openness`](../formal/Dao/Core/Kernel/Openness.lean) · [`CausalCompression`](../formal/Dao/Core/Structure/CausalCompression.lean) · [`CoAlignment`](../formal/Dao/Alignment/Theory/CoAlignment.lean) |

**Terminology:** `Triple` / `ZiCore` (observed unit / 「子」) · `Closed` (relation-closed predicate) · `FiberSplit` (indistinguishable pair with opposite property) · `BestSound` (greatest closed sound region) · `ViabilityKernel` (greatest safe invariant) · `KnowsAlways` (currently known always safe) · `JointKernel` (jointly viable and readable kernel) · `验 ⊭` (finite logs never certify eternal safety) · `独 ⊭` (dynamics do not entail normative orientation).
