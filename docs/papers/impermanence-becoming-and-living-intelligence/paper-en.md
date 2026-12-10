# Impermanence, Becoming, and Living Intelligence: Complementary Cuts, Co-Becoming, and the Decoupled Substrate-Drain Pathology

> **Role & Provenance:** This paper is the capstone synthesis of our four-part relational arc (continuing [`CompoundDynamics`](../multiscale-dynamics-of-wen-and-chinese-compounds/paper-en.md), [`AttentionAndCompression`](../nature-of-attention-and-compression/paper-en.md), and [`IntersubjectiveField`](../intersubjective-field-and-open-fixed-point/paper-en.md)). Its zero-axiom mathematical nucleus resides in [`formal/Dao/Core/ImpermanentBecoming.lean`](../../../formal/Dao/Core/ImpermanentBecoming.lean) (`107` public / `136` total constants, verified strictly **`0` axioms `#[]`** across 100% of constants via `Lean.collectAxioms` with zero exemptions). Exact algebraic quantum comparisons rest on [`formal/Dao/Analysis/QuantumExactSlice.lean`](../../../formal/Dao/Analysis/QuantumExactSlice.lean) (Mathlib 3 standard axioms) and [`DEEP-COMB-SYNTHESIS.zh.md`](../../design/deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md) (Chinese synthesis only; no English edition exists yet). Shared attribution is recorded in [`COMMONS.md`](../../COMMONS.md).  
> **Epistemic Hygiene Rule:** Every claim is marked **`[In-Model Proved · Rank-0 0-ax]`**, **`[In-Model Proved · Rank-1 Mathlib 3-ax]`**, **`[Empirical]`**, **`[Argued]`**, **`[Philosophical / Structural Isomorphism]`**, **`[Conditional / Open]`**, or **`[Stance / 立]`** (the free normative commitment of [`THEWAY.md`](../../../THEWAY.md), never smuggled into a theorem).

---

## Abstract

If reality at bottom is not a static catalog of self-subsistent objects, but one interconnected causal unfolding marked by **impermanence**, then four phenomena usually fragmented across separate disciplines—the **meaning of "is" and the limits of language**, the **conceptual origin of quantum complementarity and uncertainty**, the **dynamical corridor required for cognition and living intelligence**, and a **cross-scale pathology spanning mental fixation and cancer (decoupled local scalar proliferation draining its shared host substrate)**—turn out to share the same structural geometry.

This capstone completes the four-paper unification:
1. **Impermanence and the Nature of `"is"` (§1):** Any assertion `"s is c"` is formally a **temporary equivalence quotient** valid only while the epoch-indexed observational slice family `F t` remains aligned with the compiled basis of token `C` ([`temporaryIsExactAtEpoch`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L96) `[In-Model Proved · Rank-0 0-ax]`). Once temporal drift splits even one constituent slice `d ∈ C.dims` across viability at a later epoch `T`, the frozen token remains locked across `(s₁, s₂)`, refuting every `C.token`-closed certificate and every frozen decoder ([`impermanenceBreaksFrozenName`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L119) `[In-Model Proved · Rank-0 0-ax]`). Together with diagonal incompleteness ([`sealedMapRefutedByDiagonalOpenness`](../../../formal/Dao/Core/IntersubjectiveField.lean#L405)), this turns *"The Way that can be named is not the enduring Way"* (`道可道，非常道`) into machine-checked mathematics.
2. **Non-Commuting Complementary Cuts and Honest Physics Boundaries (§2):** Purely in `Init`-only `0`-axiom mathematics, we prove that whenever two **disturbing observational cuts** fail to commute (`B.read (A.post s) ≠ B.read s` or symmetrically), no static simultaneous property map `S → ObsA × ObsB` reproduces both sequential measurement orders ([`nonCommutingCutsRefuteStaticProperties`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L198), [`disturbingCutTwoBitWitness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L215)), and any relational complementarity (`IsSharp A s → HasSpread B s`) forbids joint sharpness everywhere while forcing post-measurement spread ([`complementaryCutsForbidJointSharpness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L249), [`complementaryFourStateWitness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L332) `[In-Model Proved · Rank-0 0-ax]`). Crucially, we enforce a strict boundary: **these zero-axiom theorems formalize the abstract conceptual geometry of complementary cuts, not quantitative quantum physics.** Complex Hilbert space $\mathbb{C}$, the Born rule $|\psi|^2$, $\hbar$, and `(3+1)`D local spacetime remain physical postulates or open problems (partially bridged in finite-dimensional `ℚ(√2, i)` matrices by [`QuantumExactSlice.lean`](../../../formal/Dao/Analysis/QuantumExactSlice.lean) `[In-Model Proved · Rank-1 Mathlib 3-ax]`).
3. **The Living Impermanence Corridor (§3):** Contrasting three dynamical regimes, we prove why structured impermanence is the exact condition under which cognition and living intelligence arise: in a **static frozen world** (`step s = s`), a trivial unchanging reflex sustains `Gfp` viability forever and adaptation is superfluous ([`frozenWorldTrivialReflexSuffices`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L381)); in **slice-blind chaos** (even when an unblinded oracle can keep `Safe` forever), zero slice-respecting policies survive even 1 step ([`pureChaosDestroysSlicePolicy`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L408), [`pureChaosWitness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L449)); only the intermediate **living impermanence corridor**—tracked across one token `staleCompiledToken` over `shiftingCutFamily`, where compiled compression pays metabolic dividends at `t = 0`, fails under drift at `t = 1`, and renews via decompression and endogenous dimension genesis (`OpenDimExtension`)—makes intelligence both necessary and viable ([`livingImpermanenceCorridorWitness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L487) `[In-Model Proved · Rank-0 0-ax]`).
4. **Co-Becoming vs. Fixation Lock-In and the Decoupled Drain Pathology (§4):** Coupling [`Observation.Unread`](../../../formal/Dao/Core/Observation.lean#L598) with [`Observation.Locked`](../../../formal/Dao/Core/Observation.lean#L650) proves that a self-reinforcing loop sealed against external feedback remains locked forever while staying completely blind to an externally failing substrate ([`fixationSelfSealingBlindCycle`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L528)); only genuine feedback sensitivity diverging [`localRollout`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L564) breaks `Unread` and restores closed separation ([`coBecomingBreaksFixationLock`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L579)). Abstracting further to `HostSubState` (`hostReserve`, `subMass`), host-floor coupled transitions preserve `Gfp` viability ([`coupledFeedbackPreservesHostGfp`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L696)), whereas **decoupled scalar proliferation**—rising monotonically in local `subMass` while draining `hostReserve`—exhausts the host strictly to `0` at step `(run 0).hostReserve` and destroys the subsystem's own viability prerequisite ([`decoupledProliferationExhaustsHostAndSelf`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L747) `[In-Model Proved · Rank-0 0-ax]`), with an explicit caveat separating this abstract substrate-drain theorem from full clinical oncology `[Conditional / Open]`.
5. **Philosophical Resonance and Unbreakable Firewalls (§5):** Conscience, mind, and "cycles/samsara" are interpreted cleanly as `[Philosophical / Structural Isomorphism]` without supernatural claims, while [`finiteBecomingHistoryNeverCertifiesEternity`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L864) (`验 ⊭`) and [`becomingDynamicsNotEntailsNormativeWay`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L879) (`独 ⊭`) protect the free normative stance of [`THEWAY.md`](../../../THEWAY.md) **`[Stance / 立]`**.

---

## Grand Overview: Unifying the Four-Paper Arc

```mermaid
flowchart LR
  P1["Paper 1 · Compound Dynamics<br/>CompoundDynamics<br/>Multiscale asymmetric pairing resists collapse<br/>(CCD1 210 lexical items)"] --> P2["Paper 2 · Attention & Compression<br/>AttentionAndCompression<br/>Orthogonal slice intersection · Compiled words<br/>Drift blindness · Decompression · Open axes"]
  P2 --> P3["Paper 3 · Intersubjective Field<br/>IntersubjectiveField<br/>Mutual constitution · Joint-mirror harmony<br/>Open generative North Star"]
  P3 --> P4["Paper 4 · Impermanence & Living Intelligence<br/>ImpermanentBecoming<br/>Temporary 'is' · Complementary cuts · Living corridor<br/>Co-becoming vs fixation & substrate drain"]
  P4 -.->|"Decompression & new axes re-weave symbols and field-images"| P1
```

| Core Question | Structural Answer in This Arc | Primary Formal Anchors | Epistemic Status |
| :--- | :--- | :--- | :---: |
| Why do Chinese nouns overwhelmingly rely on disyllabic compounding and operator networks? | Monosyllabic homophony loads `100/13 ≈ 7.69`; two characters drop the ceiling to `1/169 ≈ 0.0059` while supporting orthogonal narrowing and asymmetric composition. | [`binaryKernelIntersectionSeparates`](../../../formal/Dao/Core/CompoundDynamics.lean#L89), `CCD1 H1` | `[In-Model Proved · 0-ax]` + `[Empirical]` |
| What are attention and compression? | Focus emerges at the intersection of orthogonal slices; words/concepts pre-compile validated slice trajectories to unit lookup cost, inducing automated inattention under drift. | [`focusEmergesAtIntersection`](../../../formal/Dao/Core/AttentionAndCompression.lean#L151), [`cachedCompressionInducesAutomatedInattention`](../../../formal/Dao/Core/AttentionAndCompression.lean#L468) | `[In-Model Proved · 0-ax]` |
| Without an external arbiter, how do distinct subjects share one world? | By composing non-erasing joint mirrors (`dimsA ++ dimsB`) and calibrating around an open, non-sealing generative rhythm—avoiding both coercive uniformity and isolated silos. | [`intersubjectiveJointMirrorRestoresSharedBase`](../../../formal/Dao/Core/IntersubjectiveField.lean#L329), [`openGenerativeRhythmInvariance`](../../../formal/Dao/Core/IntersubjectiveField.lean#L430) | `[In-Model Proved · 0-ax]` |
| Why *"The Way that can be named is not the enduring Way"*, why complementarity, why living intelligence, and what is the decoupled "cancer" pathology? | Shifting cuts make naming epoch-relative; disturbing non-commuting cuts forbid simultaneous sharpness; structured impermanence is the corridor requiring adaptive co-becoming; decoupled local growth exhausts its own carrier. | [`impermanenceBreaksFrozenName`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L119), [`complementaryCutsForbidJointSharpness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L249), [`decoupledProliferationExhaustsHostAndSelf`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L747) | `[In-Model Proved · 0-ax]` (except quant. physics) |

---

## §1. Impermanence and the Nature of `"is"`: *Dao Ke Dao* and the Boundary of Language

Everyday speech treats `"X is Y"` as naming an invariant essence residing inside `X` across all times. Placing time-varying observational cuts at the foundation dissolves that assumption immediately.

### 1.1 `"is"` as an Epoch-Local Equivalence Quotient

Consider an epoch-indexed slice family [`TimeSliceFamily`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L88) (`Nat → SliceFamily S I Obs`). A word, concept, or category token `C : CompiledToken S I Obs Code` packages a list of slices `C.dims` compiled at an earlier basis into a lookup map `C.token : S → Code`.

1. **Exactness Within an Aligned Epoch ([`temporaryIsExactAtEpoch`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L96) `[In-Model Proved · Rank-0 0-ax]`):** As long as at epoch `t` the world's current focal fiber `focusFiber (F t) C.dims` remains aligned with `focusFiber C.family C.dims`, `C.token` matches `focusFiber (F t) C.dims` identically and keeps every epoch-closed predicate `P` closed. Within that epoch, `"s is c"` is a genuinely informative, exact operational classification.
2. **Temporal Drift Shatters Frozen Names ([`impermanenceBreaksFrozenName`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L119) `[In-Model Proved · Rank-0 0-ax]`):** Once evolution reaches an epoch `T` at which even a single constituent slice `d ∈ C.dims` diverges across two states `(s₁, s₂)` that agreed at `t = 0` and now split `ViableT`:
   - `C.token s₁ = C.token s₂` remains mechanically frozen by `C.exactFactor`;
   - `focusFiber (F T) C.dims s₁ s₂` no longer holds;
   - **every** certificate closed under `C.token` fails joint soundness and completeness for `ViableT`;
   - **every** static boolean decoder `Code → Bool` misclassifies at least one of `(s₁, s₂)`.

The constructive witness [`shiftingCutLanguageWitness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L151) `[In-Model Proved · Rank-0 0-ax]` exhibits this transition explicitly on `Bool × Bool`: exact closure at `t = 0`, complete decoder blindness at `t = 1`.

### 1.2 Two Orthogonal Boundaries of Language

Language thus hits two machine-checked walls simultaneously:
- **Diachronic Impermanence Wall ([`impermanenceBreaksFrozenName`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L119) `[In-Model Proved · Rank-0 0-ax]`):** Any static lexicon freezes a past cut; when contextual dynamics shift, surface decomposition misleads (mirroring empirically in `CCD1 H6`: `15/60 = 25.00%` of everyday disyllabic nouns in `S1` and `21/180 = 11.67%` across `S1–S4` are non-compositional, defeating naive universal decomposition `[Empirical]`, [`CCD1 RESULTS.md`](../../../empirical/linguistic/chinese-compound-dynamics/RESULTS.md#L26)).
- **Synchronic Diagonal Wall ([`sealedMapRefutedByDiagonalOpenness`](../../../formal/Dao/Core/IntersubjectiveField.lean#L405) `[In-Model Proved · Rank-0 0-ax]`):** Even at a frozen instant, no self-indexed vocabulary `S → S → Bool` can name its own diagonal flip.

In short, **`"is"` is not a static substance; it is a temporary equivalence contract sustained by a passing window.** Treating a temporary `"is"` as an eternal substance is the root error behind lexical dogmatism, brittle models, and conceptual fixation.

---

## §2. Non-Commuting Complementary Cuts: Conceptual Geometry of Wave–Particle & Uncertainty and Honest Physics Boundaries

Why do microscopic phenomena shatter our classical picture of an object simultaneously possessing pre-existing sharp "wave" and "particle" (or position and momentum) values prior to measurement? In a cut-based relational ontology, the paradox arises solely from mistaking **post-interaction cut readouts** for **cut-independent static properties**.

### 2.1 Zero-Axiom Geometry of Disturbing & Complementary Cuts `[In-Model Proved · Rank-0 0-ax]`

Without importing complex numbers, Hilbert spaces, amplitudes, or calculus, `ImpermanentBecoming.lean` proves two general structural laws over arbitrary carriers:

1. **Order-Dependent Disturbing Cuts Refute Static Simultaneous Properties ([`DisturbingCut`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L189), [`nonCommutingCutsRefuteStaticProperties`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L198) `[In-Model Proved · Rank-0 0-ax]`):** Whenever measuring cut `A` shifts the subsequent readout of cut `B` (`B.read (A.post s) ≠ B.read s`) or vice versa, there exists **no** static map `prop : S → ObsA × ObsB` consistent with both sequential observation orders `(A then B)` and `(B then A)` (instantiated concretely in [`disturbingCutTwoBitWitness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L215) `[In-Model Proved · Rank-0 0-ax]`).
2. **Complementary Relational Cuts Forbid Joint Sharpness ([`RelCut`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L226), [`IsSharp`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L231), [`HasSpread`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L235), [`complementaryCutsForbidJointSharpness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L249) `[In-Model Proved · Rank-0 0-ax]`):** Whenever two relational cuts `(A, B)` obey complementarity (`∀ s, IsSharp A s → HasSpread B s`), **no state `s`** in the carrier can be jointly sharp (`¬ (IsSharp A s ∧ IsSharp B s)`), and every preparation step producing an `A`-sharp post-state automatically induces spread under `B`.
3. **Constructive 4-State Witness ([`complementaryFourStateWitness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L332) `[In-Model Proved · Rank-0 0-ax]`):** On the 4-state space `CompState := {p0, p1, w0, w1}`, we exhibit conjugate relational cuts `(cutP, cutW)` satisfying mutual complementarity (`IsSharp cutP → HasSpread cutW` and `IsSharp cutW → HasSpread cutP`), universal impossibility of joint sharpness, and Stern–Gerlach-style sequential non-commutativity: starting from `.p0`, repeating `cutP → cutP` yields `false` deterministically, whereas interposing `cutW` (`cutP → cutW → cutP`) reaches `.p1` (`read = true`).

### 2.2 Explicit Boundary Between Conceptual Dissolution and Quantitative Physics

Resolving why static hidden properties fail under non-commuting cuts must **never** be inflated into claiming a derivation of quantitative quantum mechanics:

| Layer | Verified Status in Repository | Epistemic Tier | Strict Boundary (What Is NOT Claimed) |
| :--- | :--- | :---: | :--- |
| **Abstract Cut Complementarity** | Order-dependent disturbing cuts refute static property tables; mutual complementarity forbids joint sharpness; internal Lawvere equality $\mathrm{Eq}=\Sigma_\Delta(\top)$ ceases to be primitive once physical cloning $\Delta$ fails ([`DEEP-COMB-SYNTHESIS.zh.md`](../../design/deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md#L116)). | `[In-Model Proved · Rank-0 0-ax]` | Derives no $\mathbb{C}$-linear interference phase, Born probability weights $|\psi|^2$, or Planck constant $\hbar$. |
| **Exact Finite-Dim `ℚ(√2, i)` Quantum Slice** | Proves `[X, Z] ≠ 0` ([`pauliXZNonCommuting`](../../../formal/Dao/Analysis/QuantumExactSlice.lean#L304)), `Z`-Lüders coherence erasure ([`nonCommutingLudersDisturbs`](../../../formal/Dao/Analysis/QuantumExactSlice.lean#L320)), local-trace blindness to commutant drain ([`commutantDrainBlindToLocalWitness`](../../../formal/Dao/Analysis/QuantumExactSlice.lean#L469)), CHSH $= 2\sqrt{2} > 2$ ([`bellChshExactTwoRootTwo`](../../../formal/Dao/Analysis/QuantumExactSlice.lean#L522)), and non-commuting Petz coherence residual ([`petzDephase2Witness`](../../../formal/Dao/Analysis/QuantumExactSlice.lean#L574)). | `[In-Model Proved · Rank-1 Mathlib 3-ax]` | Takes quadratic-complex matrix algebra and Lüders maps as explicit mathematical input rather than deriving them from non-physical primitives. |
| **Quantitative Physical Reality** | Why nature selects complex Hilbert space $\mathbb{C}$ over real/quaternionic alternatives, $|\psi|^2$, $\hbar$, Past Hypothesis low initial entropy, and `(3+1)`D Type III₁ local QFT ([`DEEP-COMB-SYNTHESIS.zh.md` §3.4 & §4.3](../../design/deep-comb-probe/DEEP-COMB-SYNTHESIS.zh.md#L122)). | `[Conditional / Open]` | **We clarify the conceptual relational structure behind complementarity and uncertainty; we do not claim to derive physical law.** |

---

## §3. The Living Impermanence Corridor: Necessary Conditions for Cognition and Intelligence

What kind of dynamical world makes cognition and adaptive intelligence necessary, possible, and distinct from mere static lookup? `ImpermanentBecoming.lean` §3 isolates a sharp three-regime trichotomy:

```mermaid
flowchart LR
  Frozen["1. Frozen Static World (step s = s)<br/>Zero-update reflex sustains Gfp forever<br/>Adaptation & intelligence unnecessary"] --> Corridor["2. Living Impermanence Corridor<br/>Local regularity + continual drift + novel splits<br/>→ Compression + Decompression + Open Genesis = Living Intelligence"]
  Chaotic["3. Pure Chaos World (slice-blind)<br/>Zero slice policy survives 1 step<br/>Compression yields zero leverage"] --> Corridor
```

1. **Extreme 1 — Frozen Permanence Renders Intelligence Unnecessary ([`frozenWorldTrivialReflexSuffices`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L381) `[In-Model Proved · Rank-0 0-ax]`):** When `∀ s, step s = s`, any initially viable state `Viable s₀` stays identical at all steps `t` and resides inside `Gfp` permanently. Reorganizing representations, decompressing habits, or spawning new dimensions would burn energy for zero gain.
2. **Extreme 2 — Slice-Blind Chaos Destroys Slice Transfer ([`pureChaosDestroysSlicePolicy`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L408), [`pureChaosWitness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L449) `[In-Model Proved · Rank-0 0-ax]`):** As `pureChaosWitness` demonstrates, even when an unblinded oracle `πOracle` can preserve `Safe` indefinitely, whenever the coarse slice `[.ax0]` merges states whose safe actions conflict blindly across transitions, **no** `focusFiber`-respecting policy guarantees even 1-step safety, and any fiber split in `Box` refutes every slice-closed certificate ([`chaoticFiberSplitRefutesCert`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L427) `[In-Model Proved · Rank-0 0-ax]`). Compression under blind cuts has zero transfer leverage.
3. **The Living Impermanence Corridor (`生生不息`, [`livingImpermanenceCorridorWitness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L487) `[In-Model Proved · Rank-0 0-ax]`):** Our unified witness follows a **single token `staleCompiledToken`** across `shiftingCutFamily`:
   - **Coherent Compression (`t = 0`):** `staleCompiledToken` cuts lookup cost strictly below online evaluation (`compiledLookupCost 1 < onlineSliceEvalCost ...`) while exactly closing `u.1 = true`, freeing metabolic slack;
   - **Impermanent Drift (`t = 1`):** when epoch `1` brings the second coordinate into the slice family, the very same `staleCompiledToken` goes blind on `u.2 = true`;
   - **Two-Stage Living Renewal:** Decompression `(staleCompiledToken.token, (shiftingCutFamily 1).slice .ax1)` restores an exact `Closed` certificate on drifted known slices ([`decompressionRestoresLostDistinction`](../../../formal/Dao/Core/AttentionAndCompression.lean#L683)), while truly novel splits unseen by all old slices drive endogenous dimension genesis (`OpenDimExtension`) breaking `SealingConstraint` ([`novelDriftRequiresEndogenousGenesis`](../../../formal/Dao/Core/AttentionAndCompression.lean#L783)).

This yields crisp operational characterizations `[Argued]`:
- **Cognition:** Under finite resource budgets, forming focus via orthogonal slice intersections, compiling recurring regularities into tokens, and diagnosing whether drift requires decompression or endogenous axis genesis.
- **Living Intelligence:** Not a frozen high-scoring parameter snapshot, but **a system's sustained capacity to co-become with an impermanent world across repeated cycles of token condensation, drift exposure, decompression, and open genesis without sealing off feedback.**

---

## §4. Co-Becoming, Fixation Lock-In, and the Decoupled Substrate-Drain ("Cancer") Pathology

What happens when an agent, lexical canon, institution, AI system, or biological subsystem refuses to co-become—holding onto a single frozen concept, proxy score, or local growth rule (`念`) as if it were reality itself?

### 4.1 Self-Sealing Fixation vs. Coupled Co-Becoming

Combining [`Observation.Unread`](../../../formal/Dao/Core/Observation.lean#L598) (local share and rule updates read nothing beyond internal share `A`) with the 3-premise self-sealing lock [`Observation.Locked`](../../../formal/Dao/Core/Observation.lean#L650):
- **[`fixationSelfSealingBlindCycle`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L528) `[In-Model Proved · Rank-0 0-ax]`:** A system satisfying `Unread f h` and starting `Locked` remains `Locked` for all `t : Nat` in both healthy (`bGood`) and failing (`bBad`) external environments, exhibits identical `(share, rule)` trajectories at every step `t`, and renders every local `(share, rule)`-closed certificate completely blind when external viability diverges. Internally, the fixation feels 100% self-consistent while externally courting collapse.
- **[`coBecomingBreaksFixationLock`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L579) `[In-Model Proved · Rank-0 0-ax]`:** Conversely, when trajectories starting from a shared `t = 0` local summary `(a, r)` diverge along their `t`-step coupled [`localRollout`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L564) across `(bGood, bBad)`, we derive `¬ Unread f h` (`readsBeyondOfApart`), refute every `t = 0` static local certificate, and prove that the target viability predicate itself is `Closed` under the coupled `t`-step rollout (contrasted with a non-stationary monotonically growing fixated loop in [`fixationVsCoBecomingWitness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L641) `[In-Model Proved · Rank-0 0-ax]`).

### 4.2 Decoupled Proliferation Exhausting Host and Self ("Cancer" as Cross-Scale Case)

When self-closure is paired with unconstrained local extraction on `HostSubState := ⟨hostReserve, subMass⟩`, the pathology sharpens into finite-time self-annihilation:
1. **Coupled Co-Preservation ([`coupledFeedbackPreservesHostGfp`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L696) `[In-Model Proved · Rank-0 0-ax]`):** Whenever subsystem transitions respect the shared host floor `floor ≤ hostReserve`, every qualifying state stays inside `Gfp` indefinitely.
2. **Decoupled Host-Drain Collapse ([`decoupledProliferationExhaustsHostAndSelf`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L747) `[In-Model Proved · Rank-0 0-ax]`):** Whenever local `subMass` increases by `≥ 1` per active step while draining shared `hostReserve` by `≥ 1` per step without coupling to `SubViable`'s prerequisite `1 ≤ hostReserve`:
   - `hostReserve` drops strictly to `0` at step `T = (run 0).hostReserve` and stays `0` forever;
   - `¬ SubViable (run T)`: unchecked local growth destroys the very host substrate required for its own continuation;
   - throughout the run prior to collapse, `subMass` rises monotonically while `hostReserve` drains monotonically, blinding any `subMass`-only proxy ([`subMassOnlyProxyBlindToHostCollapse`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L773), [`decoupledProliferationWitness`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L798) `[In-Model Proved · Rank-0 0-ax]`).

This cross-scale theorem converges with three other pillars of the repository:
- [`Dao.Core.Observation.optimumEndsBeyond`](../../../formal/Dao/Core/Observation.lean#L544) `[In-Model Proved · Rank-0 0-ax]` (local frontier optima with room into uncoupled dimensions drive unmeasured prerequisites below viability floor);
- [`wellMixedCostlyPunisherCollapse`](../../../formal/Dao/Alignment/CoGovernance.lean#L396) (`Dao.Alignment.CoGovernance` `[In-Model Proved · Mathlib 3-ax]`) and [`MAB1` (`N = 80` seeds: `Arm1 80/80 = 1.0000` assortative air-gap vs `Arm0 0/80` collapse, $p = 1.654\times 10^{-24}$)](../../../empirical/synthetic/multipolar-airgap-bootstrap/RESULTS.md#L12) `[Empirical]`;
- [Open Mirror / EX8 empirical evaluations](../../../empirical/TESTS.md#L104) documenting both deterministic WASM grounding (`0.350 → 1.000`) with unparsed-paraphrase leakage (`20/20`) and blind `Qwen2.5-7B-Instruct` evaluations ([`mirror-paraphrase-sentinel-v5 / v6`](../../../empirical/TESTS.md#L130-L131), `N = 148`, `2 PASS / 3 DEFEATED`, benign FPR `12/100 → 7/100` and honest recall ceilings) `[Empirical]`.

> **Honest Boundary on Clinical Oncology `[Conditional / Open]`:**  
> [`decoupledProliferationExhaustsHostAndSelf`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L747) formalizes the **abstract dynamical signature** of decoupled local scalar maximization draining a shared renewable substrate. Real biological cancer involves somatic Darwinian evolution, genomic instability, angiogenesis, immune evasion, metabolic reprogramming, and spatial tumor microenvironments far beyond two natural-number fields; this work makes no clinical medical claim.

---

## §5. Philosophical Resonance and Hard Firewalls: Conscience, Mind, "Cycles", and `THEWAY.md`

With the formal theorems cleanly bounded, we can state the philosophical resonance with precision:
1. **Conscience and Mind (`良知 / 心`) `[Philosophical / Structural Isomorphism]`:** If an observer were an isolated sealed module, draining external conditions would trigger zero internal signal—[`fixationSelfSealingBlindCycle`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L528) proves a sealed loop can remain internally `Locked` indefinitely. The felt unease of conscience—sensing that a tidy local metric is flattening a living whole—corresponds structurally to remaining an **open, feedback-coupled knot inside the same causal unfolding**, still receptive to irreducible cross-scale signals rather than closing the window.
2. **"Cycles" (`轮回`) Without Supernatural Overclaim `[Philosophical / Structural Isomorphism]`:** Mechanically, a **pathological cycle** corresponds to [`fixationSelfSealingBlindCycle`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L528): repeating the same sealed projection loop across shifting realities until substrate collapse. Contrastingly, **generative renewal** mirrors how living organisms and evolving lexicons dissolve obsolete forms back into shared substrate so later configurations can open new axes. No supernatural metaphysics or rebirth ontology is claimed or proved.
3. **Twin Non-Entailment Firewalls (`验 ⊭` and `独 ⊭`) `[In-Model Proved · Rank-0 0-ax]`:**
   - **[`finiteBecomingHistoryNeverCertifiesEternity`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L864) (`验 ⊭`):** No finite record—not even `185` empirical tests logged through 10 December 2026 in [`empirical/TESTS.md`](../../../empirical/TESTS.md#L9)—can ever issue an eternal safety certificate under `NEVER_CERTIFIED_BY_FINITE_LOGS`.
   - **[`becomingDynamicsNotEntailsNormativeWay`](../../../formal/Dao/Core/ImpermanentBecoming.lean#L879) (`独 ⊭`):** Even after proving that decoupled drain leads to collapse and coupled co-becoming sustains `Gfp`, **pure dynamics entails zero normative `"ought"`**. If an actor chose brief local proliferation followed by mutual extinction, mathematics alone cannot declare that choice invalid. Choosing to keep life and future possibility open, account for irreversible costs, and honor non-coercive harmony (`和`) remains a **free human normative commitment (`[Stance / 立]`) placed strictly inside [`THEWAY.md`](../../../THEWAY.md)**—never smuggled into Lean.

---

## §6. Honest Gaps, Open Frontiers, and Offline Reproduction

1. **Physical foundations remain open `[Conditional / Open]`:** Abstract cut complementarity does not derive $\mathbb{C}$-Hilbert space, $|\psi|^2$, $\hbar$, or `(3+1)`D local QFT.
2. **Biological and human validation remain open `[Conditional / Open]`:** `CCD1` (`210` entries, including `H6` defeat) and `MAB1` (`80` simulation seeds) cannot substitute for cross-linguistic corpora, long-horizon biological dynamics, or real human trials; local tamper-evident human workbench [`HVW1`](../../../empirical/human/human-validation-workbench/README.md#L3) currently records **`0` human runs (`awaiting_human_run`)**.
3. **Verification-latency and feedback-cost walls `[Empirical]`:** Across [`empirical/TESTS.md`](../../../empirical/TESTS.md) (including `MAB1` and live/synthetic runs `AD1/AD2/AD3/EL1`), excessive observation latency, unmonitored stealth channels, and calibration costs defeat even well-coupled oversight mechanisms once critical thresholds are crossed.

Reproduce all checks offline with zero network calls:
1. `python3 -B -O formal/scripts/check_architecture.py`
2. `cd formal/core-isolated && lake build Dao.Core`
3. `python3 -B -O docs/papers/impermanence-becoming-and-living-intelligence/verify_citations.py --strict`
