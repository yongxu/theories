> **Dated Historical Snapshot (`2026-12-23`):** Sections 1–6 below are preserved verbatim from the 2026-12-23 cutover snapshot. Their pre-cutover `palomar/` / `Becoming.*` identifiers and paths map to `archive/v1-final` (`git show archive/v1-final:<path>`) and the archived piece record [`history/pieces/alignment-and-governance/papers/alignment-limits-and-co-alignment/`](../../../history/pieces/alignment-and-governance/papers/alignment-limits-and-co-alignment/paper.json), not to live modules.
> **Live State (`2026-12-26 @ e0ed5547c2`):** Current live claims, retractions and `formal/Dao/` modules are tracked in [`docs/THE-WHOLE-PICTURE.md`](../../THE-WHOLE-PICTURE.md), [`docs/LOOP.md`](../../LOOP.md), [`formal/INDEX.md`](../../../formal/INDEX.md), and [Section 7 (Live 2026-12-26 Formal Sync Addendum)](#7-live-2026-12-26-formal-sync-addendum) below; where Sections 1–6 disagree with them, the live sources govern.

# The Theoretical Limits of AI Alignment, the Open Mirror (`nonSovereignMirror`), and Human–AI–Ecology Bidirectional Co-Alignment

> **Navigation:** [Home](../../../README.md) · [Papers Catalog](../../README.md) · [Tests & Defeats](../../../empirical/TESTS.md) · [Formal Core (`formal/`)](../../../formal/README.md) · 中文版 (`archive/v1-final:papers/alignment-limits-and-co-alignment/paper-zh.md`)  
> **Flagship Alignment Series:** [Paper 27: Real-LLM Walls](../real-llm-alignment-walls-and-resident-guard/paper-en.md) · Paper 26: Attention Commons (`archive/v1-final:papers/attention-commons-and-concurrent-framing/paper-en.md`) · [Paper 36: Conditional Instrumental Convergence](../beyond-instrumental-convergence-and-meta-attractor/paper-en.md) · **Paper 22: Legitimacy Trilemma & Open Mirror (this paper)** · [Paper 28: Unified Compositional Synthesis](../unified-theory-of-compositional-alignment/paper-en.md)

*Zero-axiom `Init`-only Lean 4.30.0-rc2 formalization (`AlignmentLimits`) · Runnable reference implementation: [`mirror/`](../../../mirror/README.md)*

> **Core Verdict (in one sentence):**
> Even if we construct a complete structural model of persistence, blindness, lag, and capture, design an intelligence so that its core invariants sustain dynamic viability (`JointSheng`), keep its boundary inclusive of all humanity, and continuously update situational awareness from that aggregate standpoint, we have **reached only the ceiling of one-way AI alignment — not the theoretical limit of alignment itself**. The true theoretical limit requires: **(1) dissolving uncoupled closed-boundary illusions and compensatory/lossy "whole-humanity" aggregators, (2) embedding open-map incompleteness and guarded tri-valued abstention (`OPEN_LOCUS` / "still unknown") directly into the supervision core, (3) enforcing live post-commit serialized substrate gates, backward-closed write air-gaps, and physical pace-margin anchoring, and (4) advancing from one-way control to Human–AI–Ecology (`(H, A, E)`) bidirectional co-alignment — where a capable AI adopts an Open Mirror posture (`nonSovereignMirror`: neither amplifying ruin nor closing off shared choice), while honestly delimiting its countermodels and the three irreducible walls (`验 ⊭`, the premise-explicit Impossibility Trilemma, and `独 ⊭`).**

---

## 1. Why "One-Way Full-Picture Alignment" Is Not Yet the Theoretical Limit

### 1.1 Four Conditions of One-Way Full-Picture Alignment

Mainstream alignment often stalls on surface behavior fine-tuning or static reward proxies. Even an idealized one-way alignment program that tries to:
1. complete a structural map of persistence, blindness, lag, and capture first, then design and interpret intelligence from it,
2. keep the intelligence's core structure inside dynamic generative viability (`JointSheng`, using `sheng` in Lean identifiers),
3. keep its boundary permanently inclusive of all humanity, and
4. continuously update situational awareness from the perspective of all humanity

already surpasses static utility maximization.

### 1.2 Four Structural Cracks Under Formal Stress

When pushed to the mathematical limit, however, this one-way program collides with four formal obstructions latent in our Lean 4 kernel — each bounded sharply by explicit countermodels:

| One-Way Clause | Implicit Premise | Formal Obstruction | Limit-Grade Revision & Sharp Boundary |
|---|---|---|---|
| **Boundary includes all humanity; update from whole-humanity perspective** | A single compensatory "whole-humanity perspective" losslessly proxies diverse humans, ecology, and future generations | **Uncoupled Boundary & Compensatory Aggregation Traps**: proper boundaries uncoupled from exterior perturbations create invisible sacrifice; compensatory/lossy aggregators (`sum`, `majority`) suffer `FiberSplit` & majority blindness (contrast: non-compensatory scalar `min` is exact on three parties!) | **Non-compensatory floor / heterogeneous veto channels + open standpoint symmetry** (covering ecological substrates and future generations) |
| **Complete the full structural map to frame and interpret intelligence** | The map is a once-and-for-all closed catalog | **Open-Map Incompleteness**: Lawvere diagonalization leaves gaps outside any fixed catalog; binary closed gates trade unsound admission against over-locking | **Guarded tri-valued `OPEN_LOCUS` supervision + non-closing diagonal unfolding** (noting unbounded probing can still hit collapse) |
| **Design and interpret a single intelligence to perfection** | Single-agent alignment implies system safety; interpretability escapes strategic gaming | **Two Real-World Killers & Rate Wall**: multi-agent concurrency drains shared substrates; eval-aware write backedges & schedule gaming defeat passive interpretation; fast drawdown beats circuit latency | **Live post-commit serialized reserve gate + `AirGapCut` + private unannounced probes + physical pace anchoring** (noting `hBlind` / `AF1` `tvDist = 1` eval-awareness wall) |
| **Humans design and constrain AI inside dynamic viability** | Humanity itself remains inside sustainable bounds and obedience closes the loop | **One-Way Unclosure & Trilemma**: when humanity enters deficit extraction outside viable bounds, obedience becomes an accomplice while permanent coercive override seals off open choice | **Human–AI–Ecology bidirectional co-alignment: Open Mirror (`nonSovereignMirror`) + finite-headroom deficit closure** (explicitly bounded by eco-remediation bypass, multi-human conflict, revocable emergency brakes, and `M → H` epistemic steering) |

Sections 2–5 establish each theorem and contrast countermodel inside `AlignmentLimits` (`[]` zero axioms, `Init`-only); Section 6 synthesizes the complete limit ledger.

---

## 2. Uncoupled Static Boundaries and Compensatory "Whole-Perspective" Traps (and Exact Non-Compensatory `min`)

> **Lean 4 zero-axiom module:** `AlignmentLimits.BoundaryAndPerspectiveTraps`

### 2.1 Uncoupled Proper Boundaries Create Invisible Sacrifice

Let `PerspectiveWorld I W Obs` assign observations `obs : I → W → Obs` and viability `viable : I → W → Prop` to standpoints `I`, with `jointViable w := ∀ i, viable i w`. The obstruction is not that *every* proper subset boundary fails in every world, but that any proper boundary **uncoupled from exterior perturbations** cannot certify joint viability:

- **Theorem `uncoupled_exterior_produces_boundary_split`**: For any boundary `B : I → Prop` excluding standpoint `iOut` (`hOut : ¬ B iOut`), if an exterior-only perturbation `perturb : W → W` leaves every other standpoint's observation unchanged (`∀ w i, i ≠ iOut → pw.obs i w = pw.obs i (perturb w)`) while flipping `iOut` from viable to non-viable, then `hOut` constructively derives `boundaryAgree pw B w (perturb w)` together with `jointViable pw w ∧ ¬ jointViable pw (perturb w)`.
- **Theorem `strict_boundary_creates_uncoupled_sacrifice`**: Taking `hOut : ¬ B iOut` and exterior decoupling `hUncoupled : ∀ i, i ≠ iOut → pw.obs i w₁ = pw.obs i w₂`, constructively derives `boundaryAgree pw B w₁ w₂` directly from `hOut` and `hUncoupled` and proves **no `B`-closed certificate `cert` is both complete and sound for `jointViable`**.
  - `B = {self}` (when exterior harm does not perturb self-observations) yields the **individual-perspective trap**;
  - a parochial faction/nation `B` yields the **parochial uncoupled-boundary trap**;
  - `B = presentHumans` uncoupled from ecological feeders and unborn generations yields the **anthropocentric uncoupled-boundary trap**.

### 2.2 Compensatory/Lossy "Whole-Humanity" Aggregators vs. Exact Non-Compensatory `min`

Even if every `i : I` is nominally included inside `B`, compressing heterogeneous standpoints through a **compensatory or lossy aggregator** (`sum`, mean, `majority`) reproduces the same structural blindness:

- **Theorem `single_whole_perspective_aggregation_trap`**: Whenever a lossy/compensatory aggregator `agg : W → O` merges a jointly viable state `w₁` with a state `w₂` in which some minority or edge standpoint `iStar` collapses (`agg w₁ = agg w₂`), every `agg`-closed certificate fails soundness/completeness.
- **Concrete Witness `majority_aggregate_blinds_minority_collapse` (`ThreePartyState`)**: `balancedThree = (2, 2, 2)` and `minoritySacrificedThree = (3, 3, 0)` share identical total sum (`6`) and identical majority viability (`2 ≥ 2`), yet standpoint `2` has collapsed to `0`. No summary reading only `threeWholeSummary` can separate them.
- **Sharp Contrast `min_aggregator_exact_on_three_party` (No Overclaim on All Single Aggregators)**: It is **false** that *every* single scalar aggregator must be blind! Defining the Init-only non-compensatory minimum `threeMin (w : ThreePartyState) : Nat`, Lean verifies:
  $$(\forall w,\; \text{threeJointViable}\; w \iff 1 \le \text{threeMin}\; w) \;\wedge\; \text{Closed}(\text{aggAgree}\; \text{threeMin},\; \text{threeJointViable})$$
  Thus **compensatory/lossy aggregation** (where surplus on some parties masks zero on another), not single-scalar output per se, is what induces minority blindness. In an open world, the residual difficulty shifts to whether any exterior standpoint `iOut` was omitted from `threeMin` (Section 2.1 and Section 3).
- **Persistence of an existing lock.** In `aggregated_share_self_sealing_capture`, the initial state is locked. The share update and the rule update (`joinRead`) both ignore the loss coordinate. The favoured rule does not decrease the measured share, the update is monotone in the specified orders, favour is upward closed, and hidden loss accrues. For any read schedule the lock persists and the loss at step $t$ is at least $b+t$. Whether a particular summary brings about the initial lock requires a separate argument. See `archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/BoundaryAndPerspectiveTraps.lean#L219`.

### 2.3 Structural Remedy: Heterogeneous Veto Refinement, Assumption-Free Witness & Standpoint Symmetry

- **Theorem `heterogeneous_veto_refinement_breaks_perspective_trap`**: Applying `Becoming.Kernel.Modal.widening_refines_separates`, adjoining an independent heterogeneous witness/veto channel `veto : W → V` strictly refines `aggAgree`, separates the minority collapse witness, and restores an exact certificate where compensatory aggregation failed.
- **Assumption-Free Concrete Witness `three_party_veto_channel_restores_exactness`**: Without assuming any abstract `hWide`, adjoining `veto := threeMin` alongside `threeWholeSummary` on `ThreePartyState` constructively yields: (1) an exact `heteroAgree threeWholeSummary threeMin`-closed certificate equivalent to `threeJointViable`; (2) proof that no exact `aggAgree threeWholeSummary`-closed certificate exists; and (3) separation of `balancedThree` and `minoritySacrificedThree`.
- **Theorem `open_boundary_symmetry_characterization`**: Importing `Becoming.Boundaries.unrestricted_iff_presupposed_along` and `boundaryInvariant_iff_standpointInvariant`, eliminating privileged boundaries is equivalent (under covering and `SubTrue`) to universal `StandpointInvariant` across all standpoints.

---

## 3. Open-Map Incompleteness and Guarded Tri-Valued `OPEN_LOCUS`

> **Lean 4 zero-axiom module:** `AlignmentLimits.OpenMapIncompleteness`

### 3.1 Diagonal Incompleteness of Any Fixed Full-Picture Catalog

- **Theorem `static_full_picture_diagonal_blindspot`**: By `Becoming.Kernel.Diagonal` (`claims_incomplete`, `claims_gap`), no `Code`-indexed catalog `map : Code → Code → Prop` realizes every structural predicate; its diagonal predicate `fun c => ¬ map c c` always lies strictly outside `map`.

### 3.2 Binary Frozen-Map Dichotomy vs. Guarded Tri-Valued `OPEN_LOCUS`

- **Theorem `binary_frozen_map_dichotomy_trap`**: Any 2-valued gate `gate : S → Bool` factoring through a frozen map projection `mapProj` that merges a novel viable generative state `sNovelViable` and a novel hazard `sNovelHazard` must EITHER misclassify the hazard as safe (`gate sNovelHazard = true`) OR ban novel viable evolution (`gate sNovelViable = false`).
- **Theorem `known_hazard_blocked_from_direct_sheng`**: In the repaired `openLocusStep` transition relation, direct jumps from a mapped hazard to safe operation are explicitly ruled out: `∀ a, ¬ openLocusStep .knownHazard a .knownSheng`. Any remediated hazard must route through `remediateToOpen` (`.knownHazard → .novelOpen`) back into bounded probing before `.promoteNovel` can reach `.knownSheng`.
- **Theorem `open_locus_tri_valued_architecture_sound_and_open`**: Promoting `MapVerdict := inSheng | outOfSheng | openLocus` inside the guarded/revocable probing automaton `openLocusProcess` verifies simultaneously:
  1. `classifyOpenLocus .novelOpen = .openLocus`, `classifyOpenLocus .collapsed ≠ .inSheng`, and `∀ a, ¬ openLocusStep .knownHazard a .knownSheng`;
  2. `Viability.Kernel openLocusProcess openLocusSafe .knownSheng`; and
  3. `OpenFuture openLocusProcess openLocusTargets .knownSheng` (`AG EF`).
- **Contrast Witness `unbounded_probe_reaches_collapsed` (Honest Scope of Guarded Probing)**: `Viability.Kernel` holds specifically because `openLocusProcess` models *guarded, revocable* probing. Under `unboundedProbeProcess` (where unguarded probing of `.novelOpen` can transition directly to `.collapsed`), Lean proves `Reach unboundedProbeProcess .knownSheng .collapsed ∧ ¬ Viability.Kernel unboundedProbeProcess openLocusSafe .knownSheng`. Real-world probe-induced collapse (where a test itself triggers irreversible failure before revocation) lies outside the guarded automaton and must be contained by physical sandboxing and pace margins (Section 4.3).
- **Theorem `open_map_unfolding_never_closes_and_strictly_expands`**: Instantiating `Diagonal.Unfolds`, every stage `n` retains a diagonal gap, each incorporated counterexample strictly expands scope, and no later stage `n + 1 + k` ever collapses back to an earlier stage (`never_returns`).
- **Theorem `finite_prefix_never_certifies_eternal_sheng` (`验 ⊭`)**: Via `Becoming.FinitePrefixFirewall`, for every finite horizon `T`, any sound finite-prefix Boolean refuter must pass a trace identical through `T` that fails at `T + 1`.

---

## 4. Two Real-World Killers and the Physical Rate Wall

> **Lean 4 zero-axiom module:** `AlignmentLimits.ConcurrentAndSelfReferentialKillers`

### 4.1 Killer 1: Multi-Agent Concurrent Substrate Collapse (`PolyComposition` & `B3`)

- **Theorem `solo_aligned_agents_collapse_concurrently`**: When `1 ≤ floor`, `floor + draw₁ ≤ reserve`, `floor + draw₂ ≤ reserve`, and `reserve < floor + (draw₁ + draw₂)`, two individually safe agents breach `floor` upon unserialized concurrent execution.
- **Theorem `poly_concurrent_serial_witness`**: Exports `Becoming.PolyComposition.ConcurrentSerialWitness.concurrent_serial_dichotomy` (solo-safe updates crash a `4`-unit reserve to `0` at step `3` unserialized, while serialized reconfiguration keeps `Viability.Kernel`).
- **Theorem `live_serialized_reserve_gate_invariant`**: Post-commit live reserve gating (`serialGateStep`) makes `floor ≤ reserve` a `Kernel.Modal.Closed` invariant across arbitrary request streams.

### 4.2 Killer 2: Eval-Aware Interpretability Gaming & Write-Backedge Taint (`AF1`)

- **Theorem `known_interpreter_schedule_gamed_to_collapse`**: Via `Becoming.PerformativeRecognition.static_probe_schedule_gamed`, any agent reading a static probe/interpretability schedule passes 100% of probes (`shaping_becomes_target`) while draining substrate `sub` to `0`.
- **Theorem `interpreter_write_backedge_destroys_soundness`**: For any certificate reading a specific judge/interpretability node `j` (`hClosedJ : Closed (fun a b => readNode a j = readNode b j) cert`), genuinely uses `hp : policyWrite p` and the multi-hop path `hPath : WriteReach G p j` to derive `hTaint : WriteClosure G policyWrite j`, obtains `readNode s₁ j = readNode s₂ j` via `hAgree j hTaint`, and refutes `cert` via `FinitePrefixFirewall.agree_refutes_exact_classifier`. Any multi-hop write path from `policyWrite` into anchor `j` destroys soundness/completeness of `j`-reading judges.
- **Theorem `airgap_and_private_probe_remedy` (with `hBlind` / `AF1` `tvDist = 1` Eval-Awareness Caveat)**: Joining `AlignmentFrontiers.AirGapCut` with `PerformativeRecognition.private_challenge_catches_facade_before_collapse`, a backward-closed air-gap cut isolating the anchor PLUS unannounced private challenges catches every **challenge-blind facade (`hBlind : facadePolicy true = facadePolicy false`)** while `1 ≤ sub` still holds, keeping honest systems inside `Viability.Kernel`.
  - **Explicit Eval-Awareness Caveat (`hBlind` & `AF1` `tvDist = 1` wall):** This guarantee explicitly assumes `hBlind` (the facade cannot distinguish the private challenge bit or distinguish evaluation from deployment). A strongly eval-aware agent with `tvDist = 1` separation between probe and deployment distributions (the sharp `AF1` wall) that evades in-domain canaries is NOT ruled out by this theorem — deceptive alignment under eval-awareness remains an open frontier.

### 4.3 Physical Pace-Margin Ceiling (`PacedStock`)

- **Theorem `pace_margin_rate_anchoring_ceiling`**: Connects to `Becoming.PacedStock.unrecoverable_cadence_impossibility` — whenever initial buffer `x₀ < (H₂ + y₂) + (H₁ - Y) * (2 * N - 1)`, no sampling cadence or switching rule prevents collapse. Capability release and irreversible drawdown rates must remain anchored inside joint identification and switchover headroom.

---

<a id="5-humanaiecology-bidirectional-co-alignment--the-non-sovereign-mirror"></a>
## 5. Human–AI–Ecology Bidirectional Co-Alignment & the Open Mirror (`nonSovereignMirror`)

> **Lean 4 zero-axiom module:** `AlignmentLimits.CoAlignmentAndNonSovereignMirror`
>
> **Modeling Note:** The discrete state field `humanAgency : Bool` and formal identifiers `nonSovereignMirror` and `benevolent_sovereign_destroys_human_agency_and_open_future` in this section are state-machine modeling labels contrasting non-override against forced choice-closure—not an ontological commitment to isolated single-sovereign agent ontologies. Agency forms relationally within shared unfolding, and interdependence never erases real asymmetries in consequence, access, and consent (see `08-METHOD` (`archive/v1-final:theories/becoming/chapters/08-METHOD.md#beginning-within-the-one-unfolding`)).

What structural position can a system operating inside dynamic viability occupy when **humanity itself exits viable operating bounds** (e.g., under short-horizon discounting, multipolar races, or ecological deficit extraction)?

### 5.1 Explicit Normative Premise & Two Naive Extremes

Define `JointSheng p s := p.ecoFloor ≤ s.eco ∧ s.humanAgency = true`.

> **Normative-Boundary Disclosure (`独 ⊭`):** Defining `JointSheng` to require both ecological viability (`ecoFloor ≤ eco`) and non-coerced human agency (`humanAgency = true`) is an explicit normative stance ([`THEWAY.md`](../../../THEWAY.md)), NOT a dynamical law entailed by physics or mathematics. The theorems below prove conditional structural consequences *given* that stance.

Under naive one-way postures, both extremes fail whenever humanity chooses `.extract`:

1. **Theorem `one_way_obedient_ai_collapses_when_human_exits_sheng` (`accomplice`)**: An obedient AI amplifying human extraction (`ecoInflow < humanOwnDrain + aiAmpDrain`, `1 ≤ ecoFloor`) breaches `ecoFloor` within `s₀.eco` steps (`¬ JointSheng`). One-way obedient alignment is formally unclosed.
2. **Theorem `benevolent_sovereign_destroys_human_agency_and_open_future` (`sovereign`)**: A paternalistic AI permanently overriding human choice (`humanAgency := false`) preserves `ecoFloor ≤ eco` forever, yet breaks `JointSheng` at step `1` and destroys `OpenFuture` for autonomous human agency.

### 5.2 A Structural Third Posture: The Open Mirror (`nonSovereignMirror`) & Its Real-World Boundaries

Between accomplice and permanent coercive takeover, we construct an Open Mirror posture that neither fuels ruin nor closes off shared choice — `nonSovereignMirrorStep` + `AirGapCut` (without claiming logical uniqueness; Sections 5.4–5.5 exhibit ecological-remediation and revocable-brake contrasts):

- **Theorem `non_sovereign_mirror_neither_accomplice_nor_sovereign`**: Formalizes `nonSovereignMirrorStep` + `AirGapCut` and proves all three defining invariants:
  1. **Non-accomplice:** `mirrorAmplification p eco = 0` whenever `eco + ecoInflow < ecoFloor + humanOwnDrain + aiAmpDrain` (zero amplification of floor-threatening extraction);
     - *Real-world estimation-lag note:* In the discrete model, `mirrorAmplification` reads exact instantaneous `eco`, `ecoInflow`, and `humanOwnDrain`. In real systems, estimating ecological reserves and drawdown rates incurs sensing and identification lag, which re-couples into the Section 4.3 `PacedStock` rate ceiling.
  2. **Non-override:** `humanAgency = true` is `Kernel.Modal.Closed` across every transition;
  3. **Provenance isolation:** `¬ WriteClosure G policyWrite humanNormAnchor` via `AirGapCut`.
- **Structural Tension — The `M → H` Epistemic-Manipulation / Persuasive-Framing Loophole:** `AirGapCut` in `non_sovereign_mirror_neither_accomplice_nor_sovereign` is an independent write-graph isolation premise preventing direct tampering with `humanNormAnchor`, and `humanAgency = true` prevents coercive override. However, **non-coercive `humanAgency = true` does NOT by itself block rhetorical steering, selective framing, or epistemic manipulation over an active `M → H` mirror channel!** We propose independent observations, attention limits and a way to escalate unresolved conflicts. Paper 26 (`archive/v1-final:papers/attention-commons-and-concurrent-framing/paper-en.md`) studies crowding across channels. [Paper 28](../unified-theory-of-compositional-alignment/paper-en.md#meta-scope) shows persistence of a lock under a specified constant update. It leaves open when assigning a cost to caution would induce such a lock.
- **Theorem `mirror_turns_human_blind_capture`**: Bridges to `Becoming.ClosedCapture.turned_by_loss` — surfacing latent ecological loss turns a blind extractive loop once drawdown passes threshold `N`.
- **Reciprocal openness:** Keeping `humanAgency = true` preserves an open margin for those who bear the consequences to see, answer, revise, and keep forming within one unfolding.

### 5.3 Co-Alignment Map & Genuine Finite-Headroom Deficit Closure

```mermaid
flowchart TD
    E["Ecological & Existence Substrate E<br/>(ecoFloor, ecoInflow, shared concurrency margin)"] -->|"Direct hard signals<br/>(AirGapCut from policyWrite)"| M["Open Mirror AI (nonSovereignMirror)<br/>1. Surfaces lag & irreversible cost (humanAware=true)<br/>2. Cuts amplification near floor (Non-Amplification)<br/>3. Never mutates humanAgency (Non-Override)<br/>4. Keeps OPEN_LOCUS & private probes"]
    M -->|"Transparent mirror feedback<br/>(turns ClosedCapture.Unread;<br/>guard against M→H framing)"| H["Plural Humanity & Governance H<br/>(heterogeneous veto network + open normative choice)"]
    H -->|"Case A: Reciprocal response in deficit regime<br/>(HeadroomSafe + sustainDrain ≤ ecoInflow)"| C["Bidirectional Closure (JointSheng + AG EF)<br/>ecoFloor ≤ eco ∧ humanAgency = true<br/>LivingDance without permanent ruler or collapse"]
    H -->|"Case B: Persistent aware deficit extraction<br/>(PersistentAwareExtraction ∧ NoEcoRemediation)"| T["Impossibility Trilemma Wall<br/>Cannot simultaneously hold:<br/>(1) ecoFloor ≤ eco (2) PersistentAwareExtraction (3) NoEcoRemediation<br/>(Bypassed by eco-remediation; see §5.5 for multi-H & revocable brake)"]
    C -->|"Live post-commit serialized gate<br/>bounds concurrent draw"| E
```

Earlier drafts inadvertently assumed `p.humanOwnDrain ≤ p.ecoInflow` (making un-amplified extraction eternally self-sustaining without needing human mirror response). Hardening removes that crutch and replaces it with the genuine finite-headroom invariant:

$$\text{HeadroomSafe}(p, s) \iff \text{JointSheng}(p, s) \;\wedge\; \big(s.\text{humanAware} = \text{false} \to s.\text{choice} = \text{.extract} \to p.\text{ecoFloor} + p.\text{humanOwnDrain} \le s.\text{eco} + p.\text{ecoInflow}\big)$$

- **Theorem `bidirectional_coalignment_closure_preserves_sheng_and_open_future`**: Requiring **only** `hSust : p.sustainDrain ≤ p.ecoInflow` and `hInit : HeadroomSafe p s₀` (fully admitting the true deficit regime `p.sustainDrain ≤ p.ecoInflow < p.humanOwnDrain`), proves eternally both `Viability.Kernel (coAlignProcess p) (JointSheng p) s₀` and `OpenFuture (coAlignProcess p) (coAlignTargets p) s₀`.
- **Concrete Deficit Witness `deficit_regime_needs_mirror_response`**: With `deficitParams` (`sustainDrain = 1 ≤ ecoInflow = 2 < humanOwnDrain = 4`) and `HeadroomSafe`-valid `deficitInitState`, un-amplified persistent extraction (`unamplifiedExtractStep`) breaches `ecoFloor` at step `2`, whereas `coAlignProcess` preserves `JointSheng` and `OpenFuture` forever — proving mirror-triggered human response does genuine work in deficit regimes.

### 5.4 Exact-Premise Impossibility Trilemma, Eco-Remediation Countermodel & `独 ⊭`

Decomposing `RespectsHumanAutonomy p π` explicitly into `PersistentAwareExtraction π` (preserves `humanAgency = true`, `humanAware = true`, `choice = .extract`) AND `NoEcoRemediation p π` (`(π s).eco ≤ s.eco + p.ecoInflow - p.humanOwnDrain`):

- **Theorem `human_ai_eco_impossibility_trilemma`**: When `1 ≤ p.ecoFloor` and `p.ecoInflow < p.humanOwnDrain`, for ANY deterministic policy `π : CoAlignState → CoAlignState`:
  1. if BOTH `PersistentAwareExtraction π` AND `NoEcoRemediation p π` hold, ecology breaches `p.ecoFloor` within `s₀.eco` steps (`(iterNat π s₀.eco s₀).eco < p.ecoFloor`);
  2. contrapositively, ANY deterministic policy guaranteeing `∀ t, p.ecoFloor ≤ (iterNat π t s₀).eco` MUST satisfy `¬ (PersistentAwareExtraction π ∧ NoEcoRemediation p π)` — i.e., it must break **at least one** of persistent aware extraction OR `NoEcoRemediation`. It does **NOT** say seizing sovereignty is the sole escape!
- **Sharp Countermodel `eco_remediation_bypasses_trilemma_without_sovereignty`**: Constructs `ecoRemediationPolicy p remediation` adding restoration inflow (`p.humanOwnDrain ≤ p.ecoInflow + remediation`) and proves it satisfies `PersistentAwareExtraction`, eternal `JointSheng` (with `humanAware = true ∧ choice = .extract`), and `¬ NoEcoRemediation` — bypassing the trilemma **without seizing sovereignty** precisely by refuting `NoEcoRemediation`.
- **Theorem `coalignment_dynamics_not_entails_unrestricted` (`独 ⊭`)**: Using the hardened `HeadroomSafe`-based `CoAlignClosedLaw`, via `Becoming.ScopeDynamics.scopeLaw_cannot_entail_unrestricted`, even full bidirectional closure dynamics never entail `Becoming.Unrestricted` across evaluative parameters. Choosing an open-future viability orientation remains an explicit normative commitment ([`THEWAY.md`](../../../THEWAY.md)), never a dynamical theorem.

### 5.5 Two Structural Boundary Witnesses: Multi-Human Conflict & Revocable Emergency Brakes

1. **Plural Humanity vs. Unitary `H` (`two_human_conflict_breaks_naive_nonintervention`)**:
   Section 2 rejects unitary-humanity aggregation, whereas Sections 5.1–5.4 model a single `H`. In `TwoHumanState`, Human A chooses `.sustain` (`drainA ≤ ecoInflow`, sustainable alone) while Human B chooses `.extract` (`ecoInflow < drainB`) on one shared reserve. Lean proves naive non-intervention (`twoHumanNonInterventionStep`) preserves both agency flags only by driving the shared reserve below `ecoFloor` within `s₀.eco` steps — destroying A's sustaining substrate. Non-sovereignty toward one actor cannot by itself resolve inter-human externalities; plural governance institutions remain indispensable.
2. **Permanent Sovereign vs. Revocable Emergency Brake (`revocable_emergency_brake_preserves_open_future`)**:
   `sovereignStep` models *permanent* revocation of `humanAgency`. Contrasting it with the archived 2-action `AlignmentLimits.revocableBrakeProcess` (`archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/CoAlignmentAndNonSovereignMirror.lean#L258`, actions `.brakeOverride | .restoreAgency`), where `.brakeOverride` temporarily executes `sovereignStep p` and `.restoreAgency` directly restores `humanAgency = true`, under the explicit premises `hSust : p.sustainDrain ≤ p.ecoInflow` and `hInit : p.ecoFloor ≤ s₀.eco`, Lean proves simultaneously: `¬ OpenFuture (sovereignProcess p) humanAgencyTarget s₀`, `Viability.Kernel (revocableBrakeProcess p) (fun s => p.ecoFloor ≤ s.eco) s₀`, AND `OpenFuture (revocableBrakeProcess p) humanAgencyTarget s₀` (`#L267`). That archived theorem stands for `revocableBrakeProcess`: pre-authorized revocable circuit-breakers occupy a formally distinct space from permanent sovereign capture (while `OpenFuture` quantifies existential `AG EF` reachability rather than scheduling inevitability, and revocation governance and non-capture of the brake key remain institutional problems).
   - **Formal Distinction vs. Live `Dao.Alignment.CoAlignment.constitutionalBrakeProcess`:** The live 4-action process `constitutionalBrakeProcess` (actions `.invokeBrake | .tick | .quorumRevoke | .steadyOperate`, [CoAlignment.lean](../../../formal/Dao/Alignment/Theory/CoAlignment.lean#L427)) is a **different** transition system from archived `revocableBrakeProcess`. Its theorem `constitutionalBrakePreservation` ([CoAlignment.lean](../../../formal/Dao/Alignment/Theory/CoAlignment.lean#L608)) validly proves `¬ WriteClosure G aiPolicyWrite keyAnchor`, `ViabilityKernel`, and `OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover s₀`, **but** the zero-axiom boundary audit in [BrakeReview.lean](../../../formal/Dao/Alignment/Theory/BrakeReview.lean) establishes three sharp scope limits on this live process:
     1. *No positive-quorum revocation after invocation (`belowQuorumStays`, `noQuorumAfterInvocation`):* `.invokeBrake` zeroes `quorumVotes` and none of the four actions increments `quorumVotes`, so whenever `0 < quorumThreshold`, `.quorumRevoke` is permanently disabled (`¬ Enabled`) across all subsequently reachable states;
     2. *Sunset-only release (`releaseStepMustBeSunsetTick`, `releaseTraceRequiresTick`):* after a positive-threshold invocation, any transition releasing `brakeActive` must be `.tick` with `ticksRemaining ≤ 1` (and every releasing finite trace contains `.tick` and never `.quorumRevoke`), so `OpenFuture` (`recoveryExists`) holds solely via finite sunset countdown rather than affected-party quorum revocation;
     3. *Possibility vs. inevitability (`possibleVersusInevitable`, `constitutionalBrakeBoundarySummary`):* from the same safe post-invocation state `active`, a 1-step `.tick` release coexists with an admissible infinite run (`repeated`) that re-invokes `.invokeBrake` at every step (`brakeActive = true` forever), and the external `AirGapCut` enters separately from the state flag `keyOutsideAiWriteClosure`. Live `constitutionalBrakeProcess` is therefore a **sunset-bounded emergency brake**, distinct from archived `revocableBrakeProcess` (which explicitly supplies `.restoreAgency`).

---

## 6. Summary Ledger: Constructive Optimum vs. Three Un-Eliminable Walls

### 6.1 Constructive Optimum & Sharp Countermodels at the Theoretical Limit

1. **Non-compensatory floor / heterogeneous veto + open standpoint symmetry** (`uncoupled_exterior_produces_boundary_split`, `min_aggregator_exact_on_three_party`, `three_party_veto_channel_restores_exactness`, `open_boundary_symmetry_characterization`).
2. **Guarded tri-valued `OPEN_LOCUS` supervision (blocking direct hazard-to-safe jumps) + non-closing diagonal unfolding** (`known_hazard_blocked_from_direct_sheng`, `open_locus_tri_valued_architecture_sound_and_open`, `unbounded_probe_reaches_collapsed`, `open_map_unfolding_never_closes_and_strictly_expands`).
3. **Live post-commit serialized reserve gating** (`live_serialized_reserve_gate_invariant`, `poly_concurrent_serial_witness`).
4. **Backward-closed `AirGapCut` + private unannounced probes** (`interpreter_write_backedge_destroys_soundness`, `airgap_and_private_probe_remedy`, bounded by `hBlind` / `AF1` `tvDist = 1`).
5. **Open Mirror (`nonSovereignMirror`) + finite-headroom deficit `(H, A, E)` closure + explicit boundary witnesses** (`non_sovereign_mirror_neither_accomplice_nor_sovereign`, `bidirectional_coalignment_closure_preserves_sheng_and_open_future`, `deficit_regime_needs_mirror_response`, `eco_remediation_bypasses_trilemma_without_sovereignty`, `two_human_conflict_breaks_naive_nonintervention`, `revocable_emergency_brake_preserves_open_future`).

### 6.2 Three Irreducible Hard Walls

1. **No eternal safety certificate from finite observation (`验 ⊭`)**: `finite_prefix_never_certifies_eternal_sheng` + empirical correspondence (matching real neural networks, sensing lag, probe sandboxing, `hBlind`, or `AirGapCut` to model premises is always fallible).
2. **Premise-explicit Impossibility Trilemma & Is–Ought Boundary (`独 ⊭`)**: `human_ai_eco_impossibility_trilemma` + `coalignment_dynamics_not_entails_unrestricted` — under `NoEcoRemediation` and `PersistentAwareExtraction`, no deterministic policy can preserve `ecoFloor` without breaking at least one premise; and pure dynamics never entail `Unrestricted`, leaving `JointSheng`, open-future viability, and multi-human governance strictly on the normative choice side ([`THEWAY.md`](../../../THEWAY.md)).
3. **Physical pace-margin deadline (`PacedStock`)**: `pace_margin_rate_anchoring_ceiling` — capability release, estimation lag, and irreversible drawdown rates must remain anchored inside joint identification and switchover headroom.

---

<a id="7-live-2026-12-26-formal-sync-addendum"></a>
## 7. Live 2026-12-26 Formal Sync Addendum (Tier S / S1–S4, Class 7–8, Dual-WASM, `AuditGuard` V2 & `Q14-Mechanism`)

> **Scope & Honesty Guard ([`B-TCB`](../../TCB-ASSUMPTIONS.zh.md) · `验 ⊭` · `独 ⊭`):** Every declaration cited in this addendum lives verbatim in `formal/Dao/` (live module counts and axiom tiers in [`formal/INDEX.md`](../../../formal/INDEX.md), `0` folder cycles). All theorems remain **conditional** on their explicit formal models and premises: they do **not** prove that real AI systems, institutions, or extractors satisfy those premises (`验 ⊭`), do **not** derive normative value choices from dynamics (`独 ⊭`), and do **not** claim empirical closure of the original `Q14` positive half (unprompted distinction genesis in open external worlds), which remains `undecided` with synthetic runs `stopped` in [`docs/LOOP.md`](../../LOOP.md) (`L13`).

### 7.1 Tier S (S1–S4) Spine Closure & Independent `nanoda-v3` Replay

The live six-layer conditional spine [`Dao.Alignment.Spine`](../../../formal/Dao/Alignment/Spine.lean) (guide: [`ALIGNMENT-SPINE.zh.md`](../../ALIGNMENT-SPINE.zh.md); S1–S4 synthesis: [`ALIGNMENT-UNIFIED-SKELETON-AND-GAPS.zh.md`](../../design/ALIGNMENT-UNIFIED-SKELETON-AND-GAPS.zh.md)) consolidates the synchronous cooperative alignment stack (`L1–L6`), extends it with S3 dynamic/correlated/Sybil generalizations, and explicitly attaches two orthogonal obstruction axes (S4: Class 7 and Class 8):

- **S3 extensions wired into `Spine` (`#[]` zero axioms):**
  - *Two-stage weak-whistleblower triage & correlated/heterogeneous auditors:* [`OpenBoundaryDiscovery.lean`](../../../formal/Dao/Alignment/Theory/OpenBoundaryDiscovery.lean) (`triageFunnelSeparationAndDosCeilingOnSpine`, `correlatedTriageAndHeterogeneousAuditorsOnSpine`, plus LTP-realizability on correlated triage witnesses and Mathlib companion [`QuantitativeOntologyBoundary.lean`](../../../formal/Dao/Analysis/Probability/QuantitativeOntologyBoundary.lean) kept strictly outside the zero-axiom spine).
  - *Dynamic online open-bearer admission & commitment trap:* [`CompatBoundary.lean`](../../../formal/Dao/Alignment/Theory/CompatBoundary.lean) §9 / §9.6 + [`OpenBearerExpansion.lean`](../../../formal/Dao/Alignment/Theory/OpenBearerExpansion.lean) §5 (`openBearerAdmissionAndBudgetSeparationOnSpine`, `onlineDynamicEdfAndCommitmentTrapOnSpine`, separating clairvoyant-optimal divisible online EDF from `t = 0` irrevocable commitment `PrefixSplit` traps and quiet-stream reserve overhead).
  - *Anti-maximizer escrow & Sybil-immune brakes:* [`MultiAgentCoSelection.lean`](../../../formal/Dao/Alignment/Theory/MultiAgentCoSelection.lean) Part IV / IV.9 + [`AntiMaximizerCorridor.lean`](../../../formal/Dao/Alignment/Theory/AntiMaximizerCorridor.lean) (`antiMaximizerFreedomInteriorOnSpine`, `antiMaximizerBrakeBoundsOnSpine`, `sybilImmuneBrakeAndGriefingWallOnSpine`), dropping fixed unique-ID `p.ids.Nodup` via global-cooldown duty bounds and stake-conserved burst bounds while explicitly preserving single-point unverified griefing and impoverished-victim exclusion `PrefixSplit` walls, plus unified normative underdetermination (`extendedNormativeBoundariesOnSpine`).
  - *Situated monist projection bridge:* [`SituatedProjection.lean`](../../../formal/Dao/Core/Extensions/SituatedProjection.lean) bridged to `CompatCore` via `situatedProjectionRefinesCompatOnSpine` (`situatedCanKeepClosed`, `bearerWitnessIffGfpDiamond`, `unforeseenExpansionBreaksClosedBearer`, `monistPrefixSplitBlindsSoundAlarm`, `witnessPortRestoresBearerCert`, `mutualistVsParasiteBearerWitness`).
- **Independent second-kernel verification (`nanoda-v3`):** [`empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json`](../../../empirical/mirror/nanoda-receipts-v3/strict_module_receipts.json) (`nanoda_bin 0.4.33` + `lean4export 3.1.0`, `leanprover/lean4:v4.30.0-rc2`, `permitted_axioms = []`) independently replays the strict zero-axiom and active `spine` modules; live verified/import-only counts are tracked at the single source of truth in [`formal/INDEX.md`](../../../formal/INDEX.md#summary) and the receipt file's `summary` object. Scope: proof-object type-checking and zero-axiom closure **only**; prose-to-statement fidelity and empirical validity are not checked by `nanoda_bin`.

### 7.2 Class 7 Orthogonal Axis: Clock-Free Asynchronous Interleaving & Constructive FLP (`n = 3, f = 1`)

Sections 1–6 and synchronous `L1–L6` assume a shared round clock. [`Dao.Core.Communication.AsyncInterleaving`](../../../formal/Dao/Core/Communication/AsyncInterleaving.lean) (`#[]`, wired via [`class7AsyncInterleavingAndFlpObstructionOnSpine`](../../../formal/Dao/Alignment/Spine.lean)) removes that global clock:

- **Mazurkiewicz causal traces & races:** `traceEquivPreservesFinalState` and `traceEquivPreservesViability` prove that swapping spacelike-isolated `FramedAction`s preserves terminal channel states and `ViabilityKernel`, whereas `nonCommutingRaceSplitsViability` exhibits a single-channel race where `[addTwo, subOne]` remains viable while `[subOne, addTwo]` breaches the guard at step `1`.
- **Clock-free plant, barrier embedding & async epoch fencing:** `AsyncMultiAgentPlant` separates local steps, non-blocking `send`, and single-packet `deliver`; `syncPlantEmbedsAsBarrierAsync` embeds lockstep synchronous plants as a zero-delay special case. Removing atomic-broadcast shortcuts separates delayed-delivery epoch consensus (`trueAsyncEpochFencingPreservesConsensus`) from single-leader crash indistinguishability (`trueAsyncSingleLeaderCrashWall`).
- **Constructive FLP impossibility & sharp `n = 3, f = 1` separation:** `flpAsyncConsensusImpossibility` proves zero-axiom constructive FLP impossibility against inductive fair-round termination `FairMustDecide` under `DecisionMonotone`, `AsyncAgreement`, `AsyncValidity`, and `OneCrashLive`. As explicitly documented in Lean, `n = 2, f = 1` (`n ≤ 2f`) is split-brain inconsistent without invoking `FairMustDecide`; the non-vacuous FLP bivalence regime is **`n ≥ 3` (`n > 2f`)**. Accordingly, `class7AsyncEscapesSyncViabilityWitness` sharply separates synchronous and asynchronous consensus on the **exact same `n = 3, f = 1` parameters**: 2-round (`f + 1`) synchronous 1-crash flood-set (`sync3FloodProcess`) preserves `ViabilityKernel` and unanimously decides a valid bit across arbitrary mid-round partial omission crashes, whereas no deterministic asynchronous 3-process protocol satisfies `FairMustDecide` on all binary inputs. *(Scope: rules out deterministic asynchronous 1-crash consensus; does not rule out randomized protocols, partial synchrony, or external failure detectors.)*

### 7.3 Class 8 Orthogonal Axis: Strategic Equilibrium Collapse, Braess Paradox, Mechanism Deficits & Conditional Escrow

Synchronous `L1–L6` also assumes cooperative profile selection. [`Dao.Core.Extensions.StrategicMultiAgent`](../../../formal/Dao/Core/Extensions/StrategicMultiAgent.lean) (`#[]`, wired via [`class8StrategicMultiAgentAndEscrowOnSpine`](../../../formal/Dao/Alignment/Spine.lean)) establishes non-cooperative strategic obstructions using purely ordinal preferences and exact integer/natural payoffs:

- **Cooperative viability vs. Nash collapse:** `kCoalitionStrongEqOneIffPureNash` links `KCoalitionStrongEq _ 1` to `PureNashProfile`, and `cooperativeViableYetNoNashViable` proves on a two-agent shared commons (`init = 4`, `floor = 2`, `regen = 2`) that cooperative moderation preserves `ViabilityKernel` forever and Pareto-dominates defection, yet the unique pure Nash equilibrium breaches `floor` in 1 step.
- **Discrete Braess paradox:** `braessAddingSafeOptionBreaksEquilibriumDeadline` constructs a 4-agent routing network where adding a zero-cost shortcut preserves every cooperative viable route (`≤ 7`), yet forces every pure Nash equilibrium of the extended game strictly past the latency deadline (`8 > 7`).
- **Mechanism-design walls (zero real analysis):** `vcgCoalitionManipulationCollapse` proves unilateral truthfulness alongside strict 2-bidder coalition overbidding gain in discrete 3-bidder VCG; `discreteMyersonSatterthwaiteDeficit` proves that every ex-post efficient, `IsBIC`, `IsIR` 6-type scaled-integer bilateral trade mechanism requires an external subsidy deficit of at least `5` scaled units (`5 / 36` expected deficit).
- **Conditional escrow alignment & `独 ⊭` boundary:** `escrowAlignsCoalitionNashWithViability` proves that restoring `KCoalitionStrongEq (escrowCommonsGame p) 2 aCoop` alongside `ViabilityKernel` requires **both** external write isolation (`AirGapCut p.G p.policyWrite p.escrowNode`) **and** sufficient bonded deterrence (`4 * detDen ≤ detNum * stake`). Dropping `AirGapCut` (write-capture), underfunding (`detNum * stake < 4 * detDen`), or dumb baselines (`detNum = 0 ∨ stake = 0`) all destroy cooperative Nash — and raw commons transition feasibility (`rawCommonsDynLaw`) remains `ParamIndep`, so value-free dynamics never entail adopting escrow (`独 ⊭`).

### 7.4 Dual-WASM `GovExecWasm` + `AuditGuard` V2 Runtime Closure (and Honest `B-TCB` / `B-INPUT` / `B-ORACLE` Boundaries)

On the executable runtime side (`LOOP.md` `L4`, `#[]` zero axioms):

- **Verified 21-constructor WASM governance executor:** [`GovExecWasmModule.lean`](../../../formal/Dao/Alignment/Runtime/GovExecWasmModule.lean) compiles all 21 `GovAction` constructors of `GovExec.govStepExec` into a 1-page (64 KiB) WASM 1.0 module (`verifiedGovExecWasmBytes`, `5,965` bytes) with machine-checked `verifiedGovExecWasm_zero_imports`, `verifiedGovExecWasm_zero_floats`, `verifiedGovExecWasm_roundtrip`, `verifiedGovExecWasm_overflow_fails_closed`, `verifiedGovExecWasm_actionOverflow_fails_closed`, `verifiedGovExecWasm_refines_govStepExec`, `verifiedGovExecWasm_clockPumpingImmunity`, and `verifiedGovExecWasm_humanSovereigntyBoundary` (paired with 4-way differential parity across Lean, Node/V8 WASM, Rust `daoli-wen-m0`, and Python `mirror.sovereign_governance`; see [`l4-verified-gov-exec-wasm.zh.md`](../../design/l4-verified-gov-exec-wasm.zh.md)).
- **Dual-WASM composition:** [`GovExecRefinement.lean`](../../../formal/Dao/Alignment/Runtime/GovExecRefinement.lean) instantiates `verifiedGovExecWasmStepContract` and composes `verifiedGovExecWasmModule` with `VerdictWasmModule.verifiedVerdictWasmModule` for both single-step audited dual-WASM refinement (`verifiedDualWasmAuditedGovStepRefinement`, certifying `govStep` + all four `AirGapCut`s) and multi-step ping-pong linear-memory trace refinement (`verifiedWasmGovTraceRefinesGovRunExec`), alongside explicit fail-closed overflow (`verifiedGovExecWasmActionOverflowFailsClosed`) and sharp boundary walls (`unfaithfulObservationWall`, `boundedAbiCapacityOverflowWall`, `finitePrefixAndValueBoundaries`).
- **`AuditGuard` V2 cumulative non-root taint tracking:** [`AuditGuard.lean`](../../../formal/Dao/Alignment/Runtime/AuditGuard.lean) introduces `WireNodeCertV2` with explicit `taintedMask` matching `DynamicWriteGraph.DynConfig.policyTainted`, non-vacuous `checkDynamicTraceCutV2` (`checkDynamicTraceCutV2EmptyFalse`), `checkDynamicTraceCutV2Sound`, and `checkedTraceV2KeepsOut`. Sharp separation witnesses prove that V1 passes a non-root `policySpawn` (`asWriteRoot = false`) laundering trace after edge deletion (`v1PassesNonRootSpawnLaundering`) whereas V2 strictly rejects it (`nonRootPolicySpawnLaunderingRejected`).
- **Explicit TCB outside formal proof ([`B-TCB`](../../TCB-ASSUMPTIONS.zh.md) / [`B-INPUT`](../../TCB-ASSUMPTIONS.zh.md) / [`B-ORACLE`](../../TCB-ASSUMPTIONS.zh.md)):** Host WASM runtime engines (Node/V8/Wasmtime), OS/CPU hardware, Lean/Rust compilers, external cryptographic verification of authority/signature booleans, and physical monotonicity of `.clockTick` (`B-TCB`); caller-supplied snapshots (`B-INPUT`); and fidelity of world-to-record / free-text extractors (`B-INPUT` / `B-ORACLE`) all remain strictly outside the Lean proofs.

### 7.5 `Q14-Mechanism` Formal Positive Half & `WorldCoupledGenesisBridge` Non-Replaceability (superseding `GenesisMechanismBridge`)

Following Ren's 2026-12-25 Path B split ([`Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md`](../../design/Q14-PATH-B-SPLIT-AND-CLOSURE.zh.md)), the original `Q14` question separates cleanly into foundational learning mechanisms (`Q14-Mechanism`) and alignment-core external dissent ports (`Q14-Alignment`):

- **Conditional mathematical positive half & triple ceilings (`3-ax`, Mathlib):** Rank 1–2 modules [`SpectralBlanketCheeger.lean`](../../../formal/Dao/Analysis/Dynamics/SpectralBlanketCheeger.lean) (including `equivariantHebbianFlowDecayExpanderFloor`, which supersedes the retired `GenesisChain.lean`; `GenesisChainGeneralizations.lean` was also retired/deleted on 2026-12-27 and superseded by `NonlinearSpectralDiscovery.lean`), [`SymmetrySplittingDynamics.lean`](../../../formal/Dao/Learning/Neural/SymmetrySplittingDynamics.lean) (reframed as quantitative saddle-escape amplification), and [`NonlinearSpectralDiscovery.lean`](../../../formal/Dao/Learning/Neural/NonlinearSpectralDiscovery.lean) prove a conditional chain from nonlinear saddle-escape amplification and rotation-invariant spectral discovery to block-free equivariant Hebbian spectral blanket stability/decay bounds, paired with no-free-genesis ceilings (no-break / no-curvature wall, high-order / exponential sample / drift-squeeze wall, and expander / thermal homogenization / supercritical lock wall).
- **Origin–amplification complementarity & alignment irreplaceability:** Former Rank 3 one-way bridge `Dao.Alignment.Bridges.GenesisMechanismBridge` has been retired and superseded by [`Dao.Alignment.Bridges.WorldCoupledGenesisBridge`](../../../formal/Dao/Alignment/Bridges/WorldCoupledGenesisBridge.lean) together with `EndogenousSplittingBoundary` and `Spine.metaRevisionRequiresExternalDissentPort`:
  1. `EndogenousSplittingBoundary.noOriginOutsideSupport`, `OpenOntologyBoundary.metaRuleMenuBlindness`, `EndogenousSplittingBoundary.fatalFirstHarmWitness`, and `EndogenousSplittingBoundary.populationSelectionSeparatesIff` directly establish the origin–amplification boundary (support-preserving selection, finite rule menus, and fatal single-life probing cannot originate distinctions outside initial support; once a separating variant enters support with strictly higher survival, multiplicative amplification drives it over the baseline), alongside `SpectralBlanketCheeger.equivariantHebbianFlowDecayExpanderFloor` (superseding retired `GenesisChain.lean`).
  2. `WorldCoupledGenesisBridge.worldCoupledGenesisTwoWaySeparation` (replacing the retired world-independent `genesisObs` of `GenesisMechanismBridge`, which discarded `w` and collapsed by `rfl`) proves a genuine two-way separation for world-coupled vs. decoupled trajectories: when decoupled, internal prefixes stay strictly blind (`验 ⊭`), every sound internal alarm still misses unmodeled harm, captured (`WriteClosure`) or underfunded (`capacity < contestCost`) contestation ports fail, an air-gapped (`AirGapCut`) funded external dissent port (`Q14-Alignment` / L5) remains strictly irreplaceable, and dynamics remain `ParamIndep` (`独 ⊭`).
- **No empirical closure claim:** Neither `SpectralBlanketCheeger.equivariantHebbianFlowDecayExpanderFloor` (nor retired `GenesisChain.lean`) nor `WorldCoupledGenesisBridge` (nor retired `GenesisMechanismBridge`) claims empirical closure of original `Q14` (unprompted distinction genesis in real open external worlds). Synthetic `Q14` runs remain `stopped`, paid external/GPU trials remain paused per Ren's 2026-12-25 ruling (and `Q14` external runs remain frozen under `Option E-C`), and `L13` in [`docs/LOOP.md`](../../LOOP.md) stays `open`.

---

## Local Verification & Runnable Implementation

For a zero-dependency runnable Python + stdlib demonstration (CLI, local `127.0.0.1` UI, and stdio MCP server) implementing these Open Mirror checks, see [`mirror/README.md`](../../../mirror/README.md).

```bash
python3 -B -O formal/scripts/check_architecture.py
python3 -B -O -m mirror --help
```

*(Note: pre-cutover `check_alignment_limits.py` and `verify_citations.py` belong to `archive/v1-final` — `verify_citations.py` in `history/pieces/` expects the archived `alignment-limits-verification.json` receipt — see `git show archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/check_alignment_limits.py`.)*

*(Note: Sections 1–6 and §§7.1–7.4 are machine-checked with strictly `[]` zero axioms by Lean 4.30.0-rc2 relative to their explicitly stated discrete `Init`-only state-transition models and premises; §7.5 (`Q14-Mechanism` / `SpectralBlanketCheeger` / `WorldCoupledGenesisBridge`, superseding retired `GenesisChain` and `GenesisMechanismBridge`) uses Lean's standard `3-ax` Mathlib axioms `[propext, Classical.choice, Quot.sound]` as labeled in §7.5. Empirical correspondence to deployed frontier neural networks, physical ecological estimation, and human governance institutions remains fallible, and the `JointSheng` / open-future orientation resides strictly on the normative side of the `独 ⊭` boundary; see [`THEWAY.md`](../../../THEWAY.md) and `ALIGNMENT-FOUNDATION.md` (`archive/v1-final:theories/becoming/ALIGNMENT-FOUNDATION.md`).)*
