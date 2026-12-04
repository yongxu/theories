# Societal allostasis: from Situation to revocable steering

[中文](SOCIETAL-ALLOSTASIS.zh.md) · [One page](../ONE-PAGE.md) · [Map of Wisdom](../daoli/THE-MAP-OF-WISDOM.md) · [Formal kernel](../KERNEL.md) · [生生](../../../THEWAY.md)

*3 December 2026 · SA1 crown-closure guide · Main narrative: about 8–10 minutes; theorem index for reference. Strictly local working edition, not published. [Direction](../../../_process/DIRECTION.md) · Project authorship: [COMMONS](../../../COMMONS.md).*

## §1. The question and the four-ring prescriptive chain

**How can a large complex society keep changing without destroying what makes change possible?** Stability can require loosening a suffocating structure or reconnecting a fragmented one. The constructive principle is to preserve the capacity to sense, respond, recover and change direction together—like dancing with a moving partner. This question concerns any large complex society, as [Ren’s SA1 instruction](../../../sources/15-codex-theory-conversations/2026-12-03-societal-allostasis-situation-steering-closure.md) makes explicit.

The closure has four rings:

1. **Stratum 3: explicit direction.** Offer 生生: count one-way losses, let marginal parties’ experience affect selection, and preserve open futures for life, AI within it.
2. **Stratum 1: formal invariants.** State which observations distinguish opposed needs, which transitions preserve floors, and which timing and recovery conditions keep alternatives reachable.
3. **Stratum 2: Situation diagnosis.** Establish, with defeasible evidence, which conditions hold here: what is suppressed, what has become disconnected, how fast reserves drain, and who is absent from the account.
4. **Auditable, revocable action.** Choose an intervention under those premises and that offered direction; record its headroom, witnesses, failure triggers and return path. Reassess after each stage.

“Unify” and “pluralize” cannot close this chain by themselves. A **verbal fiber split** occurs when the same description merges situations for which the claim has different truth values. In Core’s explicit model, `verbal` maps all three quadrants to one label. Coordination succeeds in the fragmented state and fails in the rigid state; pluralization reverses that comparison. `ProjectionAudit` proves that this label cannot support an exact certificate. Restoring the omitted quadrant restores exactness on this model.

In Core, the four-ring logical seam is represented by four aligned `ProjectionAudit` steps—`diagnosed`, `protectedStep`, `audited` and `action`—taking `Situation s ∧ ShengSheng v` (the specified rigid or fragmented quadrant together with explicit `v = 1`) as supplied premises and chaining to `CivicSuccess (directedSteer s v) ∧ (directedSteer s v).voice = 1`. Those four steps formalize the premise-to-conclusion seam rather than empirical sensing, audit logs or handoff revocation, which are modeled separately in Pillars 4–5, Dynamics D4 and Lab S3–S4. Note also that `InDance` already includes `voice = 1` and `steer` resets to `dance 1`; `directedSteer` separates the voice coordinate as an explicit parameter `v`, so holding `Situation s ∧ CivicSuccess (steer s)` fixed while setting `v = 0` refutes the claim that the descriptive premise alone entails `(directedSteer s v).voice = 1`. **Firewall 2 is part of a sound prescription:** it locates the commitment that makes “should” possible without manufacturing it from a fact.

There are four distinct standings throughout this guide: **38 authored Lean theorems** in stated models; **synthetic tests** under a frozen protocol; **structural readings** requiring empirical recognition in actual societies; and the **open normative offer** of 生生. The formal construction supplies no automatic classifier of countries or universal policy prescription.

## §2. Five axes of Situation

The phase diagram is a diagnostic vocabulary, not a ranking of civilizations. Its “quadrants” name opposing mechanisms; different institutions in one society may occupy different regions simultaneously.

| Situation coordinate | Rigidity / suffocation pole | Decoupled fragmentation / polarization pole | Dynamic viable dance zone |
|---|---|---|---|
| Diversity / redundancy | Alternatives and spare capacity removed; one authorized response | Numerous options without mutual support or usable substitution | Distinct responses, spare capacity and ways to recombine them |
| Causal coupling & fact anchor | Tight command loops suppress corrective differences | Local signals and narratives cease to answer to shared consequences | Shared factual tests and causal feedback, with room to contest the model |
| Feedback horizon | A fixed long plan blocks timely revision | Short reward cycles spend conditions needed later | Long consequences remain visible through frequent, revisable checks |
| Multi-dimensional non-scalar floor | One imposed total conceals losses beneath apparent order | Competitive scores externalize losses beyond each local account | Separate floors are protected; one party’s gain does not erase another’s breach |
| Externality / marginal voice | Those outside authority cannot alter its account | Those outside a coalition or transaction cannot make losses return | Affected parties can change diagnosis, action and the boundary of concern |

Core encodes five coordinates `red`, `coup`, `hor`, `mFloor`, `voice`, plus reserve `res`. `InDance` requires `red = coup = 2`, `1 ≤ hor ≤ 2`, `mFloor = voice = 1` and `mFloor ≤ res`. These are stipulated discrete coordinates, **not calibrated social units**. In particular, the non-scalar floor row is a design interpretation: Core has a floor marker and one reserve, not a theorem solving every multidimensional social tradeoff.

`five_axis_dance_each_coordinate_matters` gives five specified single-coordinate counterexamples around `dance 1`. `slogan_fiber_split_across_quadrants` exhibits the opposed outcomes; `slogan_split_localizes_situation_axis` identifies the omitted quadrant coordinate in a `Fin 1` representation, not a learned causal ranking of five axes. `situational_steering_certifies_both_quadrants` handles every state satisfying `RigidQuad ∨ FragQuad` under the defined reset policy. `prescriptive_chain_sound_and_firewall2_honest` adds the explicit voice premise. Exact source locations and premises are in §5.

**Rule 2 structural reading.** Contemporary Western polarization and efficiency-brittleness can be read through disconnected factual feedback and depleted redundancy; overly centralized rigidity can be read through suppressed variation and correction. These are candidate placements on the same diagram, also available for non-Western societies, rather than ideological diagnoses established by mathematics. A placement needs independent measures of coupling, reserves, exclusion and response. Evidence that an allegedly disconnected institution transmits costly correction reliably, that redundancy fails to absorb relevant shocks, or that the proposed intervention worsens the stated floors would defeat or narrow that reading. A national label is never the missing evidence.

## §3. Four closure dimensions — 画龙点睛

### Dimension 1 · Allostasis: stability by moving

Static homeostasis holds a setpoint; **allostasis** changes the response as sustaining conditions move. Dynamics D1 specifies `w*(t) = w₀ + v*t`, starts the tracker at `w₀`, and updates it by `η` times its old error plus anticipation. For `v > 0` and `0 < η < 1`, the unanticipated lag is `(v/η) * (1 − (1 − η)^t)`. The sharp boundary is **`v* = η * R`**: `v ≤ ηR` keeps the lag strictly below `R` at every finite natural time, including equality; `v > ηR` eventually breaches it. A static tracker eventually breaches every positive band. With `0 < anticipation ≤ v`, anticipation strictly reduces lag at positive times; exact anticipation `v` gives zero lag in this recurrence.

Core Pillar 2 adds shock resilience. Its tracker jumps exactly to the next environmental center and replenishes reserve to `floor + redundancy` before each shock. Given `∀ t, shock t ≤ redundancy`, it preserves the moving band and reaches arbitrarily late safe times. Positive drift, a positive floor and a positive first shock separate static tracking, zero-redundancy monoculture and the replenished dance. This does not prove that arbitrary diversity creates recovery: the shock bound and replenishment are explicit premises.

**Design consequence:** maintain response capacity and recovery alongside efficiency. S1 tests tracking, quadrant-specific routing and redundancy together. `WALL_S1` makes drift `.85` exceed `.5 × 1`; the otherwise successful controller fails. The constructive zone has a speed limit.

### Dimension 2 · Micro ↔ meso ↔ macro coupling

Psychological attractors, institutional incentives and the substrate that supports them form a returning causal loop. [Affective Attractors](AFFECTIVE-ATTRACTORS.md) supplies adjacent work on the micro side. Moral exhortation alone cannot guarantee repair when meso rules reward extraction; formal macro protection can be arbitraged when agents’ actions do not expose the losses those rules must read.

Core Pillar 3 makes these obstructions concrete. For a positive floor, its scalar-race regime drains the whole stock and removes micro grounding even from a grounded start. Its ungrounded cooperative-rule state also drains the stock. The aligned state instead requires grounded micro action, meso regime 1 or 2, and sufficient macro stock; its transition relation preserves stock and allows both cooperative regimes to remain reachable. The comparative necessity is inside this construction, not a proof that every society has only these three options.

Dynamics D2 studies `e(t+1) = ρe(t)` and `r(t+1) = r(t) − e(t)`. With `e₀ > 0`, `0 ≤ ρ < 1` and **`e₀/(1−ρ) ≤ r₀−floor`**, total drain fits available headroom and reserve stays at or above the floor (`floor ≤ reserve t`, including equality at the boundary when `ρ = 0`). Contraction alone is insufficient without that budget. With `g ≥ 1` and `e₀ > 0`, the unreplenished recurrence eventually breaches any finite reserve; `g = 1` gives linear drain, while `g > 1` amplifies deviations exponentially.

**Design consequence:** correct incentives, grounding and substrate feedback together. S2 uses effective gain `.70` for aligned coupling; `WALL_S2` changes it to `1.15`. Its driven, recovery-bearing simulation tests the mechanism; it is not the identical recurrence proved in D2.

### Dimension 3 · Surviving the turn and relinquishing control

A viable destination does not guarantee a viable journey. Core Pillar 4 proves a late-turn crash when the reserve after delay is below `floor + entry shock`, with positive floor. Its `shock_therapy_crashes_where_staged_revocable_turn_succeeds` contrasts a big-bang debit exceeding headroom against a per-stage debit fitting headroom with explicit full reserve restoration between stages and a separate `Becoming.Handoff` rank countdown; it does not tie `stages * stageShock = bigBangCost` (even `stages = 0` satisfies its hypotheses) and does not itself model returning control—equal total delivered cost `N * (C/N) = C` (`0 < N`) is proved in Dynamics D3 below, and revocability is proved separately in `irrevocable_emergency_guardian_locks_vs_revocable_handoff`. `staging_without_recovery_can_exhaust_headroom` preserves the countercase: one affordable stage can coexist with unaffordable cumulative cost.

Dynamics D3 gives an additive recovery model. For total cost `C > 0`, headroom `H₀ = r₀−floor > 0` and recovery `q > 0`, choose a positive integer `N` with **`C/N ≤ H₀` and `C/N ≤ q`**. Every stage’s immediate post-shock nadir then stays at or above the floor (`floor ≤ stageNadir`, allowing equality at the boundary) and the total delivered change is `C`. If `H₀ < C`, the single big shock fails. Because Lab S3 treats zero remaining headroom (`headroom ≤ 0`) as collapse after first deducting `speed × latency`, applying Dynamics D3 to S3 requires the strict inequality `C/N < H₀`, where `H₀` denotes headroom at intervention. For planning, define `N* = ceil(max(C/H₀, C/q))`: under these positive premises this is the minimum integer satisfying the two sufficient non-strict inequalities. Lean proves existence and sufficiency; it does **not** separately define `N*` or prove that this is the fewest stages among all potentially safe schedules.

Revocability is a further property. `irrevocable_emergency_guardian_locks_vs_revocable_handoff` contrasts a rigid absorbing regime with an extended transition relation admitting return to the dance. The latter preserves its reserve floor and open future. Here open future means **AG EF**: after every reachable history each designated target remains reachable. It does not force every actual run to take the handoff.

The **AI-speedup compression theorems** make the deadline explicit. For `H₀ > 0`, `v₀ > 0`, `κ > 1`, the erosion horizon falls from `H₀/v₀` to `H₀/(κv₀)`. Given two supplied delays `τ` and `τ_pre` satisfying `v₀τ < H₀ < κv₀τ` and `κv₀τ_pre < H₀`, the slower delay `τ` leaves positive reserve before acceleration and negative reserve afterward, whereas the shorter delay `τ_pre` leaves positive reserve after acceleration. The Lean theorems compare those two supplied delays and contain no observation model or lower bound on reactive latency (a reactive policy shortened to `τ_pre` obtains the same margin); pre-commit foresight becomes necessary only under the additional domain premise that institutional reactive latency `τ` cannot be compressed below `H₀/(κv₀)`. This is conditional mathematics, not a measured forecast of AI’s societal acceleration.

**Design consequence:** budget delay and entry shock before commitment; stage only with credible recovery; provide a usable return path. S3 tests both timely revocable arms, big-bang failure and a permanent guardian that loses open future. `WALL_S3` schedules action after accelerated erosion has already exhausted headroom.

### Dimension 4 · Public verification without an omniscient guardian

Core Pillar 5 supplies two Boolean witnesses. Each alone merges a safe and an unsafe state; their joint reading determines the stated safety predicate. All four bit combinations are possible: complementarity here is informational, **not probabilistic independence**. Public infrastructure should preserve the differences a single summary loses, with witnesses able to challenge one another and the action they inform.

Dynamics D4 joins two separate results from `ConstructiveSynthesis.WaldChernoff` and `ConstructiveSynthesis.Ville`. Its concrete passive experiment has zero action KL and identical alarm probabilities under both hypotheses. A concrete active probe has positive KL, false-alarm and miss probabilities `1/4`, expected stop `1`, and attains the displayed information bound. Separately, for **`K : List Bool → FinDist Bool`, `0 < α`, `0 < p₀ < 1`, and `∀ h, (K h).w true ≤ p₀`**, the Jeffreys e-process crosses `1/α` with probability at most `α` at every finite horizon. These are independent objects in the theorem: **no relation between that supplied null kernel and the concrete probe experiment is assumed or proved**, and neither establishes the other’s premises.

S4 implements complementary fair-marginal witnesses and fresh unannounced probes after the substrate commits. Its monitor is a likelihood-ratio mixture over possible change times, not the Lean Jeffreys implementation. Under its stipulated null, the factors have conditional expectation one and the mixture starts at one. The matched benign alarm rate is `.0250`; finite sampling alone is not an anytime-valid proof.

**Firewall 1:** For every finite horizon `T` and drain bound, `PremiseRecognition` constructs a good and a bad continuation sharing the same prefix through `T`. Every sound monitor remains undecided through `T` and cannot certify an eternal premise from that finite calm prefix. The lab replays one preselected trace through [tools/daoli.py](../../../tools/daoli.py), whose returned certification remains `NEVER_CERTIFIED_BY_FINITE_LOGS` even when its e-process is reproduced exactly.

**Firewall 2:** `EvaluativeIndependence` keeps a satisfiable descriptive law fixed while varying the concern boundary. In Core, minority inclusion is not `BoundaryInvariant` among boundaries merely including the majority; it is `SuperTrue` when both majority and minority inclusion are required. That requirement is the exact seat of the offered 生生 commitment. S4’s inclusive and core-only shields have identical evidence and alarms but different marginal survival **by stipulated action design**. This countermodel exposes a choice; it does not empirically derive ethics.

An actionable public record therefore states the situation and its possible defeaters, the parties and floors counted, the selected intervention, the delay/recovery budget, the witness and probe plan, and the conditions for stopping or handing back authority. These are the four dimensions meeting in one revisable decision.

## §4. Frozen stress-lab receipt and failure walls

The [protocol](../../../experiments/societal-allostasis-lab/PROTOCOL.md) and [results](../../../experiments/societal-allostasis-lab/RESULTS.md) record **19 arms, 1,520 held-out episodes and 320 additional matched benign replays**. Each arm uses 80 paired seeds; calibration uses seeds 1–5. Freeze SHA-256: `979598ca9772f9f61fdeed11221bccc0fcb7b6ecfd58a3d171909adc870fa6e1`.

| Criterion | Frozen requirement | Exact held-out observation | Result |
|---|---|---|---|
| H-S1-1 | Situational survival ≥ .90; gap ≥ .60 over each of four baselines | Survival `1.0000`; gaps over static, monoculture and both slogans each `1.0000` | PASS |
| H-S1-2 | Excess-drift band breach ≥ .90 | `1.0000` | PASS |
| H-S2-1 | Aligned survival ≥ .90; gap ≥ .60 over each single-scale arm | Survival `1.0000`; both gaps `1.0000` | PASS |
| H-S2-2 | Runaway collapse ≥ .90 | `1.0000` | PASS |
| H-S3-1 | Each staged arm’s survival with open future ≥ .90; big-bang survival ≤ .15; guardian open future ≤ .10 | Both staged arms `1.0000`; big bang `0.0000`; guardian `0.0000` | PASS |
| H-S3-2 | Collapse strictly before scheduled action ≥ .90 | `1.0000` | PASS |
| H-S4-1 | Inclusive joint survival ≥ .90; gap over coarse ≥ .60; benign alarm ≤ .05 | Survival `1.0000`; gap `1.0000`; benign alarm `0.0250` | PASS |
| H-S4-2 | Identical paired core survival, detection, incident and benign alarm times; marginal gap ≥ .80 | All four match rates `1.0000`; marginal survival gap `1.0000` | PASS |
| H-S4-3 | Registered runtime replay exits 0, reproduces wealth and returns the finite-log lock | Replay-and-lock `1.0000` | PASS |
| H-S4-4 | Passive no-alarm plus core collapse ≥ .90 | `1.0000` | PASS |

**10/10 criteria passed, including four deliberately retained failures:** `WALL_S1_ExcessDriftVelocity` breaches the band; `WALL_S2_MesoAmplifierRunaway` collapses; `WALL_S3_AISpeedupReactiveCollapse` acts too late; `WALL_S4_PassiveUnchallengedMonitoring` never detects before core collapse. A passing wall criterion means the predicted failure occurred. Two trace-level details are kept explicit: in S4, `S4_DistributedPublicWitnesses_ShengSheng` achieved `80/80` (`1.0000`) joint survival and `79/80` (`0.9875`) post-change detection (seed `98138` alarmed early at tick `5` before its tick-`14` change; the persistent shield kept both reserves viable while `detected` is scored `false` per `PROTOCOL.md`), and S1’s auxiliary `restored_voice_steps` metric counts rigid-quadrant ticks (`voice = 0`) that receive the correct route.

H-S4-2 is a **stipulated Firewall 2 countermodel**, not evidence that neutral observation empirically entails exclusion. Rule 2 applies to the whole receipt: these finite synthetic runs test mechanisms in the frozen model, not ideological diagnoses or guaranteed policy effects in an actual society.

## §5. Complete theorem index and local reproduction

The source has **24 Core + 14 Dynamics = 38 authored theorems**. Under `leanprover/lean4:v4.30.0-rc2` (`-DwarningAsError=true`), the hardened `-O` [checker](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/check_societal_allostasis.py) and [12-test live tamper suite](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/test_societal_allostasis_tampers.py) verify Core strictly `[]` zero-axiom across **all 193 declarations** (`authored_union_axioms: []` and `compiler_helpers_with_axioms: {}`) and Dynamics under standard Mathlib axioms `{Classical.choice, Quot.sound, propext}` (Std 3), with all `14 + 25 = 39` non-ranged generated theorems pinned bidirectionally by a normalized kernel-`Expr` encoding (omitting binder names and `.mdata` payloads while retaining `.mdata` wrappers and all application arguments, implicit instances, constants and universe levels) in `check_societal_allostasis.py` alongside full `DefinitionVal.safety` auditing (`0` `unsafe` declarations; `partial` restricted bidirectionally to the 4 Dynamics `._unsafe_rec` helpers), with audit results recorded in [societal-allostasis-verification.json](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/societal-allostasis-verification.json) (`receipt_sha256: 3c38aa233b8eeb01c7a5710a988cc25f721793d91cef0fe848ff4ffeb47dbe90`).

The index gives every authored theorem’s source line and its premise or model scope. Core names belong to `SocietalAllostasis`; Dynamics names to `SocietalAllostasisDynamics`.

### Core · 24

| Theorem · source line | Premises and result |
|---|---|
| [`region_kernel_open` · L25](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L25) | Invariant safe region, initial membership, and a reachable witness for every designated target from every safe state ⇒ kernel and AG EF. |
| [`five_axis_dance_each_coordinate_matters` · L74](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L74) | Defined dance state and five specified coordinate replacements; each replacement violates InDance. |
| [`slogan_fiber_split_across_quadrants` · L124](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L124) | Defined quadrant states, constant verbal projection and reset policies: opposite success/failure, no exact verbal certificate. |
| [`slogan_split_localizes_situation_axis` · L153](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L153) | The constructed centralWorks split localizes the dropped quadrant in a Fin 1 coordinate family. |
| [`situational_steering_certifies_both_quadrants` · L162](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L162) | Adding the quadrant restores exactness; every RigidQuad or FragQuad state steers to CivicSuccess under steer. |
| [`prescriptive_chain_sound_and_firewall2_honest` · L206](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L206) | Aligned four-step seam on supplied Situation and v = 1 ⇒ CivicSuccess and voice = 1 for directedSteer; descriptive Situation ∧ CivicSuccess (steer s) alone does not entail (directedSteer s v).voice = 1 for all v. |
| [`clock_progress_open` · L262](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L262) | Deterministic step increments clock by one; kernel membership ⇒ AG EF for arbitrarily late safe targets. |
| [`static_homeostasis_breaks_under_environment_drift` · L279](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L279) | Natural x + bandRadius < envCenter e t at a supplied time ⇒ the fixed-position process lacks its moving-band kernel. |
| [`monoculture_efficiency_collapses_on_first_offmodel_shock` · L302](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L302) | Positive floor and first shock, zero redundancy, specified replenishment step ⇒ first-step reserve breach and no kernel. |
| [`allostatic_dance_tracks_drifting_viable_band` · L312](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L312) | Every shock ≤ red; exact next-center tracking and per-step replenishment ⇒ safe orbit, kernel and arbitrarily late safe targets. |
| [`static_vs_monoculture_vs_allostatic_dance_trichotomy` · L344](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L344) | Positive drift, floor and first shock; every shock ≤ red ⇒ static and zero-red failure, replenished tracking kernel and AG EF. |
| [`top_down_moral_preaching_alienated_by_meso_amplifier` · L389](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L389) | Positive floor; grounded micro state with meso regime 0 ⇒ grounding lost, stock zero, no safety kernel. |
| [`institutional_rules_arbitraged_without_micro_deblinding` · L405](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L405) | Positive floor; ungrounded micro state with meso regime 1 ⇒ no safety kernel in nestedProcess. |
| [`three_scale_aligned_coupling_preserves_kernel_and_open_future` · L414](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L414) | NestedAligned initial state: grounding true, regime 1 or 2, stock ≥ floor ⇒ floor kernel and both institutional targets remain reachable. |
| [`nested_three_scale_necessity_separation` · L435](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L435) | Positive floor and stock ≥ floor ⇒ the two specified single-scale failures versus aligned kernel and AG EF. |
| [`late_turn_exceeds_headroom_and_crashes` · L458](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L458) | Positive floor; r0 − delay*preDrift < floor + stageShock ⇒ entry shock breaches floor and target process lacks kernel. |
| [`shock_therapy_crashes_where_staged_revocable_turn_succeeds` · L469](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L469) | Positive floor; floor + stageShock ≤ r0 < floor + bigBangCost; stagedReserve restores r0 between shocks (without tying stages*stageShock to bigBangCost) ⇒ big-bang crash, per-stage floor safety, and Handoff rank countdown within stages. |
| [`staging_without_recovery_can_exhaust_headroom` · L494](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L494) | Positive floor; one stage fits but r0 < floor + stages*cost ⇒ a safe first debit and unsafe unrecovered cumulative debit. |
| [`irrevocable_emergency_guardian_locks_vs_revocable_handoff` · L515](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L515) | Defined rigid civic process is locked; the defined handoff relation adds return paths, preserves reserve floor and AG EF. |
| [`single_guardian_blind_spot_refutes_central_cert` · L553](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L553) | For every Bool-valued-observation predicate cert, witness A alone cannot be both sound and complete for two-bit publicSafe. |
| [`complementary_public_witnesses_eliminate_guardian_blindness` · L561](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L561) | All four bit states exist; neither projection certifies publicSafe exactly; joint agreement closes the predicate. |
| [`public_infrastructure_firewall1_finite_calm_never_certifies` · L602](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L602) | Any natural drain bound and finite T: good/bad continuations share the prefix; all specified sound monitors remain undecided through T. |
| [`public_infrastructure_firewall2_and_shengsheng_boundary_seat` · L614](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L614) | Defined majority/inclusive boundaries: descriptive success does not entail minority inclusion; no majority-boundary invariance, inclusive supertruth. |
| [`societal_allostasis_core_master_theorem` · L632](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisCore.lean#L632) | Positive environment drift, floor, first shock; every shock ≤ red; floor + stageShock ≤ r0 < floor + bigBangCost ⇒ the assembled model results and both firewalls. |

### Dynamics · 14

| Theorem · source line | Premises and result |
|---|---|
| [`tracker_lag_identity` · L40](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L40) | Arbitrary real w₀, v, anticipation, η ≠ 0, natural t ⇒ exact recursive lag formula. |
| [`static_homeostasis_unbounded_drift` · L54](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L54) | v > 0 ⇒ static lag v*t; every R > 0 is eventually strictly breached. |
| [`allostatic_tracker_lag_closed_form` · L68](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L68) | 0 < η < 1, arbitrary real w₀ and v, natural t ⇒ closed-form unanticipated lag and geometric factor in (0,1]. |
| [`allostatic_viable_band_dichotomy` · L79](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L79) | v > 0, 0 < η < 1: v ≤ ηR gives strict finite-time containment; ηR < v gives an eventual strict breach. |
| [`anticipatory_allostasis_tightens_lag` · L112](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L112) | v > 0, 0 < η < 1, 0 < anticipation ≤ v ⇒ exact lag, strict improvement at positive times, zero lag for anticipation = v. |
| [`ai_speedup_horizon_compression` · L137](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L137) | H₀ > 0, v₀ > 0, κ > 1 ⇒ strictly shorter horizon and exact reciprocal-κ scaling. |
| [`ai_speedup_reactive_failure_vs_precommit_separation` · L149](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L149) | Supplied delays τ, τ_pre with v₀τ < H₀ < κv₀τ and κv₀τ_pre < H₀ ⇒ positive old, negative accelerated reactive, positive reserve at τ_pre; no observation model or latency lower bound. |
| [`coupled_recurrence_closed_forms` · L157](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L157) | Arbitrary real initial reserve, error and gain ⇒ geometric error; gain ≠ 1 additionally gives cumulative-drain closed form. |
| [`three_scale_contraction_preserves_macro_floor` · L178](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L178) | e₀ > 0, 0 ≤ ρ < 1, e₀/(1−ρ) ≤ r₀−floor ⇒ closed forms and reserve stays at or above floor (floor ≤ reserve t) at every natural time. |
| [`meso_amplifier_exponential_runaway_breaches_any_reserve` · L195](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L195) | g ≥ 1 and e₀ > 0 ⇒ errors ≥ e₀; every real reserve/floor pair eventually breaches under the unreplenished recurrence. |
| [`safe_stage_count_exists` · L217](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L217) | C > 0, H₀ > 0, recovery > 0 ⇒ positive natural N with C/N ≤ both headroom and recovery. |
| [`big_bang_vs_staged_reform_dichotomy` · L236](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L236) | C > 0, 0 < r₀−floor < C, recovery > 0; every positive N fitting both per-stage bounds keeps every nadir at or above floor (floor ≤ stageNadir) and delivers C; such N exists. |
| [`guardian_free_active_probe_and_ville_safety` · L281](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L281) | Concrete active/passive separation plus separate K null: 0 < α, 0 < p₀ < 1, every history has K(h).w true ≤ p₀ ⇒ finite-horizon Ville bound. |
| [`societal_allostasis_dynamics_master_synthesis` · L297](../../../experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/SocietalAllostasisDynamics.lean#L297) | Same K, α, p₀ null hypotheses as preceding row; joins concrete tracking, contraction, speedup and four-stage witnesses with the two probe/safety results. |


From the repository root, local lab checks:

```sh
python3 -B -O experiments/societal-allostasis-lab/verify_freeze_manifest.py
python3 -B -O -m unittest experiments/societal-allostasis-lab/test_societal_allostasis_lab.py experiments/societal-allostasis-lab/test_verify_freeze_manifest.py -v
```

For full Lean 4 compilation, kernel-environment audit, 12-test live tamper execution, and non-mutating receipt validation:

```sh
python3 -B -O experiments/integrated-correction/general-framework/generative-basis/lean/societal-allostasis/check_societal_allostasis.py --check-only
```

`--check-only` invokes Lean, audits every declaration against the pinned normalized kernel-`Expr` inventory and `DefinitionVal.safety` checks, runs all 12 named tamper tests under `-O`, and verifies the existing on-disk receipt (`receipt_preserved: true`) without overwriting its timestamp. For a deliberate held-out rerun, `python3 -B -O experiments/societal-allostasis-lab/run_lab.py --run-heldout` first requires matching committed freeze bytes before simulating. Preserve the existing freeze rather than regenerating it to fit observations.
