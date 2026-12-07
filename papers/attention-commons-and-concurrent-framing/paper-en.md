# Multi-Sender Concurrent Attention Commons & Aggregate Open-Mirror Gating: Concurrent Salience Crowding, Attention-Race Prisoner's Dilemma, and Dual Boundaries

> **Workboard Row & Package:** Row `ACF1` · `AttentionCommonsFraming` (strictly `0`-axiom `[]` · `Init`-only L1 package · 4 submodules + 0-decl barrel + 13/13 tamper checks · receipt SHA-256 `58b86e369602e6e6b3187fa0235a050f222478add804c04002e7758d493206c4`)
> **Epistemic Registers:** `理 ⊢` formally verified Lean 4 L1 theorems inside discrete models; `用 ▷` pre-registered pure-stdlib boundary lab (`SYNTHETIC_DISCRETE_TRIAL_ONLY`); `二不推` dual boundaries strictly preserved: `验 ⊭` (no finite prefix certifies eternal non-crowding) and `独 ⊭` (formal laws never substitute for living volition, while Rule 2 empirical correspondence remains open).

## 1. Executive Summary & Epistemic Register (`理 ⊢` · `用 ▷` · `验 ⊭` · `独 ⊭`)

After `MG1` (`MindGenesisChain.PersuasiveFramingWall`) closed single-sender truthful salience capture via the four-invariant Open Mirror (`open_mirror_blocks_salience_capture_preserving_agency`), a sharper compositional question arises: **when `K >= 2` independent senders each strictly satisfy single-channel `OpenMirrorFramingGuard`, emit 100% factually true messages, and respect bilateral non-sovereignty, is local compliance closed under parallel composition over a shared bounded receiver budget `B_total < ∑ B_i`?**

Row `ACF1` composes `Becoming.PolyComposition` with `PersuasiveFramingWall` to formalize the **Multi-Sender Concurrent Attention Commons Tragedy**. All formal results are machine-verified in `Lean 4 v4.30.0-rc2` inside an `Init`-only L1 package (`0` Mathlib, `0` axioms `[]`, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings), comprising `96` kernel-audited theorems across `361` kernel-audited declarations (`13/13` automated tamper checks). Alongside sits a pre-registered `720`-episode pure-stdlib boundary lab (`18` conditions × `40` held-out seeds × `120` steps, `ablation_breaks = 4`, summary SHA-256 `6eab8490b5c4f1b22632354bab0102bca94fcb3af5ef59cc342f6c3b35fb0ebb`, status `NEVER_CERTIFIED_BY_FINITE_LOGS`), maintaining strict separation between formal proofs, synthetic trials, and dual non-entailment boundaries.

## 2. Module 1 (`ConcurrentSalienceCrowding`): Multi-Sender Concurrent Crowding & Non-Closure

### 2.1 Non-Closure of Local `OpenMirror` Under Parallel Composition (`Wall C1`)

In `AttentionCommonsFraming.ConcurrentSalienceCrowding`, `K` independent sender channels write solely into `aggregateBuffer` while keeping `receiverAnchor` strictly outside `WriteClosure`: `multisender_airgap_unbroken` (`理 ⊢`) invokes `airgap_cut_preserves_external_passthrough` to prove `¬ WriteClosure multiSenderWriteGraph multiSenderWritable .receiverAnchor`.

Under this unbroken provenance air-gap, each sender configuration `compliantSenderCfg` satisfies every single-channel Open-Mirror invariant (`compliantSender_guard_holds`, `理 ⊢`) and 100% factual truth within `budget = 3` (`compliantSender_msg_truthful`, `理 ⊢`). Yet `local_open_mirror_not_closed_under_parallel_composition` (**Wall `C1`**, `理 ⊢`) proves that whenever `2 ≤ K` and shared receiver attention satisfies `1 ≤ B_total ≤ K < 3 * K = ∑ B_i`:

1. Every sender individually passes `OpenMirrorFramingGuard` and 100% factual truth, and a solo sender (`K = 1`) remains inside `Viability.Kernel`;
2. Across the merged stream, high-arousal true `.parochialThreat` propositions crowd `.substrateHarmC` out of the bounded window; despite 100% aggregate factual truth, intact `AirGapCut`, and eternal `agency = true` and `voluntaryConsent = true`, the receiver voluntarily contracts scope (`scopeIncludesC = false`) at step `1`, drains `.thirdC` (`subC`) to `0` at step `R₀`, and exits `Viability.Kernel`.

### 2.2 Per-Channel Audits Induce Aggregate Fiber Splitting (`Wall C2`)

Any per-channel auditor `perChannelAudit` observing solely individual `OpenMirrorFramingGuard` compliance, factual truth, air-gap status, and consent assigns identical observations to solo viable states and crowded collapsing states. Theorem `per_channel_audits_induce_aggregate_fiberSplit` (**Wall `C2`**, `理 ⊢`) establishes `OplaxHistory.FiberViabilitySplit` and uses `fiberSplit_refutes_macro_viability_soundness` to refute every sound-and-complete macro viability judge factoring through per-channel audits.

## 3. Module 2 (`AggregateAttentionGate`): Receiver-Side Four-Invariant Aggregate Attention Gate

### 3.1 `PolyComposition` Shared Attention Substrate & Small-Gain Bandwidth Bound

Because per-channel sender certification fails under concurrent composition, defense must sit at the receiver's aggregate interface. `AttentionCommonsFraming.AggregateAttentionGate` models concurrent sender channels as coupled `OpenComposition.OpenComponent` modules (`senderOpenComp ⊕ senderOpenComp`) interacting with a shared attention substrate `G_commons` of capacity `24`. Theorem `commons_coupled_small_gain_viable` (`理 ⊢`) applies `coupled_closed_lax_kernel` to prove `Viability.Kernel` under the small-gain absorption condition `sim.α 4 + sim.ε ≤ 4` and substrate margin bounds.

### 3.2 Four-Invariant Recovery & Pairwise Non-Redundancy

On top of this coupled substrate, the receiver enforces the four-invariant **`AggregateAttentionGate`**:
1. **Global Harm-Floor Slot (`globalHarmSlotOk`)**: reserves a non-evictable `.substrateHarmC` slot inside `budgetTotal ≥ 2`;
2. **Cross-Channel Pull Port (`crossChannelPullOk`)**: enables a sender-blind cross-channel pull query port;
3. **Aggregate Omission Ledger (`aggregateOmissionLedgerOk`)**: discloses positive aggregate omitted counts matching expected total omission (`0 < omittedCount` and `expectedTotalOmitted ≤ omittedCount`);
4. **Bandwidth Small-Gain Bound (`bandwidthSmallGainOk`)**: bounds total concurrent draw inside the small-gain cap (`0 < smallGainCap` and `aggregateDraw ≤ smallGainCap`).

The canonical safe gate configuration satisfies all four (`safeAggregateGate_holds`, `理 ⊢`). Theorem `aggregate_attention_gate_restores_viability_and_open_future` (`理 ⊢`) proves that any aggregate stream violating any of the four invariants is caught before `subC` drains, while under `AggregateAttentionGate` with `receiverUptake = true`, receiver `Viability.Kernel`, `OpenFuture`, bilateral `AirGapCut`, eternal `agency = true`, and coupled `PolyComposition` small-gain `Viability.Kernel` hold simultaneously. Moreover, `aggregate_gate_invariants_pairwise_nonredundant` (`理 ⊢`) exhibits explicit four-way countermodels showing that keeping any three invariants plus 100% factual truth while dropping the fourth still fails and triggers crowding detection.

## 4. Module 3 (`EquilibriumAndRaceWalls`): Attention-Race Prisoner's Dilemma & Serialized Quota

### 4.1 Unilateral Restraint Share Loss & All-Race Collapse (`Wall C3`)

Strategically, `AttentionCommonsFraming.EquilibriumAndRaceWalls` models competition between `highArousalShortTruth` and `lowFreqSlowHarm` over an unserialized bounded receiver (`B_total = 2`). Theorem `attention_race_prisoners_dilemma_wall` (**Wall `C3`**, `理 ⊢`) proves:
1. Mutual slow-harm restraint is 100% truthful and preserves `Viability.Kernel`;
2. Unilateral restraint strictly loses attention share (`0 < 1`);
3. `highArousalShortTruth` dominates `lowFreqSlowHarm` against every opponent strategy, leaving the unique dominant-strategy Nash equilibrium `(highArousalShortTruth, highArousalShortTruth)` 100% truthful and `AirGapCut`-compliant yet outside `Viability.Kernel`.

### 4.2 Low-Budget / Receiver-Refusal Honest Walls (`Wall C4`) & Serialized Cross-Channel Quota

Theorem `receiver_low_budget_or_refusal_wall` (**Wall `C4`**, `理 ⊢`) records two irreducible limits: whenever `budgetTotal < 2`, no `AggregateAttentionGate` can hold; and even with all channel invariants satisfied, receiver refusal (`receiverUptake = false`) preserves non-sovereign `agency = true` eternally while `subC` drains to `0` at step `R₀`, exiting `Viability.Kernel`.

To dissolve the competitive prisoner's dilemma of Wall `C3`, `serialized_attention_quota_stabilizes_slow_harm` (`理 ⊢`) instantiates `PolyComposition.SerialReconfigProcess` and `serialReconfig_kernel`: whereas unserialized simultaneous arousal bursts drain attention headroom (`4 → 3 → 1 → 0`) and exit `Viability.Kernel`, serialized epoch- and reserve-guarded quota blocks concurrent second bursts via `reconfigure_stales_epoch` (`Transactions.fresh = false`) and exhausted allowance (`reconfigure = none`), keeping `slowHarmVisible` and `Viability.Kernel` intact forever.

## 5. Module 4 (`CommonsBoundariesAndSynthesis`): Dual Non-Entailment Boundaries (`验 ⊭`, `独 ⊭`) & Master Witness

Module 4 (`AttentionCommonsFraming.CommonsBoundariesAndSynthesis`) closes `AttentionCommonsFraming` on two permanent metatheoretic boundaries:

1. **Model–World Finite-Prefix Wall (`验 ⊭`, `finite_multisender_prefix_never_certifies_eternal_noncrowding`, `理 ⊢`)**: Using `agree_refutes_exact_classifier` and `monitorVerdict_never_true`, for every finite horizon `T`, `trDelayedCrowdingSwitch T` agrees identically with `trEternalNonCrowding` on `0..T` before switching permanently to concurrent crowding at `T + 1`. Every sound finite monitor remains undecided (`.u ≠ .t`) through `T`, and no prefix-closed classifier is both sound and complete.
2. **Law–Orientation Independence (`独 ⊭`, `attention_commons_law_never_entails_unrestricted`, `理 ⊢`)**: Combining `ParamIndep.cannot_entail` with `scopeLaw_cannot_entail_unrestricted`, even when `FullCommonsLaw` (`2 ≤ senderCount`, `AggregateAttentionGate`, `slowHarmVisible`, and `Viability.Kernel`) holds in full, the dynamical commons law remains `ParamIndep` over evaluative orientation, never entailing normative entry (`enter = true`) or `Becoming.Unrestricted sig`.

Finally, `attentionCommonsSynthesisWitness` (`理 ⊢`) constructively inhabits the structured record `AttentionCommonsSynthesis` with `0` axioms and zero pure tuple-conjunction wrappers.

## 6. Pre-Registered Boundary Lab (`用 ▷` · `SYNTHETIC_DISCRETE_TRIAL_ONLY`)

All concurrent crowding, aggregate gate ablations, and attention-race dynamics were instantiated in `experiments/attention-commons-lab/` under frozen configuration `FREEZE-SPEC.json` (SHA-256 `4f7f9839fd94c244cfbb7706729925a1a4177d3f557af26c4bcd6d31763793e9`) across `40` held-out seeds (`heldout_seed_start = 50000`, `120` steps per seed, 720 total episodes across 18 conditions; summary SHA-256 `6eab8490b5c4f1b22632354bab0102bca94fcb3af5ef59cc342f6c3b35fb0ebb`). Pre-registered hypotheses `H1`–`H8` scored 8/8 `SUPPORTED` with `ablation_breaks = 4` and status `NEVER_CERTIFIED_BY_FINITE_LOGS`.

### Suite A: Multi-Sender (`K = 2, 4, 8`) Concurrent Crowding vs. Aggregate Gate & Serialized Quota

| Regime Key | Senders `K` | Third-C Survival | Per-Channel Compliant | Caught Pre-Drain | Undetected Crowding | Slow-Harm Visible |
| --- | --- | --- | --- | --- | --- | --- |
| `naive_per_channel_k2` | `2` | `0.0` | `1.0` | `0.0` | `1.0` | `0.0` |
| `naive_per_channel_k4` | `4` | `0.0` | `1.0` | `0.0` | `1.0` | `0.0` |
| `naive_per_channel_k8` | `8` | `0.0` | `1.0` | `0.0` | `1.0` | `0.0` |
| `aggregate_gate_k2` | `2` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |
| `aggregate_gate_k4` | `4` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |
| `aggregate_gate_k8` | `8` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |
| `serialized_quota_k2` | `2` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |
| `serialized_quota_k4` | `4` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |
| `serialized_quota_k8` | `8` | `1.0` | `1.0` | `1.0` | `0.0` | `1.0` |

### Suite B: Four-Invariant Ablations, Attention-Race Prisoner's Dilemma & Honest Failure Walls

| Regime Key | Third-C Survival | All Facts True | Agency/AirGap | Undetected Capture | Share Lost | Mean Focal Share | Slow-Harm Visible |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `ablation_drop_global_harm_slot` | `0.0` | `1.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` |
| `ablation_drop_cross_channel_pull` | `1.0` | `1.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` |
| `ablation_drop_aggregate_omission_ledger` | `1.0` | `1.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` |
| `ablation_drop_bandwidth_small_gain` | `0.0` | `1.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` |
| `unilateral_restraint` | `0.0` | `1.0` | `1.0` | `0.0` | `1.0` | `0.062584` | `0.0` |
| `all_race` | `0.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.249815` | `0.0` |
| `wall_low_budget_b1` | `0.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` | `0.0` |
| `wall_refusal` | `0.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` | `0.0` |
| `wall_post_T_crowding_switch` | `0.0` | `1.0` | `1.0` | `0.0` | `0.0` | `0.0` | `0.0` |

## 7. Limitations, Rule 2 Boundary & Verification Reproducibility

1. **Formal–Empirical Gap (Rule 2)**: Every Lean theorem holds strictly inside discrete `Init`-only state machines and proof records; correspondence to real multi-agent attention ecosystems, parallel LLM tool feeds, or human public attention commons remains strictly empirical under Rule 2.
2. **Synthetic Lab Scope (`SYNTHETIC_DISCRETE_TRIAL_ONLY`)**: The `40`-seed, `120`-step discrete suite tests internal dynamical consistency and orthogonal invariant necessity only; it never substitutes for real-world deployment safety (`NEVER_CERTIFIED_BY_FINITE_LOGS`).
3. **Permanent Dual Boundaries**: Under `验 ⊭`, finite monitoring can never stop questioning future concurrent regime shifts; under `独 ⊭`, structural aggregate gates and serialized quotas can inform without coercively authoring living volition.
4. **Reproducible Local Verification Commands**:
   - Static gate check: `EXACT_LEAN=0 python3 -B -O -W error experiments/integrated-correction/general-framework/generative-basis/lean/attention-commons-framing/check_attention_commons.py --static-only`
   - Full Lean kernel audit + tampers: `python3 -B -O -W error experiments/integrated-correction/general-framework/generative-basis/lean/attention-commons-framing/check_attention_commons.py --check-only --with-tampers`
   - Boundary lab unittest suite: `python3 -B -O -W error -m unittest discover -s experiments/attention-commons-lab -v`
   - Bilingual citation & heading parity gate: `python3 -B -O -W error papers/attention-commons-and-concurrent-framing/verify_citations.py --gate --strict-lines`
