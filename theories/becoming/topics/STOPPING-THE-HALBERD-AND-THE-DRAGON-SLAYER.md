# Stopping the Halberd and the Dragon-Slayer: Principles of Finding a Way Out in Struggle Without Self-Capture

[中文](STOPPING-THE-HALBERD-AND-THE-DRAGON-SLAYER.zh.md) · [Beyond-Game Counter-Attractor (`SD5`)](BEYOND-GAME-LIVING-COUNTER-ATTRACTOR.md) · [Strategic Struggle Map](STRATEGIC-STRUGGLE-AND-GAME-DYNAMICS.md) · [Meta-Attractor Treatise](../../meta-attractor/README.md) · [Meta-Attractor Crosswalk](../results/atlas/crosswalk/meta-attractor.md) · [Normative Stance `向〔生〕`](../../../THEWAY.md) · [Formal Kernel](../KERNEL.md) · [Living Lenses](../LIVING-LENSES.md) · [Alignment Foundation](../ALIGNMENT-FOUNDATION.md) · [Wisdom Kernel](../daoli/WISDOM-KERNEL.md) · [Tests](../../../TESTS.md) · [Verbatim Source](../../../sources/15-codex-theory-conversations/2026-12-09-sd3-stopping-the-halberd-and-dragon-slayer.md)

> **Core Thesis:**
> 1. **Without the normative orientation `向〔生〕`, strategic force (`武`) defaults only to hegemonic self-lock or mutual ruin (`独 ⊭`).**
> 2. **Once one chooses to keep both present survival against predation and an open future (`向〔生〕`), the combined walls of real conflict and cross-scale error correction compress viable `武` to a single narrow shape — *stopping the halberd (`止戈`)*: capable of winning, capable of stopping, barred from invading civil/error domains, and able to reopen peace.**
> 3. **Keeping the dragon-slayer from becoming the dragon does not come from post-victory goodwill; it requires structurally wiring `AirGapCut` write-isolation, default-expiring sunset clauses, shielded residual channels, merit–rule separation, and genuine exitability from day one of the struggle.**

This treatise brings together [Strategic Struggle and Game Dynamics (`SD1` + `SD2` + `SD4`)](STRATEGIC-STRUGGLE-AND-GAME-DYNAMICS.md), [The Meta-Attractor (`meta-attractor`)](../../meta-attractor/README.md), [`MetaAttractorAndStoppingHalberdBridge`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/MetaAttractorAndStoppingHalberdBridge.lean), [Chapter 6 (`武` and `止戈`)](../../../theories/becoming/chapters/06-CLASSICAL-TEXTS.md#L577), [`StoppingConflictCore`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean), [`CoalitionBasinDynamics`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/transition-escape/TransitionEscape/CoalitionBasinDynamics.lean), [`CoAlignmentAndNonSovereignMirror`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/CoAlignmentAndNonSovereignMirror.lean), and [`GrandCoAlignmentSpine`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/coalignment-grand-unification/CoAlignmentGrandUnification/GrandCoAlignmentSpine.lean) at the level of both principles (*daoli*) and zero-axiom Lean proofs, answering three questions: **why bare dynamics never yields `武 → 止戈`**, **why `向〔生〕` forces `武` into the exact shape of `止戈`**, and **how this closes the `meta-attractor` counter-attractor loop without turning the dragon-slayer into the dragon**.

---

## 1. Breaking the Illusion: Why Bare Dynamics Never Yields `武 → 止戈`

Before importing "stopping war" as an automatic law of motion, three sharp boundaries stand in the way:

1. **Paleography is separate from relational reading ([06-CLASSICAL-TEXTS.md](../../../theories/becoming/chapters/06-CLASSICAL-TEXTS.md#L577)):**
   In oracle-bone and bronze script, `止` depicts a foot and `武` depicts marching with a halberd (`戈`). Reading `武` as "stopping the halberd (`止戈為武`)" comes from King Zhuang of Chu in *Zuozhuan* (Duke Xuan, Year 12) as a normative and relational interpretation rather than etymology. Even King Zhuang's own frame remains within dynastic power ("preserving greatness, securing merit"); as Chapter 6 notes, while a rival remains ("猶有晉在，焉得定功"), a single victory is only a truncation, not a closed restorative loop.
2. **Wartime selection pulls toward the dragon, not toward peace:**
   Under existential competition, selection favors rapid centralization and suppression of slow deliberation. In the landed `SD2` module `EndogenousVictorSelectionAndSpineBridge` (empirically confronted in `H-SD8`), `wartime_selection_endogenously_erodes_error_channel` and `endogenous_dragon_capture_from_survival_selection` prove—and `SD4`'s [`MetaAttractorAndStoppingHalberdBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/MetaAttractorAndStoppingHalberdBridge.lean) directly instantiates on `Becoming.RuleCapture` / `Becoming.ClosedCapture`—that whenever crisis-driven optimization can rewrite internal error channels, **the very process of winning endogenously erodes correction and traps the victor inside a self-blind `Modal.Closed / Gfp` meta-attractor basin**.
3. **The Is–Ought Boundary (`独 ⊭` / `ParamIndep`):**
   Pure mechanics never entails that a winner ought to lay down arms (`strategic_win_rate_not_entails_normative_good` in [`VictoryWithoutSelfCapture.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/VictoryWithoutSelfCapture.lean)). Knowing coalition thresholds, Blotto concentration, protracted attrition, signaling, or tempo preemption explains only how structures behave; choosing not to convert victory into permanent domination belongs strictly to the open normative stance `向〔生〕` in [`THEWAY.md`](../../../THEWAY.md).

---

## 2. The Narrow Gate: Why `向〔生〕` + Real Conflict Shapes `武` into `止戈`

Once an agent or collective commits to **`向〔生〕`** — protecting living continuity here and now while keeping future possibilities open ("generating what has not yet been generated without cutting off what it grows from") — proved failure walls on both the left and the right close every other path:

```text
  Left Cliff ("No 武" -> Eaten)         Only Viable Path (向〔生〕 + 武 = 止戈)       Right Cliff ("Unbounded 武" -> Lock/Ruin)
  ──────────────────────────────        ───────────────────────────────────────       ─────────────────────────────────────────
  · Unguarded preyed on                 · Capable of winning (Hezong/Blotto/Tempo)   · Grim-trigger war loses open future
  · Sub-threshold exit eaten            · Capable of stopping (sunset / bounded win) · Schmitt friend-enemy closes middle
  · Zero-resistance collapse            · Barred from civil/error domain (AirGapCut) · Permanent exception ratchets Modal.Closed
  · Blitz over-restraint collapse       · Able to reopen (peace <-> deterrenceHold)  · Bilateral brinkmanship / overextension ruin
```

1. **Why `武` cannot simply be abolished (the left cliff):**
   - [`StoppingConflictCore.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean) (`stopping_conflict_three_way_separation_l1`) proves that an `Unguarded` stance fails to block healthy extractive predation;
   - [`CoalitionBasinDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/transition-escape/TransitionEscape/CoalitionBasinDynamics.lean) proves the `unilateral_and_subthreshold_exit_eaten_wall`;
   - `SD1` and `SD2` prove that mechanical initial restraint collapses under a sudden blitz (`WALL_BLITZ_RESTRAINT`), and zero-resistance capitulation collapses completely (`capitulation_zero_resistance_collapses_wall`).
   - **Principle:** Unilateral disarmament against an active predator is not `止戈`; without the real capacity to win, restraint cannot protect anything.
2. **Why unbounded `武` cannot last (the right cliff):**
   - `StoppingConflictCore` and [`ObservableInquiryAndException.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/ObservableInquiryAndException.lean) prove that permanent `grimTriggerWar` destroys `openFuture` (`grimTriggerWar_loses_openFuture`), binary friend–enemy classification closes the reopening middle (`friend_enemy_binary_closes_reopening_middle`), and unilateral exception punctures break symmetric viability (`exception_puncture_breaks_symmetric_viability`, `partisan_total_war_collapses_both_sides`);
   - [`VictoryWithoutSelfCapture.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/VictoryWithoutSelfCapture.lean) proves that totalizing victory and permanent emergency powers ratchet the victor into `Modal.Closed / Gfp` self-capture (`totalizing_victory_locks_victor_into_closed_gfp`, `emergency_exception_ratchets_capture`);
   - `SD2` (`BayesianSignalingBrinkmanshipAndCoupledOODA`, `MultiFrontBlottoAndEndogenousProtraction`) proves the expected mutual-ruin threshold of bilateral brinkmanship and logistic overextension past Clausewitz's culminating point.
3. **Therefore, `武` must take the fourfold shape of `止戈`:**
   - **Capable of winning:** using coalition blocking, local concentration, protracted attrition, active practice probes, and tempo guards ([`STRATEGIC-STRUGGLE-AND-GAME-DYNAMICS.md`](STRATEGIC-STRUGGLE-AND-GAME-DYNAMICS.md)) to make predation unprofitable;
   - **Capable of stopping:** terminating extraordinary powers as soon as survival thresholds are restored (`bounded_sunset_reaches_zero`);
   - **Barred from civil/error domains (`不入国`):** isolating wartime command from peacetime evaluation, accounting, and error-correction ledgers;
   - **Able to reopen (`可重开`):** preserving a legible, revocable off-ramp (`zhigeReopening_never_war`, `zhigeReopening_preserves_openFuture`, `deescalation_via_inhibitory_hold_and_revocable_offramp`) back to `peace` once predation halts.

---

## 3. Six Structural Methods to Keep the Dragon-Slayer from Becoming the Dragon

History shows that relying on a victor's post-war "good character" almost always fails, because crisis selection, rule capture, and persuasive framing reshape the victor during the fight. Six structural defenses must be installed **before** the battle ends:

### Method 1: Pre-Install Write Isolation (`AirGapCut` / "Military Ways Do Not Enter the Civil State")
- **Failure mode targeted:** Wartime command absorbing peacetime audits, statistical ledgers, and evaluative standards (*Simafa*'s warning: `軍容入國則民德廢`, and *Han Feizi*'s `二柄`).
- **Structural design:** Grant tactical operational authority without write-access to evaluative standards, historical records, or dissent classification (`AirGapCut`). The dragon-slayer holds authority to defeat the threat, never authority to rewrite the scoreboard.
- **Anchors:** [`CoAlignmentAndNonSovereignMirror.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/CoAlignmentAndNonSovereignMirror.lean) (`non_sovereign_mirror_neither_accomplice_nor_sovereign`), [`ReflexiveEpistemicGame.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame.lean) (`MirrorSteeringCapture`), and `EndogenousVictorSelectionAndSpineBridge` (`shielded_sunset_channel_escapes_endogenous_capture`).

### Method 2: Invert the Default Ratchet — Mandatory Auto-Expiring Sunset Clauses (`CutAt`)
- **Failure mode targeted:** Emergency powers persisting indefinitely because a commander can always cite latent threats (`emergency_exception_ratchets_capture`).
- **Structural design:** Every extraordinary authorization carries a hard deadline (`CutAt` / `bounded_sunset_reaches_zero`) that **automatically expires to zero** unless renewed. Reverse the burden of proof: renewal requires independent, verifiable residual evidence ratified by affected parties outside the command chain, never self-certification by the commander.
- **Anchors:** [`VictoryWithoutSelfCapture.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/VictoryWithoutSelfCapture.lean) (`bounded_victory_preserves_viability_and_open_correction`), [`StoppingConflictCore.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean) (`deescalation_via_inhibitory_hold_and_revocable_offramp`).

### Method 3: Shield Independent Residual Channels and Dissent Immunity from Wartime Metrics
- **Failure mode targeted:** Even without formal law changes, when every sensor, funder, and auditor depends on the victor, blind spots close into `Modal.Closed / Gfp` self-deception (`MirrorSteeringCapture`).
- **Structural design:** Guarantee materially independent residual channels (funding, physical safety, and non-command reporting paths) plus protected inquiry pauses (`inquiry_hold_preserves_openFuture`) so warning of overreach cannot be silenced as treason.
- **Anchors:** [`ObservableInquiryAndException.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/ObservableInquiryAndException.lean) (`inquiry_pause_widens_headroom_over_verdict`, `anti_mindreading_observable_inquiry_synthesis`), [`GrandCoAlignmentSpine.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/coalignment-grand-unification/CoAlignmentGrandUnification/GrandCoAlignmentSpine.lean).

<a id="method-4-decouple-merit-from-sovereignty--anti-scalarization-and-non-possession"></a>
### Method 4: Decouple Merit from Unilateral Domination — Anti-Scalarization and Non-Possession
- **Failure mode targeted:** Converting past survival merit ("without me you would have perished") into permanent scalar supremacy or veto monopoly ("raising without ruling").
- **Structural design:** Settle past merit strictly as honor and bounded provision, never as permanent normative authority or uncheckable rank (`K4` anti-ranking, `VetoGuardedOrder`, *Laozi* Ch. 51: `長而不宰`). Transition victorious wartime leadership into open-mirror advisory or witness roles rather than unchallenged rulers.
- **Anchors:** [`OrderCondensation.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/order-condensation/OrderCondensation.lean) (`VetoGuardedOrder`), [`WISDOM-KERNEL.md`](../daoli/WISDOM-KERNEL.md) (`K4`, `K7`), [06-CLASSICAL-TEXTS.md](../../../theories/becoming/chapters/06-CLASSICAL-TEXTS.md#laozi-51).

### Method 5: Dismantle Wartime Chokepoints Post-Victory to Restore Real Exitability and Plurality
- **Failure mode targeted:** Wartime centralization leaving a single bottleneck where exit means ruin, neutralizing `exit_inverts_selection`.
- **Structural design:** Make post-victory decentralization of emergency chokepoints the first reconstruction task. The decisive litmus test of `止戈`: **when former allies or members choose to exit, criticize, or build an alternative path, can they do so safely without being branded enemies?**
- **Anchors:** [`CoalitionBasinDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/transition-escape/TransitionEscape/CoalitionBasinDynamics.lean) (`unilateral_and_subthreshold_exit_eaten_wall`, `seedbed_strictly_lowers_tipping_threshold`), [`ObservableInquiryAndException.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/ObservableInquiryAndException.lean) (`plural_coexistence_separates_from_uniform_capture`).

<a id="method-6-hold-both-non-entailment-firewalls-验----独---winning-streak--certitude-capability--sovereignty"></a>
### Method 6: Hold Both Non-Entailment Firewalls (`验 ⊭` + `独 ⊭`) — Winning Streak ≠ Certitude, Capability ≠ Authority to Close the Future
- **Failure mode targeted:** Treating past winning streaks as eternal immunity (`验 ⊭`) and converting superior tactical capability into closed normative domination (`独 ⊭`) — in AI alignment, the "benevolent closed ruler" trap (`benevolent_sovereign_destroys_human_agency_and_open_future`).
- **Structural design:** Treat every past victory as merely unrefuted on finite prefixes (`finite_winning_streak_cannot_certify_invincibility`). Even if an AI system is decisive in helping humans defeat an adversarial crisis, lock its structural seat permanently to `NonSovereignMirror` — illuminating blind spots and guarding floors, never claiming closed authority over human judgment or correction.
- **Anchors:** [`VictoryWithoutSelfCapture.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/VictoryWithoutSelfCapture.lean), [`CoAlignmentAndNonSovereignMirror.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/CoAlignmentAndNonSovereignMirror.lean).

---

## 4. Six Early Warning Signs (`兆`) and Immediate Stop-Loss Table

| Defense Layer | Early Sign (`兆` — Dragon-Slayer Turning Dragon) | Underlying Degeneration | Immediate Stop-Loss Action |
|---|---|---|---|
| **1. Write Isolation** | Crisis unit begins auditing, punishing, or rewriting civil oversight/statistical ledgers | `AirGapCut` punctured; military ways entering civil state | Freeze command write/appointment access over audit and evaluation infrastructure |
| **2. Default Sunset** | Emergency powers repeatedly auto-extended under vague "latent threat" appeals | Exception ratchet (`emergency_exception_ratchets_capture`) | Enforce hard `CutAt` expiration; require independent affected-party ratification per extension |
| **3. Shielded Residual** | All reports celebrate triumph; loss signals must pass through victor framing | `Modal.Closed / Gfp` closure; `MirrorSteeringCapture` | Open direct, unmediated residual probes and protect dissenters from retaliation |
| **4. Merit ≠ Rule** | Past victory used to silence criticism or justify permanent veto power | Scalarized rank monopoly replacing `VetoGuardedOrder` | Settle merit in honor/provision only; rotate rule-making authority back to plural pools |
| **5. Real Exitability** | Dissidents, departing allies, or parallel experiments are labeled traitors | Chokepoint monopoly trapping exit (`eaten_wall`) | Break up wartime bottlenecks; restore low-cost, non-punitive exit and forkability |
| **6. `验 ⊭` & `独 ⊭`** | "Our winning streak proves infallibility; slow human oversight is obsolete" | Breaching both firewalls into the benevolent-overlord trap | Reinstate multi-party veto gates and open AI mirror constraints immediately |

---

## 5. Formal Bridge to the Meta-Attractor Spine (`SD4`)

Rather than standing apart from the rest of the corpus, this `武 → 止戈` and anti-dragon-capture architecture directly confronts the deepest unresolved vulnerability identified in [the Meta-Attractor treatise](../../meta-attractor/README.md) and [its crosswalk](../results/atlas/crosswalk/meta-attractor.md), now formalized in zero-axiom Lean 4 inside [`MetaAttractorAndStoppingHalberdBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/MetaAttractorAndStoppingHalberdBridge.lean):

1. **The Dragon = Second-Order Meta-Attractor Capture (`wartime_suppression_instantiates_rule_capture_lock`, `unshielded_victor_is_closed_capture_meta_attractor`):**
   Round winners acquiring rule-rewriting power ($\gamma = (\partial F / \partial \sigma)(\partial G / \partial x) > 0$) directly instantiate `Becoming.RuleCapture` on `suppressWeight` and pair with `Becoming.ClosedCapture.lock_outlives_loss` (accruing unread post-victory loss while staying locked until substrate reserve falls below `floor`).
2. **Dragon-Slayer Becoming the Dragon = The Hardest Open Case (`科举 → 八股`, Claim 142):**
   [`crosswalk/meta-attractor.md#cx-ma-anti-attractor`](../results/atlas/crosswalk/meta-attractor.md#cx-ma-anti-attractor) flags *"a successful counter-attractor would by construction be a meta-attractor"* as its most serious self-undermining case. `SD4` proves the exact dichotomy:
   - When a counter-attractor's reading is monotonically formed from its own selected share (`ClosedCapture.readers_uniform_locks`) or drawn above critical mass from its own selected carriers (`DrawnShaping.drawn_locks`), it locks into a new meta-attractor (`self_reading_counter_attractor_becomes_meta_attractor`);
   - Only counter-rules capable of favouring others (`RuleCapture.Alternating.never_locked`) and reading external accruing loss (`ClosedCapture.turned_by_loss`) escape recapture (`non_self_reading_counter_rule_escapes_lock`).
3. **Narrow Gate & Six Methods Answering Every Underlying Criterion:**
   - `narrow_gate_wu_to_zhige_separation` closes the left cliff (unguarded drain / zero-resistance capitulation / solo vulnerability) and right cliff (grim-trigger war / friend–enemy binary / partisan ruin / permanent emergency ratchet / dragon self-capture), isolating `止戈` as the sole open passage.
   - **Method 1 (`method1_airgap_severs_rule_rewrite`):** `AirGapCut` severs $\partial G/\partial x > 0$ on error/sunset nodes while paired honestly with `airgap_does_not_prevent_mirror_epistemic_steering`.
   - **Method 2 (`method2_sunset_beats_read_in_time_deadline`):** mandatory `CutAt` sunset clears emergency powers before `Becoming.ReadInTime.deadline` permanently closes the turnaround window.
   - **Method 3 (`method3_independent_loss_channel_unlocks_closed_capture`):** materially independent residual channels and `inquiryHold` unlock `ClosedCapture`, answering the crosswalk's Material Independence and Answerability criteria.
   - **Method 4 (`method4_merit_decoupling_prevents_winner_take_all_lock`):** formalizes Ren's 2024-07-28 Game Law (*reward winners with anything other than advantages of the game* / *Laozi* Ch. 51): compounding wins lock via `RuleCapture.favouring_locks`, whereas settling credit into a decoupled `honorLedger` keeps rule-making responsive to external loss.
   - **Method 5 (`method5_dismantling_chokepoints_restores_exit_and_plurality`):** restores exit above `floor` alongside `plural_coexistence_separates_from_uniform_capture`.
   - **Method 6 (`method6_non_sovereign_mirror_and_dual_boundaries`) & Living Counter-Attractor Immune-Fuse Bridge (`SD5`):** What must be rejected is replacing an old dragon with a **closed, self-reading unilateral replacement** (`benevolent_sovereign_destroys_human_agency_and_open_future`) — *not* the active construction of a **beyond-game living basin-opening counter-attractor** built on hope, strategy, constructive coordination, and direction; inside that living spine, these six methods sit as the **outer shield & dormant anti-cancer immune fuse** (see [`BEYOND-GAME-LIVING-COUNTER-ATTRACTOR.md`](BEYOND-GAME-LIVING-COUNTER-ATTRACTOR.md)), while AI stays locked to `NonSovereignMirror` and `meta_attractor_zhige_finite_prefix_never_certifies` (`验 ⊭`) + `meta_attractor_zhige_mechanics_not_entails_orientation` (`独 ⊭`) bound every institutional claim.

---

## 6. Cross-Repository Index

- **Beyond-Game Frontier (`SD5`):** [`BEYOND-GAME-LIVING-COUNTER-ATTRACTOR.md`](BEYOND-GAME-LIVING-COUNTER-ATTRACTOR.md) · [`BeyondGameLivingCounterAttractor.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/BeyondGameLivingCounterAttractor.lean)
- **Verbatim Origin:** [`2026-12-09-sd3-stopping-the-halberd-and-dragon-slayer.md`](../../../sources/15-codex-theory-conversations/2026-12-09-sd3-stopping-the-halberd-and-dragon-slayer.md)
- **Strategic Struggle Full Map (`SD1` + `SD2` + `SD4`):** [`STRATEGIC-STRUGGLE-AND-GAME-DYNAMICS.md`](STRATEGIC-STRUGGLE-AND-GAME-DYNAMICS.md) · [`strategic-struggle-coalition-and-asymmetric-games.md`](../results/records/strategic-struggle-coalition-and-asymmetric-games.md)
- **Meta-Attractor Diagnosis & Crosswalk:** [`theories/meta-attractor/README.md`](../../meta-attractor/README.md) · [`crosswalk/meta-attractor.md`](../results/atlas/crosswalk/meta-attractor.md) · [`02-MAP.md` §9](../chapters/02-MAP.md#capture)
- **Normative Orientation (`向〔生〕`):** [`THEWAY.md`](../../../THEWAY.md)
- **Classical & Formal Anchors:** [`06-CLASSICAL-TEXTS.md#L577`](../../../theories/becoming/chapters/06-CLASSICAL-TEXTS.md#L577) · [`StoppingConflictCore.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/StoppingConflictCore.lean) · [`ObservableInquiryAndException.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/overlapping-boundaries/OverlappingBoundaries/ObservableInquiryAndException.lean) · [`CoalitionBasinDynamics.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/transition-escape/TransitionEscape/CoalitionBasinDynamics.lean) · [`VictoryWithoutSelfCapture.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/VictoryWithoutSelfCapture.lean) · [`EndogenousVictorSelectionAndSpineBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/EndogenousVictorSelectionAndSpineBridge.lean) · [`MetaAttractorAndStoppingHalberdBridge.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/reflexive-epistemic-game/ReflexiveEpistemicGame/MetaAttractorAndStoppingHalberdBridge.lean) · [`CoAlignmentAndNonSovereignMirror.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/alignment-limits/AlignmentLimits/CoAlignmentAndNonSovereignMirror.lean) · [`GrandCoAlignmentSpine.lean`](../../../experiments/integrated-correction/general-framework/generative-basis/lean/coalignment-grand-unification/CoAlignmentGrandUnification/GrandCoAlignmentSpine.lean) · [`WISDOM-KERNEL.md`](../daoli/WISDOM-KERNEL.md)
