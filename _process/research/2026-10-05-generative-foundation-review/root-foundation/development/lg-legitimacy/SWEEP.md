# LG stage 1: the sweep

29 November 2026, at Ren's word "start the LG sweep". Three read-only Opus scouts each took one relation of the [plan](PLAN.md). The coordinating session then checked their main claims against the Lean source and the proof-uses print. Nothing was built. Lean paths are relative to `experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming/` unless named otherwise. A claim marked *(prose)* was read in a docstring or chapter, not in a proof.

## What the sweep found, in one paragraph

All three relations stand on one law that already exists: the closure law of Core Kernel I (`Kernel/Modal.lean`). A predicate closed under a relation `R` cannot entail a target that `R` carries to a counter-instance (`Closed.cannot_entail`, line 228). A certificate that reads only what `Agree` keeps can be sound and complete for `T` exactly when `T` is `Agree`-closed (`factorizing_cert_iff_closed`, line 114; `agree_refutes_closed_cert`, line 125).

- **Relation 1, coupling to what a standard is for,** is this law read with `Agree` as "alike through the couplings S reads". It is proved again on the World, separately, without calling the kernel.
- **Relation 3, no self-authorization, is not general as hoped.** A small counterexample refutes it. What holds is a reduction: a standard's endorsement of the formation that produced it can authorize that formation only where the endorsement stands for the target in the sense of relation 1. Relation 3 is relation 1 applied to a standard's own formation.
- **Relation 2, re-readable by those acted on,** is proved in three separate pieces: reading, changing, and in time. It is also the repair for where relation 1 fails.

Each relation is necessary, and existing witnesses show none is sufficient. Even together they do not make a standard legitimate. That fits Ren's point that legitimacy is with respect to something too. What the map can prove is a family of conditions a legitimate standard cannot lack, each with its failure witnessed, not one definition of legitimacy.

## Relation 1: coupling to what it is for

**Already proved (checked):**
- **Kernel I, any type, 0 axioms:**
  - `Kernel.Modal.factorizing_cert_iff_closed` (`Kernel/Modal.lean:114`): the iff above.
  - `agree_refutes_closed_cert` (`:125`): sound fails at `u₁`; complete passes `u₂`; never both.
  - `widening_refines_separates` (`:154`): a finer reading heals the split.
- **World:**
  - `Web.readOffCouplings_alike_iff` (`BeyondCoupling.lean:200`).
  - `not_tracks_of_alike` (`BeyondCoupling.lean:236`). Its proof term uses nothing (`proof-uses`, `"uses": []`), so it re-proves the kernel law instead of calling it.
  - `act_courses_unselected_throughout` (`:256`).
  - The instance `Clearing.counting_dweller_unselected` (`:479`).
- **Not found in what was read:** a named notion "S stands for T" or "legitimate for" (searched `StandsFor`, `ProxyFor`, `LegitimateFor`). Also not found: any World theorem whose proof term uses `Closed.cannot_entail` or `agree_refutes_closed_cert`. The one module outside Kernel using the latter is the forwarder `Becoming.agree_refutes_factorizing_cert`.

**Necessary, not sufficient (existing witnesses):**
- **Direction:** `Clearing.read_not_direction` (`BeyondCoupling.lean:521`). A standard read off the dweller's own continuation holds in the cleared world. Coupling sets how far a standard reaches, not which way it selects.
- **Selected against:** `Diversion.counting_selected_against` (`:574`).
- **Too late:** `Web.too_late_of_own` (`ReadOffInTime.lean:540`). Read off the continuations of what is lost, the loss is read only past its point of no return.
- **Under intervention:** `CausalGoodhartWitness` in `CausalAbstraction.lean` *(lines from the scout, statements not re-read)*. The proxy commutes passively and the reserve collapses under a boost.

**Composition.** Reading through couplings is kept by pooling, by Boolean combination and by finer readings. It is lost:
- at a coarser step (`SampledSelection.within_fine_beyond_coarse`, `:395`; `coarse_blind`, `:417`);
- by lumping under intervention;
- across queries, per query (`per_query_not_implies_joint_marginal`, Mathlib periphery, *(scout, not re-read)*).

## Relation 2: re-readable by those it acts on

**Already proved, in three separate pieces (checked):**
- **Change passes the gate, any process:**
  - `Gated.change_passes_gate` (`Gated.lean:64`) and `change_located` (`:78`). Where ungated moves keep a quantity, every change of it passes a gated step, and the change sits at one.
  - Who holds the gate is explicit only in the finite `RuleHandoff` protocol. There the rule changes only by adoption under a ballot of the present roster *(statements from the scout)*.
- **In time, on the Web:** `readableInTime_iff` (`DeadlineCore.lean:203`; the scout placed it in `ReadOffInTime`). Two courses are readable in time exactly when their first step apart comes before the losing course's point of no return. Two sharpenings:
  - `TurningInTime.turns_in_time_iff` *(scout)*.
  - `Countdown.Reserved` / `Countdown.exits`, a reserved exit *(scout)*.
- **Reading:** only in witnesses:
  - `HandoffOptionEntry`'s post-proposal gate, where a holder reads each proposal *(scout)*;
  - `AffectedPartyVerification`'s reporter, which beats a capture race *(scout)*.
- **Not found in what was read:** a theorem joining reading, changing and timing with "those the standard acts on" as a parameter.

**The obstruction is already proved:**
- `RuleCapture.turn_locked` (`RuleCapture.lean:174`): where the rule is read off the share it selects and the favoured rule raises that share, the lock is closed under the step. So a revision read off the selected share never leaves the lock.
- `too_late_of_own` (above): being re-readable by those affected only through their own loss is never in time.

**Not sufficient:** `Handoff.revised_rules_can_fail_forever` (`Handoff.lean:263`) with `revision_resets_remaining` (`:273`). Every revision is enabled and each rule makes local progress, yet no outcome ever forms. Revising in time without end is itself the drain. A second counterexample is suggested, not built: a two-thirds majority of the present roster revising in time toward a rule that draws on the absent.

**Composition fails under handoff:**
- Participation only narrows: `RuleHandoff.handoff_does_not_invent_participation`, `:251`.
- After a handoff, integration can stay enabled while revision does not: `enabling_one_operation_need_not_enable_revision`, `:341`.
- So keeping relation 2 needs the premise that the gate-holders do not shrink below those acted on. Not found as a theorem.

## Relation 3: no self-authorization

**Not found in what was read:** any theorem on a standard endorsing or authorizing its own formation (searched endorse, authoriz, certif, self-referen, Löb). `RuleHandoff.authorized_revision_is_actual` takes authorization as a flag.

**What "reflective capture" proves** (`constructive-synthesis/ConstructiveSynthesis/ReflectiveCaptureAndOpenFuture.lean`, *(scout)*): an observation map rewritten only through itself keeps erased what it erases (`self_blinding_coarsening_irreversible`, `:331`). A Lawvere blind spot follows under a supplied `Admissible` premise. None of these mentions endorsement. The name says more than the content.

**The two horns already exist in pieces:**
- **Triviality:** `ParamIndep.entails_iff_universal` (`Kernel/Modal.lean:294`). A parameter-independent law that holds somewhere entails a target exactly when the target holds at every parameter. A finite witness: `AlignmentSpine.SharpnessSuite.SelfModifyingValidatorCapture`, a self-installed vacuous certificate while the level drains 5 → 0 *(scout)*.
- **Capture:**
  - `ClosedCapture.unread_course` (`ClosedCapture.lean:187`) and `courses_alike_iff_unread` (`:203`): courses alike in share and rule stay alike whatever lies beyond, exactly when nothing beyond is read.
  - `lock_outlives_loss` (`:308`): the lock holds while an unread loss grows.

**Counterexample to the general obstruction (scout's, checked by hand):** `X = Bool × Bool` (drained, standard), with `eval s y := (y.1 = false)` for every `s`. Self-endorsement is exactly "not drained". It does not endorse every formation, and nothing it cannot tell apart reaches a drained point. So a standard can authorize its own formation non-trivially. What fails is only a standard formed from what does not couple into its target. APS coinduction is a second sound case: `W ⊆ F W` certifies itself because `F` does not depend on `W` (`APSSelfGeneration.lean`, Mathlib, *(scout)*).

**So relation 3 is relation 1 at the standard's own formation.** The plan's hope of a diagonal obstruction does not survive. The diagonal (`Kernel.Diagonal.gap_unsaid`) gives a blind-spot law, not a non-authorization law, and should not lead.

## J4, exactly

- **In Lean:** J3/J4 are a frontier and what it requires (`Frontier.lean`: `Frontier`, `Required`, `required_of_bettered`; also `Direction.kept_required`, `Handover.expansion_excluded`, *(scout)*). The comparison `better` is a parameter.
- **"Legitimate" appears only in prose:** 07 §5's "a legitimate shared procedure decides" where no answer is unique.
- **What this row can discharge:** not the procedure, but one hidden part of it. This is a candidate, not found in the Lean: where `eligible` and `better` both respect `Agree`, and the target splits an `Agree` pair with a frontier member on its side, the frontier does not require the target. A comparison that reads only through `Agree` cannot require what `Agree` blurs. It would join `required_of_bettered`.

## Proposed stage 2: the statements to write first

Each item generalizes below the existing law rather than landing beside it (board rule 9). Each must use the law it claims to join, checked by the lister before it is called a join.

1. **`Kernel.Modal.StandsFor Agree S T`** (a definition, `Closed Agree S ∧ ∀ u, S u ↔ T u`), and its World case **`Web.standsFor_iff`** proved from `factorizing_cert_iff_closed`, with `Agree` as alike through every member's couplings. Re-derive `not_tracks_of_alike` from `agree_refutes_closed_cert`, so the World law becomes a case of Kernel I. *Advances:* a join between Kernel I and the selection modules, which do not call it now.
2. **`selfEndorsement_cannot_authorize`**, a corollary of `Closed.cannot_entail` with `R` as what the shaping of the standard cannot tell apart. Two instances do the work:
   - triviality, through `ParamIndep.entails_iff_universal`;
   - capture, with closedness discharged by `ClosedCapture.unread_course`.
   Add the positive iff: self-endorsement authorizes exactly when it stands for the target (item 1). Keep the `Bool × Bool` counterexample in Lean. *Advances:* turns D65 from a reading into a law with its exact scope, and says where the reading was too strong.
3. **`ReRevisable`**, joining `Gated.change_located` (the gate held by those acted on) with `readableInTime_iff` (the change before the point of no return). Its obstruction is a case of `RuleCapture.turn_locked`, its insufficiency is the existing `revised_rules_can_fail_forever`, and its handoff premise follows `RuleHandoff`. *Advances:* the first statement of re-readability with "those acted on" as a parameter.
4. **The J4 lemma** above, joined to `required_of_bettered`.
5. **Composition tests** (plan item 4) from witnesses already in Lean: a coarser step (`SampledSelection`), handoff (`RuleHandoff`), lumping (`CausalGoodhartWitness`). Each should be stated as where relations 1 and 2 are lost.

**What would count against stage 2:**
- Item 1 cannot be made the parent of `not_tracks_of_alike` without a premise the World law does not need.
- Item 2's capture instance needs a premise beyond `Unread`.
- Item 3 cannot be stated over `Gated`'s `Process` without fixing a model.

Before any of it is proved, two readers attack the statements, as the plan says.

## Not covered by the sweep

- `Requirement.Handover` was not found by the relation-2 scout because of a failed search, so it is unchecked, not absent.
- The `CausalAbstraction`, `HandoffOptionEntry`, `AffectedPartyVerification` and Mathlib-periphery statements were taken from the scouts, not re-read.
- No Lean was run.
