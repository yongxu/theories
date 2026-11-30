I proved candidate C1 (an answered breach never ends) as written, with its premises loosened in three places (section 6). The last build was clean: `unclean` empty, `with_axioms` `{}`.

I could not write `tmp/frontier-wave1-1201/FW3/REPORT.md`, because the tool refused to let me create report files. The full report is below, so the coordinator can file it.

# Row FW3: a breach ends only through a withholding left unanswered (implementer's report, 1 December 2026)

**Module:** `/Users/ren/theories/tmp/frontier-wave1-1201/FW3/Becoming/AnsweredBreach.lean`. It imports `Becoming.WindowedWaiting` and `Becoming.PairForgiveness`. It answers candidate C1 of `tmp/frontier-2026-12-01/w-repair.md` §3.

## 1. Theorems proved

Everything is stated on any course `g : F → Nat → Prop` of all-or-nothing giving, where `g x t` means x gives at step t. No law, memory or error model is named.
- `AnswersWithin d g x y`: after every step t at which y withholds, x withholds at some step in (t, t + d].
- `AnswersEventually g x y`: the same, with no bound on the delay.

**Core, on an event `W : Nat → Prop` over the steps**
- `every_window`: if every occurrence of W is followed by another within d steps (`RecursWithin d W`), one occurrence at t₀ puts an occurrence in every window (n, n + d] with t₀ ≤ n. There is no premise on d.
- `never_settles`: if every occurrence is followed by another at some later step, with no bound (`RecursEventually W`), there is no step from which W never occurs again.
- `next_of_one` and `every_step_of_one`: at d = 1, the event holds at every step from t₀ on.
- `last_occurrence`: if W is decidable, occurs at some t₀ < N, and never occurs from N on, it has a last occurrence with none after it. The proof is a bounded search down from N.

**The pair (C1)**
- `pair_every_window` (headline): suppose a and b each answer the other within d, and one of them withholds at t₀. Then every window (n, n + d] with t₀ ≤ n holds a step at which a or b withholds.
- `pair_never_returns`: under the same premises, the pair never gives together at every step from any step on.
- `pair_never_returns_of_eventually`: the same conclusion needs only answering eventually on both sides, with no bound d.
- `bool_pair`: C1 in the row's own form. Courses are `g : F → Nat → Bool`, withholding is `g x t = false`, and the premises are the row's `AnswersWithin`. It concludes both the windows and the non-return.
- `return_leaves_unanswered`: the contrapositive, in positive form, for decided giving. If the pair withholds at t₀ and gives together at every step from N on, there is a step t at which a or b withholds, after which both give at every step. That last withholding is never answered at all.
- `return_breaks_answering`: if the pair returns to giving after a breach, the two cannot each have answered the other, even eventually. No decidability is needed.

**A closed family (the loop form in the reader's wording)**
- `family_every_window` and `family_never_returns`: suppose every withholding by a member of a family S is answered within d by some member of S. Then one withholding by a member puts a withholding by a member in every window of d steps after it, and the members never all give from any step on.

**Chains and loops of waits** (`up b a` means a waits on b, as in `Becoming.Withholding`)
- `carried_along`: if every formation answers within d each formation it waits on (`AnswersAlong d g up`), a withholding of b at step t makes the end c of a chain `Chain up p b c` withhold at some step in [t + p, t + d·p].
- `loop_every_window`: around a loop of p ≥ 1 waits from b back to b, b itself withholds in every window (n, n + d·p] after its withholding, and it never gives for good.
- `carried_exactly` and `returns_every_turn`: at d = 1, the chain's end withholds exactly at step t + p, and around a loop b withholds at every step t + k·p.

**Cases of landed laws (more in section 3)**
- `answers_along`, `withholding_returns_of_answered`, `pair_answers`, `never_together_of_answered`.
- `strict_first`, `strict_second` and `strict_answers` show that a run of `PairForgiveness.step` with no pardon answers within 1, whatever the errors.
- `strict_never_together`: for such a run with any course of errors e, if the pair is not in mutual giving (`x t₀ ≠ CC`) at t₀, it is not at any step t₀ + k.

## 2. What did not go through

Nothing in C1 failed: the candidate is true as written. Three pieces were not reached:
- **That the bound d is needed for the windows.** A witness is not in Lean, only argued. With withholdings only at powers of two, each is answered eventually, but the window (2^k, 2^k + d] with 2^k > d holds none. I skipped it to avoid power-of-two arithmetic without `omega`.
- **That windows of length d − 1 can be empty.** No witness was built.
- **The weighted `PairForgiveness.strict_joint` and `zero_pardon_trap`** were not reproved as cases (see section 6, item 5).

## 3. Landed laws it makes cases of, or uses

- **`Withholding.withholding_returns`** is the d = 1 case of `carried_along` on a loop under `answers up`. `withholding_returns_of_answered` reproves its exact statement through `answers_along` and `returns_every_turn`. It uses `Chain`, `answers` and `Law.run`.
- **`WindowedWaiting.Pair.never_together`** is the d = 1 case of the pair law. `never_together_of_answered` reproves its exact statement through `pair_answers`, `pair_recurs` and `every_step_of_one`, from `Pair.oneWithheld`.
- **`PairForgiveness.strict_step`** covers one strict step. `strict_never_together` extends it to whole runs under any course of errors.
- **`agreement_restores_at_two`** is consistent with `return_leaves_unanswered`. This is noted, not proved as an instance.

## 4. Walls proved

- **One-sided answering is not enough** (`OneSided`). In this witness the first formation withholds only at step 1, and the second only at step 0.
  - `OneSided.first_answers`: the first answers the second within one step.
  - `OneSided.returns`: the pair gives together at every step from step 2 on.
  - `OneSided.second_never_answers`: so the second does not answer the first, even eventually. Both directions of answering are needed.

## 5. Build

The last `scratch_build` printed `"unclean": []` and `"Becoming.AnsweredBreach": {"theorems": 36, "declarations": 46, "with_axioms": {}}`.

I used 5 of the 60 Lean runs:
- the first run failed on 3 errors, all fixed;
- one run only reused the cache;
- the last ran after a docstring edit.

There is no `omega`, `Classical`, `sorry` or `native_decide`. `decide` appears only on the closed goals `¬ 2 ≤ 0` and `¬ 2 ≤ 1` in the wall.

## 6. Sentences the Lean shows wrong or overstated

1. **The premise "1 ≤ d" in w-repair C1 is not needed.** At d = 0 the answering premise contradicts any withholding, so `every_window` has no premise on d.
2. **"Some withholding was left unanswered for d steps" understates the result.** It appears in both the reader's report and the row. On decided courses, the last withholding before a return is never answered at all (`return_leaves_unanswered`). Without decidability, neither formation answers even eventually (`return_breaks_answering`).
3. **The bound d is not needed for "never returns for good".** Answering eventually, with no bound, already prevents a return (`pair_never_returns_of_eventually`). The bound only guarantees a withholding in every window of d steps. "Time heals" therefore stays contrary even when answers are delayed without bound.
4. **"`never_together` through `Pair.exactly_one`" (w-repair §3) is not how the case goes.** It goes through `every_step_of_one`. `exactly_one` does not follow from C1; it is particular to the `answers` law.
5. **"`strict_joint` and `zero_pardon_trap` are cases" (row FW3) is overstated.**
   - What C1 gives in that model is `strict_never_together`: never mutual giving again.
   - `zero_pardon_trap` says more, that mutual withholding persists, which C1 does not give.
   - The `else 0` branch of `strict_joint` is plausibly the weighted reading of `strict_never_together`, but that join through the weights was not done.
6. **The loop form ("every window of d steps") holds** (`family_every_window`). The per-formation form is stronger: each formation on the loop withholds in every window of d·p steps (`loop_every_window`). At d = 1 that form is exactly `withholding_returns`.

## Amounts (remark only, not in Lean)

Suppose an answer withholds λ times the injury received:
- **λ < 1:** the echo is damped, and each round is a partial pardon. In counting form, with a pardon of k units per round, an injury of w units is answered for about ⌈w/k⌉ rounds and then ends.
- **λ = 1 (an eye for an eye):** the echo never ends. This is the all-or-nothing case above.
- **λ > 1:** the echo escalates.

So with amounts, "pardon is necessary" becomes "some damping is necessary". It need not be a whole withholding left unanswered. This is argued only, and is a separate candidate.

## Recognition

That an actual pair meets the premises is a recognition, not a theorem (rule 2). The premises are that giving is all-or-nothing and every withholding is answered. Against the law would count a pair that returns to giving while every withholding is answered. By the theorems, that would show either that some answer was never given, or that giving was not all-or-nothing.