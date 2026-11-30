**Row FW2: verdicts heard in turn leave the majority a floor of error**

Candidate 1 goes through as written. Parts (a) to (e) are all proved, and so is the optional conjecture that hearing verdicts in turn is never better than counting readings. The module builds clean (`"unclean": []`, `"with_axioms": {}`) in 17 of the 60 Lean runs. One thing the brief asked for is missing: the tool refused to let me write `REPORT.md` because subagents must return reports as text. I did not get around the refusal. The report below is meant to be its content; it can be saved there as it stands.

Module: `/Users/ren/theories/tmp/frontier-wave1-1201/FW2/Becoming/CascadeError.lean` (`Becoming.CascadeError`), 918 lines. It is a new core leaf importing `Becoming.JudgingTogether` and `Becoming.ReachedCascade`, and no instances or applications module. It holds 53 theorems and 75 declarations, all with an empty axiom report.

**Setting.** Members act in turn on one binary question. Readings and acts are error bits (`true` means wrong). A wrong reading weighs `q`, a right one `p`, and readings are independent. The carrier is `Typicality.courses` with `weight q p`, the same one `JudgingTogether.jury_share` uses.

The rule is `hear`: if one side leads the earlier acts by two or more, the member acts with that side; otherwise it acts on its own reading. So ties go to the member's own reading. The acts are defined twice:
- `actsOf`, the acts of one course;
- `hearing r : Turns W Bool Bool`, the same rule as a `Becoming.Turns`.

`actsOf_turns` proves the two agree.

## 1. Theorems proved (all clean)

**(a) A cascade that starts at a member depending on the world**
- `hearing_reads_own`: for every `k`, `¬ (hearing r).ReadsOnlyActsFrom k`. So `Turns.cascade_through` never applies to this rule.
- `no_fixed_member`: for every `k`, `¬ ∀ w, ReadsOnlyActsAlong k w`. The witness is readings alternating wrong, right, wrong, …, where the acts never lead by two. So `Turns.cascade_through_along` never applies either.
- `locked_wrong` and `locked_right`. Premise: in world `w` the acts before member `k` lead by two. Then:
  - every member from `k` on acts with the lead, whatever its reading;
  - `(hearing r).ReadsOnlyActsAlong k w` holds;
  - every world that agrees with `w` on the readings before `k` gives the same acts (via `Turns.acts_alike_along` and `lawAlikeAlong_of_along`).

  This is the world-dependent starting position that `ReachedCascade` lists as not derived.
- `own_before_lead`: while neither side leads by two, each act is the member's own reading.
- `start_depends_on_world`, by `decide`:
  - the cascade starts at member 2 in one world and at member 4 in another;
  - in a third, all five acts are wrong although three of the five readings are right.

**(b) Exact masses after `2m` members**
- `cascade_masses` gives three shares over `(p+q)^(2m)`: wrong cascade `wrongMass`, right cascade `rightMass`, level `(2pq)^m`.
- `wrong_closed`: `(p²+q²)·W_m + q²·(2pq)^m = q²·(p+q)^(2m)`. `right_closed` is the same with `p²`.
- `cascade_ratio`: `p²·W_m = q²·R_m`.
- `masses_whole`: the three masses add up to `(p+q)^(2m)`.
- The engine is `expect_succ` (one more member pulls a weighing back one step) and `expect_pairs` (after each pair, the acts are level or in a cascade).

**(c) The majority of `2m+1` acts heard in turn**
- `heard_share`: the error share is `⟨heardError p q m, (p+q)^(2m+1)⟩`, where `heardError = (p+q)·W_m + q·(2pq)^m`. `heard_share_turns` states the same on the `Turns` acts.
- `heard_closed`, for all weights: `(p²+q²)E_m + pq²(2pq)^m = q²(p+q)^(2m+1) + p²q(2pq)^m`.
- `heard_excess` (premise `q ≤ p`): `(p²+q²)E_m = q²(p+q)^(2m+1) + pq(p−q)(2pq)^m`.
- `heard_step` (premise `q ≤ p`): `E_(m+1) + pq(p−q)(2pq)^m = (p+q)²E_m`. This is the counterpart of `jury_step`.

**(d) The floor**
- `heard_floor` (premise `0 < q < p`): `q²(p+q)^(2m+1) < (p²+q²)E_m` at every `m`, so the share stays strictly above `L = q²/(p²+q²)`.
- `heard_tends` (premise `q < p`): for every `M`, from some size on the share exceeds `L` by less than `1/M`.
- `heard_below_one` (premise `0 < q < p`, at least three members): the share is strictly below one judge's.

**(e) The contrast, and the conjecture**
- `heard_vs_counted` (premise `0 < q < p`): from some size on, counting the readings errs below `L` while hearing in turn stays above it. The first half is `jury_vanishes` at `M = p²+q²`.
- `heard_ge_counted` (premise `q ≤ p`): `errorMass p q m ≤ heardError p q m` at every `m`. **This is the reader's conjecture, now proved.** It compares `heard_step` with `jury_step` through `binom_middle`, which proves `2^m ≤ binom(2m+1, m)`.
- `three_five_eleven`, by `decide` at weights (2,1): 7 = 7 at three members; 55 against 51 at five; 35839 at eleven, matching the reader's enumeration.

## 2. What did not go through

Nothing in (a) to (e) stopped. Not attempted:
- the strict form of the conjecture for `m ≥ 2`; only the five-member case (55 > 51) is checked;
- a tie rule broken by coin;
- unequal reliabilities.

## 3. Landed laws used or extended

- **`JudgingTogether`:** `maj`, `errorMass`, `jury_step`, `jury_vanishes`; `heard_share` sits on `jury_share`'s exact carrier.
- **`Typicality`:** `courses`, `weight`, `total_extend`, `total_congr`, `total_weight`, `ones_add_zeros`.
- **`ConditionalWeights`:** `share`, `whole_typical`, `mass_eq_total`, `mass_congr`.
- **`Cascade`:** `Turns`, `Turns.acts`, `ReadsOnlyActsFrom`, `AlikeBefore`.
- **`ReachedCascade`:** `ReadsOnlyActsAlong`, `lawAlikeAlong_of_along`, `acts_alike_along`. `locked_wrong` and `locked_right` are cases of these at a world-dependent `k`.
- **Elsewhere:** `Loops.binom`, `Loops.pow_mul_nat`, `powers_outgrow`, `ReadInTime.powers_eq_pow`, and Prelude helpers.

## 4. Walls proved

- `hearing_reads_own` and `no_fixed_member`: no fixed member works as the cascade's start, uniformly or at every world.
- `start_depends_on_world`: the start moves between worlds, and a wrong cascade can override a majority of right readings.
- `heard_fair` and `floor_walls`:
  - without `q < p` the floor is reached but not exceeded (exactly 1/2 at equal weights);
  - without `0 < q` nothing errs;
  - at one member the share equals one judge's, so `heard_below_one` needs at least three.

## 5. Build

The last `scratch_build` output shows `"unclean": []` and `"with_axioms": {}`. Along the way I removed every source of `propext`:
- `Nat.mul_assoc`, `Nat.mul_left_comm` and `Nat.add_mul`;
- wildcard match arms in definitions on `Lead`;
- `omega` and `ac_rfl`;
- `List.getD`;
- one of `Nat.pow_two` or `Nat.le_mul_of_pos_left`; I replaced both without isolating which.

## 6. Sentences the Lean shows to be overstated or that need care

- **Candidate title, "reasons heard let it vanish."** What is proved is that counting each member's own reading lets the error vanish. Nothing here has members hear earlier readings and then act. The row's wording, "counting each member's own reading", is the exact one.
- **Reader: the conjecture is "unproved."** It is now proved (`heard_ge_counted`); only its strict form is not.
- **Reader: "would extend `JudgingTogether.lean`, importing `Cascade.lean`."** It is instead a separate leaf, as the row says, importing `JudgingTogether` and `ReachedCascade`.
- **Reader, on (a): "`ReadsOnlyActsAlong` from a stopping time."** Confirmed. The Lean also shows that no fixed `k` works at every world, which proves `ReachedCascade`'s own remark about natural choosers for this rule.
- **"The cascade begins at a world-dependent member."** Some worlds never cascade, so the start can be infinite. The level mass `(2pq)^m` is positive at every `m` when `p, q > 0`.
- **`Cascade.lean`'s header, "proves no probabilistic accuracy."** Still true of that module. `CascadeError` now gives the counting form beside it.