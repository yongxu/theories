# Wave one of the frontier of wisdom: record drafts (rows FW1, FW2, FW3, FW5, FW6, FW7, FW8)

These are schema-2 drafts for the train to install into `theories/becoming/results/records/` after its core run. Each is written from its module in `Becoming/`, the row's `REPORT.md`, `SECOND-READ.md` and `FIXES.md` beside this folder, and the frontier reports in `frontier/`. Where the second read or the fixes found a sentence of the report or the board row wrong, the record uses the corrected statement.

## What the train does at install

Every draft has `status: "open"`, as the pre-receipt lane drafts do. Its history ends "Draft; status set to recorded-checked … with the core receipt at landing". At install the train does four things:

1. Set `status` to `recorded-checked` and `reviewed_at_utc` to the install time.
2. Replace the receipt reference's `sha256`, `TO-BIND-AT-THE-TRAIN-AFTER-THE-CORE-RUN`, with the hash of `becoming-verification.json` from the core run.
3. Recompute every proof and provenance `sha256` if its file changed after drafting. The hashes here were computed at drafting time on 1 December 2026, about 03:30 WIB. While drafting, `ExcessElsewhere.lean` changed under the drafter once, when `short_of_falls` moved into `DrawnBeyond.lean`.
4. Check the `proof_bindings`, which are already filled with `/source_sha256/Becoming.<Module>` pointers.

Before install, `tools/research/registry.py`'s `validate` was run over the landed records together with these drafts. The only errors were the placeholder receipt hash and the not-yet-bound receipt, one of each per draft, plus `DrawnBeyond`'s changed hash for FW5. `validate_v2_fields` is clean on all seven. `style.lint` gives one warning: FW8's statement has one sentence in four that is a negation.

The standard boundary `no-ethical-premise` is cited on the scratch builds' empty axiom reports. Confirm it against the core receipt's axiom report.

## The seven records

| Row | Record id | Module |
|---|---|---|
| FW1 | `the-sign-of-a-loop-bounds-a-rings-return` | `Becoming.RingTurns` |
| FW2 | `verdicts-heard-in-turn-leave-a-floor-of-error` | `Becoming.CascadeError` |
| FW3 | `an-answered-breach-does-not-end` | `Becoming.AnsweredBreach` |
| FW5 | `going-past-brings-a-shortfall-elsewhere` | `Becoming.ExcessElsewhere`, with `Web.MetOn.short_of_falls` in `Becoming.DrawnBeyond` |
| FW6 | `a-balanced-margin-runs-out-in-time` | `Becoming.BalancedRuin` |
| FW7 | `pooling-across-independent-draws` | `Becoming.PooledDraws` |
| FW8 | `a-holding-kept-all-along-a-line` | `Becoming.KeptAllAlong` |

## Landed records each one makes cases of or extends

### FW1, `the-sign-of-a-loop-bounds-a-rings-return`

- **`where-a-run-turns`.**
  - `RunTurns.reversing_period_two` and `BandRest.rests_on_band` are used on each return map. They are the odd and even returns.
  - At one link they are recovered by specialisation (`one_link_reversing`, `one_link_keeping`). Neither is retired, because the ring laws are proved through them.
- **`whether-a-loop-closes-a-difference`.** The ring's composite is `LoopReturn.returnMap` itself, so that record's laws apply to ring circuits as they stand.
- **Readings only, not cases:**
  - `giving-that-waits-on-giving`: `Withholding.Ring` is read as the untwisted ring of three. Its carrier is Prop-valued.
  - `hexagram-arrangements-and-laws` and `hexagrams-on-the-spine`: the Yijing's waxing and waning is read as the twisted ring of six. The instances join to `Hexagram.run_six_steps` is not built.

No landed record's `does_not_show` needs narrowing.

### FW2, `verdicts-heard-in-turn-leave-a-floor-of-error`

- **`odd-jury-error`.** `heard_share` sits on `jury_share`'s carrier.
  - The contrast `heard_vs_counted` goes through `jury_vanishes`.
  - `heard_ge_counted` compares `heard_step` with `jury_step`.
- **`a-cascade-at-the-histories-reached`.** `locked_wrong` and `locked_right` are literal cases of `ReadsOnlyActsAlong`, `lawAlikeAlong_of_along` and `acts_alike_along`, at a member whose premise depends on the world.
  - For the hearing rule they give a case of the item its `does_not_show` lists: "a position that depends on the world (a stopping time …)". They do not give the general law.
  - Its line "a probabilistic … form" now has one counting form beside it, for this rule.
  - The train may add a related link from that record. Neither of those lines should be removed.
- **`readers-reading-readers`.** `hearing_reads_own` shows that `cascade_through` never applies to this rule.
  - Its `does_not_show` line "That a cascade errs: … and can be accurate" now has, for this rule, a counting form of how much a cascade errs: the floor q²/(p²+q²).
  - That line could note it. Nothing needs removing.

### FW3, `an-answered-breach-does-not-end`

- **`a-pair-tolerates-only-within-a-window`.**
  - `Pair.never_together` is reproved as the case d = 1 (`never_together_of_answered`).
  - `bothGave_never_restores`, `partnerGave_never_restores` and the `NeverRestores` branch of `keeps_split` are reproved as cases of `never_restores_of_answering`.
  - All of these are parallel proofs: ring direction keeps the landed proofs in place.
- **`giving-that-waits-on-giving`.** `Withholding.withholding_returns` is reproved as the case d = 1 of `carried_along` on a loop (`withholding_returns_of_answered`).
- **`mutual-giving-after-a-breach`.**
  - `strict_step` is extended to whole runs under every course of errors (`strict_never_together`).
  - `strict_joint` and `zero_pardon_trap` are **not** cases. The row's sentence claiming they are is corrected in the record.

### FW5, `going-past-brings-a-shortfall-elsewhere`

- **`what-a-rise-draws-from-beyond`.** `Web.MetOn.short_of_falls` now stands in `DrawnBeyond.lean`, and `Web.MetOn.breaks_of_falls` is its one-line case at T = t + 1, with its statement unchanged. The twin proof (`breaks_of_falls_as_stretch`) is retired. The train should:
  - **rebind** that record's `DrawnBeyond.lean` sha256, because the file changed;
  - optionally **add** `Becoming.Web.MetOn.short_of_falls` to its references, and a history line saying `breaks_of_falls` is now its case.

  Beyond that:
  - `rise_bounded_by_beyond` is joined to a shortfall and an ending.
  - The ending in `Dweller.rise_ends_dweller` is an instance (`Overfull.dweller_is_a_case`).
  - `breaks_beyond_ends` is not used.
- **`a-rise-past-the-inflow-is-drawn-from-beyond`.** `rise_bounded_by_beyond_inflow` gives the inflow-graded law.
- **`a-need-with-a-cap`.** The cap of `Web.FitsBand`, a parameter of the definition, now follows from activity under the premises (`active_fitsBand`). That record's `does_not_show` ("Which needs have caps in an actual world") stands.
- **`selection-through-couplings`.** It provides the `Diversion` witness.

### FW6, `a-balanced-margin-runs-out-in-time`

- **`exit-from-a-margin`. Narrow one `does_not_show` line; do not remove it.**
  - The line now reads: "That a level leaves every margin in time: a balanced walk recurs, which is not proved here" (kind `correspondence`).
  - It should narrow to the unequal-step case. For example: "That a level with balanced steps of unequal size (+q weighted p, −p weighted q) leaves every margin in time: at unit steps of equal weight this is `a-balanced-margin-runs-out-in-time`."
  - At p = q = 1, `reflection` counts exactly the complement of what `fallsWithin_bound` bounds. This is a reading, not a join in Lean.
  - The line "A level whose rises and falls do not balance" is now partly answered for unit steps by `drift_bound`. The line "Exponential exit bounds … within the horizon" is answered in the drifted case by the same `(q/p)^m` bound. The train may narrow both, as the second reader suggests; neither is required.
- **`typicality-by-counting`.** Used: courses, weights, counts.
- **`fulfillment-chance-floor`.** Used: `mass_mono`.

### FW7, `pooling-across-independent-draws`

- **`mean-and-typical-growth-on-a-course`. Extended.**
  - `RuinAndTime.typical_order` at positive factors is derived as a case of `typical_order_parts` (`typical_order_positive`). The zero-factor case is not covered.
  - `mean`, `allIn`, `G`, `bracket` and `below_every_fraction` are used.
- **`survival-under-independent-draws`.**
  - `copied_does_not_decay` gives `copied_no_gain`.
  - `SurvivingDraws.mass_all` is used. Its wording must not call it a case of `ConditionalWeights.mass_meetsEach`, which the module does not use.
- **`free-energy-bound-in-counts`.** `mean_two`, `mean_two_strict` and `powerProduct` are used.
- **`exit-from-a-margin`.** `deviates_bound` is used.

### FW8, `a-holding-kept-all-along-a-line`

- **`best-skill-under-independent-copying`.**
  - `learner_course_total`, `riseWeight`, `handoff_weights`, `first_rising_size`, `handoff_bias`, `tied_across_generations`, `lost_generation_courses` and `endMass` are used.
  - `lost_by_endpoint` **follows from** `lost_generation_courses` through `kept_le_ended`. It is a corollary by an inequality, not an instance, and the endpoint law is not a case of keeping.
  - At the tie the endpoint share is one half at odd horizons, while the kept share tends to zero (`tie_contrast`).
- **`exit-from-a-margin`, the `fallsWithin` join.**
  - At the unit tie, `keptAlong h` is the negation of `ConditionalWeights.fallsWithin 1 1 (h + 1)` on the course with its steps swapped (`kept_iff_not_falls`). So `fallsWithin_bound` gives the finite-horizon floor `1 − G/(h+1)²` (`kept_unit_floor`).
  - FW6 builds on the same first-passage law at unit steps, so FW6 and FW8 are two readings of one landed law: ruin of a margin, and loss of a holding all along.
  - Once both are installed, the train could link FW6 and FW8 to each other as `related`. The drafts do not cross-link, so that each one validates alone.
  - The FW6 narrowing of `exit-from-a-margin` above covers this join too. FW8 needs no further narrowing there.
- **`typicality-by-counting` and `conditioning-by-restriction`.** Used for the totals and shares.

## Fields not filled, or filled with a placeholder

- **Receipt reference `sha256`:** placeholder in all seven, for the train.
- **`reviewed_at_utc`:** set to the drafting time, 2026-11-30T20:28:00+00:00. Reset it at install.
- **Theorem and declaration counts in `validation_scope`:** taken from each row's last focused scratch build, as `FIXES.md` reports it (FW6 from `REPORT.md`, since it has no `FIXES.md`). Replace them with the core run's counts if those differ.
