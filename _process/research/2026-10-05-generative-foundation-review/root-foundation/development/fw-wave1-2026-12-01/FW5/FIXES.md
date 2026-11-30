I've applied every should-fix and the quantitative form from §6 to `/Users/ren/theories/tmp/frontier-wave1-1201/FW5/Becoming/ExcessElsewhere.lean`, and it builds clean in 2 Lean runs. The second read had no must-fix items. Only the module file was written; a pre-fix backup is at `/private/tmp/claude-501/-Users-ren-theories/24633884-e8ed-40e9-91b2-fcaef8519a6b/scratchpad/ExcessElsewhere.orig.lean`.

## What was done, finding by finding

**§2, `FitsBand.admits`: fixed in prose.**
- In `Flow.Balances.active_fitsBand`, the sentence "So `Web.FitsBand.admits` follows as well" is gone. In its place: the cap depends on the beyond chosen, and with `rest c` empty it is the level of `c` at `S`.
- The header no longer claims `admits` follows from the cap.
- `active_within_cap` now says the bearer need not require `c`.

**§2, `breaks_of_falls_as_stretch` is a twin reproof: left in place, as you said.** `DrawnBeyond.lean` is not touched. At landing, `Web.MetOn.short_of_falls` should move into `DrawnBeyond.lean`, `Web.MetOn.breaks_of_falls` should become its one-line case at `T = t + 1`, and both the duplicated proof body and `breaks_of_falls_as_stretch` should be retired.

**§3, walls: fixed in Lean.** Each wall is now one statement that carries all its premises.
- `unread_stays` adds the whole gaining nothing, the unchanged need, and the shortfall `U.level 1 .beyond < U.need 0 .bearer .beyond`.
- `weakened_stays` adds the whole gaining nothing, `K.requires 1 .bearer .beyond`, and the failure itself: `¬ K.need 0 .bearer .beyond ≤ K.need 1 .bearer .beyond` (2 ≤ 1).
- `spared_stays` adds the unchanged need.
- `at_cap_stays` adds the whole gaining nothing and the unchanged need.
- The "three walls" sentence now reads: one witness where the gainless premise binds, and the inflow and free-stock caps are both reached exactly; drawing from what the bearer does not need is, seen from its whole, inflow.
- "The cap rises by exactly that much" now reads: "the derived cap rises by that much, and in `Overfull.spared_stays` it is reached."

**§4, the "is" sentences: fixed in prose.**
- "The excess at `c` is the bearer's shortfall beyond" became "An excess at `c` above this cap brings some condition beyond below the bearer's need."
- 过 at `c` *is* 不及 beyond became "goes with 不及 beyond, and by at least as much", pointing to the new quantitative law.
- "What a bearer holds more of" became "more of what a bearer requires".
- The header's "no law turned it on the bearer itself" became "no law named one bearer on the whole beyond".

**§4, `Overfull` was an idle self case: fixed in Lean.**
- The bearer now requires what is held at need 1. What is held goes from 1 to 2 in every world, and `supported` now also asks that what is held stand at least at 1.
- `excess_ends_bearer` is strengthened. It now also states that the bearer requires what is held, at a positive need met at the start, and that what is held stands above the derived cap (1) after the step.
- The new `Overfull.roomy_fitsBand` instantiates `active_fitsBand` in the roomy world. There the band at what is held runs from the need, 1, to the derived cap, 2, and what is held stands at 2.
- The header now says plainly that the main law does not ask the bearer to require the family, and that the self case shows in the band.
- I did not take the optional step of having the bearer do the drawing itself.

**§6, quantitative form: taken.**
- New theorem `Flow.Balances.excess_within_needs`. Under a gainless `ds ++ rest` and met needs:
  `W.stock ds (S + N) + W.stock rest (S + N) ≤ W.stock ds S + W.slack (fun _ => f) rest S + total rest (fun r => W.need S f r)`.
  It is proved from `rise_bounded_by_beyond` and `cap_with_needs`.
- To give `cap_with_needs` that use, I generalised it from one condition `c` to any family `ds`: `W.stock ds S + slack + Σ needs = W.stock (ds ++ rest) S`. The explicit `(c : C)` argument is gone; nothing called it before.

**Notes I skipped:**
- The "unsettles" stretch form; it is not cheap.
- `first` duplicating `Diversion.first`.
- The §5 sentence about `rw`; it is in the report, not the module.

## Names added or changed

- **Added:** `Flow.Balances.excess_within_needs`, `ExcessElsewhere.beyond_gainless`, `ExcessElsewhere.Overfull.beyondOf`, `ExcessElsewhere.Overfull.roomy_fitsBand`, and the shorthands `Overfull.U` and `Overfull.K` for the two wall worlds.
- **Changed, no renames:** `Web.MetOn.cap_with_needs` (generalised), `Overfull.excess_ends_bearer` (strengthened), the four walls (premises added), and `web`, `supported`, `drawnLevel`, `sparedLevel`, `roomyLevel` (need 1 on what is held, held from 1 to 2).

## Build

2 Lean runs. The first failed because the stretch length was not fixed inside `excess_ends_bearer`; I added `(S := 0) (N := 1)`. The second was clean:
```
"unclean": [],
"audits": { "Becoming.ExcessElsewhere": { "theorems": 28, "declarations": 46, "with_axioms": {} } }
```
These are focused checks only: this module's scratch build and its axiom audit. The full suite was left for later on purpose.

## Sentences in the record these fixes make wrong

**`REPORT.md`:**
- **§1, `cap_with_needs`:** it is now stated for a family `ds`, not one `c`.
- **§1, Instances:** "held (need 0)" and "the derived cap is 0" are now need 1 and cap 1, and `excess_ends_bearer` has more conjuncts.
- **§2:** "That the total shortfall beyond is at least the excess is argued, not stated in Lean." It is now stated, in total form, as `excess_within_needs`.
- **§3:** "The cap of `FitsBand`, and with it `FitsBand.admits`, now follow from activity" is wrong. So is "`breaks_of_falls` is the case `T = t+1`" unless it is called a twin until the join at landing.
- **§4:**
  - "This one witness carries three walls … Needs elsewhere" is wrong.
  - The walls' descriptions should say each statement now carries all its premises; `weakened_stays` states `¬ need 0 ≤ need 1`.
  - "No witness instantiates `active_fitsBand`" is no longer true: `roomy_fitsBand` does.
- **§5:**
  - The counts are now 28 theorems and 46 declarations, not 25 and 40.
  - "No `rw`, so no generated constants can enter" overstates. The `match` expressions generate auxiliary constants, and the full checker audit is the evidence for them.
- **§6:** "Self-naming enters only in the cap and `FitsBand` corollary" should say only `active_fitsBand`.

**Board row `_process/board/rows/FW5.md`** (I did not touch it):
- "It turns … `breaks_beyond_ends` … on the bearer itself" should become "It joins `DrawnBeyond`'s `rise_bounded_by_beyond` to a shortfall and an ending, with one bearer named on the whole beyond."
- Kural's axle: drop it, or mark it as awaiting Candidate 1b.
- "`Web.FitsBand`, now a definition from which nothing follows" should become "a definition under which nothing followed from standing above the cap."
- "Maps where it fails (inflow, free stock, needs elsewhere)": drop "needs elsewhere".
- The row could add `excess_within_needs` and `roomy_fitsBand`.