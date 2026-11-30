# Row MP7: row MP's records brought to their whole claims

*AI-written, 30 November to 1 December 2026, by the session that held row MP. A study: it records the pass; the records themselves are the claims.*

## What was asked and what it meant

Ren wrote: "continue, finish elegantly, and make claims complete" ([filed](../../../../../../sources/15-codex-theory-conversations/2026-11-30-finish-elegantly-and-make-claims-complete.md)). Row MP's 25 records had been written under the 300-character cap on a record's statement. To fit it, their statements left out premises their theorems carry. Row NW lifted every length cap on 30 November. The records of rows MP2 and MP4, built by the fork of the same session, had been cut the same way.

So the pass brought **39 records** to their whole claims:
- row MP's 25;
- eleven of rows MP2 and MP4, at their owner's yes;
- three more of rows MP2 and MP4 that row MP6 left to this row.

Row MP6 wrote its own six in full. No Lean changed.

## What changed

- **The statements.** Each statement now states every theorem its record claims, with every premise as the Lean states it, and glosses each term the Lean defines in its own way. Statements went from 176–300 characters (median 293) to 387–8,427 (median about 4,300). They are long because these records claim many theorems. They repeat their laws little: at the median, 7% of a statement's eight-word runs also occur in its laws, and 35% at most (`fold-rests-and-passage`).
- **Laws and hypotheses.** These were read against the declarations they name and completed where a premise was missing or a phrase was false. One example: the two-thresholds record's band hypothesis took `U ≤ hi` for the low half, which the Lean does not.
- **Scope and next step.** `validation_scope` and `next_delta` now say what is true after trains TR-30C to TR-30J. Before, they said "no core run" and "bind the core receipt".
  - Every core module the records cite is in the passed core receipt at its current bytes, and every Mathlib-side file in its passed periphery receipt.
  - Counts were recounted, and generated lemmas that use `propext` are disclosed.
  - Each scope ends "No person has reviewed it."
  - Done items left the next steps. Items done by rows MP2, MP4 and MP6 point to their records by id.
- **Retired `claim` fields.** Five records carried an older, shorter `claim` that the page renders as a second "Exact statement" under the full statement. It is removed in `where-unilateral-improvement-comes-to-rest`, `gluing-over-any-amounts`, `selection-among-means-under-a-reversal-in-rates`, `stratum-comparisons-kept-or-turned-by-pooling` and `a-grid-map-nearly-fixes-some-point`.
- **One dependency added.** `equilibria-of-composed-open-games` gains a formal-reuse dependency on `where-unilateral-improvement-comes-to-rest`, whose pure-Nash bridge `OpenGamesOneShot` calls.
- **Stale reuse text.** In `gluing-over-any-amounts`, the dependency and related entries no longer say "restated verbatim … until rewired": the rewiring is done, and the old laws are calls.
- **The held-regulator record.** At its owner's word, and with the agreement of `RequisiteVariety`'s owner, the next step begins at robustness. The obstruction's relation to eventual periodicity is told once, where the record tells reuse. One proof for the three laws that run the same pigeonhole and `model_of_held` steps would move `RequisiteVariety`'s own laws out of it to save about a dozen lines.

Each record has one history entry for the pass, naming the premises restored. The records of rows MP2 and MP4 name their owner's yes.

## Where the Lean says less than the cut sentence suggested

Two records. Both went back to their owner, as agreed:
- **`a-linear-controller-generating-the-signal-carries-the-observed-exosystem-modes`.** "Observability is exactly the premise the transfer needs" was proved only through the infinite-dimensional shift controller, and the observability equivalence was a two-line consequence, not one theorem. Its next step names both. The owner's row MP8 has since proved the finite-dimensional witness and the equivalences (commit `834d68b7ef`, not on main). MP8 stacks its edit of this record on MP7's frozen tip, so this record's statement, scope, next step, not-shown items and correspondence were left exactly as drafted for MP8's script.
- **`a-held-regulator-runs-by-itself-and-the-world-is-read-off-it`.** No claim was weaker than the Lean, but the old next step read as if the obstruction were unproved. It is proved, in `RequisiteVariety`, by the kernel's counting law.

## How it was checked

Every record went through these steps:
1. A drafter read the record, the Lean of every declaration it rests on, and the lane's folder.
2. A reader who did not draft it read the result adversarially against the Lean, premise by premise, and checked the receipts' hashes and every count.
3. Findings went to a fresh fixer, then a fresh re-reader, for up to two rounds.

After that:
- One reader read row MP's 25 together, for terms, consistency and anything left out.
- A last round applied what remained, and a fresh reader confirmed each diff.
- The coordinator made six small hand edits after that confirm: pointers to row MP6's records by id, not branch or train, and four findings left "ready after fixes". These were read by one more independent reader.
- A script checked every record against the base: only text fields changed, earlier history entries are byte-identical, and exactly one entry was added. The two exceptions are the five retired `claim` fields and the one added dependency, both intended.
- `research.py check --ids` over the 39 shows no schema error and no source drift ([record-check.json](record-check.json)). Its only errors are the rendered pages, which differ until the train renders. `research.py lint --ids` reports no finding ([record-lint.json](record-lint.json)).

[records.json](records.json) lists each record's rounds, its verdicts, the small findings left, and its statement's length before and after.

All readers were AI models, and no person has read the pass. No Lean was built: the records' claims rest on the receipts already bound.

## What a train does with it (text only)

1. Merge the branch `claude/mp7-complete-claims-20261130` (records, this folder, Ren's words filed on main at `4490212e98`).
2. **Land with or after train TR-30L.** Three records point by id to row MP6's records, which TR-30L installs:
   - `rate-of-a-nonnegative-web-read-off-positive-profiles` → `irreducible-web-outer-eigenvalues-are-rate-times-period-roots-positive-power-iff-period-one`
   - `rising-events-hold-together` → `tree-reach-is-root-reach-on-a-web-of-kept-links` and `reach-on-a-web-of-bounded-degree-falls-geometrically-below-one-over-the-degree`
   - `partial-recursive-codes-have-a-universal-member-with-logarithmic-overhead` → `a-family-without-reflection-has-a-member-universal-under-the-length-first-pairing`
3. Render. No receipt changes, and no pin is moved by hand. Where row MP6's payload changes `DescriptionComplexity` or `DescriptionPairing`, the train re-points the three records here that pin them.
4. Run `gate.py restated` and have a reader other than this session re-read the lines it lists. The home sections in the chapters already carried the full premises; the records were what was cut.
5. Row MP8's edit of the linear-controller record comes on top. Its scope will then end like the others.

The Chinese editions of the records are not touched; these records carry no Chinese statement.
