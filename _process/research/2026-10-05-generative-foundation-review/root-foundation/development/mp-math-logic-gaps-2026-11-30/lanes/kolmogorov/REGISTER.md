# Register: row MP, lane kolmogorov (30 November 2026)

## What the lane proves

Where no word of bits describes two members of a list without repetition, fewer than `2 ^ k` members have descriptions shorter than `k` bits. A code doing this exists exactly when the list has fewer than `2 ^ k` members: `length_le_of_matched`, and over words `forced_iff_more`, read at the `2 ^ k - 1` words shorter than `k`. Where description is weakly decided, a member with no short description is exhibited with no classical principle. Without that premise, the statement over all types is exactly weak excluded middle. Where descriptions are found by an unbounded deterministic search, pointing at one never-output word at any single positive length is exactly `LLPO` for decided families. Two joins are by proof term. The first `2 ^ k` gaps of a Lawvere unfolding are not all read off words shorter than `k` (`PacedStock.diagonal_covering_stock_le`). For every predictor of the next bit from the earlier bits, the `n`-bit records it guesses right at least `k` times are as many as the words with at least `k` ones, so they have short codes (`Typicality.few_far_ahead`). No universal machine, complexity function, invariance theorem, or Berry or Chaitin limit is stated.

## Modules and count

- `overlay/Becoming/ShortDescriptions.lean`: core, `Init` plus core imports only. 990 lines, sha256 `45f94236…d9a43d`.
- Scratch build at 03:41: `unclean: []`, `with_axioms: {}`, 65 theorems and 79 declarations, no warnings. The receipt is `build-ShortDescriptions.json`.
- The call lister was rerun on that build, with no missing rows: `lister-ShortDescriptions.txt`.
- No Mathlib-side file.

## This pass (the second reader's five nits)

1. The header and the section heading now say "Prediction gives compression". They also say the converse (a short code gives a predictor that guesses well) is not stated.
2. `well_predicted_count` now has the title "Over the records of `n` bits, every predictor is right at least `k` times on as many records as have at least `k` ones."
3. `predicted_codable` now says "is guessed right fewer than `k` times", where it said "defeats more than `n - k` times". The header and `most_incompressible` now say the bound is attained "for `k ≤ n`".
4. `exists_unmatched`'s `once` is now restricted to `c ∈ ds`, which is weaker, so the theorem is stronger. The proof restricts `S` to `c ∈ ds ∧ S x c` before calling `length_le_of_matched`, and `exists_undescribed` passes its unrestricted `once` through. The lister confirms that the call still holds.
5. `words_uncodable_iff` is kept and registered below. The frozen test T7 requires "the string-case iff" to call `forced_iff_more`.

No finding was left unresolved. No statement was found false.

## Owed

1. **Fold `words_uncodable_iff` into `uncodable_iff`.** Owner: row MP's freezer.
   - When to do it: when T7 is re-frozen.
   - The edit: delete `words_uncodable_iff`, and drop "the string-case iff" from T7's list of calls. `four_not_codable` keeps the call to `forced_iff_more`.
   - Then remove the header's two mentions of `words_uncodable_iff` (under **Exact** and under **What is not here**).
2. **A two-type `paired`.** Owner: `Becoming.Identity`.
   - The edit: generalise `Identity.paired`, `paired_noSplit` and `paired_covers` from `List F → List F → F → F → Prop` to `List G → List F → G → F → Prop`. The current one-type form is the case `G = F`.
   - Then the forward direction of `uncodable_iff` can call `paired_covers` and `paired_noSplit`, or a two-type `forced_iff_more`, at `G := List Bool` and `F := X`, in place of `codable_of_lt`. `codable_of_lt` stays, because it builds a decoder function and `paired` gives only a relation.
   - `words_uncodable_iff` then folds into `uncodable_iff` with the `forced_iff_more` join kept (item 1).
   - Change "cited, not called" to "called" in the header.
3. **The Occam corollaries.** Owner: row PL, or this lane after row PL lands.
   - What is owed: `VotedElimination.realizable_halving` applied to the rules describable below `k` bits, which is expected (not checked) to give fewer than `k` mistakes through `shorter_length`, and `SurvivingDraws.bad_survives_le` applied to the same class.
   - Both names are on row PL's unlanded branch, so nothing is stated here.
4. **The landing.** Owner: the integrator, through the queue.
   - Steps: a core run, then `tools/research/proof_uses.py`, then the render.
   - Also a result record and the home lines in the chapters and the kernel page. Nothing here was written outside the lane folder.
