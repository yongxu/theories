I drafted three records and their home paragraphs from the Lean as it stands now: the core module at 20 theorems and the Mathlib-side file at 4. I wrote no `crosswalk-edits.json`, because no crosswalk entry mentions Chaitin, Kraft or description complexity, and row MP2's merged edits touch none either.

All three are status `open`, family F01. Every field is within its limit, and every declaration named in the laws is in the references and exists in the bytes pinned.

## Records (in `tmp/mp-round3-2026-11-30/lanes/pair/`)

1. **`record-draft.json`: `sound-certifiers-fall-silent-at-their-size-plus-logarithmic-terms`** (core). It has four laws:
   - the pairing `word''`, its overhead and the total decoders;
   - silence in the room form, from `H + size H + 1`, and from the coarser `2·H + 1` through `chaitin_limit`;
   - the two facts under the closed threshold;
   - the obstruction: a Kraft-type count for one-to-one pairings, and no overhead `size e + c` for any `c`.

   Its dependencies are row MP2's `sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead` and `identity-across-steps` (for `length_le_of_matched`). The fields say plainly that the obstruction is about pairings, not certifiers, and that "a constant needs prefix-free complexity" is a reading.

2. **`record-draft-2.json`: `prefix-free-words-weigh-at-most-one-and-one-schedule-reads-them`** (core, Kraft). I made this a separate record: it is a classical result a reader would look up on its own, and it joins a different record, `one-reader-several-conditions`, through `kraft_reads`.
   - Its wall is `kraft_depth_needed`.
   - Its dependencies are `one-reader-several-conditions`, `identity-across-steps` and `typicality-by-counting`.

3. **`record-draft-3.json`: `partial-recursive-codes-have-a-universal-member-under-the-length-first-pairing`** (Mathlib side, `KolmogorovPairing`). Its dependencies are row MP2's `partial-recursive-codes-have-a-universal-member-with-logarithmic-overhead` and record 1. Its history ends "…with the periphery receipt at landing".

## Pins
- `DescriptionPairing.lean`: `e4dc2a03…`.
- `KolmogorovPairing.lean`: `6397172e…`.
- Stock files: `DescriptionComplexity` `107fc36a…`, `KolmogorovCodes` `9b6c23e4…`, `ReadingSchedule` `6e17f500…`, `Typicality` `42305f66…`, `TypicalRuns` `6275413d…`, `Prelude` `cb2c9c8b…`. The last four are identical on main and the worktree.
- Provenance: `sources/15-codex-theory-conversations/2026-11-30-go-on-to-what-stays-unproved.md` (`507ba8a6…`).

## Home (`HOME-draft.txt`)
- **Where:** all three paragraphs go in `03-KNOWING.md` §6 ("理: lumping"), in this order: core pairing, periphery, Kraft. They sit directly after row MP2's `#r-partial-recursive-codes-have-a-universal-member-with-logarithmic-overhead` and before `#r-mean-and-typical-growth-on-a-course`.
- **Alternative for Kraft:** it could go in §2, directly after `#r-one-reader-several-conditions` and before `#r-when-two-periodic-readings-meet`, with no text change.
- **One neighbour line edit**, in row MP2's core paragraph. The old string appears once on the worktree, checked. It adds a pointer after "not its size plus a constant".
- **Two non-home items** for the batch and row MP2's owner, written out in the file:
  - Row MP2's record `next_delta` names the self-delimiting length code as its next step, which this lane has now done.
  - `DescriptionComplexity`'s header says "A fuelled decoder for `word'` in the core is not built". This lane builds one, so the header needs a pointer, at the owner's yes; changing it re-pins every record on that file.

## Unsure
- **Kraft:** I judged a separate record right and placed it in §6. Either choice can be reversed without changing the text.
- **Correspondence locators** are all marked unverified: Elias 1975 and the delta-code resemblance, Kraft's 1949 thesis title, and the classical claim that plain complexity of pairs is not subadditive up to a constant.
- **`validation_scope`** points to `build.json` and `mathlib.log` "in the row's lane folder". That folder, `tmp/`, is git-ignored, so the batch should copy the receipts into the row's study folder and adjust the wording.
- **"No error or warning" in the Mathlib record** comes from the report and an empty `build.err`. `mathlib.log` shows only the axiom lines.
- **Landing the Mathlib file** depends on row MP2's `KolmogorovCodes` and its Mathlib Computability build landing first.
- The helper script is at `tmp/mp-round3-2026-11-30/lanes/pair/reader/check_lengths.py`.
