# Row MP2: the independent read of the assembly

*AI-written, 30 November 2026. The report of a reader (a fresh Sonnet session; Opus had reached its weekly limit) who wrote none of what it read: the four docstring pointers, the registration, the two checkers' scopes, the row's two pages, the record drafts, the four narrowed landed records and the crosswalk file, each sentence against the Lean statement it names. `SF` is this folder; `W` the row's worktree. Every finding below was taken before the payload was frozen; the last section of this page says how. The fold itself (parts 1 and 2 of the reader's brief) was read by the row's owner, who did not write it.*

**Report on parts 3 to 6 (row MP2 payload)**

Verdict: **ready after the listed fixes.** I found nothing wrong. The overstatements are all wording, and each needs a sentence changed, not a proof.

## Wrong
None found. Every declaration named in the pointers, rows, SCOPE strings, records, homes and crosswalk edits exists; I checked this with a script. Hashes, counts, imports and the crosswalk `old` values all check out.

## Overstated

1. **`SF/README.md` §5 (also `GridFixedPoint.lean` header line 11, `becoming/README.md` row GridFixedPoint, the `one_is_least` docstring).**
   - Says: "One is the least bound at every size: such a map with no fixed point exists exactly when `1 ≤ N` (`fixed_free_iff`)."
   - Lean: `fixed_free_iff : (∃ F : GridMap N, ¬ ∃ x y, … NearlyFixed F 0 x y) ↔ 1 ≤ N`, so at `N = 0` the bound 0 already works (`one_is_least` itself quantifies `N ≥ 1` for the wall). The brouwer record draft handles this correctly: "at N = 0 the one point is fixed".
   - Fix: "One is the least bound for every `N ≥ 1` (at `N = 0` the one point is fixed)."

2. **`SF/README.md` §5, second bullet.**
   - Says: "…(`zero_or_sign_change_cell`), with a wall for each premise."
   - Lean: only two walls exist, `near_labels_needed` (nearness) and `common_zero_needed` (the "not both zero on the left side" premise of `sign_change_cell`). The four side sign conditions have no wall.
   - Fix: "with walls for the nearness premise and for the common-zero case."

3. **`SF/README.md` §5, third bullet.**
   - Says: "So the obstruction to fair aggregation on a circle and the nearly fixed point on a square are cases of one law, as Chichilnisky's theorem and Brouwer's are classically."
   - The Lean fact is that `GridFixedPoint` and the staircase law both call `path_potential`. The classical clause is an unchecked citation (the page's own head note says citations were not checked), and "are classically cases of one law" is stated as fact.
   - Fix: mark it "(a reading, from memory)" or drop the clause.

4. **`SF/README.md` §1, "The square" bullet.**
   - Says: "for a world that steps by itself the reading's graph is an invariant of the product law (`exosystem_square`)".
   - Lean: `exosystem_square` concludes `e' = α e` and needs `Detects` and `HeldAt`. The invariance is `frozen_reading_carried`, and the Lean docstring there says "Neither holding nor `Detects` is used".
   - Fix: attribute the invariance to `frozen_reading_carried`, and give `exosystem_square` as "`e' = α e`".

5. **`SF/README.md` §6, "In the core" bullet.**
   - Says: "at most `2ᵏ` values are described within `k` bits (`few_described`)".
   - Lean: `few_described` takes `(mono : FuelMonotone run)`. The record drafts and the module header keep that premise, and this page and the package row drop it.
   - Fix: add "for a member whose answers more fuel never changes".

6. **`RequisiteVariety.lean` pointer (end of the added text).**
   - The pointer begins "goes on from the same premises", then says: "for a world that steps by itself, with the regulator's parts listed and their equality decided, the regulator's step on the states it reaches factors through a constructed reading into the world's step (`listed_model_factors`)".
   - Lean: `listed_model_factors` needs `Detects b`, `HeldAt b o x`, the listing window, `DecidableEq I/A`, and `alone : ∀ s a e, b.nextExternal s a e = α e`. The pointer names detection only for `world_of_frozen`.
   - The same omission is in the narrowed record `requisite-variety-and-the-held-regulator` ("where the regulator's parts are listed and their equality decided, a function built by search gives…"), in `regions.json` ("a listed regulator holds only an eventually periodic world"), and in the package row ("so a regulator whose parts lie in two lists holds only an eventually periodic world").
   - Fix: add "where the blanket detects the world and the sensed value is held" to each. `listed_world_eventually_periodic` needs both `Detects` and `HeldAt`.

## Small

- **Pointer docstring formatting.** Five added lines run past 100 characters: ShortDescriptions 120 and 132, ConleySplit 114, RequisiteVariety 119, Perron 121. In `ShortDescriptions.lean` the new text ends mid-line with "The constructive content in reach in this module is `undescribedBySearchAt_succ_iff`. `paired_covers`, …" joined onto one overlong line. Re-wrap them.
- **`KolmogorovCodes` SCOPE.** "K under one universal member is at most K under another plus the overhead of the other's index" leaves out that `K_invariant` needs `Overhead pair o` for the first pairing, and the bound is `o U'`. Say "plus `o U'`, `o` the first pairing's overhead".
- **Package row InternalModel.**
  - The wall clause "without holding the sensed value no unbounded model is needed" is hard to parse. Better: "without holding, a listed regulator can track a world that never returns (`holding_sensed_needed`)".
  - "A deterministic, possibilistic form of the necessity half of the internal model principle (Francis and Wonham 1976)" is a reading plus a citation in a row that is otherwise all theorem. Mark it as a reading, as `SF/README.md` does.
- **Package row ConleyResolution.** "where only equal configurations are within `ε` the chain readings are the law's (`exact_law_split`, `exact_law_separate`)" omits the premises `d x x = 0` and `0 ≤ ε` (and the decided comparison). It is stated correctly in the record and the home draft.
- **Records not yet in the tree.**
  - `regions.json` and the `periphery-manifest.json` `record` fields name seven record ids that do not exist in `theories/becoming/results/records/` on the branch. This is expected, since INSTALL step 3 installs them, but the branch is internally inconsistent until then.
  - The narrowed records (`short-descriptions-by-counting`, etc.) point at those not-yet-installed ids. INSTALL says so, and the order matters.
- **`SF/INSTALL.md`.** "No stock module imports them" is true of stock modules, but `Becoming.lean` imports all five. Say "no stock module except the root `Becoming.lean`".

## Checked and found fine (one line each)

- **ShortDescriptions pointer:** `Universal`, `Overhead`, `chaitin_limit` (`2*o s+1`), `word'` overhead `2*size e+1`, `exists_universal_word'`, and the three standard axioms all match.
- **ConleySplit pointer:** `reach_separate`, `chain_separate`, "no topology", and "no `ε → 0`" match, and the text keeps the original "no reading here separates components".
- **Perron pointer:** `positive_settles`, `positive_gap`, `positive_simple` and `primitive_dominance` are stated for positive entries, and only strict dominance for primitive matrices. The not-proved list is right.
- **RequisiteVariety pointer:** `held_runs_frozen`, `world_of_frozen` (a call of `model_of_held`) and the Francis and Wonham limits match, apart from item 6 above.
- **Four stock files:** the diff is docstring text only. The `RequisiteVariety` diff removes one docstring line and nothing else.
- **`becoming/README.md`:** the "L1 through …" lists equal the direct imports of all five modules, and no direct import is in `INSTANCES` or `APPLICATIONS`.
  - TreeThreshold row: the bounds `3/(n+3)` and `4/(n+4)`, the floor, the first moment, and the `0 < p+q` use are right.
  - DescriptionComplexity row: the linear `4*size s+3` and the walls are right.
  - CircleAggregation clause: matches `path_potential` and `path_independent`.
- **`regions.json`:** seven module and seven record entries are present, and the notes match the Lean. "Beyond twice its overhead" is fine.
- **`lakefile.toml`, `lean-architecture.json`, `periphery-manifest.json`, `Becoming.lean`, `CORE`:** consistent, with five imports and five CORE names. The manifest has 35 periphery modules, 33 Mathlib and 12 `bridges-domain`.
- **The two SCOPE strings:** match the Lean (the Perron one in full, the Kolmogorov one apart from the point above).
- **`SF/README.md` and `SF/INSTALL.md`:**
  - Counts match the build receipts (47/50/78/73/46 = 294; 45 and 28 by source count; the audit's four `injEq`; the 543→548 and 523/545 figures).
  - All relative links resolve.
  - The citations (Kolmogorov `4/n`, Francis and Wonham, Kalies et al.) are marked as cited, apart from item 3.
- **Records:**
  - All `sha256` values equal the bytes in `W`, for all 7 drafts (`record-draft-2.json` included).
  - No moved declaration is named under `GridFixedPoint` (17 moved, matching "17 declarations").
  - No false "example" or `Hexagram` text remains.
  - The seven record drafts and six home drafts are faithful to the Lean. In particular the brouwer record is right on `N = 0`, and the complexity and tree records keep the `4*size s+3` and `3/(n+3)`, `4/(n+4)` points.
- **The four narrowed landed records:** only `does_not_show` text and one history entry changed in each. Every changed item says "in part" and is true of the Lean.
- **`SF/crosswalk-edits.json`:** I ran `apply_crosswalk_edits.py` on copies under `/Users/ren/theories/tmp/mp-round2-2026-11-30/payload/reader/cw`. All 9 `old` values match, and the recorded hashes match. Each `new` stays within what is proved (chains use `≤ ε`, no limit, a finite tree).

## Not read
- `RESIDUAL.md`, `BRIEF.md`, the lane `REPORT.md` and `CONFIRM.md` files, and `fold/` (parts 1 and 2).
- The full text of the lane `crosswalk-edits.json` files (only the merged file).
- The proofs themselves; I compared statements only.
- The conley and tree home drafts past roughly 3,500 characters. The tail of the brouwer home draft was cut off in my view.
- Whether `Becoming.lean`'s module-count prose needs updating.
- No `lake` or builds were run.

## What was done with the findings

- **Overstated 1** (the least bound "at every size"): now "for every `N ≥ 1`", with "at `N = 0` the one point is fixed", in `GridFixedPoint`'s header and `one_is_least`'s docstring, the package row and the row's page.
- **Overstated 2 and 3:** the page names the two walls that exist, and marks the classical sentence as a reading cited from memory.
- **Overstated 4:** the page gives the carried reading to `frozen_reading_carried` (neither premise) and `e' = α e` to `exosystem_square` (under detection and holding).
- **Overstated 5:** the page names the fuel premise of `few_described`. The package row already had it.
- **Overstated 6:** detection and holding are named in `RequisiteVariety`'s pointer, the narrowed record's two items, the regions note and the package row.
- **Small:** the joined docstring line in `ShortDescriptions` is re-wrapped (the other lines the reader measured are within 100 characters; it counted bytes); the `KolmogorovCodes` scope names whose overhead bounds the difference; the `InternalModel` row's wall is reworded and its last sentence marked as a reading; the `ConleyResolution` row names `d x x = 0` and `0 ≤ ε`; `INSTALL.md` says "no stock module but the root".
- **Left as it is:** the seven record ids named in `regions.json`, the manifest and the narrowed records are installed by the batch (step 3 of `INSTALL.md`), as row MP's were.

After these edits the core modules were built again and the Mathlib-side files compiled again; the receipts in this folder are of the final bytes.
