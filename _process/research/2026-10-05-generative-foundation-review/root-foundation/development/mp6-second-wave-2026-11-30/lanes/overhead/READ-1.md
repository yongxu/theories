# Lane overhead (piece 5): independent read of commit `41802deb36`

*AI-written, 30 November 2026. The reader is an Opus agent that did not write the change (the change was written by the row's own session on Fable). It built nothing and changed no file. Its report, as returned:*

I found no defects that block this change: the Lean is sound, every earlier statement is unchanged, and the build receipt is clean. Two optional low-severity edits remain, and the train must re-point five record pins and four generated receipts.

**1. Statements unchanged, one declaration added (no finding).** I compared each file at `41802deb36^` and `41802deb36` myself, both the declaration-header lists and a full-text diff.
- **`DescriptionPairing.lean`:** the only change is inside the proof of `word''_overhead`. Theorem count is 20 before and after.
- **`DescriptionComplexity.lean`:** the only changes are the new `size_pack_le` (the 21st declaration header, just before `word'_overhead`), the `word'_overhead` docstring, and the removed `have inner`. Theorem count goes from 46 to 47. Order and bytes of every other declaration are the same.
- No `sorry`, `axiom` or `native_decide` appears in either file.

**2. `size_pack_le` (no finding).** It states `size (w * 2 ^ size e + e) ≤ size w + size e`. That is what its name and docstring say. "`e` in the low `size e` bits" holds because `e < 2 ^ size e`. "Both self-delimiting pairings pack their index so" holds because `word'` packs this way directly and `word''` through `word'`.
- **Same term:** the proof is character for character the old `inner` term from `word'_overhead`.
- **Each step holds:** `e < 2^size e` (`(size_bounds e).1`) gives `w·2^se + e < w·2^se + 2^se`; that equals `succ w · 2^se` (`Nat.succ_mul w _` reversed); that is at most `2^sw · 2^se`, because `w < 2^sw` is `succ w ≤ 2^sw`; that equals `2^(sw+se)` (`Naturals.pow_add` reversed); `size_le_iff.mpr` then closes it.
- **Pairing's old `calc`:** it proved the same chain step by step, so one term now serves both.
- **Cross-module name:** the docstring names `DescriptionPairing.word''_overhead`, a module downstream of this one. This is prose only, not an import, so it is fine.

**3. Both proofs call it correctly (no finding).**
- `word'_overhead` puts `size_pack_le e w` where `inner` was. `word''_overhead` puts `Nat.add_le_add_right (size_pack_le e w) _` where it had `inner`.
- Argument order `(e w)` matches the binders. Nothing else in either proof changed.
- `DescriptionPairing` has `open DescriptionComplexity` at line 26, inside `namespace Becoming.DescriptionPairing`, so the name resolves.
- Pairing still uses `size_bounds`, `size_le_iff` and `Naturals.pow_add` elsewhere (lines 65, 101, 120, 279, 307), so no record list that names them goes stale.

**4. Edited `word'_overhead` docstring (no finding).** "Through `size_pack_le`, `word'_succ`, `size_word` and `size_mono`" is true of the new term.

**5. Other copies and stale sentences.**
- **No other copy of the bound.** The only occurrences of the shape `w * 2 ^ size e + e` in `Becoming/` are the definitions of `word'` and `word''`, `word'_succ`, the module header, and the first `calc` line in Pairing (which comes from `word'_overhead`). The Mathlib-side `description-complexity/KolmogorovCodes.lean` uses the shape only for injectivity (lines 93 and 99) and `Primrec` (lines 137 and 146), not this bound.
- **No sentence made false.** The module headers, `README.md` and chapter `03-KNOWING.md:297` never say how `word'_overhead` is proved. The README has no `word'_overhead` mention at all.
- **Finding 5a (low): records omit the new lemma.** These sentences are still true but now incomplete: `sound-certifiers-fall-silent-at-their-size-plus-logarithmic-terms.{md:62,json:110}` say "word''_overhead calls word'_overhead"; the proof rows in that record (md:78) and in `sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead.md` (lines 13 and 78, plus the json lists at lines 25–30 and 183–189) do not name `Becoming.DescriptionComplexity.size_pack_le`. Fix, optional: when the train re-points these records, add `size_pack_le` to both proof lists and change the reuse line to "word''_overhead calls word'_overhead and size_pack_le".
- **Finding 5b (low, optional): header bullet.** The "Two pairings" bullet of the `DescriptionComplexity` module header could name `size_pack_le`. It is not wrong without it.

**6. Build receipt (no finding).** `unclean` is `[]`, and `with_axioms` is `{}` for both modules. All 8 steps ran fresh rather than being restored from the cache. `DescriptionComplexity`: 47 theorems and 70 declarations, against 46 and 69 in the landed `becoming-verification.json`: exactly one added theorem. `DescriptionPairing`: 20 theorems and 26 declarations, unchanged. The statements diffs show only the `size_pack_le` addition for Complexity and no change for Pairing. Caveat: the overlay tree was empty, so the receipt alone does not record which checkout supplied the sources; the fresh runs and the 47/70 counts show it built the new files.

**7. sha256 pins the train must re-point.** The old hashes are `0aa7a643…` (DescriptionComplexity) and `e4dc2a03…` (DescriptionPairing); at commit `41802deb36` they are `66a8b8ac2c56b36ab052e21312f5edad7d248391f46d5ab4ca23d8a9ffacf493` and `14e7439e4b79584da43edb7512ea444f0df3cb249e59c666e528911c506e9a71`.

| Record | Complexity | Pairing |
|---|---|---|
| `sound-certifiers-of-no-short-description-fall-silent-beyond-their-overhead.json` | yes | |
| `partial-recursive-codes-have-a-universal-member-with-logarithmic-overhead.json` | yes | |
| `sound-certifiers-fall-silent-at-their-size-plus-logarithmic-terms.json` | yes | yes |
| `partial-recursive-codes-have-a-universal-member-under-the-length-first-pairing.json` | | yes |
| `prefix-free-words-weigh-at-most-one-and-one-schedule-reads-them.json` | | yes |

The same old hashes also appear in receipts the checker and landing regenerate: `lean/becoming/becoming-verification.json`, `lean/description-complexity/kolmogorov-codes-verification.json`, `lean/description-complexity/kolmogorov-pairing-verification.json`, `theories/becoming/results/data/lean-index.json`, `theories/becoming/results/atlas/proof-uses/INDEX.json`. They also appear in row MP4's lane drafts, which are history and stay as they are.

**Verdict: ready.** Findings 5a and 5b are optional; 5a can ride with the record re-pointing in item 7.
