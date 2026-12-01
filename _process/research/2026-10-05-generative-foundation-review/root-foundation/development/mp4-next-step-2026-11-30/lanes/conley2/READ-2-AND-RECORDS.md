Each of the seven findings is handled, and the revised module is **ready after one docstring wording fix**, plus an optional header tweak, both below. I wrote the lane's records, home paragraphs and crosswalk edits from the bytes as they stand now.

## Confirm read of the revised `ConleyListed.lean` (18 theorems)

**The seven findings**

1. **Calibration docstring: handled, but the new wording has a gap of its own (N1 below).** The claim that the core does not prove the principle is gone. The docstring now says the question is not settled, and that the module proves neither the principle nor that it is unprovable.
2. **Join to the stock: handled.**
   - `strict_code_eq_law` is sound. With a covering list, decided equality and comparison, `d x x = 0` and any isolating `ε`, it states `reachCode all (strictEdge compareLe T d ε) x = reachCode all (lawEdge T) x`. The proof is `bits_congr` with `reachB_eq` and `strict_reach_iff_law`.
   - `listed_complete` now adds that equality as a clause. It takes the code clauses from `ConleyResolution.exact_law_separate` at closed resolution `0`, through `chain_reach_iff_law` and `reachB_eq`. That is a real call, by proof term.
   - The header, the docstring and the report's "Existing stock" section now say what the stock already gave at closed zero and what is new: the positive strict resolution and the passage to every positive one.
3. **Wall: handled.** `closed_line_wall` now states as conjuncts:
   - the listing, a `TotalOrder` value, `0 ≤ d`, the zero diagonal, and both forms of the separation premise;
   - that `1` is positive and is the least positive resolution;
   - that the first point returns by `≤` chains at every positive resolution;
   - `¬ ChainRecurrent … .a`, through `chain_recurrent_iff_returns` at the isolating `ε = 1`;
   - `¬ Law.Returns`.
4. **`isolating_iff_positive`: handled and sound.** The forward direction is projection; the backward direction calls `listed_resolution_preorder`.
5. **Weaker premises: handled.**
   - `listed_resolution_preorder` and `listed_complete` take `total`, `DecidableRel M.le`, and `separates` in the form `M.le (d x y) M.zero → x = y`. They need neither antisymmetry nor `0 ≤ d`: `0 ≤ d` comes from totality, through `above`.
   - Nonnegativity and antisymmetry are used only in `listed_resolution`, to turn its all-zero case into equality with zero, and its docstring says so.
6. **`Strict`: handled.** It is now `abbrev Strict M := StrictTransport.Strict M.le`, and `closed_step_strict` is `StrictTransport.strict_below_trans` by proof term. `Becoming.StrictTransport` imports only `Becoming.Frame`, and through it `Prelude`, `GrammarLaws`, `GenerativeCore` and `Kernel.Modal`. Neither `StrictTransport` nor `Frame` is in `INSTANCES` or `APPLICATIONS`.
7. **Header: handled.** It names `listed_complete`, the wall and the calibration, and has a "Not proved here" line.

**Build receipt:** `unclean: []`, `with_axioms: {}`, 18 theorems, 27 declarations, empty stderr. The file's SHA-256 is `8df5e037…08`, matching the report.

**New findings**

- **N1, `separation_iff_bool_choice` docstring (docstring-overclaims, low).**
  - The docstring no longer states the theorem. It reads only: "Whether the listed two-valued unique choice principle holds without `Classical.choice` is not settled here. With `Classical.choice` it holds. This module proves neither…"
  - "With `Classical.choice` it holds" is true, but nothing in the module proves it.
  - Fix: "Over all listed types in each universe, separating every propositionally decided equivalence by a natural-number reading is equivalent to two-valued unique choice. With `Classical.choice` the principle holds (not proved here); whether it holds without it is not settled here, and this module proves neither the principle nor that it is unprovable."
- **N2, header lines 13–14 (other, low).** "Under the premises above the closed cutoff already holds at zero" reads as if the cutoff were derived; it is a premise. Fix: "The premise `d x y ≤ 0 → x = y` is the closed cutoff of `exact_law_separate` at zero, where MP2 already gives the law's separating reading."
- **N3 (other, low, optional).** `closed_line_wall` carries both separation forms, and the `= 0` one follows from the `≤ 0` one. It is harmless; no change needed.

**Verdict:** ready after N1 (and N2 if wanted). Both are docstring-only, but they change the file's SHA-256, so the drafts' `sha256` and the build receipt would need refreshing. `make_drafts.py` recomputes the hash when rerun.

## Records and home paragraphs

**Record ids**
- `strict-chain-recurrence-is-return-on-listed-configurations`, family F01, 4 laws. The wall and `isolating_iff_positive` are `does_not_show` witnesses.
- `separating-a-propositionally-decided-equivalence-is-two-valued-unique-choice`, family F01, 1 law.

The script checks the length caps, that every named declaration is in the Lean and in `references`, that each dependency id exists in `W` (or is row MP2's `mutual-reach-told-apart-at-a-resolution`), and that neither new id collides with a record in `W`.
- Dependencies of the first: `mutual-reach-told-apart-at-a-resolution`, `falling-exactly-off-what-returns`, `finite-trace-transport`, `finite-aggregation-within-restorable-basic-losses` (the record that holds `StrictTransport`), `tests-fix-likeness-where-determined` (`mem_pairsOf`).
- Dependencies of the second: `mutual-reach-told-apart-at-a-resolution`, `tests-fix-likeness-where-determined`.

**Where the paragraphs go:** `02-MAP.md`, section 2 (`#return`), as two paragraphs (the theorem and its calibration) directly after row MP2's two paragraphs at `#r-mutual-reach-told-apart-at-a-resolution` and before "Earlier modules state cases on frames, at their scope:". `HOME-draft.txt` gives two line edits to MP2's paragraphs. I checked that each old string occurs exactly once in the worktree's `02-MAP.md`, and the first keeps the crosswalk's quoted phrase verbatim:
- the theorem paragraph's "no limit `ε → 0` is taken" now notes that the next theorem takes it;
- the calibration's "not settled here" now points to two-valued unique choice.

**Crosswalk:** `cx-dpc-attractor` in `correspondences.json` gets two edits:
- its `reading.en` is replaced: the closing "no passage ε → 0" becomes the listed passage with `< ε` chains, and the compact theorem stays out;
- a carrying target for the first record is appended (`old_length` is 4 on the worktree, after MP2's append).

**What I was unsure of**
- In the `correspondence` fields, Conley 1978 and the Coq `ClassicalUniqueChoice` library are cited from memory and marked "locator unverified".
- `reviewed_at_utc` is set to 23:00 UTC on 30 November, a placeholder.
- The `standard_boundaries` key `no-ethical-premise` assumes the bound receipts report empty axioms, which this build does.
- MP2's record draft has two `does_not_show` items this lane answers in part. I did not edit them; `HOME-draft.txt` leaves them for the batch to weigh.

**Not read this time:** the `cx-run*.txt` logs, `FIX-1.md` and `READ-1.md`, the full `StrictTransport` and `Frame` modules beyond the lemma used and their imports, and the record `finite-trace-transport`'s declaration list. For the last, I relied on MP2's draft saying it covers `Frame.Reach.map`.

Files are in tmp/mp-round3-2026-11-30/lanes/conley2/:
- record-draft.json
- record-draft-2.json
- HOME-draft.txt
- crosswalk-edits.json
- records/make_drafts.py (regenerates the three JSON files and their checks)
