I've finished both tasks. Lane `green` is ready. I found five new problems, all low and none blocking, and two of your earlier findings are only partly handled. I wrote the record drafts and the home paragraphs.

## Confirm read

**The fold is clean.**
- I diffed the overlay `GridFixedPoint.lean` against the committed stock (`git show HEAD:`). It differs in 29 lines across four places:
  - the added `import Becoming.GridGreen`;
  - one header sentence;
  - the docstring of `boundary_same_of_flat`;
  - the proof of `boundary_same_of_flat`, which went from 17 lines to `GridGreen.flat_square_sides flat`.
- `statements-stock.txt` and `statements-overlay.txt` are identical (127 entries). Nothing was added, removed, moved or renamed.
- `flat_square_sides` is a call of `green_identity` together with `pairSum_zero` and `flat_iff_zero`, so the changed proof really is the flat case of Green's identity.
- `GridGreen` imports only `CircleAggregation`, which imports only `Prelude`, `CoreHelpers`, `Integers` and `Kernel.FiniteCounting`. So there is no cycle, and nothing from `INSTANCES` or `APPLICATIONS` is imported.

**Build receipt:** `unclean` is empty and all three axiom reports are empty. The counts are 13/20 theorems/declarations for `GridGreen`, 73/126 for `GridFixedPoint` and 22/36 for `GridSperner`, and they match the files. The receipt is dated 17:38:24, after the last change to the files (17:38:00). The SHA-256 hashes match the report.

**Earlier findings:**
1. **Handled.** `square_winding` covers any number of rounds `w` in both directions. It gives the excess `w` and a triangle count of `j + j + w % 2`. `square_zero_rounds` (w = 0) and `square_sperner` (w = 1) are its cases, and the parity proof is correct.
2. **Handled.** `triangle_sperner_signed` counts cells, with half-cells at the hypotenuse. That signed count is correct: `fill_cell_total`'s premise holds because a cell with corners `u, u, v, v` neither turns forward nor backward. Its docstring correctly says it counts cells, not triangles by orientation.
3. **Partly handled.** `flat_boundary_walk` and `flat_forward_sides` have exactly the types of the stock `boundary_turns_zero_of_flat` and `sides_same_of_flat`. They are second proofs, though, not folds: the stock theorems do not call them. See N3.
   - What the report means by "for smaller cycles the forward-sides proof uses the edge-label identity": on fewer than three places the proof uses `flat_square_sides` directly, because walking a side backwards needs three places. That is accurate, but see N2.
4. **Handled.** Both headers and every theorem now have docstrings. Some definitions still have none: `walkTurn`, `forward`, `backward`, `doubleHit`, `countCells`, `gridTotal`, `pairSum`, `cellSum`, `cellTurn` and `filledGrid`.
5. **Handled,** but see N4.
6. **Partly handled.** `repeated_corner_wall` (unit triangle, labels `fun _ y => y`) meets every premise of `triangle_sperner` except `ab`, and its count is 0, which is even. There is no wall for a side condition, although one exists: take N = 2 with labels (0,0)=0, (2,0)=1, (0,2)=2, (1,0)=2, (0,1)=0, (1,1)=1. Only the bottom condition fails, and two triangles carry all three labels.
7. **Handled.** `Field` and `Pair` became `GridLabels` and `Diff`, and the lane's copy of the two-sides law is now `flat_square_sides`.

**New findings (all low):**
- **N1 (wording).** In the `GridFixedPoint` header, the bullet "One path-independence law" now holds the sentence about `boundary_same_of_flat` calling `GridGreen.flat_square_sides`. The module no longer calls `path_potential` at all; the only mention left is the header itself. That sentence should move to the degree-law bullet.
- **N2 (other).** In `flat_forward_sides`, the `.inl` branch proves the statement for any number of places, so the split on `3 ≤ n` adds nothing. The `GridSperner` header sentence "The edge-label form also gives equal sides on the smaller cycles" presents as new something the stock already proved for every n.
- **N3 (already in stock).** `flat_boundary_walk` and `flat_forward_sides` duplicate stock statements. A later fold could move `boundary_rim` and `boundary_cell_sum` into `GridFixedPoint` so the stock pair become calls of them.
- **N4 (docstring).** `cell_counts`'s docstring says the turns agree "by `CircleAggregation.move_reverse`", but the proof is `decide`. It should say that this is the reason, and that the proof is a finite check.
- **N5 (stops short).** No theorem names a triangle that carries all three labels; the existence follows only from the odd count. I wrote this into the record as a limit.

**One thing you should know about the worktree.** At 17:42 its `GridFixedPoint.lean` became the lane's copy plus one header paragraph from another lane ("Since proved elsewhere … `PlaneFixedPoint` … `Becoming.GridSperner` reads …"). Its hash is now `17a8f270…`, while the lane's copy is `d2610be6…`. `GridGreen.lean` and `GridSperner.lean` in the worktree are identical to the lane's.

**Verdict: ready.** N1, N2 and N4 are wording changes you can make before landing if you want them; nothing else is needed.

## Records

**Record ids:**
- `a-grid-rectangle-rim-is-alike-the-sum-of-its-cell-turns`: Green's identity, stored in `GridGreen.lean`. Its cases are `flat_square_sides` and the stock `GridFixedPoint.boundary_same_of_flat`. It depends on `near-aggregation-on-a-cycle`.
- `tricolored-triangles-count-the-boundary-rounds-on-three-places`: Sperner's lemma in two dimensions, stored in `GridSperner.lean`. It has five laws: the walk on a near grid, the cells on three places, the winding count on the square, the triangle (parity and signed count) and the wall. It depends on the Green record, `a-grid-map-nearly-fixes-some-point`, `near-aggregation-on-a-cycle` and `census-balance`. It is related to `sperner-on-a-line`.
- Both have status `open` and every field is within its limit. Every declaration a law names is in the references. The references are pinned to the lane's bytes, and the provenance is `2026-11-30-go-on-to-what-stays-unproved.md` (`507ba8a6…`).

**Where the paragraphs go:** `03-KNOWING.md` §6, Green's paragraph first, directly after `#r-a-grid-map-nearly-fixes-some-point` and before "The merge of a part kept by the rest is [02]…".

**Line edits, all spelled out word for word in `HOME-draft.txt`:**
1. The `#r-a-grid-map-nearly-fixes-some-point` paragraph: "…depends only on its ends (…), so on at least three places…" now goes through `boundary_same_of_flat` as a call of `GridGreen.flat_square_sides`.
2. The `#r-sperner-on-a-line` paragraph: "Sperner beyond one dimension … are not stated." becomes partly false.
3. The installed record `a-grid-map-nearly-fixes-some-point`:
   - its first law's last clause (398 characters after the edit);
   - the first dependency's detail and interface, where the path law is no longer an input;
   - a new dependency on the Green record;
   - `next_delta`, which becomes "The cube by induction on its faces.";
   - the `GridFixedPoint` pin, plus one history note.
4. The installed record `sperner-on-a-line`: its first `does_not_show` item (237 characters), plus one history note.

**Crosswalk:** no entry names Sperner, Green or these grid records, so I made no crosswalk edit.

**What I'm unsure of:**
- I kept the near-grid walk laws (`boundary_rim`, `boundary_cell_sum`, `flat_*`) in the Sperner record rather than the Green record. Putting them under Green would make it depend on `a-grid-map-nearly-fixes-some-point` (through `turns_reverse`), which will itself depend on Green: a dependency cycle.
- I copied `family: F01` from the neighbouring records.
- For the counting helpers I chose `census-balance` as the dependency. `steps_within` belongs to `whole-law-of-counting`, which I did not add.
- The two records still need `knowing` entries in `regions.json`.
- The class-level correspondence citations (Green 1828, Sperner 1928, Ky Fan 1952) are from memory and marked unverified.

Files are in tmp/mp-round3-2026-11-30/lanes/green/:
- record-draft.json
- record-draft-2.json
- HOME-draft.txt
- reader/build_records.py
- reader/GridFixedPoint.HEAD.lean
