The new fold is clean and the lane is ready; I've re-based both record drafts and `HOME-draft.txt` on the new layout. No Lean was run and no repository file was changed.

## Confirm read

**The fold in `CircleAggregation`.** I diffed the overlay against the stock file while it was still stock (sha `98662f06…`, the same as the committed HEAD and the landed records' pin). There are exactly four changes:
- one header line becomes four, adding two sentences on `green_identity` and `strip_same`;
- the Green section is inserted after `gridPotential`, in two pieces split by one stock blank line;
- `strip_same`'s 8-line proof is replaced;
- nothing else.

Every earlier statement is byte-identical and in its place, and `strip_same`'s signature is unchanged. The 22 new declarations bring the module from 121 to 136 theorems and from 163 to 185 declarations, which matches the receipt. None of the 22 names exists anywhere else in the stock core or the representation folder; the one `pairSum` elsewhere is `LevelComparability`'s, which no importer opens together with this module. `PlaneFixedPoint` opens only `CircleAggregation (Near)`. I found no local copy of a lemma that the file declares later.

**`strip_same` is a call of the flat case.** It applies `flat_rectangle_sides` with:
- width 1 and height `y`;
- the shifted labels `fun i => h (x + i)` and `fun i => v (x + i)`;
- the flatness premise discharged from `Flat N h v`: `i < 1` forces `i = 0`, then `flat x j hx (j < y ≤ N)`.

`plus_zero_left` and `colSum_shift` bring the sides back to columns `x` and `x + 1`, and `.symm` gives the stock orientation.

**Proof-term chain.** I confirmed these by reading the proofs:
- `potential_first` calls `strip_same`.
- `path_potential` calls `potential_first`.
- `stair_same_upto` calls `path_potential`.
- `flat_iff_potential.mp` calls `potential_first`.
- So `Equilibria.exact_of_flat`, via `CircleAggregation.flat_iff_potential.mp`, reaches `strip_same` and `green_identity`.
- `GridFixedPoint.boundary_same_of_flat` reaches them through `path_potential`.

**Headers and docstrings.** The new header tells Green's identity once, with its premise (arbitrary difference-pair labels on a rectangle). It claims nothing about other modules and does not name Equilibria. It could name `exact_of_flat`, since it does reach `strip_same`, but it doesn't have to. The Green section's docstrings say what is proved.

**`GridSperner`.**
- `bottom_side_wall` uses labels (1,0)=2, (0,2)=2, (2,0)=1, (1,1)=1, else 0. It meets the label bound, distinct corners and the left and hypotenuse conditions. The bottom fails only at (1,0), and the count is 2, so it is even.
- `flat_forward_sides` no longer splits on `3 ≤ n`.
- The `cell_counts` docstring now separates the reason (`move_reverse`) from the proof (a check of all 81 corner labellings).
- It imports only `GridFixedPoint` and `Flow`, neither listed in `INSTANCES` or `APPLICATIONS`, and no longer references `GridGreen`.

**Build receipt.** All five modules have `unclean` empty and every axiom report empty. The counts are 136/185, 73/126, 103/143, 7/7 and 23/38 (theorems/declarations).

**New findings, all low wording:**
- **C1.** The header's new sentence "On a flat grid, `strip_same` is…" comes before the same bullet introduces `Flat`. Writing "on flat cells (`Flat`, below)" would fix the order.
- **C2.** The `GridSperner` header does not mention its two walls.

**Verdict: ready.**

**The worktree has changed since your message.** You described its `CircleAggregation.lean` as unchanged, but at 17:55 it became byte-identical to the overlay (`35581096…`), and an untracked `GridSperner.lean` identical to the lane's (`a1102bcf…`) is now there too. My diff was taken against the stock bytes, and the batch should diff against `HEAD`. The worktree's `GridFixedPoint.lean` is HEAD plus another lane's "Since proved elsewhere…" paragraph; it has no `GridGreen` import, and no `GridGreen.lean` is left.

## What changed in the drafts

**Green record (`a-grid-rectangle-rim-is-alike-the-sum-of-its-cell-turns`):**
- Its source is now `…/Becoming/CircleAggregation.lean`, declaring the 22 new `Becoming.CircleAggregation.*` names plus `strip_same`.
- It has three laws: the identity; flat exactly where every turn is zero, and flat sides on any rectangle; and `strip_same` as the flat case on a one-column strip. The third law says that the potential's first differences, the flat-to-potential law, the path law, the staircase law and, through the path law, the grid square's two-sides law rest on it.
- It depends only on `near-aggregation-on-a-cycle`, and is related to `a-grid-map-nearly-fixes-some-point` and the Sperner record.
- The history tells the move from the separate-module version.

**Sperner record (`tricolored-triangles-count-the-boundary-rounds-on-three-places`):**
- It adds `bottomWallLabels` and `bottom_side_wall`, with a second wall in law 5 and a `does_not_show` item that has a witness.
- What it leaves unproved is now that the left and hypotenuse conditions are each needed.
- The Green dependency now names the `CircleAggregation` declarations; the near-aggregation detail adds `upto_two`.

All lengths are within the caps: the statements are 284 and 268 characters, the validation scopes 545 and 523. Every declaration a law names is in the references and in the source.

**`HOME-draft.txt`:**
- The Green paragraph now goes in `05-COLLECTIVES.md` §8, directly after `#r-near-aggregation-on-a-cycle`. The Sperner paragraph stays in `03-KNOWING.md` §6, after `#r-a-grid-map-nearly-fixes-some-point`, and links back to 05.
- I dropped every edit to `a-grid-map-nearly-fixes-some-point` and its 03 paragraph. One optional exception, the record owner's call: its `next_delta` still names "Sperner on a triangulated triangle", which this landing now proves.
- I kept the `#r-sperner-on-a-line` "not stated" edit and the `sperner-on-a-line` `does_not_show` item (237 characters).
- I added a pointer edit to the 05 near-aggregation sentence on `flat_iff_potential`/`stair_same_row_then_column`, with exact old and new strings. Its claim is unchanged.
- For the `near-aggregation-on-a-cycle` record, no change of claim is needed; its `CircleAggregation.lean` pin is re-pointed in the batch. I suggest an optional `related` entry to the Green record, and noted it must not be a dependency, because that would make a cycle.
- There are still no crosswalk edits.

## What I'm unsure of
- I placed the Green paragraph in 05 rather than 03. 03 beside the grid square would also work.
- The optional `related` back-pointer from `near-aggregation-on-a-cycle` to the Green record: I'm assuming the checker does not count `related` entries when it looks for dependency cycles.
- I kept `family: F01` and the `census-balance` dependency for the counting helpers.

Files are in tmp/mp-round3-2026-11-30/lanes/green/:
- record-draft.json
- record-draft-2.json
- HOME-draft.txt
- reader/build_records.py
- reader/circle.diff
