# Row MP2, the path-law fold: brief for the implementer

*AI-written, 30 November 2026.*

## What we are doing

The repository maps 道理 / wisdom formally: invariants proved in Lean 4 in an axiom-free core
(`Becoming.*`, `Init` only). Row MP2 proved six pieces that row MP had left unproved. One of
them, `Becoming.GridFixedPoint` (a nearly fixed point for grid maps, by a degree argument),
rests on one **path-independence law** on flat cells, `path_potential`. Row MP's stock module
`Becoming.CircleAggregation` proves a special case of it by its own induction,
`stair_same_upto` / `stair_same_row_then_column`. The project's rule: a general law goes
below what it generalizes, and the old result becomes a call of it (each thing said once).
Row MP's owner has agreed to this fold under the conditions below.

## Where

- Worktree: `/Users/ren/theories/.claude/worktrees/mp2-six-pieces-20261130` (branch
  `claude/mp2-six-pieces-20261130`). Work only there. Lean folder:
  `WL = <worktree>/experiments/integrated-correction/general-framework/generative-basis/lean`.
- You edit exactly two files, and no other file in the worktree:
  - `WL/becoming/Becoming/CircleAggregation.lean` (row MP's, on the branch already)
  - `WL/becoming/Becoming/GridFixedPoint.lean` (row MP2's, new, untracked)
- Copies from before the fold: `R/fold/before/{CircleAggregation,GridFixedPoint}.lean`, where
  `R = /Users/ren/theories/tmp/mp-round2-2026-11-30`. Do not edit them.
- Write your helper files only under `R/fold/` (scripts, logs, listers). Do not write into the
  session scratchpad or into another lane's folder. Do not write a file named `REPORT.md`
  (the harness refuses it); give your report as your final answer.

## The fold

1. **Move into `CircleAggregation`**, after `flat_iff_potential` and before `stair_same_upto`,
   under one section heading of its own (for example `## Lattice paths on flat cells`), with
   their docstrings and with statements unchanged apart from the namespace:
   `pathSum`, `pathEnd`, `pathEnd_ge`, `path_potential`, `path_independent`, `rights`, `ups`,
   `stairs`, `pathEnd_append`, `pathSum_append`, `pathEnd_rights`, `pathEnd_ups`,
   `pathEnd_stairs`, `rights_sum`, `ups_sum`, `stairs_sum`. Move `plus_zero_right` too, beside
   `plus_zero_left` in "Difference-pair bookkeeping". They leave `GridFixedPoint`, which
   already has `open Becoming.CircleAggregation`, so its later uses resolve unchanged.
   `boundary_same_of_flat` stays in `GridFixedPoint`: it is that module's own case.
2. **`stair_same_upto` becomes a call of `path_potential`** at the path `stairs k`: its
   statement stays byte-identical, its own induction goes. The `example` at the end of
   GridFixedPoint's path section already has the proof for `k = N`; the same works at `k ≤ N`.
   `stair_same_row_then_column` keeps its statement and its one-line proof through
   `stair_same_upto`. Its docstring's last sentence ("Calls `potential_first`.") should say
   what is now true: it is the case of `path_potential` at the staircase path.
3. **Delete the `example`** in `GridFixedPoint` (the stock theorem is now a call by proof
   term, so the check by `example` has nothing left to check).
4. **Docstrings, each sentence true of the Lean as it now stands:**
   - `CircleAggregation`'s header, the bullet "Flat cells and a potential, for any labels":
     tell the path law there, once (`path_potential`, `path_independent`), and say that the
     staircase law is its case at the staircase path. Keep every other sentence of the header
     as it is.
   - `GridFixedPoint`'s header, the bullet "One path-independence law": the law now lives in
     `CircleAggregation`; this module calls it for the two-sides law `boundary_same_of_flat`;
     the stock staircase law under the two-party obstruction is a call of the same law. Remove
     the sentences about an `example` and about the fold being "owed at landing".
   - Any other docstring in `GridFixedPoint` that names a moved declaration as this module's.
   Plain words; say what is proved and its premises; no claim beyond the Lean.

## Conditions (row MP's owner; they are the test of this fold)

- **(a) Every declaration that `CircleAggregation` had before the fold keeps its name, its
  binders and its statement byte-identical.** Only one proof changes (`stair_same_upto`), plus
  the docstrings named above. No declaration of the stock module is deleted or renamed.
- No statement of `GridFixedPoint` that stays there changes either.
- The core is axiom-free: no `propext`, `Classical.choice`, `Quot.sound`. Keep to the style
  the two modules already use (term proofs, `rw`, `exact`; no `simp`, `omega`, `funext`,
  `decide` beyond what the module already has).
- `Becoming.Equilibria` imports `CircleAggregation`; it must still build unchanged.

## Building (this Mac is shared and loaded; it panicked from memory this morning)

- One build at a time, only through the guarded runner, never a bare `lake`:
  `R/build_core.sh R/empty-overlay Becoming.CircleAggregation Becoming.GridFixedPoint Becoming.Equilibria > R/fold/build.json 2> R/fold/build.err`
  It prints one JSON object. Done means: `"unclean": []` and every axiom report empty
  (`with_axioms: {}` for each module). It waits in a shared queue; a first run may take
  several minutes. Do not run anything else heavy, no full suite, no gate, no core run.
- If you want to iterate on `CircleAggregation` alone first, name only that module.

## Evidence to leave in `R/fold/`

- `statements-before.txt` and `statements-after.txt`: for each declaration of
  `CircleAggregation` in the before-copy, its name and its statement text (from the keyword
  to the `:=` or `where` or `|` that opens the body), extracted by one script run on both
  files; and `statements.diff` showing the before list is contained unchanged in the after
  list. Put the script there too.
- `build.json` from the final build.
- `moved.txt`: the declarations moved, old full name → new full name, one per line (the
  records and home paragraphs that cite `GridFixedPoint.path_potential` and the others will
  be re-pointed from it).
- The theorem counts of both modules after the fold (from `build.json`).

## Your final answer

What you changed, the final build's verdict (unclean, axioms, theorem counts), the result of
the statement comparison, the sha256 of both files, and anything you could not do or are not
sure of, said plainly. Do not commit.
