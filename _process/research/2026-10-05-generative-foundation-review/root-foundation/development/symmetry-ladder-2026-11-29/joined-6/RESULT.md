# Row SY, joined tree, sixth part (30 November 2026)

AI-written join of the four fix-and-push lanes Q3, M3, C3 and P3 of `BRIEF-8.md`, which answered the independent read of the fifth part (`review/READ-5-{Q,M,C,P,X}.md`). Nothing here is landed. `joined-5/` is untouched and stays the record of the fifth part; this folder began as `cp -R joined-5 joined-6`. Lane folders untouched. No reader has read this join or the lanes' new proofs and docstrings.

## What each lane changed in this round

These paragraphs follow the lane reports (`lanes/<lane>/REPORT.md`). The builds below check that every statement compiles with the axioms reported. The call check checks the reports' "is a call of" claims. Nothing here checks the reports' wording against the reads.

- **Q3 (quantum, Mathlib side: `GeneratorExchange`, `KrausConserved`, `SchwarzGap`).** A fixed isometry is exactly one that commutes with every Kraus operator (`fixed_iff_commute_of_isometry`), and so it is a symmetry (`covariant_of_fixed_isometry`). A fixed invertible matrix need not be (`wall_fixed_invertible_not_covariant`). At zero gap the channel undoes the dual map up to `Φ(1)` (`apply_adjoint_of_gap_zero`). The inverse of `stableAut` is written out (`stableAut_symm_apply`). For a unital channel the stable set is `*`-closed and `Φ` inverts the dual map on it (`stable_star_inverse_of_unital`), and its one-sided and two-sided multiplicative domains coincide. The docstrings call this the automorphism part of Rahaman's Thm 2.5 "in content", and they say the spectral part is not proved. A faithful invariant state gives a faithful dual map (`dualFaithful_of_faithful_state`), and it puts the fixed set inside the multiplicative domain (`fixed_mem_multDomain_of_faithful_state`, with the wall `wall_fixed_not_multDomain`). A non-unital channel with a faithful invariant state is given (`faithful_state_not_unital`). There is a wall for the faithfulness premise of `stableAut` (`stable_faithful_wall`). Citations and wording were narrowed: Rahaman read on ar5iv, "unital, trace-preserving", and "minimal" dropped from `covariant_of_mixing`, whose converse is recorded with its obstacle (the unitary freedom of Kraus representations). No public name changed.
- **M3 (finite chains, Mathlib side: `MarkovConserved`, `LocksAndSpread`, `TwoStateFlow`).** `gaps_sum_tendsto_spread` is now a call of `gaps_sum_tendsto_absorbed`, through the new `two_valued_variance`. So "the two-valued premise only names the limit" now holds by proof term. `telescope_sq` is now a call of `SymmetryLadderG.telescope` at `m = M = 0`. "Constant along every nonzero entry" is exactly "the diagonal commutes", for any real matrix (`SymmetryLadderD.const_along_nonzero_iff_commute`), and `const_along_iff_commute` is now its call, with a wall for signed entries (`signed_commute_wall`). The two-state generator has eigenvalues `1` and `1 − a − b` (`det_gen_sub`, `gen_eigen_iff`, `P_eigen_iff`), and its rows are equal exactly where `a + b = 1` (`gen_rows_eq_iff`). New walls cover reachability in three theorems and nonnegativity in `telescope_le`. `classLimit_nonneg` was added. The citations of S11–S13 were narrowed. `OpennessStorage` is unchanged. No public name changed.
- **C3 (core of a determined law, core: `CoarserSteps`, `RecurrentCore`, `ReturnInReadings`).** With a uniform pre-period and period, what returns is what can be had at every step (`returns_iff_reachable_of_period`). There is a wall for its premise (`pred_no_uniform_period`). The block reading has no eventual period (`blockRead_not_eventually_periodic`). `core_reach_returns` no longer takes `hy`: it derives it, so its statement is stronger. A sequence held by a list revisits a value within every window from every step on (`revisits_from_within`), and `blind_from_every_step` is now its call. `period_of_image_list` and `orbit_lasso_of_list` are now calls of the landed `Learning.lasso_of_held`. New walls cover the scale, `pos`, `hx` and `lt` premises. The residue action is shown not to be faithful (`resAct_not_faithful`), and its faithful form is recorded as classical. The docstrings of `present_forgets_as_case` and `unfoldLaw_never_returns` now say what their proofs go through. No public name changed.
- **P3 (pairing, potentials, symmetry, core and one Mathlib-side docstring: `ConjugatePairing`, `WeightedCourses`, `SymmetryLadder`, `ConjugateDV`).** A parity context is a set of potential readings exactly where it counts no listed claim or two (`readings_iff_counted`, through the new `threeCounted_not_readings`). This takes distinct claims and decided equality as premises, and `readings_need_distinct` is a wall for the first. There are walls for associativity (`Walls.assoc_needed`) and for commutativity (`Walls.cycle_needs_commuting`) in the course and cycle laws. The dichotomy without its double negation gives the weak excluded middle (`dichotomy_gives_wem`). Closure symmetry, for every relation whose invariants are closed under negation, is equivalent to double-negation elimination (`closure_symm_iff_dne`). The truth-valued and Donsker–Varadhan instances are now said to share uniqueness and the triconjugate law, each on both sides. Wording was narrowed on Fenchel–Moreau, gain graphs and cycle removal. `ConjugatePairing` and `ConjugateDV` changed in docstrings only. No public name or old statement changed.

## Every other file was identical (cmp, before the join)

Each lane copy `lanes/<lane>/joined/` was compared with `joined-5/` file by file with `cmp`, with symlink targets compared by `readlink` (script: `os.walk` without following links, `filecmp.cmp(shallow=False)`). Among source files (`.lean`, `.sh`, `.md`), the only differences are the files each lane was given:

- Q3: `symmetry-ladder/{GeneratorExchange,KrausConserved,SchwarzGap}.lean`;
- M3: `symmetry-ladder/{MarkovConserved,LocksAndSpread,TwoStateFlow}.lean`, and `run-mathlib.sh`, repointed at the lane copy (not copied);
- C3: `overlay/Becoming/{CoarserSteps,RecurrentCore,ReturnInReadings}.lean`, and nothing else;
- P3: `overlay/Becoming/{ConjugatePairing,WeightedCourses,SymmetryLadder}.lean`, `symmetry-ladder/ConjugateDV.lean`.

The other differences are build products and additions, none of them copied. Q3 has three rebuilt oleans, its logs, `runs.log` and `axioms/Part5Axioms-Q3.log`. M3 has five rebuilt oleans (among them Q3's `KrausConserved` and `SchwarzGap`, recompiled unchanged) and logs. P3 has the three core oleans, `ConjugateDV` and `RealStorage`, `core-build-P3-{1,2,3}.log`, `run-mathlib-P3.sh` and `symmetry-ladder/runs-P3.log`. All 2,296 symlinks in `oleanpath/Becoming/` have the same targets in every copy. `joined-5/` itself has no file newer than its `RESULT.md`.

The thirteen lane files were then copied over their places in `joined-6/`, and `cmp` confirmed each copy. The logs copied from `joined-5/` were removed (`symmetry-ladder/*.log`, `core-build-5.log`, `axioms/Part5Axioms.log`, `axioms/runs.log`), so every log here is of this tree. `run-mathlib.sh` was repointed to `joined-6`. Against `joined-5/`, the source files of `joined-6/` differ in exactly those thirteen files, `StorageExists.lean` (below), `run-mathlib.sh`, this file, and the new `axioms/Part6Axioms.lean`.

## Two text fixes outside the lanes' files

- `symmetry-ladder/StorageExists.lean`, module head, docstring only. The old head gave "an infinite state space" as the cause of the `Ramp` wall. Following `review/REGISTER.md` row G8, it now says that the wall rests on the floor `0 ≤ φ`, not on the infinite state space. Without the floor, the signed `φ n = -n` meets the bound across every step. That check is one line and is not stated in Lean, and the head says so.
- This file does not repeat "three laws" for the conjugate pairing. It says "uniqueness and the triconjugate law, each on both sides". `joined-5/RESULT.md` and `lanes/P/REPORT.md` keep the old wording as the record of the fifth part.

## Core modules (`overlay/Becoming/`): one joint scratch build

`core-build-6.log`: exit 0, `unclean: []`, every declaration of all six modules `with_axioms: {}`. The `build_dir` is `/Users/ren/.cache/becoming-lean/scratch/overlay-f6b3da64fc7ab68a`. `ran`: C3's three modules and their audits. `reused: 100`, among them P3's three modules, whose inputs are identical to lane P3's last passing build. So C3's modules compiled against P3's `SymmetryLadder`, `WeightedCourses` and `ConjugatePairing`, a pairing that neither lane had built.

| Module | Theorems (declarations), fifth part | Sixth part | Lane |
|---|---|---|---|
| `Becoming.ConjugatePairing` | 20 (26) | 20 (26) | P3 |
| `Becoming.WeightedCourses` | 79 (110) | 116 (162) | P3 |
| `Becoming.SymmetryLadder` | 55 (84) | 56 (85) | P3 |
| `Becoming.CoarserSteps` | 30 (34) | 30 (34) | C3 |
| `Becoming.RecurrentCore` | 45 (53) | 52 (60) | C3 |
| `Becoming.ReturnInReadings` | 59 (73) | 62 (76) | C3 |
| total | 288 (380) | 336 (443) | |

A scan with comments stripped found no `sorry`, `admit` or `axiom` in any source file.

## Mathlib side (`symmetry-ladder/`): each file once, in dependency order

Every run exited 0 with no warning and no error (`symmetry-ladder/runs.log`, `<Name>.log`). Each log holds only the file's own `#print axioms` lines, all of them `propext, Classical.choice, Quot.sound` (135 lines in all). `LocksAndSpread`'s log also holds its two `#check` outputs, which show `SymmetryLadderJ.eq_zero_of_reach_set` and `.succ_eq_of_local_max` resolving to the `SymmetryLadderG` versions. This run rewrote every olean in `oleanpath/`.

| Order | File | Lane | Theorems, fifth → sixth | Other declarations | Imports from this tree | Seconds |
|---|---|---|---|---|---|---|
| 1 | `MarkovConserved` | M3 | 17 → 18 | 5 | – | 18 |
| 2 | `GeneratorExchange` | Q3 | 34 → 34 | 10 | – | 21 |
| 3 | `OpennessStorage` | (unchanged) | 28 | 5 | `MarkovConserved` | 13 |
| 4 | `KrausConserved` | Q3 | 30 → 34 | 13 | `GeneratorExchange`, `MarkovConserved` | 22 |
| 5 | `SchwarzGap` | Q3 | 90 → 105 | 17 | `KrausConserved`, `OpennessStorage` (and landed `Becoming.Kernel.Enriched`) | 21 |
| 6 | `LocksAndSpread` | M3 | 91 → 100 | 26 | `MarkovConserved`, `OpennessStorage` | 8 |
| 7 | `TwoStateFlow` | M3 | 28 → 32 | 4 | – | 4 |
| 8 | `StorageExists` | (docstring, this join) | 12 | 6 | – | 4 |
| 9 | `ConjugateDV` | P3 (docstring) | 9 | 6 | core `ConjugatePairing` | 6 |
| 10 | `ReflectionPairing` | (unchanged) | 1 | 2 | `GeneratorExchange`, core `SymmetryLadder` | 4 |
| 11 | `RealStorage` | (unchanged) | 7 | 1 | `StorageExists`, core `WeightedCourses` | 3 |
| | total | | 347 → 380 | 95 | | |

The counts are of `theorem` declarations and of other declarations (`def`, `abbrev`, `structure`, `inductive`) in the source. They match the lane reports.

## Clashes

None appeared, and no lane file was changed in the join.

- **`SymmetryLadderD`, used by both M3 (`MarkovConserved`) and Q3 (`GeneratorExchange`).** Before the build, a script listed every new declaration of `joined-6` against `joined-5`. The only new name in `SymmetryLadderD` is M3's `const_along_nonzero_iff_commute`. Q3 added none there: its new names are in `SymmetryLadderF` (4, `KrausConserved`) and `SymmetryLadderI` (18, `SchwarzGap`). No full name is declared in two files. Q3's `KrausConserved` and `SchwarzGap` then compiled against M3's new `MarkovConserved` and `LocksAndSpread` oleans, and the axiom file, which imports all of both lanes' files, compiled too. There was no "already declared" error.
- **P3's new names in `Becoming.SymmetryLadder` and `WeightedCourses`, and C3's modules, which `open` them.** P3 added 53 declarations in its core modules (52 in `WeightedCourses`, 1 in `SymmetryLadder`, none in `ConjugatePairing`). No last component of any of them occurs as a bare identifier in C3's three files, and no new declaration of C3 (10) shares a last component with P3's. The joint build compiled C3's modules against P3's with no warning or error.

## Statements kept

A script compared every `theorem` signature of `joined-5/` with `joined-6/` (635 before, 716 after, so 81 new: 48 core and 33 Mathlib side). None is gone. One changed, and it is stronger: `Becoming.RecurrentCore.core_reach_returns` lost its premise `hy : InCore T k y`, which is now derived inside, as lane C3 reported. Nothing outside C3's files calls it. The script showed two more differences, `MerminPeres.line_counts_odd` and `Walls.ladder_stays`. Both are artefacts of its extraction: their proofs are by equations, so the extracted text ran into the next docstring, and their statements are unchanged.

## Call check

`review/scratch/check_calls_6.py` is `check_calls_5.py` pointed at `joined-6`. It keeps the fourth part's 39 claims and the fifth part's 74, and it adds 56 claims from the four lane reports. These are "is a call of", "is its case", "derived", "through", "by" and "via" claims, plus the docstrings a report points at. It also checks two negative claims of C3 ("this one does not" go through). The table is `review/scratch/calls-table-6.md`.

- **Sixth part: 56 claims, 55 yes.** Four of the yes rows match by an opened namespace or by dot notation, and each was checked by hand. `telescope_sq` calls `telescope` under `open SymmetryLadderG (… telescope …)`, and `SymmetryLadderJ` has no `telescope` of its own. `const_along_iff_commute` calls `const_along_nonzero_iff_commute` in its own namespace. In `core_reach_returns`, `(coreFamily T k).reaches_symm` is `MapFamily.reaches_symm`, since `coreFamily : MapFamily _`. In `threeCounted_not_readings`, `pot.and_differences` is `Potential.and_differences`. The one no is `Walls.cycle_needs_commuting` against `append_right_cancel`. The wall's proof names `listScale_rightCancellative`, which is `append_right_cancel` (the script reports it as one step of indirection). So the claim holds through one step. The two negative claims are no, as claimed: `unfoldLaw_never_returns` names neither `never_returns_of_unfolds` nor `unfolds_congr_stages`.
- **Fifth part, re-run: 74 claims, 73 yes.** This is unchanged from `joined-5`. The one no is still `survives_iff_told_apart` against `OperationRoles.merged_iff_all_invariant_readings`, a claim by statement and not by proof term.
- **Fourth part, re-run: 39 claims, 28 yes, 11 no.** The counts are unchanged from `joined-5`, and the same rows are no. One row's note changed. `blind_on_open_course` reaches `revisits_within` through two steps now (`blind_from_every_step`, then `revisits_from_within`), one more than the script's one-level check follows. In `joined-5` it reached it through one.

## Axioms

- Core: the build's audit, `with_axioms: {}` for every declaration of the six modules, among them all of C3's and P3's new theorems.
- Mathlib side: `axioms/Part6Axioms.lean`, one run, log `axioms/Part6Axioms.log`, exit 0 in 35 s. It holds the 150 lines of `Part5Axioms.lean` unchanged, then 45 new lines: every new theorem of Q3 (19) and M3 (14), and 12 main new core theorems of P3, read through `RealStorage` and `ReflectionPairing`. C3's modules have no Mathlib-side importer, and the core audit covers them. It printed 195 lines:
  - 164 depend on `propext`, `Classical.choice` and `Quot.sound` only, among them all 33 new lines of Q3 and M3;
  - 31 depend on no axioms: the fifth part's 19, and P3's 12 new ones (`closure_symm_iff_dne`, `readings_iff_counted`, `threeCounted_not_readings`, `readings_of_counted`, `potential_set_iff_counted`, `readings_need_distinct`, `Potential.and_differences`, `potential_set_iff_form`, `dichotomy_gives_wem`, `Walls.append_right_cancel`, `Walls.cycle_needs_commuting`, `Walls.assoc_needed`);
  - none depends on `sorryAx`.

## Reproduce

Core (one run):
```
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-6/overlay Becoming.ConjugatePairing Becoming.WeightedCourses Becoming.SymmetryLadder Becoming.CoarserSteps Becoming.RecurrentCore Becoming.ReturnInReadings
```

`oleanpath/`, following `joined-5/RESULT.md`:

1. `oleanpath/Becoming/` keeps the 2,296 symlinks into `lean/.lake/build/lib/lean/Becoming/` (copied with `cp -R`).
2. The four regular files `oleanpath/Becoming/{ConjugatePairing,WeightedCourses,SymmetryLadder,CoarserSteps}.olean` were overwritten with copies from this build's `build_dir` (`…/overlay-f6b3da64fc7ab68a/Becoming/`), and `cmp` checked each copy. No Mathlib-side file imports `CoarserSteps`, `RecurrentCore` or `ReturnInReadings`. `CoarserSteps` is copied only so that no stale olean stays.
3. The Mathlib-side files were compiled into `oleanpath/<Name>.olean` in dependency order, each overwriting the copy taken from `joined-5/`. The run stops at the first failure, so no later file can import a stale olean:

```
J=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-6; for n in MarkovConserved GeneratorExchange OpennessStorage KrausConserved SchwarzGap LocksAndSpread TwoStateFlow StorageExists ConjugateDV ReflectionPairing RealStorage; do "$J/run-mathlib.sh" "$n"; tail -1 "$J/symmetry-ladder/runs.log" | grep -q "^$n exit 0 " || { echo "STOPPED at $n"; break; }; done
```

The axiom file was then run the same way: plain `lean`, with `joined-6/oleanpath` first in `LEAN_PATH`, through `leanq.sh`.
```
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean && J=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-6 && /Users/ren/theories/tmp/round-a-1129/leanq.sh env LEAN_PATH="$J/oleanpath:$(lake env printenv LEAN_PATH)" "$(elan which lean)" "$J/axioms/Part6Axioms.lean" > "$J/axioms/Part6Axioms.log" 2>&1
```

Lean runs used: 13, all through `leanq.sh`, one at a time: 1 core build, 11 Mathlib-side files and 1 axiom file. None failed. The call check (`python3 -I review/scratch/check_calls_6.py > review/scratch/calls-table-6.md`) runs no Lean. No full suite, core run, gate or `lake build` was run. By the brief's rules they are left to the landing.

## Doubtful

- **Fast runs.** The Mathlib-side files took 3–22 s here, against 25–730 s in `joined-5`'s logs. The machine's load average was about 7–8 during this join, against the usual 30–80. Lane Q3 saw the same speed. Every olean was rewritten with a new size where its file grew, and the logs hold the new theorems' axiom lines, so the files were elaborated.
- **P3's core modules were restored from the cache, not re-run.** Their inputs match lane P3's last passing build, so the step was restored from the shared cache, as `scratch_build.py` does. Only C3's three modules were compiled in this run.
- **Stale oleans.** The copied core oleans are tied to this `build_dir`. If the core changes, repeat steps 1–3.
- **Counts.** The Mathlib-side counts come from counting `theorem` declarations in the source, so `export` aliases are not counted.
- **Proposed wordings not made.** The lanes proposed wordings for files outside this round: the board, `review/REGISTER.md` G27, `review/LITERATURE.md` S5, and lane Q's report finding F. They are listed in their reports and were not applied.
- **The page.** `THE-LADDER.md` still carries the fourth and fifth parts' sentences that these lanes narrowed or superseded. Only its top note was changed. The retelling is still to come.
- **No reader yet** has read the four lanes' new statements, proofs or docstrings, or the `StorageExists` head written here.
