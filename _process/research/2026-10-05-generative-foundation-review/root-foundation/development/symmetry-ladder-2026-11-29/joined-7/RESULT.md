# Row SY, joined tree, seventh part (30 November 2026)

AI-written join of the two last fix-and-push lanes MQ4 and CP4 of `BRIEF-10.md`, which answered the second independent read (`review/READ-6-{math,core,X}.md`). Nothing here is landed. `joined-6/` is untouched and stays the record of the sixth part; this folder began as `cp -R joined-6 joined-7`. Lane folders untouched. No reader has read this join or the lanes' new proofs and docstrings.

## What each lane changed in this round

These paragraphs follow the lane reports (`lanes/<lane>/REPORT.md`) and the diffs against `joined-6/`. The builds below check that every statement compiles with the axioms reported, and the call check checks the reports' and docstrings' "is a call of" claims. Nothing here checks the reports' wording against the reads.

- **MQ4 (Mathlib side: `KrausConserved`, `SchwarzGap`, `LocksAndSpread`, `StorageExists`).** A conserved observable need not generate a symmetry. On the new three-state `tiltChannel` the dual map fixes the Hermitian `H = diag(0, 16/25, 1)`, which does not commute with a Kraus operator (`tilt_not_commute`). A diagonal unitary `diag u` is a symmetry exactly where `u 2 = u 0` (`tilt_covariant_diagonal_iff`). The unitary group `exp ((t * I) • H)` is a symmetry exactly where `e^{it} = 1` (`tilt_exp_covariant_iff`). So at `t = π` it is not (`wall_conserved_not_symmetry`). `SchwarzGap.exp_symmetry_state_wall` states the same wall with the missing faithful invariant state named (`tilt_no_faithful_state`). The positive side: commuting with every Kraus operator gives covariance under every `exp (c • A)` (`covariant_exp_of_commute`), and under a faithful invariant state so does being fixed (`covariant_exp_of_fixed_of_faithful_state`, a call of the first). The reader's hand computation on `wallChannel` is now Lean (`wallChannel_covariant_diagonal`, `wallChannel_covariant_exp_A3`). The `StorageExists` head now says the `Ramp` wall needs both the floor `0 ≤ φ` and infinitely many states or actions. With finitely many states and actions a storage exists exactly where no returning course gains, by cycle removal through courses that visit each state once (`storage_exists_iff_of_finite`, `exists_simple_le`, `SCourse`). Without the floor, the ramp has the signed storage `φ n = -n` (`Ramp.signed_bound`, the one-line check `joined-6`'s head left unstated). The new wall `Fan.no_storage` puts the infinity in the actions: two states, one step for each `n`. For a unital channel the stable set is where both gaps of every iterate of the dual vanish (`mem_stable_iff_iterate_gaps_of_unital`). There is a faithful invariant state of a non-unital channel with a fixed matrix that is not a scalar (`faithful_state_not_unital_not_scalar`). Four walls gained the conjunct the read asked for: the premise each refutes (`wall_fixed_not_multDomain`, `stable_faithful_wall`), the bound that holds (`telescope_le_wall`), and non-commuting (`wall_fixed_invertible_not_covariant`). The X-1 axiom file of every theorem, the citation narrowings and the four recorded items are in the report. `KrausConserved` gains three Mathlib imports, and `exp_diagonal_eq` restates Mathlib's `Matrix.exp_diagonal` with the same proof, since that module is not built here. No public name changed.
- **CP4 (core: `RecurrentCore`, `WeightedCourses`, `CoarserSteps`, `ReturnInReadings`, `SymmetryLadder`; `ConjugatePairing` unchanged).** A uniform pre-period alone is enough: where some `N` has the `N`-th iterate of every configuration return, returning is being had at every step (`returns_iff_reachable_of_returning_after`). `returns_iff_reachable_of_period` is now one call of it. The statement of the landed `Law.returns_iff_always_reachable` is proved by one call too (`returns_iff_always_reachable_as_case`); the landed theorem keeps its own proof. `pred_no_uniform_period` gains two conjuncts: every predecessor orbit returns from some step on, yet no uniform pre-period exists. The cycles of every length return everywhere with no uniform period (`Cycles.return_without_uniform_period`), so the new premise is strictly weaker. A parity context is a set of potential readings exactly where it counts no claim or two an odd number of times (`readings_iff_oddCounted`, `potential_set_iff_oddCounted`). This needs decided equality but no premise on the listing; it goes through `oddSystem` and calls `readings_iff_counted`. `readings_iff_counted` is its case by statement (`oddCounted_of_distinct`), and `readings_need_distinct` now walls the count of listings, not the law. Through a map, around a member, every reading set lies within the second form under the relation `Joined` (`readings_within_form`). Given a decider it is exactly that form and a potential set on the claims themselves (`readings_iff_form_decided`, `readings_potential_set_decided`). The form without a decider is recorded as classical. `revisits_from_within` now holds only the window by premise. `period_of_image_list`, `period_of_list` and `orbit_lasso_of_list` keep the lasso's bound on the period. `closure_symm_iff_dne` and `closure_symm_gives_dne` are universe-polymorphic, axiom-free, through `DNE.stepU` on `ULift Bool`. Removing `[DecidableEq C]` from `readings_iff_counted` is recorded with its obstacle: no axiom-free proof without it was found, and no counterexample can exist classically (argued, not stated in Lean). Docstring fixes cover `resAct_not_faithful`, the `WeightedCourses` head and `form_of_potential_set`. No public name removed or renamed.

## Every other file was identical (cmp, before the join)

Each lane copy `lanes/<lane>/joined/` was compared with `joined-6/` file by file (`os.walk` without following links, `filecmp.cmp(shallow=False)`, symlinks by `readlink`). Among source files (`.lean`, `.sh`, `.md`), the only differences are the files each lane was given:

- MQ4: `symmetry-ladder/{KrausConserved,SchwarzGap,LocksAndSpread,StorageExists}.lean`, and `run-mathlib.sh`, repointed at the lane copy (not copied);
- CP4: `overlay/Becoming/{CoarserSteps,RecurrentCore,ReturnInReadings,SymmetryLadder,WeightedCourses}.lean`, and `run-mathlib.sh`, repointed (not copied). Its `ConjugatePairing.lean` is identical to `joined-6`'s.

The other differences are build products and additions, none of them copied. MQ4 has five rebuilt oleans (`KrausConserved`, `SchwarzGap`, `LocksAndSpread`, `StorageExists`, `RealStorage`), three changed logs (`KrausConserved`, `SchwarzGap`, `StorageExists`; the other two logs are unchanged), `runs.log`, `symmetry-ladder/runs-joined-6.log`, `axioms/runs.log` and `axioms/AllAxioms.{lean,lean.names,log}`. CP4 has three changed core oleans in `oleanpath/Becoming/` (`WeightedCourses`, `SymmetryLadder`, `CoarserSteps`; its `ConjugatePairing.olean` is byte-identical to `joined-6`'s), `core-build-CP4.log` and `symmetry-ladder/runs.log`. All 2,296 symlinks in `oleanpath/Becoming/` have the same targets in every copy. `joined-6/` has no file newer than its `RESULT.md`, and no file in either lane folder is newer than this join's first build.

The nine lane files were then copied over their places in `joined-7/`, and `cmp` confirmed each copy. The logs copied from `joined-6/` were removed (`symmetry-ladder/*.log`, `core-build-6.log`, `axioms/Part6Axioms.log`, `axioms/runs.log`), so every log here is of this tree. `run-mathlib.sh` was repointed to `joined-7`. After the join, a second `cmp` of `joined-7/` against `joined-6/` found the source files differing in exactly those nine files, `run-mathlib.sh` and this file. The new files are `axioms/AllAxioms.{lean,lean.names,log}` and `core-build-7.log`, besides the logs and oleans of this tree's runs. The older axiom files (`AxiomReport`, `KrausAxioms`, `LaneQAxioms`, `PAxioms`, `Part5Axioms`, `Part6Axioms`) are kept as the earlier parts' sources and were not run here; `AllAxioms.lean` covers every theorem they list on the Mathlib side.

No file needed a fix in the join.

## Core modules (`overlay/Becoming/`): one joint scratch build

`core-build-7.log`: exit 0, `unclean: []`, every declaration of all six modules `with_axioms: {}`. The `build_dir` is `/Users/ren/.cache/becoming-lean/scratch/overlay-30415a39e1ba045b`. `ran: []`, `reused: 106`: every step, the six modules and their axiom audits, was restored from the shared cache. The inputs are byte-identical to lane CP4's last passing build (its five changed files and the unchanged `ConjugatePairing`; `cmp` of the `build_dir`'s `.lean` copies against `joined-7/overlay/` confirmed all six). So no core module was compiled in this run. Lane CP4 compiled them with these inputs: `WeightedCourses`, `SymmetryLadder` and `CoarserSteps` in its third build (`lanes/CP4/core-build-3.log`), and `RecurrentCore` and `ReturnInReadings` in its last (`lanes/CP4/joined/core-build-CP4.log`). Both builds end `unclean: []` with the counts below. No Mathlib-side change of lane MQ4 reaches the core.

| Module | Theorems (declarations), sixth part | Seventh part | Lane |
|---|---|---|---|
| `Becoming.ConjugatePairing` | 20 (26) | 20 (26) | (unchanged) |
| `Becoming.WeightedCourses` | 116 (162) | 144 (196) | CP4 |
| `Becoming.SymmetryLadder` | 56 (85) | 56 (86) | CP4 |
| `Becoming.CoarserSteps` | 30 (34) | 30 (34) | CP4 (three statements, docstrings) |
| `Becoming.RecurrentCore` | 52 (60) | 58 (67) | CP4 |
| `Becoming.ReturnInReadings` | 62 (76) | 62 (76) | CP4 (one statement, docstrings) |
| total | 336 (443) | 370 (485) | |

A scan with comments stripped found no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `extern` in any source file of this tree.

## Mathlib side (`symmetry-ladder/`): each file once, in dependency order

Every run exited 0 with no warning and no error (`symmetry-ladder/runs.log`, `<Name>.log`). Each log holds only the file's own `#print axioms` lines, all of them `propext, Classical.choice, Quot.sound` (151 lines in all, against 135 in `joined-6`). `LocksAndSpread`'s log also holds its two `#check` outputs, as in `joined-6`. The three files that import core modules (`ConjugateDV`, `ReflectionPairing`, `RealStorage`) have empty logs. This run rewrote every olean in `oleanpath/`. Each of the eleven is byte-identical to lane MQ4's copy. `RealStorage.olean` is one of them, although MQ4 built it against `joined-6`'s `WeightedCourses`: an olean holds only its own module's declarations.

| Order | File | Lane | Theorems, sixth → seventh | Other declarations | Imports from this tree | Seconds |
|---|---|---|---|---|---|---|
| 1 | `MarkovConserved` | (unchanged) | 18 → 18 | 5 | – | 50 |
| 2 | `GeneratorExchange` | (unchanged) | 34 → 34 | 10 | – | 22 |
| 3 | `OpennessStorage` | (unchanged) | 28 → 28 | 5 | `MarkovConserved` | 36 |
| 4 | `KrausConserved` | MQ4 | 34 → 55 | 13 → 20 | `GeneratorExchange`, `MarkovConserved` | 45 |
| 5 | `SchwarzGap` | MQ4 | 105 → 111 | 17 → 21 | `KrausConserved`, `OpennessStorage` (and landed `Becoming.Kernel.Enriched`) | 32 |
| 6 | `LocksAndSpread` | MQ4 | 100 → 100 | 26 | `MarkovConserved`, `OpennessStorage` | 32 |
| 7 | `TwoStateFlow` | (unchanged) | 32 → 32 | 4 | – | 37 |
| 8 | `StorageExists` | MQ4 | 12 → 21 | 6 → 9 | – | 23 |
| 9 | `ConjugateDV` | (unchanged) | 9 → 9 | 6 | core `ConjugatePairing` | 71 |
| 10 | `ReflectionPairing` | (unchanged) | 1 → 1 | 2 | `GeneratorExchange`, core `SymmetryLadder` (CP4) | 69 |
| 11 | `RealStorage` | (unchanged) | 7 → 7 | 1 | `StorageExists` (MQ4), core `WeightedCourses` (CP4) | 15 |
| | total | | 380 → 416 | 95 → 109 | | |

The counts are of `theorem` declarations and of other declarations (`def`, `abbrev`, `structure`, `inductive`) in the source; the theorem counts match the lane report and the axiom script's own count. `KrausConserved` now also imports `Mathlib.Topology.Instances.Matrix`, `Mathlib.Analysis.SpecialFunctions.Exponential` and `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`.

## Clashes

None appeared, and no lane file was changed in the join.

- **Before the build**, a script listed every declaration of `joined-7` against `joined-6`: 918 before, 1,010 after, none gone, and no full name declared in two files. The 92 new ones are in `KrausConserved` (28), `SchwarzGap` (10), `StorageExists` (12), `WeightedCourses` (34), `RecurrentCore` (7) and `SymmetryLadder` (1). The only new last component that also names a declaration in another file is `Becoming.RecurrentCore.Cycles.law`, against `Becoming.SymmetryLadder.Cycle3.law` and `Merge3.law`. It sits in its own namespace `Cycles`, so `ReturnInReadings`, which opens both, reaches it only as `Cycles.law`.
- **`RealStorage`, the one file that imports both lanes' work** (MQ4's `StorageExists` and CP4's `WeightedCourses`, and it opens `SymmetryLadderLaneE` and `Becoming.WeightedCourses`). Neither lane built it against the other's change. No new name of either lane shares a last component with a new name of the other. It compiled here against both, with an empty log (no warning, no error).
- **`ReflectionPairing`** (CP4's `SymmetryLadder` with the unchanged `GeneratorExchange`) and **`ConjugateDV`** (the unchanged `ConjugatePairing`) compiled as in lane CP4.

## Statements kept

A script compared every `theorem` signature of `joined-6/` with `joined-7/`: 716 before and 786 after, so 70 new (34 core, 36 Mathlib side). None is gone. Eleven changed, and each is stronger, as the lanes reported:

- by an added conjunct: `CoarserSteps.{period_of_image_list, period_of_list}` (`p ≤ l.length`), `CoarserSteps.orbit_lasso_of_list` (`q + 1 ≤ l.length`), `RecurrentCore.pred_no_uniform_period` (two), `WeightedCourses.readings_need_distinct` (two), `SymmetryLadderF.wall_fixed_invertible_not_covariant`, `SymmetryLadderI.{wall_fixed_not_multDomain, stable_faithful_wall}`, `SymmetryLadderJ.telescope_le_wall` (two);
- by a weaker premise: `ReturnInReadings.revisits_from_within` holds only the window (`∀ n, n ≤ l.length → g (N + n) ∈ l` for `∀ n, g n ∈ l`), and `N` now comes before `held`; its one caller, `blind_from_every_step`, was adjusted in the lane;
- by universe: `SymmetryLadder.{closure_symm_gives_dne, closure_symm_iff_dne}` quantify over `Type u` for `Type`; the old form is the case `u = 0`.

## Call check

`review/scratch/check_calls_7.py` is `check_calls_6.py` pointed at `joined-7`. It keeps the fourth part's 39 claims, the fifth part's 74, the sixth part's 56 and its two negative claims, all unchanged. It adds 51 claims from the two lane reports and from the docstrings of the theorems they name ("a call of", "through", "by", "its case", "applies", "derived"), one more negative claim, one "no other theorem calls it" claim, and three claims made by statement only. The table is `review/scratch/calls-table-7.md`. Run unchanged against `joined-6`, `check_calls_6.py` still reproduces `calls-table-6.md` byte for byte.

- **Seventh part: 51 claims, 51 yes.** Two of the yes rows match by dot notation, and both were checked by hand: in `storage_exists_iff_of_finite`, `sc.extract_le` is `SCourse.extract_le`, and in `exists_simple_le`, `sc.split_at` is `SCourse.split_at`, since `sc : SCourse …` in both.
- **Negative claims: 3, all no, as claimed.** `gaps_sum_tendsto_spread` does not name `avgPow_spread_tendsto_zero` (MQ4), and `unfoldLaw_never_returns` names neither `never_returns_of_unfolds` nor `unfolds_congr_stages` (C3, re-run). No proof in any file of `joined-7` names `avgPow_spread_tendsto_zero`, so "No other theorem here calls it" holds, and more widely than the docstring says.
- **By statement only (3 rows).** The script checks only which way the proofs go. `readings_iff_oddCounted` calls `readings_iff_counted`, so `readings_iff_counted` is the special case by statement only, as CP4 says. `returns_iff_always_reachable_as_case` does not name the landed `Law.returns_iff_always_reachable`, and its statement is the landed one letter for letter (checked by hand against `Becoming/Attraction.lean`, line 362). `revisits_from_within` calls the landed `revisits_within`, so "`revisits_within` is its case `N = 0`" is by statement, as its docstring says ("up to `0 + n = n`").
- **Sixth part, re-run: 56 claims, 54 yes, 2 no (one more no than in `joined-6`).** The new no is C3's docstring claim that `returns_iff_reachable_of_period` goes through `inCore_iff_reachable`. CP4 rewrote that proof as one call of `returns_iff_reachable_of_returning_after`, with `coarser_inCore` and `inCore_iff_returns` giving its premise, and replaced the docstring. No docstring in `joined-7` and no line of `THE-LADDER.md` still makes the old claim. So the row records a claim superseded by this round, not a wrong sentence. The other no is unchanged from `joined-6`: `Walls.cycle_needs_commuting` against `append_right_cancel`, which holds through one step (`listScale_rightCancellative`).
- **Fifth part, re-run: 74 claims, 73 yes. Fourth part, re-run: 39 claims, 28 yes, 11 no.** Both are unchanged from `joined-6`, with the same rows no.

## Axioms

- **Core:** the build's audit, `with_axioms: {}` for every declaration of the six modules (370 theorems, 485 declarations), among them all of CP4's new and changed theorems.
- **Mathlib side: every theorem, none selected.** This replaces the earlier parts' axiom files, which printed a selection. `axioms/AllAxioms.lean` was generated by `lanes/MQ4/scripts/gen_all_axioms.py`, which was read first. The script takes every `theorem` at column 0 outside comments in the eleven files, tracks `namespace` and `section`, rejects `private` theorems and duplicate full names, and compares its count with a raw count of `theorem` tokens; both are 416. No file has an indented `theorem` or a `lemma`. Its `.names` file and every `#print axioms` line are byte-identical to lane MQ4's, since the eleven sources are. It was run once: exit 0 in 32 s, log `axioms/AllAxioms.log`, `axioms/runs.log`. The log has 416 lines, one for each of the 416 names, none missing, no error and no warning. The result:
  - **414** depend on exactly `propext`, `Classical.choice` and `Quot.sound`;
  - **2** depend on fewer, and both on none at all (`SymmetryLadderD.reflect_keep_iff_commute`, `SymmetryLadderD.reflect_keep_of_keep`, in `GeneratorExchange`); none depends on just one or two of the three;
  - **0** depend on any other axiom;
  - **0** depend on `sorryAx`.

  The sorted log has the same lines as lane MQ4's `AllAxioms.log`. Core theorems read through `ConjugateDV`, `ReflectionPairing` and `RealStorage` are not in this file; the core audit covers them.

## Reproduce

Core (one run):
```
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-7/overlay Becoming.ConjugatePairing Becoming.WeightedCourses Becoming.SymmetryLadder Becoming.CoarserSteps Becoming.RecurrentCore Becoming.ReturnInReadings
```

`oleanpath/`, following `joined-6/RESULT.md`:

1. `oleanpath/Becoming/` keeps the 2,296 symlinks into `lean/.lake/build/lib/lean/Becoming/` (copied with `cp -R`).
2. The four regular files `oleanpath/Becoming/{ConjugatePairing,WeightedCourses,SymmetryLadder,CoarserSteps}.olean` were overwritten with copies from this build's `build_dir` (`…/overlay-30415a39e1ba045b/Becoming/`), and `cmp` checked each copy. Each is also byte-identical to lane CP4's copy. No Mathlib-side file imports `CoarserSteps`, `RecurrentCore` or `ReturnInReadings`; `CoarserSteps` is copied only so that no stale olean stays.
3. The Mathlib-side files were compiled into `oleanpath/<Name>.olean` in dependency order, each overwriting the copy taken from `joined-6/`. The loop stops at the first failure, so no later file can import a stale olean:

```
J=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-7; for n in MarkovConserved GeneratorExchange OpennessStorage KrausConserved SchwarzGap LocksAndSpread TwoStateFlow StorageExists ConjugateDV ReflectionPairing RealStorage; do "$J/run-mathlib.sh" "$n"; tail -1 "$J/symmetry-ladder/runs.log" | grep -q "^$n exit 0 " || { echo "STOPPED at $n"; break; }; done
```

The axiom file was generated by lane MQ4's script, unchanged, and then run the same way: plain `lean`, with `joined-7/oleanpath` first in `LEAN_PATH`, through `leanq.sh`. Only its module comment was edited after generation, to name this tree (the script writes lane MQ4's path into it).
```
cd /Users/ren/theories/tmp/symmetry-ladder-2026-11-29 && python3 -I lanes/MQ4/scripts/gen_all_axioms.py gen joined-7/symmetry-ladder joined-7/axioms/AllAxioms.lean
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean && J=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-7 && /Users/ren/theories/tmp/round-a-1129/leanq.sh env LEAN_PATH="$J/oleanpath:$(lake env printenv LEAN_PATH)" "$(elan which lean)" "$J/axioms/AllAxioms.lean" > "$J/axioms/AllAxioms.log" 2>&1
cd /Users/ren/theories/tmp/symmetry-ladder-2026-11-29 && python3 -I lanes/MQ4/scripts/gen_all_axioms.py count joined-7/axioms/AllAxioms.lean.names joined-7/axioms/AllAxioms.log
```

The call check (`cd review/scratch && python3 -I check_calls_7.py > calls-table-7.md`) and the cmp, declaration and signature listings run no Lean. The last three were one-off scripts in the session's scratch space, not kept here; what they found is above.

Lean runs used: 13, all through `leanq.sh`, one at a time: 1 core build, 11 Mathlib-side files and 1 axiom file. None failed, and no fix was needed. No full suite, core run, gate or `lake build` was run. By the brief's rules they are left to the landing.

## Doubtful

- **The core was restored from the cache, not compiled here.** Every input matches lane CP4's passing builds, so `scratch_build.py` restored every step, the audits too (`ran: []`). The cache is keyed by content, as in `joined-6`, where three modules were restored the same way. A recompile would need the cache entries cleared, which this join did not do.
- **`RealStorage` is the one cross-lane meeting point,** and it compiled here for the first time against both lanes' changes. Its olean is byte-identical to the one MQ4 built against `joined-6`'s `WeightedCourses`. No other file imports work of both lanes.
- **Speed.** The Mathlib-side runs took 15–71 s at load averages of about 9–19. `ConjugateDV` (71 s) and `ReflectionPairing` (69 s) were the slowest, though both are small; queue waiting or load is the likely cause, not checked.
- **The superseded call claim.** The sixth part's table counted `returns_iff_reachable_of_period` through `inCore_iff_reachable` as yes; it is now no, because CP4 changed the proof (above). `joined-6/RESULT.md` and `lanes/C3/REPORT.md` keep the old sentence as the record of the sixth part.
- **Claims argued, not stated in Lean,** stay as the lanes marked them: that no counterexample without `[DecidableEq C]` can exist classically, that classically a decider for `readings_iff_form_decided` always exists, the two-state witness's fixed set (MQ4 4), and Choi's characterization beyond one step.
- **Counts.** The Mathlib-side counts come from the source, so `export` aliases are not counted; the core counts are the build audit's.
- **Proposed wordings not made.** CP4 item 7 proposes a wording for `lanes/P3/REPORT.md`, and MQ4 narrows Arias–Gheondea–Gudder against `review/LITERATURE.md` S5 without editing it. Neither file was edited here.
- **The page.** `THE-LADDER.md` still carries sentences of the fourth to sixth parts that these lanes narrowed or superseded. Only its top note was changed. The retelling is still to come.
- **No reader yet** has read the two lanes' new statements, proofs or docstrings.
