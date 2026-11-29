# Row SY, joined tree (29 November 2026)

AI-written join of lanes A–E; nothing here is landed. Lane folders and the draft are untouched.

## Core modules (`overlay/Becoming/`), last joint scratch build (`core-build-1.log`)

`unclean: []`, no warning, no error, every module `with_axioms: {}`.

| Module | Imports (new) | Theorems | Declarations |
|---|---|---|---|
| `Becoming.ConjugatePairing` | Init only | 11 | 16 |
| `Becoming.WeightedCourses` | `Kernel.DissipativeOpen`, `Gluing` (no longer `SymmetryLadder`) | 44 | 62 |
| `Becoming.SymmetryLadder` | adds `ConjugatePairing`, `WeightedCourses` | 43 | 64 |
| `Becoming.CoarserSteps` | `SymmetryLadder` (lane B, unchanged) | 22 | 26 |

`Becoming.KeptConjugate` is gone as a module.

What changed:

- **SymmetryLadder section 0.** It now holds lane C's `kept_conj`, `unseen_conj`, `conj_iff_kept` and `conj'_iff_unseen`. `kept_unseen_kept` is proved by `ConjugatePairing.triconj_le_both`, which is `triconj` plus `conj_unique`. The direct proof is gone. Lane C's `kept_unseen_kept_of_triconj` is dropped because it is now `kept_unseen_kept` itself.
- **SymmetryLadder section 4.** `Storage`, `Course` and `Conserving` are now definitions equal to `WeightedCourses.Storage/Course/Conserving` at `natOrderedScale`.
  - These eight are one-line calls of the general theorems, with no second proof: `Storage.course`, `Storage.cycle`, `no_storage_of_gaining_cycle`, `conserving_of_two_way`, `Conserving.course`, `Conserving.same_net`, `dissipative_is_storage`, `Storage.pullback`.
  - `closed_iff_storage_cost` has no general form (its cost is the 0/1 natural number), so it keeps its own proof.
- **WeightedCourses.** Gained two general theorems, `dissipative_is_storage` (any scale) and `Storage.pullback` (any scale). It also gained the Nat instance `natAntisymmetric`, next to the existing `natAddLaws`. Its `ofNatCourse`, `nat_course`, `nat_cycle` and `nat_no_storage_of_gaining_cycle` are gone, because SymmetryLadder now derives from it rather than the reverse. That is 45 − 4 + 3 = 44 theorems.
- All three head comments are rewritten to say what each module now proves.

## The draft's 39 theorems

All 39 statements are textually unchanged, and none is renamed or gone. This was checked by comparing each signature in the draft with the joined file.

`unseen_iff_kept, unseen_antitone, kept_antitone, unseen_kept_extensive, kept_unseen_extensive, kept_unseen_kept (new proof), unseen_thrice, unseen_by_invariants_iff, entails_iff_within_kernel, outside_kernel_of_step, not_entails_of_kernel, closed_not_of_symm, closed_not_of_closure_symm, closed_iff_of_symm, closure_symm_unrefuted, OneWay.breaks, MapFamily.reaches_refl, MapFamily.reaches_trans, MapFamily.reaches_symm, Merging.not_symm, reaches_step, symm_of_complete_reading, fibreConsistent_of_symmetry, reduced_law_of_symmetry, GeneratorPairing.noether, triple_commutant, commuting_maps_thrice, Merge3.conserved_without_symmetry, Merge3.lumped_without_symmetry, Cycle3.symmetry_without_conserved, Storage.course*, Storage.cycle*, no_storage_of_gaining_cycle*, conserving_of_two_way*, Conserving.course*, Conserving.same_net*, closed_iff_storage_cost, dissipative_is_storage*, Storage.pullback*` (* = now a call of `WeightedCourses`).

One change outside the theorems: `SymmetryLadder.Course` is now a `def`, not an `inductive`. So `SymmetryLadder.Course.nil` and `.cons` no longer exist; their constructors are `WeightedCourses.Course.nil` and `.cons`. Nothing in the joined tree used them.

## Mathlib side (`symmetry-ladder/`)

Each file was run once in its final form. Every run exited 0 with an empty log (`runs.log`, `<Name>.log`).

| File | Theorems |
|---|---|
| `ConjugateDV` | 7 |
| `GeneratorExchange` | 14 |
| `MarkovConserved` | 4 |
| `StorageExists` | 12 |
| `TwoStateFlow` | 14 |
| `ReflectionPairing` (new) | 1 theorem + 1 def |
| `RealStorage` (new) | 7 |

The axiom report (`axioms/AxiomReport.log`) shows only `propext, Classical.choice, Quot.sound` for the linking theorems. `SymmetryLadder.kept_unseen_kept` and `Conserving.same_net` depend on no axioms.

- **2a: went through.** `reflectionPairing : GeneratorPairing (Reflection n) (Reflection n)` on `{A : Matrix n n ℂ // A * A = 1 ∧ Aᴴ = A}`. It has `gen` the identity and `keeps A B := A*B*A = B`. Its `exchange` is lane D's `SymmetryLadderD.reflections_keep_mutually`, imported from GeneratorExchange's olean, not restated. The exchange uses only `A * A = 1`.
- **2b: went through.**
  - The scale is `realScale := OperationalSpace.realOrderedScale.toKernelScale`, the landed one.
  - `isStorage_iff`: lane E's `IsStorage` is equivalent to nonnegativity together with `WeightedCourses.Storage realScale ⟨step⟩ 0 s`.
  - `toWeighted`: every lane E course is a weighted course with total 0 given and its supply taken.
  - Lane E's course bound and nonnegative cycle are proved again by calling `WeightedCourses.Storage.course` and `.cycle` (`course_by_weighted`, `cycle_nonneg_by_weighted`).

## Reproduce

Core:
```
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined/overlay Becoming.ConjugatePairing Becoming.WeightedCourses Becoming.SymmetryLadder Becoming.CoarserSteps
```
This build printed `build_dir` `/Users/ren/.cache/becoming-lean/scratch/overlay-e47320308addb283`.

Mathlib side, following lane C's recipe:

1. `joined/oleanpath/Becoming/` holds a symlink for each entry of `lean/.lake/build/lib/lean/Becoming/`.
2. Copies of the four new core oleans from that `build_dir` replace their symlinks.
3. Lane files are compiled to `joined/oleanpath/<Name>.olean` (`-R joined/symmetry-ladder -o ...`), so that later files can import them.

Then run:
```
/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined/run-mathlib.sh GeneratorExchange StorageExists ReflectionPairing RealStorage ConjugateDV MarkovConserved TwoStateFlow
```
The script puts `joined/oleanpath` first in `LEAN_PATH`, then `lake env printenv LEAN_PATH`, and runs plain `$(elan which lean)` through `leanq.sh`. `axioms/AxiomReport.lean` is run the same way.

Lean runs used: 9 (1 core, 7 Mathlib-side, 1 axiom report).

## Doubtful

- **Stale oleans.** The copied core oleans are tied to this `build_dir`. If the core changes, repeat steps 1–2.
- **Run times.** The Mathlib-side runs took 4–20 s, which is fast. Logs were empty and oleans were written, so they did compile.
- **Scope of the axiom report.** It covers the new links and two core theorems, not every Mathlib-side theorem. The lane files' own reports stand in their lane logs.
- **Course is not a separate inductive any more.** Making `Course` a definition is a choice. The alternative was to keep the Nat inductive and transfer it with `ofNatCourse`, as lane A did. I chose the definition so that only one inductive remains.

## Third part (lanes F, G, H)

Joined: `lanes/H/overlay/Becoming/RecurrentCore.lean` to `overlay/Becoming/`, unchanged; `lanes/F/KrausConserved.lean` to `symmetry-ladder/`, unchanged; `lanes/G/OpennessStorage.lean` to `symmetry-ladder/`, then edited. Lane folders untouched.

`OpennessStorage` in the joined tree:

- Imports `MarkovConserved` and uses its `avg`, `Stochastic`, `gambler`, `position` and `gambler_stochastic` (`open SymmetryLadderD (…)`); its own copies are gone. `position_conserved` is now `harmonic_not_constant_along_steps.1`. Every theorem statement of lane G is textually unchanged.
- New: `gap_zero_by_markov` (G's gap is the sum of `SymmetryLadderD.spread_eq_zero`, by a call of it); `square_fixed_iff_gap_zero` (rows summing to one, `P f = f`: `P f² = f²` everywhere iff the gap is zero everywhere, from `avg_sq_of_conserved`); `gap_zero_iff_const_along` (nonnegative entries: gap zero everywhere iff `f j = f i` whenever `0 < P i j`); `conserved_and_square_iff_by_gap` (the statement of `SymmetryLadderD.conserved_and_square_iff` proved from the two).
- What this achieves: one definition of the chain, the averaging and the sum of squares across the second part and lane G, and the second part's theorem as a call of G's identity. Not achieved: one lemma for the expansion. `MarkovConserved` was not edited, so `spread_eq_zero` keeps its inner expansion beside G's `gap_eq`, and `conserved_and_square_iff` keeps its direct proof. Not joined: F's `commutator_sum_sq` at the classical channel to G's gap.

Runs (4):

```
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined/overlay Becoming.ConjugatePairing Becoming.WeightedCourses Becoming.SymmetryLadder Becoming.CoarserSteps Becoming.RecurrentCore
/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined/run-mathlib.sh KrausConserved OpennessStorage
```

then `axioms/KrausAxioms.lean` (lane F's `Axioms.lean`, copied) with plain `lean` and `joined/oleanpath` first in `LEAN_PATH`.

- Core (`core-build-2.log`): `unclean: []`, every module `with_axioms: {}`; `ConjugatePairing` 11 (16), `WeightedCourses` 44 (62), `SymmetryLadder` 43 (64), `CoarserSteps` 22 (26), `RecurrentCore` 22 (26). `ran: []`: all reused, each file identical to one built before. `build_dir` unchanged (`overlay-e47320308addb283`).
- `KrausConserved`: exit 0, empty log, 22 theorems; `axioms/KrausAxioms.log`: `propext, Classical.choice, Quot.sound` for its eight main theorems. Olean at `oleanpath/KrausConserved.olean`.
- `OpennessStorage`: exit 0, no warning, 23 theorems; its log prints `propext, Classical.choice, Quot.sound` for its eight main theorems and the three join theorems. Olean at `oleanpath/OpennessStorage.olean`.

## Fourth part (lanes I, J, K)

Joined, each file unchanged (byte-identical copies; no path needed adjusting): `lanes/K/overlay/Becoming/ReturnInReadings.lean` to `overlay/Becoming/`; `lanes/I/SchwarzGap.lean` and `lanes/J/LocksAndSpread.lean` to `symmetry-ladder/`. Lane K's other five overlay files were already identical to the joined ones. Lane folders untouched. The two Mathlib-side files import only Mathlib and the joined oleans `KrausConserved`, `OpennessStorage`, `MarkovConserved` (no unlanded core module), so `run-mathlib.sh` takes them as they are.

Runs (3):

```
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined/overlay Becoming.ConjugatePairing Becoming.WeightedCourses Becoming.SymmetryLadder Becoming.CoarserSteps Becoming.RecurrentCore Becoming.ReturnInReadings
/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined/run-mathlib.sh SchwarzGap LocksAndSpread
```

- Core (`core-build-3.log`): exit 0, `unclean: []`, every module `with_axioms: {}`; `ConjugatePairing` 11 (16), `WeightedCourses` 44 (62), `SymmetryLadder` 43 (64), `CoarserSteps` 22 (26), `RecurrentCore` 22 (26), `ReturnInReadings` 40 (47). `ran: []`, `reused: 106`: every file is identical to one built before (`ReturnInReadings` in lane K's last build, `build-5.log`, which ran it with the same counts). `build_dir` unchanged (`overlay-e47320308addb283`). No `ReturnInReadings` olean was copied into `oleanpath/`, since no Mathlib-side file imports it.
- `SchwarzGap`: exit 0, 18 s, no warning or error; 45 theorems. Its log prints `propext, Classical.choice, Quot.sound` for its 14 printed theorems (`intertwine_sum_sq`, `gap_eq_sum_sq`, `gap_psd`, `commutator_sum_sq_by_intertwine`, `gap_eq_zero_iff`, `adjoint_mul_of_gap_zero`, `zeroGap`, `classical_gap_of_conserved`, `conj_gap_zero`, `ampDamp_gap_zero_iff`, `ampDamp_two_sided_iff`, `zeroGap_iterates_stabilize`, `faithful_of_unital`, `shift_wall`). Olean at `oleanpath/SchwarzGap.olean`.
- `LocksAndSpread`: exit 0, 13 s, no warning or error; 43 theorems. Its log prints `propext, Classical.choice, Quot.sound` for its 16 printed theorems (the lock law and its case, closed classes, `spread_unique` both forms, the limits (a), (b), (c) and `sum_conserved`, `conserved_eq_sum`). Olean at `oleanpath/LocksAndSpread.olean`.

Theorem counts of the Mathlib-side files are by counting `theorem` declarations in the source. The fourth part has not been read by an independent reader.

### Fourth part, after the reader (READ-4.md)

`overlay/Becoming/ReturnInReadings.lean` now differs from lane K's copy. Added, no existing statement changed: `Tuple`, `allTuples`, `readAll` (definitions), `allTuples_all`, `readAll_same`, and `family_blind_on_open_course`: along a course none of whose iterates returns, any list `qs` of readings into a space a list holds has two different stages read alike by every reading of `qs`, by a call of `blind_on_open_course` at `readAll qs` into `Tuple Q qs.length`. `two_readings_blind` stays as is (two readings into two spaces). Doc comments: "a finite family is blind too" now says "a pair of readings" for `two_readings_blind` (reader's finding 12).

Run (1), the same joint build command as above, log `core-build-4.log`: exit 0, `unclean: []`, every module `with_axioms: {}`, `ran: [Becoming.ReturnInReadings]`, the other five reused with the counts above; `ReturnInReadings` 43 theorems (53 declarations). Fourth part total: 4 Lean runs. The page's fourth part has been read by one reader (12 findings, all applied); the corrected form is unread.
