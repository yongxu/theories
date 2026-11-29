# Row SY, joined tree, fifth part (29 November 2026)

AI-written join of the four push lanes Q, M, C2 and P of `BRIEF-6.md` (the statement review's register, `review/REGISTER.md`, section 2). Nothing here is landed. `joined/` is untouched and stays the record of the fourth part; this folder began as `cp -R joined joined-5`. Lane folders untouched. No reader has read this join or the lanes' new proofs and docstrings.

## What each lane pushed

- **Q (quantum, Mathlib side):** faithfulness of the dual map is exactly `Φ(1)` positive definite (`dualFaithful_iff_posDef`); the zero-gap chain is constant from step `n²` by a call of the kernel's `Kernel.Enriched.antitone_chain_stabilizes`, and under faithfulness the map is an automorphism of the stable algebra (`stableAut`); under a faithful invariant state, fixed means commuting with every Kraus operator (`fixed_iff_commute_of_faithful_state`); the multiplicative domain is a star subalgebra; the amplitude-damping symmetry holds for the whole family; walls for each premise; rows pushed 8, wall 1, derived 2; G27's necessity recorded.
- **M (finite chains, Mathlib side):** one `gap` and one expansion in `MarkovConserved`; Baez–Fong Theorem 3 at a finite state space (`baezFong_thm3`); the summed gaps converge for every chain, their limit given by closed classes (`gaps_sum_tendsto`, `gaps_sum_tendsto_classes`); conserved readings are the assignments of a value to each closed class (`conserved_eq_sum_classes`); the coarsening law for every two-state chain (`tv_coarsen_iter_gen`); 11 walls; rows pushed 4, derived 3, wall 1.
- **C2 (core of a determined law, core):** an idempotent scale exists exactly where some `N + K` steps land where `N` do (`idempotent_scale_iff`); the core is the configurations reachable at every step count (`inCore_iff_reachable`); the core law's inverse and the residue group `residueGroup` acting on the core (`resAct`); blindness from every step (`blind_from_every_step`, with `Law.present_forgets`'s statement as a case); `erased_iff_all_conserved`; walls for every premise and a reading showing the reduced law is needed (`reduced_law_needed`); rows pushed 9, walls 2, derived 4; G22(b) and the group of maps recorded.
- **P (pairing, potentials, symmetry, core and one Mathlib-side file):** `biconj_le_both`, so the truth-valued and the Donsker–Varadhan instance share three laws (uniqueness, `triconj_le_both`, `biconj_le_both`); `KL** = KL` and `Λ** = Λ`; Mermin–Peres for every line, as a case of `oddCount_not_readings`; the labelled cycle has a potential exactly where its polarity is even (`exists_potential_iff`); `closure_symm_gives_dne` (the double negation of `closure_symm_unrefuted` is the end of the axiom-free form); `MapFamily.reaches_symm_iff`; `closed_iff_storage_levels` at any scale; walls for the premises of the course laws and fibre consistency; rows pushed 5, walls 3, derived 2.

## Every other file was identical (cmp, before the join)

Each lane copy `lanes/<lane>/joined/` was compared with `joined/` file by file with `cmp` (and symlink targets with `readlink`). Among source files (`.lean`, `.sh`, `.md`), the only differences are exactly the files each lane was given:

- Q: `symmetry-ladder/{GeneratorExchange,KrausConserved,SchwarzGap}.lean`;
- M: `symmetry-ladder/{MarkovConserved,OpennessStorage,LocksAndSpread,TwoStateFlow}.lean`;
- C2: `overlay/Becoming/{CoarserSteps,RecurrentCore,ReturnInReadings}.lean`;
- P: `overlay/Becoming/{ConjugatePairing,WeightedCourses,SymmetryLadder}.lean`, `symmetry-ladder/ConjugateDV.lean`.

The other differences are build products and additions, none copied: rebuilt oleans and logs (Q: three oleans; M: six oleans, among them `KrausConserved` and `SchwarzGap`, recompiled unchanged against M's oleans; P: the four core oleans, `ConjugateDV`, `RealStorage`), `runs.log`, and new files (Q: `axioms/LaneQAxioms.{lean,log}`; M: `run-mathlib-M.sh`; P: `axioms/PAxioms.{lean,log}`, `core-build-P1–P5.log`, `runs-P.log`). All 2,296 symlinks in `oleanpath/Becoming/` have the same targets in every copy.

The fourteen lane files were then copied over their places in `joined-5/`, with `LaneQAxioms.lean` and `PAxioms.lean` into `axioms/`. The logs copied from `joined/` were removed from `joined-5/`, so every log here is of this tree. `run-mathlib.sh` was repointed to `joined-5`.

## Core modules (`overlay/Becoming/`): one joint scratch build

`core-build-5.log`: exit 0, `unclean: []`, every module `with_axioms: {}`; `build_dir` `/Users/ren/.cache/becoming-lean/scratch/overlay-71768f548271f810`. `ran`: the three C2 modules (and their audits); `reused: 100`, among them P's three modules, identical to lane P's last build. So C2's modules compile against P's `SymmetryLadder`.

| Module | Theorems (declarations), fourth part | Fifth part | Lane |
|---|---|---|---|
| `Becoming.ConjugatePairing` | 11 (16) | 20 (26) | P |
| `Becoming.WeightedCourses` | 44 (62) | 79 (110) | P |
| `Becoming.SymmetryLadder` | 43 (64) | 55 (84) | P |
| `Becoming.CoarserSteps` | 22 (26) | 30 (34) | C2 |
| `Becoming.RecurrentCore` | 22 (26) | 45 (53) | C2 |
| `Becoming.ReturnInReadings` | 43 (53) | 59 (73) | C2 |
| total | 185 (247) | 288 (380) | |

No `sorry`, no `axiom` in any source file (checked by a scan with comments stripped).

## Mathlib side (`symmetry-ladder/`): each file once, in dependency order

Every run exited 0, with no warning and no error (`symmetry-ladder/runs.log`, `<Name>.log`). Each log holds only the file's own `#print axioms` lines, all `propext, Classical.choice, Quot.sound`. `LocksAndSpread` also prints two `#check` lines, which show `SymmetryLadderJ.eq_zero_of_reach_set` and `.succ_eq_of_local_max` resolving to the `SymmetryLadderG` versions. Every olean in `oleanpath/` was rewritten by this run (timestamps 23:08–23:44).

| Order | File | Lane | Theorems, fourth → fifth | Other declarations | Imports from this tree | Seconds |
|---|---|---|---|---|---|---|
| 1 | `MarkovConserved` | M | 4 → 17 | 5 | – | 107 |
| 2 | `GeneratorExchange` | Q | 14 → 34 | 10 | – | 130 |
| 3 | `OpennessStorage` | M | 23 → 28 | 5 | `MarkovConserved` | 190 |
| 4 | `KrausConserved` | Q | 22 → 30 | 13 | `GeneratorExchange`, `MarkovConserved` | 78 |
| 5 | `SchwarzGap` | Q | 45 → 90 | 14 | `KrausConserved`, `OpennessStorage` (and landed `Becoming.Kernel.Enriched`) | 248 |
| 6 | `LocksAndSpread` | M | 43 → 91 | 21 | `MarkovConserved`, `OpennessStorage` | 132 |
| 7 | `TwoStateFlow` | M | 14 → 28 | 4 | – | 110 |
| 8 | `StorageExists` | (unchanged) | 12 | 6 | – | 243 |
| 9 | `ConjugateDV` | P | 7 → 9 | 6 | core `ConjugatePairing` | 730 (most of it waiting for a queue slot) |
| 10 | `ReflectionPairing` | (unchanged) | 1 | 2 | `GeneratorExchange`, core `SymmetryLadder` | 25 |
| 11 | `RealStorage` | (unchanged) | 7 | 1 | `StorageExists`, core `WeightedCourses` | 228 |
| | total | | 192 → 347 | 87 | | |

The counts are of `theorem` declarations and of other declarations (`def`, `abbrev`, `structure`, `inductive`) in the source, and they match the lane reports.

## Clashes

None appeared, and no file was changed after the lane copies were taken.

- **P's new names in `Becoming.SymmetryLadder`, and C2's modules, which `open` it.** Before the build, a script listed P's 78 new declarations in its three core modules (10 in `ConjugatePairing`, 48 in `WeightedCourses`, 20 in `SymmetryLadder`), among them the names and the four namespaces the brief lists. It found none of them used, by any suffix, as an identifier in C2's three files. The only hits are single components inside the new namespaces (`AllMaps.family`, `DNE.step`, `FibreWalls.next`, `OneSided.keeps`, `Walls.second`), which an `open Becoming.SymmetryLadder` exposes only with their namespace prefix. None of C2's new declarations shares a last component with P's. The joint build then compiled C2's three modules against P's `SymmetryLadder` with no warning or error.
- **`SymmetryLadderD`, used by both M (`MarkovConserved`) and Q (`GeneratorExchange`).** `KrausConserved` imports both files, and `SchwarzGap` and the axiom file import all of M's and Q's files. Each compiled with no "already declared" error, so the two lanes' new `SymmetryLadderD` names are disjoint, as lane Q reported.

## Statements kept

A script compared every `theorem` signature of `joined/` with `joined-5/` (377 before, 635 after). None is gone and none changed, except:

- three textual differences in `LocksAndSpread` (`SymmetryLadderG.swap2` now written `swap2` through `open`, the same constant), as lane M reported;
- `SymmetryLadderI.intertwine_sum_sq` moved from `SchwarzGap` to `KrausConserved`, with the same full name and statement, its binders now written out instead of taken from `variable`;
- six names now resolved through `export` instead of declared in place: `SymmetryLadderG.gap_eq` (to `SymmetryLadderD.gap_eq`) and `SymmetryLadderJ.{succ_eq_of_local_max, le_zero_of_reach_set, eq_zero_of_reach_set, eq_of_agree_reach_set, absorbing_off}` (to the `SymmetryLadderG` versions). The target statements are textually the old ones, and `LocksAndSpread`'s log shows two of the old names resolving by `#check`.

## Call check

`review/scratch/check_calls_5.py` is `check_calls.py` pointed at `joined-5`. It keeps the 39 claims of the fourth part and adds 74 claims from the four lane reports ("is a case of", "is now a call of", "derived", "through", aliases). The table is `review/scratch/calls-table-5.md`.

- **Fifth part: 74 claims, 73 yes.** Two of the yes rows match by an opened namespace or by dot notation; both were checked by hand. `met_iff_even` is under `open Gluing.Cycle`, and `G.reaches_symm_iff` is `MapFamily.reaches_symm_iff`. The one no is `survives_iff_told_apart` against `OperationRoles.merged_iff_all_invariant_readings`. That claim is made by statement, not by proof term: the module is off the build, and lane C2 says "not a new join".
- **Fourth part, re-run: 39 claims, 28 yes, 11 no.** The joined tree had 35 yes and 4 no. These 7 rows changed, because the lanes rerouted proofs:
  - Three now go through one more step, and the script reports which step. `commutator_sum_sq_by_intertwine` reaches `intertwine_sum_sq` through `SymmetryLadderF.commutator_sum_sq`. `blind_on_open_course` reaches `revisits_within` through `blind_from_every_step`. `eq_zero_of_absorbing_as_case` reaches `eq_zero_of_reach_set` through `SymmetryLadderG.eq_zero_of_absorbing`.
  - Four no longer hold by proof term:
    - `not_entails_of_kernel` is now `Closed.not_entails …` (P G49), so LADDER 60's "re-derives `Closed.not_entails` from it" is no longer true.
    - `gap_zero_by_markov` now calls `gap_eq_zero`, the lemma `spread_eq_zero` itself calls.
    - `conserved_and_square_iff_by_gap` is now a call of `SymmetryLadderD.conserved_and_square_iff`. It no longer goes through `square_fixed_iff_gap_zero` and `gap_zero_iff_const_along`, so RESULT 94 and LADDER 98 are superseded there. Lane M flagged this.
  - The four rows that were already no in the fourth part are unchanged.

## Axioms

- Core: the build's audit, `with_axioms: {}` for every declaration of the six modules.
- Mathlib side: `axioms/Part5Axioms.lean`, one run, log `axioms/Part5Axioms.log`. It holds lane Q's 83 lines from `LaneQAxioms.lean`, 48 main new theorems of lane M, and 19 of lane P (its two Mathlib-side theorems and its main core theorems, read through the importers). The run exited 0 in 47 s and printed 150 lines:
  - 131 depend on `propext`, `Classical.choice` and `Quot.sound` only, among them every lane M theorem and `klCost_biconj` and `logMoment_biconj`;
  - 19 depend on no axioms: lane Q's `reflect_keep_iff_commute` and `reflect_keep_of_keep`, and lane P's 17 core theorems;
  - none depends on `sorryAx`.

## Reproduce

Core (one run):
```
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean/becoming && /Users/ren/theories/tmp/round-a-1129/leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-5/overlay Becoming.ConjugatePairing Becoming.WeightedCourses Becoming.SymmetryLadder Becoming.CoarserSteps Becoming.RecurrentCore Becoming.ReturnInReadings
```

`oleanpath/`, following `joined/RESULT.md`:

1. `oleanpath/Becoming/` keeps the 2,296 symlinks into `lean/.lake/build/lib/lean/Becoming/` (copied with `cp -R`).
2. The four regular files `oleanpath/Becoming/{ConjugatePairing,WeightedCourses,SymmetryLadder,CoarserSteps}.olean` were overwritten with copies from this build's `build_dir` (`…/overlay-71768f548271f810/Becoming/`), checked by `cmp`. No Mathlib-side file imports `RecurrentCore` or `ReturnInReadings`, so their oleans are not copied.
3. The Mathlib-side files were compiled into `oleanpath/<Name>.olean`, in dependency order, each overwriting the copy taken from `joined/`. The run stops at the first failure, so no later file can import a stale olean:

```
J=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-5; for n in MarkovConserved GeneratorExchange OpennessStorage KrausConserved SchwarzGap LocksAndSpread TwoStateFlow StorageExists ConjugateDV ReflectionPairing RealStorage; do "$J/run-mathlib.sh" "$n"; tail -1 "$J/symmetry-ladder/runs.log" | grep -q "^$n exit 0 " || { echo "STOPPED at $n"; break; }; done
```

The axiom file is then run the same way (plain `lean`, `joined-5/oleanpath` first in `LEAN_PATH`, through `leanq.sh`):
```
cd /Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean && J=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-5 && /Users/ren/theories/tmp/round-a-1129/leanq.sh env LEAN_PATH="$J/oleanpath:$(lake env printenv LEAN_PATH)" "$(elan which lean)" "$J/axioms/Part5Axioms.lean" > "$J/axioms/Part5Axioms.log" 2>&1
```

Lean runs used: 13, all through `leanq.sh`, one at a time: 1 core build, 11 Mathlib-side files and 1 axiom file. None failed. The call check (`python3 -I review/scratch/check_calls_5.py > review/scratch/calls-table-5.md`) runs no Lean. No full suite, core run, gate or `lake build` was run; by the brief's rules they are left to the landing.

## Doubtful

- **Stale oleans.** The copied core oleans are tied to this `build_dir`. If the core changes, repeat steps 1–3.
- **Counts.** The Mathlib-side counts come from counting `theorem` declarations in the source, so `export` aliases are not counted.
- **The old proof-term sentences.** The four call rows that no longer hold are sentences of the page and of the fourth part's RESULT. They are superseded, not wrong about the theorems, and the retelling should drop them.
- **No reader yet.** None of the four lanes' new statements, proofs or docstrings has had an independent reader. The lanes' own doubts stand: `inCore_iff_reachable` drops a list premise; `dualFaithful_iff_posDef` has no source found; `classReps_exists` uses `Classical.epsilon`; P's cancellation wall uses `or` on `Bool`.
