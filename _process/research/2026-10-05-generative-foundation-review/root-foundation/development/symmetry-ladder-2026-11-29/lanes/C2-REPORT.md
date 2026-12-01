# Lane C2 (push lane C of BRIEF-6): the core of a determined law, erasure and readings

AI-written, 29 November 2026. Saved by the coordinating session from the lane's final message, because the harness refused the lane's own write. Nothing is landed. The lane worked on `lanes/C2/joined/`, a `cp -R` of `joined/`, and edited only `CoarserSteps.lean`, `RecurrentCore.lean` and `ReturnInReadings.lean` there.

Counts: pushed 9 (G2, G14, G17, G18, G19, G20, G21, G22(a), G34); wall 2 (G37, G38); derived 4 (G47, G48, G53, G55); recorded 2 sub-items (G22(b); G14's group of maps). No end form turned out false. No public name changed (a script compared every `theorem`/`def` header with `joined/`: 0 missing, 0 changed).

## Outcome per register row

- **G2, pushed.** `rd_mod : (rd m n).val = n % (m + 1)`; `division_unique : r < m+1 → r' < m+1 → r + (m+1)*d = r' + (m+1)*d' → r = r' ∧ d = d'`; helpers `RecurrentCore.add_mul_mod_succ`, `mul_succ_cancel` on `CoreHelpers`' remainder lemmas. Module head and `rd_division` docstring fixed.
- **G18, pushed.** `idempotent_scale_iff : (∃ k, IdempotentScale T k) ↔ ∃ N K, 1 ≤ K ∧ ∀ x, orbit T x (N+K) = orbit T x N`; `idempotent_scale_of_image_list N l (held : ∀ x, orbit T x N ∈ l)` through `period_of_image_list`; wall `succ_no_idempotent_scale`; `idempotent_scale_of_list` and `period_of_list` are the cases `N = 0`.
- **G19, pushed past the register's form.** `inCore_scale_irrel`; `inCore_iff_reachable (scale) : InCore T k x ↔ ∀ n, Reachable T n x`, with no list premise; `keeps_iff_all_core : KeepsPossibilities T ↔ ∀ x, InCore T k x`; wall `cycle3_scale_wall`.
- **G20, pushed.** `coreLaw_inverse`: `k − 1` steps of the core law are a two-sided inverse of one step.
- **G21, pushed.** `core_reach_back (pos) (hx) (e : orbit T x n = y) : orbit T y ((k−1)*n) = x`, with no `hy`; `core_reach_returns` unchanged.
- **G14, pushed; the group of maps recorded (function extensionality).** `coreFamily_residue` through `coreLaw_orbit_mod` (`n` steps are `n % k` steps); `coreFamily_two_sided` (`coreFamily_invertible` is its left half); `residueGroup m : WeightGroup (Fin (m+1))` with all five laws; `resAct` with `resAct_one`, `resAct_mul`, `resAct_inv`, `resAct_mem` and `coreFamily_eq_resAct`.
- **G17, pushed.** `blind_from_every_step (q l) (new) (held : ∀ n, q (orbit T s n) ∈ l) (N) : ∃ i j, N ≤ i ∧ i < j ∧ j ≤ N + l.length ∧ stages differ ∧ read alike`; `blind_on_open_course` is the case `N = 0`; `present_forgets_as_case` is `Law.present_forgets`'s exact statement, proved by the call; `family_blind_on_open_course` unchanged and still a case; `blind_from` is not a case and is unchanged. Walls `cycle3_identity_not_blind`, `succ_identity_not_blind`.
- **G22, (a) pushed, (b) recorded.** (a) `erased_iff_all_conserved (scale) : Erased T x y ↔ ∀ (Q : Type u) q, Conserved (coarser T k) q → q x = q y`; the telling now cites `OperationRoles.merged_iff_all_invariant_readings`, so this is not a new join. (b) needs deciding whether two orbits meet, which is classical.
- **G34, pushed.** `unfolding_new := stages_new_of_unfolds unfolding_unfolds flip_moves`; `unfoldLaw_never_returns` reproved through `Prod.snd` and `unfolding_new`.
- **G37, walls.** `coarser_zero_wall` (for `pos` of `erased_coarser_iff`); `core_zero_scale_wall` (for `pos` of the six core theorems, `Merge3` at `k = 0`); `core_off_core_wall` (for `hx`/`hy`, `Merge3` at `k = 1`); `cycle3_scale_wall` (for `scale`).
- **G38, wall.** `blockRead : Nat → Bool`, true at the ends of blocks of growing length (0, 2, 5, 9, …); `blockRead_not_periodic`; `reduced_law_needed`: the space is listed, nothing returns under the successor, and the reduced-law-free part of the conclusions of `eventually_returning` and `blind_from` fails, so `¬ ∃ T', Reduces Nat.succ T' blockRead`.
- **G47, derived.** `reaches_returning_of_list` is `⟨l.length+1, …⟩` by the new `returns_from_list_length`, a call of `Law.returns_of_reachable` (the sharper bound).
- **G48, derived.** `unlisted_of_never_returns` is a call of `orbit_unlisted_of_never_returns`.
- **G53, derived.** `periodic_mul` is a call of `Identification.periodic_whole`; `period_of_list` is not a call of `statesBelow_iff_lasso` (whose premise is what the period supplies), so the join is stated instead as `orbit_lasso_of_list`.
- **G55, derived.** `orbit_succ := Law.succ_orbit a`; `succ_never_returns := Law.succ_open.2.1 n`.

Wording fixes on the way: G69, G56 (aliases marked as such), G42's `ReturnInReadings` part; heads cite LITERATURE S14 and S15 instead of "from memory". G33, G52, G54, G60, G65, G68 untouched.

## Builds and axioms

```
cd L/becoming && leanq.sh env BECOMING_JOBS=1 python3 -B scratch_build.py \
  lanes/C2/joined/overlay Becoming.CoarserSteps Becoming.RecurrentCore Becoming.ReturnInReadings
```

Run 1: one unused-binder warning (`CoarserSteps.lean:269`), fixed. Run 2 (final, `build-2.log`): exit 0, `unclean: []`, `with_axioms: {}` for every declaration. No `simp`, `omega` or `decide`.

| Module | Theorems / declarations before | After |
|---|---|---|
| `CoarserSteps` | 22 / 26 | 30 / 34 |
| `RecurrentCore` | 22 / 26 | 45 / 53 |
| `ReturnInReadings` | 43 / 53 | 59 / 73 |

## Doubtful

- `inCore_iff_reachable` drops the register's list premise; a reader should confirm this is what "the eventual image" means.
- `Law.present_forgets` can only be restated here and proved as a call; making `Recurrence` itself call it at landing needs `blind_from_every_step` moved into `Recurrence`.
- `residueGroup` uses its own addition of remainders, not `Fin.add`.
- `unfolds_congr_stages` and `never_returns_of_unfolds` are now unused.
- The new docstrings have had no independent reader.

## Page edits proposed (THE-LADDER.md, not edited by the lane)

Line 11: add `idempotent_scale_iff`, `idempotent_scale_of_image_list`, `succ_no_idempotent_scale`; say `survives_iff_told_apart` is `OperationRoles.merged_iff_all_invariant_readings` at `coarser T k`, with `erased_iff_all_conserved` the general form. Line 104: the scale independence is `inCore_scale_irrel`, add `inCore_iff_reachable`, `keeps_iff_all_core`; "Not proved: any group object" becomes `coreLaw_inverse`, `coreFamily_two_sided`, `coreFamily_residue`, `residueGroup`, `resAct`, with the group of maps not built; add the walls. Line 122: the counter is `n % (m+1)` (`rd_mod`), division form unique (`division_unique`); add `blind_from_every_step`, `present_forgets_as_case`, the two blindness walls, `reduced_law_needed`. Line 128: on residues the group is built (`residueGroup`, `resAct`); only the group of maps needs function extensionality. Line 148: `idempotent_scale_iff`, `idempotent_scale_of_image_list`. Line 155: the group is no longer only a reading (`coreFamily_eq_resAct`). Line 162: add `blind_from_every_step`, `unfolding_new`.
