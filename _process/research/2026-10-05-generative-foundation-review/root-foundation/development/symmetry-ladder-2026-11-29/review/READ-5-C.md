# Read 5, lane RC: lane C2's pushed Lean

AI-written independent read, 30 November 2026, by reader RC, who did not write the code. Read-only: no Lean run, no build, no edit, no git change.

**Scope.** Lane C2's new and changed theorems (`lanes/C2/REPORT.md`) in `joined-5/overlay/Becoming/{CoarserSteps,RecurrentCore,ReturnInReadings}.lean`. Each was checked against the end forms in `review/REGISTER.md` section 1, rows G2, G14, G17–G22, G34, G37, G38, G47, G48, G53 and G55, and against the wording rows G42, G56 and G69.

**Summary.**
- I read 60 theorems: 47 new, and 13 whose proof or docstring changed. 54 say what the lane report and their docstrings say, at the register's end form or past it.
- The 8 new definitions are what their names say.
- Every wall's witness meets every other premise (checked premise by premise; listed at the end).
- No silent narrowing found.
- Findings by category: overstated 3, still short 4, citation 2, wrong 1 (a sentence of the lane report, not a theorem). Wall defective 0, vacuous 0, narrowed silently 0.

## Findings, most serious first

### 1. The residue group is told as the group of the core law's powers, but it only maps onto that group

**Category:** overstated.

**Where:** `RecurrentCore.residueGroup` (RecurrentCore.lean:303), `resAct` (:326) and `coreFamily_eq_resAct` (:355). The telling is in the module heads (RecurrentCore.lean:33–46 and :56–60; ReturnInReadings.lean:64–68), in RESULT.md:9 ("the residue group `residueGroup` acting on the core") and on the board ("the residue group as an object").

**What the statements say.**
- `def residueGroup (m : Nat) : WeightedCourses.WeightGroup (Fin (m + 1))` is the integers modulo `m + 1`. It does not depend on `T`.
- `def resAct (T : S → S) (m : Nat) (r : Fin (m + 1)) (z : Core T (m + 1)) : Core T (m + 1) := Law.orbit (coreLaw T (m + 1)) z r.val`.
- `theorem coreFamily_eq_resAct {T : S → S} {m : Nat} {g : Core T (m + 1) → Core T (m + 1)} (mem : (coreFamily T (m + 1)).mem g) : ∃ r : Fin (m + 1), ∀ z, g z = resAct T m r z`.
- With `resAct_one`, `resAct_mul`, `resAct_inv` and `resAct_mem`, the integers modulo `k` act on `Core T k`, and their actions are exactly the members of the family.

**Why it is narrower than the telling.**
- Nothing states that the action is faithful, and in general it is not. `Cycle3.law` at the idempotent scale `6`: `coarser Cycle3.law 6` is the identity, and the residues `0` and `3` act alike. I checked this by hand from the definitions; no Lean was run.
- `resAct` needs no idempotent scale at all.

**What the claim says.** The heads say "On residues the group is built" beside S14's "the kernel of a finite monogenic semigroup is a cyclic group of order its period … the kernel acts on the core". The lane's proposed page edit says "the group is no longer only a reading (`coreFamily_eq_resAct`)". Read together, these say that the group the powers form has been built. That group, S14's kernel, has order the period `r`, which divides `k`. What is built is the integers modulo `k`, mapping onto it.

**Smallest correction.**
- In both heads and in RESULT and the board, say: "the residues modulo the scale act on the core through the family and onto it (`resAct`, `coreFamily_eq_resAct`); the action need not be faithful (the three-cycle at scale 6), so the family's own group, cyclic of order the period (S14), is a quotient of `residueGroup` and is not built".
- Record the end form: `∃ r, 1 ≤ r ∧ ∀ a b : Fin (m + 1), (∀ z, resAct T m a z = resAct T m b z) ↔ a.val % r = b.val % r`.
- Obstacle: finding the least period needs deciding equality over the core, which is classical in general. So this is a record, not a push.

### 2. `orbit_lasso_of_list`, `period_of_list` and `period_of_image_list` are weaker forms of a theorem already landed, and the join they point to is landed too

**Category:** still short (an existing, stronger theorem is not called).

**Where:** CoarserSteps.lean:236, :254 and :264; the module head at :43–47; lane report row G53.

**What the statements say.**
- `theorem orbit_lasso_of_list {T : S → S} {l : List S} (all : ∀ x, x ∈ l) (x : S) : ∃ q, Learning.Lasso (Law.orbit T x) l.length q`.
- `theorem period_of_image_list {T : S → S} {N : Nat} {l : List S} (held : ∀ x, Law.orbit T x N ∈ l) (x : S) : ∃ p, 1 ≤ p ∧ ∀ c n, Law.orbit T x (N + l.length + n + p * c) = Law.orbit T x (N + l.length + n)`.

**What already exists.**
- `theorem lasso_of_held {S : Type v} {next : S → S} {s : S} {l : List S} (held : ∀ n, Law.orbit next s n ∈ l) (reg : S → O) : ∃ i q, i + q + 1 ≤ l.length ∧ Lasso (fun n => reg (Law.orbit next s n)) i q`, that is `Learning.lasso_of_held` (L/becoming/Becoming/Learning.lean:495).
  - It needs only the orbit held, not every configuration.
  - It bounds the whole lasso by the list's length.
  - It holds for any reading of the orbit.
- `Law.statesBelow_held` (Identification.lean:1546) already joins it with `statesBelow_iff_lasso`: `StatesBelow (fun n => o (Law.orbit next s n)) l.length`. So does `Identification.held_byElimination_rests` (:969).

**What the claim says.**
- The lane reports G53 as derived.
- The head says `period_of_list` "is not a call of" `statesBelow_iff_lasso`, so the join "is stated instead as `orbit_lasso_of_list`".
- The head also says `statesBelow_iff_lasso` therefore "applies to every orbit".

But every orbit already has that result, at `N = l.length`, by a landed theorem. Register row G53 asked for `period_of_list` to be checked "against the lasso", and the lasso theorem itself was not found.

**Smallest correction.**
- Make `orbit_lasso_of_list` a call of `Learning.lasso_of_held (fun _ => all _) (fun y => y)`, raising `i` to `l.length` (a lasso from `i` is one from every later step). Or drop it for a pointer.
- Make `period_of_image_list` a call of `lasso_of_held` at `s := Law.orbit T x N`. Get `held` through `Law.orbit_add`, and the multiples from `Identification.periodic_whole`.
- Point the head at `Law.statesBelow_held`, and replace "applies to every orbit" with what it gives: `StatesBelow (Law.orbit T x) l.length`.

### 3. "This module's own form" is claimed for the eventual image, which was not searched

**Category:** citation.

**Where:** RecurrentCore.lean:60–62.

**What the claim says.** "The core described by returning and by the eventual image at an idempotent scale, with no list, is this module's own form."

**What the literature file supports.** The `inCore_iff_returns` row of LITERATURE.md (line 64) supports "the join is ours in this form, with known pieces" for the returning form. It also says: "Eventual image and periodic points were not searched separately."

**Smallest correction.** Say: "the returning form is ours in this form (LITERATURE, S14 row); the eventual-image form (`inCore_iff_reachable`) was not searched".

### 4. The residual finiteness of the integers is cited to pages that, as LITERATURE records, do not state it

**Category:** citation.

**Where:** ReturnInReadings.lean:76–79.

**What the claim says.** "(review/LITERATURE.md S15: groupprops, 'Residually finite group'; Wikipedia, 'Profinite group', 'Markov odometer'): that the counters modulo `m + 1` together tell every two numbers apart is the residual finiteness of the integers".

**What LITERATURE S15 says.** "That Z is residually finite is immediate from ∩ nZ = 0; the search pages did not state it in so many words."

**Smallest correction.** Say: "the residual finiteness of ℤ (immediate from ⋂ (m+1)ℤ = 0; the S15 pages define residual finiteness and the profinite completion and do not state it for ℤ)". `told_apart` is stated on the naturals; the head can say so.

### 5. RESULT's summary of C2 claims more walls than were stated, and drops a premise of `inCore_iff_reachable`

**Category:** overstated.

**Where:** RESULT.md:9, "walls for every premise" and "the core is the configurations reachable at every step count".

**The walls.** The register's G37 and G38 premises have walls, and so do the new `blind_from_every_step`, `erased_coarser_iff` and `idempotent_scale_of_image_list`. No wall is stated for these premises:

| Premise | Theorems | Witness that would serve |
|---|---|---|
| `scale` | `inCore_iff_reachable`, `keeps_iff_all_core`, `inCore_scale_irrel` | the three-cycle at `k = 1` (against `k' = 3` for `inCore_scale_irrel`) |
| `pos` | `coreLaw_inverse`, `coreFamily_two_sided`, `core_reach_back` | the merge at `k = 0` |
| `hx` | `core_reach_back` | the merge at `k = 1` with `x = b`, `n = 1` |
| `lt` | `division_unique` | `r = m + 1, d = 0` against `r' = 0, d' = 1` |

Each is a few lines from witnesses the files already have.

**The premise dropped.** `inCore_iff_reachable` holds only at an idempotent scale. At `k = 1` the three-cycle's core is empty, while every configuration is reachable at every step.

**Smallest correction.** In RESULT and on the board, say "walls for each premise the register named", and "at an idempotent scale, the core is what is reachable at every step".

### 6. The core's module head counts `coreLaw_inverse` among the laws the `k = 0` wall breaks, but the wall does not state it

**Category:** overstated (wording).

**Where:** RecurrentCore.lean:28–32, against `core_zero_scale_wall` (:475).

**What the statement says.** `theorem core_zero_scale_wall : (∀ x, InCore Merge3.law 0 x) ∧ Erased Merge3.law Three.a Three.b ∧ Merge3.law Three.a = Merge3.law Three.b ∧ Three.a ≠ Three.b ∧ ¬ Law.Returns (coreLaw Merge3.law 0) ⟨Three.b, rfl⟩ ∧ ¬ Law.Lossless (coreLaw Merge3.law 0) ∧ ¬ (coreFamily Merge3.law 0).Invertible ∧ Law.orbit Merge3.law Three.b 1 = Three.a ∧ ¬ ∃ m, Law.orbit Merge3.law Three.a m = Three.b`. This covers the six theorems its docstring names, not `coreLaw_inverse`.

**What the claim says.** The head reads: "… two-sided inverse `k - 1` of its steps (`coreLaw_inverse`). The premises are needed: at `k = 0` … the merge breaks each of these laws (`core_zero_scale_wall`)."

**What is true.** At `k = 0`, `coreLaw_inverse` would say `coreLaw Merge3.law 0 z = z` for every `z` (since `0 - 1 = 0`), which is false at `b`. So the wall exists; it is just not stated.

**Smallest correction.** Add the conjunct `coreLaw Merge3.law 0 ⟨Three.b, rfl⟩ ≠ ⟨Three.b, rfl⟩` to the wall, or end the head's list before `coreLaw_inverse`.

### 7. The block reading is told as having no period from any step on; the statement is only the diagonal form

**Category:** still short (one step).

**Where:** `blockRead_not_periodic` (ReturnInReadings.lean:624); the head at :19–21.

**What the statement says.** `theorem blockRead_not_periodic : ¬ ∃ k, 1 ≤ k ∧ ∀ n, blockRead (k + n) = blockRead (k + n + k)`. That is, no period `k` from step `k`.

**What the claim says.** The head: "repeats with no period from any step on". That is true: any pre-period `N` and period `p` give `k = p * (N + 1)` by `Identification.periodic_whole`. But it is not stated.

**Effect on the wall.** None. `reduced_law_needed` needs exactly the diagonal form, so the wall is sound.

**Smallest correction.** Either state the end form `¬ ∃ N p, 1 ≤ p ∧ ∀ n, blockRead (N + n + p) = blockRead (N + n)`, or narrow the head to "no period `k` from step `k` on (for a sequence, the same as no eventual period)".

### 8. `core_reach_returns` keeps a premise that can be removed

**Category:** still short. The lane reported it as "unchanged", so this is not silent.

**Where:** RecurrentCore.lean:363.

**What the statement says.** `theorem core_reach_returns {T : S → S} {k : Nat} (pos : 1 ≤ k) {x y : S} (hx : InCore T k x) (hy : InCore T k y) (reach : ∃ n, Law.orbit T x n = y) : ∃ m, Law.orbit T y m = x`.

**What reaches the end form instead.** `theorem core_reach_back {T : S → S} {k : Nat} (pos : 1 ≤ k) {x y : S} {n : Nat} (hx : InCore T k x) (e : Law.orbit T x n = y) : Law.orbit T y ((k - 1) * n) = x` is register G21's end form. So `hy` is removable here: `inCore_orbit` gives it from `hx`.

**Smallest correction.** At landing, drop `hy` from `core_reach_returns` and keep its `MapFamily.reaches_symm` proof as the telling, or make it a call of `core_reach_back`. Rule 4 asks for one statement.

### 9. `blind_from_every_step` is `revisits_from` with a window bound, and this is not said

**Category:** still short (a join left untold).

**Where:** ReturnInReadings.lean:177; the head at :22–31.

**What the statement says.** `theorem blind_from_every_step {T : S → S} {s : S} (q : S → Q) (l : List Q) (new : ∀ i j, i < j → Law.orbit T s i ≠ Law.orbit T s j) (held : ∀ n, q (Law.orbit T s n) ∈ l) (N : Nat) : ∃ i j, N ≤ i ∧ i < j ∧ j ≤ N + l.length ∧ Law.orbit T s i ≠ Law.orbit T s j ∧ q (Law.orbit T s i) = q (Law.orbit T s j)`. This is exactly register G17's end form.

**What already exists.** `theorem revisits_from {g : Nat → S} {l : List S} (held : ∀ n, g n ∈ l) (T : Nat) : ∃ i j, T ≤ i ∧ i < j ∧ g i = g j` (Recurrence.lean:166). It is the same pigeonhole without the bound `j ≤ T + l.length`, and it is how `Law.present_forgets` was proved.

**Smallest correction.**
- Say in the docstring that this is `revisits_from` at `g := q ∘ Law.orbit T s`, sharpened by the window, plus `new`.
- At landing, `revisits_from` can carry the window. This theorem and `present_forgets` (which then gains the window) become its calls.

### 10. One of the lane report's doubts is wrong

**Category:** wrong (a report sentence only).

**Where:** `lanes/C2/REPORT.md`, "Doubtful": "`unfolds_congr_stages` and `never_returns_of_unfolds` are now unused".

**What is true.** `never_returns_of_unfolds` is still called by `blind_of_unfolds` (ReturnInReadings.lean:702). Only `unfolds_congr_stages` is unused.

**Related.** The docstring of `unfoldLaw_never_returns` (:725–728) still says "so does `never_returns_of_unfolds` at `Prod.snd`". That is true of the replaced proof in `joined/`, but this file no longer proves it.

**Smallest correction.** The report says only `unfolds_congr_stages` is unused. The docstring says "(as the fourth part's proof did)" or drops the parenthesis.

## Checked and sound

### Walls

Each witness was checked against every other premise of the theorem it is a wall for.

| Wall | Premise it shows is needed | Check |
|---|---|---|
| `coarser_zero_wall` | `pos` of `erased_coarser_iff` | that theorem has no other premise |
| `succ_no_idempotent_scale` | `held` and `all` | those are the only premises |
| `cycle3_scale_wall` | `scale` of `inCore_iff_returns` | `1 ≤ 1` holds; the idempotence field fails |
| `core_zero_scale_wall` | `pos` of the six theorems it names | `hx`, `hy`, `erased`, `same` and `reach` (`b` to `a` in one step) all hold at `k = 0`; each conclusion fails |
| `core_off_core_wall` | `hy`, and `hx` by the symmetric witness | `pos`, `hx` (at `a`), `erased` and `same` hold |
| `cycle3_identity_not_blind` | `never` and `new` | `all` and `held` hold by `three_listed` |
| `succ_identity_not_blind` | `all` and `held` | `never` and `new` hold; `all` and `held` fail for every list |
| `reduced_law_needed` | the reduced law in `eventually_returning` and `blind_from` | `all` (`ListTests.mem_bools`) and `never` hold |

On `reduced_law_needed`: its third conjunct refutes, for every `T'`, the part of `eventually_returning`'s conclusion that names no `T'`. Its fourth conjunct is exactly the negation of `blind_from`'s conclusion at `s = 0`.

### End forms reached

- **G2.** `rd_mod` and `division_unique` are exactly the end form.
- **G14.** `coreFamily_residue` and `coreFamily_two_sided`, with `resAct` in the register's form.
- **G17.** Exactly the end form.
  - `present_forgets_as_case` is `Law.present_forgets`'s statement (Recurrence.lean:769) letter for letter, and a genuine instance: it goes through `withHistory`, `Prod.fst`, `withHistory_new` and `present_orbit`.
  - `blind_from` is rightly not a case: `blockRead` meets `blind_from_every_step` and fails `blind_from`'s conclusion.
- **G18.** Exactly, with `idempotent_scale_of_list` and `period_of_list` genuine `N = 0` cases.
- **G19.** Past the register's form. This settles the lane's doubt:
  - `Law.reachable_iff` makes `∀ n, Law.Reachable T n x` exactly membership in the eventual image ⋂ₙ Tⁿ(S).
  - At an idempotent scale no list is needed.
- **G20.** `coreLaw_inverse` states both equations of the two-sided inverse.
- **G21.** `core_reach_back`.
- **G22(a).** `erased_iff_all_conserved`. `survives_iff_told_apart` is `OperationRoles.merged_iff_all_invariant_readings` (L/deeper/OperationRoles.lean:115, with readings into `S`) at `f := coarser T k`, read through `erased_iff_idem`, as told.
- **G34.** `unfolding_new`, with `unfoldLaw_never_returns` going through `Prod.snd`.
- **G47, G48, G55.** Genuine calls.
- **G53, for `periodic_mul`.** It is `Identification.periodic_whole` at the shifted course for `p ≥ 1`, which is the whole content.

### Definitions, vacuity and wording

- `IdempotentScale`, `InCore`, `Erased`, `Reduces`, `Conserved` and `WeightGroup` (all five group laws as fields) are the standard notions. None makes a theorem `rfl` by construction, apart from `resAct_one` and the aliases G56 already marks: `idem_conserved_self`, `coarser_inCore` and `core_period`.
- The lane's doubt on `resAdd`: its value `(a.val + b.val) % (m + 1)` is the value `Fin.add` computes (by the core definition as I read it; not run). The difference is cosmetic.
- Every hypothesis set is met non-trivially, by the three-cycle, the merge, the successor and the counters.
- The G42, G56 and G69 wordings are fixed as the register asked. S14 supports the semigroup sentences of both heads.

## What I read

- **Read:** BRIEF-7, BRIEF and BRIEF-6; `lanes/C2/REPORT.md`; `joined-5/RESULT.md`; the register's lane C rows and section 2; LITERATURE S14, S15 and rows 63–66 and 76; the three files in full; the C2 rows of `calls-table-5.md`.
- **Under `L/becoming/Becoming/`:** `present_forgets`, `returns_of_reachable` and `periodic_whole`, as the brief named. To check meaning, I also read only these other declarations: `Reachable`, `Returns`, `KeepsPossibilities`, `orbit` and its lemmas, `succ_open`, `withHistory`, `revisits_within`, `revisits_from`, `Lasso`, `lasso_of_held`, `StatesBelow`, `statesBelow_iff_lasso`, `statesBelow_held`, the `CoreHelpers` remainder lemmas, and `OperationRoles.merged_iff_all_invariant_readings`.
- **Not read:** the other lanes' files, THE-LADDER.md and other modules.
- No Lean was run, so every "by hand" check above is by reading.
