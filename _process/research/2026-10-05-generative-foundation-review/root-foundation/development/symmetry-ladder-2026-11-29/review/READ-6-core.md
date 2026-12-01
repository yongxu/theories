# Read 6, lane R6-core: lanes C3 and P3 of the fix-and-push round

AI-written independent read, 30 November 2026, by reader R6-core, who did not write the code. Read only: no Lean run, no build, no script that compiles, no edit except this file, no git change.

**Scope (BRIEF-9, BRIEF-7).** Only what lanes C3 and P3 changed, found by `diff` of `joined-6/` against `joined-5/` in `overlay/Becoming/{CoarserSteps,RecurrentCore,ReturnInReadings,WeightedCourses,SymmetryLadder,ConjugatePairing}.lean` and `symmetry-ladder/ConjugateDV.lean`. Under `L/becoming/Becoming/` I read only the landed declarations the changed text calls or names: `Learning.Lasso`, `Learning.lasso_of_held`, `Law.statesBelow_held` (and `orbit_held`), `revisits_from`, `revisits_within`, `Law.present_forgets`, `Law.returns_iff_always_reachable`, `Law.pred_drawn_keeps` (and `pred_orbit_zero`, `pred_open`), `Law.Reachable`, `Law.Returns`, `Law.KeepsPossibilities`, `Law.reachable_iff`, `Law.returns_iff`, `Identification.periodic_whole`, `Gluing.Cycle.walk_meets` and `met_iff_even`, `ParitySystem` with `value` and `support`, `oddOver`, `total`, `Distinct`, and `OrderedScale` with `RightCancellative`.

## Summary

- **Read:** the 48 new core theorems (C3: 10, among them the helper `three_lt_six`; P3: 38, 37 in `WeightedCourses` and `closure_symm_iff_dne`), the strengthened `core_reach_returns`, the re-proved `period_of_image_list`, `orbit_lasso_of_list` and `blind_from_every_step`, and every changed docstring and module-head sentence in the seven files.
- **The Lean is sound throughout.** No statement is false, no wall is defective, none is vacuous, nothing is narrowed silently, and every axiom-free claim matches `core-build-6.log` (`unclean: []`, no non-empty `with_axioms`). **42 of the 49 statements read have no remark.**
- **Every first-read finding was answered** (READ-5-C 1–10, READ-5-P 1–10, READ-5-X 1, 2, 4, 5, 6, 7). Each fix says what the Lean states. Each push reaches the end form the first reader wrote out. P2 adds `[DecidableEq C]`, and the lane report says so.
- **Findings by category:** still short 4, overstated 3. Wrong 0, wall defective 0, vacuous 0, narrowed silently 0, citation 0.

## Findings, most serious first

### 1. `returns_iff_reachable_of_period` asks for a uniform period it does not need; its wall shows that the uniform *pre-period* is what is needed, and does not say so

- **Theorem:** `RecurrentCore.returns_iff_reachable_of_period` (RecurrentCore.lean:184), with the wall `pred_no_uniform_period` (:606). Told in the module head (:22–34) and in RESULT.md.
- **Category:** still short (an added premise is stronger than the law needs; check 9).
- **Statement:** `theorem returns_iff_reachable_of_period {T : S → S} (uniform : ∃ N K, 1 ≤ K ∧ ∀ x, Law.orbit T x (N + K) = Law.orbit T x N) {x : S} : Law.Returns T x ↔ ∀ n, Law.Reachable T n x`.
- **Claim:** the premise is needed: "That some scale exists is needed too … (`pred_no_uniform_period`)". The wall is sound. `Nat.pred` at `x = 1` meets the only premise left, every number being reachable at every step. `1` does not return, so the iff fails, and the predecessor has no uniform pre-period and period.
- **What is short.** Only `N` has to be uniform. Suppose `∃ N, ∀ y, Law.Returns T (Law.orbit T y N)`, and `x` can be had at every step. Then `x = Law.orbit T y N` for some `y` (`Law.reachable_iff` at `N`), so `x` returns. The other direction needs no premise (`Branching.Returns.reachable`). This weaker premise covers laws with no idempotent scale. An example is the disjoint union of cycles of every length: every configuration returns, and no `k ≥ 1` has `T^{2k} = T^k`, since on the cycle of length `k + 1` that would make `T^k` the identity. The current statement does not reach that example. The weaker premise is also exactly the conclusion of `reaches_returning_of_list` (:446). Taken as the premise, it would make `Law.returns_iff_always_reachable` a case **by proof term**, not only by statement.
- **What the wall shows.** Every orbit of `Nat.pred` comes to rest at the fixed point `0` (`Law.pred_orbit_zero`): each orbit is eventually periodic with period `1`, and only the pre-period is unbounded. So `pred_no_uniform_period` shows that the uniformity of the pre-period is needed, which is more than its docstring says.
- **Smallest correction.** End form: `theorem returns_iff_reachable_of_returning_after {T : S → S} (after : ∃ N, ∀ y, Law.Returns T (Law.orbit T y N)) {x : S} : Law.Returns T x ↔ ∀ n, Law.Reachable T n x`. Prove it in three lines. Then make `returns_iff_reachable_of_period` its call: at the idempotent scale `k`, `Law.orbit T y k` is in the core, and `inCore_iff_returns` applies. In `pred_no_uniform_period`'s docstring, add: "each orbit of the predecessor is eventually fixed, so a period from some step on for each orbit is not enough; the pre-period must be uniform". Until the push, the head can say "a uniform pre-period and period suffice (a uniform pre-period alone would)".

### 2. `readings_need_distinct` shows that `countedClaims` counts listings, not that the law needs distinct listings

- **Theorems:** `readings_iff_counted` (WeightedCourses.lean:1019), `threeCounted_not_readings` (:940) and the wall `readings_need_distinct` (:1075). The count is defined at :727.
- **Category:** still short (check 9: the premise is needed by this statement, and not by the law).
- **Statements:**
  - `def countedClaims (S : ParitySystem K C) (k : K) : Nat := total S.claims (fun c => cond (S.counts k c) 1 0)`.
  - `theorem readings_iff_counted {K C : Type} [DecidableEq C] (S : ParitySystem K C) (distinct : Distinct S.claims) (k : K) : (∃ C' A P w ι, ∀ v, S.support k v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)) ↔ (countedClaims S k = 0 ∨ countedClaims S k = 2)`.
- **The wall checks out, premise by premise.** `fourfold` has `C = Unit`, which has `DecidableEq`, and fails only `Distinct`. Its context counts 4 listings, every assignment is in its support (`addParity_four`), and the process with no steps reads every assignment. The left side of the iff holds and the right side fails. The same witness is also a wall for `distinct` in `threeCounted_not_readings` (4 ≥ 3) and in `potential_set_iff_counted`, which the docstring does not say.
- **What is short.** `S.value k v` is the parity over the listings. It depends only on the set `D` of claims whose counted listings are odd in number (`oddCount_not_readings` already uses exactly that parity). With repetitions the law stays true with `D` in place of the listings: the support is a set of potential readings exactly where `D` has 0 or 2 members. For example, claims `[c₁, c₁, c₂, c₃]`, all counted, give 4 listings and `D = {c₂, c₃}`, which is a set of readings. So the wall shows a defect of the measure, not a need of the law. Argued, not checked in Lean.
- **Smallest correction.** Add to `readings_need_distinct`'s docstring: "the premise is needed for the count of listings; with each claim counted by the parity of its listings, the law holds without it". Record the end form: with `[DecidableEq C]`, `readings ↔ oddCounted S k = 0 ∨ oddCounted S k = 2`, where `oddCounted` counts the deduplicated claims of odd counted multiplicity. `[DecidableEq C]` has no wall. The head, the docstring and RESULT tell it as a premise of the proof, and the lane report says "no proof of the iff without it". That is honest as it stands.

### 3. "Which sets a process on other configurations reads through a map is not characterized": classically it is the same two forms

- **Where:** the WeightedCourses head (:58–60) and `form_of_potential_set`'s docstring (:660–668), answering READ-5-X item 2.
- **Category:** still short (a record, classical).
- **What the sentence says:** the characterization (`potential_set_of_form`, `form_of_potential_set`, `potential_set_iff_form`) is for processes on the claims themselves, and reading sets through a map `ι : C → C'` are not characterized.
- **The end form, argued, not checked.** Let `R` be the reading set of a process `P` on `C'` through `ι`, with a member `v₀ = φ₀ ∘ ι`. Then `R` is the second form with `E x y :=` "`ι x` and `ι y` are joined by steps of `P` taken either way":
  - ⊆, axiom-free: two potentials differ by a function constant along the steps (`potential_iff_of_member`), and so constant along such chains.
  - ⊇, classical: a function on `C` with `v + v₀` constant on `E`-classes extends to a step-constant function on `C'`, by its value on each class and anything elsewhere. `φ₀` plus that function is a potential that reads `v`.
  - So classically, hidden configurations add no potential sets. `readings_iff_counted` and `potential_set_iff_counted` are then one law, given a point.
- **Smallest correction.** Keep the sentence. Add: "classically the reading sets through a map are again the empty set and the second form, with `E` the relation 'joined by steps either way through `ι`'; the inclusion into that form is axiom-free, and the converse needs an extension off the image". Record it for later.

### 4. `revisits_from_within`'s docstring calls `revisits_within` its case `N = 0`, but `revisits_within` asks less, and the proof would allow the same

- **Theorem:** `ReturnInReadings.revisits_from_within` (ReturnInReadings.lean:187).
- **Category:** overstated (a docstring), with a small still-short form.
- **Statement:** `theorem revisits_from_within {g : Nat → Q} {l : List Q} (held : ∀ n, g n ∈ l) (N : Nat) : ∃ i j, N ≤ i ∧ i < j ∧ j ≤ N + l.length ∧ g i = g j`.
- **Claim:** "…and the core's pigeonhole lemma `revisits_within` (the case `N = 0`) read from step `N`".
- **Problem.** `revisits_within` asks only `∀ n, n ≤ l.length → g n ∈ l`, the window held. This theorem at `N = 0` asks that every value be held, so it is weaker than `revisits_within`, not a statement that has `revisits_within` as its case. The proof uses `held` only on the window (`fun n _ => held (N + n)`). This matters for the lane's record: when the theorem moves into `Recurrence` and `revisits_from` and `present_forgets` become its calls, a window-only premise would make `revisits_within` an exact case too.
- **Smallest correction.** Either weaken the premise to `(held : ∀ n, n ≤ l.length → g (N + n) ∈ l)`, a change only in the binder and its uses, or reword the docstring as "…proved by the core's pigeonhole lemma `revisits_within` on the window from step `N`".

### 5. The two lasso derivations drop the bound that the landed theorem gives

- **Theorems:** `CoarserSteps.period_of_image_list` (CoarserSteps.lean:239) and `orbit_lasso_of_list` (:272).
- **Category:** still short (small; finding 2 of READ-5-C answered as asked).
- **Statements:**
  - `period_of_image_list … : ∃ p, 1 ≤ p ∧ ∀ c n, Law.orbit T x (N + l.length + n + p * c) = Law.orbit T x (N + l.length + n)`;
  - `orbit_lasso_of_list … : ∃ q, Learning.Lasso (Law.orbit T x) l.length q`.
- **What the proofs have in hand.** `Learning.lasso_of_held` gives `i + q + 1 ≤ l.length` (the `within` in each proof), so the period is at most the list's length. Both statements throw the bound away. The docstrings say so in passing ("which … bounds the whole lasso, `i + q + 1 ≤ l.length`"), so it is not silent. `orbit_lasso_of_list` is now strictly weaker than the landed `lasso_of_held` at `reg := id`, raised to start at `l.length`.
- **Smallest correction.** Add `p ≤ l.length` (respectively `q + 1 ≤ l.length`) to the two conclusions, which their proofs already carry. Or record `orbit_lasso_of_list` as a candidate to retire at the landing under rule 4, as a pointer to `lasso_of_held`.

### 6. "Each premise … is needed" is said of theorems whose content premises have no wall

- **Where:** the WeightedCourses head, item 4 (:61–65), and the section 4 header (:1128–1129).
- **Category:** overstated (wording; small).
- **What is said:** "Each premise of the course bounds …, the cycle bound …, `conserving_of_two_way`, `Conserving.same_net` and (c) is needed: associativity …, commutativity …, right cancellation …, antisymmetry …, reverse steps".
- **What is walled.** Every law premise (`AddLaws`, both halves; `RightCancellative`; `Antisymmetric`; `Reversible`). I checked each new wall premise by premise; see "Checked and sound". The content premises have no wall: `h`, `back` of `conserving_of_two_way`, `gains`, and the courses. Each is needed trivially. For `back`, for example, a storage with a strict step is not conserving.
- **Smallest correction.** "Each law premise of … is needed", or "each premise on the scale and on the steps".

### 7. Lane P3's report states `potential_set_iff_form` without its point

- **Where:** `lanes/P3/REPORT.md`, finding 3: "given `(∃ v, X v) ∨ ¬∃ v, X v`, being a potential set ↔ the two forms".
- **Category:** overstated (a report sentence only).
- **Statement:** `theorem potential_set_iff_form {C : Type u} (c₀ : C) {X} (decided : (∃ v, X v) ∨ ¬ ∃ v, X v) : (∃ (A : Type u) P w, ∀ v, X v ↔ Potential parityGroup P w v) ↔ ((∀ v, ¬ X v) ∨ ∃ v₀ E, …)`. The point `c₀` is needed for the empty form: on an empty `C` every assignment is a potential. The docstring and the head say "on configurations with a point".
- **Smallest correction.** In any retelling: "given a configuration and whether the set has a member".

## Checked and sound

### Walls (each witness against every other premise)

| Wall | Premise it shows needed | Check |
|---|---|---|
| `Walls.assoc_needed` (:1355) | `add_assoc` in `Storage.course`, `Conserving.course`, `Storage.cycle`, `no_storage_of_gaining_cycle`, `Conserving.same_net` | The scale passes every check except associativity. `sixAdd` is commutative (`sixAdd_comm`) and cancels on the right (`sixSub_add`), with unit `o`, so it is a commutative loop; the order is equality, so `Antisymmetric` holds. `sixStore` is conserving: step `false→true` gives `b+b = d = o+d`, and step `true→false` gives `o+o = o = b+d`. The course `false→true→false` gives `b + (o + o) = b` and takes `d + (d + o) = c`. Each conclusion fails: the course bound and `Conserving.course` as `o+b ≠ o+c`, the cycle bound as `b ≠ c`, `no_storage_of_gaining_cycle` because `sixStore` is a storage while the cycle gains, and `same_net` against `nil false` as `b+o ≠ o+c`. The non-associativity `(b+b)+d = c ≠ b = b+(b+d)` is the only failing premise. |
| `Walls.cycle_needs_commuting` (:1261) | `add_comm` in `Storage.cycle`, `no_storage_of_gaining_cycle`, `Conserving.same_net` | `listScale` is associative (`append_assoc'`), cancels on the right (`append_right_cancel` through `listScale_rightCancellative`) and is ordered by equality. `swapStore` is conserving: `[true]++[false] = []++[true,false]` and `[]++[true] = [true]++[]`. The closed course gives `[false,true]` and takes `[true,false]`. The cycle bound fails, `no_storage_of_gaining_cycle` fails (a storage exists), and `same_net` against `nil` fails. Only commutativity fails. |
| `readings_need_distinct` (:1075) | `distinct` in `readings_iff_counted` (also in `threeCounted_not_readings` and `potential_set_iff_counted`) | `Unit` has `DecidableEq`; the left side holds; the count is 4. See finding 2 for what the wall shows. |
| `dichotomy_gives_wem` (:705) | the `¬¬` of `form_of_potential_set` | `doubtProcess Q` with weight `true` meets `rep` by `Iff.rfl`, and its potentials are exactly the assignments where `¬Q`. Emptiness gives `¬¬Q`. The second form, at `v = v₀`, makes `v₀` a potential, which gives `¬Q`. Exactly READ-5-P 3's form, with `C A : Type` only, so it is a stronger wall. |
| `pred_no_uniform_period` (RecurrentCore:606) | `uniform` of `returns_iff_reachable_of_period` | The theorem has no other premise. At `x = 1` the right side holds and the left fails. See finding 1 for what more it shows. |
| `resAct_not_faithful` (:624) | (a witness that residues can act alike) | `6` is an idempotent scale and the whole space is core, so the non-faithfulness is not an empty-core artefact. `resAct ⟨3⟩ = resAct ⟨0⟩` by `cycle3_strict.1`, and `3 ≠ 0` in `Fin 6`. The recorded faithful form is true classically (the set of `d` with `T^d = id` on the core is `rℤ`, `r ∣ m + 1`). The obstacle, deciding equality of maps to find `r`, is plausible. |
| `core_zero_inverse_wall` (:561) | `pos` of `coreLaw_inverse`, `coreFamily_two_sided`, `core_reach_back` | At `k = 0` every configuration is core. The first conjunct negates `coreLaw_inverse` at `z = b`. `coreLaw` is a member (`⟨1, rfl⟩`) and has no two-sided inverse, since `a` and `b` have one image. For `core_reach_back` at `x = b`, `y = a`, `n = 1`: `hx` holds, `e` holds, and `0` steps from `a` are not `b`. |
| `core_reach_off_core_wall` (:583) | `hx` of `core_reach_returns` (new form) and `core_reach_back` | At `k = 1` `pos` holds, `b` is not in the core, `b` reaches `a` in one step, `(1-1)*1 = 0` steps from `a` are not `b`, and no number of steps is. |
| `cycle3_reach_scale_wall` (:596) | `scale` of `inCore_iff_reachable`, `keeps_iff_all_core`, `inCore_scale_irrel` | `k = 1` is no scale. There the core is empty while every configuration is reachable at every step. At `k' = 3` the whole space is core, so it is a wall for each of the two scale premises of `inCore_scale_irrel`, by symmetry. |
| `division_unique_lt_wall` (ReturnInReadings:526) | `lt` (and, swapped, `lt'`) of `division_unique` | `r = m+1, d = 0` against `r' = 0, d' = 1`: `lt'` holds, `same` holds, and `m+1 = 0 ∧ 0 = 1` fails. |

`core_zero_scale_wall` still covers the strengthened `core_reach_returns` (`hx` at `b`, reach `b → a`, no way back). So READ-5-C 6 and the head's two lists (RecurrentCore:41–47) are now exact.

### Pushes at the first reader's end form

- `blockRead_not_eventually_periodic` (:671) is exactly READ-5-C 7's end form. `blockRead_not_periodic`'s docstring is narrowed to the diagonal form.
- `core_reach_returns` (:407) has dropped `hy` (READ-5-C 8). The new docstring is right.
- `revisits_from_within`, with `blind_from_every_step` as a real call, is READ-5-C 9's form (see finding 4 for the premise).
- `readings_iff_counted` is READ-5-P 2's end form, plus `[DecidableEq C]` (reported). No point is needed for hidden configurations. `potential_set_iff_counted` carries the point.
- `Potential.and_differences` is READ-5-P 2's argued step. I checked it: the two differences are step-constant, so their conjunction is too.
- `threeCounted_not_readings` is sound: the flips at `c₁c₂` and `c₁c₃` are members, `reading_step` reads the flip at `c₁` alone, and `value_flip` changes the parity.
- `readings_of_counted` really needs neither premise. It handles a count of two that falls on one claim listed twice, through `formula`.
- `closure_symm_iff_dne` (SymmetryLadder:331) is exactly READ-5-P 4's and READ-5-X 7's end form.
- `potential_set_iff_form` is sound (finding 7 concerns the report only).

### Calls and cases (meaning)

- `period_of_image_list` and `orbit_lasso_of_list` really go through `Learning.lasso_of_held`, at the shifted orbit and at `reg := id`.
- `Law.statesBelow_held` at a list of every configuration does give `StatesBelow (fun n => o (Law.orbit T x n)) l.length`, with `closed` trivial. The CoarserSteps head is right.
- `present_forgets_as_case` is letter for letter `Law.present_forgets`, proved by one call. `unfoldLaw_never_returns`'s note on the fourth part's proof matches `joined/`.
- `Law.returns_iff_always_reachable` is a case of `returns_iff_reachable_of_period` by statement, through `idempotent_scale_of_list` and `idempotent_scale_iff`, as told.
- `exists_potential_iff`'s ← direction is `met_iff_even.mpr`, which is `walk_meets`, as the new docstring says.

### Wordings and citations

The rewritten sentences of READ-5-C 1, 3, 4, 10 and READ-5-X 5, 6 (C3), and of READ-5-P 5–10 and READ-5-X 2, 4 (P3), say what the Lean states. The ConjugateDV and ConjugatePairing heads now say "uniqueness and the triconjugate law, each on both sides". The citations of S14, S15, S16, S18, S19, S20, S21 and S24 now stay within what `review/LITERATURE.md` records ("as stated in S18"; S24 "snippets only", and "states only as balance exactly where a potential exists").

**What I read and did not:** I read BRIEF-9, BRIEF-7, BRIEF-8, BRIEF's "What we are doing", both lane reports, `joined-6/RESULT.md`, READ-5-C, READ-5-P and READ-5-X, the seven diffs and the changed theorems in full, the LITERATURE rows S14–S24 and 57–66, and the landed declarations listed at the top. I also checked the core build log for axioms, and glanced at the board's paragraph only to see where results are told. I did not read lanes Q3 and M3, the other Mathlib-side files, THE-LADDER.md, the call tables beyond their summary in RESULT, or any landed module beyond the declarations named. No Lean, build or script was run, so every "argued" above is by reading only.
