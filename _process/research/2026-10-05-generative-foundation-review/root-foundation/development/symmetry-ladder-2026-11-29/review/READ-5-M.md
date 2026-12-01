# Independent read RM: lane M's pushed Lean (row SY, fifth part, 29 November 2026)

*Reader RM, AI-written, 29 November 2026, 23:57. I did not write this code. Read only: no Lean runs, builds or scripts. Scope (BRIEF-7): lane M's new and changed theorems (`lanes/M/REPORT.md`) in `joined-5/symmetry-ladder/{MarkovConserved,OpennessStorage,LocksAndSpread,TwoStateFlow}.lean`, checked against the register rows G6, G7, G10, G16, G40, G43–G46, G71, G72, G74 (`review/REGISTER.md`), against `review/LITERATURE.md`, and against the call table `review/scratch/calls-table-5.md`. The four files in `joined-5/` are byte-identical to lane M's copies in `lanes/M/joined/`.*

## Verdict in brief

There are no wrong statements, no defective walls, no vacuous premises and no silent narrowing. The four pushed rows reach or go past the end forms the register wrote out:

- G10: the pointwise form, the inequality form (here even with `P f = f` only at the one state), the commutation form, and Baez–Fong Theorem 3 on distributions.
- G6: forms (1) and (2) exactly, plus the closed-class form.
- G7: (a) for any matrix, not only stochastic ones; (c) for any set of representatives.
- G16: every `gen a b` with real `a b`, not only stochastic ones.

I checked all 11 walls premise by premise. Each witness meets every other premise of the theorem it is a wall for, and fails that theorem's conclusion. I also checked the 21 claimed cases and calls for meaning. Each old statement is a true instance of the new one. Five of them are identity calls kept as old names (`eq_zero_of_absorbing_as_case`, `conserved_and_square_iff_by_gap`, `gap_zero_by_markov`, `spread_absorbing`, `position_conserved`), and the report calls them calls, not cases.

The findings are about tellings, citations and joins: citation 2, overstated 3, still short 3; wrong 0, wall defective 0, vacuous 0, narrowed silently 0. I read about 105 new or changed declarations. Eight are named below, every one for a docstring, citation or join reason. The other 97 are sound as stated.

## Findings, most serious first

**1. `SymmetryLadderJ.conserved_eq_sum_classes` (LocksAndSpread.lean:703–714) and the module head (:60–63). Citation.**
- Statement: `theorem conserved_eq_sum_classes {P : ι → ι → ℝ} (hP : Stochastic P) {R : Finset ι} (hR : ClassReps P R) {f : ι → ℝ} (hf : ∀ i, avg P f i = f i) (i : ι) : f i = ∑ c ∈ R, f c * classLimit P c i`.
- Claim: "Known: Kemeny and Snell, *Finite Markov Chains*, as stated in the secondary pages cited at `review/LITERATURE.md` S11 and S13." The head adds that "their dimension is the number of closed classes" is known from the same pages.
- What LITERATURE supports: S11's secondary pages state only Kemeny–Snell's absorbing-chain results (`N = (I − Q)⁻¹`, `B = NR`) and lumpability, not closed classes of several states. S13 is a different source ("MIT 6.436J lec 24 and others"). It was reached through search snippets only, "the exact source was not pinned down", and LITERATURE does not attribute it to Kemeny–Snell. §3 item 7 calls the several-class form "standard results whose sources were reached only through snippets (S13, S12)". So no page LITERATURE read ties Kemeny–Snell to the form proved here. (The register's G7 row writes "Kemeny–Snell", but LITERATURE does not bear that out.)
- Smallest correction, in both places: "Known as a standard result (search snippets of lecture notes, `LITERATURE.md` S13; source not pinned down). Its absorbing case is Kemeny–Snell's `B = NR`, as stated in the secondary pages at S11; the book was not opened."

**2. `SymmetryLadderJ.gaps_sum_tendsto_spread` (LocksAndSpread.lean:343) beside `gaps_sum_tendsto_absorbed` (:858). Still short (a join not made).**
- Statements:
  - `theorem gaps_sum_tendsto_spread {P : ι → ι → ℝ} (hP : Stochastic P) (hreach : ∀ i, ∃ a, Absorbing P a ∧ Reach P i a) {f : ι → ℝ} (hf : ∀ i, avg P f i = f i) {m M : ℝ} (htwo : ∀ a, Absorbing P a → f a = m ∨ f a = M) (i : ι) : Tendsto (fun n => ∑ t ∈ range n, avgPow P t (gap P f) i) atTop (𝓝 (spread m M f i))`
  - `theorem gaps_sum_tendsto_absorbed … : Tendsto (fun n => ∑ t ∈ range n, avgPow P t (gap P f) i) atTop (𝓝 (∑ a ∈ univ.filter (Absorbing P), absorbLimit P a i * (f a - f i) ^ 2))`
- These are two routes to one limit. The first goes through `avgPow_spread_tendsto_zero` and the lock law; the second goes through the closed classes. Neither proof calls the other.
- What the telling claims: the report's page edit for finding J says "the two-valued premise only names the limit `V`". As things stand, that sentence is a reading, not a proof term.
- End form, one line: prove `gaps_sum_tendsto_spread` from `gaps_sum_tendsto_absorbed`, `conserved_eq_sum` and `sum_absorbLimit_eq_one`, by the identity `∑ₐ Bₐ (xₐ − μ)² = (M − μ)(μ − m)`, which holds when every `xₐ ∈ {m, M}`, `∑ Bₐ = 1` and `∑ Bₐ xₐ = μ`. Otherwise keep the page sentence worded as a reading.

**3. Module head of LocksAndSpread.lean (:47–54), and REPORT G40. Overstated.**
- Claim: "Walls (section 7), one for each premise that had none:", followed by a list.
- What is true: the list matches the walls that were built. Read as universal, though, the opening says more. Several premises in these four files still have no wall:
  - `hreach` in `gaps_sum_tendsto_spread`. The swap `swap2` with `f = 1`, `m = 0`, `M = 2` would serve: `htwo` holds vacuously, the summed gaps are `0`, and `V = 1`.
  - `hreach` in `mass_off_tendsto_zero`. The swap would serve: `offAbsorbing = 1` and `Pⁿ 1 = 1`.
  - `hreach` in `gaps_sum_tendsto_absorbed`. The swap does not serve, because the two sides agree there. A witness: `0 ↔ 1` swapping, `2` resting, `3 → 0` and `3 → 2` with chance `1/2` each, and `f = (0, 0, 1, 1/2)`. From `3` the summed gaps tend to `1/4`, while the absorbing-only sum is `1/8`.
  - Nonnegativity in `const_along_iff_commute`: see item 7.
  - Nonnegativity in `telescope_le`: the lane records this one.
- Smallest correction: "Walls (section 7), one for each premise listed in register row G40, and one for nonnegativity in the lock law".

**4. `SymmetryLadderJ.gaps_sum_tendsto_classes` (LocksAndSpread.lean:740): the module head (:39–40) and REPORT G6. Overstated.**
- Statement: `theorem gaps_sum_tendsto_classes {P : ι → ι → ℝ} (hP : Stochastic P) {R : Finset ι} (hR : ClassReps P R) {f : ι → ℝ} (hf : ∀ i, avg P f i = f i) (i : ι) : Tendsto (fun n => ∑ t ∈ range n, avgPow P t (gap P f) i) atTop (𝓝 (∑ c ∈ R, classLimit P c i * (f c - f i) ^ 2))`.
- Claim: the head says "with no premise on the chain", and REPORT G6 says "with no premise at all". But `Stochastic P` is a premise on the chain, and `hR` and `hf` are premises too. The theorem's own docstring is correct ("with no other premise").
- Smallest correction: "with no premise beyond a transition matrix, a set of representatives `R` and `P f = f`" in the head and in the report.

**5. Module head of LocksAndSpread.lean (:64). Citation (minor).**
- Claim: "uniqueness for the Dirichlet problem, as stated in the lecture notes cited at S12".
- What LITERATURE says: S12 was reached through "Search snippets of the lecture only". The same citation at OpennessStorage.lean:221–223 (`eq_zero_of_reach_set`) does add "(reached through search snippets only)".
- Smallest correction: add "(search snippets only)" here.

**6. `SymmetryLadderJ.telescope_sq` (LocksAndSpread.lean:475). Still short (a duplicated proof).**
- Statement: `theorem telescope_sq {P : ι → ι → ℝ} (hrows : ∀ i, ∑ j, P i j = 1) {f : ι → ℝ} (hf : ∀ i, avg P f i = f i) (n : ℕ) (i : ι) : ∑ t ∈ range n, avgPow P t (gap P f) i = avgPow P n (fun j => f j ^ 2) i - f i ^ 2`.
- Claim: its docstring says it is "the case `m = M = 0` of `telescope`, proved directly". It is that case: `spread 0 0 f = -f²`, and `Pⁿ` is linear. But it is proved again by its own induction, which is the G44 pattern this lane was set to remove (rule 4).
- End form: `telescope_sq` as a call of `SymmetryLadderG.telescope hrows hf 0 0 n i`, then `avgPow_sub`/`avgPow_add` and `ring`.

**7. `SymmetryLadderD.const_along_iff_commute` (MarkovConserved.lean:186). Still short (minor), with no wall for its premise.**
- Statement: `theorem const_along_iff_commute [DecidableEq ι] {P : ι → ι → ℝ} (hnn : ∀ i j, 0 ≤ P i j) (f : ι → ℝ) : (∀ i j, 0 < P i j → f j = f i) ↔ Matrix.diagonal f * Matrix.of P = Matrix.of P * Matrix.diagonal f`.
- The statement is sound, and the docstring says what it proves. Nonnegativity is used only to turn `P i j ≠ 0` into `0 < P i j`.
- End form: `(∀ i j, P i j ≠ 0 → f j = f i) ↔ diagonal f * of P = of P * diagonal f`, with no premise.
- The premise is needed for the → direction, but no wall shows it. A witness: `signedW` with `f = (0, 0, 1)`. Then `f` is constant along every positive step, yet entry `(0, 2)` of the commutator is `(0 − 1)·(−1) = 1`.

**8. Docstring wording, TwoStateFlow.lean :24–26 (module head), :163 (`gen_mul_eig`), :189 (`coarsen_fixed_iff_gen`), and LocksAndSpread.lean :874–877 (`swap_square_wall`). Overstated (minor).**
- `theorem gen_mul_eig (a b c d : ℝ) : 1 - ((1 - a) * c + a * (1 - d)) - (b * (1 - c) + (1 - b) * d) = (1 - a - b) * (1 - c - d)` is an identity of numbers. Its docstring ("The second eigenvalue `1 - a - b` multiplies under composition") and the head ("with second eigenvalue `1 - a - b`") name the quantity an eigenvalue, which is true but not proved here.
- `theorem coarsen_fixed_iff_gen (a b : ℝ) : coarsen (gen a b) = gen a b ↔ gen a b = 1 ∨ a + b = 1` is titled "exactly where the identity or of rank one". The rank is not proved; the parenthesis "(the two rows equal)" is what `a + b = 1` says.
- `theorem swap_square_wall : … ∧ ¬ (∀ i j, 0 < swap2 i j → alt j = alt i)` is told as "the reading changes along every step". The statement proves only that `f` changes along some step, which is all the wall needs.
- Smallest correction: "`1 - a - b` (the second eigenvalue; not proved as such here)", "the identity or the two rows equal", and "changes along a step".

## Notes (not findings)

- **Cosmetic gaps in two walls.** `signed_absorbing_wall` states only `∑ j, signedW 0 j = 1`. The other rows also sum to one (`signed_square_wall.1`), so the wall is valid, but on its own it does not record the full premise. `closed_not_connected_wall`'s first conjunct `∀ i j, 0 < idChain i j → True` is closedness of the set of all states, which holds for every chain, so it carries no content.
- **Old proofs and names kept.**
  - `tv_P` and `coarsen_iter` keep their old proofs beside `tv_gen` and `coarsen_iter_gen`, which they are cases of.
  - `square_fixed_iff_gap_zero` is now called by nothing.
  - The register asked to retire `eq_zero_of_absorbing_as_case`; it is kept as an identity call, under the lane's stated policy that old names stay as calls.
  - `conserved_and_square_iff_by_gap` names a route it no longer takes, as the lane flagged.
- **What the "variance" reading rests on.** Telling `gaps_sum_tendsto_classes` as "the variance of the value of the class entered" rests on `conserved_eq_sum_classes` (the mean), `sum_classLimit_eq_one` (total mass one), and on `classLimit ≥ 0`, which follows from `classInd_nonneg` and `avgPow_ge` but is not stated. "Entrance chance" is a reading of a supremum of matrix powers, and the module head says no path measure is formalised.
- **The Baez–Fong citation is sound.** `baezFong_thm3` is cited correctly: S2 was read in full text, Theorem 3 is the discrete-time form for a stochastic operator on a σ-finite space, and "their `U` our `Pᵀ`" holds, because `[diag f, Pᵀ] = 0` is the transpose of `diag f · P = P · diag f`. The Doob citations say "as stated in" S10, which LITERATURE marks as verified from lecture notes.

*What I read: BRIEF-7, BRIEF.md's lanes D and E, lanes/M/REPORT.md, the register rows and §§2–4, LITERATURE.md, the call table's lane-M rows, the four files in full, the old `joined/` versions of the changed statements, and the four axiom logs. I did not read THE-LADDER.md, the page edits proposed, lane Q's importers, `lanes/M/probe/`, or the board, and I ran no Lean.*
