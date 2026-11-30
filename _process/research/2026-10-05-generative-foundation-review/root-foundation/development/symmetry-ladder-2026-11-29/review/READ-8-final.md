# READ-8-final: FRONT.md and INDEX.md after the corrections

Reader: did not write the page. Read only, no Lean run. Lean statements opened in `joined-7/` for: `Law.Returns` (docstring of `inCore_iff_returns`), `ClosedClass`, `ClassReps`, `MarkovConserved.gap`, `SchwarzGap.gap` / `gapOf`, `Potential`, `eventually_returning`, `inCore_iff_returns`, `returns_iff_reachable_of_returning_after`, `idempotent_scale_iff`, `coreFamily_eq_resAct`, `family_blind_on_open_course`, `blind_from_every_step`, `avg_spread`, `gaps_sum_tendsto_classes`, `sum_conserved_classes`, `conserved_eq_sum_classes`, `baezFong_thm3`, `conserved_and_square_iff_by_kraus`, `fixed_and_square_iff_commute`, `covariant_of_fixed_isometry`, `fixed_iff_commute_of_faithful_state`, `dualFaithful_iff_posDef`, `stable_automorphism`, `potential_iff_loops_trivial`.

## Part 1. Findings not answered

READ-7-front: all 14 answered (1 to 10 and 12 to 14 fixed as proposed; 11 fixed by the "Reading:" marker and the plain form in the Answer; 13 by the Albert and Jiang row; 14 in INDEX).

READ-7-opening:
- O6a. "The kernel had no group as an object, no theorem relating symmetry to conservation in an open system, and no account of what survives a change of scale." Still an unhedged claim of absence, with no "found no". Not changed and no reason on the page.
- O6b. "several are tied to the kernel by proof": the kernel modules are still not named (RESULT.md names them, e.g. SchwarzGap imports `Becoming.Kernel.Enriched`).
- O5. The Reading's first sentence "The symmetric laws physics states describe what returns" is still a physics statement. It sits under "Reading:", but the reader asked for the hedge "if one takes ...". Also the Reading section's "that is where symmetric laws of the kind physics states can hold" stays.

READ-7-cold (the glossary and the example answer the five most important terms and the Reading contradiction is fixed). Not answered, with no reason on the page:
- "Kernel", "Lean", "Board row SY", `joined-7/`, "lane reports" are still not explained.
- Terms still used without a gloss: orbit, pre-period, period (finding 1), faithfully, isometry, unitary, automorphism, storage, supply, conjugate, pairing, ordered scale, truth values, parity system, context, claim, decided equality, axiom-free, Specker, CHSH, Mermin-Peres, log-moment, Donsker-Varadhan.
- The second half of the question ("put together coherently") is answered only by "build cleanly on the standard axioms" and the Reading; the page does not say what coherence means here. (Cold reader's remaining main point.)
- The sentence "the formal shape of the project's sentence that a fixed value cannot be counted on, ours included" still points at an unnamed sentence.

If the page is meant for a newcomer these are real; if it is meant for the project's readers, deliberate leaving with one line saying so would answer them.

## Part 2. New findings from the corrections

Every changed sentence not listed below says no more than its statement. In particular: "Words used" on law/returns, reading, conserved on average, closed class, channel and dual map match the Lean (`Returns`: "some positive number of steps brings it back"; `ClosedClass`: `closed` plus `connected`, so "cannot leave and can move around in" is exact; conserved is `avg P f i = f i` at every state); finding 1 matches `inCore_iff_returns`, `coreFamily_eq_resAct`, `resAct_not_faithful`, `returns_iff_reachable_of_returning_after` (premise `∃ N, ∀ y, Returns (orbit y N)` is "every orbit returns from one common step on"); finding 2 matches `eventually_returning` (returns under the reduced law from step k on), `family_blind_on_open_course` and `blind_from_every_step` (now separate); the table and the core storage sentence match; "readings conserved on average correspond exactly to assignments of one value to each closed class" is the pair `conserved_eq_sum_classes` (f is determined by its values on the representatives) and `sum_conserved_classes` (any `v` gives a conserved reading with value `v c` on the class of `c`).

1. **Potential gloss, "Words used".**
   Sentence: "A **potential** assigns a value to each point so that each step's weight is the difference of the values at its ends."
   Statement: `Potential P w φ := ∀ x a y, P.step x a y → φ y = K.mul (φ x) (w x a)` in a group `G`, not necessarily additive or commutative.
   Verdict: slightly narrower than the Lean (difference exists only for an additive group; in general it is a quotient `φ x⁻¹ · φ y`). Harmless for the two-element group of finding 5, wrong for the general statement of `potential_iff_loops_trivial`.
   Reword: "so that across each step the value after is the value before combined with the step's weight."

2. **Worked example, "Words used".**
   Sentence: "its square gap is how much that chance is settled by the next step."
   Statement: `gap P f i = ∑ j, P i j * (f j - f i)^2`, the expected squared change of `f` over one step. The chance `h` of ending in the first absorbing state satisfies `h = P h` (conserved on average) in a finite chain, and `gap P h i` is zero at the two absorbing states and positive where the next step can move the chance.
   Verdict: true as a plain reading, but "how much ... is settled" suggests the size of the change rather than its expected square, and the example is stated with no hint that the gap is zero at absorbing states, where the chance is already settled. Not wrong; one reader may take "how much" as a linear quantity.
   Reword: "its square gap at a state is the expected squared change of that chance in the next step; it is zero at the two absorbing states."

3. **Finding 4, "the summed gaps converge ... Their limit is the variance".**
   Statement: `gaps_sum_tendsto_classes` is about `∑ t<n, avgPow P t (gap P f) i`, the expected gaps `Pᵗ gap` at the run's starting state `i`, with limit `∑_{c∈R} classLimit c i * (f c - f i)^2`.
   Verdict: the sentence omits "expected" and "from the state i"; as written the gaps could be read as gaps along one path. The Words-used definition of square gap ("expected square of its change over one step") covers one step only.
   Reword: "For every stochastic chain, a reading conserved on average has its expected gaps from any start summing to a convergent total. That total is the variance of f's value on the closed class the run enters."

4. **Answer, third bullet, "the same gap".**
   Sentence: "In a quantum channel the same gap is a sum of squares".
   Statement: `classical_gap_of_conserved` identifies the diagonal quantum gap with the chain's gap for a conserved reading only; `gap_eq_sum_sq` needs `∑ Kᵢᴴ Kᵢ = 1`.
   Verdict: "the same" is the conserved diagonal case, not every reading. Minor; the page says "conserved on average" earlier in the same bullet, so the premise is nearby.
   Reword: "In a quantum channel the analogous gap is a sum of squares ...".

5. **Answer, "which build cleanly on the standard axioms".**
   Statement: 2 of 416 theorems use no axiom and the six core modules have an empty report.
   Verdict: true as "at most"; not wrong.
   Reword: "which build on at most the standard axioms".

No new finding is wrong in the strict sense; items 1 and 3 are the ones worth fixing (item 1 states less than the Lean in a gloss that is cited for a general-group theorem, item 3 drops a premise word).
