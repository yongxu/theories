# Lane P3 (fix-and-push round, BRIEF-8): report

AI-written, 30 November 2026. Saved by the coordinating session from the lane's final message (the harness refuses report files from subagents). Work copy `lanes/P3/joined/`; edited `overlay/Becoming/{WeightedCourses,SymmetryLadder,ConjugatePairing}.lean` and `symmetry-ladder/ConjugateDV.lean` (docstring only); `run-mathlib-P3.sh`, `core-build-P3-3.log`, `symmetry-ladder/runs-P3.log`.

Counts: 14 items (READ-5-P findings 1–10; READ-5-X items 1, 2, 4, 7, where X1 is P1 and X7 is P4): pushed 2, wall 2, fixed 8, derived 0, recorded 0, with two side records. No public name or old statement changed (a signature script against `joined-5` found none gone or changed).

## READ-5-P

1. **Walls.** `Walls.assoc_needed`: a commutative, right-cancelling loop of order six ordered by equality, where `(b+b)+d = c` and `b+(b+d) = b`; a conserving storage on two configurations has a closed course giving `b` and taking `c`; so associativity is needed in `Storage.course`, `Conserving.course`, `Storage.cycle`, `no_storage_of_gaining_cycle`, `Conserving.same_net`. `Walls.cycle_needs_commuting`: commutativity for the cycle bound, the gaining-cycle theorem and `same_net`, on lists (associative, right-cancelling by the new `append_right_cancel`, antisymmetric), a conserving storage and a course giving `[false,true]` and taking `[true,false]`. The module head and section 4 header list exactly the theorems the walls cover.
2. **Pushed.** `readings_iff_counted`: given `[DecidableEq C]` and `Distinct S.claims`, `k`'s support is a set of potential readings (hidden configurations allowed) ↔ `countedClaims S k = 0 ∨ countedClaims S k = 2`. The new step is `threeCounted_not_readings` (three or more counted claims is never such a set), via `Potential.and_differences` (φ + ((φ+φ₁) && (φ+φ₂)) is again a potential). The "if" half `readings_of_counted` needs neither premise. `potential_set_iff_counted`: the same iff with the claims themselves as configurations, given one claim. Wall `readings_need_distinct` (one claim listed four times, all assignments readable). `[DecidableEq C]` is a premise added for flipping single claims; no proof of the iff without it.
3. **Wall.** `dichotomy_gives_wem`: the dichotomy without `¬¬`, for all processes at `Type`, gives `∀ Q, ¬Q ∨ ¬¬Q`. Also pushed `potential_set_iff_form`: given `(∃ v, X v) ∨ ¬∃ v, X v`, being a potential set ↔ the two forms. The docstring says "characterizes, classically".
4. **Pushed.** `closure_symm_iff_dne`: (closure symmetry for every relation whose invariants are closed under negation) ↔ `∀ Q, ¬¬Q → Q`.
5. **Fixed.** The head: a converse "needs a premise beyond finitely many configurations, such as a bound on what the parallel steps between two configurations give".
6. **Fixed.** ConjugateDV and ConjugatePairing heads: "share uniqueness and the triconjugate law, each on both sides". The "three laws" wording remains in `joined-5/RESULT.md:10` and `lanes/P/REPORT.md:9` (not this lane's files).
7. **Fixed.** "a proof by cycle removal would want a length on courses… (argued, not shown)".
8. **Fixed.** "the order-theoretic half of Fenchel–Moreau: a conjugate is its own biconjugate; that every convex l.s.c. function is a conjugate (as stated in S18) is not here", in the docstring and both places in the module head; closing paragraph re-cited S16/S19/S18.
9. **Fixed.** "Its → direction is the odd-cycle case…; ← is the walk of `Gluing.Cycle.walk_meets`."
10. **Fixed.** "Related to the switching of a balanced gain (S24, snippets only), which S24 states only as balance iff a potential; here two potentials differ by a function constant along the steps."

## READ-5-X

1: as P1. 2: fixed; the head and `form_of_potential_set` say "on the claims themselves", axiom-free only given decided membership, and general reading sets through a map are not characterized (the board sentence needs the same narrowing). 4: fixed; `line_not_edges` and the head say it rests on flipping alone (the board needs the reader's parenthesis). 7: as P4.

## Builds (9 Lean runs through `leanq.sh`)

Core (`core-build-P3-3.log`), the three lane modules and the three importers: exit 0, no warnings, `unclean: []`, `with_axioms: {}` for every module. ConjugatePairing 20 (26), unchanged; WeightedCourses 116 (162), from 79 (110); SymmetryLadder 56 (85), from 55 (84); CoarserSteps 30, RecurrentCore 45, ReturnInReadings 59, unchanged. Mathlib side: the four new core oleans copied into the copy's `oleanpath`; ConjugateDV (docstring only), ReflectionPairing and RealStorage compile with exit 0 and empty logs; no new Mathlib-side theorems.

Noted outside scope: `StorageExists.lean:18–20` still gives "an infinite state space" as the `Ramp` wall's cause (register G8); `not_entails_of_kernel` is a candidate to retire at the landing.
