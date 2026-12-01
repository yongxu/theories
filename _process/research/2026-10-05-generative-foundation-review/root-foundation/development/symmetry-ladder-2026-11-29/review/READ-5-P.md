# Independent read RP: lane P's pushed Lean (row SY, fifth part, 29 November 2026)

AI-written, read only. Reader RP did not write the code. Scope (BRIEF-7): lane P's new and changed theorems (`lanes/P/REPORT.md`) in `joined-5/overlay/Becoming/{ConjugatePairing,WeightedCourses,SymmetryLadder}.lean` and `joined-5/symmetry-ladder/ConjugateDV.lean`, read against `review/REGISTER.md` section 1, `review/LITERATURE.md` and `review/scratch/calls-table-5.md`. Also read: `Gluing.lean` (`ParitySystem`, `Square`, `Gluing.Cycle`) and `Kernel/Modal.lean` (`Closed`, `Closed.not_entails`) under `L/becoming/Becoming/`, and the cited Mathlib declarations in `L/.lake/packages/mathlib`. No Lean was run. I checked that lane P's four files are byte-identical in `lanes/P/joined/` and `joined-5/`, and diffed them against `joined/` to fix the scope.

**Count.** I read 64 theorems: 58 new (ConjugatePairing 9, WeightedCourses 35, SymmetryLadder 12, ConjugateDV 2) and 6 changed (`row_not_edges`, `unseen_thrice`, `MapFamily.reaches_symm`, `not_entails_of_kernel`, `closed_iff_storage_cost`, and the docstring of `entails_iff_within_kernel`). Every statement says what its docstring says, with every premise. No statement is wrong, no wall is defective, none is vacuous and none is narrowed without saying so. The ten findings below concern seven theorems, two module heads and the lane's report. The other **57 theorems are sound and are not listed**.

Of the 11 walls, each witness meets every other premise of the theorem it is a wall for, premise by premise, and fails the conclusion. The walls: `no_fit_unbounded`; `course_needs_commuting`; `cancellation_needed`, for `Storage.cycle`, `no_storage_of_gaining_cycle` and `Conserving.same_net`; `antisymmetry_needed`, for `conserving_of_two_way` and `same_net`; `reverse_needed`, where `chosen` holds at `ψ = id` through `.nil` and `c₁`; `finite_states_not_enough`, which does not rest on the floor, since `φ true + n ≤ φ false` for every `n` fails over ℤ too; `OneSided.thrice_breaks`; `AllMaps.returns_without_inverses`; `FibreWalls.complete_needed`, which meets the commuting premise and the "only if" half of completeness, so it shows that the "if" half is what is needed; `FibreWalls.commuting_needed`; and `closure_symm_gives_dne`.

The register's end forms are reached exactly for G9, G23, G11, G12, G13, G24 and G36. G1 goes beyond its end form: the statement is universe-polymorphic, and it adds the general odd-count law. G49 and G50 are derived as the register asked.

Every claimed case and call is a real instance of the general theorem. `logMoment_biconj` goes through `triconj_le_both` and needs only `logMoment_conj`. `klCost_biconj` goes through `biconj_le_both` and needs only `klCost_conj'`. So each law does work in the Donsker–Varadhan instance: it spares one of the two conjugacy theorems.

## Findings, most serious first

1. **Module head and section 4 of `WeightedCourses` (lines 51–56 and 703). Overstated.**
   - *Statement.* Section 1's premises include `structure AddLaws … where add_assoc : ∀ a b c, M.add (M.add a b) c = M.add a (M.add b c); add_comm : ∀ a b, M.add a b = M.add b a` (lines 69–71), and `theorem Storage.cycle (laws : AddLaws M) (cancel : RightCancellative M) (h : Storage M P give take φ) {x : S} {g t : V} (c : Course M P give take x x g t) : M.le g t` (line 144). The walls cover commutativity (for `Storage.course` and `Conserving.course` only), right cancellation, antisymmetry and reverse steps.
   - *Claim.* "Each premise of section 1 and of (c) is needed", and the section header says the same.
   - *Problem.* No wall shows associativity is needed for any theorem. No wall shows commutativity is needed for `Storage.cycle`, `no_storage_of_gaining_cycle` or `Conserving.same_net`, since `course_needs_commuting` has no closed course.
   - *Smallest correction.* Docstring: "commutativity (for the course bounds), right cancellation, antisymmetry and reverse steps are each needed; associativity is not shown needed". Or add a commutative, non-associative unital scale as a wall.

2. **`oddCount_not_readings` (WeightedCourses.lean:569). Still short.**
   - *Statement.* `theorem oddCount_not_readings {K C : Type} (S : ParitySystem K C) {k : K} (odd : oddOver S.claims (S.counts k) = true) : ¬ ∃ (C' : Type u) (A : Type v) (P : Process C' A) (w : C' → A → Bool) (ι : C → C'), ∀ v, S.support k v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)`.
   - *Claim.* The report calls it "the general" law; the module head says "a parity constraint counting an odd number of claims is never such a set".
   - *Problem.* The flip argument stops at odd counts. A context counting four or more claims is not such a set either. Argued, not checked: take potentials `φ, φ₁, φ₂` reading `v`, `v + e_a + e_b` and `v + e_a + e_c`, all in the support because pair flips keep the parity. Then `φ + ((φ + φ₁) && (φ + φ₂))` is a potential, since an `&&` of two step-constant differences is step-constant, and it reads `v + e_a`, whose parity differs.
   - *End form in one line.* With `Distinct S.claims`, and a configuration for the empty case: `k`'s support is a set of potential readings exactly where `k` counts zero or two listed claims.

3. **`form_of_potential_set` (WeightedCourses.lean:647) and lane P's record "G1's dichotomy without `¬¬`". Still short: a wall is missing.**
   - *Statement.* `theorem form_of_potential_set … (rep : ∀ v, X v ↔ Potential parityGroup P w v) : (∀ v₀, X v₀ → ∀ v, X v ↔ ∀ x y, (∃ a, P.step x a y) → addParity (v x) (v₀ x) = addParity (v y) (v₀ y)) ∧ ¬ ¬ ((∀ v, ¬ X v) ∨ ∃ v₀ E, ∀ v, X v ↔ …)`.
   - *Claim.* The report lists the dichotomy without `¬¬` as a later improvement. The docstring says that with `potential_set_of_form` "this characterizes the potential sets".
   - *Problem.* The `¬¬`-free dichotomy implies weak excluded middle, so the record cannot be met axiom-free. Witness: `C = A = Unit`, `step _ _ _ := Q`, weight `true`. Then `X v ↔ ¬ Q`. The first disjunct gives `¬¬Q`. The second gives `X v₀`, because its right side holds at `v = v₀`, so it gives `¬Q`. Also, `potential_set_of_form` needs the decided disjunction while this theorem gives only its `¬¬`, so the two bracket the potential sets and form an iff only classically.
   - *Correction.* Replace the record with the wall `(∀ (C A : Type) P w X, rep → (∀ v, ¬ X v) ∨ ∃ v₀ E, …) → ∀ Q : Prop, ¬ Q ∨ ¬ ¬ Q`. In the docstring, write "characterizes, classically".

4. **`closure_symm_gives_dne` (SymmetryLadder.lean:301). Still short.**
   - *Statement.* `theorem closure_symm_gives_dne (h : ∀ (S : Type) (R : S → S → Prop), (∀ P : S → Prop, Closed R P → Closed R (fun x => ¬ P x)) → ∀ x y, «所闭» R x y → «所闭» R y x) : ∀ Q : Prop, ¬ ¬ Q → Q`.
   - *Claim.* "Classically the converse holds outright, so this is the end of the axiom-free form."
   - *Problem.* The converse is not only classical. Taking double-negation elimination as a hypothesis, it follows axiom-free from `closure_symm_unrefuted` in one line, so the end form is an iff.
   - *End form.* `h ↔ ∀ Q : Prop, ¬ ¬ Q → Q`, with ← given by `fun dne _ _ neg _ _ h => dne _ (closure_symm_unrefuted neg h)`.

5. **Module head of `WeightedCourses` (lines 54–56). Wrong as worded.**
   - *Claim.* "so a converse of `no_storage_of_gaining_cycle` needs more than finitely many configurations".
   - *Problem.* Read literally, this says a converse requires infinitely many configurations. The wall shows the opposite kind of fact: finitely many configurations are not enough.
   - *Correction.* "…needs a premise beyond finitely many configurations, such as a bound on what the parallel steps between two configurations give".

6. **"The truth-valued and the real instance now share three laws". Overstated as a count.**
   - *Where.* `lanes/P/REPORT.md:9`, `joined-5/RESULT.md:10`, and the head of ConjugateDV.lean (lines 22–25: "these two laws as well as uniqueness").
   - *Statement.* `biconj_le_both` is `triconj_le_both` on the transposed pairing, as its own docstring says ("the mirror of `triconj_le_both`").
   - *Problem.* The count gives the mirror pair `triconj_le_both`/`biconj_le_both` two places, while the mirror pair `conj_unique`/`conj'_unique` counts as one law.
   - *Correction.* "share uniqueness and the triconjugate law, each on both sides".

7. **`Walls.finite_states_not_enough` (WeightedCourses.lean:916–925). Overstated in the docstring.**
   - *Statement.* `(∀ x g t, Course natOrderedScale ladder (fun _ n => n) (fun _ _ => 0) x x g t → g = 0 ∧ t = 0) ∧ ¬ ∃ φ : Bool → Nat, Storage natOrderedScale ladder (fun _ n => n) (fun _ _ => 0) φ`. This is sound.
   - *Claim.* A converse "needs … a length on courses to remove their cycles, which `Course` does not carry".
   - *Problem.* That is a route to a proof, not a need the wall shows.
   - *Correction.* "a proof by cycle removal would want a length on courses, which `Course` does not carry (argued, not shown)".

8. **`biconj_le_both` (ConjugatePairing.lean:132–140; module head, lines 19–21 and 35–37). Citation.**
   - *Statement.* `theorem biconj_le_both {f h : T → V} {g₀ k : O → V} (hf : ConjOf' M κ f g₀) (hk : ConjOf M κ f k) (hh : ConjOf' M κ h k) : ∀ t, M.le (f t) (h t) ∧ M.le (h t) (f t)`. Here "closed" means a conjugate of something.
   - *Claim.* "the abstract part of the Fenchel–Moreau theorem (`f** = f` for a closed `f`; S18)".
   - *Problem.* S18 states `f = f**` for proper `f` exactly where `f` is convex and lower semicontinuous. That is closedness in the other sense. Its content, that such `f` are conjugates, is not here; what is here is `f*** = f*`. S18 is an encyclopedia page, so BRIEF-6 asks for "as stated in".
   - *Correction.* "the order-theoretic half of Fenchel–Moreau: a conjugate is its own biconjugate; that every convex lower-semicontinuous function is a conjugate (as stated in S18) is not here".

9. **`CycleEdges.exists_potential_iff` (WeightedCourses.lean:520–526). Citation.**
   - *Statement.* `theorem exists_potential_iff (n : Nat) (pol : Nat → Bool) (close : Bool) : (∃ v, Potential parityGroup (process n) (weight pol close) v) ↔ polarity n pol close = false`.
   - *Claim.* The docstring calls the iff "the odd-cycle case of the `Z₂` All-vs-Nothing and cohomology obstruction (S20, S21)".
   - *Problem.* The obstruction gives the → direction, which is the one LITERATURE row 58 marks, on `even_of_potential`. The ← direction (an even cycle has a potential) is the walk of `Gluing.Cycle.walk_meets`.
   - *Correction.* "its → direction is the odd-cycle case of …".

10. **`potential_iff_of_member` (WeightedCourses.lean:590–598). Citation.**
    - *Statement.* `theorem potential_iff_of_member … (h₀ : Potential parityGroup P w v₀) (v : C → Bool) : Potential parityGroup P w v ↔ ∀ x y, (∃ a, P.step x a y) → addParity (v x) (v₀ x) = addParity (v y) (v₀ y)`.
    - *Claim.* "For gain graphs this is the switching of a balanced gain (Zaslavsky; S24, reached through snippets only)".
    - *Problem.* S24, as LITERATURE reports it, states only that a gain graph is balanced exactly where it has a potential. It does not state that two potentials differ by a function constant along the steps.
    - *Correction.* "related to the switching of a balanced gain (S24, through snippets only); here: two potentials differ by a function constant along the steps".

**Counts by category:** wrong 1 (#5), overstated 3 (#1, #6, #7), still short 3 (#2, #3, #4), citation 3 (#8–#10), wall defective 0, vacuous 0, narrowed silently 0.

**Outside scope, noted only.** First, `joined-5/symmetry-ladder/StorageExists.lean:18–20` still gives "an infinite state space" as the `Ramp` wall's cause. Register G8 asks for this to be fixed, since by D5 the wall rests on the floor `0 ≤ φ`, and the file is unchanged since `joined/`. Second, `not_entails_of_kernel` is now an alias of `Closed.not_entails`, which makes it a candidate to retire at landing under rule 4.

What I read and did not: I read in full the four files of lane P's scope in `joined-5/`, their diffs against `joined/`, the register rows G1, G8, G9, G11–G13, G23, G24, G36, G49, G50, G61 and G67, sections 2–4 of the register, LITERATURE S16–S24, and the declarations named above in `Gluing`, `Kernel/Modal`, `Kernel/DissipativeOpen` and Mathlib. I did not read the other lanes' files, THE-LADDER.md, the board, or R1–R4 and SWEEP, and I ran no Lean, build or script.
