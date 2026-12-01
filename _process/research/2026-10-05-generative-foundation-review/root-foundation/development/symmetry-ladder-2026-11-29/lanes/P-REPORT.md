# Lane P (push lane of BRIEF-6): pairing, potentials and symmetry

AI-written, 29 November 2026. Saved by the coordinating session from the lane's final message, because the harness refused the lane's own write. Scratch only; nothing landed. Work copy `lanes/P/joined/` (a `cp -R` of `joined/`); edited only `overlay/Becoming/{ConjugatePairing,WeightedCourses,SymmetryLadder}.lean` and `symmetry-ladder/ConjugateDV.lean` there, and added `axioms/PAxioms.lean` and `lanes/P/run-mathlib-P.sh`. `CoarserSteps`, `RecurrentCore`, `ReturnInReadings` are byte-identical to `joined/`.

Counts: pushed 5 (G9, G1, G23, G12, G24); walls 3 (G11, G13, G36); derived 2 (G50, G49); recorded as primary outcome 0. Secondary records: a law for when a conjugate exists; G1's dichotomy without `¬¬`; the G8 converse. No public name renamed or removed and no statement changed (every signature compared with `joined/`).

## Rows

- **G9, pushed.** `ConjugatePairing.biconj_le_both : ConjOf' M κ f g₀ → ConjOf M κ f k → ConjOf' M κ h k → ∀ t, M.le (f t) (h t) ∧ M.le (h t) (f t)`, the mirror of `triconj_le_both`, by `triconj'` and `conj'_unique`. A closed cost is a conjugate of its own conjugate (`conj'_of_closed`, `conj_of_closed`). Galois form `ConjOf.fits_iff`, `ConjOf'.fits_iff`; characterizations `conjOf_iff_fits_iff`, `conjOf'_iff_fits_iff`; `conj_le_iff_of_closed` (on closed costs the conjugate reverses and reflects the order). Cases: `SymmetryLadder.unseen_kept_unseen` calls `biconj_le_both`; `ConjugateDV.klCost_biconj` (`KL** = KL`) calls `biconj_le_both`, `logMoment_biconj` (`Λ** = Λ`) calls `triconj_le_both`. So the truth-valued and the real instance now share three laws: uniqueness, `triconj_le_both`, `biconj_le_both`. Wall `no_fit_unbounded` (over `Nat`, `κ t () = t`, `f = 0`: nothing fits). Recorded: when a conjugate exists (needs residuation and suprema as data).
- **G50, derived.** `unseen_thrice` keeps its statement; proof is `kept_unseen_kept` read through `kept_iff_unseen_of_symm`, `kept_congr`, `unseen_congr`. Wall for `symm`: `OneSided.thrice_breaks`. Docstrings cite Mathlib's `upperPolar_lowerPolar_upperPolar` and `Set.centralizer_centralizer_centralizer`.
- **G1, pushed past the register's end.** `MerminPeres.line_not_edges : ∀ l, ¬ ∃ (C' : Type u) (A : Type v) P w (ι : Cell → C'), ∀ v, support l v ↔ ∃ φ, Potential parityGroup P w φ ∧ ∀ c, v c = φ (ι c)`: every line, hidden configurations allowed. Case of the general `oddCount_not_readings` (no context of any `ParitySystem` counting an odd number of the listed claims is a set of potential readings), on `readings_flip`, `parity_value_flip`. `row_not_edges` keeps its statement and is a call. The characterization of potential sets (register: record) is proved for processes on the claims themselves: `potential_set_of_form` (the empty set, and any set of assignments differing from a base alike across a relation, is a potential set); `form_of_potential_set` (every potential set has the second form around each member, and one of the two forms up to `¬¬`); pieces `potential_iff_of_member`, `potential_of_relation`, `no_potential_of_point`.
- **G23, pushed.** `CycleEdges.potential_iff : Potential parityGroup (process n) (weight pol close) v ↔ ∀ k ∈ edges n, (system n pol close).support k v`; `exists_potential_iff : (∃ v, Potential …) ↔ polarity n pol close = false`, by `met_iff_even`.
- **G11, wall.** `closure_symm_gives_dne : (∀ (S : Type) R, (∀ P, Closed R P → Closed R (¬ P ·)) → ∀ x y, «所闭» R x y → «所闭» R y x) → ∀ Q : Prop, ¬¬Q → Q`; witness `DNE.step Q`. So the double negation in `closure_symm_unrefuted` is the end of the axiom-free form.
- **G12, pushed.** `MapFamily.reaches_symm_iff : (∀ x y, G.Reaches x y → G.Reaches y x) ↔ ∀ g, G.mem g → ∀ x, ∃ h, G.mem h ∧ h (g x) = x`; `reaches_symm` is a call. Wall `AllMaps.returns_without_inverses`.
- **G13, walls.** `FibreWalls.complete_needed` (with `{id}` the law commutes and the reading "is `c`" is constant on orbits, yet fibres are not consistent); `FibreWalls.commuting_needed` (with `{id, swapAB}` the reading is complete on orbits and fibres are not consistent).
- **G24, pushed.** `closed_iff_storage_levels (M : OrderedScale V) P k (below : M.le lo hi) (strict : ¬ M.le hi lo) : Closed (procStepRel P) (k · = true) ↔ WeightedCourses.Storage M P (fun _ _ => M.zero) (fun _ _ => M.zero) (fun x => cond (k x) lo hi)`; `closed_iff_storage_cost` is its case at `natOrderedScale`, levels 0 and 1.
- **G36, walls** (`WeightedCourses.Walls`): `course_needs_commuting` (on `List Bool` under `++` the course bound fails; `¬ AddLaws` derived); `cancellation_needed` (`or` on `Bool` ordered by implication: the cycle bound fails and two courses carry different nets; `¬ RightCancellative` derived); `antisymmetry_needed` (`le := True`); `reverse_needed` (`fork`: loops trivial, two courses disagree, chosen products not a potential; `¬ Reversible` derived); the `symm` wall is `OneSided.thrice_breaks`.
- **G49, derived.** `not_entails_of_kernel := Closed.not_entails hClosed hEnt hRel hFails`; docstring fixed.
- **Extras.** G8: wall `Walls.finite_states_not_enough` (on `Bool`, one step `false → true` for each `n` giving `n`: no closed course gains, yet no storage exists); the converse stays recorded. G67: `entails_iff_within_kernel`'s docstring now describes the statement as coinduction.

## Builds and axioms

Core, final run (`lanes/P/joined/core-build-P5.log`; `build_dir` `~/.cache/becoming-lean/scratch/overlay-fc96cdffd87db0b1`): exit 0, `unclean: []`, no warning.

| Module | Theorems (declarations) | Before | `with_axioms` |
|---|---|---|---|
| ConjugatePairing | 20 (26) | 11 (16) | {} |
| WeightedCourses | 79 (110) | 44 (62) | {} |
| SymmetryLadder | 55 (84) | 43 (64) | {} |
| CoarserSteps | 22 (26) | unchanged | {} |
| RecurrentCore | 22 (26) | unchanged | {} |
| ReturnInReadings | 43 (53) | unchanged | {} |

Mathlib side, against the final oleans in `lanes/P/joined/oleanpath/Becoming/`: `ConjugateDV` (9 theorems, was 7), `RealStorage`, `ReflectionPairing` each exit 0 with an empty log. Axioms (`axioms/PAxioms.log`): `klCost_biconj`, `logMoment_biconj` on `propext`, `Classical.choice`, `Quot.sound`; `biconj_le_both`, `unseen_kept_unseen`, `line_not_edges` on none. 15 Lean runs through `leanq.sh`.

New top-level names in `Becoming.SymmetryLadder`, to check for clashes with lane C2 at the join: theorems `unseen_kept_unseen`, `unseen_congr`, `kept_congr`, `kept_iff_unseen_of_symm`, `closure_symm_gives_dne`, `MapFamily.reaches_symm_iff`, `closed_iff_storage_levels`; namespaces `OneSided`, `DNE`, `AllMaps`, `FibreWalls`. Five proofs became calls with name and statement kept: `unseen_thrice`, `MapFamily.reaches_symm`, `not_entails_of_kernel`, `closed_iff_storage_cost`, `MerminPeres.row_not_edges`.

## Page edits proposed (THE-LADDER.md, not edited)

Lines 21 and 54: the two instances share three laws. Line 43: rung 0's existence limit is a wall (`no_fit_unbounded`). Line 29: add `unseen_kept_unseen`. Line 35: the cycle law is an iff (`exists_potential_iff`); Mermin–Peres now covers every line, hidden configurations and the general odd-count form; add the characterization of potential sets. Line 60: `not_entails_of_kernel` is a call. Lines 45, 47: the new walls.

## Doubtful

The cancellation wall uses `or` on `Bool` instead of max-plus on `Nat`. `oddCount_not_readings` requires `C : Type` and counts claims with multiplicity. The characterization covers processes without hidden configurations, its `→` direction only up to `¬¬`. `natScale` is a separate `Scale Nat`; the forgetful map from `OrderedScale` (G61) is left to the landing. The copied oleans are tied to the `build_dir` above. No independent reader has checked the docstrings.
