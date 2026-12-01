# Lane Q3 (fix-and-push round, BRIEF-8): report

AI-written, 30 November 2026. Saved by the coordinating session from the lane's final message (the harness refuses report files from subagents). Work copy `lanes/Q3/joined/` (a copy of `joined-5`); scratch `lanes/Q3/scratch/Q3Scratch.lean`; run script `lanes/Q3/run-q3.sh`.

Counts: pushed 4 (Q1, Q3, Q4, Q7); walls 3 (in Q1 and Q5 as asked, one more beside Q4); fixed 3 citation or wording findings (Q2, Q8, Q9) plus the 3 "Not counted" lines and X3; recorded 1 (Q6); derived 0. No statement weakened; no public name changed. 6 Lean runs.

## Findings of READ-5-Q

1. **Pushed, with a wall** (`KrausConserved`). `fixed_iff_commute_of_isometry : Aᴴ * A = 1 → (Φ.adjoint A = A ↔ ∀ i, A * K i = K i * A)`; `covariant_of_fixed_isometry` (a fixed isometry gives `Φ(A X Aᴴ) = A Φ(X) Aᴴ`); wall `wall_fixed_invertible_not_covariant` (`1 + A3` has two-sided inverse `diag(1, 2/3, 1/2)`, is fixed, and is not covariant at `|1⟩⟨1|`; helper `one_add_A3_eq`). Module head item 4 and `wall_fixed_not_covariant`'s docstring: "a fixed isometry gives covariance; a fixed invertible matrix need not".
2. **Fixed.** `GeneratorExchange` head: `heisenberg_fixed_iff_commute_of_isometry` calls `heisenberg_fixed_iff_commute`, with `U * Uᴴ = 1` from `mul_eq_one_comm`; that theorem's docstring says the same.
3. **Pushed** (`SchwarzGap`). `apply_adjoint_of_gap_zero : gap Φ A = 0 → Φ.apply (Φ.adjoint A) = A * Φ.apply 1`; `stableAut_symm_apply` (the inverse of `stableAut` sends `B` to `Φ.apply B * (Φ.apply 1)⁻¹`); `stable_star_inverse_of_unital` (if `Φ.apply 1 = 1` and `A` is in the stable set, then `Aᴴ` is in it, `Φ.adjoint Aᴴ = (Φ.adjoint A)ᴴ`, and `Φ.apply (Φ.adjoint A) = A`). On the way: `gap_conjTranspose_eq_zero_of_unital`, `mem_multDomain_iff_gap_zero_of_unital` (for a unital channel the one-sided and two-sided domains coincide), `trace_adjoint_of_unital`, `iterate_adjoint_conjTranspose`. Docstrings call the unital case the automorphism part of Rahaman's Thm 2.5 "in content" and say its spectral part is not proved.
4. **Pushed, with a wall.** `dualFaithful_of_faithful_state : Φ.apply ρ = ρ → IsPosDef ρ → DualFaithful Φ`; `fixed_mem_multDomain_of_faithful_state` (under a faithful invariant state a fixed `A` lies in `multDomain Φ`); wall `wall_fixed_not_multDomain` (`A3` fixed, nonzero gap, outside `multDomain`). Head item 7: "the first premise is strictly stronger"; `ampDamp_two_sided_iff`'s "not a law" sentence now names the inclusion and keeps strictness apart.
5. **Wall.** `stable_faithful_wall`: for `shiftChannel`, `|0⟩⟨0|` is in the stable set, the dual map sends it to 0, and `¬ Function.Injective (stableAdjoint shiftChannel)`.
6. **Recorded.** `covariant_of_mixing` and head item 3 drop "minimal"; they say the converse is expected for every `A` and every Kraus family and is not proved. Obstacle: the unitary freedom of Kraus representations (through the Choi matrix), not supplied by the operator layer.
7. **Pushed.** `faithful_state_not_unital`: the channel of `P = !![1/2, 1/2; 1, 0]` (`stepBack`, `stepBackChannel`, `stepBackState`) fixes the positive definite `diag(2/3, 1/3)`, has `Φ 1 ≠ 1`, and `fixed_iff_commute_of_faithful_state` applies; helper `classical_apply_eq : Φ.apply X = diag (j ↦ ∑ i, P i j * X i i)`.
8. **Fixed.** The Rahaman source: "read on ar5iv, about the first 100k characters (`review/LITERATURE.md`, S4)".
9. **Fixed.** `KrausConserved` and `fixed_iff_commute_of_unital` say "unital, trace-preserving", noting `wall_fixed_not_square` shows unitality of the operation alone is not enough. `LITERATURE.md` not edited.

"Not counted" lines: `trace_conj_eq_iff_commute`'s docstring names `Matrix.ext_iff_trace_mul_left`; head item 9 says `adjoint_mem_stable` needs no faithfulness; head item 5 rests on the new `conj_fixed_iff_commute` (the fixed set of a unitary conjugation is the commutant of `U`).

READ-5-X item 3: fixed through Q1. Proposed board wording: "a conserved invertible observable without covariance as a wall; a conserved isometry is always a symmetry (`covariant_of_fixed_isometry`)".

Proposed for others' files, not made: lane Q's report finding F (page line 100) to read "a fixed isometry gives covariance; a fixed invertible matrix need not"; register G27 to drop "minimal" and "unitary `A`"; `LITERATURE.md` S5 to state both unital and trace-preserving.

## Builds

Through `leanq.sh`, one at a time, in dependency order; all exit 0, no warnings or errors: `GeneratorExchange` (theorems 34 → 34), `KrausConserved` (30 → 34), `SchwarzGap` (90 → 105; other declarations 14 → 17), `ReflectionPairing` (unchanged, rebuilt as an importer). No `sorry`, no `axiom`. New main theorems on `propext`, `Classical.choice`, `Quot.sound` only. `axioms/Part5Axioms.lean` against this copy printed 150 lines as `joined-5`'s (131 standard three, 19 none, no `sorryAx`): `lanes/Q3/joined/axioms/Part5Axioms-Q3.log`. No full suite, core run, gate or `lake build`.

Doubt: the runs took 3–18 s against 78–248 s in `joined-5`'s logs; the machine was lightly loaded and the logs show the new declarations elaborated.
