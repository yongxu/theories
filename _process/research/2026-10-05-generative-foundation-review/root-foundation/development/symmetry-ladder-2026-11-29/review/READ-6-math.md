# READ-6-math: lanes Q3 and M3, the second independent read (row SY, 30 November 2026)

AI-written by reader R6-math, who did not write this code. Read only: no Lean, build or script was run. The only commands were `diff -u` of the eight files between `joined-5/` and `joined-6/`, and `grep`/`sed` to read. Scope (BRIEF-9, lane R6-math): every theorem that lanes Q3 and M3 name as new, pushed, a wall or derived, and every changed docstring or module-head sentence, in `joined-6/symmetry-ladder/{GeneratorExchange,KrausConserved,SchwarzGap,MarkovConserved,OpennessStorage,LocksAndSpread,TwoStateFlow,StorageExists}.lean`.

**Counts.**
- **What was read.** 33 new theorems: Q3 19 (`KrausConserved` 4, `SchwarzGap` 15) and M3 14 (`MarkovConserved` 1, `LocksAndSpread` 9, `TwoStateFlow` 4). Also 3 old theorems re-proved as calls (`const_along_iff_commute`, `telescope_sq`, `gaps_sum_tendsto_spread`), each statement opened. `OpennessStorage` is byte-identical.
- **Statements.** Every statement says what its docstring and its lane report say.
- **Walls.** All 8 new walls (Q3 3, M3 5) meet every other premise of the theorem they are walls for and fail its conclusion. Each was checked premise by premise (below).
- **Derived.** The 3 derived proofs go through the general theorem for the whole statement, not for a trivial part.
- **First read (check 8).** Every READ-5 finding the reports call fixed or pushed was answered as the Lean now states. That covers READ-5-Q 1–9, its "Not counted" lines and READ-5-X 3, and READ-5-M 1–8. Every pushed end form is reached as the first reader wrote it, and two are exceeded.
- **New premises (check 9).** These lanes changed no old statement, so no premise was added to one. Each premise of a new theorem has a wall or is told, as listed below.
- **Findings.** still short 2, wrong 1, citation 1; overstated 0, wall defective 0, vacuous 0, narrowed silently 0. Five wording lines follow and are not counted.

## Findings, most serious first

1. **`SymmetryLadderF.wall_fixed_not_covariant`, `SymmetryLadderF.wall_fixed_invertible_not_covariant` and module head item 4. File `KrausConserved.lean`, lines 36–45, 430–436 and 451–462. Category: still short. An open question was dropped, and the walls' telling reaches past them.**
   - **Statements.** Both are sound.
     - `wallChannel.adjoint A3 = A3 ∧ wallChannel.apply (A3 * single 1 1 1 * A3ᴴ) ≠ A3 * wallChannel.apply (single 1 1 1) * A3ᴴ`.
     - The same at `1 + A3`, together with its two-sided inverse `diagonal ![1, 2 / 3, 1 / 2]`.
   - **Claim.** In `joined-5` the docstring said `A3` "is not invertible, so this leaves open whether a fixed unitary or its exponentials give covariance". The new text settles the unitary case (`covariant_of_fixed_isometry`) and adds "a fixed invertible matrix need not". The words "its exponentials" are gone and nothing answers them. Q3's proposed board wording is "a conserved invertible observable without covariance as a wall".
   - **Problem.** For a conserved Hermitian `A`, the symmetry in the Noether sense is the unitary group `X ↦ e^{itA} X e^{-itA}`. Conjugation by `A` itself is not a unitary. For `wallChannel` that group is a symmetry:
     - By `wallChannel_apply_eq`, `Φ X = P X P + (X₁₁ / 2) • P` with `P = |0⟩⟨0| + |2⟩⟨2|`, since the `L3` and `R3` terms add to `(X₁₁/2)·P`.
     - So every diagonal unitary `U` has `Φ (U X Uᴴ) = U (Φ X) Uᴴ`, and `e^{itA3} = diag(1, e^{it/2}, e^{it})` is one of them. This is a hand computation.
     - The two walls therefore separate "conserved" from "covariant under `X ↦ A X Aᴴ` for a non-unitary `A`" and nothing more.
     - They are not walls for "a conserved observable generates a symmetry". The files have neither a theorem nor a wall for that.
   - **Wall in reach.** Hand computation, not run.
     - Take the Kraus operators `|0⟩⟨0|`, `|2⟩⟨2|` and `ψ⟨1|` with `ψ = (3/5)|0⟩ + (4/5)|2⟩`. They sum to the identity in the trace-preserving sense.
     - The dual map is `Y ↦ Y₀₀|0⟩⟨0| + Y₂₂|2⟩⟨2| + ⟨ψ, Yψ⟩|1⟩⟨1|`. It fixes `H = diag(0, 16/25, 1)`, and `H` does not commute with `ψ⟨1|`.
     - At `t = π`, `U = e^{iπH} = diag(1, e^{16πi/25}, −1)`.
     - At `X = |1⟩⟨1|`, `Φ (U X Uᴴ) = |ψ⟩⟨ψ|` has `(0, 2)` entry `12/25`, while `U (Φ X) Uᴴ = |Uψ⟩⟨Uψ|` has `−12/25`.
   - **Positive side.** It is one line from the file. Under a faithful invariant state a fixed `A` commutes with every `K i` (`fixed_iff_commute_of_faithful_state`), so `e^{itA}` does too, and `covariant_of_commute` applies.
   - **End form, one line.** `Φ.adjoint H = H ∧ ¬ ∀ X, Φ.apply (U * X * Uᴴ) = U * Φ.apply X * Uᴴ` for that channel, with `U = exp (π • I • H)` or its explicit diagonal. Beside it, the companion: under a faithful invariant state, a fixed `A` gives covariance under every `exp (t • I • A)`.
   - **Smallest correction.** In `wall_fixed_not_covariant`'s docstring and head item 4, add: "under the unitary group `e^{itA3}` of the conserved `A3` the channel is covariant (it commutes with every diagonal unitary); these walls concern conjugation by a non-unitary matrix, and whether a conserved observable generates a symmetry has no wall here". Push the wall above or record it. Board wording should not let "without covariance" read as "without a symmetry".

2. **`StorageExists.lean`, module head, lines 18–22 (the joiner's fix, following REGISTER row G8). Category: wrong (docstring).**
   - **Statements.** Unchanged and sound: `Ramp.no_storage : ¬ ∃ φ, IsStorage rampStep rampSupply φ` and `Ramp.cycle_nonneg`. The state space is `ℕ`, with one action (`A = Unit`), the step `n ↦ n + 1` and supply `-1`.
   - **Claim.** "What the wall rests on is the floor `0 ≤ φ`, not the infinite state space."
   - **Problem.** The wall rests on both.
     - The floor half is right: `φ n = -n` meets `φ (n+1) ≤ φ n - 1` with equality.
     - With finitely many states and actions, every returning course of nonnegative supply does give a nonnegative storage.
     - The storage is Willems' available storage, the supremum over courses from `x` of minus their supply. It is at least `0`, from the empty course. It is bounded, because a course is a simple path plus returning courses and there are finitely many simple paths. It is a storage by the argument of `storage_exists_iff`.
     - That is the finite converse that G8 records as known and that is not proved here. So no wall of this kind exists on a finite space, and `Ramp` needs its infinity.
     - G8's own wording "not on infinity" has the same defect. Its next sentence, "A finite `S` alone is not enough either" (the `Fin 2`, `A = ℕ` witness), shows that the infinity may sit in the actions instead.
   - **Smallest correction.** "The wall needs both the floor `0 ≤ φ` and infinitely many states or actions. Without the floor, the signed `φ n = -n` meets the bound across every step (a one-line check, not stated here). With finitely many states and actions, no gaining cycle does give a nonnegative storage (known, REGISTER G8; not proved here)."

3. **`SymmetryLadderI.stable_star_inverse_of_unital` (`SchwarzGap.lean`, line 1226; docstring lines 1220–1225) and `SchwarzGap` module head item 9 (lines 75–86). Category: citation (minor).**
   - **Statement.** Sound: `Φ.apply 1 = 1 → ∀ A ∈ stableZeroGap Φ, Aᴴ ∈ stableZeroGap Φ ∧ Φ.adjoint Aᴴ = (Φ.adjoint A)ᴴ ∧ Φ.apply (Φ.adjoint A) = A`.
   - **Claim.** "In content, the automorphism part of Rahaman 2017, Thm 2.5 …; its spectral part is not proved here."
   - **Problem.** The sentence leaves out one part of the theorem and one step of the reading.
     - `LITERATURE.md` §3 item 5 gives Thm 2.5 three parts: the `*`-automorphism with inverse `E*`, the splitting `M_d = M_{E^∞} ⊕ {x : Eⁿx → 0}`, and the peripheral spectrum. Naming only the spectral part as not proved implies that the splitting is proved. It is not.
     - "In content" also identifies `stableZeroGap Φ` with Rahaman's `M_{E^∞}`. The first is the set where every iterate `Φ.adjoint^[k] A` has zero one-sided gap. The second is the meet of the multiplicative domains of the powers.
     - For a unital channel the two are equal by a short argument: `mem_multDomain_iff_gap_zero_of_unital`, then Kadison–Schwarz along the iterates. No Lean statement says so, and the phrase should say that this step is a reading.
   - **Smallest correction.** In both places: "its splitting `M_d = M_{E^∞} ⊕ {x : Eⁿx → 0}` and its spectral part are not proved here; the stable set is identified with `M_{E^∞}` by a reading, not a theorem".

4. **`SymmetryLadderI.faithful_state_not_unital` (`SchwarzGap.lean`, line 768). Category: still short (minor; the content at the witness).**
   - **Statement.** Sound: `stepBackChannel.apply stepBackState = stepBackState ∧ IsPosDef stepBackState ∧ stepBackChannel.apply 1 ≠ 1 ∧ ∀ A, stepBackChannel.adjoint A = A ↔ ∀ k, A * stepBackChannel.kraus k = stepBackChannel.kraus k * A`. By hand, through `classical_apply_eq`: `(2/3, 1/3)·P = (2/3, 1/3)` and `Φ 1 = diag(3/2, 1/2)`.
   - **Claim.** Head item 7: "The premise is met beyond the unital case." This is true, and it is the end form READ-5-Q 7 wrote.
   - **Remark.** The chain `!![1/2, 1/2; 1, 0]` is irreducible, and the Kraus operators include `|1⟩⟨0|` and `|0⟩⟨1|`. So both sides of the last clause are the scalars. The reach past the unital case is witnessed only in the premises.
   - **End form.** Small. The same statement on `Fin 3`, with `stepBack` beside a resting state:
     - the state `diag(2/9, 1/9, 2/3)` is faithful and invariant;
     - `Φ 1 = diag(3/2, 1/2, 1) ≠ 1`;
     - `diag(1, 1, 0)` is fixed and is not a scalar.
   - **Smallest correction.** Push that witness, or add "(the fixed set there is the scalars)" to the docstring.

## Checked and sound (no finding)

**Walls, premise by premise.**
- **`wall_fixed_invertible_not_covariant`.** It is the wall for `covariant_of_fixed_isometry` with `Aᴴ * A = 1` weakened to invertibility.
  - The witness is `B = 1 + A3 = diag(1, 3/2, 2)`, with the stated two-sided inverse.
  - `hfix` is met (`adjoint_add`, `adjoint_one`, and `A3` is fixed), and `Bᴴ B = diag(1, 9/4, 4) ≠ 1`.
  - At `|1⟩⟨1|` the two sides are `(9/8)(|0⟩⟨0| + |2⟩⟨2|)` and `diag(1/2, 0, 2)`.
- **`wall_fixed_not_multDomain`.** It is the wall for `fixed_mem_multDomain_of_faithful_state`.
  - `hA` is met.
  - The state premise fails (`wallChannel_no_faithful_state`), although the channel has the positive semidefinite invariant `|0⟩⟨0|`.
  - `gap A3 ≠ 0`, so `A3 ∉ multDomain`.
- **`stable_faithful_wall`.** It is the wall for `stableAut`'s `DualFaithful`.
  - `|0⟩⟨0|` is positive semidefinite and lies in the stable set: its gap is `Φ*|0⟩⟨0| − 0 = 0`, and every later iterate is `0`.
  - It is sent to `0`, so the restriction is not injective.
  - This is READ-5-Q 5's end form, plus non-injectivity.
- **`signed_commute_wall`.** It is the wall for `hnn` of `const_along_iff_commute`.
  - The positive entries of `signedW` are `(0,0), (0,1), (1,1), (2,2)`, and `f = (0, 0, 1)` is constant along them.
  - The `(0, 2)` entry of the commutator is `0` on one side and `−1` on the other.
- **`signed_telescope_wall`.** It is the wall for nonnegativity inside `Stochastic` in `telescope_le`.
  - The rows sum to one, and `P f = f` holds (`2·0 − 2·1 + 1·2 = 0`).
  - `0 ≤ f ≤ 2` holds.
  - The gap at `0` is `−2 + 4 = 2`, above the spread `0`.
- **`swap_mass_wall`, `swap_spread_wall`.** They are walls for `hreach`.
  - The swap is stochastic and has no absorbing state, so `offAbsorbing = 1`.
  - `one2` is conserved, `htwo` holds vacuously at `(0, 2)`, every gap is `0`, and `V = 1`.
- **`unreached_absorbed_wall`.** It is the wall for `hreach` in `gaps_sum_tendsto_absorbed`.
  - `swapRest4` is stochastic, and `halfRead` is conserved at all four states.
  - From `3`, the summed gaps are `1/2 · 1 − 1/4 = 1/4` from the first step on.
  - `absorbLimit 2 3 = 1/2`, so the sum over the absorbing states alone is `1/8`.
  - That `hreach` fails is read off from the theorem itself. This is valid, and it is also direct: `0` reaches only `{0, 1}`.

**Pushed and derived.**
- **`fixed_iff_commute_of_isometry`, `covariant_of_fixed_isometry`.** They are READ-5-Q 1's end form exactly. `adjoint_one` fixes `Aᴴ A = 1`, and then `fixed_and_square_iff_commute` gives the whole iff.
- **`apply_adjoint_of_gap_zero`, `stableAut_symm_apply`, `stable_star_inverse_of_unital`.** They reach READ-5-Q 3's two end forms, and exceed the second.
  - Supporting lemmas: `trace_adjoint_of_unital`, `gap_conjTranspose_eq_zero_of_unital` (the two gaps have equal trace by cyclicity, and the gap is positive semidefinite), `mem_multDomain_iff_gap_zero_of_unital` and `iterate_adjoint_conjTranspose`.
  - The unital premise has its walls in `ampDamp_zeroGap_not_star_closed` and `ampDamp_stable_not_star_closed`. Amplitude damping meets every premise but unitality.
- **`dualFaithful_of_faithful_state`, `fixed_mem_multDomain_of_faithful_state`.** They reach READ-5-Q 4's end form and exceed it. The inclusion is strict at conjugation by `Z`, which is unital and so meets the premise with `ρ = 1`.
- **`classical_apply_eq`, `conj_fixed_iff_commute`, `stepBack_stochastic`.** Sound.
- **`const_along_nonzero_iff_commute`.** READ-5-M 7's end form exactly, and `const_along_iff_commute` is a call of it for the whole iff.
- **`two_valued_variance`.** `(x − m)(x − M) = 0` gives `(x − μ)² = (m + M − 2μ)x + μ² − mM`, which sums to `(M − μ)(μ − m)`. No sign condition on the weights is used, as the docstring says.
- **`gaps_sum_tendsto_spread`.** It is now the call READ-5-M 2 wrote out.
  - The whole limit comes from `gaps_sum_tendsto_absorbed`.
  - The value comes from `two_valued_variance`, with `sum_absorbLimit_eq_one` and `conserved_eq_sum`.
  - So "the two-valued premise only names the limit" now holds by proof term.
- **`telescope_sq`.** `spread 0 0 f = −f²`, then `avgPow_sub` and `avgPow_const`. This is READ-5-M 6's end form.
- **`classLimit_nonneg`.** A limit of nonnegative values.
- **`det_gen_sub`, `gen_eigen_iff`, `P_eigen_iff`, `gen_rows_eq_iff`.** `det_gen_sub` holds because `(1 − a − t)(1 − b − t) − ab = (t − 1)(t − (1 − a − b))`, and `gen_eigen_iff` goes through `exists_mulVec_eq_zero_iff`. These four push READ-5-M 8 past the wording fix the reader asked for.
- **`alt_changes_along_every_step`.** Sound.
- **`one_add_A3_eq`, `swapRest4_stochastic`.** Helpers, sound.

**First-read wording findings answered as the Lean now states.**
- READ-5-Q 2: the direction of the call.
- READ-5-Q 6: "minimal" is dropped, and "for every `A` and every Kraus family" is what the unitary freedom gives for two families on one index set.
- READ-5-Q 8 (S4) and 9.
- READ-5-Q's three "Not counted" lines.
- READ-5-X 3, but see finding 1.
- READ-5-M 1: S13 by snippets, and S11 for `B = NR`.
- READ-5-M 3: the head lists the walls and says that premises not named may have none.
- READ-5-M 4, 5 and 8.

## Not counted (wording, one line each)

- `avgPow_spread_tendsto_zero` (`LocksAndSpread.lean`, line 343) is still titled "(b), first half", but `gaps_sum_tendsto_spread` no longer calls it and nothing else does.
- `SchwarzGap` head item 9 and `stable_star_inverse_of_unital` list "the dual map keeps `ᴴ`" under "for a unital channel". It holds for every channel (`SymmetryLadderF.adjoint_conjTranspose`).
- `fixed_iff_commute_of_isometry`'s docstring says a fixed invertible matrix "need not commute" and cites a wall that states non-covariance. Non-commuting follows by `covariant_of_commute` but is not stated.
- The `LocksAndSpread` head's G40 list leaves out `eq_of_agree_reach_set`. `reach_set_wall` covers it ("so also").
- `KrausConserved` and `SchwarzGap` now attribute the "unital, trace-preserving" case to Arias–Gheondea–Gudder, while `LITERATURE.md` S5 still records "unital" only. Q3 proposed the S5 edit, and it was not made.

**Read and not read.** Read: `BRIEF.md`, `BRIEF-7.md`, `BRIEF-8.md` and `BRIEF-9.md`; `lanes/{Q3,M3}/REPORT.md`; `review/READ-5-{Q,M,X}.md`; `joined-6/RESULT.md`; REGISTER rows G8, G27, G40 and the generator rows; LITERATURE S4, S5, S11–S13, §2 and §3 items 5–7. Also the full `joined-5`→`joined-6` diffs of the eight files, and in `joined-6` the definitions and statements those diffs lean on (`gap`, `multDomain`, `DualFaithful`, `stableZeroGap`, `stableAdjoint`, `shiftChannel`, `wallChannel` and its Kraus operators, `spread`, `telescope`, `telescope_le`, `Reach`, `Absorbing`, `swap2`, `signedW`, `ramp3`, `conserved_eq_sum`, `reach_set_wall`, `Ramp`). Not read: the proofs of unchanged theorems, the build and axiom logs, the core files, the board, `THE-LADDER.md`, the lanes' scratch, and any source outside the repository. No Lean was run.
