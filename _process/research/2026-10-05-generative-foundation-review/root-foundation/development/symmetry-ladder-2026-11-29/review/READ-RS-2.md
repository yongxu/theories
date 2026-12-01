# Row RS: second independent read of `ResidueSpectrum.lean`, and its recheck

*The reports of a second reader on Sonnet who did not write the file, 30 November 2026: the read of the version that answered the first read (kept as `lanes/rs-residue-spectrum/ResidueSpectrum-v2.lean.bak` in git-ignored `tmp/`), and its recheck of the final version. Read only; no Lean run. Copied verbatim by row RS's session.*

## The read

**1. The eight findings**
- Faithfulness: answered by a statement. `finite_residue_spectrum` now carries the `ZMod (j+1)` clause on the same `m j` as the spectral clause. The general-scale theorems do not state it, and the module doc places it only on a finite space, which is accurate.
- Eigenvalue 0: answered, but only in part (see 1.1).
- `Finite S`: answered. The composition section has no `Finite`, and the classical section's `Fintype`/`DecidableEq` is stated in the module doc.
- "For any law": answered. The doc says "at an idempotent scale".
- Prose against Mathlib's spectrum: answered by `mem_spectrum_adjointLin_iff`, which is correct.
- J6 end form: answered, see check 2 below.
- Item 6: partly done. The peripheral order and the decaying part are built. The stable set is honestly listed as "Not built".
- The Reading: reworded, with remaining problems (see 1.2).

**Remaining findings**

1.1. Quote: "an eigenvector of it for a nonzero eigenvalue is diagonal". No statement says this. `classical_eigen_iff` only gives an existence iff, and the diagonal fact lives in its docstring and proof. Fix: add `Φ.adjoint A = c • A → c ≠ 0 → A = diagonal (fun s => A s s)` as a theorem, or reword to "has a diagonal eigenvector whose diagonal is an eigenfunction".

1.2. Quote: "The nonzero spectrum of the law's channel is the union". The Reading omits the finite and decided-equality premises. It also states the least common multiple (lcm) of the cycle lengths, the order of the residue group, and the order of the generated cyclic group as one chain. None of these is a theorem. The first equality follows from `periodOf_core_iff_returns` together with `residue_order_spectral`, but it is not stated. Fix: add "on a finite space" and mark which equalities are derived and not named in Lean, or prove `j + 1 = lcm` of the minimal periods.

1.3. Quote: "the least number of steps of the dual map that fixes its peripheral part". `classical_peripheral_order` proves `(∀ A ∈ peripheral, adjoint^[r] A = A) ↔ (j+1) ∣ r`. "Least" is correct only among positive `r`, since `r = 0` satisfies both sides. The statement does not say that the peripheral part is mapped into itself, which "order of the dual map on" presupposes (it is true, because eigenspaces are invariant). Fix: write "least positive", and either say the invariance is unproved or prove it.

1.4. Quote: "the exponent of its peripheral spectrum". `residue_order_peripheral_exponent` is a divisibility iff, so it shows `j+1` is the least common exponent only via a positivity step that is not stated. Fix: say "least common exponent", as `residue_order_least_exponent` does for composition.

1.5. The `classical_spectrum_iff` docstring says "every such μ has modulus one", but the statement does not contain it. It is delegated to `classical_eigen_peripheral`. Fix: say "(by `classical_eigen_peripheral`, not in this statement)".

1.6. The `classical_decaying_iff` docstring does not name `[Fintype S] [DecidableEq S]`. The statement needs them for `classicalChannel`. Minor.

**2. Theorem docstrings.** All the listed docstrings match their statements and premises except the three items above (1.4, 1.5, 1.6). `comp_eigen_pow_least` is exactly the register's J6 end form: same binders and conclusion, and the hypotheses match with no `Finite`.

**3. Module doc.** The bullets match their theorems, except the "is diagonal" clause (1.1) and the wording at 1.3 and 1.4. The Reading's closing sentence ("up to divisors, and does not count cycles") is true. "Not built here" is accurate. Nothing in the Reading is presented as proved, but it states `lcm` equalities without premises (1.2).

**4. `classical_peripheral_order` and `classical_decaying_iff`.** `classical_peripheral_order` is a fair reading once "least positive" is added and the invariance caveat is noted. `classical_decaying_iff` is correct as stated. The forward direction is constant along multiples of the period. The backward direction uses `T^[k] s` periodic for `k ≥ N`, with off-diagonal entries zero after one step.

**5. Vacuity.** Nothing is vacuous. The empty-`S` case is consistent: no eigenvalues, and `1 ∣ r`. The `r = 0` triviality is covered in 1.3.

**Checks found right:** `ontoCycles_of_scale` and `exists_ontoCycles`; `compEigen_iff_of_onto` and the `cycleReading` lemmas, which handle merging laws; `period_iff_spectral_exponent_of_onto`; `residue_order_spectral`, which holds without `Finite`; `finite_residue_spectrum`, which matches `finite_residue_period`; `mem_spectrum_adjointLin_iff` and `classical_iterate_adjoint`; the axiom log (31 lines, 27, 3 and 1 on the stated axiom sets).

## The recheck

All six findings are answered correctly. The diff shows only the changes listed, and no Lean was run.

- **1.1:** answered. `classical_eigenvector_diagonal` has the statement asked for. Its proof is sound: for `i ≠ j` the `(i,j)` entry of the dual map is 0, so `c * A i j = 0` and `A i j = 0`. The module doc now cites it.
- **1.2:** answered. The Reading now states its finite-space premise and attributes each part. `classical_spectrum_iff` gives the union of roots of unity. `residue_order_least_peripheral_exponent` gives the order as the least positive common exponent. `finite_residue_lcm` gives the lcm, in the form `(corePerm T m).cycleType.lcm = j+1` with `Fintype` and `DecidableEq` instances on the core. The cyclic-group clause is labelled "a reading, not stated in Lean".
- **1.3:** answered. `classical_peripheral_least_order` states "least positive" in Lean, and the invariance is cited from `adjoint_mem_peripheral`, which exists and states exactly that.
- **1.4:** answered. The doc now says "least positive common exponent", and `residue_order_least_peripheral_exponent` proves it.
- **1.5:** answered. The `classical_spectrum_iff` docstring now says the modulus-one fact is `classical_eigen_peripheral` and not this statement.
- **1.6:** answered. The `classical_decaying_iff` docstring now says "on a finite space with decided equality".

Two small wordings say a little more than their statements, and neither is a defect:
- The Reading says the "least positive common exponent" of "the nonzero spectrum". The theorem is about spectrum elements of modulus one. These are the same set by `classical_eigen_peripheral`, but that equivalence is not stated in one line.
- The Reading says "the lcm of the cycle lengths". Mathlib's `cycleType` leaves out length-1 cycles, which does not change the lcm.

*After the recheck (row RS's session):* the Reading's first wording was brought to the statements: every nonzero element of the spectrum has modulus one (`classical_eigen_peripheral`), and the least positive common exponent of those of modulus one is the order of the residue group. The second needs no change.
