# Row RS: first independent read of `ResidueSpectrum.lean`

*The report of a reader on Sonnet who did not write the file, 30 November 2026, on its first compiled version (kept as `lanes/rs-residue-spectrum/ResidueSpectrum-v1.lean.bak` in git-ignored `tmp/`). Read only; no Lean run. Copied verbatim by row RS's session; what each finding led to is in `joined-9/RESULT.md`, section "Row RS".*

1. **Faithfulness is claimed but not stated.** The docstring of `finite_residue_spectrum` says "`ZMod (j + 1)` acts faithfully there". The statement has no faithfulness or `ZMod` clause; it gives `IdempotentScale`, `LeastPeriodOf`, `orderOf (corePerm T m) = j + 1` and the divisibility iff. The same wording appears in the module-doc bullet and in the `residue_order_least_exponent` docstring ("the order of the faithful residue group"). Fix: either add `resAct`-faithfulness to the statement (it is the third component of `finite_residue_period`) or say "the order of the core permutation, which `finite_residue_period` shows is the faithful residue group".

2. **Module doc: "a nonzero eigenvector of it is diagonal".** This is false for eigenvalue 0. Any `A` with `A (T s) (T s) = 0` for all `s` is an eigenvector for 0 and need not be diagonal. `classical_eigen_iff` needs `c ≠ 0`. Fix: "an eigenvector for a nonzero eigenvalue is diagonal".

3. **Finite S is dropped from several docstrings.** `exists_cycle_of_compEigen`, `compEigen_of_root`, `compEigen_iff`, `period_iff_spectral_exponent`, `residue_order_spectral` and `residue_order_least_exponent` all take `[Finite S]` in the signature, but their docstrings omit it. Only the module intro says "finite". Fix: add "on a finite configuration space" to each.

4. **"For any law T" in the intro is wider than the residue theorems.** `residue_order_spectral`, `residue_order_least_exponent` and `residue_order_peripheral_exponent` need an idempotent scale and a least period as premises. Only `finite_residue_spectrum` supplies them for every `T`, and only on finite `S`.

5. **The Reading says the spectrum "sees exactly the cycle lengths". That is too strong.** The spectrum is the union of the sets of `d`-th roots of unity over the cycle lengths `d`. It determines them only up to divisibility closure, with no multiplicities: cycle lengths {2} and {1,2} give the same spectrum. "Is the cyclic group the spectrum generates" gives only an order match (μ_{j+1}), with no isomorphism stated. The marking as "not a theorem" is fair. Fix: "its exponent is the lcm of the cycle lengths, and the group it generates has that order".

6. **"Eigenvalue" and "peripheral spectrum" are not linked to the Lean spectrum.** The statements use `∃ A ≠ 0, adjoint A = μ • A`. For the linear map `adjointLin` on a finite-dimensional space this is the same as an eigenvalue, so the prose is accurate mathematically. But nothing here ties it to `spectrum ℂ (adjointLin Φ)`, which is what J1(c) in the register uses. `classical_peripheral_iff` states "‖μ‖ = 1 and an eigenvector exists", which is the peripheral spectrum only after that identification. Fix: add a one-line lemma `μ ∈ spectrum ℂ (adjointLin Φ) ↔ ∃ A ≠ 0, …`, or write "eigenvalue (an eigenvector exists)".

7. **J6's end form is contained, but not as written.** `comp_eigen_pow_least` has no `Finite S`. It is the second conjunct of `residue_order_least_exponent`, with `CompEigen T c` unpacked as ⟨f, hf, h⟩, and the `.mp` of `residue_order_spectral` at `r = j+1`. Both carry an extra `[Finite S]`. The register's hand argument does not need it: the scale makes `T^(m+1) y` return, so `T^(j+1)` fixes it. The scale-and-period statement therefore holds on infinite `S`, and the file is narrower than the end form. Fix: add the standalone theorem with a three-line proof, and drop `Finite S` from the two theorems where the scale already supplies it.

8. **The critic's item 6 is only partly done.** Still missing: (a) the identification of RAH's `peripheral (classicalChannel T)` and `decaying` with diagonal matrices on the core and off it; only "eigenvectors lie in `peripheral`" is proved. (b) "`orderOf (corePerm T m)` is the order of the dual map on the stable set". No statement concerns the order of `adjoint` restricted to the peripheral part. Say so in the module head.

Checked and right:
- `compEigen_iff` has no injectivity premise, so "including laws that merge" is true.
- `CompEigen` and `period_iff_spectral_exponent` match their docstrings, including `r = 0`.
- The bullets for periods as exponents, `classical_adjoint` and `classical_eigen_peripheral` match the theorems they name.
- `residue_order_peripheral_exponent` matches its docstring.
- No premise is vacuous: the scale and least-period premises are met by the identity on `Fin 1`. Empty `S` is true trivially and consistently, with `j = 0`.
- The `classicalChannel` and `cycleReading` docstrings are accurate.
- The axiom log shows only `propext`, `Classical.choice` and `Quot.sound`, which agrees with "the standard axioms".
