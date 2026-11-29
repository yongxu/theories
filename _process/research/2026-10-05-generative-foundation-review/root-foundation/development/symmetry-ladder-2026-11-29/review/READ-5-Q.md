# Independent read RQ: lane Q's pushed Lean (row SY, fifth part, 29 November 2026)

AI-written by reader RQ, who did not write this code. Read only: no Lean, build or script was run. Scope: lane Q's new and changed declarations (`lanes/Q/REPORT.md`) in `joined-5/symmetry-ladder/{GeneratorExchange,KrausConserved,SchwarzGap,ReflectionPairing}.lean`, checked against `review/REGISTER.md` section 1 (rows G3, G4, G5, G25–G29, G39, G57, G58, G73) and `review/LITERATURE.md`. Every wall's witness was checked by hand against every other premise.

**Counts.** 108 declarations read: 88 new (24 in `GeneratorExchange`, 13 in `KrausConserved`, 51 in `SchwarzGap`) and about 20 changed (proof made a call, docstring, or moved). 100 have no finding. All 11 walls in scope meet every other premise and fail the conclusion. Every register end form in lane Q's rows is reached as written, with no silent narrowing. Every "case" or "call" in the report is a real instance (G4, G5, G27, G28, G57, G58). Findings: still short 6, wrong 1, citation 2. None are overstated, vacuous, defective walls or silent narrowings.

## Findings, most serious first

1. **`SymmetryLadderF.wall_fixed_not_covariant` and module head item 4. File: `KrausConserved.lean`, lines 39–40 and 407–419. Category: still short, and the telling puts the line in the wrong place.**
   - **Statement.** `wallChannel.adjoint A3 = A3 ∧ wallChannel.apply (A3 * single 1 1 1 * A3ᴴ) ≠ A3 * wallChannel.apply (single 1 1 1) * A3ᴴ`. It is sound.
   - **Claim.** The docstring says "`A` is not invertible, so this leaves open whether a fixed unitary or its exponentials give covariance". The head says "for unitary `A` the question is not settled here".
   - **Unitary case.** The file's own law already settles it for every Kraus channel. Take `Aᴴ * A = 1`. Then `Φ.adjoint (Aᴴ * A) = Φ.adjoint 1 = 1 = Aᴴ * A` (`adjoint_one`). So `fixed_and_square_iff_commute (Φ) (A) : (Φ.adjoint A = A ∧ Φ.adjoint (Aᴴ * A) = Aᴴ * A) ↔ ∀ i, A * Φ.kraus i = Φ.kraus i * A` (line 143) turns "fixed" into "commutes with every Kraus operator", and `covariant_of_commute` gives covariance. `ampDamp_covariant_not_commuting` (lines 287–294) already runs this argument at `Z`.
   - **Invertible case.** Invertibility is not the dividing line. `1 + A3 = diag(1, 3/2, 2)` is invertible and fixed (by linearity and `adjoint_one`). It is not covariant: at `X = |1⟩⟨1|`, `Φ((1+A3) X (1+A3)ᴴ) = (9/8)·diag(1, 0, 1)` while `(1+A3) Φ(X) (1+A3)ᴴ = diag(1/2, 0, 2)`. Hand computation.
   - **End form.** `Aᴴ * A = 1 → (Φ.adjoint A = A ↔ ∀ i, A * Φ.kraus i = Φ.kraus i * A)`, with covariance as its corollary, plus the wall at `1 + A3`.
   - **Smallest correction.** Push both; each is small. Change both docstrings to "a fixed isometry gives covariance; a fixed invertible matrix need not". The report's proposed edit for page line 100 (finding F) should say the same.

2. **`SymmetryLadderD.heisenberg_fixed_iff_commute` and `heisenberg_fixed_iff_commute_of_isometry`. File: `GeneratorExchange.lean`, module head lines 16–18; declarations at lines 92–101 and 106–108. Category: wrong.**
   - **Statements.** `heisenberg_fixed_iff_commute … (hU : Uᴴ * U = 1) (hU' : U * Uᴴ = 1) : Uᴴ * A * U = A ↔ U * A = A * U` keeps its own `constructor`/`calc` proof. `heisenberg_fixed_iff_commute_of_isometry … (hU : Uᴴ * U = 1) : Uᴴ * A * U = A ↔ U * A = A * U := heisenberg_fixed_iff_commute hU (mul_eq_one_comm.mp hU)`.
   - **Claim.** The head says "`heisenberg_fixed_iff_commute` keeps its second premise `U * Uᴴ = 1` and is now a call."
   - **Problem.** The call runs the other way. `calls-table-5.md` does not check this sentence, because it is in the module head and not in the report.
   - **Smallest correction.** Change the head to "`heisenberg_fixed_iff_commute_of_isometry` calls it, with `U * Uᴴ = 1` from `mul_eq_one_comm`".

3. **`SymmetryLadderI.stableAut`, `stable_automorphism` and `stableAdjoint_bijective`. File: `SchwarzGap.lean`, lines 979–1018. Category: still short.**
   - **Statement.** `noncomputable def stableAut (Φ : KrausChannel ι n n) (hΦ : DualFaithful Φ) : stableZeroGap Φ ≃ₐ[ℂ] stableZeroGap Φ := AlgEquiv.ofBijective (stableAdjoint Φ) (stableAdjoint_bijective Φ hΦ)`. "Onto" comes from finite dimension (`LinearMap.injective_iff_surjective`). This reaches the end form of register row G3.
   - **Claim.** The docstring says "Known in another form: Rahaman 2017, Thm 2.5 … (there a `*`-automorphism with inverse the adjoint)".
   - **Explicit inverse.** It is in reach. From `gap_eq_zero_iff (Φ) (A) : gap Φ A = 0 ↔ ∀ i, A * Φ.kraus i = Φ.kraus i * Φ.adjoint A` (line 151), each term `K i * Φ.adjoint A * (K i)ᴴ` equals `A * K i * (K i)ᴴ`, so `Φ.apply (Φ.adjoint A) = A * Φ.apply 1`. Under `DualFaithful`, `Φ.apply 1` is positive definite (`dualFaithful_iff_posDef`), so the inverse of `stableAut` is `B ↦ Φ.apply B * (Φ.apply 1)⁻¹`.
   - **Hand check.** For amplitude damping, `Φ(!![c, (4/5)d; 0, c]) = !![(34/25)c, (16/25)d; 0, (16/25)c]`, and right multiplication by `diag(25/34, 25/16)` returns `!![c, d; 0, c]`.
   - **Unital case.** At `Φ.apply 1 = 1` the inverse is `Φ.apply` itself, which is Rahaman's "inverse the adjoint". The stable set is then also `*`-closed: `Φ.adjoint` preserves trace, so `gap Φ A` and `gap Φ Aᴴ` (both positive semidefinite) have the same trace. So the automorphism is a `*`-automorphism.
   - **End form.** `gap Φ A = 0 → Φ.apply (Φ.adjoint A) = A * Φ.apply 1`, and `Φ.apply 1 = 1 → ∀ A ∈ stableZeroGap Φ, Aᴴ ∈ stableZeroGap Φ ∧ Φ.apply (Φ.adjoint A) = A`.
   - **Smallest correction.** Push or record: the first is small, the `*`-closure small to medium. The docstring can then call the automorphism part of Rahaman's Thm 2.5 (not its spectral part) the case `Φ.apply 1 = 1`.

4. **`SymmetryLadderI.ampDamp_faithful_without_faithful_state` and module head item 7. File: `SchwarzGap.lean`, lines 53–54 and 1061–1069. Category: still short.**
   - **Statement.** `DualFaithful ampDamp ∧ ¬ ∃ ρ : Matrix (Fin 2) (Fin 2) ℂ, ampDamp.apply ρ = ρ ∧ IsPosDef ρ`. It is sound.
   - **Claim.** The head says "so the two premises differ".
   - **The premises are ordered.** A faithful invariant state gives `DualFaithful`, in one line. For `P ≥ 0` with `Φ.adjoint P = 0`: `trace (P * ρ) = trace (P * Φ.apply ρ) = trace (Φ.adjoint P * ρ) = 0` (`trace_adjoint_eq`), so `P = 0` by `psd_eq_zero_of_trace_mul_posDef`. With this theorem, the premise of `fixed_iff_commute_of_faithful_state` is strictly stronger than that of `stableAut`.
   - **The missing law.** Under a faithful invariant state the fixed set also lies in `multDomain` (fixed implies commuting; `Aᴴ` is fixed too). The inclusion can be strict (`conj_multDomain_ne_fixed`). Without the faithful state it fails (`A3` is fixed and has nonzero gap). This is the law that the "not a law" in `ampDamp_two_sided_iff` lacks.
   - **End form.** `Φ.apply ρ = ρ → IsPosDef ρ → DualFaithful Φ`.
   - **Smallest correction.** Push (small). Head: "the first premise is strictly stronger".

5. **`SymmetryLadderI.stable_automorphism` and `stableAut`, premise `hΦ : DualFaithful Φ`. File: `SchwarzGap.lean`, lines 998 and 1007. Category: still short (wall missing).**
   - **Problem.** No wall shows that the premise is needed.
   - **Wall in reach.** The file's `shiftChannel` already gives one. `|0⟩⟨0|` is in `stableZeroGap shiftChannel`: its gap is `Φ.adjoint |0⟩⟨0| − 0 = 0` (`shift_adjoint_E00`), and every later iterate is `0`. It is sent to `0`, so the restriction is not injective.
   - **End form.** `single 0 0 1 ∈ stableZeroGap shiftChannel ∧ shiftChannel.adjoint (single 0 0 1) = 0 ∧ (single 0 0 1 : Matrix (Fin 3) (Fin 3) ℂ) ≠ 0`.
   - **Smallest correction.** Push (small).

6. **`SymmetryLadderD.covariant_of_mixing`. File: `GeneratorExchange.lean`, lines 165–174; also report row G27 ("necessity recorded") and register G27. Category: still short (the recorded end form is narrower than the truth).**
   - **Statement.** `(Φ : KrausChannel ι n n) {A} {u : Matrix ι ι ℂ} (hu : uᴴ * u = 1) (hK : ∀ i, Φ.kraus i * A = A * ∑ j, u i j • Φ.kraus j) (X) : Φ.apply (A * X * Aᴴ) = A * Φ.apply X * Aᴴ`. It is sound.
   - **Claim.** The docstring says "that a covariant channel has such a `u` for a minimal Kraus family is not proved here". The register says "with unitary `A` … on a minimal Kraus family".
   - **The truth is wider.** Covariance says that the families `(K i * A)ᵢ` and `(A * K i)ᵢ`, on one index set, give one completely positive map. The unitary freedom of Kraus representations then gives `u` for every `A` and every Kraus family, minimal or not. The freedom theorem says that two families of equal length give one map exactly where a unitary mixing relates them (Nielsen and Chuang, Thm 8.2; from memory, not looked up; LITERATURE did not search it).
   - **End form.** `(∀ X, Φ.apply (A * X * Aᴴ) = A * Φ.apply X * Aᴴ) ↔ ∃ u, uᴴ * u = 1 ∧ ∀ i, Φ.kraus i * A = A * ∑ j, u i j • Φ.kraus j`, for every `A`.
   - **Smallest correction.** Drop "minimal" from the docstring, and drop "minimal" and "unitary `A`" from the record. The recorded obstacle (Kraus uniqueness through the Choi matrix) stands.

7. **`SymmetryLadderI.fixed_iff_commute_of_faithful_state`. File: `SchwarzGap.lean`, lines 617–619. Category: still short (no witness beyond its known case).**
   - **Statement.** `(Φ : KrausChannel ι n n) {ρ} (hinv : Φ.apply ρ = ρ) (hρ : IsPosDef ρ) (A) : Φ.adjoint A = A ↔ ∀ i, A * Φ.kraus i = Φ.kraus i * A`. It is sound and not vacuous: `ρ = 1` works for any unital channel.
   - **Claim.** The head (item 7) presents it as reaching past the unital case of Arias–Gheondea–Gudder.
   - **Problem.** No channel in the files meets the premises without being unital, so that reach is not witnessed.
   - **Witness in reach.** Use lane F's `classicalChannel` of `P = !![1/2, 1/2; 1, 0]` with `π = (2/3, 1/3)`. Then `Φ (diag π) = diag (π P) = diag π` is positive definite, and `Φ 1 = diag(3/2, 1/2) ≠ 1`.
   - **End form.** That witness: `classicalChannel hP` fixes `diag π`, `diag π` is positive definite, and `(classicalChannel hP).apply 1 ≠ 1`.
   - **Smallest correction.** Push (small) or record.

8. **The module head's source note on Rahaman. File: `SchwarzGap.lean`, line 16. Category: citation.**
   - **Claim.** "'Rahaman 2017' is arXiv:1701.06205, read in full text."
   - **What LITERATURE says.** S4 reads "Verified (full text of 1701.06205 on ar5iv, about the first 100k characters)". Thm 2.5 is inside what was read (LITERATURE §3 item 5), so the citations themselves stand.
   - **Smallest correction.** "read on ar5iv, about the first 100k characters (LITERATURE S4)".

9. **`SymmetryLadderI.fixed_iff_commute_of_unital`. File: `SchwarzGap.lean`, lines 634–640; also `KrausConserved.lean`, lines 24–25. Category: citation (on the LITERATURE side).**
   - **Statement.** `(Φ : KrausChannel ι n n) (hu : Φ.apply 1 = 1) (A) : Φ.adjoint A = A ↔ ∀ i, A * Φ.kraus i = Φ.kraus i * A`. This is trace preservation (built into `KrausChannel`) together with unitality. It is sound.
   - **What LITERATURE says.** S5's "as cited" summary is "when ∑TᵢTᵢ* = I (a unital operation), the fixed points equal the commutant of the Kraus operators".
   - **Problem.** Read literally for the dual map (`Tᵢ = (K i)ᴴ`, which is unital because `Φ` preserves trace), the file's own `wall_fixed_not_square` refutes that summary. The summary has dropped a premise. The Lean has both premises, so the Lean citation stands only on the reading that includes trace preservation.
   - **Smallest correction.** No change to the Lean. S5 should state both conditions, and the docstring may say "unital and trace-preserving" to match.

## Not counted (wording, one line each)

- **`trace_conj_eq_iff_commute`.** The docstring says the proof reads the trace at `|j⟩⟨i|`, but it calls Mathlib's `Matrix.ext_iff_trace_mul_left` (`GeneratorExchange.lean`, lines 110–125).
- **`SchwarzGap` head item 9.** It says "where the dual map is faithful, the dual map maps it into itself", but `adjoint_mem_stable` needs no faithfulness.
- **`SchwarzGap` head item 5.** "The fixed set is a commutant" is true (by `heisenberg_fixed_iff_commute_of_isometry`), but at that place only one matrix is shown not fixed.
- **A literature lead, not a finding.** From memory and not looked up: the faithful-invariant-state form of "fixed equals commutant" is standard in the quantum-channel literature (for example M. M. Wolf's notes on quantum channels). The literature lane did not search it, and register §4 lists G5(a) among "joins that are ours".

**Read and not read.** Read in full: the four Lean files in `joined-5/symmetry-ladder/`, the joined-to-joined-5 diffs of the three changed files, `lanes/Q/REPORT.md`, `BRIEF-6.md`, `BRIEF-7.md`, `REGISTER.md` §§1–5, the S1–S6 rows and §3 items 3 and 5 of `LITERATURE.md`, the lane-Q rows of `calls-table-5.md`, and the operator layer's `IsPosSemidef`, `IsPosDef` and `KrausChannel` together with the kernel's `antitone_chain_stabilizes`. Not read: the axiom logs, the build logs, the other lanes' files, and any source outside the repository. The original Choi, Arias–Gheondea–Gudder and Rahaman papers were not opened.
