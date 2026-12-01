# Lane six-KRA: report (saved by the row SY session from the workflow's structured output, 30 November 2026)

## The end

KRA ends with three full iffs, each with only the premises its proof uses, and with walls that are stated at the level (family or map) at which they are true.

(i) Unitary freedom (T1–T4). For K, L : ι → Matrix n m ℂ on one finite index type, rectangular, no trace preservation: equal maps X ↦ ∑ K X Kᴴ exactly where a u with uᴴu = 1 gives L i = ∑ j, u i j • K j. Route: abstract Gram step (equal inner products iff a linear isometry carries one family to the other), its matrix form, and the Choi identity. The landed kraus_mixing_sum is the ⇐ half at m = n.

(ii) Covariance (T5, T6). For every A on the input and B on the output: Φ(A X Aᴴ) = B Φ(X) Bᴴ for all X iff some unitary u gives K_i A = B ∑ u_ij K_j; at B = A this is the converse of covariant_of_mixing and with it an iff. The conjugated form V K_i Uᴴ = ∑ u_ij K_j needs only U unitary (V arbitrary); the Heisenberg form Vᴴ K_i A = ∑ u_ij K_j needs only V unitary (A arbitrary); the brief's U K_i Uᴴ form is the case V = U.

Walls (T7–T9). For a fixed family, phases are strictly narrower than mixing (dephasing family E00, E11 under X), but the same map has another family (1/√2, Z/√2) with phases, so that wall is about the family. The map-level wall is new in this review: the flip channel (Kraus E01, E10) is covariant under X and diag(1, i), and no Kraus family of it on any finite index type carries both symmetries by scalars. The unitarity of u, of U in the conj form and of V in the Heisenberg form are each needed (u = 2; identity channel under 2•1).

(iii) G30 with no premise (T10). multDomain Φ is the commutant of {K_i K_jᴴ}; zeroGap Φ = ⊤ iff multDomain Φ = ⊤ iff every Kraus operator is a scalar multiple of one unitary iff Φ is conjugation by one unitary. No Skolem–Noether.

Optional beyond the brief (T11, T12): composition and uniqueness of the mixing, freedom between different index types by padding, and the theorem that covariance under a single A is always phase covariance in some Kraus family of the same map. T12's route needs unitary diagonalisation, which I did not find in the built Mathlib; its fallback is the same theorem with that step as its one named premise. T1–T10 are clear; the complexity is marked complex only because of T12.

I could only see the judge's spec up to the middle of T6 (the task text was cut there, and the lane folder /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/six-KRA/ does not exist yet). T7–T12 are rebuilt from the judge's summary, the two designers' entries and my own checks.

## Outcomes

### T1 Gram step, abstract: exists_linearIsometry_iff_inner_eq (round 2: pushed to its end form, both finiteness premises with a Lean wall)

- outcome: **pushed**
- theorems: exists_linearIsometry_iff_inner_eq is STRENGTHENED IN PLACE: [Fintype R] is dropped. {𝕜 V R} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] (x y : R → V) : (∃ W : V →ₗᵢ[𝕜] V, ∀ r, W (x r) = y r) ↔ ∀ r s, inner 𝕜 (x r) (x s) = inner 𝕜 (y r) (y s). The proof now goes through Finsupp.linearCombination. NEW exists_linearIsometry_iff_inner_eq_of_finite {𝕜 V R} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Finite R] (x y : R → V) : (same iff), for any V, finite-dimensional or not. It applies the first theorem inside S = span(range (Sum.elim x y)) and extends by the identity on Sᗮ: W v = W'(P v) + (v - P v). NEW def ell2Single (n : ℕ) : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 n 1. NEW wall linearIsometry_l2_wall : (∀ r s : ℕ, inner ℂ (ell2Single (r+1)) (ell2Single (s+1)) = inner ℂ (ell2Single r) (ell2Single s)) ∧ ¬ ∃ W : lp (fun _ : ℕ => ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℕ => ℂ) 2, ∀ r, W (ell2Single (r+1)) = ell2Single r
- obstacle: None for the end form. The optional join to Mathlib's Matrix.gram was not made: GramMatrix.olean is not built in the pinned .lake, so it cannot be imported. The module head says that the matrix of inner products is Matrix.gram, and the statements use its entries.

### T2 Gram step, matrix form: gram_eq_iff_unitary_mix, gram_eq_iff_isometry_mix (round 2: the no-size-premise form, and a wall for hcard)

- outcome: **pushed**
- theorems: gram_eq_iff_unitary_mix and gram_eq_iff_isometry_mix are unchanged. NEW gram_eq_iff_two_way_mix {ι κ N} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype N] (V : Matrix ι N ℂ) (W : Matrix κ N ℂ) : Wᴴ * W = Vᴴ * V ↔ ∃ u : Matrix κ ι ℂ, W = u * V ∧ V = uᴴ * W, with no size premise. NEW not_isometry_fin2_fin1 : ¬ ∃ u : Matrix (Fin 1) (Fin 2) ℂ, uᴴ * u = 1. NEW wall isometry_mix_card_wall : (!![1] : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * !![1] = (!![1; 0] : Matrix (Fin 2) (Fin 1) ℂ)ᴴ * !![1; 0] ∧ ¬ ∃ u : Matrix (Fin 1) (Fin 2) ℂ, uᴴ * u = 1 ∧ !![1] = u * !![1; 0]
- obstacle: none

### T3 the Choi identity: krausRows, krausSum_apply, sum_single_mul, krausSum_eq_iff_gram (round 2: the wrong sentence in the module head)

- outcome: **pushed**
- theorems: Statements unchanged. In head item 2, 'is the Choi matrix up to a reindexing' now reads: up to a reindexing, the Gram matrix is the transpose of the Choi matrix ∑ b d, single b d 1 ⊗ Φ (single b d 1), and so (being Hermitian) its entrywise conjugate. This is marked as a computation of entries, not stated in Lean.
- obstacle: The Choi-matrix relation is prose. No Choi matrix is defined in the tree, and the iff does not need one.

### T4 item (i), unitary freedom (round 2: the end form with no size premise)

- outcome: **pushed**
- theorems: NEW krausRows_eq_mul_iff {ι κ n m} [Fintype ι] (K : ι → Matrix n m ℂ) (L : κ → Matrix n m ℂ) (u : Matrix κ ι ℂ) : krausRows L = u * krausRows K ↔ ∀ k, L k = ∑ j, u k j • K j. NEW kraus_two_way_freedom {ι κ m n} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype m] [Fintype n] (K : ι → Matrix n m ℂ) (L : κ → Matrix n m ℂ) : (∀ X, ∑ k, L k * X * (L k)ᴴ = ∑ i, K i * X * (K i)ᴴ) ↔ ∃ u : Matrix κ ι ℂ, (∀ k, L k = ∑ j, u k j • K j) ∧ ∀ i, K i = ∑ k, star (u k i) • L k. kraus_isometric_freedom, kraus_unitary_freedom, apply_eq_iff_mixing and isometric_freedom_card_wall keep their statements. kraus_isometric_freedom is now a term through krausRows_eq_mul_iff, and the wall goes through not_isometry_fin2_fin1. Citations: 'Choi 1975; Nielsen–Chuang Thm 8.2, from memory' became 'a known result (the unitary freedom of Kraus representations), not verified against a source here (review/REGISTER.md §4)'.
- obstacle: none

### T5 item (ii) for every A and B, and (round 2) on bare Kraus families: kraus_intertwine_iff_mixing, intertwine_iff_mixing, covariant_iff_mixing

- outcome: **pushed**
- theorems: NEW kraus_intertwine_iff_mixing {ι m n} [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n] (K : ι → Matrix n m ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) : (∀ X, ∑ i, K i * (A * X * Aᴴ) * (K i)ᴴ = B * (∑ i, K i * X * (K i)ᴴ) * Bᴴ) ↔ ∃ u, uᴴ * u = 1 ∧ ∀ i, K i * A = B * ∑ j, u i j • K j. It carries no trace preservation. intertwine_iff_mixing keeps its statement and is now the one-line instance kraus_intertwine_iff_mixing Φ.kraus A B. covariant_iff_mixing is unchanged, and its reverse direction is still a call of the landed SymmetryLadderD.covariant_of_mixing.
- obstacle: none

### T6 item (ii), conjugated forms (round 2: on families)

- outcome: **pushed**
- theorems: NEW kraus_intertwine_iff_conj_mixing (K : ι → Matrix n m ℂ) {U} (hU : Uᴴ * U = 1) (V) : (∀ X, ∑ i, K i * (U * X * Uᴴ) * (K i)ᴴ = V * (∑ i, K i * X * (K i)ᴴ) * Vᴴ) ↔ ∃ u, uᴴ * u = 1 ∧ ∀ i, V * K i * Uᴴ = ∑ j, u i j • K j. NEW kraus_intertwine_iff_heisenberg_mixing (K) (A) {V} (hV : Vᴴ * V = 1) : (same left side with A) ↔ ∃ u, uᴴ * u = 1 ∧ ∀ i, Vᴴ * K i * A = ∑ j, u i j • K j. intertwine_iff_conj_mixing and intertwine_iff_heisenberg_mixing keep their statements and are now one-line instances. covariant_iff_conj_mixing, covariant_conjTranspose_iff (which uses tp, as needed), prepZero, Vm, prepZero_apply and conjTranspose_unitary_wall are unchanged.
- obstacle: none

### Bridge between the two phase forms (round 2: hc dropped, modulus lemma, unitarity wall)

- outcome: **pushed**
- theorems: NEW conj_phase_modulus {n} {U L : Matrix n n ℂ} {c : ℂ} (hU : Uᴴ * U = 1) (h : U * L * Uᴴ = c • L) : star c * c = 1 ∨ L = 0. It goes through trace(Lᴴ L), and the zero case is proved by hand: PosDef.olean is not built. conj_phase_iff_phase is STRENGTHENED IN PLACE, with hc dropped: (hU : Uᴴ * U = 1) : U * L * Uᴴ = c • L ↔ L * U = star c • (U * L), for every c. exists_phase_of_conj_phase keeps its statement; it is now the one-liner ⟨star c, (conj_phase_iff_phase hU).mp h⟩. NEW wall conj_phase_unitary_wall : (single 0 1 1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * single 0 1 1 ≠ 1 ∧ single 0 1 1 * single 0 0 1 * (single 0 1 1)ᴴ = (0:ℂ) • single 0 0 1 ∧ ¬ ∃ c', single 0 0 1 * single 0 1 1 = c' • (single 0 1 1 * single 0 0 1). It shows that hU is needed in both theorems. eq_zero_of_sum_mul_star was moved up to section 4, with its statement unchanged.
- obstacle: none

### T7 wall: mixing_not_phase_wall

- outcome: **wall**
- theorems: The statement (six clauses) is unchanged. The docstring now also points to exists_common_phase_family_iff: where two symmetries meet, a family carrying both exists exactly where they have commuting unitary mixings.
- obstacle: none

### T8 walls: mixing_unitary_wall, conj_mixing_unitary_wall

- outcome: **wall**
- theorems: unchanged
- obstacle: none

### T9 two-symmetry walls and (round 2) the law behind them: exists_common_phase_family_iff, flip_mixings_not_commute, flip_pair_not_projective

- outcome: **pushed**
- theorems: NEW exists_common_phase_family_iff {ι n} [Fintype ι] [DecidableEq ι] [Fintype n] (K : ι → Matrix n n ℂ) (U V : Matrix n n ℂ) : (∃ L : ι → Matrix n n ℂ, (∀ X, ∑ i, L i * X * (L i)ᴴ = ∑ i, K i * X * (K i)ᴴ) ∧ ∃ c d : ι → ℂ, (∀ i, star (c i) * c i = 1) ∧ (∀ i, star (d i) * d i = 1) ∧ (∀ i, U * L i * Uᴴ = c i • L i) ∧ ∀ i, V * L i * Vᴴ = d i • L i) ↔ ∃ u v : Matrix ι ι ℂ, uᴴ * u = 1 ∧ vᴴ * v = 1 ∧ u * v = v * u ∧ (∀ i, U * K i * Uᴴ = ∑ j, u i j • K j) ∧ ∀ i, V * K i * Vᴴ = ∑ j, v i j • K j. This is stronger than the reader's form: bare families, with no premise on U or V. NEW flip_mixings_not_commute : ¬ ∃ u v : Matrix (Fin 2) (Fin 2) ℂ, uᴴ * u = 1 ∧ vᴴ * v = 1 ∧ u * v = v * u ∧ (∀ i, Xm * flip.kraus i * Xmᴴ = ∑ j, u i j • flip.kraus j) ∧ ∀ i, Dm * flip.kraus i * Dmᴴ = ∑ j, v i j • flip.kraus j. It is a case of the law plus two_symmetries_no_conj_phase_family. NEW flip_pair_not_projective : ¬ ∃ ω : ℂ, Xm * Dm = ω • (Dm * Xm). two_symmetries_need_mixing and two_symmetries_no_conj_phase_family have unchanged statements. Their docstrings now say 'every pair of matrices in the commutation form, every pair of unitaries in the conjugation form', and 'κ in Type'.
- obstacle: Recorded, not proved: the projective-commutation positive law. For unitaries with U * V = ω • (V * U), a family covariant under both has commuting mixings, hence a common phase family. The argued route, written in the module head: both mixings preserve the column space of krausRows K and commute on it, and can be replaced by the identity on its orthogonal complement. This needs the restriction of a mixing to that space (a projection onto the range of the Gram matrix), which is not built here. This end is prose, not Lean.

### T10 item (iii), G30: gap_eq_zero_of_commute, mem_multDomain_iff_commute, zeroGap_eq_top_iff_multDomain_eq_top, zeroGap_eq_top_iff_kraus_multiple, zeroGap_eq_top_iff_conj

- outcome: **pushed**
- theorems: The statements are unchanged. zeroGap_eq_top_iff_conj Φ : zeroGap Φ = ⊤ ↔ ∃ U, Uᴴ * U = 1 ∧ ∀ X, Φ.apply X = U * X * Uᴴ matches REGISTER G30 verbatim. In round 2 the citation of mem_multDomain_iff_commute was changed to 'It follows from Choi's multiplicative domain (S1) and the Kraus form; this form is not verified in a source.'
- obstacle: The judged T10 text was cut off, so three of the four statements are my reconstruction. Only zeroGap_eq_top_iff_conj was checked against G30.

### T12 (my design: the judge's T12 was not received). Round 2: a pair diagonalization, a wall for normal_of_unitary_diagonalize, and family forms

- outcome: **pushed**
- theorems: NEW exists_unitary_diagonalize_pair {ι} {u v : Matrix ι ι ℂ} (hu : uᴴ * u = u * uᴴ) (hv : vᴴ * v = v * vᴴ) (huv : u * v = v * u) (huv' : u * vᴴ = vᴴ * u) : ∃ W, Wᴴ * W = 1 ∧ ∃ d e : ι → ℂ, u * W = W * diagonal d ∧ v * W = W * diagonal e. It uses the joint eigenspaces of four commuting Hermitian matrices, Mathlib's (doubled-namespace) LinearMap.IsSymmetric.LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute. exists_unitary_diagonalize_of_normal keeps its statement and is now the case v = u (its second proof was deleted). normal_of_unitary_diagonalize, exists_unitary_diagonalize_iff_normal and exists_unitary_diagonalize are unchanged. NEW wall normal_unitary_diagonalize_wall : (0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 0 ≠ 1 ∧ !![0,1;0,0] * 0 = 0 * diagonal 0 ∧ Nᴴ * N ≠ N * Nᴴ ∧ ¬ ∃ W, Wᴴ * W = 1 ∧ ∃ d, N * W = W * diagonal d, with N = !![0,1;0,0]. NEW helpers: sum_smul_sum_smul (a : Matrix μ κ ℂ) (b : Matrix κ ι ℂ) (K) (i) : ∑ j, a i j • ∑ k, b j k • K k = ∑ k, (a * b) i k • K k; conj_mix_eq_smul (K : ι → Matrix n n ℂ) (U) (hW : Wᴴ * W = 1) (hd : u * W = W * diagonal d) (hmix : ∀ i, U * K i * Uᴴ = ∑ j, u i j • K j) (i) : U * (∑ j, Wᴴ i j • K j) * Uᴴ = d i • ∑ j, Wᴴ i j • K j; diagonal_unit_of_unitary (hu : uᴴ * u = 1) (hW : Wᴴ * W = 1) (hd : u * W = W * diagonal d) (i) : star (d i) * d i = 1. NEW kraus_exists_phase_family_of_covariant (K : ι → Matrix n n ℂ) (hU) (hcov : ∀ X, ∑ i, K i * (U * X * Uᴴ) * (K i)ᴴ = U * (∑ i, K i * X * (K i)ᴴ) * Uᴴ) : ∃ L, (∀ X, ∑ L X Lᴴ = ∑ K X Kᴴ) ∧ ∃ c, (∀ i, star (c i) * c i = 1) ∧ ∀ i, U * L i * Uᴴ = c i • L i. NEW kraus_covariant_iff_exists_phase_family (K) (hU) : (the same hcov form) ↔ (the same right side). exists_phase_family_of_covariant and covariant_iff_exists_phase_family keep their statements and are now one-line instances. phase_family_unitary_wall, Sm, Sm_conjTranspose and phase_family_unitary_wall_converse are unchanged.
- obstacle: None for these statements. They are my design, because the judge's T12 was not received.

### Trace preservation carried but unused in sections 3, 4 and 7 (round-2 finding)

- outcome: **pushed**
- theorems: The general theorems are now stated on bare Kraus families K : ι → Matrix n m ℂ. They are kraus_intertwine_iff_mixing, kraus_intertwine_iff_conj_mixing, kraus_intertwine_iff_heisenberg_mixing, kraus_exists_phase_family_of_covariant, kraus_covariant_iff_exists_phase_family and exists_common_phase_family_iff, besides the existing kraus_unitary_freedom. Their KrausChannel forms (apply_eq_iff_mixing, intertwine_iff_mixing, intertwine_iff_conj_mixing, intertwine_iff_heisenberg_mixing, exists_phase_family_of_covariant, covariant_iff_exists_phase_family) are one-line instances, and their statements are unchanged. The module head names each one.
- obstacle: none

### T11 (judged target, never received)

- outcome: **recorded**
- theorems: none
- obstacle: Neither my task text nor the disk has the judged T10–T12 spec. A grep of tmp/symmetry-ladder-2026-11-29 (and review/) for T11 finds no spec file. Nothing can be built or checked for T11 until the coordinator passes that text to an implementer and a reader.

## builds

Final build: /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/six-KRA/joined/run-mathlib.sh KrausFreedom, through leanq.sh. It exited 0 in 41 s with an empty log (no errors, no warnings) and wrote lanes/six-KRA/joined/oleanpath/KrausFreedom.olean and symmetry-ladder/runs.log. Source scan: no sorry, axiom, admit or native_decide. Theorems: 48 → 70 (22 new); with the new def ell2Single there are 82 theorem/def/example declarations. The declaration comparison against the round-1 file (kept at /private/tmp/claude-501/-Users-ren-theories/7d49e4fd-011f-44a0-bbfc-8beb76b42ea4/scratchpad/KrausFreedom.round1.lean) found none removed and 23 new. Two statements changed, both strengthened by dropping a premise: conj_phase_iff_phase (hc) and exists_linearIsometry_iff_inner_eq ([Fintype R]). Axioms: run 3 printed 34 theorems, which are every new theorem plus the changed and main ones (kraus_unitary_freedom, the intertwine forms, exists_phase_family_of_covariant, covariant_iff_exists_phase_family). Each depends on exactly [propext, Classical.choice, Quot.sound], none on sorryAx. The prints were removed before the final run. No core module was touched, so there was no core build. No other file imports KrausFreedom, so no downstream rebuild was needed. The full suite, the gate and lake build were deliberately not run, as the brief and the machine rule require.

## leanRuns

4

## fixRounds

2

## publicNamesChanged

No public name was removed or renamed. Two statements were strengthened in place by dropping a premise: SymmetryLadderKraus.conj_phase_iff_phase (hc : star c * c = 1) and SymmetryLadderKraus.exists_linearIsometry_iff_inner_eq ([Fintype R]). Its one caller in this file, covariant_iff_exists_phase_family, was adjusted. 23 names were added in namespace SymmetryLadderKraus: exists_linearIsometry_iff_inner_eq_of_finite, ell2Single (def), linearIsometry_l2_wall, gram_eq_iff_two_way_mix, not_isometry_fin2_fin1, isometry_mix_card_wall, krausRows_eq_mul_iff, kraus_two_way_freedom, kraus_intertwine_iff_mixing, kraus_intertwine_iff_conj_mixing, kraus_intertwine_iff_heisenberg_mixing, conj_phase_modulus, conj_phase_unitary_wall, exists_unitary_diagonalize_pair, normal_unitary_diagonalize_wall, sum_smul_sum_smul, conj_mix_eq_smul, diagonal_unit_of_unitary, kraus_exists_phase_family_of_covariant, kraus_covariant_iff_exists_phase_family, exists_common_phase_family_iff, flip_mixings_not_commute, flip_pair_not_projective. The section 7 title is now 'Phase families: one symmetry, and two'. eq_zero_of_sum_mul_star moved from section 5 to section 4, with its statement unchanged. exists_unitary_diagonalize_of_normal lost its own proof and is now a call of exists_unitary_diagonalize_pair.

## doubts

(1) The judged spec past T10 was never seen. T11 is unbuilt. T12 is my own design. Three of the four T10 statements are reconstructions, and only zeroGap_eq_top_iff_conj was checked against REGISTER G30. (2) The projective-commutation positive law (U * V = ω • (V * U) gives a common phase family) is recorded in the module head as prose with an argued route, not proved. By the brief's standard that part is not at its end. (3) The Choi-matrix relation in head item 2 (the Gram matrix is the transpose, or conjugate, of the Choi matrix up to reindexing) is an argued computation, not Lean. No Choi matrix is defined in the tree. (4) The join to Mathlib's Matrix.gram was not made because GramMatrix.olean is not built in the pinned .lake; PosDef.olean is not built either. So not every Mathlib module is available here, and the proof that trace(Lᴴ L) = 0 forces L = 0 is done by hand. (5) The Mathlib pairwise joint-eigenspace theorem is referenced by its actual doubled name, LinearMap.IsSymmetric.LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute. The docstring cites it by Mathlib's documented name without the doubling. (6) linearIsometry_l2_wall is stated over ℂ only, while the two theorems hold for any RCLike 𝕜. One instance is enough to show the premises are needed, but the wall is not 𝕜-general. (7) The walls quantify κ : Type, not Type*. The docstrings now say 'in Type'. (8) Citations no longer name Choi 1975 or Nielsen–Chuang. They say 'known, not verified against a source here (REGISTER §4)'. Neither LITERATURE.md nor REGISTER.md was edited, since this lane edits only its own file. (9) No independent reader has read this round's new proofs or docstrings. The call claims in the new docstrings ('the case v = u of', 'one-line instance', 'a call of') were not run through check_calls. (10) The run count is 4 this round. The lane's runs.log shows 17 KrausFreedom runs in all, across the implementer and both fixer rounds.

## Open findings left after two fix rounds

- **[overstated/medium] exists_common_phase_family_iff (as cited in the docstrings of two_symmetries_need_mixing and mixing_not_phase_wall, and in module head items 5 and 7)**

  The Lean is `exists_common_phase_family_iff (K : ι → Matrix n n ℂ) (U V : Matrix n n ℂ) : (∃ L : ι → Matrix n n ℂ, (∀ X, ∑ i, L i * X * (L i)ᴴ = ∑ i, K i * X * (K i)ᴴ) ∧ ∃ c d : ι → ℂ, (∀ i, star (c i) * c i = 1) ∧ (∀ i, star (d i) * d i = 1) ∧ (∀ i, U * L i * Uᴴ = c i • L i) ∧ ∀ i, V * L i * Vᴴ = d i • L i) ↔ ∃ u v, uᴴ * u = 1 ∧ vᴴ * v = 1 ∧ u * v = v * u ∧ …`. It covers families on K's own index type ι, in the conjugation form, with phases of modulus one. Three places cite it more widely. (1) two_symmetries_need_mixing (lines 1085–1087) is about the commutation form `L k * X = c k • (X * L k)` on any κ with scalars of any modulus. It says the family (1) 'carries every pair of matrices by the phase 1 in this commutation form … and `exists_common_phase_family_iff` says exactly when'. That is false for non-unitary pairs. Take the identity channel with U = V = 2 • 1: the family (1) carries both in the commutation form, but the left side of exists_common_phase_family_iff fails (it would need 4 • L = c • L with |c| = 1, so L = 0; compare phase_family_unitary_wall). (2) Module head item 5 has 'no Kraus family … on any finite index type …, in either phase form … Which channels and pairs have such a family is said exactly in section 7'. (3) mixing_not_phase_wall and item 7 say 'a family carrying both exists exactly where …'. Both (2) and (3) drop 'on the same index type'. For unitary U, V the reduction from any κ to ι is true: group the joint eigenvectors of the Choi matrix. But it is not in Lean.

  Proposed: Qualify each citation: 'for unitary U, V and families on K's index type, in the conjugation form (equivalently the commutation form, by conj_phase_iff_phase)'. Or push it to the end: for unitary U, V, a common phase family on any finite κ (either form) gives one on ι, so exists_common_phase_family_iff becomes the criterion over every index type.

- **[still-short/low] exists_unitary_diagonalize_pair**

  `exists_unitary_diagonalize_pair {u v : Matrix ι ι ℂ} (hu : uᴴ * u = u * uᴴ) (hv : vᴴ * v = v * vᴴ) (huv : u * v = v * u) (huv' : u * vᴴ = vᴴ * u) : ∃ W, Wᴴ * W = 1 ∧ ∃ d e, u * W = W * diagonal d ∧ v * W = W * diagonal e`. The premise huv' is redundant. By Fuglede's theorem (finite-dimensional: vᴴ is a polynomial in the normal v), hv and huv already give vᴴ * u = u * vᴴ. The docstring says only that the four premises are 'used', which is true. Still, the theorem is not at its end form: two commuting normal matrices.

  Proposed: End form: `(hu) (hv) (huv : u * v = v * u) : ∃ W, Wᴴ * W = 1 ∧ ∃ d e, u * W = W * diagonal d ∧ v * W = W * diagonal e`. Derive huv' from exists_unitary_diagonalize_of_normal v plus Lagrange interpolation (vᴴ = p v). Or record it as such.

- **[still-short/low] module head 'Recorded, not proved' (projective-commutation law)**

  The positive law for unitaries with U * V = ω • (V * U) exists only as prose: a family covariant under both has commuting mixings, hence a common phase family. The argued route is sound. Ad_U and Ad_V commute exactly when UV and VU differ by a scalar, and u * krausRows K = krausRows K * M_U makes u preserve col(krausRows K) and commute with v on it. Under the brief's rule, prose is a record and not an end. It is outside KRA's (i)–(iii), so it is low.

  Proposed: End form: `(hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hω : U * V = ω • (V * U)) (hcU : U-covariance of K) (hcV : V-covariance of K) : ∃ u v, uᴴ * u = 1 ∧ vᴴ * v = 1 ∧ u * v = v * u ∧ (U-mixing) ∧ (V-mixing)`. Use u' = u * P + (1 - P), with P the orthogonal projection onto the range of krausRows K. Then call exists_common_phase_family_iff.

- **[still-short/low] covariant_conjTranspose_iff**

  `covariant_conjTranspose_iff (Φ : KrausChannel ι m n) {U} {V} (hV : Vᴴ * V = 1) : (∀ X, Φ.apply (U * X * Uᴴ) = V * Φ.apply X * Vᴴ) ↔ (∀ X, Φ.apply (Uᴴ * X * U) = Vᴴ * Φ.apply X * V)`. The implementer report says it 'uses tp, as needed', but no Lean wall shows that trace preservation is needed. It is needed. For the non-trace-preserving family K = (row (1, 0)) : Matrix (Fin 1) (Fin 2), with U = !![1,0;1,1] and V = 1, the left side holds (both sides are X₀₀) and the right side fails (X₀₀ + X₀₁ + X₁₀ + X₁₁ ≠ X₀₀).

  Proposed: Add that counterexample as a wall in family form, beside conjTranspose_unitary_wall. Or drop 'as needed' from the telling.

- **[wall-defective/low] normal_unitary_diagonalize_wall**

  The wall uses W = 0, d = 0, N = !![0,1;0,0], with clauses `0ᴴ * 0 ≠ 1 ∧ N * 0 = 0 * diagonal 0 ∧ Nᴴ * N ≠ N * Nᴴ ∧ …`. It is valid: it meets the other premise h. But it is degenerate, because W = 0 satisfies h for every u. So it shows only that some premise on W is needed, not that unitarity (as against invertibility) is needed, which the docstring's 'the unitarity of W … is needed' suggests.

  Proposed: Use an invertible non-unitary W instead: W = !![1,1;0,1], d = ![1,2], u = W * diagonal d * W⁻¹ = !![1,1;0,2], which is non-normal. Or reword the docstring to 'some premise on W is needed'.

- **[still-short/low] exists_unitary_diagonalize_pair**

  `theorem exists_unitary_diagonalize_pair {ι} [Fintype ι] [DecidableEq ι] {u v : Matrix ι ι ℂ} (hu : uᴴ * u = u * uᴴ) (hv : vᴴ * v = v * vᴴ) (huv : u * v = v * u) (huv' : u * vᴴ = vᴴ * u) : ∃ W, Wᴴ * W = 1 ∧ ∃ d e, u * W = W * diagonal d ∧ v * W = W * diagonal e`. None of the four premises has a wall. One of them can never have one: in finite dimension, `huv'` follows from `hv` and `huv` (Fuglede: for a normal `v`, `vᴴ` is a polynomial in `v`), and `huv` follows from `hu` and `huv'` in the same way. So the theorem carries one redundant premise. The docstring says only that the four premises are 'used', which is true, but the stated form is not the strongest. `hu` and `hv` are needed (`v = 0` with `u = !![0,1;0,0]`, by the fourth clause of `normal_unitary_diagonalize_wall`), but no Lean wall is stated for this theorem.

  Proposed: End form: drop `huv'`. Prove finite-dimensional Fuglede first (`hv`, `huv` ⊢ `u * vᴴ = vᴴ * u`, by diagonalizing `v` with `exists_unitary_diagonalize_of_normal` proved directly, not through the pair theorem). Optionally add a wall for `huv` with `u = Xm`, `v = !![1,0;0,-1]`.

- **[still-short/low] covariant_conjTranspose_iff**

  `theorem covariant_conjTranspose_iff (Φ : KrausChannel ι m n) {U V} (hV : Vᴴ * V = 1) : (∀ X, Φ.apply (U * X * Uᴴ) = V * Φ.apply X * Vᴴ) ↔ (∀ X, Φ.apply (Uᴴ * X * U) = Vᴴ * Φ.apply X * V)`. `hV` has a wall (`conjTranspose_unitary_wall`). Trace preservation is the one structural premise the module head says is used ('Trace preservation is used only in covariant_conjTranspose_iff and in section 6'), and nothing shows it is needed. It is needed: the bare family `K = (|0⟩⟨0|)` on qubits, which is not trace-preserving, with `U = !![1,0;1,0]` and `V = 1`, satisfies the left side (`E00 * U = E00`), while the right side at `X = |1⟩⟨1|` gives `|0⟩⟨0|` against `0`.

  Proposed: Add a family-form wall: for `K = ![single 0 0 1]`, `U = !![1,0;1,0]` and `V = 1`, the left side holds for every `X` and the right side fails at `single 1 1 1`. Cite it in the docstring, so 'used' becomes 'needed'.

- **[still-short/low] conj_phase_modulus**

  `theorem conj_phase_modulus {U L : Matrix n n ℂ} {c : ℂ} (hU : Uᴴ * U = 1) (h : U * L * Uᴴ = c • L) : star c * c = 1 ∨ L = 0`. No wall is stated for `hU`. The witness of `conj_phase_unitary_wall` (`U = single 0 1 1`, `L = single 0 0 1`, `c = 0`) refutes it without `hU`. But that wall states only the hypothesis clause and the failure of the commutation form. It does not state `¬(star 0 * 0 = 1 ∨ single 0 0 1 = 0)`, and its docstring names only `conj_phase_iff_phase` and `exists_phase_of_conj_phase`.

  Proposed: Add the clause `single 0 0 1 ≠ 0` (with `star (0:ℂ) * 0 ≠ 1`, which is immediate) to `conj_phase_unitary_wall`, and name `conj_phase_modulus` in its docstring and in the docstring of `conj_phase_modulus` itself.

- **[still-short/low] normal_unitary_diagonalize_wall**

  `theorem normal_unitary_diagonalize_wall : (0 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * 0 ≠ 1 ∧ !![0,1;0,0] * 0 = 0 * diagonal 0 ∧ Nᴴ * N ≠ N * Nᴴ ∧ ¬ ∃ W, ...`. This is a valid wall for `hW` of `normal_of_unitary_diagonalize`: it meets `h`, fails `hW`, and fails the conclusion. But it is degenerate: `W = 0` satisfies `u * W = W * diagonal d` for every `u`, so it says nothing about diagonalization. It does not show that unitarity, and not mere invertibility, is what is needed. A sharper witness exists: `u = !![1,1;0,2]` with the invertible, non-unitary `W = !![1,1;0,1]` and `d = ![1,2]` meets `h`, and `u` is not normal.

  Proposed: Replace the witness `W = 0` with an invertible non-unitary `W` (for example `u = !![1,1;0,2]`, `W = !![1,1;0,1]`, `d = ![1,2]`), so the wall shows that `Wᴴ * W = 1` cannot be weakened to invertibility.

- **[still-short/low] exists_linearIsometry_iff_inner_eq, exists_linearIsometry_iff_inner_eq_of_finite**

  `[FiniteDimensional 𝕜 V] (x y : R → V)` and `[Finite R] (x y : R → V)`, each with the conclusion `(∃ W : V →ₗᵢ[𝕜] V, ∀ r, W (x r) = y r) ↔ ∀ r s, inner 𝕜 (x r) (x s) = inner 𝕜 (y r) (y s)`. Both finiteness premises have a wall (`linearIsometry_l2_wall` meets every other premise of each theorem and fails the conclusion; checked). But the two premises are cases of one: the span `S` of `range (Sum.elim x y)` is finite-dimensional. The proof of the second theorem uses only that, so it goes through unchanged under the weaker premise, and the ℓ² wall (whose span is infinite-dimensional) is a wall for it too. Two theorems stand where one would make both corollaries.

  Proposed: End form: `(hS : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range (Sum.elim x y))))`, with the same iff, and the two current theorems as one-line corollaries. `linearIsometry_l2_wall` is its wall.

- **[still-short/low] module head 'Recorded, not proved' (the projective-commutation positive law)**

  The head records in prose that for unitaries with `U * V = ω • (V * U)`, a family covariant under both has a common phase family. I checked the argued route and it is correct. `u` maps the column space of `krausRows K` into itself, because the columns of `krausRows (U K Uᴴ)` are combinations of the columns of `krausRows K`. `(v*u - u*v) * krausRows K = 0`, because `|ω| = 1`. Replacing `u` and `v` by the identity on the orthogonal complement gives commuting unitary mixings, and `exists_common_phase_family_iff` finishes. The recorded obstacle ('the restriction of a mixing to that space, not built here') is weak: the file already uses `Submodule.starProjection` on a finite-dimensional span, in `exists_linearIsometry_iff_inner_eq_of_finite`. This lies beyond the brief's KRA end, but under the brief a prose obstacle is not an end.

  Proposed: End form: `(hU : Uᴴ*U=1) (hV : Vᴴ*V=1) (hω : U*V = ω•(V*U)) (covariance under U and under V of K) → ∃ L, (same map) ∧ ∃ c d, |c|=|d|=1 ∧ conjugation phases`. Prove it by the `starProjection` restriction described above, or list it in the register as recorded, with this route.

- **[still-short/low] conj_mix_eq_smul, diagonal_unit_of_unitary (and the composite wall for commutativity in exists_common_phase_family_iff)**

  Premises with no wall. These are helpers: in `conj_mix_eq_smul (hW : Wᴴ * W = 1) (hd : u * W = W * diagonal d) (hmix : ...)`, `hW` has no wall. In `diagonal_unit_of_unitary (hu : uᴴ * u = 1) (hW : Wᴴ * W = 1) (hd : ...) : star (d i) * d i = 1`, `hu` and `hW` have none. In `exists_common_phase_family_iff` (no premises), the conjunct `u * v = v * u` on the right is shown needed only by composing three theorems. Unitary mixings for the flip channel under `X` and `D` exist (`covariant_iff_conj_mixing` applied to `two_symmetries_need_mixing`), and no commuting pair does (`flip_mixings_not_commute`). No single Lean statement says that the mixings exist and that no common phase family exists.

  Proposed: Optional. Add a clause to `flip_mixings_not_commute` exhibiting the (non-commuting) unitary mixings `u = Xm` and `v = diagonal ![-I, I]`, so it is one self-contained wall for the commutativity conjunct. The helper premises can stay unwalled, but they should be listed as such.

- **[still-short/low] axioms receipt for KrausFreedom (round 2)**

  `axioms/KrausFreedomAxioms.lean` and `.log` (dated 03:53) predate the final `KrausFreedom.lean` (04:31) and list only the 48 round-1 names. There is no axiom receipt for the round-2 theorems: `exists_linearIsometry_iff_inner_eq_of_finite`, `linearIsometry_l2_wall`, `gram_eq_iff_two_way_mix`, `kraus_two_way_freedom`, `krausRows_eq_mul_iff`, the `kraus_intertwine_iff_*` family forms, `conj_phase_modulus`, `conj_phase_unitary_wall`, `exists_unitary_diagonalize_pair`, `normal_unitary_diagonalize_wall`, `kraus_exists_phase_family_of_covariant`, `kraus_covariant_iff_exists_phase_family`, `exists_common_phase_family_iff`, `flip_mixings_not_commute` and `flip_pair_not_projective`. The final compile log is empty and its run exited 0, and the file has no `sorry` or `axiom`, so standard axioms are likely, but they are not shown.

  Proposed: Rerun `KrausFreedomAxioms` with every declaration of the final file and report the result (three standard axioms expected).

- **[still-short/medium] module head 'Recorded, not proved' (projective pairs), beside exists_common_phase_family_iff**

  exists_common_phase_family_iff (K : ι → Matrix n n ℂ) (U V : Matrix n n ℂ) : (∃ L, same map ∧ ∃ c d, |c|=|d|=1 ∧ (∀ i, U * L i * Uᴴ = c i • L i) ∧ ∀ i, V * L i * Vᴴ = d i • L i) ↔ ∃ u v, uᴴ * u = 1 ∧ vᴴ * v = 1 ∧ u * v = v * u ∧ mixings. This is correct, and it is the law behind the flip walls. But its right side names mixings that are only unique on the column space of krausRows K, so it does not say which channels and pairs have a common phase family. The module head records the projective case (U * V = ω • (V * U) gives a common family) as prose, with a route. The brief says a recorded obstacle written as prose is not an end. I checked the route and it is sound: u * krausRows K = krausRows K * M with M (c,d),(a,b) = U a c * star (U b d), so u keeps col(krausRows K). The families (U*V) K (U*V)ᴴ and (V*U) K (V*U)ᴴ have row matrices v*u*R and u*v*R, so (u*v - v*u) * R = 0. Then u' = u*P + (1 - P) keeps the mixing, stays unitary and commutes with v'. So an intrinsic iff with no chosen mixing holds. The projective case and the flip wall are both cases of it: for X, D the two sides at K 0 are -i•|1⟩⟨0| and i•|1⟩⟨0|.

  Proposed: theorem exists_common_phase_family_iff_conj_comm (K : ι → Matrix n n ℂ) {U V : Matrix n n ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) (hcU : ∀ X, ∑ i, K i * (U * X * Uᴴ) * (K i)ᴴ = U * (∑ i, K i * X * (K i)ᴴ) * Uᴴ) (hcV : the same for V) : (∃ L, (∀ X, ∑ i, L i * X * (L i)ᴴ = ∑ i, K i * X * (K i)ᴴ) ∧ ∃ c d : ι → ℂ, (∀ i, star (c i) * c i = 1) ∧ (∀ i, star (d i) * d i = 1) ∧ (∀ i, U * L i * Uᴴ = c i • L i) ∧ ∀ i, V * L i * Vᴴ = d i • L i) ↔ ∀ i, (U * V) * K i * (U * V)ᴴ = (V * U) * K i * (V * U)ᴴ. Corollary: (hω : U * V = ω • (V * U)) gives the left side. This looks in reach at medium cost: the orthogonal projection onto range (toEuclideanLin (krausRows K)) through Submodule.starProjection, which the file already uses in exists_linearIsometry_iff_inner_eq_of_finite.

- **[still-short/low] exists_unitary_diagonalize_pair**

  exists_unitary_diagonalize_pair {u v : Matrix ι ι ℂ} (hu : uᴴ * u = u * uᴴ) (hv : vᴴ * v = v * vᴴ) (huv : u * v = v * u) (huv' : u * vᴴ = vᴴ * u) : ∃ W, Wᴴ * W = 1 ∧ ∃ d e, u * W = W * diagonal d ∧ v * W = W * diagonal e. The theorem is correct. But huv' follows from hv and huv by Fuglede's theorem in finite dimension, and the statement is one-directional, while the one-matrix version is an iff (exists_unitary_diagonalize_iff_normal). The evident end is the textbook theorem: two matrices are diagonalized by one unitary exactly where both are normal and they commute. Fuglede's theorem is short from exists_unitary_diagonalize_of_normal, with no circularity, since that theorem calls the pair theorem at v = u. Write u = W D Wᴴ. Then D * v' = v' * D, where v' = Wᴴ * v * W, gives (d i - d j) * v' i j = 0, hence (star (d i) - star (d j)) * v' i j = 0.

  Proposed: theorem exists_unitary_diagonalize_pair_iff (u v : Matrix ι ι ℂ) : (∃ W, Wᴴ * W = 1 ∧ ∃ d e : ι → ℂ, u * W = W * diagonal d ∧ v * W = W * diagonal e) ↔ uᴴ * u = u * uᴴ ∧ vᴴ * v = v * vᴴ ∧ u * v = v * u, through the lemma (hu : uᴴ * u = u * uᴴ) (huv : u * v = v * u) : uᴴ * v = v * uᴴ. Small and in reach. The pair theorem keeps its statement.

- **[still-short/low] exists_linearIsometry_iff_inner_eq, exists_linearIsometry_iff_inner_eq_of_finite**

  (∃ W : V →ₗᵢ[𝕜] V, ∀ r, W (x r) = y r) ↔ ∀ r s, inner 𝕜 (x r) (x s) = inner 𝕜 (y r) (y s). Both theorems are correct. The textbook end, equal Gram data related by a unitary, is a linear isometry equivalence. Under FiniteDimensional V every linear isometry V → V is onto. The map built in the _of_finite proof, M v = W' (P v) + (v - P v), is also onto, because W' is an isometry of the finite-dimensional S and so is bijective. The matrix forms already give a unitary u, but the abstract forms stop at 'isometry'.

  Proposed: (∃ W : V ≃ₗᵢ[𝕜] V, ∀ r, W (x r) = y r) ↔ ∀ r s, inner 𝕜 (x r) (x s) = inner 𝕜 (y r) (y s), under [FiniteDimensional 𝕜 V] (by LinearIsometry.toLinearIsometryEquiv) and under [Finite R] (surjectivity of M). The current forms follow as corollaries. Small.
