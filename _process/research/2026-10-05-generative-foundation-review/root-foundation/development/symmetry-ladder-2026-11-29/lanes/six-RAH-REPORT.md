# Lane six-RAH: report (saved by the row SY session from the workflow's structured output, 30 November 2026)

## The end

Rahaman's Thm 2.5 in full, under one premise: a positive definite ρ with Φ.apply ρ = ρ (the unital case is ρ = 1). Checked by hand, all four parts close and the route is: (T2) the dual map contracts the ρ-energy trace(AᴴAρ) and preserves the ρ-pairing against any zero-gap matrix; (T3, part i) every modulus-one eigenvector, and its conjugate transpose, lies in stableZeroGap, and intertwining A K_i = μ K_i A gives an eigenvector in the stable set for every channel with no premise; (T4, part iv) a nonzero zero-gap eigenvector has |μ| = 1, and the spectrum of the dual map on the stable set is exactly its modulus-one spectrum; (T5, part ii) stable ∩ decaying = 0; (T6, part iii) IsCompl stable decaying, stable = span of the modulus-one eigenvectors, and the stable set is closed under conjugate transpose. The only analysis is that a generalized eigenvector for |μ| < 1 decays (binomial expansion plus k^j r^k → 0); the no-Jordan-block step at |μ| = 1 is one algebraic application of the pairing identity, with no limit. Walls: amplitude damping (faithful dual map, no faithful state) breaks (ii), (iv) and disjointness; a new lazy gambler chain (faithful dual map, a positive semidefinite invariant state, no faithful state) breaks (i), stable = peripheral, and the spanning half. Honest limits to put in the module head: the faithful state is sufficient, not necessary (the chain [[1,0],[1/2,1/2]] has no faithful invariant state and still splits; hand computation, not in Lean), so the walls refute the two natural weaker premises and do not characterize the premise; norm_le_one_of_eigen is true for every channel and only proved here through the state.

## Outcomes

### T1. File head and the parts: decaying, peripheral, and (new in round 2) the two-sided stable part

- outcome: **pushed**
- theorems: decaying Φ : Submodule ℂ (Matrix n n ℂ) := {A | Tendsto (fun k => Φ.adjoint^[k] A) atTop (𝓝 0)}
mem_decaying, peripheral Φ := ⨆ μ : {μ // ‖μ‖ = 1}, (adjointLin Φ).eigenspace μ, mem_peripheral_of_eigen, adjointLin_sub_smul_apply, iterate_adjoint_of_eigen, eigen_mem_decaying_of_norm_lt_one (unchanged)
NEW round 2: stableStar Φ : Submodule ℂ (Matrix n n ℂ) := {A | A ∈ stableZeroGap Φ ∧ Aᴴ ∈ stableZeroGap Φ}; mem_stableStar (Iff.rfl)
Round 2 head: rewritten. It leads with the exact conditions for every channel, checked on the channel: (i) ⟺ zero gap ⟺ intertwining ⟺ Gram matrix peripheral ⟺ peripheral closed under products; (iii) ⟺ product closure ∧ modulus one. Next come the DualFaithful two-sided results, then the faithful-state case list, then all walls. It now says that the ampDamp wall rests on the one-sided stable set, and that Rahaman's M_{E^∞} is a two-sided multiplicative domain (as LITERATURE S1/S4 state it), read as stableZeroGap only for unital channels.
- obstacle: none

### T2. The rho-trace identities

- outcome: **pushed**
- theorems: trace_iterate_adjoint_mul_of_invariant, trace_gap_mul_of_invariant, trace_adjoint_mul_adjoint_of_gap_zero, trace_gram_mul_posDef_ne_zero, trace_gram_adjoint_re_le, eq_one_of_gram_eigen_of_faithful_state, no_faithful_state_of_single_eigen (statements unchanged)
Round 2: the eq_one_of_gram_eigen_of_faithful_state docstring now cites its PD wall flip_gram_eigen_wall (see W5).
- obstacle: none

### T3. (i) Modulus-one eigenvectors lie in the stable set; intertwining

- outcome: **pushed**
- theorems: gap_eq_zero_of_peripheral (unchanged)
NEW mem_stable_of_eigen_of_gap_zero : Φ.adjoint A = μ • A → gap Φ A = 0 → A ∈ stableZeroGap Φ (every channel)
NEW gap_eq_zero_iff_intertwine_of_eigen : Φ.adjoint A = μ • A → (gap Φ A = 0 ↔ ∀ i, A * Φ.kraus i = μ • (Φ.kraus i * A)) (every channel)
mem_stable_of_peripheral, eigen_and_stable_of_intertwine, peripheral_iff_intertwine: same statements, shorter proofs through the two new lemmas
peripheral_le_stable : same statement, now a one-line case of peripheral_le_stable_iff (Z1)
fixed_iff_commute_of_faithful_state_as_case (unchanged)
Docstrings of peripheral_iff_intertwine and fixed_iff_commute_of_faithful_state_as_case now cite lazy_peripheral_wall's new last clause as the wall for the state premise.
- obstacle: none

### T4. (iv) Eigenvalues on the stable set have modulus one; the peripheral spectrum

- outcome: **pushed**
- theorems: norm_eq_one_of_gap_zero_of_eigen, norm_le_one_of_eigen, eigen_mem_stable_iff (statements unchanged)
stable_hasEigenvalue_iff, spectrum_stable_eq : same statements, moved to section 7, now one-line cases of stable_hasEigenvalue_iff_of_eq_peripheral / spectrum_stable_eq_of_eq_peripheral via stable_eq_peripheral (Z3)
Round 2 docstrings: eigen_mem_stable_iff cites ampDamp_stable_decaying_wall (→ fails) and lazy_peripheral_wall (← fails). norm_eq_one_of_gap_zero_of_eigen says the ampDamp wall's eigenvector has a non-stable conjugate transpose and points to the DualFaithful two-sided form.
- obstacle: none

### T5. (ii) The stable set meets the decaying part only in zero

- outcome: **pushed**
- theorems: trace_gram_iterate_of_mem_stable, eq_zero_of_mem_stable_of_mem_decaying, disjoint_stable_decaying (unchanged). The docstring now points to disjoint_stableStar_decaying, the two-sided form under DualFaithful.
- obstacle: none

### W1. Wall for (ii), (iv), ⊆ of spectrum_stable_eq and the disjoint half of (iii): amplitude damping

- outcome: **wall**
- theorems: ampDamp_stable_decaying_wall (statement unchanged from round 1)
NEW helper ampDamp_apply_E00 : ampDamp.apply (single 0 0 1) = single 0 0 1 (factored out of the wall's proof)
ampDamp_peripheral_le_stable, ampDamp_eigen_scalar, ampDamp_adjoint_entries, eq_smul_one_of_entries, norm_four_fifths (unchanged)
Round 2 docstring (finding 2's fallback, done together with the end form Z2): the wall holds for the one-sided stable set only. |0⟩⟨1|ᴴ is not stable (ampDamp_stable_not_star_closed). On the two-sided part DualFaithful gives (ii) and (iv), and |0⟩⟨1| is nilpotent, as isNilpotent_of_mem_stable_of_mem_decaying requires.
- obstacle: none. The wall meets every premise but the faithful state, which it refutes. It is now said to be a wall for the one-sided set.

### W2. Wall for (i): the lazy gambler

- outcome: **wall**
- theorems: lazy_peripheral_wall (STRENGTHENED round 2, appended conjunct): DualFaithful lazyChannel ∧ (¬ ∃ ρ, faithful invariant) ∧ (apply E00 = E00 ∧ PSD) ∧ adjoint lazyObs = 1 • lazyObs ∧ ‖1‖ = 1 ∧ lazyObs ∈ peripheral ∧ gap lazyObs ≠ 0 ∧ lazyObs ∉ stableZeroGap ∧ ¬ ∀ i, lazyObs * lazyChannel.kraus i = lazyChannel.kraus i * lazyObs (finding 5)
NEW lazy_peripheral_not_mul_closed : ¬ ∀ A ∈ peripheral lazyChannel, ∀ B ∈ peripheral lazyChannel, A * B ∈ peripheral lazyChannel (one line from peripheral_le_stable_iff_mul)
The docstring reads the wall as the failing case of peripheral_le_stable_iff (a fixed matrix with nonzero gap).
- obstacle: none

### T6a. Generic lemmas with no channel content

- outcome: **pushed**
- theorems: maxGenEigenspace_le_eigenspace_of_sq, tendsto_choose_mul_pow_sub, tendsto_pow_apply_of_mem_maxGenEigenspace, eq_zero_of_tendsto_entry, trace_smul_conjTranspose_mul_smul, star_mul_self_eq, star_mul_self_of_norm_eq_one (unchanged)
NEW tendsto_zero_of_norm_apply_le : Tendsto t atTop (𝓝 0) → (∀ k i j, ‖f k i j‖ ≤ t k) → Tendsto f atTop (𝓝 0)
NEW eq_zero_of_isHermitian_of_isNilpotent : Hᴴ = H → IsNilpotent H → H = 0
NEW (energy section) norm_apply_le_trace_re_of_psd : IsPosSemidef P → ‖P i j‖ ≤ P.trace.re; iterate_adjoint_psd : IsPosSemidef P → ∀ k, IsPosSemidef (Φ.adjoint^[k] P); iterate_adjoint_sub
- obstacle: none

### T6b. (iii) The splitting, stable = peripheral, star-closure, the automorphism

- outcome: **pushed**
- theorems: adjoint_eq_smul_of_sq_of_one_le_norm, maxGenEigenspace_le_peripheral (docstring now cites jordan_wall's new clause), maxGenEigenspace_le_decaying, peripheral_sup_decaying_eq_top, adjoint_mem_peripheral, adjoint_mem_decaying (unchanged)
NEW le_peripheral_of_invariant_of_disjoint : (∀ x ∈ W, adjointLin Φ x ∈ W) → Disjoint W (decaying Φ) → W ≤ peripheral Φ (every channel, any subspace)
stable_le_peripheral_of_disjoint : same statement, now a one-line case of it
NEW isCompl_decaying_iff_eq_of_le : W ≤ peripheral Φ → (IsCompl W (decaying Φ) ↔ W = peripheral Φ)
isCompl_stable_decaying_iff : same statement, now via isCompl_decaying_iff_eq_of_le (the duplicated argument is deleted)
stable_eq_peripheral, isCompl_stable_decaying, apply_adjoint_mul_of_gap_zero, isCompl_stable_decaying_of_unital, peripheral_splitting, peripheral_splitting_of_unital (unchanged)
conjTranspose_mem_stable_of_faithful_state, stable_star_automorphism_of_faithful_state : same statements, now cases of the eq_peripheral forms (Z3). Bijectivity no longer goes through dualFaithful_of_faithful_state.
stableAut_symm_apply_of_invariant : unchanged. Its docstring cites ampDamp_symm_formula_wall (W6).
- obstacle: none

### W3. Wall for the spanning half of (iii): lazy gambler outside stable ⊔ decaying

- outcome: **wall**
- theorems: lazy_gap_zero_diag, lazy_adjoint_corner, lazy_decaying_diag, lazy_codisjoint_wall (unchanged; still uses lazy_peripheral_wall.2.1, which the appended conjunct does not move)
- obstacle: none

### Frontier: for EVERY channel, ‖μ‖ ≤ 1 and IsCompl (peripheral Φ) (decaying Φ)

- outcome: **pushed**
- theorems: energy … energy_iterate_le, norm_eq_one_of_mem_peripheral_of_eigen, norm_lt_one_of_mem_decaying_of_eigen, disjoint_peripheral_decaying, isCompl_peripheral_decaying (statements unchanged. The docstring now also points to isCompl_stable_decaying_iff_mul_eigen.)
NEW conjTranspose_mem_peripheral : A ∈ peripheral Φ → Aᴴ ∈ peripheral Φ (every channel)
- obstacle: none

### X. The exact premise of (ii), (iii), (iv) for every channel (round 1)

- outcome: **pushed**
- theorems: stable_le_peripheral_of_disjoint, disjoint_stable_decaying_iff, disjoint_stable_decaying_iff_eigen, disjoint_stable_decaying_iff_spectrum, isCompl_stable_decaying_iff, stable_eq_peripheral_iff (statements unchanged; the first and fifth now have shorter proofs as cases of general lemmas, T6b)
- obstacle: none

### Y. Witness: the faithful invariant state is sufficient and not necessary (absorb chain)

- outcome: **pushed**
- theorems: absorbChain, absorbChain_stochastic, absorbChannel, absorb_apply_one, absorb_faithful, absorb_adjoint_apply, absorb_adjoint_E11, absorb_gap_zero, absorb_eigen, absorb_split_without_faithful_state (unchanged)
NEW absorb_star_spectrum_without_faithful_state : (∀ A ∈ stableZeroGap absorbChannel, Aᴴ ∈ stableZeroGap absorbChannel) ∧ spectrum ℂ (stableAdjoint absorbChannel).toLinearMap = {μ | μ ∈ spectrum ℂ (adjointLin absorbChannel) ∧ ‖μ‖ = 1} ∧ Function.Bijective (stableAdjoint absorbChannel) (finding 10: all three now hold there with no faithful state)
- obstacle: none

### Z1. NEW round 2: (i)'s exact condition for every channel, down to a check on the channel (findings 1, 3, 8)

- outcome: **pushed**
- theorems: peripheral_le_stable_iff : peripheral Φ ≤ toSubmodule (stableZeroGap Φ) ↔ ∀ μ A, ‖μ‖ = 1 → Φ.adjoint A = μ • A → gap Φ A = 0
peripheral_le_stable_iff_intertwine : … ↔ ∀ μ A, ‖μ‖ = 1 → Φ.adjoint A = μ • A → ∀ i, A * Φ.kraus i = μ • (Φ.kraus i * A)
gap_eq_of_eigen : ‖μ‖ = 1 → Φ.adjoint A = μ • A → gap Φ A = Φ.adjoint (Aᴴ * A) - Aᴴ * A
gap_eq_zero_of_gram_mem_peripheral : ‖μ‖ = 1 → Φ.adjoint A = μ • A → Aᴴ * A ∈ peripheral Φ → gap Φ A = 0 (every channel. The gap is PSD and peripheral, its iterates telescope, their traces are nonnegative with partial sums ≤ card n · tr(AᴴA), so they are summable and → 0, each entry is ≤ the trace, so the gap decays and is 0.)
mul_mem_peripheral_of_le_stable : peripheral Φ ≤ S → A ∈ peripheral Φ → B ∈ peripheral Φ → A * B ∈ peripheral Φ
peripheral_le_stable_iff_gram : peripheral Φ ≤ S ↔ ∀ μ A, ‖μ‖ = 1 → Φ.adjoint A = μ • A → Aᴴ * A ∈ peripheral Φ
peripheral_le_stable_iff_mul : peripheral Φ ≤ S ↔ ∀ A ∈ peripheral Φ, ∀ B ∈ peripheral Φ, A * B ∈ peripheral Φ
isCompl_stable_decaying_iff_mul_eigen : IsCompl (toSubmodule S) (decaying Φ) ↔ (∀ A ∈ peripheral Φ, ∀ B ∈ peripheral Φ, A * B ∈ peripheral Φ) ∧ ∀ A μ, A ∈ S → A ≠ 0 → Φ.adjoint A = μ • A → ‖μ‖ = 1
peripheral_le_stable is now a case of peripheral_le_stable_iff. The lazy wall and the ampDamp witness are its two cases, and lazy_peripheral_not_mul_closed is the product-form failure.
- obstacle: none. The reader's end form (product closure) is proved, along with the gap, intertwining and Gram forms.

### Z2. NEW round 2: the two-sided stable part under DualFaithful alone, with no state (finding 2)

- outcome: **pushed**
- theorems: iterate_mem_stable : A ∈ S → ∀ k, Φ.adjoint^[k] A ∈ S
minpoly_adjoint_of_mem_stable : DualFaithful Φ → A ∈ S → minpoly ℂ (Φ.adjoint A) = minpoly ℂ A (minpoly.algHom_eq through stableAdjoint, which is injective)
minpoly_iterate_of_mem_stable : DualFaithful Φ → A ∈ S → ∀ k, minpoly ℂ (Φ.adjoint^[k] A) = minpoly ℂ A
isNilpotent_of_mem_stable_of_mem_decaying : DualFaithful Φ → A ∈ S → A ∈ decaying Φ → IsNilpotent A (the strongest one-sided form: p = X^m·q with q(0) ≠ 0, det(q(Φ*^k A)) → q(0)^card ≠ 0, so one iterate has m-th power 0 and p ∣ X^m)
eq_zero_of_mem_stable_star_of_mem_decaying : DualFaithful Φ → A ∈ S → Aᴴ ∈ S → A ∈ decaying Φ → A = 0
norm_eq_one_of_mem_stable_star_of_eigen : DualFaithful Φ → A ∈ S → Aᴴ ∈ S → A ≠ 0 → Φ.adjoint A = μ • A → ‖μ‖ = 1
adjoint_mem_stableStar : A ∈ stableStar Φ → Φ.adjoint A ∈ stableStar Φ
disjoint_stableStar_decaying : DualFaithful Φ → Disjoint (stableStar Φ) (decaying Φ)
stableStar_le_peripheral : DualFaithful Φ → stableStar Φ ≤ peripheral Φ
isCompl_stableStar_decaying_iff : DualFaithful Φ → (IsCompl (stableStar Φ) (decaying Φ) ↔ ∀ A ∈ peripheral Φ, ∀ B ∈ peripheral Φ, A * B ∈ peripheral Φ)
ampDamp_stableStar_split : IsCompl (stableStar ampDamp) (decaying ampDamp) (the one-sided splitting fails there, W1)
- obstacle: none. The reader's reasoning (stableAut keeps minimal polynomials, so S ∩ decaying is nilpotent; AᴴA PSD and nilpotent gives 0) is now Lean. The two-sided splitting got an exact condition as well.

### W4. NEW round 2: wall for DualFaithful in the two-sided and nilpotent forms (drop chain)

- outcome: **wall**
- theorems: dropChain := ![![1,0],![1,0]], dropChain_stochastic, dropChannel, drop_adjoint_E11 : dropChannel.adjoint (single 1 1 1) = 0, drop_E11_mem_stable
drop_two_sided_wall : ¬ DualFaithful dropChannel ∧ single 1 1 1 ∈ stableZeroGap dropChannel ∧ (single 1 1 1)ᴴ ∈ stableZeroGap dropChannel ∧ single 1 1 1 ∈ decaying dropChannel ∧ single 1 1 1 ≠ 0 ∧ ¬ IsNilpotent (single 1 1 1) ∧ dropChannel.adjoint (single 1 1 1) = (0:ℂ) • single 1 1 1 ∧ ‖(0:ℂ)‖ ≠ 1
- obstacle: none. The other premises are only being a KrausChannel, and the witness meets them all.

### W5. NEW round 2: walls for premises with no wall yet (findings 4, 6, 7)

- outcome: **wall**
- theorems: flip_gram_eigen_wall : (flipChannel.apply flipState = flipState ∧ IsPosSemidef flipState) ∧ (¬ ∃ ρ, flipChannel.apply ρ = ρ ∧ IsPosDef ρ) ∧ single 0 0 1 ≠ 0 ∧ flipChannel.adjoint ((single 0 0 1)ᴴ * single 0 0 1) = (1/2:ℂ) • ((single 0 0 1)ᴴ * single 0 0 1) ∧ (1/2:ℂ) ≠ 1 (PD wall for eq_one_of_gram_eigen_of_faithful_state)
jordan_wall (STRENGTHENED, appended conjunct) : … ∧ single 1 1 1 ∉ (adjointLin shiftChannel).eigenspace 0 ∧ single 1 1 1 ∉ peripheral shiftChannel (wall for 1 ≤ ‖μ‖ in maxGenEigenspace_le_peripheral)
eigen_mem_stable_iff: docstring wall citations (ampDamp for →, lazy for ←); the walls already existed
- obstacle: none

### W6. NEW round 2: wall for the ρ premises of stableAut_symm_apply_of_invariant (finding 9)

- outcome: **wall**
- theorems: ampDamp_symm_formula_wall : DualFaithful ampDamp ∧ (IsUnit (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧ ampDamp.apply 1 ≠ 1 ∧ ↑((stableAut ampDamp ampDamp_faithful).symm 1) ≠ ampDamp.apply (↑(1 : stableZeroGap ampDamp) * 1) * 1⁻¹) ∧ (ampDamp.apply (single 0 0 1) = single 0 0 1 ∧ ¬ IsUnit (single 0 0 1) ∧ ↑((stableAut ampDamp ampDamp_faithful).symm 1) ≠ ampDamp.apply (↑(1 : stableZeroGap ampDamp) * single 0 0 1) * (single 0 0 1)⁻¹)
- obstacle: none. ρ = 1 is invertible and not invariant. ρ = |0⟩⟨0| is invariant and not invertible. Both make the formula fail at B = 1.

### Z3. NEW round 2: Rahaman's star, spectral and bijection parts under the exact premise stable = peripheral (finding 10)

- outcome: **pushed**
- theorems: conjTranspose_mem_stable_of_eq_peripheral : toSubmodule S = peripheral Φ → A ∈ S → Aᴴ ∈ S
stable_hasEigenvalue_iff_of_eq_peripheral : toSubmodule S = peripheral Φ → (HasEigenvalue (stableAdjoint Φ).toLinearMap μ ↔ HasEigenvalue (adjointLin Φ) μ ∧ ‖μ‖ = 1)
spectrum_stable_eq_of_eq_peripheral : toSubmodule S = peripheral Φ → spectrum ℂ (stableAdjoint Φ).toLinearMap = {μ | μ ∈ spectrum ℂ (adjointLin Φ) ∧ ‖μ‖ = 1}
stableAdjoint_bijective_of_eq_peripheral : toSubmodule S = peripheral Φ → Function.Bijective (stableAdjoint Φ) (no DualFaithful: onto via μ⁻¹ • x, injective by finite dimension)
stable_star_automorphism_of_eq_peripheral : toSubmodule S = peripheral Φ → (∀ A ∈ S, Aᴴ ∈ S) ∧ (∀ A, Φ.adjoint Aᴴ = (Φ.adjoint A)ᴴ) ∧ Bijective (stableAdjoint Φ) ∧ (∀ A ∈ S, ∀ B ∈ S, Φ.adjoint (A * B) = Φ.adjoint A * Φ.adjoint B)
The faithful-state forms (stable_hasEigenvalue_iff, spectrum_stable_eq, conjTranspose_mem_stable_of_faithful_state, stable_star_automorphism_of_faithful_state) are now one-line cases through stable_eq_peripheral. Only the inverse formula still needs an invertible invariant ρ.
- obstacle: none

## builds

Command: /Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/six-RAH/joined/run-mathlib.sh PeripheralSpectrum. It runs through leanq.sh, and its J= line is already repointed to the lane copy. It ran 4 times this round, each with exit 0:
- Run 9 (28 s): one unused-variable warning, fixed.
- Run 10 (40 s) and run 11 (22 s): 25 #print axioms lines on the main new and changed theorems (peripheral_le_stable_iff and its _intertwine/_gram/_mul forms, gap_eq_zero_of_gram_mem_peripheral, isCompl_stable_decaying_iff_mul_eigen, conjTranspose_mem_peripheral, stable_star_automorphism_of_eq_peripheral, spectrum_stable_eq_of_eq_peripheral, isNilpotent_of_mem_stable_of_mem_decaying, eq_zero_of_mem_stable_star_of_mem_decaying, norm_eq_one_of_mem_stable_star_of_eigen, stableStar_le_peripheral, isCompl_stableStar_decaying_iff, ampDamp_stableStar_split, drop_two_sided_wall, ampDamp_symm_formula_wall, lazy_peripheral_wall, lazy_peripheral_not_mul_closed, flip_gram_eigen_wall, jordan_wall, absorb_star_spectrum_without_faithful_state, peripheral_splitting, stable_star_automorphism_of_faithful_state, isCompl_stable_decaying_iff). All 25 are [propext, Classical.choice, Quot.sound].
- Run 12, the final run (35 s): the print lines removed, PeripheralSpectrum.log empty (no warnings, no errors).

The file has 154 theorem declarations and 23 def/abbrev. It has no sorry, admit, axiom or native_decide. It imports SchwarzGap and specific Mathlib modules: the six from round 1 plus Minpoly.Field, IntegralClosure.Algebra.Basic, Topology.Algebra.Polynomial, Topology.Instances.Matrix, InfiniteSum.Real and Polynomial.Div. It does not import IteratedChannel. No core file was touched, so there was no core build. cmp against joined-7 shows every other symlink-free .lean file in symmetry-ladder/ identical, and nothing imports PeripheralSpectrum. Only this file was built. The full suite and gates were deliberately not run, as the brief's rules say.

## leanRuns

12

## fixRounds

2

## publicNamesChanged

None removed or renamed. Two statements were strengthened by appending a final conjunct; nothing else uses them (lazy_codisjoint_wall's .2.1 is unaffected):
- lazy_peripheral_wall gained `¬ ∀ i, lazyObs * kraus i = kraus i * lazyObs`.
- jordan_wall gained `single 1 1 1 ∉ peripheral shiftChannel`.

Same statements with new proofs: mem_stable_of_peripheral, eigen_and_stable_of_intertwine, peripheral_iff_intertwine, peripheral_le_stable, stable_le_peripheral_of_disjoint, isCompl_stable_decaying_iff, stable_hasEigenvalue_iff, spectrum_stable_eq, conjTranspose_mem_stable_of_faithful_state, stable_star_automorphism_of_faithful_state. Of these, stable_hasEigenvalue_iff and spectrum_stable_eq moved from section 4 to section 7 so they can be cases.

New names:
- Generic and energy lemmas: tendsto_zero_of_norm_apply_le, eq_zero_of_isHermitian_of_isNilpotent, norm_apply_le_trace_re_of_psd, iterate_adjoint_psd, iterate_adjoint_sub.
- Condition (i): mem_stable_of_eigen_of_gap_zero, gap_eq_zero_iff_intertwine_of_eigen, peripheral_le_stable_iff, peripheral_le_stable_iff_intertwine, conjTranspose_mem_peripheral, gap_eq_of_eigen, gap_eq_zero_of_gram_mem_peripheral, mul_mem_peripheral_of_le_stable, peripheral_le_stable_iff_gram, peripheral_le_stable_iff_mul.
- Splitting and stable = peripheral forms: le_peripheral_of_invariant_of_disjoint, isCompl_decaying_iff_eq_of_le, isCompl_stable_decaying_iff_mul_eigen, conjTranspose_mem_stable_of_eq_peripheral, stable_hasEigenvalue_iff_of_eq_peripheral, spectrum_stable_eq_of_eq_peripheral, stableAdjoint_bijective_of_eq_peripheral, stable_star_automorphism_of_eq_peripheral.
- Two-sided part: iterate_mem_stable, minpoly_adjoint_of_mem_stable, minpoly_iterate_of_mem_stable, isNilpotent_of_mem_stable_of_mem_decaying, eq_zero_of_mem_stable_star_of_mem_decaying, norm_eq_one_of_mem_stable_star_of_eigen, stableStar (def), mem_stableStar, adjoint_mem_stableStar, disjoint_stableStar_decaying, stableStar_le_peripheral, isCompl_stableStar_decaying_iff.
- Walls and witnesses: ampDamp_apply_E00, ampDamp_symm_formula_wall, ampDamp_stableStar_split, lazy_peripheral_not_mul_closed, absorb_star_spectrum_without_faithful_state, flip_gram_eigen_wall, dropChain, dropChain_stochastic, dropChannel, drop_adjoint_E11, drop_E11_mem_stable, drop_two_sided_wall.

## doubts

1. peripheral_le_stable_iff (the gap form) is close to the definition. The substantive exact forms of (i) are _gram and _mul, which rest on gap_eq_zero_of_gram_mem_peripheral.
2. The head reads Rahaman's M_{E^∞} as a two-sided multiplicative domain. That reading comes from LITERATURE S1/S4 as recorded there, not from the paper. Read that way, isCompl_stableStar_decaying_iff is the natural non-unital analogue of his splitting under DualFaithful. That is an interpretation, not a theorem about his statement.
3. stableStar is a ℂ-submodule. That it is also a star-subalgebra is true but not stated.
4. No independent reader has checked this round's docstrings against the Lean. The build only checks that the statements compile.
5. The head now runs about 150 lines. A reader may want it compressed.

## Open findings left after two fix rounds

- **[wording/medium] gap_eq_zero_of_peripheral, mem_stable_of_peripheral, peripheral_le_stable, peripheral_iff_intertwine, norm_eq_one_of_gap_zero_of_eigen, eigen_mem_stable_iff, eq_zero_of_mem_stable_of_mem_decaying, disjoint_stable_decaying, stable_eq_peripheral, isCompl_stable_decaying, stable_hasEigenvalue_iff, spectrum_stable_eq, peripheral_splitting**

  Each name reads as an unconditional fact, but every one of these theorems assumes a faithful invariant state, `(hinv : Φ.apply ρ = ρ) (hρ : IsPosDef ρ)`. Example: `theorem peripheral_le_stable (Φ : KrausChannel ι n n) {ρ : Matrix n n ℂ} (hinv : Φ.apply ρ = ρ) (hρ : IsPosDef ρ) : peripheral Φ ≤ Subalgebra.toSubmodule (stableZeroGap Φ)`. Its name is the exact statement that `lazy_peripheral_wall` refutes. It sits beside `peripheral_le_stable_iff` and `ampDamp_peripheral_le_stable`, which need no state. In the same way, `gap_eq_zero_of_peripheral` and `mem_stable_of_peripheral` say 'peripheral gives zero gap or stable', which is false for the lazy gambler. `isCompl_stable_decaying`, `disjoint_stable_decaying` and `spectrum_stable_eq` each fail at amplitude damping. Two sibling theorems do carry the premise in their names (`conjTranspose_mem_stable_of_faithful_state`, `stable_star_automorphism_of_faithful_state`). The phrase 'the peripheral splitting' also names two different theorems: the docstring of `isCompl_peripheral_decaying` ('The peripheral splitting, for every channel') and the faithful-state theorem `peripheral_splitting`.

  Proposed: Add `_of_faithful_state` to these 13 names, for example `peripheral_le_stable_of_faithful_state`, `gap_eq_zero_of_eigen_of_faithful_state` and `peripheral_splitting_of_faithful_state`. No other file imports `PeripheralSpectrum`, so the rename breaks nothing.

- **[wall-defective/low] drop_two_sided_wall**

  The module head says the wall shows that `DualFaithful` 'cannot be dropped from the two-sided forms or the nilpotent form'. The statement is `¬ DualFaithful dropChannel ∧ E11 ∈ stableZeroGap ∧ E11ᴴ ∈ stableZeroGap ∧ E11 ∈ decaying ∧ E11 ≠ 0 ∧ ¬ IsNilpotent E11 ∧ adjoint E11 = 0 • E11 ∧ ‖0‖ ≠ 1`. That covers `isNilpotent_…`, `eq_zero_of_mem_stable_star_…`, `norm_eq_one_of_mem_stable_star_…` and `disjoint_stableStar_decaying`. It does not show that the iff `isCompl_stableStar_decaying_iff` fails without `DualFaithful`: that needs the product-closure side to hold while `IsCompl` fails. For `stableStar_le_peripheral`, `E11 ∉ peripheral` is not stated. It is one line from `disjoint_peripheral_decaying`.

  Proposed: Add these clauses to the wall: `(∀ A ∈ peripheral dropChannel, ∀ B ∈ peripheral dropChannel, A * B ∈ peripheral dropChannel) ∧ ¬ IsCompl (stableStar dropChannel) (decaying dropChannel) ∧ single 1 1 1 ∉ peripheral dropChannel`. The peripheral part is the scalars, since `Φ* X = X 0 0 • 1`. Alternatively, narrow the head sentence to the forms the wall actually breaks.

- **[still-short/low] (missing join) stableStar vs stableZeroGap**

  The file proves the two-sided forms (`stableStar`, under `DualFaithful`) and the one-sided forms (under a faithful state or `S = peripheral`) separately. It never states that the two coincide where Rahaman's reading applies, although `conjTranspose_mem_stable_of_eq_peripheral` and `conjTranspose_mem_stable_of_faithful_state` give it at once. The head says that M_{E^∞} is two-sided and is read as `stableZeroGap` only for unital channels. No theorem joins `stableStar` to `stableZeroGap` there.

  Proposed: End form: `stableStar_eq_of_eq_peripheral : Subalgebra.toSubmodule (stableZeroGap Φ) = peripheral Φ → stableStar Φ = Subalgebra.toSubmodule (stableZeroGap Φ)`, with the faithful-state case and the unital case (`ρ = 1`) as corollaries.

- **[overstated/medium] drop_two_sided_wall (and the module header's 'Walls for other premises', third bullet)**

  Lean: `drop_two_sided_wall : ¬ DualFaithful dropChannel ∧ single 1 1 1 ∈ stableZeroGap dropChannel ∧ (single 1 1 1)ᴴ ∈ stableZeroGap dropChannel ∧ single 1 1 1 ∈ decaying dropChannel ∧ single 1 1 1 ≠ 0 ∧ ¬ IsNilpotent (single 1 1 1) ∧ dropChannel.adjoint (single 1 1 1) = (0:ℂ) • single 1 1 1 ∧ ‖(0:ℂ)‖ ≠ 1`. I checked it premise by premise. It meets every other premise of `isNilpotent_of_mem_stable_of_mem_decaying` (hS, hD), `eq_zero_of_mem_stable_star_of_mem_decaying` (hS, hS', hD) and `norm_eq_one_of_mem_stable_star_of_eigen` (hS, hS', hA0, he), and it fails each conclusion, so it is a sound wall for those three. The header goes further: 'So `DualFaithful` cannot be dropped from the two-sided forms or the nilpotent form.' Three more two-sided forms take `hΦ`: `disjoint_stableStar_decaying`, `stableStar_le_peripheral` and `isCompl_stableStar_decaying_iff`. No Lean clause states that any of them fails. For the first two the failure is one line from the existing clauses. For the iff, the failure needs the drop chain's peripheral part to be closed under products. That is true (Φ*A = A 0 0 • 1, so the peripheral part is the scalars), but the file never proves it.

  Proposed: Append three conjuncts: `¬ Disjoint (stableStar dropChannel) (decaying dropChannel)`, `¬ stableStar dropChannel ≤ peripheral dropChannel`, and `(∀ A ∈ peripheral dropChannel, ∀ B ∈ peripheral dropChannel, A * B ∈ peripheral dropChannel) ∧ ¬ IsCompl (stableStar dropChannel) (decaying dropChannel)`. The last needs a scalar lemma for the drop chain like `absorb_eigen`. Otherwise, narrow the header sentence to the three theorems the wall reaches.

- **[still-short/medium] ampDamp_stable_decaying_wall / isNilpotent_of_mem_stable_of_mem_decaying (the one-sided stable set without a faithful state)**

  Beside the ampDamp wall, the file gives as the strongest true form for the one-sided stable set S: the exact iffs, plus `IsNilpotent A` for A ∈ S ⊓ decaying under DualFaithful. A stronger true form, holding for every channel, is in reach with machinery already in the file. Any subspace W that the dual map keeps splits as (W ⊓ peripheral) ⊕ (W ⊓ decaying). The proof is the one in `le_peripheral_of_invariant_of_disjoint` (`Submodule.eq_iSup_inf_genEigenspace`, `maxGenEigenspace_le_decaying`, `maxGenEigenspace_le_peripheral`) without the disjointness step, and `disjoint_peripheral_decaying` gives the direct sum. At W = S this is the one-sided splitting with no premise. Also, S ⊓ decaying is a two-sided ideal of the subalgebra S: `iterate_adjoint_mul` gives Φ*^k(AB) = Φ*^k A · Φ*^k B, one factor tends to 0 and the other is bounded by `energy_iterate_le`. Under DualFaithful it is therefore a nil ideal. `le_peripheral_of_invariant_of_disjoint` would become the case W ⊓ decaying = ⊥ (Rule 4).

  Proposed: End form: `theorem invariant_split (W) (hW : ∀ x ∈ W, adjointLin Φ x ∈ W) : IsCompl (W ⊓ peripheral Φ) (W ⊓ decaying Φ)` (complements inside W, e.g. `W ⊓ peripheral Φ ⊔ W ⊓ decaying Φ = W ∧ Disjoint …`). Add `mul_mem_stable_decaying : A ∈ S → A ∈ decaying Φ → B ∈ S → A * B ∈ decaying Φ ∧ B * A ∈ decaying Φ`. State the ampDamp wall as the case where S ⊓ decaying is the nonzero nil ideal span{|0⟩⟨1|}.

- **[still-short/low] minpoly_adjoint_of_mem_stable, minpoly_iterate_of_mem_stable, isNilpotent_of_mem_stable_of_mem_decaying (hS), gap_eq_zero_of_gram_mem_peripheral (hμ)**

  These substantive premises have no wall in Lean, though each has a witness already in the file one clause away. (1) `minpoly_adjoint_of_mem_stable (hΦ : DualFaithful Φ) (hA : A ∈ stableZeroGap Φ) : minpoly ℂ (Φ.adjoint A) = minpoly ℂ A`. For hΦ: the drop or shift |1⟩⟨1| (resp. |0⟩⟨0|) is stable and idempotent, with minpoly X² − X, and its image 0 has minpoly X. For hA: the coin's diag(1, −1) (unital, so DualFaithful by `faithful_of_unital`) is not stable, with minpoly X² − 1, and its image 0 has minpoly X. (2) In `isNilpotent_of_mem_stable_of_mem_decaying`, hS: the coin's diag(1, −1) decays (eigenvalue 0) and is not nilpotent (its square is 1). (3) In `gap_eq_zero_of_gram_mem_peripheral (hμ : ‖μ‖ = 1) (hA) (hP : Aᴴ * A ∈ peripheral Φ) : gap Φ A = 0`, hμ: for the coin, diag(1, −1)ᴴ·diag(1, −1) = 1 is peripheral, the eigenvalue is 0 and the gap is ≠ 0 (`coin_gap_obs_ne_zero`). hP of the same theorem is walled by the lazy gambler, by contraposition.

  Proposed: Append to `coin_eigen_gap_wall`: `DualFaithful coinChannel ∧ coinObs ∈ decaying coinChannel ∧ ¬ IsNilpotent coinObs ∧ coinObsᴴ * coinObs ∈ peripheral coinChannel ∧ minpoly ℂ (coinChannel.adjoint coinObs) ≠ minpoly ℂ coinObs`. Append `minpoly ℂ (Φ.adjoint E) ≠ minpoly ℂ E` to the drop/shift wall. Cite each in the theorem docstrings.

- **[still-short/low] isCompl_stableStar_decaying_iff / norm_eq_one_of_mem_stable_star_of_eigen (Rahaman's spectral clause on the two-sided reading)**

  The header reads Rahaman's M_{E^∞} as two-sided and says the ampDamp wall rests on one-sidedness. On the two-sided part, (iv) is proved only elementwise: `norm_eq_one_of_mem_stable_star_of_eigen : DualFaithful Φ → A ∈ S → Aᴴ ∈ S → A ≠ 0 → Φ.adjoint A = μ • A → ‖μ‖ = 1`. Rahaman's clause 'the spectrum of E on M_{E^∞} is the peripheral spectrum' is not stated for `stableStar`, which is a *-subalgebra mapped into itself (`adjoint_mem_stableStar`). Under the two-sided reading, his spectral part therefore has no counterpart without a faithful state.

  Proposed: End form: with the dual map restricted to `stableStar Φ`, under DualFaithful its spectrum is ⊆ {‖μ‖ = 1}, and it equals `{μ ∈ spectrum ℂ (adjointLin Φ) | ‖μ‖ = 1}` exactly where the peripheral part is closed under products (through `isCompl_stableStar_decaying_iff` and `stable_hasEigenvalue_iff_of_eq_peripheral`'s argument).

- **[still-short/medium] stableStar (with disjoint_stableStar_decaying, stableStar_le_peripheral, norm_eq_one_of_mem_stable_star_of_eigen, isCompl_stableStar_decaying_iff)**

  `noncomputable def stableStar (Φ) : Submodule ℂ (Matrix n n ℂ)` with carrier `{A | A ∈ stableZeroGap Φ ∧ Aᴴ ∈ stableZeroGap Φ}`. Under `DualFaithful` the file proves (ii) and (iv) on this part and the splitting iff product closure. It never proves Rahaman's automorphism part (S4 Thm 2.5) on it, although the head reads Rahaman's M_{E^∞} as this two-sided object. That part needs no state. stableStar is closed under products (stableZeroGap is a subalgebra, (AB)ᴴ = BᴴAᴴ) and under ᴴ. The dual map sends it into itself (`adjoint_mem_stableStar`), is injective on it (it is injective on the stable set, `stableAdjoint_bijective`), so it is onto by finite dimension, and it is multiplicative and keeps ᴴ. So for amplitude damping and every DualFaithful channel, the dual map is a *-automorphism of the two-sided part with no invariant state, and its spectrum there lies on the circle. Only the eigenvector form (`norm_eq_one_of_mem_stable_star_of_eigen`) is stated, not the spectrum. The exact every-channel forms that the one-sided part has (`disjoint_stable_decaying_iff`, `isCompl_stable_decaying_iff`) are also missing for stableStar. The Z2 target is reached for (ii), (iv) and (iii), and falls short of an evident end for the automorphism and spectral parts.

  Proposed: In reach, a few lines each: `theorem stableStar_star_automorphism (hΦ : DualFaithful Φ) : (∀ A ∈ stableStar Φ, ∀ B ∈ stableStar Φ, A * B ∈ stableStar Φ) ∧ (∀ A ∈ stableStar Φ, Aᴴ ∈ stableStar Φ) ∧ (∀ B ∈ stableStar Φ, ∃! A, A ∈ stableStar Φ ∧ Φ.adjoint A = B) ∧ spectrum ℂ ((adjointLin Φ).restrict (fun _ h => adjoint_mem_stableStar Φ h)) ⊆ {μ | μ ∈ spectrum ℂ (adjointLin Φ) ∧ ‖μ‖ = 1}`, plus, for every channel, `Disjoint (stableStar Φ) (decaying Φ) ↔ stableStar Φ ≤ peripheral Φ` (from `le_peripheral_of_invariant_of_disjoint`).

- **[still-short/low] isCompl_stable_decaying_iff_mul_eigen**

  `IsCompl (toSubmodule (stableZeroGap Φ)) (decaying Φ) ↔ (∀ A ∈ peripheral Φ, ∀ B ∈ peripheral Φ, A * B ∈ peripheral Φ) ∧ ∀ A μ, A ∈ stableZeroGap Φ → A ≠ 0 → Φ.adjoint A = μ • A → ‖μ‖ = 1`. The head calls this the exact condition 'checked on the channel', but its second conjunct is (iv) restated on the stable set (equivalent to (ii) by `disjoint_stable_decaying_iff_eigen`). So this form reads (iii) ⟺ (i) ∧ (iv). The structural reason for the amplitude-damping wall exists only as prose: the docstring says 'The wall rests on the stable set being one-sided'. Under `DualFaithful` the second conjunct can be replaced by *-closure of the stable set. (→) holds by `isCompl_stable_decaying_iff` and `conjTranspose_mem_stable_of_eq_peripheral`. (←) holds because *-closure makes the stable set equal stableStar, so `isCompl_stableStar_decaying_iff` applies. This would turn the prose 'rests on' into a theorem and tie the splitting to Rahaman's two-sidedness.

  Proposed: `theorem isCompl_stable_decaying_iff_mul_star (hΦ : DualFaithful Φ) : IsCompl (Subalgebra.toSubmodule (stableZeroGap Φ)) (decaying Φ) ↔ (∀ A ∈ peripheral Φ, ∀ B ∈ peripheral Φ, A * B ∈ peripheral Φ) ∧ ∀ A ∈ stableZeroGap Φ, Aᴴ ∈ stableZeroGap Φ` (in reach, from existing lemmas). Also soften 'checked on the channel' in the head.

- **[still-short/low] lazy_peripheral_wall / lazy_codisjoint_wall**

  The exact condition `stable_eq_peripheral_iff` / `isCompl_stable_decaying_iff_mul_eigen` has two conjuncts. Their independence is certified one way only. `ampDamp_stable_decaying_wall` shows (i) ∧ ¬(ii). No theorem shows ¬(i) ∧ (ii), so it is not shown that the product-closure conjunct cannot be dropped while the second holds. The lazy gambler is such a case: the five intertwining equations (edges 0→0, 1→0, 1→1, 1→2, 2→2) force a zero-gap matrix to be diagonal with A00 = A11 = A22, so its stable set is the scalars. They are fixed, so they meet the decaying part only in 0. `lazy_gap_zero_diag` proves only s00 = s22.

  Proposed: `theorem lazy_stable_disjoint : Disjoint (Subalgebra.toSubmodule (stableZeroGap lazyChannel)) (decaying lazyChannel)` (in reach, by the scalar computation, as in `absorb_gap_zero`). Pair it with `lazy_peripheral_not_mul_closed` as the wall for dropping the first conjunct.

- **[wall-defective/low] ampDamp_symm_formula_wall**

  The second half states `ampDamp.apply (single 0 0 1) = single 0 0 1 ∧ ¬ IsUnit (single 0 0 1) ∧ (stableAut …).symm 1 ≠ ampDamp.apply (1 * single 0 0 1) * (single 0 0 1)⁻¹`. The failure comes from Mathlib's convention that a singular matrix's `⁻¹` is `0` (`nonsing_inv_apply_not_isUnit`). It shows that a junk value breaks the formula, not that invertibility is needed for any right factor. So the wall for the `IsUnit ρ` premise of `stableAut_symm_apply_of_invariant` depends on a convention.

  Proposed: Use a form free of the convention: `¬ ∃ X : Matrix (Fin 2) (Fin 2) ℂ, ∀ B : stableZeroGap ampDamp, (((stableAut ampDamp ampDamp_faithful).symm B : stableZeroGap ampDamp) : Matrix _ _ ℂ) = ampDamp.apply ((B : Matrix _ _ ℂ) * single 0 0 1) * X`. At B = 1 this reads |0⟩⟨0| * X = 1, false at entry (1,1).
