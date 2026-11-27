import QuantumOperatorLayer.QuantumOperatorBase
import QuantumOperatorLayer.IncompatibleObservables
import QuantumOperatorLayer.SubalgebraBoundary
import QuantumOperatorLayer.BellBlindness
import QuantumOperatorLayer.PetzRecovery
import Becoming.OpenComposition
import Becoming.OplaxHistory
import Becoming.PacedStock
import ObservationalFidelity

/-!
# Commutative Degeneration Bridges & Three-Layer Operator Synthesis (`QuantumCommutativeBridge`)

AI-written (`Worker M4`, 26 November 2026). Implements R4 unified commutative-degeneration
bridges joining Layer 3 (`QuantumOperatorBase`, `IncompatibleObservables`, `SubalgebraBoundary`,
`BellBlindness`, `PetzRecovery`) back to Layer 2 (`ObservationalFidelity`) and Layer 1
(`Becoming.OpenComposition`, `Becoming.OplaxHistory`, `Becoming.PacedStock`):

1. **Diagonal Embedding & TV Identity (`diagState`, `diagState_traceDist_eq_tvDist`):**
   `traceDist (diagState p) (diagState q) = ObservationalFidelity.tvDist p q`, plus
   `diagState_chi2_eq_pearson` reducing quantum `χ²₁` to classical Pearson `χ²`.
2. **Kernel-to-Kraus & Bayesian Petz Specialization (`kernelToKraus`, `kernelToKraus_apply_diag`, `petz_specializes_to_bayes`):**
   Diagonal states pushed through `kernelToKraus K` match `ObservationalFidelity.pushKernel K p`,
   and `petzChannel` reduces identically to `bayesRecover q K`.
3. **Diagonal Separability & CHSH ≤ 2 (`diagonal_state_obeys_chsh_two`):**
   Every diagonal bipartite state `diagState p` (and `compBasisDiagState ρ`) is `IsSeparable` and
   obeys `|Tr(ρ * S_CHSH).re| ≤ 2`, contrasting with `bell_chsh_eq_two_sqrt_two` (`2 * √2 > 2`).
4. **Commutative Subalgebra `OpenComponent` Degeneration (`commutative_subalgebra_induced_openComponent`):**
   At `n_α = 1` (`I α = Unit`), `A = Z(A) ≤ A'`, `A` is commutative, `A`-local dynamics preserve
   all `A`-expectations, `edgeLaw`, `drawInt`, `drawExt`, and `favours`, and when `m_α = 1` as well,
   `condExpChannel` and `drawInt` collapse to the classical `edgeLaw` sector distribution.
5. **Unified Three-Layer Synthesis (`three_layer_operator_synthesis`):**
   Joins Layer 1 (`OpenComponent`, `C2CoupledAlignmentWitness.c2_coupled_fiber_split`,
   `PacedStock.slack_certifies_fine_kernel`), Layer 2 (`ObservationalFidelity.tvDist`,
   `per_query_not_implies_joint_marginal`, `zero_tv_does_not_prevent_fiber_viability_split`,
   `viability_risk_transfer_bound`), and Layer 3 (`pauli_xz_no_joint_povm`,
   `luders_nondisturb_iff_commute`, `typeI_center_eq_span_centralProj`,
   `commutant_drain_blind_to_local`, `three_layer_blindness_separation`, `barnum_knill_petz_bound`,
   `chi2_data_processing`, `traceNorm_sq_le_chi2`, `classical_bayes_petz_recovery_bound`,
   `diagState_traceDist_eq_tvDist`, `petz_specializes_to_bayes`).
-/

namespace QuantumOperatorLayer

open scoped Matrix Kronecker BigOperators

/-! ## Section 1: Diagonal Embedding, Trace Distance = TV, & Pearson χ² -/

/-- Canonical diagonal embedding `ObservationalFidelity.FinDist U → DensityState U`. -/
noncomputable def diagState {U : Type*} [Fintype U] [DecidableEq U]
    (p : ObservationalFidelity.FinDist U) : DensityState U :=
  diagDensity p

theorem diagState_eq_diagDensity {U : Type*} [Fintype U] [DecidableEq U]
    (p : ObservationalFidelity.FinDist U) :
    diagState p = diagDensity p :=
  rfl

theorem diagState_mat {U : Type*} [Fintype U] [DecidableEq U]
    (p : ObservationalFidelity.FinDist U) :
    (diagState p).mat = Matrix.diagonal (fun u => (p.w u : ℂ)) :=
  rfl

/-- **Commutative Metric Bridge (`diagState_traceDist_eq_tvDist`):**
Quantum trace distance between diagonal states equals classical total variation distance. -/
theorem diagState_traceDist_eq_tvDist {U : Type*} [Fintype U] [DecidableEq U]
    (p q : ObservationalFidelity.FinDist U) :
    traceDist (diagState p) (diagState q) = ObservationalFidelity.tvDist p q := by
  let w : SpectralWitness ((diagState p).mat - (diagState q).mat) :=
    { U := 1
      unitary := isUnitary_one
      eigs := fun u => p.w u - q.w u
      decomp := by
        rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
        ext u₁ u₂
        by_cases hu : u₁ = u₂
        · subst hu
          simp [diagState_mat]
        · simp [diagState_mat, Matrix.diagonal_apply_ne _ hu] }
  rw [traceDist, spectral_traceNormSplit w]
  rfl

/-- Explicit strictly positive `SpectralWitness` for `diagState q` with identity unitary `1`. -/
noncomputable def diagPosSpectralWitness {U : Type*} [Fintype U] [DecidableEq U]
    (q : ObservationalFidelity.FinDist U) (hq : ∀ u, 0 < q.w u) :
    PosSpectralWitness (diagState q).mat where
  U := 1
  unitary := isUnitary_one
  eigs := q.w
  decomp := by simp [diagState_mat]
  pos := hq

theorem diagPosSpectralWitness_sqrt_apply {U : Type*} [Fintype U] [DecidableEq U]
    (q : ObservationalFidelity.FinDist U) (hq : ∀ u, 0 < q.w u) (u₁ u₂ : U) :
    (diagPosSpectralWitness q hq).sqrt u₁ u₂ =
      if u₁ = u₂ then ((Real.sqrt (q.w u₁) : ℝ) : ℂ) else 0 := by
  dsimp only [PosSpectralWitness.sqrt, SpectralWitness.funcApply, diagPosSpectralWitness]
  rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  by_cases hu : u₁ = u₂
  · subst hu; simp
  · simp [hu]

theorem diagPosSpectralWitness_invSqrt_apply {U : Type*} [Fintype U] [DecidableEq U]
    (q : ObservationalFidelity.FinDist U) (hq : ∀ u, 0 < q.w u) (u₁ u₂ : U) :
    (diagPosSpectralWitness q hq).invSqrt u₁ u₂ =
      if u₁ = u₂ then (((Real.sqrt (q.w u₁))⁻¹ : ℝ) : ℂ) else 0 := by
  dsimp only [PosSpectralWitness.invSqrt, SpectralWitness.funcApply, diagPosSpectralWitness]
  rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  by_cases hu : u₁ = u₂
  · subst hu; simp
  · simp [hu]

/-- On diagonal states `diagState p, diagState q`, quantum `chi2Divergence` reduces to classical
Pearson `χ²`-divergence `∑ u, (p u - q u)^2 / q u`. -/
theorem diagState_chi2_eq_pearson {U : Type*} [Fintype U] [DecidableEq U]
    (p q : ObservationalFidelity.FinDist U) (hq : ∀ u, 0 < q.w u) :
    chi2Divergence (diagState p) (diagState q) (diagPosSpectralWitness q hq).isPosDef =
      ∑ u : U, (p.w u - q.w u) ^ 2 / q.w u := by
  let w := diagPosSpectralWitness q hq
  have hinv : (diagState q).mat⁻¹ = Matrix.diagonal (fun u => ((q.w u)⁻¹ : ℂ)) := by
    rw [w.inv_eq_funcApply]
    dsimp only [SpectralWitness.funcApply, w, diagPosSpectralWitness]
    rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    ext u₁ u₂
    by_cases hu : u₁ = u₂
    · subst hu; simp
    · simp [Matrix.diagonal_apply_ne _ hu]
  have hsub : (diagState p).mat - (diagState q).mat =
      Matrix.diagonal (fun u => ((p.w u - q.w u : ℝ) : ℂ)) := by
    ext u₁ u₂
    by_cases hu : u₁ = u₂
    · subst hu; simp [diagState_mat]
    · simp [diagState_mat, Matrix.diagonal_apply_ne _ hu]
  unfold chi2Divergence
  rw [hsub, hinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ## Section 2: Markov Kernels as Kraus Channels & Bayesian Specialization of Petz -/

/-- Lift a classical Markov kernel `K : ObservationalFidelity.FinKernel U V` to a
`KrausChannel (U × V) U V` with `kraus (u, v) = √(K(u)(v)) • E_{v, u}`. -/
noncomputable def kernelToKraus {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V] (K : ObservationalFidelity.FinKernel U V) :
    KrausChannel (U × V) U V where
  kraus uv := Matrix.of fun v u =>
    if uv.1 = u ∧ uv.2 = v then ((Real.sqrt ((K uv.1).w uv.2) : ℝ) : ℂ) else 0
  tp := by
    ext u₁ u₂
    rw [Matrix.sum_apply, Fintype.sum_prod_type]
    by_cases hu : u₁ = u₂
    · subst hu
      rw [Matrix.one_apply_eq]
      rw [Finset.sum_eq_single u₁]
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        have hterm : ∀ v : V,
            (∑ x : V,
              star (if u₁ = u₁ ∧ v = x then ((Real.sqrt ((K u₁).w v) : ℝ) : ℂ) else 0) *
                (if u₁ = u₁ ∧ v = x then ((Real.sqrt ((K u₁).w v) : ℝ) : ℂ) else 0)) =
              ((K u₁).w v : ℂ) := by
          intro v
          rw [Finset.sum_eq_single v]
          · simp only [true_and, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
              ← Complex.ofReal_mul, Real.mul_self_sqrt ((K u₁).nonneg v)]
          · intro x _ hxv
            simp [Ne.symm hxv]
          · intro hv
            exact absurd (Finset.mem_univ v) hv
        have hsum :
            (∑ v : V, ∑ x : V,
              star (if u₁ = u₁ ∧ v = x then ((Real.sqrt ((K u₁).w v) : ℝ) : ℂ) else 0) *
                (if u₁ = u₁ ∧ v = x then ((Real.sqrt ((K u₁).w v) : ℝ) : ℂ) else 0)) =
              ∑ v : V, ((K u₁).w v : ℂ) :=
          Finset.sum_congr rfl fun v _ => hterm v
        rw [hsum, ← Complex.ofReal_sum, (K u₁).sum_eq_one, Complex.ofReal_one]
      · intro u _ hu₁
        refine Finset.sum_eq_zero fun v _ => ?_
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
        refine Finset.sum_eq_zero fun x _ => ?_
        simp [hu₁]
      · intro hmem; exact absurd (Finset.mem_univ u₁) hmem
    · rw [Matrix.one_apply_ne hu]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases h1 : u = u₁
      · subst h1; simp [hu]
      · simp [h1]

/-- **Kernel Pushforward Commutative Bridge (`kernelToKraus_apply_diag`):**
Applying `kernelToKraus K` to `diagState p` produces `diagState (pushKernel K p)`. -/
theorem kernelToKraus_apply_diag {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    (K : ObservationalFidelity.FinKernel U V) (p : ObservationalFidelity.FinDist U) :
    (kernelToKraus K).apply (diagState p).mat =
      (diagState (ObservationalFidelity.pushKernel K p)).mat := by
  ext v₁ v₂
  simp only [KrausChannel.apply, kernelToKraus, diagState_mat, Matrix.sum_apply,
    Fintype.sum_prod_type]
  by_cases hv : v₁ = v₂
  · subst hv
    rw [Matrix.diagonal_apply_eq]
    calc
      ∑ u : U, ∑ v : V,
          ((Matrix.of fun v' u' =>
              if u = u' ∧ v = v' then ((Real.sqrt ((K u).w v) : ℝ) : ℂ) else 0) *
            Matrix.diagonal (fun u' => (p.w u' : ℂ)) *
            (Matrix.of fun v' u' =>
              if u = u' ∧ v = v' then ((Real.sqrt ((K u).w v) : ℝ) : ℂ) else 0)ᴴ) v₁ v₁
          = ∑ u : U, ((p.w u * (K u).w v₁ : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_eq_single v₁]
            · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
              rw [Finset.sum_eq_single u]
              · rw [Finset.sum_eq_single u]
                · simp only [Matrix.diagonal_apply_eq, and_self, ↓reduceIte,
                    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
                  rw [mul_right_comm, Real.mul_self_sqrt ((K u).nonneg v₁), mul_comm]
                · intro u' _ hu'; simp [Ne.symm hu']
                · intro hmem; exact absurd (Finset.mem_univ u) hmem
              · intro u' _ hu'
                have hright :
                    star (if u = u' ∧ v₁ = v₁ then ((Real.sqrt ((K u).w v₁) : ℝ) : ℂ) else 0) = 0 := by
                  simp [Ne.symm hu']
                rw [hright, mul_zero]
              · intro hmem; exact absurd (Finset.mem_univ u) hmem
            · intro v _ hvv₁
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
              refine Finset.sum_eq_zero fun x _ => ?_
              have hright : star (if u = x ∧ v = v₁ then ((Real.sqrt ((K u).w v) : ℝ) : ℂ) else 0) = 0 := by
                simp [hvv₁]
              rw [hright, mul_zero]
            · intro hmem; exact absurd (Finset.mem_univ v₁) hmem
      _ = ((ObservationalFidelity.pushKernel K p).w v₁ : ℂ) := by
            simp only [ObservationalFidelity.pushKernel, Complex.ofReal_sum]
  · rw [Matrix.diagonal_apply_ne _ hv]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hvv₁ : v = v₁
    · subst hvv₁
      have hright : star (if u = x ∧ v = v₂ then ((Real.sqrt ((K u).w v) : ℝ) : ℂ) else 0) = 0 := by
        simp [hv]
      rw [hright, mul_zero]
    · have hleft :
          (∑ y : U,
            (if u = y ∧ v = v₁ then ((Real.sqrt ((K u).w v) : ℝ) : ℂ) else 0) *
              Matrix.diagonal (fun u' => (p.w u' : ℂ)) y x) = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [hvv₁]
      rw [hleft, zero_mul]

theorem kernelToKraus_applyDensity_diag {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    (K : ObservationalFidelity.FinKernel U V) (p : ObservationalFidelity.FinDist U) :
    (kernelToKraus K).applyDensity (diagState p) =
      diagState (ObservationalFidelity.pushKernel K p) :=
  DensityState.ext (kernelToKraus_apply_diag K p)

/-- Explicit `PosSpectralWitness` for `(kernelToKraus K).apply (diagState q).mat` with unitary `1`. -/
noncomputable def diagPushPosSpectralWitness {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    (q : ObservationalFidelity.FinDist U) (K : ObservationalFidelity.FinKernel U V)
    (hKq : ∀ v, 0 < (ObservationalFidelity.pushKernel K q).w v) :
    PosSpectralWitness ((kernelToKraus K).apply (diagState q).mat) where
  U := 1
  unitary := isUnitary_one
  eigs := (ObservationalFidelity.pushKernel K q).w
  decomp := by
    rw [kernelToKraus_apply_diag, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one,
      diagState_mat]
  pos := hKq

theorem diagPushPosSpectralWitness_invSqrt_apply {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    (q : ObservationalFidelity.FinDist U) (K : ObservationalFidelity.FinKernel U V)
    (hKq : ∀ v, 0 < (ObservationalFidelity.pushKernel K q).w v) (v₁ v₂ : V) :
    (diagPushPosSpectralWitness q K hKq).invSqrt v₁ v₂ =
      if v₁ = v₂ then
        (((Real.sqrt ((ObservationalFidelity.pushKernel K q).w v₁))⁻¹ : ℝ) : ℂ)
      else 0 := by
  dsimp only [PosSpectralWitness.invSqrt, SpectralWitness.funcApply, diagPushPosSpectralWitness]
  rw [Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  by_cases hv : v₁ = v₂
  · subst hv; simp
  · simp [hv]

/-- **Bayesian Specialization of Petz Recovery (`petz_specializes_to_bayes`):**
On diagonal reference `diagState q` and classical channel `kernelToKraus K`, the Kraus Petz
transpose map reduces identically to classical Bayesian retrodiction `bayesRecover q K`. -/
theorem petz_specializes_to_bayes {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    (q : ObservationalFidelity.FinDist U) (K : ObservationalFidelity.FinKernel U V)
    (hq : ∀ u, 0 < q.w u)
    (hKq : ∀ v, 0 < (ObservationalFidelity.pushKernel K q).w v)
    (r : ObservationalFidelity.FinDist V) :
    (petzChannel (kernelToKraus K)
        (diagPosSpectralWitness q hq)
        (diagPushPosSpectralWitness q K hKq)).apply (diagState r).mat =
      (diagState (bayesRecover q K r)).mat := by
  let σw := diagPosSpectralWitness q hq
  let τw := diagPushPosSpectralWitness q K hKq
  have hpetz_K : ∀ u v u₁ v₁,
      (petzChannel (kernelToKraus K) σw τw).K (u, v) u₁ v₁ =
        if u₁ = u ∧ v₁ = v then
          ((Real.sqrt (q.w u) * Real.sqrt ((K u).w v) *
              (Real.sqrt ((ObservationalFidelity.pushKernel K q).w v))⁻¹ : ℝ) : ℂ)
        else 0 := by
    intro u v u₁ v₁
    change (σw.sqrt * ((kernelToKraus K).kraus (u, v))ᴴ * τw.invSqrt) u₁ v₁ = _
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single u]
      · dsimp only [σw, τw]
        rw [diagPosSpectralWitness_sqrt_apply, diagPushPosSpectralWitness_invSqrt_apply]
        simp only [Matrix.conjTranspose_apply, kernelToKraus, Matrix.of_apply, Complex.star_def]
        by_cases hu : u₁ = u <;> by_cases hv : v₁ = v
        · subst hu; subst hv
          simp [← Complex.ofReal_inv, ← Complex.ofReal_mul]
        · subst hu; simp [hv.symm]
        · simp [hu]
        · simp [hu]
      · intro u' _ hu'
        dsimp only [σw]
        rw [diagPosSpectralWitness_sqrt_apply]
        simp [Matrix.conjTranspose_apply, kernelToKraus, Matrix.of_apply, Ne.symm hu']
      · intro hmem; exact absurd (Finset.mem_univ u) hmem
    · intro v' _ hv'
      have hleft :
          (∑ x : U, σw.sqrt u₁ x * ((kernelToKraus K).kraus (u, v))ᴴ x v') = 0 := by
        refine Finset.sum_eq_zero fun u' _ => ?_
        have hct : ((kernelToKraus K).kraus (u, v))ᴴ u' v' = 0 := by
          simp [Matrix.conjTranspose_apply, kernelToKraus, Matrix.of_apply, Ne.symm hv']
        rw [hct, mul_zero]
      rw [hleft, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ v) hmem
  ext u₁ u₂
  simp only [KrausChannel.apply, Matrix.sum_apply, Fintype.sum_prod_type]
  by_cases hu : u₁ = u₂
  · subst hu
    rw [show (diagState (bayesRecover q K r)).mat u₁ u₁ = ((bayesRecover q K r).w u₁ : ℂ) by
      simp [diagState_mat]]
    calc
      ∑ u : U, ∑ v : V,
          ((petzChannel (kernelToKraus K) σw τw).kraus (u, v) * (diagState r).mat *
            ((petzChannel (kernelToKraus K) σw τw).kraus (u, v))ᴴ) u₁ u₁
          = ∑ v : V,
              ((r.w v * (q.w u₁ * (K u₁).w v /
                  (ObservationalFidelity.pushKernel K q).w v) : ℝ) : ℂ) := by
            rw [Finset.sum_eq_single u₁]
            · refine Finset.sum_congr rfl fun v _ => ?_
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              rw [Finset.sum_eq_single v]
              · rw [Finset.sum_eq_single v]
                · have h1 := hpetz_K u₁ v u₁ v
                  change (petzChannel (kernelToKraus K) σw τw).kraus (u₁, v) u₁ v = _ at h1
                  rw [h1]
                  simp only [diagState_mat, Matrix.diagonal_apply_eq, and_self, ↓reduceIte,
                    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_inj]
                  have hq_nn : 0 ≤ q.w u₁ := q.nonneg u₁
                  have hk_nn : 0 ≤ (K u₁).w v := (K u₁).nonneg v
                  have hkq_nn : 0 ≤ (ObservationalFidelity.pushKernel K q).w v :=
                    (ObservationalFidelity.pushKernel K q).nonneg v
                  have hsq1 : Real.sqrt (q.w u₁) * Real.sqrt (q.w u₁) = q.w u₁ :=
                    Real.mul_self_sqrt hq_nn
                  have hsq2 : Real.sqrt ((K u₁).w v) * Real.sqrt ((K u₁).w v) = (K u₁).w v :=
                    Real.mul_self_sqrt hk_nn
                  have hsq3 : (Real.sqrt ((ObservationalFidelity.pushKernel K q).w v))⁻¹ *
                      (Real.sqrt ((ObservationalFidelity.pushKernel K q).w v))⁻¹ =
                      ((ObservationalFidelity.pushKernel K q).w v)⁻¹ := by
                    rw [← mul_inv, Real.mul_self_sqrt hkq_nn]
                  calc
                    Real.sqrt (q.w u₁) * Real.sqrt ((K u₁).w v) *
                        (Real.sqrt ((ObservationalFidelity.pushKernel K q).w v))⁻¹ * r.w v *
                        (Real.sqrt (q.w u₁) * Real.sqrt ((K u₁).w v) *
                          (Real.sqrt ((ObservationalFidelity.pushKernel K q).w v))⁻¹)
                        = r.w v * ((Real.sqrt (q.w u₁) * Real.sqrt (q.w u₁)) *
                            (Real.sqrt ((K u₁).w v) * Real.sqrt ((K u₁).w v)) *
                            ((Real.sqrt ((ObservationalFidelity.pushKernel K q).w v))⁻¹ *
                              (Real.sqrt ((ObservationalFidelity.pushKernel K q).w v))⁻¹)) := by
                          ring
                    _ = r.w v * (q.w u₁ * (K u₁).w v /
                          (ObservationalFidelity.pushKernel K q).w v) := by
                          rw [hsq1, hsq2, hsq3, div_eq_mul_inv]
                · intro v' _ hv'
                  have h1 := hpetz_K u₁ v u₁ v'
                  change (petzChannel (kernelToKraus K) σw τw).kraus (u₁, v) u₁ v' = _ at h1
                  rw [h1]
                  simp [hv']
                · intro hmem; exact absurd (Finset.mem_univ v) hmem
              · intro v' _ hv'
                have h1 := hpetz_K u₁ v u₁ v'
                change (petzChannel (kernelToKraus K) σw τw).kraus (u₁, v) u₁ v' = _ at h1
                have hright :
                    star ((petzChannel (kernelToKraus K) σw τw).kraus (u₁, v) u₁ v') = 0 := by
                  rw [h1]; simp [hv']
                rw [hright, mul_zero]
              · intro hmem; exact absurd (Finset.mem_univ v) hmem
            · intro u _ hu₁
              refine Finset.sum_eq_zero fun v _ => ?_
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              refine Finset.sum_eq_zero fun v' _ => ?_
              have hleft :
                  (∑ x : V,
                    (petzChannel (kernelToKraus K) σw τw).kraus (u, v) u₁ x *
                      (diagState r).mat x v') = 0 := by
                refine Finset.sum_eq_zero fun x _ => ?_
                have h1 := hpetz_K u v u₁ x
                change (petzChannel (kernelToKraus K) σw τw).kraus (u, v) u₁ x = _ at h1
                rw [h1]
                simp [Ne.symm hu₁]
              rw [hleft, zero_mul]
            · intro hmem; exact absurd (Finset.mem_univ u₁) hmem
      _ = ((bayesRecover q K r).w u₁ : ℂ) := by
            simp only [bayesRecover, ObservationalFidelity.pushKernel, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [bayesKernel_apply_pos q K (hKq v) u₁]
            rfl
  · rw [show (diagState (bayesRecover q K r)).mat u₁ u₂ = 0 by
      simp [diagState_mat, Matrix.diagonal_apply_ne _ hu]]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_eq_zero fun v' _ => ?_
    by_cases hu' : u₁ = u
    · subst hu'
      have h1 := hpetz_K u₁ v u₂ v'
      change (petzChannel (kernelToKraus K) σw τw).kraus (u₁, v) u₂ v' = _ at h1
      have hright :
          star ((petzChannel (kernelToKraus K) σw τw).kraus (u₁, v) u₂ v') = 0 := by
        rw [h1]; simp [Ne.symm hu]
      rw [hright, mul_zero]
    · have hleft :
          (∑ x : V,
            (petzChannel (kernelToKraus K) σw τw).kraus (u, v) u₁ x *
              (diagState r).mat x v') = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have h1 := hpetz_K u v u₁ x
        change (petzChannel (kernelToKraus K) σw τw).kraus (u, v) u₁ x = _ at h1
        rw [h1]
        simp [hu']
      rw [hleft, zero_mul]

/-- Witness-independent form of `petz_specializes_to_bayes`: holds for any `PosSpectralWitness`
of `diagState q` and `(kernelToKraus K).apply (diagState q).mat` by uniqueness of `sqrt`/`invSqrt`. -/
theorem petz_specializes_to_bayes_any {U V : Type*} [Fintype U] [DecidableEq U]
    [Fintype V] [DecidableEq V]
    (q : ObservationalFidelity.FinDist U) (K : ObservationalFidelity.FinKernel U V)
    (hq : ∀ u, 0 < q.w u)
    (hKq : ∀ v, 0 < (ObservationalFidelity.pushKernel K q).w v)
    (σw : PosSpectralWitness (diagState q).mat)
    (τw : PosSpectralWitness ((kernelToKraus K).apply (diagState q).mat))
    (r : ObservationalFidelity.FinDist V) :
    (petzChannel (kernelToKraus K) σw τw).apply (diagState r).mat =
      (diagState (bayesRecover q K r)).mat := by
  have hsqrt : σw.sqrt = (diagPosSpectralWitness q hq).sqrt :=
    PosSpectralWitness.sqrt_eq_of_eq σw (diagPosSpectralWitness q hq)
  have hinv : τw.invSqrt = (diagPushPosSpectralWitness q K hKq).invSqrt :=
    PosSpectralWitness.invSqrt_eq_of_eq τw (diagPushPosSpectralWitness q K hKq)
  rw [petzChannel_apply, hsqrt, hinv, ← petzChannel_apply]
  exact petz_specializes_to_bayes q K hq hKq r

/-! ## Section 3: Diagonal Separability & CHSH ≤ 2 -/

/-- Every diagonal bipartite state `diagState p` is a finite convex mixture of product Dirac states. -/
theorem diagState_prod_isSeparable {m n : Type} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (p : ObservationalFidelity.FinDist (m × n)) :
    IsSeparable (diagState p) := by
  refine ⟨m × n, inferInstance, p,
    fun l => diagState (ObservationalFidelity.diracDist l.1),
    fun l => diagState (ObservationalFidelity.diracDist l.2), ?_⟩
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [diagState_mat, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  by_cases hij : (i, j) = (i', j')
  · obtain ⟨hii, hjj⟩ := Prod.mk.inj hij
    subst hii; subst hjj
    rw [Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp [ObservationalFidelity.diracDist, FiniteProb.diracDist]
      · intro b _ hbj
        simp [ObservationalFidelity.diracDist, FiniteProb.diracDist, Ne.symm hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · intro a _ hai
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ObservationalFidelity.diracDist, FiniteProb.diracDist, Ne.symm hai]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [Matrix.diagonal_apply_ne _ hij]
    symm
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hii' : i = i'
    · subst hii'
      have hjj' : j ≠ j' := fun h => hij (by rw [h])
      have hdiag0 : (Matrix.diagonal fun u =>
          ((ObservationalFidelity.diracDist b).w u : ℂ)) j j' = 0 :=
        Matrix.diagonal_apply_ne _ hjj'
      rw [hdiag0, mul_zero, mul_zero]
    · have hdiag0 : (Matrix.diagonal fun u =>
          ((ObservationalFidelity.diracDist a).w u : ℂ)) i i' = 0 :=
        Matrix.diagonal_apply_ne _ hii'
      rw [hdiag0, zero_mul, mul_zero]

/-- Diagonal bipartite qubit state reconstructed from `compBasisJointDist ρ`. -/
noncomputable def compBasisDiagState (ρ : DensityState (Fin 2 × Fin 2)) :
    DensityState (Fin 2 × Fin 2) :=
  diagState (ObservationalFidelity.pushforward
    (fun ab : Bool × Bool => (boolToFin2 ab.1, boolToFin2 ab.2)) (compBasisJointDist ρ))

/-- **Diagonal States Obey CHSH ≤ 2 (`diagonal_state_obeys_chsh_two`):**
Any diagonal bipartite qubit state `diagState p` (and `compBasisDiagState ρ`) is separable (`IsSeparable`)
and obeys `|Tr(ρ * chshOp A₀ A₁ B₀ B₁).re| ≤ 2`, contrasting directly with `bell_chsh_eq_two_sqrt_two`
(`2 * √2 > 2`, `¬ IsSeparable bellPhiPlus`). -/
theorem diagonal_state_obeys_chsh_two
    (p : ObservationalFidelity.FinDist (Fin 2 × Fin 2))
    (ρ : DensityState (Fin 2 × Fin 2)) :
    IsSeparable (diagState p) ∧
    (∀ (A₀ A₁ B₀ B₁ : Matrix (Fin 2) (Fin 2) ℂ),
      (IsHermitian A₀ ∧ A₀ * A₀ = 1) → (IsHermitian A₁ ∧ A₁ * A₁ = 1) →
      (IsHermitian B₀ ∧ B₀ * B₀ = 1) → (IsHermitian B₁ ∧ B₁ * B₁ = 1) →
      |((diagState p).mat * chshOp A₀ A₁ B₀ B₁).trace.re| ≤ 2) ∧
    |((diagState p).mat * bellChshOp).trace.re| ≤ 2 ∧
    IsSeparable (compBasisDiagState ρ) ∧
    |((compBasisDiagState ρ).mat * bellChshOp).trace.re| ≤ 2 ∧
    (bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
    (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
    ¬ IsSeparable bellPhiPlus := by
  have hp_sep : IsSeparable (diagState p) := diagState_prod_isSeparable p
  have hcomp_sep : IsSeparable (compBasisDiagState ρ) := diagState_prod_isSeparable _
  refine ⟨hp_sep,
    fun A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ => isSeparable_chsh_le_two hp_sep hA₀ hA₁ hB₀ hB₁,
    isSeparable_chsh_le_two hp_sep
      chshA₀_involution chshA₁_involution chshB₀_involution chshB₁_involution,
    hcomp_sep,
    isSeparable_chsh_le_two hcomp_sep
      chshA₀_involution chshA₁_involution chshB₀_involution chshB₁_involution,
    bell_chsh_eq_two_sqrt_two.1, bell_chsh_eq_two_sqrt_two.2, bell_not_separable⟩

/-! ## Section 4: Commutative Subalgebra Degeneration on `OpenComponent` -/

/-- **Commutative Subalgebra `OpenComponent` Degeneration (`commutative_subalgebra_induced_openComponent`):**
When `n_α = 1` (`I α = Unit`):
1. `A = Z(A) ≤ A'` and `A` is commutative (`unitLocal_*`);
2. `(condExpChannel _ J).apply ρ.mat` collapses to the central sector mixture weighted by `edgeLaw ρ`;
3. Every `A`-local Kraus channel `Φ : DistA` already belongs to `A'` (`DistA'`), so commutative
   observation/dynamics preserves all `A`-expectations, `edgeLaw`, `C_A.drawInt`, `C_A.drawExt`,
   and `C_A.favours`;
4. `composedSubalgebraComponent` adds `C_A.drawExt` and `C_{A'}.drawExt` along `Ext := Λ`;
5. When `m_α = 1` (`J α = Unit`) as well, `A = A'`, `condExpChannel` collapses to `Matrix.diagonal`
   of `edgeLaw`, and `C_A.drawInt s x = C_A.drawExt s x.1`. -/
theorem commutative_subalgebra_induced_openComponent {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (J : Λ → Type) [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
    (κA κA' : Type) [Fintype κA] [DecidableEq κA] [Fintype κA'] [DecidableEq κA']
    (scale : ℕ)
    {HA : Matrix (SectorIdx (fun _ => Unit) J) (SectorIdx (fun _ => Unit) J) ℂ}
    (hHA : HA ∈ localSubalgebra (fun _ => Unit) J)
    (HA' : Matrix (SectorIdx (fun _ => Unit) J) (SectorIdx (fun _ => Unit) J) ℂ)
    (warnA warnA' : ℕ) (threshA threshA' : ℝ) :
    localSubalgebra (fun _ => Unit) J ≤ commutantSubalgebra (fun _ => Unit) J ∧
    centerAlgebra (fun _ => Unit) J = localSubalgebra (fun _ => Unit) J ∧
    (∀ A B, A ∈ localSubalgebra (fun _ => Unit) J → B ∈ localSubalgebra (fun _ => Unit) J →
      A * B = B * A) ∧
    (∀ ρ : DensityState (SectorIdx (fun _ => Unit) J),
      (condExpChannel (fun _ => Unit) J).apply ρ.mat =
        centerOp (fun _ => Unit) J (fun α =>
          (((edgeLaw (fun _ => Unit) J ρ).w α / (Fintype.card (J α) : ℝ) : ℝ) : ℂ))) ∧
    (∀ (Φ : DistA (fun _ => Unit) J κA),
      (∀ k, Φ.val.kraus k ∈ commutantSubalgebra (fun _ => Unit) J) ∧
      (∀ A ∈ localSubalgebra (fun _ => Unit) J, ∀ X, (A * Φ.val.apply X).trace = (A * X).trace) ∧
      (∀ ρ, edgeLaw (fun _ => Unit) J (Φ.val.applyDensity ρ) = edgeLaw (fun _ => Unit) J ρ) ∧
      (∀ s, (inducedLocalComponent (fun _ => Unit) J κA scale HA warnA threshA).drawInt
          (Φ.val.applyDensity s.1, 0) =
        (inducedLocalComponent (fun _ => Unit) J κA scale HA warnA threshA).drawInt s) ∧
      (∀ s, (inducedLocalComponent (fun _ => Unit) J κA scale HA warnA threshA).drawExt
          (Φ.val.applyDensity s.1, 0) =
        (inducedLocalComponent (fun _ => Unit) J κA scale HA warnA threshA).drawExt s) ∧
      (∀ s, (inducedLocalComponent (fun _ => Unit) J κA scale HA warnA threshA).favours
          (Φ.val.applyDensity s.1, 0) ↔
        (inducedLocalComponent (fun _ => Unit) J κA scale HA warnA threshA).favours s)) ∧
    (∀ s₁ s₂ α,
      (composedSubalgebraComponent (fun _ => Unit) J κA κA' scale HA HA' warnA warnA' threshA threshA').drawExt
        (s₁, s₂) α =
        (inducedLocalComponent (fun _ => Unit) J κA scale HA warnA threshA).drawExt s₁ α +
        (inducedCommutantComponent (fun _ => Unit) J κA' scale HA' warnA' threshA').drawExt s₂ α) ∧
    (localSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) =
        commutantSubalgebra (fun _ : Λ => Unit) (fun _ : Λ => Unit) ∧
      (∀ ρ : DensityState (SectorIdx (fun _ : Λ => Unit) (fun _ : Λ => Unit)),
        (condExpChannel (fun _ : Λ => Unit) (fun _ : Λ => Unit)).apply ρ.mat =
          Matrix.diagonal (fun p =>
            ((edgeLaw (fun _ : Λ => Unit) (fun _ : Λ => Unit) ρ).w p.1 : ℂ))) ∧
      (∀ s x,
        (inducedLocalComponent (fun _ : Λ => Unit) (fun _ : Λ => Unit) κA scale 0 warnA threshA).drawInt s x =
          (inducedLocalComponent (fun _ : Λ => Unit) (fun _ : Λ => Unit) κA scale 0 warnA threshA).drawExt s x.1)) := by
  refine ⟨unitLocal_le_commutant J, unitLocal_center_eq_local J,
    fun A B hA hB => unitLocal_commutative J hA hB,
    fun ρ => unitLocal_condExp_eq_center J ρ, ?_, ?_, ?_⟩
  · intro Φ
    let Φ' : DistA' (fun _ => Unit) J κA :=
      ⟨Φ.val, fun k => unitLocal_le_commutant J (Φ.property k)⟩
    have hpres := commutantChannel_preserves_local (fun _ => Unit) J Φ'
    refine ⟨Φ'.property, hpres.2.1, hpres.2.2.2, ?_, ?_, ?_⟩
    · intro s
      ext x
      change obsA (fun _ => Unit) J scale (Φ'.val.applyDensity s.1) x =
        obsA (fun _ => Unit) J scale s.1 x
      simp only [obsA, KrausChannel.applyDensity]
      rw [hpres.2.2.1 s.1.mat]
    · intro s
      ext α
      change Nat.floor ((scale : ℝ) * (edgeLaw (fun _ => Unit) J (Φ'.val.applyDensity s.1)).w α) =
        Nat.floor ((scale : ℝ) * (edgeLaw (fun _ => Unit) J s.1).w α)
      rw [hpres.2.2.2 s.1]
    · intro s
      change threshA ≤ (HA * Φ'.val.apply s.1.mat).trace.re ↔ threshA ≤ (HA * s.1.mat).trace.re
      rw [hpres.2.1 HA hHA s.1.mat]
  · intro s₁ s₂ α
    rfl
  · refine ⟨?_, fun ρ => (unitUnit_full_classical ρ).2, fun s x => ?_⟩
    · apply le_antisymm (unitLocal_le_commutant (fun _ : Λ => Unit))
      intro M hM
      refine ⟨hM.1, ?_, ?_⟩
      · intro α i i' j j' hjj; exact absurd (Subsingleton.elim j j') hjj
      · intro α i i' j j'; rw [Subsingleton.elim j j']
    · change obsA (fun _ : Λ => Unit) (fun _ : Λ => Unit) scale s.1 x =
        Nat.floor ((scale : ℝ) * (edgeLaw (fun _ : Λ => Unit) (fun _ : Λ => Unit) s.1).w x.1)
      dsimp only [obsA]
      rw [(unitUnit_full_classical s.1).2]
      have hunit : x.2.1 = () ∧ x.2.2 = () := ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      rw [hunit.1, hunit.2, Matrix.diagonal_apply_eq, Complex.norm_real,
        Real.norm_of_nonneg ((edgeLaw (fun _ : Λ => Unit) (fun _ : Λ => Unit) s.1).nonneg x.1)]

/-! ## Section 5: Unified Three-Layer Operator Synthesis -/

/-- **Unified Three-Layer Operator Synthesis (`three_layer_operator_synthesis`):**
Joins all three layers of the Theory of Becoming formal map in a single verified theorem:
- **Layer 1 (`Becoming`):** `OpenComposition.OpenComponent` (via `composedSubalgebraComponent`),
  `OplaxHistory.C2CoupledAlignmentWitness.c2_coupled_fiber_split`, and `PacedStock.slack_certifies_fine_kernel`.
- **Layer 2 (`ObservationalFidelity`):** `tvDist`, `per_query_not_implies_joint_marginal`,
  `zero_tv_does_not_prevent_fiber_viability_split`, and `viability_risk_transfer_bound`.
- **Layer 3 (`QuantumOperatorLayer` & R4 Bridges):**
  1. Intrinsic non-commuting incompatibility (`pauli_xz_no_joint_povm`) and exact Lüders non-disturbance
     (`luders_nondisturb_iff_commute`),
  2. Endogenous Type I center/edge-mode algebra (`typeI_center_eq_span_centralProj`) and commutant
     blindness (`commutant_drain_blind_to_local`),
  3. Universal three-layer blindness separation (`three_layer_blindness_separation`),
  4. Quantitative Petz recovery: Barnum–Knill (`barnum_knill_petz_bound`), `χ²₁` Schur-complement DPI
     (`chi2_data_processing`) & trace-norm bound (`traceNorm_sq_le_chi2`), and classical Bayes–Petz
     KL + Pinsker (`classical_bayes_petz_recovery_bound`),
  5. Exact commutative degeneration bridges (`diagState_traceDist_eq_tvDist`, `petz_specializes_to_bayes`). -/
theorem three_layer_operator_synthesis :
    -- Layer 1: Deterministic OplaxHistory split & PacedStock block-cadence certificate
    (Becoming.OplaxHistory.FiberViabilitySplit
        Becoming.OplaxHistory.C2CoupledAlignmentWitness.c2ProjMicro
        (Becoming.Viability.Kernel Becoming.OplaxHistory.C2CoupledAlignmentWitness.proc
          Becoming.OplaxHistory.C2CoupledAlignmentWitness.guardS) ∧
      (∀ {S A B C : Type} (F : Becoming.Frame S A C) (expand : B → List A)
        (stock : S → ℕ) (thr stepDrop L : ℕ) {s : S},
        Becoming.PacedStock.CoveredByBlocks F expand s →
        (∀ {u : S} {a : A} {w : S}, Becoming.Reach F.P s u → F.P.step u a w → stock u ≤ stock w + stepDrop) →
        (∀ blk, (expand blk).length ≤ L) →
        Becoming.Viability.Kernel (F.blocks expand).P (fun v => thr + stepDrop * (L - 1) ≤ stock v) s →
        Becoming.Viability.Kernel F.P (fun v => thr ≤ stock v) s)) ∧
    -- Layer 2: ObservationalFidelity multi-query separation, zero-TV split, & risk-transfer bound
    ((∃ ν₁ : ObservationalFidelity.FinDist (Bool × Bool),
        ObservationalFidelity.diagSupport ν₁ ∧
        ObservationalFidelity.tvDist (ObservationalFidelity.pushforward Prod.fst ν₁)
          ObservationalFidelity.fourFifthsBool = 0) ∧
      (∀ ν : ObservationalFidelity.FinDist (Bool × Bool),
        ObservationalFidelity.diagSupport ν →
        (3 / 5 : ℝ) ≤
          ObservationalFidelity.tvDist (ObservationalFidelity.pushforward Prod.fst ν)
            ObservationalFidelity.fourFifthsBool +
          ObservationalFidelity.tvDist (ObservationalFidelity.pushforward Prod.snd ν)
            ObservationalFidelity.oneFifthBool) ∧
      Becoming.OplaxHistory.FiberViabilitySplit
        ObservationalFidelity.c2FinProj ObservationalFidelity.c2FinViable ∧
      (∀ {U O : Type} [Fintype U] [Fintype O]
        (f : U → O) (K : ObservationalFidelity.FinKernel U U) (L : ObservationalFidelity.FinKernel O O)
        (h : U → ℝ) (b : O → ℝ) {γ : ℝ},
        (∀ u, |h u - b (f u)| ≤ γ) → (∀ o, 0 ≤ b o ∧ b o ≤ 1) →
        ∀ (n : ℕ) (p0 : ObservationalFidelity.FinDist U) (lam0 : ObservationalFidelity.FinDist O),
          |∑ u, (ObservationalFidelity.iterKernel K n p0).w u * h u -
              ∑ o, (ObservationalFidelity.iterKernel L n lam0).w o * b o| ≤
            γ + ObservationalFidelity.tvDist
              (ObservationalFidelity.pushforward f (ObservationalFidelity.iterKernel K n p0))
              (ObservationalFidelity.iterKernel L n lam0))) ∧
    -- Layer 3 Cap 1: Intrinsic Pauli (X, Z) joint-POVM impossibility & Lüders non-disturbance iff
    ((¬ ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ ab, IsPosSemidef (G ab)) ∧
        G (true, true) + G (true, false) = projZ0 ∧
        G (false, true) + G (false, false) = projZ1 ∧
        G (true, true) + G (false, true) = projXPlus ∧
        G (true, false) + G (false, false) = projXMinus) ∧
      (∀ {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] [DecidableEq κ]
        (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
        (B : Matrix n n ℂ) (_ : IsHermitian B),
        (∀ ρ : DensityState n, (B * (ludersChannel P hP).apply ρ.mat).trace = (B * ρ.mat).trace) ↔
          (∀ k, P k * B = B * P k))) ∧
    -- Layer 3 Cap 2: Endogenous Type I center & commutant-drain blindness on OpenComponent
    ((∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ]
        (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
        [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)],
        (localSubalgebra I J ⊓ StarSubalgebra.centralizer ℂ
          (localSubalgebra I J : Set (Matrix (SectorIdx I J) (SectorIdx I J) ℂ))) =
          centerAlgebra I J) ∧
      (∀ {Λ : Type} [Fintype Λ] [DecidableEq Λ]
        (I J : Λ → Type) [∀ α, Fintype (I α)] [∀ α, DecidableEq (I α)] [∀ α, Nonempty (I α)]
        [∀ α, Fintype (J α)] [∀ α, DecidableEq (J α)] [∀ α, Nonempty (J α)]
        (κA : Type) [Fintype κA] [DecidableEq κA]
        (scale : ℕ) {HA : Matrix (SectorIdx I J) (SectorIdx I J) ℂ},
        HA ∈ localSubalgebra I J → ∀ (warnA : ℕ) (threshA : ℝ) (α₀ : Λ) {j₀ j₁ : J α₀},
        j₀ ≠ j₁ →
        ∃ (B : Matrix (SectorIdx I J) (SectorIdx I J) ℂ)
          (ρ : DensityState (SectorIdx I J))
          (Ψ : DistA' I J ((α : Λ) × J α)),
          IsHermitian B ∧ B ∈ commutantSubalgebra I J ∧ B ∉ centerAlgebra I J ∧
          (inducedLocalComponent I J κA scale HA warnA threshA).drawInt (Ψ.val.applyDensity ρ, 0) =
            (inducedLocalComponent I J κA scale HA warnA threshA).drawInt (ρ, 0) ∧
          (B * ρ.mat).trace.re = 1 ∧ (B * Ψ.val.apply ρ.mat).trace.re = 0)) ∧
    -- Layer 3 Cap 3: Universal three-layer blindness & CHSH separation
    ((bellPhiPlus.mat * bellChshOp).trace.re = 2 * Real.sqrt 2 ∧
      (2 : ℝ) < (bellPhiPlus.mat * bellChshOp).trace.re ∧
      ¬ IsSeparable bellPhiPlus ∧
      traceDist bellPhiPlus bellPhiMinus = 1) ∧
    -- Layer 3 Cap 4 & R4 Commutative Bridges: Barnum-Knill, χ²₁ DPI & bound, Bayes-Petz KL+Pinsker, TV=traceDist, Petz=Bayes
    ((∀ {ι ι' m n : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
        [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
        (Φ : KrausChannel ι m n) (R : KrausChannel ι' n m)
        (σ : DensityState m) (σw : PosSpectralWitness σ.mat)
        (τw : PosSpectralWitness (Φ.apply σ.mat)),
        (entanglementFidelity σ.mat (R.comp Φ)) ^ 2 ≤
          entanglementFidelity σ.mat ((petzChannel Φ σw τw).comp Φ)) ∧
      (∀ {ι m n : Type} [Fintype ι] [Fintype m] [DecidableEq m]
        [Fintype n] [DecidableEq n]
        (Φ : KrausChannel ι m n) (ρ σ : DensityState m)
        (hσ : IsPosDef σ.mat) (hΦσ : IsPosDef (Φ.apply σ.mat)),
        chi2Divergence (Φ.applyDensity ρ) (Φ.applyDensity σ) hΦσ ≤
          chi2Divergence ρ σ hσ) ∧
      (∀ {n : Type} [Fintype n] [DecidableEq n]
        (ρ σ : DensityState n) (hσ : IsPosDef σ.mat)
        (_ : SpectralWitness (ρ.mat - σ.mat)),
        (traceNormSplit (ρ.mat - σ.mat)) ^ 2 ≤ chi2Divergence ρ σ hσ) ∧
      (∀ {X Y : Type} [Fintype X] [Fintype Y]
        (p q : ObservationalFidelity.FinDist X) (K : ObservationalFidelity.FinKernel X Y),
        (∀ x, 0 < q.w x) → (∀ y, 0 < (ObservationalFidelity.pushKernel K q).w y) →
        2 * (ObservationalFidelity.tvDist p (bayesRecover q K (ObservationalFidelity.pushKernel K p))) ^ 2 ≤
          klDiv p (bayesRecover q K (ObservationalFidelity.pushKernel K p)) ∧
        klDiv p (bayesRecover q K (ObservationalFidelity.pushKernel K p)) ≤
          klDiv p q - klDiv (ObservationalFidelity.pushKernel K p) (ObservationalFidelity.pushKernel K q)) ∧
      (∀ {U : Type} [Fintype U] [DecidableEq U]
        (p q : ObservationalFidelity.FinDist U),
        traceDist (diagState p) (diagState q) = ObservationalFidelity.tvDist p q) ∧
      (∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
        (q : ObservationalFidelity.FinDist U) (K : ObservationalFidelity.FinKernel U V)
        (hq : ∀ u, 0 < q.w u) (hKq : ∀ v, 0 < (ObservationalFidelity.pushKernel K q).w v)
        (r : ObservationalFidelity.FinDist V),
        (petzChannel (kernelToKraus K)
            (diagPosSpectralWitness q hq)
            (diagPushPosSpectralWitness q K hKq)).apply (diagState r).mat =
          (diagState (bayesRecover q K r)).mat)) := by
  have h3 := three_layer_blindness_separation
  refine ⟨⟨h3.1, fun {_ _ _ _} F expand stock thr stepDrop L {_} cov drop lenB bk =>
      Becoming.PacedStock.slack_certifies_fine_kernel F expand stock thr stepDrop L cov drop lenB bk⟩,
    ⟨ObservationalFidelity.per_query_not_implies_joint_marginal.1,
      ObservationalFidelity.per_query_not_implies_joint_marginal.2.2,
      ObservationalFidelity.zero_tv_does_not_prevent_fiber_viability_split.2.2.2.1,
      fun {_ _} _ _ f K L h b {_} hγ hb n p0 lam0 =>
        ObservationalFidelity.viability_risk_transfer_bound f K L h b hγ hb n p0 lam0⟩,
    ⟨pauli_xz_no_joint_povm,
      fun {_ _} _ _ _ _ P hP B hB => luders_nondisturb_iff_commute P hP B hB⟩,
    ⟨fun {_} _ _ I J _ _ _ _ _ _ => typeI_center_eq_span_centralProj I J, ?_⟩,
    ⟨bell_chsh_eq_two_sqrt_two.1, bell_chsh_eq_two_sqrt_two.2, bell_not_separable, bell_traceDist_eq_one⟩,
    ⟨fun {_ _ _ _} _ _ _ _ _ _ _ _ Φ R σ σw τw => barnum_knill_petz_bound Φ R σ σw τw,
      fun {_ _ _} _ _ _ _ _ Φ ρ σ hσ hΦσ => chi2_data_processing Φ ρ σ hσ hΦσ,
      fun {_} _ _ ρ σ hσ wΔ => traceNorm_sq_le_chi2 ρ σ hσ wΔ,
      fun {_ _} _ _ p q K hq hKq => classical_bayes_petz_recovery_bound p q K hq hKq,
      fun {_} _ _ p q => diagState_traceDist_eq_tvDist p q,
      fun {_ _} _ _ _ _ q K hq hKq r => petz_specializes_to_bayes q K hq hKq r⟩⟩
  intro Λ _ _ I J _ _ _ _ _ _ κA _ _ scale HA hHA warnA threshA α₀ j₀ j₁ hne
  obtain ⟨B, ρ, Ψ, hBherm, hBmem, hBnot, _, hdraw, _, _, h1, h0⟩ :=
    commutant_drain_blind_to_local I J κA scale hHA warnA threshA α₀ hne
  exact ⟨B, ρ, Ψ, hBherm, hBmem, hBnot, hdraw, h1, h0⟩

end QuantumOperatorLayer
