import RealDynamics.ContinuousLyapunovLaSalle
import RealDynamics.OperationalDichotomy
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

/-!
# Continuous Softmax Attention Dynamics (`RealDynamics.ContinuousSoftmaxAttention`)

Formalizes continuous real softmax geometry, sphere interacting-particle dynamics,
collapse/pass-through/causal-anchor regimes, and temperature sharpness walls:

1. **Softmax Calculus & Variational Free-Energy Optimality:**
   - `attnFlow_softmax` (`pos`, `sum_one`, shift invariance, zero-logit limit).
   - `attnFlow_softmax_hasFDerivAt`: exact Fréchet derivative `p_j (δ_{jk} - p_k)`.
   - `attnFlow_klDiv_nonneg` & `attnFlow_softmax_minimizes_free_energy`: Gibbs variational
     free-energy optimality via nonnegativity of relative entropy.
2. **Geshkovski Sphere Interacting-Particle Self-Attention Flow:**
   - `attnFlow_sphere_norm_invariant`: `‖x_i t‖²` is constant along any trajectory whose
     velocity is orthogonal to `x_i t` (e.g., tangent-projected sphere flows).
   - `attnFlow_geshkovski_energy_deriv_nonneg` (plus exact general chain rule and
     global-normalization twin): for interaction energy
     `E_β(X) = (1/(2β)) ∑_i log ∑_j exp(β ⟪x_i, x_j⟫)`, the symmetrized sphere gradient
     flow satisfies `d/dt E_β(X) = ∑_i ‖P_{T_{x_i}}(v_i)‖² ≥ 0` (and row-normalized
     self-attention matches this whenever `A` is symmetric, e.g. `2` particles; for
     general `N ≥ 3` row-normalized self-attention carries an explicit `(A - Aᵀ)` asymmetry).
   - `attnFlow_sphere_lasalle_critical_set`: invokes
     `RealDynamics.ContinuousLyapunovLaSalle.lasalle_omega_limit_invariant_const_level`
     with `V = -E_β` on the compact sphere product `attnFlow_sphereProduct ι H`, showing the
     `ω`-limit set is nonempty, compact, forward-invariant, and constant-energy (and critical
     under the sphere gradient flow).
3. **Collapse, Residual Pass-Through Anti-Collapse, & Causal Attention-Sink Anchor:**
   - `attnFlow_softmax_dobrushin_contraction`: Dobrushin ergodicity contraction
     `diam(A X) ≤ (1 - exp(-Δ)) * diam(X)` under bounded logit spread `Δ`.
   - `attnFlow_pure_softmax_rank_collapse`: exponential decay `≤ (1 - η)^L * diam(X)` and
     depth-`L` consensus collapse below any `ε > 0`.
   - `attnFlow_residual_passthrough_preserves_spread`: depth-uniform `(1 - 2Λ)` token-spread
     floor via `PassThrough.prod_one_sub_ge_one_sub_sum` and inter-sequence bi-Lipschitz floor
     via `PassThrough.residualVecStack_uniform_floor`.
   - `attnFlow_causal_first_token_anchor`: lower-triangular causal softmax forces row `0` to
     attend 100% to token `0`, fixing token `0` identically across pure and residual stacks.
4. **Sharpness Walls:**
   - `attnFlow_saturation_gradient_suffocation_wall`: as `β → +∞` with strict top logit gap
     `δ > 0`, top softmax weight concentrates to `1` and Jacobian entries `p_j (δ_{jk} - p_k) → 0`
     at rate `O(exp(-β δ))`.
   - `attnFlow_uniform_collapse_wall`: at `β = 0`, softmax collapses every token to the uniform
     empirical mean `(N : ℝ)⁻¹ • ∑_j X_j` in `1` step (`attnFlow_tokenSpread = 0`).

What is not proved here (Rule 2): empirical identification of inverse temperatures `β`, logit
gaps `δ`, or Lipschitz mixing weights on trained transformers; global convergence to single
point clusters beyond the LaSalle critical set; and stochastic/discrete-step SGD training dynamics.
-/

namespace RealDynamics.ContinuousSoftmaxAttention

open scoped BigOperators RealInnerProductSpace Topology
open Filter RealDynamics.ContinuousLyapunovLaSalle PassThrough

/-! ## Part 1: Softmax, Exact Fréchet Derivative, & Gibbs Variational Optimality -/

/-- Continuous real softmax weight `exp(z_j) / ∑_k exp(z_k)`. -/
noncomputable def attnFlow_softmax {ι : Type*} [Fintype ι] (z : ι → ℝ) (j : ι) : ℝ :=
  Real.exp (z j) / ∑ k : ι, Real.exp (z k)

theorem attnFlow_softmax_sum_exp_pos {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    0 < ∑ k : ι, Real.exp (z k) :=
  Finset.sum_pos (fun k _ => Real.exp_pos (z k)) Finset.univ_nonempty

theorem attnFlow_softmax_pos {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (j : ι) :
    0 < attnFlow_softmax z j :=
  div_pos (Real.exp_pos (z j)) (attnFlow_softmax_sum_exp_pos z)

theorem attnFlow_softmax_nonneg {ι : Type*} [Fintype ι] (z : ι → ℝ) (j : ι) :
    0 ≤ attnFlow_softmax z j :=
  div_nonneg (Real.exp_pos (z j)).le
    (Finset.sum_nonneg fun k _ => (Real.exp_pos (z k)).le)

theorem attnFlow_softmax_sum_one {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    ∑ j : ι, attnFlow_softmax z j = 1 := by
  unfold attnFlow_softmax
  rw [← Finset.sum_div]
  exact div_self (attnFlow_softmax_sum_exp_pos z).ne'

theorem attnFlow_softmax_le_one {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) (j : ι) :
    attnFlow_softmax z j ≤ 1 := by
  have hsingle : attnFlow_softmax z j ≤ ∑ k : ι, attnFlow_softmax z k :=
    Finset.single_le_sum (fun k _ => attnFlow_softmax_nonneg z k) (Finset.mem_univ j)
  rwa [attnFlow_softmax_sum_one z] at hsingle

theorem attnFlow_softmax_shift_invariant {ι : Type*} [Fintype ι]
    (z : ι → ℝ) (c : ℝ) (j : ι) :
    attnFlow_softmax (fun k => z k + c) j = attnFlow_softmax z j := by
  unfold attnFlow_softmax
  have hterm : ∀ k : ι, Real.exp (z k + c) = Real.exp (z k) * Real.exp c :=
    fun k => Real.exp_add (z k) c
  simp_rw [hterm, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_pos c).ne'

theorem attnFlow_softmax_zero {ι : Type*} [Fintype ι] [Nonempty ι] (j : ι) :
    attnFlow_softmax (fun _ : ι => (0 : ℝ)) j = (Fintype.card ι : ℝ)⁻¹ := by
  unfold attnFlow_softmax
  simp [Real.exp_zero, one_div]

/-- Coordinate Fréchet derivative of `z ↦ attnFlow_softmax z j`:
`h ↦ p_j * (h_j - ∑_k p_k * h_k)`. -/
noncomputable def attnFlow_softmaxCoordFDeriv {ι : Type*} [Fintype ι]
    (z : ι → ℝ) (j : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  attnFlow_softmax z j •
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j -
      ∑ k : ι, attnFlow_softmax z k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k)

/-- Full Fréchet derivative of `z ↦ attnFlow_softmax z` as a continuous linear map
`(ι → ℝ) →L[ℝ] (ι → ℝ)`. -/
noncomputable def attnFlow_softmaxFDeriv {ι : Type*} [Fintype ι]
    (z : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi fun j => attnFlow_softmaxCoordFDeriv z j

theorem attnFlow_softmaxCoordFDeriv_apply {ι : Type*} [Fintype ι]
    (z h : ι → ℝ) (j : ι) :
    attnFlow_softmaxCoordFDeriv z j h =
      attnFlow_softmax z j * (h j - ∑ k : ι, attnFlow_softmax z k * h k) := by
  simp [attnFlow_softmaxCoordFDeriv, smul_eq_mul]

/-- Jacobian matrix-vector action in Kronecker-delta form:
`(D softmax(z) h)_j = ∑_k p_j * (δ_{jk} - p_k) * h_k`. -/
theorem attnFlow_softmaxFDeriv_apply_delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z h : ι → ℝ) (j : ι) :
    attnFlow_softmaxFDeriv z h j =
      ∑ k : ι, attnFlow_softmax z j *
        ((if j = k then (1 : ℝ) else 0) - attnFlow_softmax z k) * h k := by
  change attnFlow_softmaxCoordFDeriv z j h = _
  rw [attnFlow_softmaxCoordFDeriv_apply]
  have hsum :
      ∑ k : ι, attnFlow_softmax z j *
          ((if j = k then (1 : ℝ) else 0) - attnFlow_softmax z k) * h k =
        ∑ k : ι, ((if k = j then attnFlow_softmax z j * h j else 0) -
          attnFlow_softmax z j * (attnFlow_softmax z k * h k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hkj : k = j
    · subst hkj; simp; ring
    · simp [hkj, Ne.symm hkj]; ring
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j (fun _ => attnFlow_softmax z j * h j),
    if_pos (Finset.mem_univ j), ← Finset.mul_sum]
  ring

/-- Exact Fréchet derivative of each softmax coordinate `z ↦ attnFlow_softmax z j`. -/
theorem attnFlow_softmaxCoord_hasFDerivAt {ι : Type*} [Fintype ι] [Nonempty ι]
    (z : ι → ℝ) (j : ι) :
    HasFDerivAt (fun w : ι → ℝ => attnFlow_softmax w j)
      (attnFlow_softmaxCoordFDeriv z j) z := by
  let S : (ι → ℝ) → ℝ := fun w => ∑ k : ι, Real.exp (w k)
  let S' : (ι → ℝ) →L[ℝ] ℝ :=
    ∑ k : ι, Real.exp (z k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k
  have hExp : ∀ k : ι,
      HasFDerivAt (fun w : ι → ℝ => Real.exp (w k))
        (Real.exp (z k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k) z := by
    intro k
    have hp : HasFDerivAt (fun w : ι → ℝ => w k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k) z :=
      hasFDerivAt_apply k z
    simpa [smul_eq_mul] using (Real.hasDerivAt_exp (z k)).comp_hasFDerivAt z hp
  have hS : HasFDerivAt S S' z :=
    HasFDerivAt.fun_sum fun k _ => hExp k
  have hSpos : 0 < S z := attnFlow_softmax_sum_exp_pos z
  have hInv : HasFDerivAt (fun w : ι → ℝ => (S w)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(S z ^ 2)⁻¹)).comp S') z :=
    (hasFDerivAt_inv hSpos.ne').comp z hS
  have hQuot : HasFDerivAt (fun w : ι → ℝ => Real.exp (w j) * (S w)⁻¹)
      (Real.exp (z j) • ((ContinuousLinearMap.toSpanSingleton ℝ (-(S z ^ 2)⁻¹)).comp S') +
        (S z)⁻¹ • (Real.exp (z j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j)) z :=
    (hExp j).fun_mul hInv
  convert hQuot using 1
  ext h
  have hS_ne : S z ≠ 0 := hSpos.ne'
  simp only [attnFlow_softmaxCoordFDeriv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, S']
  have hsum :
      ∑ k : ι, Real.exp (z k) / S z * h k =
        (∑ k : ι, Real.exp (z k) * h k) / S z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  change attnFlow_softmax z j * (h j - ∑ k : ι, attnFlow_softmax z k * h k) =
    Real.exp (z j) * ((∑ k : ι, Real.exp (z k) * h k) * -(S z ^ 2)⁻¹) +
      (S z)⁻¹ * (Real.exp (z j) * h j)
  unfold attnFlow_softmax
  change Real.exp (z j) / S z * (h j - ∑ k : ι, Real.exp (z k) / S z * h k) = _
  rw [hsum]
  field_simp [hS_ne]
  ring

/-- **Exact Fréchet Derivative of Softmax (`attnFlow_softmax_hasFDerivAt`):**
The full vector softmax map `w ↦ attnFlow_softmax w` has Fréchet derivative
`(D softmax(z) h)_j = p_j * (h_j - ∑_k p_k * h_k) = ∑_k p_j * (δ_{jk} - p_k) * h_k`. -/
theorem attnFlow_softmax_hasFDerivAt {ι : Type*} [Fintype ι] [Nonempty ι] (z : ι → ℝ) :
    HasFDerivAt (fun w : ι → ℝ => attnFlow_softmax w) (attnFlow_softmaxFDeriv z) z :=
  hasFDerivAt_pi.mpr fun j => attnFlow_softmaxCoord_hasFDerivAt z j

/-- Relative entropy (KL divergence) `∑_j q_j * log(q_j / p_j)` on finite support `ι`. -/
noncomputable def attnFlow_klDiv {ι : Type*} [Fintype ι] (q p : ι → ℝ) : ℝ :=
  ∑ j : ι, q j * Real.log (q j / p j)

/-- **Gibbs Inequality (`attnFlow_klDiv_nonneg`):**
For any probability weights `q, p` with `p > 0`, `0 ≤ attnFlow_klDiv q p`. -/
theorem attnFlow_klDiv_nonneg {ι : Type*} [Fintype ι] (q p : ι → ℝ)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hp0 : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1) :
    0 ≤ attnFlow_klDiv q p := by
  have hterm : ∀ j : ι, q j - p j ≤ q j * Real.log (q j / p j) := by
    intro j
    rcases eq_or_lt_of_le (hq0 j) with hj0 | hjpos
    · rw [← hj0, zero_mul, zero_sub]
      linarith [hp0 j]
    · have hlog : Real.log (p j / q j) ≤ p j / q j - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hp0 j) hjpos)
      have hmul : q j * Real.log (p j / q j) ≤ q j * (p j / q j - 1) :=
        mul_le_mul_of_nonneg_left hlog hjpos.le
      have hdiv : q j * (p j / q j - 1) = p j - q j := by
        field_simp [hjpos.ne']
      have hinv : Real.log (q j / p j) = -Real.log (p j / q j) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv]
      linarith
  have hsum : ∑ j : ι, (q j - p j) ≤ ∑ j : ι, q j * Real.log (q j / p j) :=
    Finset.sum_le_sum fun j _ => hterm j
  rw [Finset.sum_sub_distrib, hq1, hp1, sub_self] at hsum
  exact hsum

/-- KL divergence vanishes iff `q = p`. -/
theorem attnFlow_klDiv_eq_zero_iff {ι : Type*} [Fintype ι] (q p : ι → ℝ)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)
    (hp0 : ∀ j, 0 < p j) (hp1 : ∑ j, p j = 1) :
    attnFlow_klDiv q p = 0 ↔ q = p := by
  constructor
  · intro hkl
    have hdiff_nn : ∀ j : ι, 0 ≤ q j * Real.log (q j / p j) - (q j - p j) := by
      intro j
      rcases eq_or_lt_of_le (hq0 j) with hj0 | hjpos
      · rw [← hj0, zero_mul, zero_sub, zero_sub, neg_neg]
        exact (hp0 j).le
      · have hlog : Real.log (p j / q j) ≤ p j / q j - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (hp0 j) hjpos)
        have hmul : q j * Real.log (p j / q j) ≤ q j * (p j / q j - 1) :=
          mul_le_mul_of_nonneg_left hlog hjpos.le
        have hdiv : q j * (p j / q j - 1) = p j - q j := by
          field_simp [hjpos.ne']
        have hinv : Real.log (q j / p j) = -Real.log (p j / q j) := by
          rw [← Real.log_inv, inv_div]
        rw [hinv]
        linarith
    have hsum0 : ∑ j : ι, (q j * Real.log (q j / p j) - (q j - p j)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq1, hp1, sub_self, sub_zero]
      exact hkl
    have heach0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hdiff_nn j).mp hsum0
    funext j
    have hj0 := heach0 j (Finset.mem_univ j)
    rcases eq_or_lt_of_le (hq0 j) with hqz | hqpos
    · rw [← hqz, zero_mul, zero_sub, zero_sub, neg_neg] at hj0
      exact absurd hj0 (hp0 j).ne'
    · by_contra hne
      have hne_div : p j / q j ≠ 1 := by
        intro heq
        apply hne
        exact ((div_eq_one_iff_eq hqpos.ne').mp heq).symm
      have hlt : Real.log (p j / q j) < p j / q j - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos (hp0 j) hqpos) hne_div
      have hmul : q j * Real.log (p j / q j) < q j * (p j / q j - 1) :=
        mul_lt_mul_of_pos_left hlt hqpos
      have hdiv : q j * (p j / q j - 1) = p j - q j := by
        field_simp [hqpos.ne']
      have hinv : Real.log (q j / p j) = -Real.log (p j / q j) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at hj0
      linarith
  · rintro rfl
    unfold attnFlow_klDiv
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [div_self (hp0 j).ne', Real.log_one, mul_zero]

/-- Gibbs variational free energy `F(z, q) = ∑_j q_j log(q_j) - ∑_j q_j z_j`. -/
noncomputable def attnFlow_variationalFreeEnergy {ι : Type*} [Fintype ι] (z q : ι → ℝ) : ℝ :=
  (∑ j : ι, q j * Real.log (q j)) - (∑ j : ι, q j * z j)

/-- Exact variational decomposition:
`F(z, q) = -log(∑_k exp(z_k)) + KL(q ‖ softmax(z))`. -/
theorem attnFlow_softmax_freeEnergy_identity {ι : Type*} [Fintype ι] [Nonempty ι]
    (z q : ι → ℝ) (hq1 : ∑ j, q j = 1) :
    attnFlow_variationalFreeEnergy z q =
      -Real.log (∑ k : ι, Real.exp (z k)) + attnFlow_klDiv q (attnFlow_softmax z) := by
  let Z : ℝ := ∑ k : ι, Real.exp (z k)
  have hZpos : 0 < Z := attnFlow_softmax_sum_exp_pos z
  have hkl : attnFlow_klDiv q (attnFlow_softmax z) =
      (∑ j : ι, q j * Real.log (q j)) - (∑ j : ι, q j * z j) + Real.log Z := by
    unfold attnFlow_klDiv
    have hterm : ∀ j : ι,
        q j * Real.log (q j / attnFlow_softmax z j) =
          q j * Real.log (q j) - q j * z j + q j * Real.log Z := by
      intro j
      by_cases hqj : q j = 0
      · simp [hqj]
      · have hp_ne : attnFlow_softmax z j ≠ 0 := (attnFlow_softmax_pos z j).ne'
        rw [Real.log_div hqj hp_ne]
        have hlogp : Real.log (attnFlow_softmax z j) = z j - Real.log Z := by
          unfold attnFlow_softmax
          rw [Real.log_div (Real.exp_pos (z j)).ne' hZpos.ne', Real.log_exp]
        rw [hlogp]
        ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hq1,
      one_mul]
  unfold attnFlow_variationalFreeEnergy
  linarith

/-- **Gibbs Variational Free-Energy Optimality (`attnFlow_softmax_minimizes_free_energy`):**
`attnFlow_softmax z` uniquely minimizes the variational free energy over all probability
distributions `q` on `ι`, attaining value `-log ∑_k exp(z_k)` with gap `KL(q ‖ softmax(z))`. -/
theorem attnFlow_softmax_minimizes_free_energy {ι : Type*} [Fintype ι] [Nonempty ι]
    (z q : ι → ℝ) (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1) :
    attnFlow_variationalFreeEnergy z (attnFlow_softmax z) ≤
      attnFlow_variationalFreeEnergy z q := by
  have hIdQ := attnFlow_softmax_freeEnergy_identity z q hq1
  have hIdP := attnFlow_softmax_freeEnergy_identity z (attnFlow_softmax z)
    (attnFlow_softmax_sum_one z)
  have hpp : attnFlow_klDiv (attnFlow_softmax z) (attnFlow_softmax z) = 0 :=
    (attnFlow_klDiv_eq_zero_iff (attnFlow_softmax z) (attnFlow_softmax z)
      (attnFlow_softmax_nonneg z) (attnFlow_softmax_sum_one z)
      (attnFlow_softmax_pos z) (attnFlow_softmax_sum_one z)).mpr rfl
  have hkl_nn : 0 ≤ attnFlow_klDiv q (attnFlow_softmax z) :=
    attnFlow_klDiv_nonneg q (attnFlow_softmax z) hq0 hq1
      (attnFlow_softmax_pos z) (attnFlow_softmax_sum_one z)
  linarith

/-! ## Part 2: Geshkovski Sphere Interacting-Particle Self-Attention Flow -/

/-- Sphere tangent projection `P_{T_x S}(v) = v - ⟪x, v⟫ • x` for unit vector `x`. -/
def attnFlow_sphereProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x v : H) : H :=
  v - ⟪x, v⟫ • x

/-- True orthogonal projection onto `(ℝ x)ᗮ`, matching `attnFlow_sphereProj` on the unit sphere. -/
noncomputable def attnFlow_orthProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x v : H) : H :=
  if ‖x‖ = 0 then v else v - (⟪x, v⟫ / ‖x‖ ^ 2) • x

theorem attnFlow_orthProj_eq_sphereProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : H} (hx : ‖x‖ = 1) (v : H) :
    attnFlow_orthProj x v = attnFlow_sphereProj x v := by
  simp [attnFlow_orthProj, attnFlow_sphereProj, hx]

theorem attnFlow_inner_orthProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : H} (hx : x ≠ 0) (v : H) :
    ⟪x, attnFlow_orthProj x v⟫ = 0 := by
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hsq : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  simp only [attnFlow_orthProj, if_neg hnx, inner_sub_right, inner_smul_right, hsq]
  field_simp [hnx]
  ring

theorem attnFlow_inner_sphereProj_of_unit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x : H} (hx : ‖x‖ = 1) (v : H) :
    ⟪x, attnFlow_sphereProj x v⟫ = 0 := by
  rw [← attnFlow_orthProj_eq_sphereProj hx v]
  exact attnFlow_inner_orthProj (norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)) v

theorem attnFlow_inner_sphereProj_self_of_unit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x : H} (hx : ‖x‖ = 1) (v : H) :
    ⟪attnFlow_sphereProj x v, v⟫ = ‖attnFlow_sphereProj x v‖ ^ 2 := by
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have h1 : ⟪attnFlow_sphereProj x v, v⟫ = ‖v‖ ^ 2 - ⟪x, v⟫ ^ 2 := by
    unfold attnFlow_sphereProj
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm v x]
    ring
  have h2 : ‖attnFlow_sphereProj x v‖ ^ 2 = ‖v‖ ^ 2 - ⟪x, v⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold attnFlow_sphereProj
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hxx, real_inner_comm v x]
    ring
  rw [h1, h2]

/-- **Sphere Norm Invariance (`attnFlow_sphere_norm_invariant`):**
Along any differentiable trajectory `x : ℝ → H` whose velocity `v t` stays orthogonal to `x t`
(which holds for `v t = attnFlow_orthProj (x t) (w t)` when `x t ≠ 0`, or
`v t = attnFlow_sphereProj (x t) (w t)` on the unit sphere), `‖x t‖ ^ 2` is constant in `t`. -/
theorem attnFlow_sphere_norm_invariant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x v : ℝ → H) (hx : ∀ t : ℝ, HasDerivAt x (v t) t)
    (horth : ∀ t : ℝ, ⟪x t, v t⟫ = 0) (t : ℝ) :
    ‖x t‖ ^ 2 = ‖x 0‖ ^ 2 := by
  have hderiv0 : ∀ s : ℝ, HasDerivAt (fun r => ‖x r‖ ^ 2) 0 s := by
    intro s
    have hn := (hx s).norm_sq
    simpa [horth s] using hn
  exact is_const_of_deriv_eq_zero (fun s => (hderiv0 s).differentiableAt)
    (fun s => (hderiv0 s).deriv) t 0

/-- Row-normalized self-attention weights `A_{ij}(X) = softmax(β * ⟪X i, ·⟫)_j`. -/
noncomputable def attnFlow_attnMatrix {ι H : Type*} [Fintype ι] [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (X : ι → H) (i j : ι) : ℝ :=
  attnFlow_softmax (fun k => β * ⟪X i, X k⟫) j

/-- Row-normalized self-attention barycenter `∑_j A_{ij}(X) X_j`. -/
noncomputable def attnFlow_attnMean {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (X : ι → H) (i : ι) : H :=
  ∑ j : ι, attnFlow_attnMatrix β X i j • X j

/-- Symmetrized self-attention drift `(1/2) • ∑_j (A_{ij}(X) + A_{ji}(X)) X_j`
(the exact Riemannian gradient of `attnFlow_geshkovskiEnergy` on `(S^{d-1})^N`). -/
noncomputable def attnFlow_symAttnMean {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (X : ι → H) (i : ι) : H :=
  (1 / 2 : ℝ) • ∑ j : ι, (attnFlow_attnMatrix β X i j + attnFlow_attnMatrix β X j i) • X j

/-- Globally normalized joint-softmax weights `exp(β ⟪X i, X j⟫) / ∑_{a,b} exp(β ⟪X a, X b⟫)`. -/
noncomputable def attnFlow_globalAttnMatrix {ι H : Type*} [Fintype ι] [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (X : ι → H) (i j : ι) : ℝ :=
  Real.exp (β * ⟪X i, X j⟫) / ∑ a : ι, ∑ b : ι, Real.exp (β * ⟪X a, X b⟫)

/-- Globally normalized self-attention barycenter `∑_j A^{global}_{ij}(X) X_j`. -/
noncomputable def attnFlow_globalAttnMean {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (X : ι → H) (i : ι) : H :=
  ∑ j : ι, attnFlow_globalAttnMatrix β X i j • X j

/-- Row-normalized Geshkovski sphere ODE vector field `P_{T_{X i} S}(∑_j A_{ij} X_j)`. -/
noncomputable def attnFlow_geshkovskiField {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (X : ι → H) (i : ι) : H :=
  attnFlow_sphereProj (X i) (attnFlow_attnMean β X i)

/-- Symmetrized Geshkovski sphere gradient-flow vector field `P_{T_{X i} S}(symAttnMean_i)`. -/
noncomputable def attnFlow_symGeshkovskiField {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (X : ι → H) (i : ι) : H :=
  attnFlow_sphereProj (X i) (attnFlow_symAttnMean β X i)

/-- Globally normalized Geshkovski sphere gradient-flow vector field. -/
noncomputable def attnFlow_globalGeshkovskiField {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (X : ι → H) (i : ι) : H :=
  attnFlow_sphereProj (X i) (attnFlow_globalAttnMean β X i)

/-- Geshkovski interaction energy `E_β(X) = (1/(2β)) ∑_i log ∑_j exp(β ⟪X i, X j⟫)`. -/
noncomputable def attnFlow_geshkovskiEnergy {ι H : Type*} [Fintype ι] [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] (β : ℝ) (X : ι → H) : ℝ :=
  (1 / (2 * β)) * ∑ i : ι, Real.log (∑ j : ι, Real.exp (β * ⟪X i, X j⟫))

/-- Globally normalized log-sum-exp interaction energy
`E_β^{global}(X) = (1/(2β)) log ∑_{i,j} exp(β ⟪X i, X j⟫)`. -/
noncomputable def attnFlow_globalGeshkovskiEnergy {ι H : Type*} [Fintype ι]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] (β : ℝ) (X : ι → H) : ℝ :=
  (1 / (2 * β)) * Real.log (∑ i : ι, ∑ j : ι, Real.exp (β * ⟪X i, X j⟫))

/-- Exact chain-rule time derivative of `E_β(X s)` along any differentiable trajectory `X`. -/
theorem attnFlow_geshkovskiEnergy_hasDerivAt_general {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ : β ≠ 0) (X X' : ℝ → ι → H) {t : ℝ}
    (hX : ∀ i : ι, HasDerivAt (fun s => X s i) (X' t i) t) :
    HasDerivAt (fun s => attnFlow_geshkovskiEnergy β (X s))
      ((1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
        attnFlow_attnMatrix β (X t) i j * (⟪X t i, X' t j⟫ + ⟪X' t i, X t j⟫)) t := by
  have hlog : ∀ i : ι,
      HasDerivAt (fun s => Real.log (∑ j : ι, Real.exp (β * ⟪X s i, X s j⟫)))
        (β * ∑ j : ι, attnFlow_attnMatrix β (X t) i j *
          (⟪X t i, X' t j⟫ + ⟪X' t i, X t j⟫)) t := by
    intro i
    have hexp : ∀ j : ι,
        HasDerivAt (fun s => Real.exp (β * ⟪X s i, X s j⟫))
          (Real.exp (β * ⟪X t i, X t j⟫) * (β * (⟪X t i, X' t j⟫ + ⟪X' t i, X t j⟫))) t := by
      intro j
      exact (((hX i).inner ℝ (hX j)).const_mul β).exp
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hexp j
    have hZpos : 0 < ∑ j : ι, Real.exp (β * ⟪X t i, X t j⟫) :=
      attnFlow_softmax_sum_exp_pos (fun j => β * ⟪X t i, X t j⟫)
    have hl := hsum.log hZpos.ne'
    refine hl.congr_deriv ?_
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold attnFlow_attnMatrix attnFlow_softmax
    ring
  have hsumLog := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hlog i).const_mul (1 / (2 * β))
  convert hsumLog using 1
  rw [← Finset.mul_sum, ← mul_assoc]
  have hc : 1 / (2 * β) * β = 1 / 2 := by
    field_simp [hβ]
  rw [hc]

/-- **Geshkovski Sphere Gradient-Flow Energy Monotonicity (`attnFlow_geshkovski_energy_deriv_nonneg`):**
Along any sphere trajectory `‖X t i‖ = 1` following the symmetrized softmax gradient flow
`X' t i = attnFlow_symGeshkovskiField β (X t) i`, `E_β` satisfies the exact gradient-flow
dissipation identity `d/dt E_β(X t) = ∑_i ‖attnFlow_symGeshkovskiField β (X t) i‖² ≥ 0`. -/
theorem attnFlow_geshkovski_energy_deriv_nonneg {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ : β ≠ 0) (X : ℝ → ι → H) {t : ℝ}
    (hUnit : ∀ i : ι, ‖X t i‖ = 1)
    (hX : ∀ i : ι, HasDerivAt (fun s => X s i) (attnFlow_symGeshkovskiField β (X t) i) t) :
    HasDerivAt (fun s => attnFlow_geshkovskiEnergy β (X s))
        (∑ i : ι, ‖attnFlow_symGeshkovskiField β (X t) i‖ ^ 2) t ∧
      0 ≤ ∑ i : ι, ‖attnFlow_symGeshkovskiField β (X t) i‖ ^ 2 := by
  have hGen := attnFlow_geshkovskiEnergy_hasDerivAt_general hβ X
    (fun s i => attnFlow_symGeshkovskiField β (X s) i) hX
  have hEval :
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          attnFlow_attnMatrix β (X t) i j *
            (⟪X t i, attnFlow_symGeshkovskiField β (X t) j⟫ +
              ⟪attnFlow_symGeshkovskiField β (X t) i, X t j⟫) =
        ∑ i : ι, ‖attnFlow_symGeshkovskiField β (X t) i‖ ^ 2 := by
    have hsplit :
        (∑ i : ι, ∑ j : ι,
            attnFlow_attnMatrix β (X t) i j *
              (⟪X t i, attnFlow_symGeshkovskiField β (X t) j⟫ +
                ⟪attnFlow_symGeshkovskiField β (X t) i, X t j⟫)) =
          (∑ i : ι, ∑ j : ι,
              attnFlow_attnMatrix β (X t) i j * ⟪X t i, attnFlow_symGeshkovskiField β (X t) j⟫) +
            (∑ i : ι, ∑ j : ι,
              attnFlow_attnMatrix β (X t) i j * ⟪attnFlow_symGeshkovskiField β (X t) i, X t j⟫) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hswap :
        (∑ i : ι, ∑ j : ι,
            attnFlow_attnMatrix β (X t) i j * ⟪X t i, attnFlow_symGeshkovskiField β (X t) j⟫) =
          ∑ i : ι, ∑ j : ι,
            attnFlow_attnMatrix β (X t) j i * ⟪attnFlow_symGeshkovskiField β (X t) i, X t j⟫ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_comm (X t j) (attnFlow_symGeshkovskiField β (X t) i)]
    rw [hsplit, hswap, ← Finset.sum_add_distrib]
    have hpair :
        (1 / 2 : ℝ) * ∑ i : ι,
            ((∑ j : ι, attnFlow_attnMatrix β (X t) j i *
                ⟪attnFlow_symGeshkovskiField β (X t) i, X t j⟫) +
              (∑ j : ι, attnFlow_attnMatrix β (X t) i j *
                ⟪attnFlow_symGeshkovskiField β (X t) i, X t j⟫)) =
          ∑ i : ι, ⟪attnFlow_symGeshkovskiField β (X t) i, attnFlow_symAttnMean β (X t) i⟫ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      unfold attnFlow_symAttnMean
      rw [inner_smul_right, inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right]
      ring
    rw [hpair]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact attnFlow_inner_sphereProj_self_of_unit (hUnit i) (attnFlow_symAttnMean β (X t) i)
  refine ⟨?_, Finset.sum_nonneg fun i _ => sq_nonneg _⟩
  rwa [hEval] at hGen

/-- For row-normalized self-attention `A_{ij}`, whenever `A(X t)` is symmetric
(for instance on `2` particles), `d/dt E_β` equals `∑_i ‖attnFlow_geshkovskiField β (X t) i‖²`. -/
theorem attnFlow_geshkovski_row_symmetric_deriv_eq {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ : β ≠ 0) (X : ℝ → ι → H) {t : ℝ}
    (hUnit : ∀ i : ι, ‖X t i‖ = 1)
    (hSym : ∀ i j : ι, attnFlow_attnMatrix β (X t) i j = attnFlow_attnMatrix β (X t) j i)
    (hX : ∀ i : ι, HasDerivAt (fun s => X s i) (attnFlow_geshkovskiField β (X t) i) t) :
    HasDerivAt (fun s => attnFlow_geshkovskiEnergy β (X s))
      (∑ i : ι, ‖attnFlow_geshkovskiField β (X t) i‖ ^ 2) t := by
  have hGen := attnFlow_geshkovskiEnergy_hasDerivAt_general hβ X
    (fun s i => attnFlow_geshkovskiField β (X s) i) hX
  have hEval :
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          attnFlow_attnMatrix β (X t) i j *
            (⟪X t i, attnFlow_geshkovskiField β (X t) j⟫ +
              ⟪attnFlow_geshkovskiField β (X t) i, X t j⟫) =
        ∑ i : ι, ‖attnFlow_geshkovskiField β (X t) i‖ ^ 2 := by
    have hsplit :
        (∑ i : ι, ∑ j : ι,
            attnFlow_attnMatrix β (X t) i j *
              (⟪X t i, attnFlow_geshkovskiField β (X t) j⟫ +
                ⟪attnFlow_geshkovskiField β (X t) i, X t j⟫)) =
          (∑ i : ι, ∑ j : ι,
              attnFlow_attnMatrix β (X t) i j * ⟪X t i, attnFlow_geshkovskiField β (X t) j⟫) +
            (∑ i : ι, ∑ j : ι,
              attnFlow_attnMatrix β (X t) i j * ⟪attnFlow_geshkovskiField β (X t) i, X t j⟫) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hswap :
        (∑ i : ι, ∑ j : ι,
            attnFlow_attnMatrix β (X t) i j * ⟪X t i, attnFlow_geshkovskiField β (X t) j⟫) =
          ∑ i : ι, ∑ j : ι,
            attnFlow_attnMatrix β (X t) i j * ⟪attnFlow_geshkovskiField β (X t) i, X t j⟫ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hSym j i, real_inner_comm (X t j) (attnFlow_geshkovskiField β (X t) i)]
    rw [hsplit, hswap, ← two_mul, ← mul_assoc, one_div_mul_cancel (two_ne_zero), one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdot :
        (∑ j : ι, attnFlow_attnMatrix β (X t) i j * ⟪attnFlow_geshkovskiField β (X t) i, X t j⟫) =
          ⟪attnFlow_geshkovskiField β (X t) i, attnFlow_attnMean β (X t) i⟫ := by
      unfold attnFlow_attnMean
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right]
    rw [hdot]
    exact attnFlow_inner_sphereProj_self_of_unit (hUnit i) (attnFlow_attnMean β (X t) i)
  rwa [hEval] at hGen

/-- Globally normalized Geshkovski energy `E_β^{global}` has exact nonnegative time derivative
`∑_i ‖attnFlow_globalGeshkovskiField β (X t) i‖² ≥ 0` for all `N`. -/
theorem attnFlow_globalGeshkovski_energy_deriv_nonneg {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {β : ℝ} (hβ : β ≠ 0) (X : ℝ → ι → H) {t : ℝ}
    (hUnit : ∀ i : ι, ‖X t i‖ = 1)
    (hX : ∀ i : ι, HasDerivAt (fun s => X s i) (attnFlow_globalGeshkovskiField β (X t) i) t) :
    HasDerivAt (fun s => attnFlow_globalGeshkovskiEnergy β (X s))
        (∑ i : ι, ‖attnFlow_globalGeshkovskiField β (X t) i‖ ^ 2) t ∧
      0 ≤ ∑ i : ι, ‖attnFlow_globalGeshkovskiField β (X t) i‖ ^ 2 := by
  let Z : ℝ → ℝ := fun s => ∑ i : ι, ∑ j : ι, Real.exp (β * ⟪X s i, X s j⟫)
  have hZpos : 0 < Z t :=
    Finset.sum_pos
      (fun i _ => Finset.sum_pos (fun j _ => Real.exp_pos _) Finset.univ_nonempty)
      Finset.univ_nonempty
  have hexp : ∀ i j : ι,
      HasDerivAt (fun s => Real.exp (β * ⟪X s i, X s j⟫))
        (Real.exp (β * ⟪X t i, X t j⟫) *
          (β * (⟪X t i, attnFlow_globalGeshkovskiField β (X t) j⟫ +
            ⟪attnFlow_globalGeshkovskiField β (X t) i, X t j⟫))) t := by
    intro i j
    exact (((hX i).inner ℝ (hX j)).const_mul β).exp
  have hZderiv :
      HasDerivAt Z
        (∑ i : ι, ∑ j : ι,
          Real.exp (β * ⟪X t i, X t j⟫) *
            (β * (⟪X t i, attnFlow_globalGeshkovskiField β (X t) j⟫ +
              ⟪attnFlow_globalGeshkovskiField β (X t) i, X t j⟫))) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hexp i j
  have hEderiv :
      HasDerivAt (fun s => attnFlow_globalGeshkovskiEnergy β (X s))
        ((1 / (2 * β)) * ((Z t)⁻¹ *
          ∑ i : ι, ∑ j : ι,
            Real.exp (β * ⟪X t i, X t j⟫) *
              (β * (⟪X t i, attnFlow_globalGeshkovskiField β (X t) j⟫ +
                ⟪attnFlow_globalGeshkovskiField β (X t) i, X t j⟫)))) t :=
    ((hZderiv.log hZpos.ne').const_mul (1 / (2 * β))).congr_deriv (by ring)
  have hEval :
      (1 / (2 * β)) * ((Z t)⁻¹ *
        ∑ i : ι, ∑ j : ι,
          Real.exp (β * ⟪X t i, X t j⟫) *
            (β * (⟪X t i, attnFlow_globalGeshkovskiField β (X t) j⟫ +
              ⟪attnFlow_globalGeshkovskiField β (X t) i, X t j⟫))) =
        ∑ i : ι, ‖attnFlow_globalGeshkovskiField β (X t) i‖ ^ 2 := by
    have hfactor :
        (1 / (2 * β)) * ((Z t)⁻¹ *
          ∑ i : ι, ∑ j : ι,
            Real.exp (β * ⟪X t i, X t j⟫) *
              (β * (⟪X t i, attnFlow_globalGeshkovskiField β (X t) j⟫ +
                ⟪attnFlow_globalGeshkovskiField β (X t) i, X t j⟫))) =
          (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
            attnFlow_globalAttnMatrix β (X t) i j *
              (⟪X t i, attnFlow_globalGeshkovskiField β (X t) j⟫ +
                ⟪attnFlow_globalGeshkovskiField β (X t) i, X t j⟫) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold attnFlow_globalAttnMatrix
      change (1 / (2 * β)) * ((Z t)⁻¹ * (Real.exp (β * ⟪X t i, X t j⟫) * _)) = _
      field_simp [hβ]
      ring
    rw [hfactor]
    have hsplit :
        (∑ i : ι, ∑ j : ι,
            attnFlow_globalAttnMatrix β (X t) i j *
              (⟪X t i, attnFlow_globalGeshkovskiField β (X t) j⟫ +
                ⟪attnFlow_globalGeshkovskiField β (X t) i, X t j⟫)) =
          (∑ i : ι, ∑ j : ι,
              attnFlow_globalAttnMatrix β (X t) i j *
                ⟪X t i, attnFlow_globalGeshkovskiField β (X t) j⟫) +
            (∑ i : ι, ∑ j : ι,
              attnFlow_globalAttnMatrix β (X t) i j *
                ⟪attnFlow_globalGeshkovskiField β (X t) i, X t j⟫) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hsym : ∀ i j : ι,
        attnFlow_globalAttnMatrix β (X t) i j = attnFlow_globalAttnMatrix β (X t) j i := by
      intro i j
      unfold attnFlow_globalAttnMatrix
      rw [real_inner_comm (X t i) (X t j)]
    have hswap :
        (∑ i : ι, ∑ j : ι,
            attnFlow_globalAttnMatrix β (X t) i j *
              ⟪X t i, attnFlow_globalGeshkovskiField β (X t) j⟫) =
          ∑ i : ι, ∑ j : ι,
            attnFlow_globalAttnMatrix β (X t) i j *
              ⟪attnFlow_globalGeshkovskiField β (X t) i, X t j⟫ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i, real_inner_comm (X t j) (attnFlow_globalGeshkovskiField β (X t) i)]
    rw [hsplit, hswap, ← two_mul, ← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hdot :
        (∑ j : ι, attnFlow_globalAttnMatrix β (X t) i j *
            ⟪attnFlow_globalGeshkovskiField β (X t) i, X t j⟫) =
          ⟪attnFlow_globalGeshkovskiField β (X t) i, attnFlow_globalAttnMean β (X t) i⟫ := by
      unfold attnFlow_globalAttnMean
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_smul_right]
    rw [hdot]
    exact attnFlow_inner_sphereProj_self_of_unit (hUnit i) (attnFlow_globalAttnMean β (X t) i)
  refine ⟨?_, Finset.sum_nonneg fun i _ => sq_nonneg _⟩
  rwa [hEval] at hEderiv

/-- Compact product of unit spheres `(S_H)^ι = { X : ι → H | ∀ i, ‖X i‖ = 1 }`. -/
def attnFlow_sphereProduct (ι H : Type*) [NormedAddCommGroup H] : Set (ι → H) :=
  Set.pi Set.univ fun _ : ι => Metric.sphere (0 : H) 1

theorem attnFlow_sphereProduct_isCompact {ι H : Type*} [NormedAddCommGroup H] [ProperSpace H] :
    IsCompact (attnFlow_sphereProduct ι H) :=
  isCompact_univ_pi fun _ => isCompact_sphere (0 : H) 1

theorem attnFlow_geshkovskiEnergy_continuous {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (β : ℝ) :
    Continuous (attnFlow_geshkovskiEnergy (ι := ι) (H := H) β) := by
  unfold attnFlow_geshkovskiEnergy
  refine continuous_const.mul (continuous_finsetSum Finset.univ fun i _ => ?_)
  refine Continuous.log (continuous_finsetSum Finset.univ fun j _ => ?_) ?_
  · exact Real.continuous_exp.comp
      (continuous_const.mul ((continuous_apply i).inner (continuous_apply j)))
  · intro X
    exact (attnFlow_softmax_sum_exp_pos (fun j => β * ⟪X i, X j⟫)).ne'

/-- **LaSalle Critical-Set Invariance on the Sphere Product (`attnFlow_sphere_lasalle_critical_set`):**
Invoking `RealDynamics.ContinuousLyapunovLaSalle.lasalle_omega_limit_invariant_const_level`
with `V X = -E_β(X)` on the compact sphere product `attnFlow_sphereProduct ι H`, for any
sphere-preserving semiflow `S` solving the symmetrized gradient flow along `X₀`:
1. `ω(X₀)` is nonempty, compact, forward-invariant, and `E_β` is constant on `ω(X₀)`.
2. If `S` also solves the gradient flow for `t > 0` at every `Y ∈ ω(X₀)`, then `S.flow 1 Y`
   is a critical configuration (`∀ i, attnFlow_symGeshkovskiField β (S.flow 1 Y) i = 0`). -/
structure attnFlow_SphereLaSalleResult {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (S : lasalle_Semiflow (ι → H)) (β : ℝ) (X₀ : ι → H) : Prop where
  omega_nonempty : (lasalle_omegaLimit S X₀).Nonempty
  omega_compact : IsCompact (lasalle_omegaLimit S X₀)
  omega_forward_invariant :
    ∀ Y ∈ lasalle_omegaLimit S X₀, ∀ s : ℝ, 0 ≤ s → S.flow s Y ∈ lasalle_omegaLimit S X₀
  energy_const_on_omega :
    ∀ Y ∈ lasalle_omegaLimit S X₀, ∀ Z ∈ lasalle_omegaLimit S X₀,
      attnFlow_geshkovskiEnergy β Y = attnFlow_geshkovskiEnergy β Z

theorem attnFlow_sphere_lasalle_critical_set {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    (S : lasalle_Semiflow (ι → H)) {β : ℝ} (hβ : β ≠ 0) (X₀ : ι → H)
    (hOrb : ∀ t : ℝ, 0 ≤ t → S.flow t X₀ ∈ attnFlow_sphereProduct ι H)
    (hODE : ∀ t : ℝ, 0 < t → ∀ i : ι,
      HasDerivAt (fun s => S.flow s X₀ i)
        (attnFlow_symGeshkovskiField β (S.flow t X₀) i) t) :
    attnFlow_SphereLaSalleResult S β X₀ := by
  let V : (ι → H) → ℝ := fun X => -attnFlow_geshkovskiEnergy β X
  have hVcont : Continuous V := (attnFlow_geshkovskiEnergy_continuous β).neg
  have hContOrb : ContinuousOn (fun t : ℝ => attnFlow_geshkovskiEnergy β (S.flow t X₀))
      (Set.Ici (0 : ℝ)) := by
    rw [continuousOn_iff_continuous_restrict]
    have hFlowIci : Continuous (fun t : Set.Ici (0 : ℝ) => S.flow t.1 X₀) :=
      S.continuous_flow.comp (continuous_id.prodMk continuous_const)
    exact (attnFlow_geshkovskiEnergy_continuous β).comp hFlowIci
  have hMono : MonotoneOn (fun t : ℝ => attnFlow_geshkovskiEnergy β (S.flow t X₀))
      (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun t : ℝ => ∑ i : ι, ‖attnFlow_symGeshkovskiField β (S.flow t X₀) i‖ ^ 2)
      hContOrb ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      have hUnit : ∀ i : ι, ‖S.flow t X₀ i‖ = 1 := fun i => by
        have hm := hOrb t (le_of_lt ht) i (Set.mem_univ i)
        simpa [Metric.mem_sphere, dist_zero_right] using hm
      exact (attnFlow_geshkovski_energy_deriv_nonneg hβ (fun s => S.flow s X₀) hUnit
        (hODE t ht)).1.hasDerivWithinAt
    · intro t _
      exact Finset.sum_nonneg fun i _ => sq_nonneg _
  have hVnoninc : ∀ s t : ℝ, 0 ≤ s → s ≤ t → V (S.flow t X₀) ≤ V (S.flow s X₀) := by
    intro s t hs hst
    exact neg_le_neg (hMono hs (hs.trans hst) hst)
  have hLaSalle := lasalle_omega_limit_invariant_const_level S V X₀
    (attnFlow_sphereProduct ι H) attnFlow_sphereProduct_isCompact hOrb hVcont hVnoninc
  refine ⟨hLaSalle.omega_nonempty, hLaSalle.omega_compact, hLaSalle.omega_forward_invariant, ?_⟩
  intro Y hY Z hZ
  exact neg_inj.mp (hLaSalle.lyapunov_const_on_omega Y hY Z hZ)

/-- Every `ω`-limit point `Y` whose forward orbit solves the symmetrized gradient flow on `(0, ∞)`
reaches vanishing gradient field (`attnFlow_symGeshkovskiField β (S.flow 1 Y) i = 0`). -/
theorem attnFlow_sphere_omega_critical_point {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [ProperSpace H]
    (S : lasalle_Semiflow (ι → H)) {β : ℝ} (hβ : β ≠ 0) (X₀ : ι → H)
    (hOrb : ∀ t : ℝ, 0 ≤ t → S.flow t X₀ ∈ attnFlow_sphereProduct ι H)
    (hODE : ∀ t : ℝ, 0 < t → ∀ i : ι,
      HasDerivAt (fun s => S.flow s X₀ i)
        (attnFlow_symGeshkovskiField β (S.flow t X₀) i) t)
    {Y : ι → H} (hY : Y ∈ lasalle_omegaLimit S X₀)
    (hY_unit : ∀ i : ι, ‖S.flow 1 Y i‖ = 1)
    (hY_ode : ∀ i : ι,
      HasDerivAt (fun s => S.flow s Y i) (attnFlow_symGeshkovskiField β (S.flow 1 Y) i) 1) :
    ∀ i : ι, attnFlow_symGeshkovskiField β (S.flow 1 Y) i = 0 := by
  have hRes := attnFlow_sphere_lasalle_critical_set S hβ X₀ hOrb hODE
  have hDeriv := (attnFlow_geshkovski_energy_deriv_nonneg hβ (fun s => S.flow s Y)
    hY_unit hY_ode).1
  have hConstOnIoi : Set.EqOn (fun s => attnFlow_geshkovskiEnergy β (S.flow s Y))
      (fun _ => attnFlow_geshkovskiEnergy β Y) (Set.Ioi (0 : ℝ)) := by
    intro s hs
    exact hRes.energy_const_on_omega (S.flow s Y)
      (hRes.omega_forward_invariant Y hY s hs.le) Y hY
  have hEvEq : (fun s => attnFlow_geshkovskiEnergy β (S.flow s Y)) =ᶠ[𝓝 (1 : ℝ)]
      fun _ => attnFlow_geshkovskiEnergy β Y :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds one_pos) hConstOnIoi
  have hDeriv0 : HasDerivAt (fun _ : ℝ => attnFlow_geshkovskiEnergy β Y)
      (∑ i : ι, ‖attnFlow_symGeshkovskiField β (S.flow 1 Y) i‖ ^ 2) 1 :=
    hDeriv.congr_of_eventuallyEq hEvEq.symm
  have hSum0 : ∑ i : ι, ‖attnFlow_symGeshkovskiField β (S.flow 1 Y) i‖ ^ 2 = 0 :=
    hDeriv0.unique (hasDerivAt_const 1 (attnFlow_geshkovskiEnergy β Y))
  have hEach0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hSum0
  intro i
  have hsq : ‖attnFlow_symGeshkovskiField β (S.flow 1 Y) i‖ ^ 2 = 0 :=
    hEach0 i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-! ## Part 3: Dobrushin Contraction, Rank Collapse, Residual Pass-Through, & Causal Sink -/

/-- Token diameter / spread `max_{i, j} ‖X i - X j‖` over finite token set `ι`. -/
noncomputable def attnFlow_tokenSpread {ι H : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup H] (X : ι → H) : ℝ :=
  Finset.sup' Finset.univ Finset.univ_nonempty (fun p : ι × ι => ‖X p.1 - X p.2‖)

theorem attnFlow_tokenSpread_nonneg {ι H : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup H] (X : ι → H) :
    0 ≤ attnFlow_tokenSpread X := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hle : ‖X i₀ - X i₀‖ ≤ attnFlow_tokenSpread X :=
    Finset.le_sup' (fun p : ι × ι => ‖X p.1 - X p.2‖) (Finset.mem_univ (i₀, i₀))
  exact le_trans (norm_nonneg _) hle

theorem attnFlow_norm_sub_le_tokenSpread {ι H : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup H] (X : ι → H) (i j : ι) :
    ‖X i - X j‖ ≤ attnFlow_tokenSpread X :=
  Finset.le_sup' (fun p : ι × ι => ‖X p.1 - X p.2‖) (Finset.mem_univ (i, j))

/-- General Dobrushin ergodicity contraction for any row-stochastic matrix `A` with pairwise row
overlap `∑_j min(A_{i₁ j}, A_{i₂ j}) ≥ η`: `diam(A X) ≤ (1 - η) * diam(X)`. -/
theorem attnFlow_rowStochastic_dobrushin_contraction {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (A : ι → ι → ℝ) (hA1 : ∀ i, ∑ j : ι, A i j = 1)
    {η : ℝ} (hη : ∀ i₁ i₂ : ι, η ≤ ∑ j : ι, min (A i₁ j) (A i₂ j)) (X : ι → H) :
    attnFlow_tokenSpread (fun i => ∑ j : ι, A i j • X j) ≤ (1 - η) * attnFlow_tokenSpread X := by
  unfold attnFlow_tokenSpread
  rw [Finset.sup'_le_iff]
  rintro ⟨i₁, i₂⟩ _
  let Y : ι → H := fun i => ∑ j : ι, A i j • X j
  let m : ι → ℝ := fun j => min (A i₁ j) (A i₂ j)
  let r₁ : ι → ℝ := fun j => A i₁ j - m j
  let r₂ : ι → ℝ := fun j => A i₂ j - m j
  have hr₁_nn : ∀ j, 0 ≤ r₁ j := fun j => sub_nonneg.mpr (min_le_left _ _)
  have hr₂_nn : ∀ j, 0 ≤ r₂ j := fun j => sub_nonneg.mpr (min_le_right _ _)
  let α : ℝ := 1 - ∑ j : ι, m j
  have hsum1 : ∑ j : ι, r₁ j = α := by
    simp [r₁, Finset.sum_sub_distrib, hA1 i₁, α]
  have hsum2 : ∑ j : ι, r₂ j = α := by
    simp [r₂, Finset.sum_sub_distrib, hA1 i₂, α]
  have hα_nn : 0 ≤ α := by
    rw [← hsum1]
    exact Finset.sum_nonneg fun j _ => hr₁_nn j
  have hα_le : α ≤ 1 - η := sub_le_sub_left (hη i₁ i₂) 1
  have hdiff : Y i₁ - Y i₂ = (∑ j : ι, r₁ j • X j) - (∑ k : ι, r₂ k • X k) := by
    dsimp [Y, r₁, r₂]
    simp_rw [sub_smul, Finset.sum_sub_distrib]
    abel
  rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
  · rw [← hα0] at hsum1 hsum2
    have hz1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hr₁_nn j).mp hsum1
    have hz2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hr₂_nn k).mp hsum2
    have hYeq : Y i₁ - Y i₂ = 0 := by
      rw [hdiff]
      have s1 : ∑ j : ι, r₁ j • X j = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hz1 j (Finset.mem_univ j), zero_smul]
      have s2 : ∑ k : ι, r₂ k • X k = 0 :=
        Finset.sum_eq_zero fun k _ => by rw [hz2 k (Finset.mem_univ k), zero_smul]
      rw [s1, s2, sub_zero]
    rw [hYeq, norm_zero]
    exact mul_nonneg (hα_nn.trans hα_le) (attnFlow_tokenSpread_nonneg X)
  · have hcouple :
        α • (Y i₁ - Y i₂) = ∑ j : ι, ∑ k : ι, (r₁ j * r₂ k) • (X j - X k) := by
      have h1 :
          ∑ j : ι, ∑ k : ι, (r₁ j * r₂ k) • (X j - X k) =
            (∑ j : ι, ∑ k : ι, (r₁ j * r₂ k) • X j) -
              (∑ j : ι, ∑ k : ι, (r₁ j * r₂ k) • X k) := by
        simp_rw [smul_sub, Finset.sum_sub_distrib]
      have h2 :
          (∑ j : ι, ∑ k : ι, (r₁ j * r₂ k) • X j) = α • ∑ j : ι, r₁ j • X j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hinner : ∑ k : ι, (r₁ j * r₂ k) • X j = (∑ k : ι, r₂ k) • (r₁ j • X j) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul, mul_comm (r₂ k) (r₁ j)]
        rw [hinner, hsum2]
      have h3 :
          (∑ j : ι, ∑ k : ι, (r₁ j * r₂ k) • X k) = α • ∑ k : ι, r₂ k • X k := by
        rw [Finset.sum_comm, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hinner : ∑ j : ι, (r₁ j * r₂ k) • X k = (∑ j : ι, r₁ j) • (r₂ k • X k) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_smul]
        rw [hinner, hsum1]
      rw [h1, h2, h3, ← smul_sub, hdiff]
    have hnorm :
        α * ‖Y i₁ - Y i₂‖ ≤ (α * α) * attnFlow_tokenSpread X := by
      have hsmul : α * ‖Y i₁ - Y i₂‖ = ‖α • (Y i₁ - Y i₂)‖ := by
        rw [norm_smul, Real.norm_of_nonneg hαpos.le]
      rw [hsmul, hcouple]
      calc ‖∑ j : ι, ∑ k : ι, (r₁ j * r₂ k) • (X j - X k)‖
          ≤ ∑ j : ι, ‖∑ k : ι, (r₁ j * r₂ k) • (X j - X k)‖ := norm_sum_le _ _
        _ ≤ ∑ j : ι, ∑ k : ι, ‖(r₁ j * r₂ k) • (X j - X k)‖ :=
            Finset.sum_le_sum fun j _ => norm_sum_le _ _
        _ = ∑ j : ι, ∑ k : ι, (r₁ j * r₂ k) * ‖X j - X k‖ := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hr₁_nn j) (hr₂_nn k))]
        _ ≤ ∑ j : ι, ∑ k : ι, (r₁ j * r₂ k) * attnFlow_tokenSpread X := by
            refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
            exact mul_le_mul_of_nonneg_left (attnFlow_norm_sub_le_tokenSpread X j k)
              (mul_nonneg (hr₁_nn j) (hr₂_nn k))
        _ = (α * α) * attnFlow_tokenSpread X := by
            simp_rw [← Finset.sum_mul]
            simp_rw [← Finset.mul_sum, hsum2]
            rw [← Finset.sum_mul, hsum1]
    have hle_alpha : ‖Y i₁ - Y i₂‖ ≤ α * attnFlow_tokenSpread X := by
      have hmul : α * ‖Y i₁ - Y i₂‖ ≤ α * (α * attnFlow_tokenSpread X) := by
        linarith
      exact le_of_mul_le_mul_left hmul hαpos
    exact hle_alpha.trans (mul_le_mul_of_nonneg_right hα_le (attnFlow_tokenSpread_nonneg X))

/-- **Softmax Dobrushin Contraction (`attnFlow_softmax_dobrushin_contraction`):**
If every row's logit spread satisfies `logits i k - logits i j ≤ Δ`, then each softmax weight
satisfies `attnFlow_softmax (logits i) j ≥ (card ι)⁻¹ * exp(-Δ)`, giving Dobrushin overlap
`∑_j min(A_{i₁ j}, A_{i₂ j}) ≥ exp(-Δ)` and 1-step spread contraction `(1 - exp(-Δ))`. -/
theorem attnFlow_softmax_dobrushin_contraction {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (logits : ι → ι → ℝ) {Δ : ℝ} (hΔ : ∀ i j k : ι, logits i k - logits i j ≤ Δ)
    (X : ι → H) :
    attnFlow_tokenSpread (fun i => ∑ j : ι, attnFlow_softmax (logits i) j • X j) ≤
      (1 - Real.exp (-Δ)) * attnFlow_tokenSpread X := by
  have hlower : ∀ i j : ι,
      (Fintype.card ι : ℝ)⁻¹ * Real.exp (-Δ) ≤ attnFlow_softmax (logits i) j := by
    intro i j
    have hsum_le : ∑ k : ι, Real.exp (logits i k) ≤
        (Fintype.card ι : ℝ) * Real.exp Δ * Real.exp (logits i j) := by
      have hterm : ∀ k : ι, Real.exp (logits i k) ≤ Real.exp Δ * Real.exp (logits i j) := by
        intro k
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hΔ i j k])
      calc ∑ k : ι, Real.exp (logits i k)
          ≤ ∑ _k : ι, Real.exp Δ * Real.exp (logits i j) :=
            Finset.sum_le_sum fun k _ => hterm k
        _ = (Fintype.card ι : ℝ) * (Real.exp Δ * Real.exp (logits i j)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Fintype.card ι : ℝ) * Real.exp Δ * Real.exp (logits i j) := by ring
    have hZpos : 0 < ∑ k : ι, Real.exp (logits i k) := attnFlow_softmax_sum_exp_pos (logits i)
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hden_pos : 0 < (Fintype.card ι : ℝ) * Real.exp Δ * Real.exp (logits i j) :=
      mul_pos (mul_pos hcard_pos (Real.exp_pos Δ)) (Real.exp_pos _)
    have hrec : ((Fintype.card ι : ℝ) * Real.exp Δ * Real.exp (logits i j))⁻¹ ≤
        (∑ k : ι, Real.exp (logits i k))⁻¹ :=
      (inv_le_inv₀ hden_pos hZpos).mpr hsum_le
    have hmul := mul_le_mul_of_nonneg_left hrec (Real.exp_pos (logits i j)).le
    have hlhs : Real.exp (logits i j) *
        ((Fintype.card ι : ℝ) * Real.exp Δ * Real.exp (logits i j))⁻¹ =
        (Fintype.card ι : ℝ)⁻¹ * Real.exp (-Δ) := by
      rw [Real.exp_neg]
      field_simp [hcard_pos.ne', (Real.exp_pos Δ).ne', (Real.exp_pos (logits i j)).ne']
    rw [hlhs] at hmul
    simpa [attnFlow_softmax, div_eq_mul_inv] using hmul
  have hoverlap : ∀ i₁ i₂ : ι,
      Real.exp (-Δ) ≤
        ∑ j : ι, min (attnFlow_softmax (logits i₁) j) (attnFlow_softmax (logits i₂) j) := by
    intro i₁ i₂
    have hcard_ne : (Fintype.card ι : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc Real.exp (-Δ)
        = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * Real.exp (-Δ)) := by
          field_simp [hcard_ne]
      _ = ∑ _j : ι, (Fintype.card ι : ℝ)⁻¹ * Real.exp (-Δ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : ι, min (attnFlow_softmax (logits i₁) j) (attnFlow_softmax (logits i₂) j) :=
          Finset.sum_le_sum fun j _ => le_min (hlower i₁ j) (hlower i₂ j)
  exact attnFlow_rowStochastic_dobrushin_contraction
    (fun i j => attnFlow_softmax (logits i) j)
    (fun i => attnFlow_softmax_sum_one (logits i))
    hoverlap X

/-- Iterated pure attention stack over `L` row-stochastic matrices `As 0, ..., As (L - 1)`. -/
def attnFlow_iteratedAttn {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (As : ℕ → ι → ι → ℝ) : ℕ → (ι → H) → (ι → H)
  | 0, X => X
  | k + 1, X => fun i => ∑ j : ι, As k i j • attnFlow_iteratedAttn As k X j

/-- **Pure Softmax Iterated Rank Collapse (`attnFlow_pure_softmax_rank_collapse`):**
Under `L` layers of row-stochastic attention matrices each having Dobrushin overlap `≥ η ∈ (0, 1]`,
token spread decays exponentially `≤ (1 - η)^L * diam(X)` and falls below every `ε > 0`. -/
theorem attnFlow_pure_softmax_rank_collapse {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (As : ℕ → ι → ι → ℝ)
    (hA1 : ∀ k i, ∑ j : ι, As k i j = 1)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hOverlap : ∀ (k : ℕ) (i₁ i₂ : ι), η ≤ ∑ j : ι, min (As k i₁ j) (As k i₂ j))
    (X : ι → H) :
    (∀ L : ℕ, attnFlow_tokenSpread (attnFlow_iteratedAttn As L X) ≤
        (1 - η) ^ L * attnFlow_tokenSpread X) ∧
      (∀ ε : ℝ, 0 < ε → ∃ L_crit : ℕ, ∀ L : ℕ, L_crit ≤ L →
        attnFlow_tokenSpread (attnFlow_iteratedAttn As L X) < ε) := by
  have hBound : ∀ L : ℕ,
      attnFlow_tokenSpread (attnFlow_iteratedAttn As L X) ≤
        (1 - η) ^ L * attnFlow_tokenSpread X := by
    intro L
    induction L with
    | zero => simp [attnFlow_iteratedAttn]
    | succ k ih =>
        have hstep := attnFlow_rowStochastic_dobrushin_contraction (As k) (hA1 k)
          (hOverlap k) (attnFlow_iteratedAttn As k X)
        have h1η : 0 ≤ 1 - η := sub_nonneg.mpr hη_le
        calc attnFlow_tokenSpread (attnFlow_iteratedAttn As (k + 1) X)
            ≤ (1 - η) * attnFlow_tokenSpread (attnFlow_iteratedAttn As k X) := hstep
          _ ≤ (1 - η) * ((1 - η) ^ k * attnFlow_tokenSpread X) :=
              mul_le_mul_of_nonneg_left ih h1η
          _ = (1 - η) ^ (k + 1) * attnFlow_tokenSpread X := by ring
  refine ⟨hBound, fun ε hε => ?_⟩
  rcases eq_or_lt_of_le (attnFlow_tokenSpread_nonneg X) with hD0 | hDpos
  · refine ⟨0, fun L _ => ?_⟩
    have hle := hBound L
    rw [← hD0, mul_zero] at hle
    exact hle.trans_lt hε
  · have hlt1 : 1 - η < 1 := by linarith
    have hnn : 0 ≤ 1 - η := sub_nonneg.mpr hη_le
    obtain ⟨L_crit, hPow⟩ := exists_pow_lt_of_lt_one (div_pos hε hDpos) hlt1
    refine ⟨L_crit, fun L hL => ?_⟩
    have hPowL : (1 - η) ^ L ≤ (1 - η) ^ L_crit := pow_le_pow_of_le_one hnn hlt1.le hL
    have hlt : (1 - η) ^ L * attnFlow_tokenSpread X < ε := by
      have h1 : (1 - η) ^ L_crit * attnFlow_tokenSpread X < ε := (lt_div_iff₀ hDpos).mp hPow
      exact (mul_le_mul_of_nonneg_right hPowL hDpos.le).trans_lt h1
    exact (hBound L).trans_lt hlt

/-- Convex-combination residual attention layer `(1 - α) • X_i + α • ∑_j A_{ij} X_j`
with mixing parameter `0 ≤ α ≤ 1/2`. -/
structure attnFlow_ResidualLayer (ι : Type*) [Fintype ι] where
  mat : ι → ι → ℝ
  mat_nonneg : ∀ i j : ι, 0 ≤ mat i j
  mat_row_sum : ∀ i : ι, ∑ j : ι, mat i j = 1
  alpha : ℝ
  alpha_nonneg : 0 ≤ alpha
  alpha_le_half : alpha ≤ 1 / 2

/-- Single residual attention block `(1 - α) • X_i + α • ∑_j A_{ij} X_j`. -/
def attnFlow_residualBlock {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (α : ℝ) (A : ι → ι → ℝ) (X : ι → H) (i : ι) : H :=
  (1 - α) • X i + α • ∑ j : ι, A i j • X j

/-- Sequential composition of residual attention layers. -/
def attnFlow_applyResidualStack {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℝ H] :
    List (attnFlow_ResidualLayer ι) → (ι → H) → (ι → H)
  | [], X => X
  | layer :: rest, X =>
      attnFlow_applyResidualStack rest (attnFlow_residualBlock layer.alpha layer.mat X)

/-- 1-step token-spread floor for a residual attention block:
`(1 - 2 * α) * diam(X) ≤ diam(residualBlock α A X)`. -/
theorem attnFlow_residualBlock_spread_lower {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (l : attnFlow_ResidualLayer ι) (X : ι → H) :
    (1 - 2 * l.alpha) * attnFlow_tokenSpread X ≤
      attnFlow_tokenSpread (attnFlow_residualBlock l.alpha l.mat X) := by
  obtain ⟨⟨i₁, i₂⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun p : ι × ι => ‖X p.1 - X p.2‖)
  have hD : attnFlow_tokenSpread X = ‖X i₁ - X i₂‖ := hmax
  let AX : ι → H := fun i => ∑ j : ι, l.mat i j • X j
  have hAX_spread : attnFlow_tokenSpread AX ≤ attnFlow_tokenSpread X := by
    have h0 : ∀ a b : ι, (0 : ℝ) ≤ ∑ j : ι, min (l.mat a j) (l.mat b j) := fun a b =>
      Finset.sum_nonneg fun j _ => le_min (l.mat_nonneg a j) (l.mat_nonneg b j)
    simpa [sub_zero, one_mul] using attnFlow_rowStochastic_dobrushin_contraction
      l.mat l.mat_row_sum h0 X
  have hAX_pair : ‖AX i₁ - AX i₂‖ ≤ attnFlow_tokenSpread X :=
    (attnFlow_norm_sub_le_tokenSpread AX i₁ i₂).trans hAX_spread
  have hdiff :
      attnFlow_residualBlock l.alpha l.mat X i₁ - attnFlow_residualBlock l.alpha l.mat X i₂ =
        (1 - l.alpha) • (X i₁ - X i₂) + l.alpha • (AX i₁ - AX i₂) := by
    unfold attnFlow_residualBlock AX
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub]
  have htri :
      ‖(1 - l.alpha) • (X i₁ - X i₂)‖ - ‖l.alpha • (AX i₁ - AX i₂)‖ ≤
        ‖attnFlow_residualBlock l.alpha l.mat X i₁ -
          attnFlow_residualBlock l.alpha l.mat X i₂‖ := by
    have hadd : (1 - l.alpha) • (X i₁ - X i₂) =
        ((1 - l.alpha) • (X i₁ - X i₂) + l.alpha • (AX i₁ - AX i₂)) -
          l.alpha • (AX i₁ - AX i₂) :=
      (add_sub_cancel_right _ _).symm
    have hn := norm_sub_le
      ((1 - l.alpha) • (X i₁ - X i₂) + l.alpha • (AX i₁ - AX i₂)) (l.alpha • (AX i₁ - AX i₂))
    rw [← hadd, ← hdiff] at hn
    linarith
  have h1α : 0 ≤ 1 - l.alpha := by linarith [l.alpha_le_half]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h1α, Real.norm_of_nonneg l.alpha_nonneg] at htri
  have hmul_AX : l.alpha * ‖AX i₁ - AX i₂‖ ≤ l.alpha * attnFlow_tokenSpread X :=
    mul_le_mul_of_nonneg_left hAX_pair l.alpha_nonneg
  have hpair_out : ‖attnFlow_residualBlock l.alpha l.mat X i₁ -
      attnFlow_residualBlock l.alpha l.mat X i₂‖ ≤
      attnFlow_tokenSpread (attnFlow_residualBlock l.alpha l.mat X) :=
    attnFlow_norm_sub_le_tokenSpread _ i₁ i₂
  rw [← hD] at htri
  have hcalc : (1 - 2 * l.alpha) * attnFlow_tokenSpread X =
      (1 - l.alpha) * attnFlow_tokenSpread X - l.alpha * attnFlow_tokenSpread X := by ring
  linarith [hcalc, htri, hmul_AX, hpair_out]

/-- Depth-`L` multiplicative token-spread lower bound for residual attention stacks. -/
theorem attnFlow_residualStack_spread_prod {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ (layers : List (attnFlow_ResidualLayer ι)) (X : ι → H),
      (layers.map (fun l => 1 - 2 * l.alpha)).prod * attnFlow_tokenSpread X ≤
        attnFlow_tokenSpread (attnFlow_applyResidualStack layers X)
  | [], X => by simp [attnFlow_applyResidualStack]
  | layer :: rest, X => by
      have hih := attnFlow_residualStack_spread_prod rest
        (attnFlow_residualBlock layer.alpha layer.mat X)
      have hstep := attnFlow_residualBlock_spread_lower layer X
      have hprod_nn : 0 ≤ (rest.map (fun l => 1 - 2 * l.alpha)).prod := by
        apply List.prod_nonneg
        intro t ht
        rcases List.mem_map.mp ht with ⟨l, _, rfl⟩
        linarith [l.alpha_le_half]
      have hprod_eq : ((layer :: rest).map (fun l => 1 - 2 * l.alpha)).prod *
            attnFlow_tokenSpread X =
          (rest.map (fun l => 1 - 2 * l.alpha)).prod *
            ((1 - 2 * layer.alpha) * attnFlow_tokenSpread X) := by
        simp only [List.map_cons, List.prod_cons]
        ring
      have hmul := mul_le_mul_of_nonneg_left hstep hprod_nn
      exact hprod_eq.trans_le (hmul.trans hih)

/-- **Residual Pass-Through Anti-Collapse (`attnFlow_residual_passthrough_preserves_spread`):**
1. Via `PassThrough.prod_one_sub_ge_one_sub_sum`, any residual attention stack with total
   mixing `∑ α_k ≤ Λ < 1/2` preserves intra-sequence token spread uniformly across all depths `L`:
   `(1 - 2Λ) * diam(X) ≤ diam(stack X)`.
2. Via `PassThrough.residualVecStack_uniform_floor`, any normed residual stack
   `vecLayers : List (PassThrough.ResidualVecLayer (ι → H))` with `∑ β_k ≤ B` preserves
   inter-sequence distinguishability `(1 - B) * ‖X - Y‖ ≤ ‖applyVecStack vecLayers X - applyVecStack vecLayers Y‖`. -/
theorem attnFlow_residual_passthrough_preserves_spread {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (layers : List (attnFlow_ResidualLayer ι)) {Λ : ℝ}
    (hSum : (layers.map (fun l => l.alpha)).sum ≤ Λ) (X : ι → H)
    (vecLayers : List (PassThrough.ResidualVecLayer (ι → H))) {Bbound : ℝ}
    (hVecSum : (vecLayers.map (fun l => l.beta)).sum ≤ Bbound) (Y : ι → H) :
    (1 - 2 * Λ) * attnFlow_tokenSpread X ≤
        attnFlow_tokenSpread (attnFlow_applyResidualStack layers X) ∧
      (1 - Bbound) * ‖X - Y‖ ≤
        ‖PassThrough.applyVecStack vecLayers X - PassThrough.applyVecStack vecLayers Y‖ := by
  refine ⟨?_, PassThrough.residualVecStack_uniform_floor vecLayers hVecSum X Y⟩
  let ws : List ℝ := layers.map (fun l => 2 * l.alpha)
  have hws : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ 1 := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨l, _, rfl⟩
    exact ⟨by linarith [l.alpha_nonneg], by linarith [l.alpha_le_half]⟩
  have hWeier := PassThrough.prod_one_sub_ge_one_sub_sum ws hws
  have hsumEq : ws.sum = 2 * (layers.map (fun l => l.alpha)).sum := by
    clear hWeier hSum hws
    induction layers with
    | nil => simp [ws]
    | cons l rest ih =>
        simp only [ws, List.map_cons, List.sum_cons] at ih ⊢
        linarith
  have hprodEq : (ws.map (fun t => 1 - t)).prod =
      (layers.map (fun l => 1 - 2 * l.alpha)).prod := by
    simp [ws, List.map_map, Function.comp_def]
  rw [hsumEq, hprodEq] at hWeier
  have hcoef : 1 - 2 * Λ ≤ (layers.map (fun l => 1 - 2 * l.alpha)).prod := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (attnFlow_tokenSpread_nonneg X)
  exact hmul.trans (attnFlow_residualStack_spread_prod layers X)

/-- Causal lower-triangular masked softmax on `Fin (n + 1)`:
row `i` attends only to keys `j` with `j.1 ≤ i.1`. -/
noncomputable def attnFlow_causalSoftmax {n : ℕ}
    (scores : Fin (n + 1) → Fin (n + 1) → ℝ) (i j : Fin (n + 1)) : ℝ :=
  if j.1 ≤ i.1 then
    Real.exp (scores i j) /
      ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => k.1 ≤ i.1), Real.exp (scores i k)
  else 0

theorem attnFlow_causalSoftmax_nonneg {n : ℕ}
    (scores : Fin (n + 1) → Fin (n + 1) → ℝ) (i j : Fin (n + 1)) :
    0 ≤ attnFlow_causalSoftmax scores i j := by
  unfold attnFlow_causalSoftmax
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun k _ => (Real.exp_pos _).le)
  · exact le_rfl

theorem attnFlow_causalSoftmax_zero_above {n : ℕ}
    (scores : Fin (n + 1) → Fin (n + 1) → ℝ) {i j : Fin (n + 1)} (hij : i.1 < j.1) :
    attnFlow_causalSoftmax scores i j = 0 := by
  unfold attnFlow_causalSoftmax
  rw [if_neg (not_le.mpr hij)]

theorem attnFlow_causalSoftmax_sum_one {n : ℕ}
    (scores : Fin (n + 1) → Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∑ j : Fin (n + 1), attnFlow_causalSoftmax scores i j = 1 := by
  let S := Finset.univ.filter (fun k : Fin (n + 1) => k.1 ≤ i.1)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
  have hden : 0 < ∑ k ∈ S, Real.exp (scores i k) :=
    Finset.sum_pos (fun k _ => Real.exp_pos _) ⟨i, hiS⟩
  have hsplit :
      (∑ j : Fin (n + 1), attnFlow_causalSoftmax scores i j) =
        ∑ j ∈ S, Real.exp (scores i j) / ∑ k ∈ S, Real.exp (scores i k) := by
    have hsf := Finset.sum_filter (p := fun j : Fin (n + 1) => j.1 ≤ i.1) (s := Finset.univ)
      (f := fun j => Real.exp (scores i j) / ∑ k ∈ S, Real.exp (scores i k))
    rw [hsf]
    refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  rw [hsplit, ← Finset.sum_div]
  exact div_self hden.ne'

/-- Bundled conclusion for the causal first-token attention-sink anchor. -/
structure attnFlow_CausalAnchorResult {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (scores : Fin (n + 1) → Fin (n + 1) → ℝ) (α : ℝ)
    (X : Fin (n + 1) → H) : Prop where
  row0_self_one : attnFlow_causalSoftmax scores 0 0 = 1
  row0_other_zero : ∀ j : Fin (n + 1), j ≠ 0 → attnFlow_causalSoftmax scores 0 j = 0
  pure_fixes_token0 : (∑ j : Fin (n + 1), attnFlow_causalSoftmax scores 0 j • X j) = X 0
  residual_fixes_token0 :
    attnFlow_residualBlock α (attnFlow_causalSoftmax scores) X 0 = X 0

/-- **Causal Lower-Triangular First-Token Attention-Sink Anchor (`attnFlow_causal_first_token_anchor`):**
Under lower-triangular causal masking, row `0` attends 100% to token `0`, and both pure causal
attention and residual causal attention leave token `0` identically fixed. -/
theorem attnFlow_causal_first_token_anchor {n : ℕ} {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] (scores : Fin (n + 1) → Fin (n + 1) → ℝ) (α : ℝ)
    (X : Fin (n + 1) → H) :
    attnFlow_CausalAnchorResult scores α X := by
  have hS0 : Finset.univ.filter (fun k : Fin (n + 1) => k.1 ≤ (0 : Fin (n + 1)).1) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.val_zero, Nat.le_zero, Fin.ext_iff]
  have h00 : attnFlow_causalSoftmax scores 0 0 = 1 := by
    unfold attnFlow_causalSoftmax
    rw [if_pos le_rfl, hS0, Finset.sum_singleton]
    exact div_self (Real.exp_pos _).ne'
  have h0j : ∀ j : Fin (n + 1), j ≠ 0 → attnFlow_causalSoftmax scores 0 j = 0 := by
    intro j hj
    exact attnFlow_causalSoftmax_zero_above scores (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj))
  have hpure : (∑ j : Fin (n + 1), attnFlow_causalSoftmax scores 0 j • X j) = X 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [h00, one_smul]
    · intro j _ hj
      rw [h0j j hj, zero_smul]
    · intro hmem
      exact absurd (Finset.mem_univ 0) hmem
  have hres : attnFlow_residualBlock α (attnFlow_causalSoftmax scores) X 0 = X 0 := by
    unfold attnFlow_residualBlock
    rw [hpure, ← add_smul, sub_add_cancel, one_smul]
  exact ⟨h00, h0j, hpure, hres⟩

/-! ## Part 4: Sharpness Walls (High-Temperature Saturation & Zero-Temperature Collapse) -/

/-- Bundled saturation & Jacobian suffocation bounds as `β → +∞` with top logit gap `δ > 0`. -/
structure attnFlow_SaturationWallResult {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℝ) (i₀ : ι) (δ : ℝ) : Prop where
  non_top_bound : ∀ {β : ℝ}, 0 ≤ β → ∀ j : ι, j ≠ i₀ →
    attnFlow_softmax (fun k => β * z k) j ≤ Real.exp (-β * δ)
  top_lower_bound : ∀ {β : ℝ}, 0 ≤ β →
    1 - ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * δ) ≤
      attnFlow_softmax (fun k => β * z k) i₀
  diag_jacobian_bound : ∀ {β : ℝ}, 0 ≤ β → ∀ j : ι,
    attnFlow_softmax (fun k => β * z k) j *
        (1 - attnFlow_softmax (fun k => β * z k) j) ≤
      ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * δ)
  top_tendsto_one :
    Tendsto (fun β : ℝ => attnFlow_softmax (fun k => β * z k) i₀) atTop (𝓝 1)
  non_top_tendsto_zero : ∀ j : ι, j ≠ i₀ →
    Tendsto (fun β : ℝ => attnFlow_softmax (fun k => β * z k) j) atTop (𝓝 0)
  jacobian_tendsto_zero : ∀ j k : ι,
    Tendsto (fun β : ℝ =>
      attnFlow_softmax (fun m => β * z m) j *
        ((if j = k then (1 : ℝ) else 0) - attnFlow_softmax (fun m => β * z m) k))
      atTop (𝓝 0)

/-- **High-Temperature Saturation & Gradient-Suffocation Wall
(`attnFlow_saturation_gradient_suffocation_wall`):**
With strict top logit gap `z j + δ ≤ z i₀` (`δ > 0`, `j ≠ i₀`), as `β → +∞`:
- non-top weights satisfy `p_j(β) ≤ exp(-β δ) → 0`,
- top weight concentrates `p_{i₀}(β) ≥ 1 - (N - 1) exp(-β δ) → 1`, and
- all softmax Jacobian entries `p_j (δ_{jk} - p_k)` vanish exponentially at rate `O(exp(-β δ))`. -/
theorem attnFlow_saturation_gradient_suffocation_wall {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (z : ι → ℝ) (i₀ : ι) {δ : ℝ} (hδ : 0 < δ)
    (hGap : ∀ j : ι, j ≠ i₀ → z j + δ ≤ z i₀) :
    attnFlow_SaturationWallResult z i₀ δ := by
  let p : ℝ → ι → ℝ := fun β j => attnFlow_softmax (fun k => β * z k) j
  have hNonTop : ∀ {β : ℝ}, 0 ≤ β → ∀ j : ι, j ≠ i₀ → p β j ≤ Real.exp (-β * δ) := by
    intro β hβ j hj
    have hZge : Real.exp (β * z i₀) ≤ ∑ k : ι, Real.exp (β * z k) :=
      Finset.single_le_sum (f := fun k => Real.exp (β * z k))
        (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)
    have hdiv : Real.exp (β * z j) / ∑ k : ι, Real.exp (β * z k) ≤
        Real.exp (β * z j) / Real.exp (β * z i₀) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) hZge
    have hexp_eq : Real.exp (β * z j) / Real.exp (β * z i₀) =
        Real.exp (β * (z j - z i₀)) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hle_gap : β * (z j - z i₀) ≤ -β * δ := by
      have hz : z j - z i₀ ≤ -δ := by linarith [hGap j hj]
      nlinarith
    exact hdiv.trans (hexp_eq.symm ▸ Real.exp_le_exp.mpr hle_gap)
  have hTop : ∀ {β : ℝ}, 0 ≤ β →
      1 - ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * δ) ≤ p β i₀ := by
    intro β hβ
    have hsum1 : ∑ j : ι, p β j = 1 := attnFlow_softmax_sum_one (fun k => β * z k)
    have hsplit : p β i₀ + ∑ j ∈ Finset.univ.erase i₀, p β j = 1 := by
      rw [← hsum1, Finset.add_sum_erase Finset.univ (p β) (Finset.mem_univ i₀)]
    have hcard : (Finset.univ.erase i₀ : Finset ι).card = Fintype.card ι - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
    have hcard_real : ((Finset.univ.erase i₀ : Finset ι).card : ℝ) =
        (Fintype.card ι : ℝ) - 1 := by
      have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
      rw [hcard, Nat.cast_sub h1, Nat.cast_one]
    have herase : ∑ j ∈ Finset.univ.erase i₀, p β j ≤
        ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * δ) := by
      calc ∑ j ∈ Finset.univ.erase i₀, p β j
          ≤ ∑ _j ∈ Finset.univ.erase i₀, Real.exp (-β * δ) :=
            Finset.sum_le_sum fun j hj => hNonTop hβ j (Finset.mem_erase.mp hj).1
        _ = ((Finset.univ.erase i₀ : Finset ι).card : ℝ) * Real.exp (-β * δ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * δ) := by rw [hcard_real]
    linarith
  have hDiag : ∀ {β : ℝ}, 0 ≤ β → ∀ j : ι,
      p β j * (1 - p β j) ≤ ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * δ) := by
    intro β hβ j
    have hp_nn : 0 ≤ p β j := attnFlow_softmax_nonneg _ j
    have hp_le : p β j ≤ 1 := attnFlow_softmax_le_one _ j
    by_cases hj : j = i₀
    · rw [hj]
      have h1 : p β i₀ * (1 - p β i₀) ≤ 1 * (1 - p β i₀) :=
        mul_le_mul_of_nonneg_right (by rw [← hj]; exact hp_le)
          (sub_nonneg.mpr (by rw [← hj]; exact hp_le))
      linarith [h1, hTop hβ]
    · have hcard2 : (2 : ℕ) ≤ Fintype.card ι := by
        have hne : ({i₀, j} : Finset ι).card ≤ Fintype.card ι := Finset.card_le_univ _
        rwa [Finset.card_pair (Ne.symm hj)] at hne
      have hcard_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard2
        linarith
      have h1 : p β j * (1 - p β j) ≤ p β j * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) hp_nn
      have h2 : p β j ≤ Real.exp (-β * δ) := hNonTop hβ j hj
      have h3 : Real.exp (-β * δ) ≤ ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * δ) :=
        le_mul_of_one_le_left (Real.exp_pos _).le hcard_ge1
      exact h1.trans (by linarith [h2, h3])
  have hExpTend : Tendsto (fun β : ℝ => Real.exp (-β * δ)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun β : ℝ => β * δ) atTop atTop :=
      tendsto_id.atTop_mul_const hδ
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul).congr fun β => ?_
    simp [neg_mul]
  have hNonTopTend : ∀ j : ι, j ≠ i₀ → Tendsto (fun β : ℝ => p β j) atTop (𝓝 0) := by
    intro j hj
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExpTend ?_ ?_
    · exact Eventually.of_forall fun β => attnFlow_softmax_nonneg _ j
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
      exact hNonTop hβ j hj
  have hTopTend : Tendsto (fun β : ℝ => p β i₀) atTop (𝓝 1) := by
    have hLowTend :
        Tendsto (fun β : ℝ => 1 - ((Fintype.card ι : ℝ) - 1) * Real.exp (-β * δ))
          atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.mul hExpTend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLowTend tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
      exact hTop hβ
    · exact Eventually.of_forall fun β => attnFlow_softmax_le_one _ i₀
  have hJacTend : ∀ j k : ι,
      Tendsto (fun β : ℝ => p β j * ((if j = k then (1 : ℝ) else 0) - p β k))
        atTop (𝓝 0) := by
    intro j k
    by_cases hj : j = i₀ <;> by_cases hk : k = i₀
    · rw [hj, hk]
      have hlim : Tendsto (fun β : ℝ => p β i₀ * ((1 : ℝ) - p β i₀))
          atTop (𝓝 (1 * (1 - 1))) :=
        hTopTend.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hTopTend)
      simpa [sub_self, mul_zero] using hlim
    · rw [hj]
      have hne : i₀ ≠ k := Ne.symm hk
      have hlim : Tendsto (fun β : ℝ => p β i₀ * ((0 : ℝ) - p β k))
          atTop (𝓝 (1 * (0 - 0))) :=
        hTopTend.mul ((tendsto_const_nhds (x := (0 : ℝ))).sub (hNonTopTend k hk))
      simpa [hne] using hlim
    · rw [hk]
      have hlim : Tendsto (fun β : ℝ => p β j * ((0 : ℝ) - p β i₀))
          atTop (𝓝 (0 * (0 - 1))) :=
        (hNonTopTend j hj).mul ((tendsto_const_nhds (x := (0 : ℝ))).sub hTopTend)
      simpa [hj] using hlim
    · have hlim :
          Tendsto (fun β : ℝ => p β j * ((if j = k then (1 : ℝ) else 0) - p β k))
            atTop (𝓝 (0 * ((if j = k then (1 : ℝ) else 0) - 0))) :=
        (hNonTopTend j hj).mul
          ((tendsto_const_nhds (x := if j = k then (1 : ℝ) else 0)).sub (hNonTopTend k hk))
      simpa [zero_mul] using hlim
  exact ⟨hNonTop, hTop, hDiag, hTopTend, hNonTopTend, hJacTend⟩

/-- Bundled conclusion for the `β = 0` uniform collapse wall. -/
structure attnFlow_UniformCollapseResult {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℝ H] (scores : ι → ι → ℝ) (X : ι → H) : Prop where
  weights_uniform : ∀ i j : ι, attnFlow_softmax (fun k => (0 : ℝ) * scores i k) j =
    (Fintype.card ι : ℝ)⁻¹
  output_eq_mean : ∀ i : ι,
    (∑ j : ι, attnFlow_softmax (fun k => (0 : ℝ) * scores i k) j • X j) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, X j
  spread_zero : ∀ [Nonempty ι],
    attnFlow_tokenSpread (fun i => ∑ j : ι, attnFlow_softmax (fun k => (0 : ℝ) * scores i k) j • X j) = 0

/-- **Zero-Temperature Uniform Collapse Wall (`attnFlow_uniform_collapse_wall`):**
At `β = 0`, softmax assigns uniform weight `1/N` across all keys, collapsing every token in
`1` step to the unweighted empirical mean `(N : ℝ)⁻¹ • ∑_j X_j` (`attnFlow_tokenSpread = 0`). -/
theorem attnFlow_uniform_collapse_wall {ι H : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (scores : ι → ι → ℝ) (X : ι → H) :
    attnFlow_UniformCollapseResult scores X := by
  have hw : ∀ i j : ι,
      attnFlow_softmax (fun k => (0 : ℝ) * scores i k) j = (Fintype.card ι : ℝ)⁻¹ := by
    intro i j
    have hfn : (fun k => (0 : ℝ) * scores i k) = fun _ => (0 : ℝ) := by
      funext k; ring
    rw [hfn, attnFlow_softmax_zero]
  have hm : ∀ i : ι,
      (∑ j : ι, attnFlow_softmax (fun k => (0 : ℝ) * scores i k) j • X j) =
        (Fintype.card ι : ℝ)⁻¹ • ∑ j : ι, X j := by
    intro i
    simp_rw [hw i, ← Finset.smul_sum]
  have hs : ∀ [Nonempty ι],
      attnFlow_tokenSpread
        (fun i => ∑ j : ι, attnFlow_softmax (fun k => (0 : ℝ) * scores i k) j • X j) = 0 := by
    intro _
    apply le_antisymm _ (attnFlow_tokenSpread_nonneg _)
    unfold attnFlow_tokenSpread
    rw [Finset.sup'_le_iff]
    rintro ⟨i₁, i₂⟩ _
    dsimp only
    rw [hm i₁, hm i₂, sub_self, norm_zero]
  exact ⟨hw, hm, hs⟩

end RealDynamics.ContinuousSoftmaxAttention
