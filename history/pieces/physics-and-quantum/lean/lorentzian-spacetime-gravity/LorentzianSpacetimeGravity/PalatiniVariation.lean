import LorentzianSpacetimeGravity.NonlinearStrongFieldAndNullCone
import Mathlib.Tactic

/-!
# Explicit Palatini Variational Principle (`LorentzianSpacetimeGravity.PalatiniVariation`)

Peels Tier B conditional assumption `hVar` (and `hMet`) out of `deser_palatini_bootstrap_eq_nonlinear_einstein`
by proving the full 4D Euler–Lagrange variational derivation directly via Mathlib `HasDerivAt`:

1. **4×4 Determinant, Inverse & `√(-det g)` Directional Derivatives:**
   - `det_curve_hasDerivAt`: general `HasDerivAt` for `(M t).det` yielding `(Matrix.adjugate (M t₀) * M').trace`.
   - `jacobi_det_directional_hasDerivAt` & `jacobi_det4_directional_deriv`: Jacobi's identity
     `deriv (fun eps => (g + eps • dg).det) 0 = g.det * (gInv * dg).trace`.
   - `nonsing_inv_curve_hasDerivAt`: `HasDerivAt` of `(M t)⁻¹` yielding `-((M t₀)⁻¹ * M' * (M t₀)⁻¹)`.
   - `sqrt_neg_det_directional_hasDerivAt`: `HasDerivAt` of `Real.sqrt (-(g + eps • dg).det)`
     yielding `(1 / 2) * Real.sqrt (-g.det) * (gInv * dg).trace`.
2. **Metric Stationarity Derives `hVar` (Nonlinear Einstein Equation):**
   - `palatiniEHDensity_metric_hasDerivAt`: directional `HasDerivAt` of `√(-det g) g^{μν} R_{μν}(Γ)`
     explicitly producing the `-(1/2) R g_{μν}` trace term from `√(-det g)` variation.
   - `palatiniTotalDensity_metric_hasDerivAt`,
     `palatini_metric_stationarity_derives_symmetrized_einstein`, and
     `palatini_metric_stationarity_derives_hVar`: stationarity under all symmetric metric
     variations `dg` derives `R_{μν} - (1/2) R g_{μν} = (8 π G) T_{μν}` without assuming `hVar`.
3. **Connection Stationarity Derives `palatiniMetricityResidual = 0` → `christoffel4`:**
   - `palatini_ricci_variation_hasDerivAt`: explicit Palatini identity `δR_{μν} = ∇_ρ δΓ^ρ_{νμ} - ∇_ν δΓ^ρ_{ρμ}`.
   - `palatini_conn_variation_ibp`: exact coordinate integration-by-parts decomposition into
     `palatiniConnDivergence` minus `palatiniConnELResidual * dGamma`.
   - `palatini_conn_stationarity_derives_metricity`: stationarity under independent torsion-free
     connection variations `dGamma` with vanishing boundary divergence derives
     `palatiniMetricityResidual = 0` and `Gamma = christoffel4`.
   - `palatini_variational_bootstrap_derives_nonlinear_einstein`: complete variational bootstrap
     deriving `Gamma = christoffel4` and `nonlinearEinstein4 = (8 π G) • T_stress` purely from
     metric + connection stationarity.
-/

namespace LorentzianSpacetimeGravity

open scoped Matrix BigOperators Topology
open Filter Real InevitableLaws

noncomputable section

/-- Pulls the innermost index of a triple `Fin 4` sum to the outside. -/
theorem sum3_pull_last {α : Type*} [AddCommMonoid α] (f : Fin 4 → Fin 4 → Fin 4 → α) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c) =
      ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, f a b c := by
  calc
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c)
        = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, f a b c :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, f a b c := Finset.sum_comm

/-- Pulls the innermost index of a quadruple `Fin 4` sum to the outside. -/
theorem sum4_pull_last {α : Type*} [AddCommMonoid α] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → α) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d) =
      ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c d := by
  calc
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
        = ∑ a : Fin 4, ∑ d : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c d :=
          Finset.sum_congr rfl fun a _ => sum3_pull_last (f a)
    _ = ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, f a b c d := Finset.sum_comm

/-- Swaps the outer pair `(a, b)` with the inner pair `(c, d)` in a quadruple `Fin 4` sum. -/
theorem sum4_swap_pairs {α : Type*} [AddCommMonoid α] (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → α) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d) =
      ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, f a b c d := by
  calc
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a b c d)
        = ∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, f a b c d :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, ∑ d : Fin 4, f a b c d := Finset.sum_comm
    _ = ∑ c : Fin 4, ∑ d : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4, f a b c d :=
          Finset.sum_congr rfl fun c _ => sum3_pull_last (fun a b d => f a b c d)

/-! ## Section 1: Determinant, Matrix Inverse & `√(-det g)` Directional Derivatives -/

/-- General curve derivative of a matrix determinant via Mathlib `HasDerivAt`:
`d/dt det(M(t))|_{t₀} = tr(adjugate(M(t₀)) * M')`. -/
theorem det_curve_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (M : ℝ → Matrix n n ℝ) (M' : Matrix n n ℝ) (t₀ : ℝ)
    (hM : ∀ i j : n, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    HasDerivAt (fun t => (M t).det) ((Matrix.adjugate (M t₀) * M').trace) t₀ := by
  have hDetFun :
      (fun t => (M t).det) =
        fun t => ∑ σ : Equiv.Perm n,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : n, M t (σ j) j := by
    ext t
    exact Matrix.det_apply' (M t)
  have hSumDeriv :
      HasDerivAt
        (fun t => ∑ σ : Equiv.Perm n,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ j : n, M t (σ j) j)
        (∑ σ : Equiv.Perm n,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ i : n, (∏ j ∈ Finset.univ.erase i, M t₀ (σ j) j) • M' (σ i) i)
        t₀ := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    refine HasDerivAt.const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ) ?_
    exact HasDerivAt.fun_finsetProd fun j _ => hM (σ j) j
  have hEqDeriv :
      (∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∑ i : n, (∏ j ∈ Finset.univ.erase i, M t₀ (σ j) j) • M' (σ i) i) =
      (Matrix.adjugate (M t₀) * M').trace := by
    have hSwap :
        (∑ σ : Equiv.Perm n,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∑ i : n, (∏ j ∈ Finset.univ.erase i, M t₀ (σ j) j) • M' (σ i) i) =
        ∑ i : n, ∑ σ : Equiv.Perm n,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (M' (σ i) i * ∏ j ∈ Finset.univ.erase i, M t₀ (σ j) j) := by
      simp_rw [smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => ?_
      ring
    rw [hSwap]
    have hColDet : ∀ i : n,
        (∑ σ : Equiv.Perm n,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (M' (σ i) i * ∏ j ∈ Finset.univ.erase i, M t₀ (σ j) j)) =
        ((M t₀).updateCol i (fun r => M' r i)).det := by
      intro i
      rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun j => ((M t₀).updateCol i (fun r => M' r i)) (σ j) j)
        (Finset.mem_univ i)]
      rw [Matrix.updateCol_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      exact (Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)).symm
    simp_rw [hColDet]
    have hCramer : ∀ i : n,
        ((M t₀).updateCol i (fun r => M' r i)).det = (Matrix.adjugate (M t₀) * M') i i := by
      intro i
      calc
        ((M t₀).updateCol i (fun r => M' r i)).det
            = Matrix.cramer (M t₀) (fun r => M' r i) i := rfl
        _ = (Matrix.adjugate (M t₀) *ᵥ (fun r => M' r i)) i := by
            rw [Matrix.cramer_eq_adjugate_mulVec]
        _ = ∑ r : n, Matrix.adjugate (M t₀) i r * M' r i := rfl
        _ = (Matrix.adjugate (M t₀) * M') i i := Matrix.mul_apply.symm
    simp_rw [hCramer]
    rfl
  rw [hDetFun]
  rwa [hEqDeriv] at hSumDeriv

/-- Auxiliary helper: if `gInv * g = 1` over a finite matrix ring on `ℝ`, then `g.det ≠ 0`,
`gInv = g⁻¹`, `g * gInv = 1`, and `Matrix.adjugate g = g.det • gInv`. -/
theorem matrix_left_inv_properties {n : Type*} [Fintype n] [DecidableEq n]
    {g gInv : Matrix n n ℝ} (hInv : gInv * g = 1) :
    g.det ≠ 0 ∧ gInv = g⁻¹ ∧ g * gInv = 1 ∧ Matrix.adjugate g = g.det • gInv := by
  have hDetMul : gInv.det * g.det = 1 := by
    rw [← Matrix.det_mul, hInv, Matrix.det_one]
  have hgDetNe : g.det ≠ 0 := right_ne_zero_of_mul_eq_one hDetMul
  have hUnit : IsUnit g.det := isUnit_iff_ne_zero.mpr hgDetNe
  have hgInvEq : gInv = g⁻¹ := (Matrix.inv_eq_left_inv hInv).symm
  have hgMulInv : g * gInv = 1 := by
    rw [hgInvEq]
    exact Matrix.mul_nonsing_inv g hUnit
  have hAdj : Matrix.adjugate g = g.det • gInv := by
    calc
      Matrix.adjugate g = Matrix.adjugate g * (1 : Matrix n n ℝ) := (Matrix.mul_one _).symm
      _ = Matrix.adjugate g * (g * gInv) := by rw [hgMulInv]
      _ = (Matrix.adjugate g * g) * gInv := (Matrix.mul_assoc _ _ _).symm
      _ = (g.det • (1 : Matrix n n ℝ)) * gInv := by rw [Matrix.adjugate_mul]
      _ = g.det • gInv := by rw [Matrix.smul_mul, Matrix.one_mul]
  exact ⟨hgDetNe, hgInvEq, hgMulInv, hAdj⟩

/-- **Jacobi's Formula (`HasDerivAt`):**
For any invertible matrix `g` (`gInv * g = 1`) and direction `dg`,
`HasDerivAt (fun eps => (g + eps • dg).det) (g.det * (gInv * dg).trace) 0`. -/
theorem jacobi_det_directional_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (g gInv dg : Matrix n n ℝ) (hInv : gInv * g = 1) :
    HasDerivAt (fun eps : ℝ => (g + eps • dg).det) (g.det * (gInv * dg).trace) 0 := by
  have hLine : ∀ i j : n, HasDerivAt (fun eps : ℝ => (g + eps • dg) i j) (dg i j) 0 := by
    intro i j
    have hFun : (fun eps : ℝ => (g + eps • dg) i j) = fun eps : ℝ => g i j + eps * dg i j := by
      ext eps
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hFun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dg i j)).const_add (g i j)
  have hDet := det_curve_hasDerivAt (fun eps : ℝ => g + eps • dg) dg 0 hLine
  dsimp only at hDet
  have hAdj := (matrix_left_inv_properties hInv).2.2.2
  have hAt0 : g + (0 : ℝ) • dg = g := by simp
  rw [hAt0, hAdj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hDet
  exact hDet

/-- **Explicit 4×4 Jacobi Determinant Directional Derivative (`jacobi_det4_directional_deriv`):**
`deriv (fun eps => (g + eps • dg).det) 0 = g.det * (gInv * dg).trace` for `SpacetimeTensor`. -/
theorem jacobi_det4_directional_deriv (g gInv dg : SpacetimeTensor)
    (hInv : ∀ lam rho : Fin 4, (∑ sig : Fin 4, gInv lam sig * g sig rho) = if lam = rho then 1 else 0) :
    deriv (fun eps : ℝ => (g + eps • dg).det) 0 = g.det * (gInv * dg).trace := by
  have hMat : gInv * g = 1 := by
    ext lam rho
    simpa [Matrix.mul_apply, Matrix.one_apply] using hInv lam rho
  exact (jacobi_det_directional_hasDerivAt g gInv dg hMat).deriv

/-- **Matrix Inverse Curve Derivative (`nonsing_inv_curve_hasDerivAt`):**
Whenever `(M t₀).det ≠ 0` and every entry of `M` has `HasDerivAt` `M'` at `t₀`,
every entry of `(M t)⁻¹` satisfies `HasDerivAt _ (-((M t₀)⁻¹ * M' * (M t₀)⁻¹) i j) t₀`. -/
theorem nonsing_inv_curve_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (M : ℝ → Matrix n n ℝ) (M' : Matrix n n ℝ) (t₀ : ℝ)
    (hDet : (M t₀).det ≠ 0)
    (hM : ∀ i j : n, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    ∀ i j : n, HasDerivAt (fun t => (M t)⁻¹ i j) (-((M t₀)⁻¹ * M' * (M t₀)⁻¹) i j) t₀ := by
  have hDetDeriv := det_curve_hasDerivAt M M' t₀ hM
  have hAdjDeriv : ∀ i j : n, DifferentiableAt ℝ (fun t => Matrix.adjugate (M t) i j) t₀ := by
    intro i j
    have hAdjFun :
        (fun t => Matrix.adjugate (M t) i j) =
          fun t => ((M t).updateRow j (Pi.single i (1 : ℝ))).det := by
      ext t
      exact Matrix.adjugate_apply (M t) i j
    rw [hAdjFun]
    refine (det_curve_hasDerivAt (fun t => (M t).updateRow j (Pi.single i (1 : ℝ)))
      (M'.updateRow j 0) t₀ ?_).differentiableAt
    intro r c
    by_cases hr : r = j
    · subst hr
      let e_i : n → ℝ := Pi.single i (1 : ℝ)
      have hConst : (fun t => ((M t).updateRow r e_i) r c) = fun _ => e_i c := by
        ext t
        rw [Matrix.updateRow_self]
      rw [hConst, Matrix.updateRow_self]
      exact hasDerivAt_const t₀ (e_i c)
    · have hEntry : (fun t => ((M t).updateRow j (Pi.single i (1 : ℝ))) r c) = fun t => M t r c := by
        ext t
        rw [Matrix.updateRow_ne hr]
      rw [hEntry, Matrix.updateRow_ne hr]
      exact hM r c
  have hInvDiff : ∀ i j : n, DifferentiableAt ℝ (fun t => (M t)⁻¹ i j) t₀ := by
    intro i j
    have hInvEntry :
        (fun t => (M t)⁻¹ i j) = fun t => ((M t).det)⁻¹ * Matrix.adjugate (M t) i j := by
      ext t
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rw [hInvEntry]
    exact (hDetDeriv.differentiableAt.inv hDet).mul (hAdjDeriv i j)
  have hDetEvNe : ∀ᶠ t in 𝓝 t₀, (M t).det ≠ 0 :=
    hDetDeriv.continuousAt.eventually_ne hDet
  let D' : Matrix n n ℝ := Matrix.of fun k b => deriv (fun t => (M t)⁻¹ k b) t₀
  have hProdZero : ∀ a b : n, (M' * (M t₀)⁻¹ + M t₀ * D') a b = 0 := by
    intro a b
    have hEvEq : ∀ᶠ t in 𝓝 t₀,
        (∑ k : n, M t a k * (M t)⁻¹ k b) = (1 : Matrix n n ℝ) a b := by
      refine hDetEvNe.mono fun t ht => ?_
      have hMul1 : M t * (M t)⁻¹ = 1 := Matrix.mul_nonsing_inv (M t) (isUnit_iff_ne_zero.mpr ht)
      simpa [Matrix.mul_apply] using congrFun (congrFun hMul1 a) b
    have hSumDeriv :
        HasDerivAt (fun t => ∑ k : n, M t a k * (M t)⁻¹ k b)
          (∑ k : n, (M' a k * (M t₀)⁻¹ k b + M t₀ a k * deriv (fun t => (M t)⁻¹ k b) t₀)) t₀ := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      exact (hM a k).mul (hInvDiff k b).hasDerivAt
    have hConstDeriv : HasDerivAt (fun _ : ℝ => (1 : Matrix n n ℝ) a b) 0 t₀ :=
      hasDerivAt_const t₀ _
    have hDeriv0 : HasDerivAt (fun t => ∑ k : n, M t a k * (M t)⁻¹ k b) 0 t₀ :=
      hConstDeriv.congr_of_eventuallyEq hEvEq
    have hEq := hSumDeriv.unique hDeriv0
    simpa [D', Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib] using hEq
  have hMatZero : M' * (M t₀)⁻¹ + M t₀ * D' = 0 := by
    ext a b
    exact hProdZero a b
  have hLeftMul : (M t₀)⁻¹ * (M' * (M t₀)⁻¹ + M t₀ * D') = 0 := by
    rw [hMatZero, Matrix.mul_zero]
  have hD'Eq : D' = -((M t₀)⁻¹ * M' * (M t₀)⁻¹) := by
    have hUnit : IsUnit (M t₀).det := isUnit_iff_ne_zero.mpr hDet
    have hExpand :
        (M t₀)⁻¹ * (M' * (M t₀)⁻¹ + M t₀ * D') =
          (M t₀)⁻¹ * M' * (M t₀)⁻¹ + D' := by
      rw [Matrix.mul_add, Matrix.mul_assoc, ← Matrix.mul_assoc (M t₀)⁻¹ (M t₀) D',
        Matrix.nonsing_inv_mul (M t₀) hUnit, Matrix.one_mul]
    rw [hExpand] at hLeftMul
    exact eq_neg_of_add_eq_zero_right hLeftMul
  intro i j
  have hd := (hInvDiff i j).hasDerivAt
  have hEntryEq : deriv (fun t => (M t)⁻¹ i j) t₀ = -((M t₀)⁻¹ * M' * (M t₀)⁻¹) i j := by
    have h0 := congrFun (congrFun hD'Eq i) j
    simpa [D', Matrix.neg_apply] using h0
  rwa [hEntryEq] at hd

/-- Curve `HasDerivAt` of `√(-det M(t))` whenever `(M t₀).det < 0`. -/
theorem sqrt_neg_det_curve_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (M : ℝ → Matrix n n ℝ) (M' : Matrix n n ℝ) (t₀ : ℝ)
    (hDetNeg : (M t₀).det < 0)
    (hM : ∀ i j : n, HasDerivAt (fun t => M t i j) (M' i j) t₀) :
    HasDerivAt (fun t => Real.sqrt (-(M t).det))
      ((1 / 2 : ℝ) * Real.sqrt (-(M t₀).det) * ((M t₀)⁻¹ * M').trace) t₀ := by
  have hDetDeriv := det_curve_hasDerivAt M M' t₀ hM
  have hNegPos : 0 < -(M t₀).det := neg_pos.mpr hDetNeg
  have hSqrt := (hDetDeriv.neg).sqrt hNegPos.ne'
  have hDetNe : (M t₀).det ≠ 0 := hDetNeg.ne
  have hUnit : IsUnit (M t₀).det := isUnit_iff_ne_zero.mpr hDetNe
  have hAdj : Matrix.adjugate (M t₀) = (M t₀).det • (M t₀)⁻¹ := by
    calc
      Matrix.adjugate (M t₀) = Matrix.adjugate (M t₀) * (1 : Matrix n n ℝ) := (Matrix.mul_one _).symm
      _ = Matrix.adjugate (M t₀) * (M t₀ * (M t₀)⁻¹) := by rw [Matrix.mul_nonsing_inv _ hUnit]
      _ = (Matrix.adjugate (M t₀) * M t₀) * (M t₀)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = ((M t₀).det • (1 : Matrix n n ℝ)) * (M t₀)⁻¹ := by rw [Matrix.adjugate_mul]
      _ = (M t₀).det • (M t₀)⁻¹ := by rw [Matrix.smul_mul, Matrix.one_mul]
  have hSqrtPos : 0 < Real.sqrt (-(M t₀).det) := Real.sqrt_pos.mpr hNegPos
  have hMulSelf : Real.sqrt (-(M t₀).det) * Real.sqrt (-(M t₀).det) = -(M t₀).det :=
    Real.mul_self_sqrt hNegPos.le
  have hEq :
      -((Matrix.adjugate (M t₀) * M').trace) / (2 * Real.sqrt (-(M t₀).det)) =
        (1 / 2 : ℝ) * Real.sqrt (-(M t₀).det) * ((M t₀)⁻¹ * M').trace := by
    have hNum :
        -((Matrix.adjugate (M t₀) * M').trace) =
          (Real.sqrt (-(M t₀).det) * Real.sqrt (-(M t₀).det)) * ((M t₀)⁻¹ * M').trace := by
      rw [hAdj, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← neg_mul, hMulSelf]
    rw [hNum]
    field_simp [hSqrtPos.ne']
  change HasDerivAt (fun t => Real.sqrt (-(M t).det))
    (-((M t₀).adjugate * M').trace / (2 * Real.sqrt (-(M t₀).det))) t₀ at hSqrt
  rw [hEq] at hSqrt
  exact hSqrt

/-- Directional `HasDerivAt` of `√(-det (g + ε dg))` at `ε = 0` for Lorentzian metrics `g.det < 0`. -/
theorem sqrt_neg_det_directional_hasDerivAt (g gInv dg : SpacetimeTensor)
    (hInv : ∀ lam rho : Fin 4, (∑ sig : Fin 4, gInv lam sig * g sig rho) = if lam = rho then 1 else 0)
    (hDetNeg : g.det < 0) :
    HasDerivAt (fun eps : ℝ => Real.sqrt (-(g + eps • dg).det))
      ((1 / 2 : ℝ) * Real.sqrt (-g.det) * (gInv * dg).trace) 0 := by
  have hMat : gInv * g = 1 := by
    ext lam rho
    simpa [Matrix.mul_apply, Matrix.one_apply] using hInv lam rho
  have hgInvEq := (matrix_left_inv_properties hMat).2.1
  have hLine : ∀ i j : Fin 4, HasDerivAt (fun eps : ℝ => (g + eps • dg) i j) (dg i j) 0 := by
    intro i j
    have hFun : (fun eps : ℝ => (g + eps • dg) i j) = fun eps : ℝ => g i j + eps * dg i j := by
      ext eps
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hFun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dg i j)).const_add (g i j)
  have hS := sqrt_neg_det_curve_hasDerivAt (fun eps : ℝ => g + eps • dg) dg 0 (by simpa using hDetNeg) hLine
  dsimp only at hS
  have hAt0 : g + (0 : ℝ) • dg = g := by simp
  rw [hAt0, ← hgInvEq] at hS
  exact hS

/-! ## Section 2: Palatini Einstein–Hilbert Metric Variation Deriving `hVar` -/

/-- Palatini Einstein–Hilbert Lagrangian density `√(-det g) * ∑_{μ,ν} g^{μν} R_{μν}(Γ)`. -/
def palatiniEHDensity (g R_conn : SpacetimeTensor) : ℝ :=
  Real.sqrt (-g.det) * ∑ μ : Fin 4, ∑ ν : Fin 4, g⁻¹ μ ν * R_conn μ ν

/-- Total Palatini + matter Lagrangian density `(1 / (16 π G)) * L_EH(g, R) + L_matter(g)`. -/
def palatiniTotalDensity (G : ℝ) (matterDensity : SpacetimeTensor → ℝ)
    (g R_conn : SpacetimeTensor) : ℝ :=
  (1 / (16 * Real.pi * G)) * palatiniEHDensity g R_conn + matterDensity g

/-- Standard Hilbert variational definition of the stress-energy tensor `T_stress`:
`δ L_matter / δ g_{αβ} = (1 / 2) √(-det g) (g⁻¹ T g⁻¹)^{αβ}`. -/
def HasHilbertStressEnergy (g gInv T_stress : SpacetimeTensor)
    (matterDensity : SpacetimeTensor → ℝ) : Prop :=
  ∀ dg : SpacetimeTensor, (∀ μ ν : Fin 4, dg μ ν = dg ν μ) →
    HasDerivAt (fun eps : ℝ => matterDensity (g + eps • dg))
      ((1 / 2 : ℝ) * Real.sqrt (-g.det) *
        ∑ α : Fin 4, ∑ β : Fin 4, (gInv * T_stress * gInv) α β * dg α β) 0

/-- Symmetry of a matrix inverse when the matrix is symmetric. -/
theorem symm_inv_of_left_inv {n : Type*} [Fintype n] [DecidableEq n]
    {g gInv : Matrix n n ℝ} (hgSymm : ∀ μ ν : n, g μ ν = g ν μ)
    (hInv : gInv * g = 1) (μ ν : n) :
    gInv μ ν = gInv ν μ := by
  have hgT : gᵀ = g := by
    ext a b
    exact hgSymm b a
  have hgInvEq := (matrix_left_inv_properties hInv).2.1
  have hgInvT : gInvᵀ = gInv := by
    rw [hgInvEq, Matrix.transpose_nonsing_inv, hgT]
  exact congrFun (congrFun hgInvT ν) μ

/-- **Exact Metric Variation of the Palatini Einstein–Hilbert Density (`palatiniEHDensity_metric_hasDerivAt`):**
Via `HasDerivAt` of `√(-det g)` and `g⁻¹`, varying `g ↦ g + ε dg` at `ε = 0` yields the exact
Einstein-tensor contraction `-(g⁻¹ (R - (1/2) R_scalar g) g⁻¹)^{αβ} dg_{αβ}`, with the `-(1/2) g_{αβ} R`
term generated directly by the `√(-det g)` determinant variation. -/
theorem palatiniEHDensity_metric_hasDerivAt (g gInv dg R_conn : SpacetimeTensor)
    (hgSymm : ∀ μ ν : Fin 4, g μ ν = g ν μ)
    (hInv : ∀ lam rho : Fin 4, (∑ sig : Fin 4, gInv lam sig * g sig rho) = if lam = rho then 1 else 0)
    (hDetNeg : g.det < 0) :
    HasDerivAt (fun eps : ℝ => palatiniEHDensity (g + eps • dg) R_conn)
      (-(Real.sqrt (-g.det) *
        ∑ α : Fin 4, ∑ β : Fin 4,
          (gInv * (R_conn - ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, gInv a b * R_conn a b) • g) * gInv) α β *
            dg α β)) 0 := by
  have hMat : gInv * g = 1 := by
    ext lam rho
    simpa [Matrix.mul_apply, Matrix.one_apply] using hInv lam rho
  have hProps := matrix_left_inv_properties hMat
  have hgDetNe := hProps.1
  have hgInvEq := hProps.2.1
  have hgInvSymm : ∀ μ ν : Fin 4, gInv μ ν = gInv ν μ := symm_inv_of_left_inv hgSymm hMat
  have hLine : ∀ i j : Fin 4, HasDerivAt (fun eps : ℝ => (g + eps • dg) i j) (dg i j) 0 := by
    intro i j
    have hFun : (fun eps : ℝ => (g + eps • dg) i j) = fun eps : ℝ => g i j + eps * dg i j := by
      ext eps
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hFun]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dg i j)).const_add (g i j)
  have hSqrt := sqrt_neg_det_directional_hasDerivAt g gInv dg hInv hDetNeg
  have hInvCurve := nonsing_inv_curve_hasDerivAt (fun eps : ℝ => g + eps • dg) dg 0
    (by simpa using hgDetNe) hLine
  have hAt0 : g + (0 : ℝ) • dg = g := by simp
  have hTraceDeriv :
      HasDerivAt (fun eps : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4, (g + eps • dg)⁻¹ μ ν * R_conn μ ν)
        (∑ μ : Fin 4, ∑ ν : Fin 4, -(gInv * dg * gInv) μ ν * R_conn μ ν) 0 := by
    refine HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => ?_
    have hEnt := hInvCurve μ ν
    dsimp only at hEnt
    rw [hAt0, ← hgInvEq] at hEnt
    exact hEnt.mul_const (R_conn μ ν)
  have hMul := hSqrt.mul hTraceDeriv
  have hTraceAt0 :
      (∑ μ : Fin 4, ∑ ν : Fin 4, (g + (0 : ℝ) • dg)⁻¹ μ ν * R_conn μ ν) =
        ∑ a : Fin 4, ∑ b : Fin 4, gInv a b * R_conn a b := by
    rw [hAt0, ← hgInvEq]
  have hSqrtAt0 : Real.sqrt (-(g + (0 : ℝ) • dg).det) = Real.sqrt (-g.det) := by
    rw [hAt0]
  rw [hTraceAt0, hSqrtAt0] at hMul
  let Rscal := ∑ a : Fin 4, ∑ b : Fin 4, gInv a b * R_conn a b
  have hTerm1 :
      (gInv * dg).trace = ∑ α : Fin 4, ∑ β : Fin 4, gInv α β * dg α β := by
    change (∑ α : Fin 4, (gInv * dg) α α) = ∑ α : Fin 4, ∑ β : Fin 4, gInv α β * dg α β
    simp_rw [Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hgInvSymm β α]
  have hTerm2 :
      (∑ μ : Fin 4, ∑ ν : Fin 4, -(gInv * dg * gInv) μ ν * R_conn μ ν) =
        -(∑ α : Fin 4, ∑ β : Fin 4, (gInv * R_conn * gInv) α β * dg α β) := by
    have hExpand :
        (∑ μ : Fin 4, ∑ ν : Fin 4, -(gInv * dg * gInv) μ ν * R_conn μ ν) =
          -(∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
            gInv μ α * dg α β * gInv β ν * R_conn μ ν) := by
      simp_rw [neg_mul, Finset.sum_neg_distrib, Matrix.mul_apply, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]
    rw [hExpand]
    congr 1
    calc
      (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          gInv μ α * dg α β * gInv β ν * R_conn μ ν)
          = ∑ α : Fin 4, ∑ β : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              gInv α μ * R_conn μ ν * gInv ν β * dg α β := by
            rw [sum4_swap_pairs]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
              Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
            rw [hgInvSymm μ α, hgInvSymm β ν]
            ring
      _ = ∑ α : Fin 4, ∑ β : Fin 4, (gInv * R_conn * gInv) α β * dg α β := by
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
            simp only [Matrix.mul_apply, Finset.sum_mul]
            exact Finset.sum_comm
  have hEinExpand :
      (gInv * (R_conn - ((1 / 2 : ℝ) * Rscal) • g) * gInv) =
        gInv * R_conn * gInv - ((1 / 2 : ℝ) * Rscal) • gInv := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hMat, Matrix.one_mul]
  have hDerivEq :
      (1 / 2 : ℝ) * Real.sqrt (-g.det) * (gInv * dg).trace * Rscal +
        Real.sqrt (-g.det) * (∑ μ : Fin 4, ∑ ν : Fin 4, -(gInv * dg * gInv) μ ν * R_conn μ ν) =
      -(Real.sqrt (-g.det) *
        ∑ α : Fin 4, ∑ β : Fin 4,
          (gInv * (R_conn - ((1 / 2 : ℝ) * Rscal) • g) * gInv) α β * dg α β) := by
    rw [hTerm1, hTerm2, hEinExpand]
    have hAlg :
        (1 / 2 : ℝ) * Real.sqrt (-g.det) * (∑ α : Fin 4, ∑ β : Fin 4, gInv α β * dg α β) * Rscal +
          Real.sqrt (-g.det) * -(∑ α : Fin 4, ∑ β : Fin 4, (gInv * R_conn * gInv) α β * dg α β) =
        -(Real.sqrt (-g.det) *
          ∑ α : Fin 4, ∑ β : Fin 4,
            ((gInv * R_conn * gInv - ((1 / 2 : ℝ) * Rscal) • gInv) α β) * dg α β) := by
      simp_rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      ring
    exact hAlg
  change HasDerivAt (fun eps : ℝ => palatiniEHDensity (g + eps • dg) R_conn) _ 0
  have hDens :
      (fun eps : ℝ => palatiniEHDensity (g + eps • dg) R_conn) =
        fun eps : ℝ => Real.sqrt (-(g + eps • dg).det) *
          ∑ μ : Fin 4, ∑ ν : Fin 4, (g + eps • dg)⁻¹ μ ν * R_conn μ ν := rfl
  rw [hDens, ← hDerivEq]
  convert hMul using 1

/-- **Total Palatini + Matter Directional Variation (`palatiniTotalDensity_metric_hasDerivAt`):**
Under `HasHilbertStressEnergy`, the total action variation at `ε = 0` contracts the nonlinear
Einstein residual `R_conn - (1/2) R g - 8 π G T_stress` against `dg`. -/
theorem palatiniTotalDensity_metric_hasDerivAt (G : ℝ) (matterDensity : SpacetimeTensor → ℝ)
    (g gInv dg R_conn T_stress : SpacetimeTensor)
    (hG : G ≠ 0)
    (hgSymm : ∀ μ ν : Fin 4, g μ ν = g ν μ)
    (hInv : ∀ lam rho : Fin 4, (∑ sig : Fin 4, gInv lam sig * g sig rho) = if lam = rho then 1 else 0)
    (hDetNeg : g.det < 0)
    (hdgSymm : ∀ μ ν : Fin 4, dg μ ν = dg ν μ)
    (hMatter : HasHilbertStressEnergy g gInv T_stress matterDensity) :
    HasDerivAt (fun eps : ℝ => palatiniTotalDensity G matterDensity (g + eps • dg) R_conn)
      (-(1 / (16 * Real.pi * G)) * Real.sqrt (-g.det) *
        ∑ α : Fin 4, ∑ β : Fin 4,
          (gInv * (R_conn - ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, gInv a b * R_conn a b) • g -
            (8 * Real.pi * G) • T_stress) * gInv) α β * dg α β) 0 := by
  have hEH := (palatiniEHDensity_metric_hasDerivAt g gInv dg R_conn hgSymm hInv hDetNeg).const_mul
    (1 / (16 * Real.pi * G))
  have hMat := hMatter dg hdgSymm
  have hSum := hEH.add hMat
  have hPiG : 16 * Real.pi * G ≠ 0 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    positivity
  have hEq :
      (1 / (16 * Real.pi * G)) *
        (-(Real.sqrt (-g.det) *
          ∑ α : Fin 4, ∑ β : Fin 4,
            (gInv * (R_conn - ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, gInv a b * R_conn a b) • g) *
              gInv) α β * dg α β)) +
        (1 / 2 : ℝ) * Real.sqrt (-g.det) *
          ∑ α : Fin 4, ∑ β : Fin 4, (gInv * T_stress * gInv) α β * dg α β =
      -(1 / (16 * Real.pi * G)) * Real.sqrt (-g.det) *
        ∑ α : Fin 4, ∑ β : Fin 4,
          (gInv * (R_conn - ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, gInv a b * R_conn a b) • g -
            (8 * Real.pi * G) • T_stress) * gInv) α β * dg α β := by
    have hDist :
        (gInv * (R_conn - ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, gInv a b * R_conn a b) • g -
            (8 * Real.pi * G) • T_stress) * gInv) =
          gInv * (R_conn - ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, gInv a b * R_conn a b) • g) * gInv -
            (8 * Real.pi * G) • (gInv * T_stress * gInv) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hDist]
    simp_rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
      mul_assoc, ← Finset.mul_sum]
    field_simp [hPiG]
    ring
  change HasDerivAt (fun eps : ℝ => palatiniTotalDensity G matterDensity (g + eps • dg) R_conn) _ 0
  rw [hEq] at hSum
  exact hSum

/-- **Metric Stationarity Derives Symmetrized Einstein Tensor (`palatini_metric_stationarity_derives_symmetrized_einstein`):**
Without assuming symmetry of `R_conn` or `T_stress`, stationarity of `palatiniTotalDensity`
under arbitrary symmetric metric variations `dg` derives `E μ ν + E ν μ = 0` for the Einstein residual
`E = R_conn - (1/2) R g - 8 π G T_stress`. -/
theorem palatini_metric_stationarity_derives_symmetrized_einstein
    (G : ℝ) (matterDensity : SpacetimeTensor → ℝ)
    (g gInv R_conn T_stress : SpacetimeTensor)
    (hG : G ≠ 0)
    (hgSymm : ∀ μ ν : Fin 4, g μ ν = g ν μ)
    (hInv : ∀ lam rho : Fin 4, (∑ sig : Fin 4, gInv lam sig * g sig rho) = if lam = rho then 1 else 0)
    (hDetNeg : g.det < 0)
    (hMatter : HasHilbertStressEnergy g gInv T_stress matterDensity)
    (hStat : ∀ dg : SpacetimeTensor, (∀ μ ν : Fin 4, dg μ ν = dg ν μ) →
      deriv (fun eps : ℝ => palatiniTotalDensity G matterDensity (g + eps • dg) R_conn) 0 = 0) :
    let E := R_conn - ((1 / 2 : ℝ) * ∑ a : Fin 4, ∑ b : Fin 4, gInv a b * R_conn a b) • g -
      (8 * Real.pi * G) • T_stress
    ∀ μ ν : Fin 4, E μ ν + E ν μ = 0 := by
  intro E
  let F : SpacetimeTensor := gInv * E * gInv
  have hMat : gInv * g = 1 := by
    ext lam rho
    simpa [Matrix.mul_apply, Matrix.one_apply] using hInv lam rho
  have hProps := matrix_left_inv_properties hMat
  have hgMulInv := hProps.2.2.1
  have hgInvSymm : ∀ μ ν : Fin 4, gInv μ ν = gInv ν μ := symm_inv_of_left_inv hgSymm hMat
  have hNegPos : 0 < -g.det := neg_pos.mpr hDetNeg
  have hSqrtNe : Real.sqrt (-g.det) ≠ 0 := (Real.sqrt_pos.mpr hNegPos).ne'
  have hPiG : 16 * Real.pi * G ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  have hPrefNe : -(1 / (16 * Real.pi * G)) * Real.sqrt (-g.det) ≠ 0 := by
    exact mul_ne_zero (neg_ne_zero.mpr (one_div_ne_zero hPiG)) hSqrtNe
  have hFContract : ∀ dg : SpacetimeTensor, (∀ μ ν : Fin 4, dg μ ν = dg ν μ) →
      (∑ α : Fin 4, ∑ β : Fin 4, F α β * dg α β) = 0 := by
    intro dg hdgSymm
    have hd := (palatiniTotalDensity_metric_hasDerivAt G matterDensity g gInv dg R_conn T_stress
      hG hgSymm hInv hDetNeg hdgSymm hMatter).deriv
    rw [hStat dg hdgSymm] at hd
    exact (mul_eq_zero.mp hd.symm).resolve_left hPrefNe
  have hFSymmZero : ∀ α₀ β₀ : Fin 4, F α₀ β₀ + F β₀ α₀ = 0 := by
    intro α₀ β₀
    let dgBasis : SpacetimeTensor :=
      Matrix.of fun α β => (if α = α₀ ∧ β = β₀ then 1 else 0) + (if α = β₀ ∧ β = α₀ then 1 else 0)
    have hSymmBasis : ∀ μ ν : Fin 4, dgBasis μ ν = dgBasis ν μ := by
      intro μ ν
      dsimp [dgBasis]
      rw [add_comm]
      congr 1
      · by_cases h : μ = β₀ ∧ ν = α₀
        · simp [h]
        · simp [h, show ¬ (ν = α₀ ∧ μ = β₀) from fun h' => h ⟨h'.2, h'.1⟩]
      · by_cases h : μ = α₀ ∧ ν = β₀
        · simp [h]
        · simp [h, show ¬ (ν = β₀ ∧ μ = α₀) from fun h' => h ⟨h'.2, h'.1⟩]
    have hZero := hFContract dgBasis hSymmBasis
    have hEval : (∑ α : Fin 4, ∑ β : Fin 4, F α β * dgBasis α β) = F α₀ β₀ + F β₀ α₀ := by
      dsimp [dgBasis]
      simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : (∑ α : Fin 4, ∑ β : Fin 4, F α β * (if α = α₀ ∧ β = β₀ then (1 : ℝ) else 0)) = F α₀ β₀ := by
        rw [Finset.sum_eq_single α₀]
        · rw [Finset.sum_eq_single β₀]
          · simp
          · intro β _ hne; simp [hne]
          · intro hAbs; exact False.elim (hAbs (Finset.mem_univ β₀))
        · intro α _ hne; simp [hne]
        · intro hAbs; exact False.elim (hAbs (Finset.mem_univ α₀))
      have h2 : (∑ α : Fin 4, ∑ β : Fin 4, F α β * (if α = β₀ ∧ β = α₀ then (1 : ℝ) else 0)) = F β₀ α₀ := by
        rw [Finset.sum_eq_single β₀]
        · rw [Finset.sum_eq_single α₀]
          · simp
          · intro β _ hne; simp [hne]
          · intro hAbs; exact False.elim (hAbs (Finset.mem_univ α₀))
        · intro α _ hne; simp [hne]
        · intro hAbs; exact False.elim (hAbs (Finset.mem_univ β₀))
      rw [h1, h2]
    linarith
  have hFFt : F + Fᵀ = 0 := by
    ext α₀ β₀
    simpa [Matrix.add_apply, Matrix.transpose_apply] using hFSymmZero α₀ β₀
  have hgInvT : gInvᵀ = gInv := by
    ext a b
    exact hgInvSymm b a
  have hConjugate : g * (F + Fᵀ) * g = E + Eᵀ := by
    have h1 : g * F * g = E := by
      calc
        g * F * g = g * (gInv * E * gInv) * g := rfl
        _ = (g * gInv) * E * (gInv * g) := by simp [Matrix.mul_assoc]
        _ = 1 * E * 1 := by rw [hgMulInv, hMat]
        _ = E := by rw [Matrix.one_mul, Matrix.mul_one]
    have h2 : g * Fᵀ * g = Eᵀ := by
      have hFT : Fᵀ = gInv * Eᵀ * gInv := by
        dsimp [F]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, hgInvT, Matrix.mul_assoc]
      rw [hFT]
      calc
        g * (gInv * Eᵀ * gInv) * g = (g * gInv) * Eᵀ * (gInv * g) := by simp [Matrix.mul_assoc]
        _ = 1 * Eᵀ * 1 := by rw [hgMulInv, hMat]
        _ = Eᵀ := by rw [Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
  have hEEt : E + Eᵀ = 0 := by
    rw [← hConjugate, hFFt, Matrix.mul_zero, Matrix.zero_mul]
  intro μ ν
  simpa [Matrix.add_apply, Matrix.transpose_apply] using congrFun (congrFun hEEt μ) ν

/-- **Metric Stationarity Derives `hVar` (`palatini_metric_stationarity_derives_hVar`):**
When `R_conn` and `T_stress` are symmetric, stationarity of `palatiniTotalDensity` under arbitrary
symmetric metric variations `dg` derives the exact nonlinear Einstein field equation `hVar`
(removing `hVar` as an assumed hypothesis in `deser_palatini_bootstrap_eq_nonlinear_einstein`). -/
theorem palatini_metric_stationarity_derives_hVar
    (G : ℝ) (matterDensity : SpacetimeTensor → ℝ)
    (g gInv R_conn T_stress : SpacetimeTensor)
    (hG : G ≠ 0)
    (hgSymm : ∀ μ ν : Fin 4, g μ ν = g ν μ)
    (hInv : ∀ lam rho : Fin 4, (∑ sig : Fin 4, gInv lam sig * g sig rho) = if lam = rho then 1 else 0)
    (hDetNeg : g.det < 0)
    (hRSymm : ∀ μ ν : Fin 4, R_conn μ ν = R_conn ν μ)
    (hTSymm : ∀ μ ν : Fin 4, T_stress μ ν = T_stress ν μ)
    (hMatter : HasHilbertStressEnergy g gInv T_stress matterDensity)
    (hStat : ∀ dg : SpacetimeTensor, (∀ μ ν : Fin 4, dg μ ν = dg ν μ) →
      deriv (fun eps : ℝ => palatiniTotalDensity G matterDensity (g + eps • dg) R_conn) 0 = 0)
    (μ ν : Fin 4) :
    R_conn μ ν - (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, gInv a b * R_conn a b) * g μ ν =
      (8 * Real.pi * G) * T_stress μ ν := by
  have hSym := palatini_metric_stationarity_derives_symmetrized_einstein G matterDensity
    g gInv R_conn T_stress hG hgSymm hInv hDetNeg hMatter hStat μ ν
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at hSym
  rw [hRSymm ν μ, hgSymm ν μ, hTSymm ν μ] at hSym
  linarith

/-! ## Section 3: Connection Stationarity Derives `palatiniMetricityResidual = 0` → `christoffel4` -/

/-- Ricci tensor `R_{μν}(Γ)` of an independent connection `Γ` (matching `hR_conn` in
`deser_palatini_bootstrap_eq_nonlinear_einstein`). -/
def connRicci4 (Gamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ rho : Fin 4, (coordDeriv4 (fun y => Gamma y rho ν μ) rho x -
    coordDeriv4 (fun y => Gamma y rho rho μ) ν x +
    ∑ lam : Fin 4, (Gamma x rho rho lam * Gamma x lam ν μ -
      Gamma x rho ν lam * Gamma x lam rho μ))

/-- Covariant derivative `∇_α A^ρ_{μν}` of a `(1,2)`-tensor `A` with respect to `Γ`. -/
def connCovDeriv12 (Gamma A : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (α rho μ ν : Fin 4) : ℝ :=
  coordDeriv4 (fun y => A y rho μ ν) α x +
  ∑ lam : Fin 4,
    (Gamma x rho α lam * A x lam μ ν -
     Gamma x lam α μ * A x rho lam ν -
     Gamma x lam α ν * A x rho μ lam)

/-- **Palatini Identity (`palatini_ricci_variation_hasDerivAt`):**
For a torsion-free connection `Γ`, the directional `HasDerivAt` of `R_{μν}(Γ + ε δΓ)` at `ε = 0`
equals `∑_ρ (∇_ρ δΓ^ρ_{νμ} - ∇_ν δΓ^ρ_{ρμ})`. -/
theorem palatini_ricci_variation_hasDerivAt
    (Gamma dGamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (hGammaSymm : ∀ (y : Fin 4 → ℝ) (rho μ ν : Fin 4), Gamma y rho μ ν = Gamma y rho ν μ)
    (hGammaDiff : ∀ α rho μ ν : Fin 4,
      DifferentiableAt ℝ (fun t => Gamma (Function.update x α t) rho μ ν) (x α))
    (hdGammaDiff : ∀ α rho μ ν : Fin 4,
      DifferentiableAt ℝ (fun t => dGamma (Function.update x α t) rho μ ν) (x α))
    (μ ν : Fin 4) :
    HasDerivAt
      (fun eps : ℝ => connRicci4 (fun y r a b => Gamma y r a b + eps * dGamma y r a b) x μ ν)
      (∑ rho : Fin 4,
        (connCovDeriv12 Gamma dGamma x rho rho ν μ -
          connCovDeriv12 Gamma dGamma x ν rho rho μ)) 0 := by
  have hCoordLin : ∀ (α r a b : Fin 4) (eps : ℝ),
      coordDeriv4 (fun y => Gamma y r a b + eps * dGamma y r a b) α x =
        coordDeriv4 (fun y => Gamma y r a b) α x + eps * coordDeriv4 (fun y => dGamma y r a b) α x := by
    intro α r a b eps
    unfold coordDeriv4
    have h1 := (hGammaDiff α r a b).hasDerivAt
    have h2 := (hdGammaDiff α r a b).hasDerivAt.const_mul eps
    simpa [h1.deriv, h2.deriv] using (h1.add h2).deriv
  have hFun :
      (fun eps : ℝ => connRicci4 (fun y r a b => Gamma y r a b + eps * dGamma y r a b) x μ ν) =
        fun eps : ℝ => ∑ rho : Fin 4,
          ((coordDeriv4 (fun y => Gamma y rho ν μ) rho x +
              eps * coordDeriv4 (fun y => dGamma y rho ν μ) rho x) -
           (coordDeriv4 (fun y => Gamma y rho rho μ) ν x +
              eps * coordDeriv4 (fun y => dGamma y rho rho μ) ν x) +
           ∑ lam : Fin 4,
             ((Gamma x rho rho lam + eps * dGamma x rho rho lam) *
                (Gamma x lam ν μ + eps * dGamma x lam ν μ) -
              (Gamma x rho ν lam + eps * dGamma x rho ν lam) *
                (Gamma x lam rho μ + eps * dGamma x lam rho μ))) := by
    ext eps
    unfold connRicci4
    refine Finset.sum_congr rfl fun rho _ => ?_
    rw [hCoordLin rho rho ν μ eps, hCoordLin ν rho rho μ eps]
  rw [hFun]
  have hTermDeriv : ∀ rho : Fin 4,
      HasDerivAt
        (fun eps : ℝ =>
          (coordDeriv4 (fun y => Gamma y rho ν μ) rho x +
              eps * coordDeriv4 (fun y => dGamma y rho ν μ) rho x) -
           (coordDeriv4 (fun y => Gamma y rho rho μ) ν x +
              eps * coordDeriv4 (fun y => dGamma y rho rho μ) ν x) +
           ∑ lam : Fin 4,
             ((Gamma x rho rho lam + eps * dGamma x rho rho lam) *
                (Gamma x lam ν μ + eps * dGamma x lam ν μ) -
              (Gamma x rho ν lam + eps * dGamma x rho ν lam) *
                (Gamma x lam rho μ + eps * dGamma x lam rho μ)))
        (coordDeriv4 (fun y => dGamma y rho ν μ) rho x -
         coordDeriv4 (fun y => dGamma y rho rho μ) ν x +
         ∑ lam : Fin 4,
           (dGamma x rho rho lam * Gamma x lam ν μ + Gamma x rho rho lam * dGamma x lam ν μ -
            (dGamma x rho ν lam * Gamma x lam rho μ + Gamma x rho ν lam * dGamma x lam rho μ))) 0 := by
    intro rho
    have hd1 : HasDerivAt
        (fun eps : ℝ => coordDeriv4 (fun y => Gamma y rho ν μ) rho x +
          eps * coordDeriv4 (fun y => dGamma y rho ν μ) rho x)
        (coordDeriv4 (fun y => dGamma y rho ν μ) rho x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (coordDeriv4 (fun y => dGamma y rho ν μ) rho x)).const_add
        (coordDeriv4 (fun y => Gamma y rho ν μ) rho x)
    have hd2 : HasDerivAt
        (fun eps : ℝ => coordDeriv4 (fun y => Gamma y rho rho μ) ν x +
          eps * coordDeriv4 (fun y => dGamma y rho rho μ) ν x)
        (coordDeriv4 (fun y => dGamma y rho rho μ) ν x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
        (coordDeriv4 (fun y => dGamma y rho rho μ) ν x)).const_add
        (coordDeriv4 (fun y => Gamma y rho rho μ) ν x)
    have hdQ : HasDerivAt
        (fun eps : ℝ => ∑ lam : Fin 4,
          ((Gamma x rho rho lam + eps * dGamma x rho rho lam) *
             (Gamma x lam ν μ + eps * dGamma x lam ν μ) -
           (Gamma x rho ν lam + eps * dGamma x rho ν lam) *
             (Gamma x lam rho μ + eps * dGamma x lam rho μ)))
        (∑ lam : Fin 4,
          (dGamma x rho rho lam * Gamma x lam ν μ + Gamma x rho rho lam * dGamma x lam ν μ -
           (dGamma x rho ν lam * Gamma x lam rho μ + Gamma x rho ν lam * dGamma x lam rho μ))) 0 := by
      refine HasDerivAt.fun_sum fun lam _ => ?_
      have ha1 : HasDerivAt (fun eps : ℝ => Gamma x rho rho lam + eps * dGamma x rho rho lam)
          (dGamma x rho rho lam) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dGamma x rho rho lam)).const_add
          (Gamma x rho rho lam)
      have ha2 : HasDerivAt (fun eps : ℝ => Gamma x lam ν μ + eps * dGamma x lam ν μ)
          (dGamma x lam ν μ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dGamma x lam ν μ)).const_add
          (Gamma x lam ν μ)
      have hb1 : HasDerivAt (fun eps : ℝ => Gamma x rho ν lam + eps * dGamma x rho ν lam)
          (dGamma x rho ν lam) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dGamma x rho ν lam)).const_add
          (Gamma x rho ν lam)
      have hb2 : HasDerivAt (fun eps : ℝ => Gamma x lam rho μ + eps * dGamma x lam rho μ)
          (dGamma x lam rho μ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dGamma x lam rho μ)).const_add
          (Gamma x lam rho μ)
      have hMulA := ha1.mul ha2
      have hMulB := hb1.mul hb2
      simpa using hMulA.sub hMulB
    exact (hd1.sub hd2).add hdQ
  have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun rho _ => hTermDeriv rho
  have hPalEq :
      (∑ rho : Fin 4,
        (coordDeriv4 (fun y => dGamma y rho ν μ) rho x -
         coordDeriv4 (fun y => dGamma y rho rho μ) ν x +
         ∑ lam : Fin 4,
           (dGamma x rho rho lam * Gamma x lam ν μ + Gamma x rho rho lam * dGamma x lam ν μ -
            (dGamma x rho ν lam * Gamma x lam rho μ + Gamma x rho ν lam * dGamma x lam rho μ)))) =
      ∑ rho : Fin 4,
        (connCovDeriv12 Gamma dGamma x rho rho ν μ -
          connCovDeriv12 Gamma dGamma x ν rho rho μ) := by
    unfold connCovDeriv12
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hCancelTorsion :
        (∑ rho : Fin 4, ∑ lam : Fin 4, Gamma x lam ν rho * dGamma x rho lam μ) =
          ∑ rho : Fin 4, ∑ lam : Fin 4, Gamma x lam rho ν * dGamma x rho lam μ := by
      refine Finset.sum_congr rfl fun rho _ => Finset.sum_congr rfl fun lam _ => ?_
      rw [hGammaSymm x lam ν rho]
    have hSwap2 :
        (∑ rho : Fin 4, ∑ lam : Fin 4, dGamma x rho rho lam * Gamma x lam ν μ) =
          ∑ rho : Fin 4, ∑ lam : Fin 4, Gamma x lam ν μ * dGamma x rho rho lam :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hSwap3 :
        (∑ rho : Fin 4, ∑ lam : Fin 4, dGamma x rho ν lam * Gamma x lam rho μ) =
          ∑ rho : Fin 4, ∑ lam : Fin 4, Gamma x lam rho μ * dGamma x rho ν lam :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hSwap2, hSwap3, hCancelTorsion]
    ring
  rw [hPalEq] at hSum
  exact hSum

/-- Densitized inverse metric `P^{μν}(y) = √(-det g(y)) (g(y))⁻¹_{μν}`. -/
def palatiniMetricDensity (g : MetricField4) (y : Fin 4 → ℝ) : SpacetimeTensor :=
  Real.sqrt (-(g y).det) • (g y)⁻¹

/-- Coordinate derivative of `palatiniMetricDensity g` along axis `α` at `x`. -/
theorem palatiniMetricDensity_coordDeriv (g gInv : MetricField4) (x : Fin 4 → ℝ)
    (hInv : ∀ lam rho : Fin 4, (∑ sig : Fin 4, gInv x lam sig * g x sig rho) = if lam = rho then 1 else 0)
    (hDetNeg : (g x).det < 0)
    (α : Fin 4)
    (hgDiff : ∀ μ ν : Fin 4,
      DifferentiableAt ℝ (fun t => g (Function.update x α t) μ ν) (x α))
    (μ ν : Fin 4) :
    HasDerivAt (fun t => palatiniMetricDensity g (Function.update x α t) μ ν)
      (Real.sqrt (-(g x).det) *
        ((1 / 2 : ℝ) * (gInv x * Matrix.of (metricPartial4 g α · · x)).trace * gInv x μ ν -
          (gInv x * Matrix.of (metricPartial4 g α · · x) * gInv x) μ ν)) (x α) := by
  have hMat : gInv x * g x = 1 := by
    ext lam rho
    simpa [Matrix.mul_apply, Matrix.one_apply] using hInv lam rho
  have hProps := matrix_left_inv_properties hMat
  have hgDetNe := hProps.1
  have hgInvEq := hProps.2.1
  let M' : SpacetimeTensor := Matrix.of (metricPartial4 g α · · x)
  have hCurve : ∀ i j : Fin 4,
      HasDerivAt (fun t => g (Function.update x α t) i j) (M' i j) (x α) := by
    intro i j
    exact (hgDiff i j).hasDerivAt
  have hSqrt := sqrt_neg_det_curve_hasDerivAt (fun t => g (Function.update x α t)) M' (x α)
    (by simpa [Function.update_eq_self] using hDetNeg) hCurve
  have hInvC := nonsing_inv_curve_hasDerivAt (fun t => g (Function.update x α t)) M' (x α)
    (by simpa [Function.update_eq_self] using hgDetNe) hCurve μ ν
  have hAtX : g (Function.update x α (x α)) = g x := by simp [Function.update_eq_self]
  dsimp only at hSqrt
  rw [hAtX, ← hgInvEq] at hSqrt hInvC
  have hProd := hSqrt.mul hInvC
  rw [hAtX, ← hgInvEq] at hProd
  have hFun :
      (fun t => palatiniMetricDensity g (Function.update x α t) μ ν) =
        fun t => Real.sqrt (-(g (Function.update x α t)).det) *
          (g (Function.update x α t))⁻¹ μ ν := by
    ext t
    simp [palatiniMetricDensity, Matrix.smul_apply, smul_eq_mul]
  have hEq :
      (1 / 2 : ℝ) * Real.sqrt (-(g x).det) * (gInv x * M').trace * gInv x μ ν +
        Real.sqrt (-(g x).det) * (-(gInv x * M' * gInv x) μ ν) =
      Real.sqrt (-(g x).det) *
        ((1 / 2 : ℝ) * (gInv x * M').trace * gInv x μ ν - (gInv x * M' * gInv x) μ ν) := by
    ring
  rw [hFun, ← hEq]
  convert hProd using 1

/-- Coordinate divergence term arising from integration by parts of `P^{μν} δR_{μν}`. -/
def palatiniConnDivergence (P : (Fin 4 → ℝ) → SpacetimeTensor)
    (dGamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  ∑ rho : Fin 4, coordDeriv4 (fun y => ∑ μ : Fin 4, ∑ ν : Fin 4, P y μ ν * dGamma y rho ν μ) rho x -
  ∑ ν : Fin 4, coordDeriv4 (fun y => ∑ μ : Fin 4, ∑ rho : Fin 4, P y μ ν * dGamma y rho rho μ) ν x

/-- Covariant derivative of the tensor density `P^{μν}` with respect to `Γ`. -/
def palatiniDensityCovDeriv (P : (Fin 4 → ℝ) → SpacetimeTensor)
    (Gamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (rho μ ν : Fin 4) : ℝ :=
  coordDeriv4 (fun y => P y μ ν) rho x +
  ∑ lam : Fin 4,
    (Gamma x μ rho lam * P x lam ν +
     Gamma x ν rho lam * P x μ lam -
     Gamma x lam lam rho * P x μ ν)

/-- Euler–Lagrange connection residual multiplying `δΓ^ρ_{μν}` after integration by parts. -/
def palatiniConnELResidual (P : (Fin 4 → ℝ) → SpacetimeTensor)
    (Gamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (x : Fin 4 → ℝ) (rho μ ν : Fin 4) : ℝ :=
  palatiniDensityCovDeriv P Gamma x rho μ ν -
  (1 / 2 : ℝ) *
    ((if rho = μ then ∑ lam : Fin 4, palatiniDensityCovDeriv P Gamma x lam lam ν else 0) +
     (if rho = ν then ∑ lam : Fin 4, palatiniDensityCovDeriv P Gamma x lam lam μ else 0))

/-- **Exact Integration-by-Parts Identity for Connection Variation (`palatini_conn_variation_ibp`):**
The directional `HasDerivAt` of `∑_{μ,ν} P^{μν} R_{μν}(Γ + ε δΓ)` at `ε = 0` splits identically
into `palatiniConnDivergence P dGamma x - ∑_{ρ,μ,ν} palatiniConnELResidual P Gamma x ρ μ ν * δΓ^ρ_{μν}`. -/
theorem palatini_conn_variation_ibp (P : (Fin 4 → ℝ) → SpacetimeTensor)
    (Gamma dGamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (hPSymm : ∀ (y : Fin 4 → ℝ) (μ ν : Fin 4), P y μ ν = P y ν μ)
    (hPDiff : ∀ α μ ν : Fin 4,
      DifferentiableAt ℝ (fun t => P (Function.update x α t) μ ν) (x α))
    (hGammaSymm : ∀ (y : Fin 4 → ℝ) (rho μ ν : Fin 4), Gamma y rho μ ν = Gamma y rho ν μ)
    (hGammaDiff : ∀ α rho μ ν : Fin 4,
      DifferentiableAt ℝ (fun t => Gamma (Function.update x α t) rho μ ν) (x α))
    (hdGammaSymm : ∀ (y : Fin 4 → ℝ) (rho μ ν : Fin 4), dGamma y rho μ ν = dGamma y rho ν μ)
    (hdGammaDiff : ∀ α rho μ ν : Fin 4,
      DifferentiableAt ℝ (fun t => dGamma (Function.update x α t) rho μ ν) (x α)) :
    HasDerivAt
      (fun eps : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
        P x μ ν * connRicci4 (fun y r a b => Gamma y r a b + eps * dGamma y r a b) x μ ν)
      (palatiniConnDivergence P dGamma x -
        ∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          palatiniConnELResidual P Gamma x rho μ ν * dGamma x rho μ ν) 0 := by
  have hRich := HasDerivAt.fun_sum (u := Finset.univ) fun μ _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun ν _ =>
      (palatini_ricci_variation_hasDerivAt Gamma dGamma x hGammaSymm hGammaDiff hdGammaDiff μ ν).const_mul
        (P x μ ν)
  have hDiv1 : ∀ rho : Fin 4,
      coordDeriv4 (fun y => ∑ μ : Fin 4, ∑ ν : Fin 4, P y μ ν * dGamma y rho ν μ) rho x =
        ∑ μ : Fin 4, ∑ ν : Fin 4,
          (coordDeriv4 (fun y => P y μ ν) rho x * dGamma x rho ν μ +
            P x μ ν * coordDeriv4 (fun y => dGamma y rho ν μ) rho x) := by
    intro rho
    unfold coordDeriv4
    have hD : ∀ μ ν : Fin 4,
        HasDerivAt (fun t => P (Function.update x rho t) μ ν * dGamma (Function.update x rho t) rho ν μ)
          (coordDeriv4 (fun y => P y μ ν) rho x * dGamma x rho ν μ +
            P x μ ν * coordDeriv4 (fun y => dGamma y rho ν μ) rho x) (x rho) := by
      intro μ ν
      have hp := (hPDiff rho μ ν).hasDerivAt
      have hd := (hdGammaDiff rho rho ν μ).hasDerivAt
      simpa [coordDeriv4, Function.update_eq_self] using hp.mul hd
    exact (HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => hD μ ν).deriv
  have hDiv2 : ∀ ν : Fin 4,
      coordDeriv4 (fun y => ∑ μ : Fin 4, ∑ rho : Fin 4, P y μ ν * dGamma y rho rho μ) ν x =
        ∑ μ : Fin 4, ∑ rho : Fin 4,
          (coordDeriv4 (fun y => P y μ ν) ν x * dGamma x rho rho μ +
            P x μ ν * coordDeriv4 (fun y => dGamma y rho rho μ) ν x) := by
    intro ν
    unfold coordDeriv4
    have hD : ∀ μ rho : Fin 4,
        HasDerivAt (fun t => P (Function.update x ν t) μ ν * dGamma (Function.update x ν t) rho rho μ)
          (coordDeriv4 (fun y => P y μ ν) ν x * dGamma x rho rho μ +
            P x μ ν * coordDeriv4 (fun y => dGamma y rho rho μ) ν x) (x ν) := by
      intro μ rho
      have hp := (hPDiff ν μ ν).hasDerivAt
      have hd := (hdGammaDiff ν rho rho μ).hasDerivAt
      simpa [coordDeriv4, Function.update_eq_self] using hp.mul hd
    exact (HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun rho _ => hD μ rho).deriv
  have hRHS :
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        P x μ ν * ∑ rho : Fin 4,
          (connCovDeriv12 Gamma dGamma x rho rho ν μ -
            connCovDeriv12 Gamma dGamma x ν rho rho μ)) =
      palatiniConnDivergence P dGamma x -
        ∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          palatiniConnELResidual P Gamma x rho μ ν * dGamma x rho μ ν := by
    unfold palatiniConnDivergence palatiniConnELResidual palatiniDensityCovDeriv connCovDeriv12
    simp_rw [hDiv1, hDiv2]
    have hPartA :
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          coordDeriv4 (fun y => P y μ ν) rho x * dGamma x rho ν μ) =
        ∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          coordDeriv4 (fun y => P y μ ν) rho x * dGamma x rho μ ν := by
      refine Finset.sum_congr rfl fun rho _ => Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => ?_
      rw [hdGammaSymm x rho ν μ]
    have hTraceHalf : ∀ (V : Fin 4 → ℝ),
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (1 / 2 : ℝ) * ((if rho = μ then V ν else 0) + (if rho = ν then V μ else 0)) *
            dGamma x rho μ ν) =
        ∑ α : Fin 4, V α * ∑ rho : Fin 4, dGamma x rho rho α := by
      intro V
      have h1 :
          (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (if rho = μ then V ν else 0) * dGamma x rho μ ν) =
          ∑ α : Fin 4, V α * ∑ rho : Fin 4, dGamma x rho rho α := by
        have hStep :
            (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (if rho = μ then V ν else 0) * dGamma x rho μ ν) =
            ∑ rho : Fin 4, ∑ ν : Fin 4, V ν * dGamma x rho rho ν := by
          refine Finset.sum_congr rfl fun rho _ => ?_
          rw [Finset.sum_eq_single rho]
          · simp
          · intro μ _ hne
            simp [hne.symm]
          · intro hAbs
            exact False.elim (hAbs (Finset.mem_univ rho))
        rw [hStep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]
      have h2 :
          (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (if rho = ν then V μ else 0) * dGamma x rho μ ν) =
          ∑ α : Fin 4, V α * ∑ rho : Fin 4, dGamma x rho rho α := by
        have hStep :
            (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (if rho = ν then V μ else 0) * dGamma x rho μ ν) =
            ∑ rho : Fin 4, ∑ μ : Fin 4, V μ * dGamma x rho rho μ := by
          refine Finset.sum_congr rfl fun rho _ => Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_eq_single rho]
          · simp [hdGammaSymm x rho μ rho]
          · intro ν _ hne
            simp [hne.symm]
          · intro hAbs
            exact False.elim (hAbs (Finset.mem_univ rho))
        rw [hStep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
      simp_rw [mul_add, add_mul, mul_assoc]
      simp_rw [Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
      rw [h1, h2]
      ring
    let V : Fin 4 → ℝ := fun α =>
      ∑ lam : Fin 4, (coordDeriv4 (fun y => P y lam α) lam x +
        ∑ sig : Fin 4,
          (Gamma x lam lam sig * P x sig α + Gamma x α lam sig * P x lam sig -
            Gamma x sig sig lam * P x lam α))
    have hVSimp : ∀ α : Fin 4,
        V α = ∑ lam : Fin 4, coordDeriv4 (fun y => P y lam α) lam x +
          ∑ μ : Fin 4, ∑ ν : Fin 4, Gamma x α μ ν * P x μ ν := by
      intro α
      dsimp [V]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hCancel :
          (∑ lam : Fin 4, ∑ sig : Fin 4, Gamma x lam lam sig * P x sig α) =
            ∑ lam : Fin 4, ∑ sig : Fin 4, Gamma x sig sig lam * P x lam α := by
        rw [Finset.sum_comm]
      rw [hCancel]
      ring
    have hELSplit :
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((coordDeriv4 (fun y => P y μ ν) rho x +
            ∑ lam : Fin 4,
              (Gamma x μ rho lam * P x lam ν + Gamma x ν rho lam * P x μ lam -
                Gamma x lam lam rho * P x μ ν)) -
           (1 / 2 : ℝ) *
             ((if rho = μ then V ν else 0) + (if rho = ν then V μ else 0))) *
            dGamma x rho μ ν) =
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          coordDeriv4 (fun y => P y μ ν) rho x * dGamma x rho μ ν) +
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4,
          (Gamma x μ rho lam * P x lam ν + Gamma x ν rho lam * P x μ lam -
            Gamma x lam lam rho * P x μ ν) * dGamma x rho μ ν) -
        ∑ α : Fin 4, V α * ∑ rho : Fin 4, dGamma x rho rho α := by
      simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul]
      rw [hTraceHalf V]
    have hVMatch :
        (∑ α : Fin 4, V α * ∑ rho : Fin 4, dGamma x rho rho α) =
          (∑ ν : Fin 4, ∑ μ : Fin 4, ∑ rho : Fin 4,
            coordDeriv4 (fun y => P y μ ν) ν x * dGamma x rho rho μ) +
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (Gamma x α μ ν * P x μ ν) * ∑ rho : Fin 4, dGamma x rho rho α) := by
      simp_rw [hVSimp, add_mul, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun rho _ => ?_
        have hP : (fun y => P y ν μ) = fun y => P y μ ν := funext fun y => hPSymm y ν μ
        rw [hP]
      · refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_mul]
    have hLHSExpand :
        (∑ μ : Fin 4, ∑ ν : Fin 4, P x μ ν * ∑ rho : Fin 4,
          ((coordDeriv4 (fun y => dGamma y rho ν μ) rho x +
            ∑ lam : Fin 4, (Gamma x rho rho lam * dGamma x lam ν μ -
              Gamma x lam rho ν * dGamma x rho lam μ -
              Gamma x lam rho μ * dGamma x rho ν lam)) -
           (coordDeriv4 (fun y => dGamma y rho rho μ) ν x +
            ∑ lam : Fin 4, (Gamma x rho ν lam * dGamma x lam rho μ -
              Gamma x lam ν rho * dGamma x rho lam μ -
              Gamma x lam ν μ * dGamma x rho rho lam)))) =
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          P x μ ν * coordDeriv4 (fun y => dGamma y rho ν μ) rho x) -
        (∑ ν : Fin 4, ∑ μ : Fin 4, ∑ rho : Fin 4,
          P x μ ν * coordDeriv4 (fun y => dGamma y rho rho μ) ν x) +
        (∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (Gamma x α μ ν * P x μ ν) * ∑ rho : Fin 4, dGamma x rho rho α) -
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4,
          (Gamma x μ rho lam * P x lam ν + Gamma x ν rho lam * P x μ lam -
            Gamma x lam lam rho * P x μ ν) * dGamma x rho μ ν) := by
      have hLHS1 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, P x μ ν * ∑ rho : Fin 4,
            coordDeriv4 (fun y => dGamma y rho ν μ) rho x) =
          ∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            P x μ ν * coordDeriv4 (fun y => dGamma y rho ν μ) rho x := by
        simp_rw [Finset.mul_sum]
        exact sum3_pull_last _
      have hLHS2 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, P x μ ν * ∑ rho : Fin 4,
            coordDeriv4 (fun y => dGamma y rho rho μ) ν x) =
          ∑ ν : Fin 4, ∑ μ : Fin 4, ∑ rho : Fin 4,
            P x μ ν * coordDeriv4 (fun y => dGamma y rho rho μ) ν x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      have hCancelT :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x lam rho ν * dGamma x rho lam μ)) =
          ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x lam ν rho * dGamma x rho lam μ) := by
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun rho _ => Finset.sum_congr rfl fun lam _ => ?_
        rw [hGammaSymm x lam rho ν]
      have hQ1 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x lam ν μ * dGamma x rho rho lam)) =
          ∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (Gamma x α μ ν * P x μ ν) * ∑ rho : Fin 4, dGamma x rho rho α := by
        have hReorder :
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
              P x μ ν * (Gamma x lam ν μ * dGamma x rho rho lam)) =
            ∑ lam : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (Gamma x lam μ ν * P x μ ν) * ∑ rho : Fin 4, dGamma x rho rho lam := by
          rw [sum4_pull_last]
          refine Finset.sum_congr rfl fun lam _ => ?_
          refine Finset.sum_congr rfl fun μ _ => ?_
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun rho _ => ?_
          rw [hGammaSymm x lam ν μ]
          ring
        exact hReorder
      have hQ2 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x rho rho lam * dGamma x lam ν μ)) =
          ∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4,
            (Gamma x lam lam rho * P x μ ν) * dGamma x rho μ ν := by
        rw [sum4_pull_last]
        refine Finset.sum_congr rfl fun rho' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ' _ => Finset.sum_congr rfl fun ν' _ =>
          Finset.sum_congr rfl fun lam' _ => ?_
        rw [hPSymm x ν' μ']
        ring
      have hQ3 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x lam rho μ * dGamma x rho ν lam)) =
          ∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4,
            (Gamma x ν rho lam * P x μ lam) * dGamma x rho μ ν := by
        have hSwap :
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
              P x μ ν * (Gamma x lam rho μ * dGamma x rho ν lam)) =
            ∑ rho : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4, ∑ μ : Fin 4,
              (Gamma x lam rho μ * P x μ ν) * dGamma x rho ν lam := by
          rw [sum4_swap_pairs]
          refine Finset.sum_congr rfl fun rho _ => ?_
          rw [sum3_pull_last]
          refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun lam _ =>
            Finset.sum_congr rfl fun μ _ => by ring
        rw [hSwap]
        refine Finset.sum_congr rfl fun rho _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun lam _ => ?_
        rw [hPSymm x lam μ]
      have hQ4 :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x rho ν lam * dGamma x lam rho μ)) =
          ∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4,
            (Gamma x μ rho lam * P x lam ν) * dGamma x rho μ ν := by
        have hSwap :
            (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
              P x μ ν * (Gamma x rho ν lam * dGamma x lam rho μ)) =
            ∑ lam : Fin 4, ∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (Gamma x rho ν lam * P x μ ν) * dGamma x lam rho μ := by
          rw [sum4_pull_last]
          refine Finset.sum_congr rfl fun lam _ => ?_
          rw [sum3_pull_last]
          refine Finset.sum_congr rfl fun rho _ => Finset.sum_congr rfl fun μ _ =>
            Finset.sum_congr rfl fun ν _ => by ring
        rw [hSwap]
        refine Finset.sum_congr rfl fun rho _ => Finset.sum_congr rfl fun μ _ =>
          Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun lam _ => ?_
        rw [hGammaSymm x μ lam rho, hPSymm x ν lam]
      have hSplitOuter :
          (∑ μ : Fin 4, ∑ ν : Fin 4, P x μ ν * ∑ rho : Fin 4,
            ((coordDeriv4 (fun y => dGamma y rho ν μ) rho x +
              ∑ lam : Fin 4, (Gamma x rho rho lam * dGamma x lam ν μ -
                Gamma x lam rho ν * dGamma x rho lam μ -
                Gamma x lam rho μ * dGamma x rho ν lam)) -
             (coordDeriv4 (fun y => dGamma y rho rho μ) ν x +
              ∑ lam : Fin 4, (Gamma x rho ν lam * dGamma x lam rho μ -
                Gamma x lam ν rho * dGamma x rho lam μ -
                Gamma x lam ν μ * dGamma x rho rho lam)))) =
          (∑ μ : Fin 4, ∑ ν : Fin 4, P x μ ν * ∑ rho : Fin 4,
            coordDeriv4 (fun y => dGamma y rho ν μ) rho x) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x rho rho lam * dGamma x lam ν μ -
              Gamma x lam rho ν * dGamma x rho lam μ -
              Gamma x lam rho μ * dGamma x rho ν lam)) -
          ((∑ μ : Fin 4, ∑ ν : Fin 4, P x μ ν * ∑ rho : Fin 4,
            coordDeriv4 (fun y => dGamma y rho rho μ) ν x) +
           (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x rho ν lam * dGamma x lam rho μ -
              Gamma x lam ν rho * dGamma x rho lam μ -
              Gamma x lam ν μ * dGamma x rho rho lam))) := by
        simp only [Finset.mul_sum, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hQuadExpand :
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x rho rho lam * dGamma x lam ν μ -
              Gamma x lam rho ν * dGamma x rho lam μ -
              Gamma x lam rho μ * dGamma x rho ν lam)) -
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x rho ν lam * dGamma x lam rho μ -
              Gamma x lam ν rho * dGamma x rho lam μ -
              Gamma x lam ν μ * dGamma x rho rho lam)) =
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (Gamma x α μ ν * P x μ ν) * ∑ rho : Fin 4, dGamma x rho rho α) -
          (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4,
            (Gamma x μ rho lam * P x lam ν + Gamma x ν rho lam * P x μ lam -
              Gamma x lam lam rho * P x μ ν) * dGamma x rho μ ν) := by
        simp only [mul_sub, Finset.sum_sub_distrib]
        rw [hCancelT, hQ1, hQ2, hQ3, hQ4]
        simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        ring
      rw [hSplitOuter, hLHS1, hLHS2]
      calc
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          P x μ ν * coordDeriv4 (fun y => dGamma y rho ν μ) rho x) +
          (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x rho rho lam * dGamma x lam ν μ -
              Gamma x lam rho ν * dGamma x rho lam μ -
              Gamma x lam rho μ * dGamma x rho ν lam)) -
          ((∑ ν : Fin 4, ∑ μ : Fin 4, ∑ rho : Fin 4,
            P x μ ν * coordDeriv4 (fun y => dGamma y rho rho μ) ν x) +
           (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
            P x μ ν * (Gamma x rho ν lam * dGamma x lam rho μ -
              Gamma x lam ν rho * dGamma x rho lam μ -
              Gamma x lam ν μ * dGamma x rho rho lam)))
            = (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
                P x μ ν * coordDeriv4 (fun y => dGamma y rho ν μ) rho x) -
              (∑ ν : Fin 4, ∑ μ : Fin 4, ∑ rho : Fin 4,
                P x μ ν * coordDeriv4 (fun y => dGamma y rho rho μ) ν x) +
              ((∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
                P x μ ν * (Gamma x rho rho lam * dGamma x lam ν μ -
                  Gamma x lam rho ν * dGamma x rho lam μ -
                  Gamma x lam rho μ * dGamma x rho ν lam)) -
               (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ rho : Fin 4, ∑ lam : Fin 4,
                P x μ ν * (Gamma x rho ν lam * dGamma x lam rho μ -
                  Gamma x lam ν rho * dGamma x rho lam μ -
                  Gamma x lam ν μ * dGamma x rho rho lam))) := by ring
        _ = (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              P x μ ν * coordDeriv4 (fun y => dGamma y rho ν μ) rho x) -
            (∑ ν : Fin 4, ∑ μ : Fin 4, ∑ rho : Fin 4,
              P x μ ν * coordDeriv4 (fun y => dGamma y rho rho μ) ν x) +
            (∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
              (Gamma x α μ ν * P x μ ν) * ∑ rho : Fin 4, dGamma x rho rho α) -
            (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4,
              (Gamma x μ rho lam * P x lam ν + Gamma x ν rho lam * P x μ lam -
                Gamma x lam lam rho * P x μ ν) * dGamma x rho μ ν) := by
          rw [hQuadExpand]
          ring
    rw [hLHSExpand]
    have hEL :
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (coordDeriv4 (fun y => P y μ ν) rho x +
            ∑ lam : Fin 4,
              (Gamma x μ rho lam * P x lam ν + Gamma x ν rho lam * P x μ lam -
                Gamma x lam lam rho * P x μ ν) -
           (1 / 2 : ℝ) *
             ((if rho = μ then V ν else 0) + (if rho = ν then V μ else 0))) *
            dGamma x rho μ ν) =
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          coordDeriv4 (fun y => P y μ ν) rho x * dGamma x rho μ ν) +
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4,
          (Gamma x μ rho lam * P x lam ν + Gamma x ν rho lam * P x μ lam -
            Gamma x lam lam rho * P x μ ν) * dGamma x rho μ ν) -
        ((∑ ν : Fin 4, ∑ μ : Fin 4, ∑ rho : Fin 4,
            coordDeriv4 (fun y => P y μ ν) ν x * dGamma x rho rho μ) +
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (Gamma x α μ ν * P x μ ν) * ∑ rho : Fin 4, dGamma x rho rho α)) := by
      rw [hELSplit, hVMatch]
    have hEL' :
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          (coordDeriv4 (fun y => P y μ ν) rho x +
            ∑ lam : Fin 4,
              (Gamma x μ rho lam * P x lam ν + Gamma x ν rho lam * P x μ lam -
                Gamma x lam lam rho * P x μ ν) -
           (1 / 2 : ℝ) *
             ((if rho = μ then ∑ lam : Fin 4, (coordDeriv4 (fun y => P y lam ν) lam x +
                 ∑ x_1 : Fin 4, (Gamma x lam lam x_1 * P x x_1 ν + Gamma x ν lam x_1 * P x lam x_1 -
                   Gamma x x_1 x_1 lam * P x lam ν)) else 0) +
              (if rho = ν then ∑ lam : Fin 4, (coordDeriv4 (fun y => P y lam μ) lam x +
                 ∑ x_1 : Fin 4, (Gamma x lam lam x_1 * P x x_1 μ + Gamma x μ lam x_1 * P x lam x_1 -
                   Gamma x x_1 x_1 lam * P x lam μ)) else 0))) *
            dGamma x rho μ ν) =
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          coordDeriv4 (fun y => P y μ ν) rho x * dGamma x rho μ ν) +
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ lam : Fin 4,
          (Gamma x μ rho lam * P x lam ν + Gamma x ν rho lam * P x μ lam -
            Gamma x lam lam rho * P x μ ν) * dGamma x rho μ ν) -
        ((∑ ν : Fin 4, ∑ μ : Fin 4, ∑ rho : Fin 4,
            coordDeriv4 (fun y => P y μ ν) ν x * dGamma x rho rho μ) +
          (∑ α : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
            (Gamma x α μ ν * P x μ ν) * ∑ rho : Fin 4, dGamma x rho rho α)) := hEL
    rw [hEL']
    simp only [Finset.sum_add_distrib]
    rw [hPartA]
    ring
  rw [hRHS] at hRich
  exact hRich

/-- **Connection Stationarity Derives Metricity & Unique Christoffel (`palatini_conn_stationarity_derives_metricity`):**
Stationarity of the Palatini Einstein–Hilbert density under all differentiable torsion-free
connection variations `dGamma` with vanishing coordinate divergence derives
`palatiniMetricityResidual = 0` and uniquely locks `Gamma x = christoffel4 g gInv x`. -/
theorem palatini_conn_stationarity_derives_metricity
    (g gInv : MetricField4) (Gamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (hgSymm : ∀ (y : Fin 4 → ℝ) (μ ν : Fin 4), g y μ ν = g y ν μ)
    (hInv : ∀ lam rho : Fin 4, (∑ sig : Fin 4, gInv x lam sig * g x sig rho) = if lam = rho then 1 else 0)
    (hDetNeg : (g x).det < 0)
    (hgDiff : ∀ α μ ν : Fin 4,
      DifferentiableAt ℝ (fun t => g (Function.update x α t) μ ν) (x α))
    (hGammaSymm : ∀ (y : Fin 4 → ℝ) (rho μ ν : Fin 4), Gamma y rho μ ν = Gamma y rho ν μ)
    (hGammaDiff : ∀ α rho μ ν : Fin 4,
      DifferentiableAt ℝ (fun t => Gamma (Function.update x α t) rho μ ν) (x α))
    (hConnStat : ∀ dGamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ (y : Fin 4 → ℝ) (rho μ ν : Fin 4), dGamma y rho μ ν = dGamma y rho ν μ) →
      (∀ α rho μ ν : Fin 4,
        DifferentiableAt ℝ (fun t => dGamma (Function.update x α t) rho μ ν) (x α)) →
      palatiniConnDivergence (palatiniMetricDensity g) dGamma x = 0 →
      deriv (fun eps : ℝ =>
        palatiniEHDensity (g x)
          (Matrix.of (connRicci4 (fun y r a b => Gamma y r a b + eps * dGamma y r a b) x))) 0 = 0) :
    (∀ lam μ ν : Fin 4,
      palatiniMetricityResidual (g x) (Gamma x)
        (fun a => Matrix.of (metricPartial4 g a · · x)) lam μ ν = 0) ∧
    (∀ lam μ ν : Fin 4, Gamma x lam μ ν = christoffel4 g gInv x lam μ ν) := by
  let P := palatiniMetricDensity g
  have hMat : gInv x * g x = 1 := by
    ext lam rho
    simpa [Matrix.mul_apply, Matrix.one_apply] using hInv lam rho
  have hProps := matrix_left_inv_properties hMat
  have hgInvEq := hProps.2.1
  have hgMulInv := hProps.2.2.1
  have hgInvSymm : ∀ μ ν : Fin 4, gInv x μ ν = gInv x ν μ :=
    symm_inv_of_left_inv (hgSymm x) hMat
  have hPSymm : ∀ (y : Fin 4 → ℝ) (μ ν : Fin 4), P y μ ν = P y ν μ := by
    intro y μ ν
    simp only [P, palatiniMetricDensity, Matrix.smul_apply, smul_eq_mul]
    congr 1
    have hT : (g y)ᵀ = g y := by
      ext a b; exact hgSymm y b a
    have hInvT : ((g y)⁻¹)ᵀ = (g y)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hT]
    exact congrFun (congrFun hInvT ν) μ
  have hPDiff : ∀ α μ ν : Fin 4,
      DifferentiableAt ℝ (fun t => P (Function.update x α t) μ ν) (x α) := by
    intro α μ ν
    exact (palatiniMetricDensity_coordDeriv g gInv x hInv hDetNeg α (hgDiff α) μ ν).differentiableAt
  have hNegPos : 0 < -(g x).det := neg_pos.mpr hDetNeg
  have hSqrtPos : 0 < Real.sqrt (-(g x).det) := Real.sqrt_pos.mpr hNegPos
  have hSqrtNe : Real.sqrt (-(g x).det) ≠ 0 := hSqrtPos.ne'
  have hTracePg : (∑ μ : Fin 4, ∑ ν : Fin 4, P x μ ν * g x ν μ) = 4 * Real.sqrt (-(g x).det) := by
    have hPmul : ∀ μ ν : Fin 4, P x μ ν = Real.sqrt (-(g x).det) * gInv x μ ν := by
      intro μ ν
      simp [P, palatiniMetricDensity, Matrix.smul_apply, smul_eq_mul, ← hgInvEq]
    simp_rw [hPmul, mul_assoc, ← Finset.mul_sum]
    have hSum : (∑ μ : Fin 4, ∑ ν : Fin 4, gInv x μ ν * g x ν μ) = 4 := by
      have hDiag : ∀ μ : Fin 4, (∑ ν : Fin 4, gInv x μ ν * g x ν μ) = 1 := by
        intro μ
        simpa using hInv μ μ
      simp [hDiag]
    rw [hSum]
    ring
  have hELContract : ∀ dGamma0 : Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ rho μ ν : Fin 4, dGamma0 rho μ ν = dGamma0 rho ν μ) →
      (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
        palatiniConnELResidual P Gamma x rho μ ν * dGamma0 rho μ ν) = 0 := by
    intro dGamma0 hd0Symm
    let A := palatiniConnDivergence P (fun _ r a b => dGamma0 r a b) x
    let c : ℝ := -A / (12 * Real.sqrt (-(g x).det))
    let dGamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun y r a b => dGamma0 r a b + c * (y r - x r) * g x a b
    have hdSymm : ∀ (y : Fin 4 → ℝ) (rho μ ν : Fin 4), dGamma y rho μ ν = dGamma y rho ν μ := by
      intro y rho μ ν
      dsimp [dGamma]
      rw [hd0Symm rho μ ν, hgSymm x μ ν]
    have hdDiff : ∀ α rho μ ν : Fin 4,
        DifferentiableAt ℝ (fun t => dGamma (Function.update x α t) rho μ ν) (x α) := by
      intro α rho μ ν
      by_cases h : α = rho
      · subst h
        have hFun : (fun t => dGamma (Function.update x α t) α μ ν) =
            fun t => dGamma0 α μ ν + c * (t - x α) * g x μ ν := by
          ext t
          simp [dGamma]
        rw [hFun]
        exact (((differentiableAt_id.sub_const (x α)).const_mul c).mul_const (g x μ ν)).const_add _
      · have hFun : (fun t => dGamma (Function.update x α t) rho μ ν) =
            fun _ => dGamma0 rho μ ν := by
          ext t
          simp [dGamma, Function.update_of_ne (Ne.symm h)]
        rw [hFun]
        exact differentiableAt_const _
    have hdAtX : ∀ r a b : Fin 4, dGamma x r a b = dGamma0 r a b := by
      intro r a b
      simp [dGamma]
    have hDivZero : palatiniConnDivergence P dGamma x = 0 := by
      have hDiv1 : ∀ rho : Fin 4,
          coordDeriv4 (fun y => ∑ μ : Fin 4, ∑ ν : Fin 4, P y μ ν * dGamma y rho ν μ) rho x =
            coordDeriv4 (fun y => ∑ μ : Fin 4, ∑ ν : Fin 4, P y μ ν * dGamma0 rho ν μ) rho x +
            c * (4 * Real.sqrt (-(g x).det)) := by
        intro rho
        unfold coordDeriv4
        have hD : ∀ μ ν : Fin 4,
            HasDerivAt (fun t => P (Function.update x rho t) μ ν * dGamma (Function.update x rho t) rho ν μ)
              (coordDeriv4 (fun y => P y μ ν) rho x * dGamma0 rho ν μ +
                P x μ ν * (c * g x ν μ)) (x rho) := by
          intro μ ν
          have hp := (hPDiff rho μ ν).hasDerivAt
          have hd0 : HasDerivAt (fun t => dGamma (Function.update x rho t) rho ν μ)
              (c * g x ν μ) (x rho) := by
            have hFun : (fun t => dGamma (Function.update x rho t) rho ν μ) =
                fun t => dGamma0 rho ν μ + (c * g x ν μ) * (t - x rho) := by
              ext t
              simp [dGamma]
              ring
            rw [hFun]
            simpa using (((hasDerivAt_id (x rho)).sub_const (x rho)).const_mul (c * g x ν μ)).const_add
              (dGamma0 rho ν μ)
          have hm := hp.mul hd0
          simpa [coordDeriv4, hdAtX, Function.update_eq_self] using hm
        have hD0 : ∀ μ ν : Fin 4,
            HasDerivAt (fun t => P (Function.update x rho t) μ ν * dGamma0 rho ν μ)
              (coordDeriv4 (fun y => P y μ ν) rho x * dGamma0 rho ν μ) (x rho) := by
          intro μ ν
          simpa [coordDeriv4] using (hPDiff rho μ ν).hasDerivAt.mul_const (dGamma0 rho ν μ)
        rw [(HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => hD μ ν).deriv,
          (HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ => hD0 μ ν).deriv]
        simp_rw [Finset.sum_add_distrib]
        congr 1
        have hMul : (∑ μ : Fin 4, ∑ ν : Fin 4, P x μ ν * (c * g x ν μ)) =
            c * ∑ μ : Fin 4, ∑ ν : Fin 4, P x μ ν * g x ν μ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
        rw [hMul, hTracePg]
      have hDiv2 : ∀ ν : Fin 4,
          coordDeriv4 (fun y => ∑ μ : Fin 4, ∑ rho : Fin 4, P y μ ν * dGamma y rho rho μ) ν x =
            coordDeriv4 (fun y => ∑ μ : Fin 4, ∑ rho : Fin 4, P y μ ν * dGamma0 rho rho μ) ν x +
            c * ∑ μ : Fin 4, P x μ ν * g x ν μ := by
        intro ν
        unfold coordDeriv4
        have hD : ∀ μ rho : Fin 4,
            HasDerivAt (fun t => P (Function.update x ν t) μ ν * dGamma (Function.update x ν t) rho rho μ)
              (coordDeriv4 (fun y => P y μ ν) ν x * dGamma0 rho rho μ +
                P x μ ν * (if ν = rho then c * g x rho μ else 0)) (x ν) := by
          intro μ rho
          have hp := (hPDiff ν μ ν).hasDerivAt
          have hd0 : HasDerivAt (fun t => dGamma (Function.update x ν t) rho rho μ)
              (if ν = rho then c * g x rho μ else 0) (x ν) := by
            by_cases h : ν = rho
            · subst h
              have hFun : (fun t => dGamma (Function.update x ν t) ν ν μ) =
                  fun t => dGamma0 ν ν μ + (c * g x ν μ) * (t - x ν) := by
                ext t
                simp [dGamma]
                ring
              rw [hFun, if_pos rfl]
              simpa using (((hasDerivAt_id (x ν)).sub_const (x ν)).const_mul (c * g x ν μ)).const_add
                (dGamma0 ν ν μ)
            · have hFun : (fun t => dGamma (Function.update x ν t) rho rho μ) =
                  fun _ => dGamma0 rho rho μ := by
                ext t
                simp [dGamma, Function.update_of_ne (Ne.symm h)]
              rw [hFun, if_neg h]
              exact hasDerivAt_const _ _
          have hm := hp.mul hd0
          simpa [coordDeriv4, hdAtX, Function.update_eq_self] using hm
        have hD0 : ∀ μ rho : Fin 4,
            HasDerivAt (fun t => P (Function.update x ν t) μ ν * dGamma0 rho rho μ)
              (coordDeriv4 (fun y => P y μ ν) ν x * dGamma0 rho rho μ) (x ν) := by
          intro μ rho
          simpa [coordDeriv4] using (hPDiff ν μ ν).hasDerivAt.mul_const (dGamma0 rho rho μ)
        rw [(HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun rho _ => hD μ rho).deriv,
          (HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun rho _ => hD0 μ rho).deriv]
        simp_rw [Finset.sum_add_distrib]
        congr 1
        have hCollapse :
            (∑ μ : Fin 4, ∑ rho : Fin 4, P x μ ν * (if ν = rho then c * g x rho μ else 0)) =
              c * ∑ μ : Fin 4, P x μ ν * g x ν μ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.sum_eq_single ν]
          · simp; ring
          · intro rho _ hne
            simp [hne.symm]
          · intro hAbs
            exact False.elim (hAbs (Finset.mem_univ ν))
        exact hCollapse
      unfold palatiniConnDivergence
      rw [Finset.sum_congr rfl (fun rho _ => hDiv1 rho), Finset.sum_congr rfl (fun ν _ => hDiv2 ν)]
      simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hSum2 : (∑ ν : Fin 4, c * ∑ μ : Fin 4, P x μ ν * g x ν μ) =
          c * (4 * Real.sqrt (-(g x).det)) := by
        rw [← Finset.mul_sum, Finset.sum_comm, hTracePg]
      rw [hSum2]
      have hA : (∑ rho : Fin 4, coordDeriv4 (fun y => ∑ μ : Fin 4, ∑ ν : Fin 4, P y μ ν * dGamma0 rho ν μ) rho x) -
          (∑ ν : Fin 4, coordDeriv4 (fun y => ∑ μ : Fin 4, ∑ rho : Fin 4, P y μ ν * dGamma0 rho rho μ) ν x) = A := rfl
      have hDenom : 12 * Real.sqrt (-(g x).det) ≠ 0 := by positivity
      calc
        _ = A + (4 : ℝ) * (c * (4 * Real.sqrt (-(g x).det))) - c * (4 * Real.sqrt (-(g x).det)) := by
          rw [← hA]; ring
        _ = A + c * (12 * Real.sqrt (-(g x).det)) := by ring
        _ = 0 := by
          dsimp [c]
          field_simp [hDenom]
          ring
    have hIBP := palatini_conn_variation_ibp P Gamma dGamma x hPSymm hPDiff hGammaSymm hGammaDiff
      hdSymm hdDiff
    have hDensityEq :
        (fun eps : ℝ => palatiniEHDensity (g x)
          (Matrix.of (connRicci4 (fun y r a b => Gamma y r a b + eps * dGamma y r a b) x))) =
        (fun eps : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          P x μ ν * connRicci4 (fun y r a b => Gamma y r a b + eps * dGamma y r a b) x μ ν) := by
      ext eps
      simp only [palatiniEHDensity, P, palatiniMetricDensity, Matrix.smul_apply, smul_eq_mul,
        ← hgInvEq, Matrix.of_apply, Finset.mul_sum, mul_assoc]
    have hDer := hIBP.deriv
    rw [← hDensityEq, hConnStat dGamma hdSymm hdDiff hDivZero, hDivZero, zero_sub] at hDer
    simp_rw [hdAtX] at hDer
    linarith
  have hELZero : ∀ rho μ ν : Fin 4, palatiniConnELResidual P Gamma x rho μ ν = 0 := by
    have hCovSymm : ∀ rho μ ν : Fin 4,
        palatiniDensityCovDeriv P Gamma x rho μ ν = palatiniDensityCovDeriv P Gamma x rho ν μ := by
      intro rho μ ν
      unfold palatiniDensityCovDeriv
      have hCd : coordDeriv4 (fun y => P y μ ν) rho x = coordDeriv4 (fun y => P y ν μ) rho x := by
        unfold coordDeriv4
        have hFun : (fun t => P (Function.update x rho t) μ ν) =
            fun t => P (Function.update x rho t) ν μ := by
          ext t
          exact hPSymm (Function.update x rho t) μ ν
        rw [hFun]
      rw [hCd, hPSymm x μ ν]
      congr 1
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [hPSymm x lam ν, hPSymm x μ lam]
      ring
    have hELSymm : ∀ rho μ ν : Fin 4,
        palatiniConnELResidual P Gamma x rho μ ν = palatiniConnELResidual P Gamma x rho ν μ := by
      intro rho μ ν
      unfold palatiniConnELResidual
      rw [hCovSymm rho μ ν]
      ring_nf
    intro rho₀ μ₀ ν₀
    let dGamma0 : Fin 4 → Fin 4 → Fin 4 → ℝ :=
      fun rho μ ν => if rho = rho₀ then
        (if μ = μ₀ ∧ ν = ν₀ then 1 else 0) + (if μ = ν₀ ∧ ν = μ₀ then 1 else 0) else 0
    have hd0Symm : ∀ rho μ ν : Fin 4, dGamma0 rho μ ν = dGamma0 rho ν μ := by
      intro rho μ ν
      dsimp [dGamma0]
      by_cases hr : rho = rho₀
      · simp only [hr, ite_true]
        rw [add_comm]
        congr 1
        · by_cases h : μ = ν₀ ∧ ν = μ₀
          · simp [h]
          · simp [h, show ¬ (ν = μ₀ ∧ μ = ν₀) from fun h' => h ⟨h'.2, h'.1⟩]
        · by_cases h : μ = μ₀ ∧ ν = ν₀
          · simp [h]
          · simp [h, show ¬ (ν = ν₀ ∧ μ = μ₀) from fun h' => h ⟨h'.2, h'.1⟩]
      · simp [hr]
    have hZero := hELContract dGamma0 hd0Symm
    have hEval :
        (∑ rho : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          palatiniConnELResidual P Gamma x rho μ ν * dGamma0 rho μ ν) =
        2 * palatiniConnELResidual P Gamma x rho₀ μ₀ ν₀ := by
      dsimp [dGamma0]
      rw [Finset.sum_eq_single rho₀]
      · simp only [ite_true, mul_add]
        simp_rw [Finset.sum_add_distrib]
        have h1 : (∑ μ : Fin 4, ∑ ν : Fin 4,
            palatiniConnELResidual P Gamma x rho₀ μ ν *
              (if μ = μ₀ ∧ ν = ν₀ then (1 : ℝ) else 0)) =
            palatiniConnELResidual P Gamma x rho₀ μ₀ ν₀ := by
          simp [ite_and, Finset.sum_ite_eq']
        have h2 : (∑ μ : Fin 4, ∑ ν : Fin 4,
            palatiniConnELResidual P Gamma x rho₀ μ ν *
              (if μ = ν₀ ∧ ν = μ₀ then (1 : ℝ) else 0)) =
            palatiniConnELResidual P Gamma x rho₀ ν₀ μ₀ := by
          simp [ite_and, Finset.sum_ite_eq']
        rw [h1, h2, hELSymm rho₀ ν₀ μ₀]
        ring
      · intro rho _ hne
        simp [hne]
      · intro hAbs
        exact False.elim (hAbs (Finset.mem_univ rho₀))
    linarith
  have hCovZero : ∀ rho μ ν : Fin 4, palatiniDensityCovDeriv P Gamma x rho μ ν = 0 := by
    let V : Fin 4 → ℝ := fun ν => ∑ lam : Fin 4, palatiniDensityCovDeriv P Gamma x lam lam ν
    have hVZero : ∀ ν : Fin 4, V ν = 0 := by
      intro ν
      have hTrace : (∑ rho : Fin 4, palatiniConnELResidual P Gamma x rho rho ν) = 0 := by
        simp [hELZero]
      have hEval :
          (∑ rho : Fin 4, palatiniConnELResidual P Gamma x rho rho ν) = -(3 / 2 : ℝ) * V ν := by
        unfold palatiniConnELResidual
        simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
        have h1 : (∑ rho : Fin 4, (if rho = rho then V ν else 0)) = 4 * V ν := by
          simp
        have h2 : (∑ rho : Fin 4, (if rho = ν then V rho else 0)) = V ν := by
          simp
        change V ν - (1 / 2 : ℝ) * (
          (∑ rho : Fin 4, (if rho = rho then V ν else 0)) +
          (∑ rho : Fin 4, (if rho = ν then V rho else 0))) = -(3 / 2 : ℝ) * V ν
        rw [h1, h2]
        ring
      linarith
    intro rho μ ν
    have h0 := hELZero rho μ ν
    unfold palatiniConnELResidual at h0
    have hVμ : (∑ lam : Fin 4, palatiniDensityCovDeriv P Gamma x lam lam μ) = 0 := hVZero μ
    have hVν : (∑ lam : Fin 4, palatiniDensityCovDeriv P Gamma x lam lam ν) = 0 := hVZero ν
    rw [hVμ, hVν] at h0
    simpa using h0
  have hMetAll : ∀ rho μ ν : Fin 4,
      palatiniMetricityResidual (g x) (Gamma x)
        (fun a => Matrix.of (metricPartial4 g a · · x)) rho μ ν = 0 := by
    intro rho
    let M_res : SpacetimeTensor := Matrix.of fun α β =>
      palatiniMetricityResidual (g x) (Gamma x) (fun a => Matrix.of (metricPartial4 g a · · x)) rho α β
    have hCovInM : ∀ μ ν : Fin 4,
        palatiniDensityCovDeriv P Gamma x rho μ ν =
          Real.sqrt (-(g x).det) *
            ((1 / 2 : ℝ) * (gInv x * M_res).trace * gInv x μ ν - (gInv x * M_res * gInv x) μ ν) := by
      intro μ ν
      have hdP := (palatiniMetricDensity_coordDeriv g gInv x hInv hDetNeg rho (hgDiff rho) μ ν).deriv
      unfold palatiniDensityCovDeriv
      change coordDeriv4 (fun y => P y μ ν) rho x + _ = _
      rw [show coordDeriv4 (fun y => P y μ ν) rho x =
        Real.sqrt (-(g x).det) *
          ((1 / 2 : ℝ) * (gInv x * Matrix.of (metricPartial4 g rho · · x)).trace * gInv x μ ν -
            (gInv x * Matrix.of (metricPartial4 g rho · · x) * gInv x) μ ν) from hdP]
      have hPmul : ∀ a b : Fin 4, P x a b = Real.sqrt (-(g x).det) * gInv x a b := by
        intro a b
        simp [P, palatiniMetricDensity, Matrix.smul_apply, smul_eq_mul, ← hgInvEq]
      have hTr : (gInv x * M_res).trace =
          (gInv x * Matrix.of (metricPartial4 g rho · · x)).trace -
            2 * ∑ lam : Fin 4, Gamma x lam lam rho := by
        change (∑ α : Fin 4, (gInv x * M_res) α α) =
          (∑ α : Fin 4, (gInv x * Matrix.of (metricPartial4 g rho · · x)) α α) -
            2 * ∑ lam : Fin 4, Gamma x lam lam rho
        simp only [Matrix.mul_apply, M_res, Matrix.of_apply, palatiniMetricityResidual,
          mul_sub, Finset.mul_sum, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hG1 :
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ sig : Fin 4, gInv x α β * (Gamma x sig rho β * g x sig α)) =
            ∑ sig : Fin 4, Gamma x sig sig rho := by
          rw [sum3_pull_last]
          refine Finset.sum_congr rfl fun sig _ => ?_
          have hInner :
              (∑ α : Fin 4, ∑ β : Fin 4, gInv x α β * (Gamma x sig rho β * g x sig α)) =
                ∑ β : Fin 4, Gamma x sig rho β * ∑ α : Fin 4, gInv x β α * g x α sig := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [hgInvSymm α β, hgSymm x sig α]
            ring
          rw [hInner]
          have hCol : (∑ β : Fin 4, Gamma x sig rho β * ∑ α : Fin 4, gInv x β α * g x α sig) =
              Gamma x sig rho sig := by
            simp_rw [hInv]
            simp
          rw [hCol, hGammaSymm x sig rho sig]
        have hG2 :
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ sig : Fin 4, gInv x α β * (Gamma x sig rho α * g x β sig)) =
            ∑ sig : Fin 4, Gamma x sig sig rho := by
          rw [sum3_pull_last]
          refine Finset.sum_congr rfl fun sig _ => ?_
          have hInner :
              (∑ α : Fin 4, ∑ β : Fin 4, gInv x α β * (Gamma x sig rho α * g x β sig)) =
                ∑ α : Fin 4, Gamma x sig rho α * ∑ β : Fin 4, gInv x α β * g x β sig := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
          rw [hInner]
          have hCol : (∑ α : Fin 4, Gamma x sig rho α * ∑ β : Fin 4, gInv x α β * g x β sig) =
              Gamma x sig rho sig := by
            simp_rw [hInv]
            simp
          rw [hCol, hGammaSymm x sig rho sig]
        rw [hG1, hG2]
        simp_rw [← Finset.mul_sum]
        ring
      have hMatM : (gInv x * M_res * gInv x) μ ν =
          (gInv x * Matrix.of (metricPartial4 g rho · · x) * gInv x) μ ν -
            ∑ lam : Fin 4, (Gamma x μ rho lam * gInv x lam ν + Gamma x ν rho lam * gInv x μ lam) := by
        simp only [Matrix.mul_apply, M_res, Matrix.of_apply, palatiniMetricityResidual,
          mul_sub, sub_mul, mul_add, add_mul, Finset.sum_mul, Finset.mul_sum,
          Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hS1 :
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ sig : Fin 4,
              gInv x μ β * (Gamma x sig rho β * g x sig α) * gInv x α ν) =
            ∑ β : Fin 4, Gamma x ν rho β * gInv x μ β := by
          have hSwap :
              (∑ α : Fin 4, ∑ β : Fin 4, ∑ sig : Fin 4,
                gInv x μ β * (Gamma x sig rho β * g x sig α) * gInv x α ν) =
              ∑ β : Fin 4, ∑ sig : Fin 4,
                (Gamma x sig rho β * gInv x μ β) * ∑ α : Fin 4, gInv x ν α * g x α sig := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun β _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun sig _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [hgInvSymm α ν, hgSymm x sig α]
            ring
          rw [hSwap]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.sum_eq_single ν]
          · simp [hInv ν ν]
          · intro sig _ hne
            simp [hInv ν sig, Ne.symm hne]
          · intro hAbs
            exact False.elim (hAbs (Finset.mem_univ ν))
        have hS2 :
            (∑ α : Fin 4, ∑ β : Fin 4, ∑ sig : Fin 4,
              gInv x μ β * (Gamma x sig rho α * g x β sig) * gInv x α ν) =
            ∑ α : Fin 4, Gamma x μ rho α * gInv x α ν := by
          have hSwap :
              (∑ α : Fin 4, ∑ β : Fin 4, ∑ sig : Fin 4,
                gInv x μ β * (Gamma x sig rho α * g x β sig) * gInv x α ν) =
              ∑ α : Fin 4, ∑ sig : Fin 4,
                (Gamma x sig rho α * gInv x α ν) * ∑ β : Fin 4, gInv x μ β * g x β sig := by
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun sig _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
          rw [hSwap]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.sum_eq_single μ]
          · simp [hInv μ μ]
          · intro sig _ hne
            simp [hInv μ sig, Ne.symm hne]
          · intro hAbs
            exact False.elim (hAbs (Finset.mem_univ μ))
        rw [hS1, hS2]
        congr 1
        rw [add_comm]
      have hGammaSum :
          (∑ lam : Fin 4,
            (Gamma x μ rho lam * P x lam ν + Gamma x ν rho lam * P x μ lam -
              Gamma x lam lam rho * P x μ ν)) =
          Real.sqrt (-(g x).det) *
            (∑ lam : Fin 4, (Gamma x μ rho lam * gInv x lam ν + Gamma x ν rho lam * gInv x μ lam) -
              (∑ lam : Fin 4, Gamma x lam lam rho) * gInv x μ ν) := by
        simp_rw [hPmul]
        simp only [mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.sum_mul]
        congr 1
        · congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
        · refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hGammaSum, hTr, hMatM]
      ring
    have hTraceMZero : (gInv x * M_res).trace = 0 := by
      have hSum :
          (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * palatiniDensityCovDeriv P Gamma x rho μ ν) = 0 := by
        simp [hCovZero]
      have hEval :
          (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * palatiniDensityCovDeriv P Gamma x rho μ ν) =
            Real.sqrt (-(g x).det) * (gInv x * M_res).trace := by
        simp_rw [hCovInM]
        have hT1 : (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * gInv x μ ν) = 4 := by
          have hD : ∀ μ : Fin 4, (∑ ν : Fin 4, g x μ ν * gInv x μ ν) = 1 := by
            intro μ
            have h1 := congrFun (congrFun hgMulInv μ) μ
            simp only [Matrix.mul_apply, Matrix.one_apply, ite_true] at h1
            simpa [hgInvSymm μ] using h1
          simp [hD]
        have hT2 :
            (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * (gInv x * M_res * gInv x) μ ν) =
              (gInv x * M_res).trace := by
          have hM_symm : M_resᵀ = M_res := by
            ext α β
            simp only [Matrix.transpose_apply, M_res, Matrix.of_apply, palatiniMetricityResidual]
            have hPart : metricPartial4 g rho β α x = metricPartial4 g rho α β x := by
              unfold metricPartial4 coordDeriv4
              simp_rw [hgSymm _ β α]
            rw [hPart]
            congr 1
            refine Finset.sum_congr rfl fun sig _ => ?_
            rw [hgSymm x sig α, hgSymm x β sig]
            ring
          have hInvSymmMat : (gInv x * M_res * gInv x)ᵀ = gInv x * M_res * gInv x := by
            have hgInvT : (gInv x)ᵀ = gInv x := by
              ext a b; exact hgInvSymm b a
            rw [Matrix.transpose_mul, Matrix.transpose_mul, hgInvT, hM_symm, Matrix.mul_assoc]
          have hMatEq :
              (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * (gInv x * M_res * gInv x) μ ν) =
                (g x * (gInv x * M_res * gInv x)).trace := by
            change _ = ∑ μ : Fin 4, (g x * (gInv x * M_res * gInv x)) μ μ
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun ν _ => ?_
            have hSymEntry : (gInv x * M_res * gInv x) μ ν = (gInv x * M_res * gInv x) ν μ :=
              congrFun (congrFun hInvSymmMat ν) μ
            rw [hSymEntry]
          rw [hMatEq]
          have hSimp : g x * (gInv x * M_res * gInv x) = M_res * gInv x := by
            rw [Matrix.mul_assoc (gInv x) M_res (gInv x), ← Matrix.mul_assoc (g x) (gInv x),
              hgMulInv, Matrix.one_mul]
          rw [hSimp, Matrix.trace_mul_comm]
        have hT1' :
            (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * ((gInv x * M_res).trace * gInv x μ ν)) =
              (gInv x * M_res).trace * 4 := by
          calc
            (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * ((gInv x * M_res).trace * gInv x μ ν))
                = (gInv x * M_res).trace * ∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * gInv x μ ν := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun μ _ => ?_
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun ν _ => by ring
            _ = (gInv x * M_res).trace * 4 := by rw [hT1]
        have hA :
            (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν *
              (Real.sqrt (-(g x).det) * ((1 / 2 : ℝ) * (gInv x * M_res).trace * gInv x μ ν))) =
            Real.sqrt (-(g x).det) * (1 / 2 : ℝ) *
              ∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * ((gInv x * M_res).trace * gInv x μ ν) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
        have hB :
            (∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν *
              (Real.sqrt (-(g x).det) * (gInv x * M_res * gInv x) μ ν)) =
            Real.sqrt (-(g x).det) *
              ∑ μ : Fin 4, ∑ ν : Fin 4, g x μ ν * (gInv x * M_res * gInv x) μ ν := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hA, hB, hT1', hT2]
        ring
      have hMul0 : Real.sqrt (-(g x).det) * (gInv x * M_res).trace = 0 := by linarith
      exact (mul_eq_zero.mp hMul0).resolve_left hSqrtNe
    have hInvMInvZero : gInv x * M_res * gInv x = 0 := by
      ext μ ν
      have h0 := hCovZero rho μ ν
      rw [hCovInM μ ν, hTraceMZero] at h0
      simp only [mul_zero, zero_mul, zero_sub, mul_neg, neg_eq_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left hSqrtNe
    have hMZero : M_res = 0 := by
      calc
        M_res = 1 * M_res * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (g x * gInv x) * M_res * (gInv x * g x) := by rw [hgMulInv, hMat]
        _ = g x * (gInv x * M_res * gInv x) * g x := by simp [Matrix.mul_assoc]
        _ = 0 := by rw [hInvMInvZero, Matrix.mul_zero, Matrix.zero_mul]
    intro μ ν
    have h0 := congrFun (congrFun hMZero μ) ν
    simpa [M_res] using h0
  refine ⟨hMetAll, ?_⟩
  intro lam μ ν
  exact palatini_metricity_algebraic_uniqueness (g x) (gInv x) (Gamma x)
    (fun a => Matrix.of (metricPartial4 g a · · x))
    (hgSymm x) hInv (hGammaSymm x) hMetAll lam μ ν

/-- **Full Palatini Variational Bootstrap (`palatini_variational_bootstrap_derives_nonlinear_einstein`):**
Peels Tier B assumptions `hMet` and `hVar` out of `deser_palatini_bootstrap_eq_nonlinear_einstein`:
from metric stationarity under arbitrary symmetric variations `dg` and connection stationarity under
arbitrary torsion-free variations `dGamma` with vanishing boundary divergence, **derives**
`palatiniMetricityResidual = 0`, `Gamma = christoffel4`, and `nonlinearEinstein4 = (8 π G) • T_stress`. -/
theorem palatini_variational_bootstrap_derives_nonlinear_einstein
    (g gInv : MetricField4) (Gamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (T_stress : (Fin 4 → ℝ) → SpacetimeTensor) (matterDensity : SpacetimeTensor → ℝ) (G : ℝ)
    (hG : G ≠ 0)
    (hgSymm : ∀ (y : Fin 4 → ℝ) (μ ν : Fin 4), g y μ ν = g y ν μ)
    (hInv : ∀ (y : Fin 4 → ℝ) (lam rho : Fin 4),
      (∑ sig : Fin 4, gInv y lam sig * g y sig rho) = if lam = rho then 1 else 0)
    (hDetNeg : ∀ y : Fin 4 → ℝ, (g y).det < 0)
    (hgDiff : ∀ y : Fin 4 → ℝ, ∀ α μ ν : Fin 4,
      DifferentiableAt ℝ (fun t => g (Function.update y α t) μ ν) (y α))
    (hGammaSymm : ∀ (y : Fin 4 → ℝ) (rho μ ν : Fin 4), Gamma y rho μ ν = Gamma y rho ν μ)
    (hGammaDiff : ∀ y : Fin 4 → ℝ, ∀ α rho μ ν : Fin 4,
      DifferentiableAt ℝ (fun t => Gamma (Function.update y α t) rho μ ν) (y α))
    (x : Fin 4 → ℝ)
    (hRSymm : ∀ μ ν : Fin 4, connRicci4 Gamma x μ ν = connRicci4 Gamma x ν μ)
    (hTSymm : ∀ μ ν : Fin 4, T_stress x μ ν = T_stress x ν μ)
    (hMatter : HasHilbertStressEnergy (g x) (gInv x) (T_stress x) matterDensity)
    (hMetricStat : ∀ dg : SpacetimeTensor, (∀ μ ν : Fin 4, dg μ ν = dg ν μ) →
      deriv (fun eps : ℝ =>
        palatiniTotalDensity G matterDensity (g x + eps • dg) (Matrix.of (connRicci4 Gamma x))) 0 = 0)
    (hConnStat : ∀ y : Fin 4 → ℝ, ∀ dGamma : (Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ (z : Fin 4 → ℝ) (rho μ ν : Fin 4), dGamma z rho μ ν = dGamma z rho ν μ) →
      (∀ α rho μ ν : Fin 4,
        DifferentiableAt ℝ (fun t => dGamma (Function.update y α t) rho μ ν) (y α)) →
      palatiniConnDivergence (palatiniMetricDensity g) dGamma y = 0 →
      deriv (fun eps : ℝ =>
        palatiniEHDensity (g y)
          (Matrix.of (connRicci4 (fun z r a b => Gamma z r a b + eps * dGamma z r a b) y))) 0 = 0) :
    (∀ (y : Fin 4 → ℝ) (lam μ ν : Fin 4),
      palatiniMetricityResidual (g y) (Gamma y)
        (fun a => Matrix.of (metricPartial4 g a · · y)) lam μ ν = 0) ∧
    (∀ (y : Fin 4 → ℝ) (lam μ ν : Fin 4), Gamma y lam μ ν = christoffel4 g gInv y lam μ ν) ∧
    nonlinearEinstein4 g gInv x = (8 * Real.pi * G) • T_stress x := by
  have hConnAll : ∀ y : Fin 4 → ℝ,
      (∀ lam μ ν : Fin 4,
        palatiniMetricityResidual (g y) (Gamma y)
          (fun a => Matrix.of (metricPartial4 g a · · y)) lam μ ν = 0) ∧
      (∀ lam μ ν : Fin 4, Gamma y lam μ ν = christoffel4 g gInv y lam μ ν) :=
    fun y => palatini_conn_stationarity_derives_metricity g gInv Gamma y hgSymm (hInv y) (hDetNeg y)
      (hgDiff y) hGammaSymm (hGammaDiff y) (hConnStat y)
  have hMet : ∀ (y : Fin 4 → ℝ) (lam μ ν : Fin 4),
      palatiniMetricityResidual (g y) (Gamma y)
        (fun a => Matrix.of (metricPartial4 g a · · y)) lam μ ν = 0 :=
    fun y => (hConnAll y).1
  have hGamma : ∀ (y : Fin 4 → ℝ) (lam μ ν : Fin 4),
      Gamma y lam μ ν = christoffel4 g gInv y lam μ ν :=
    fun y => (hConnAll y).2
  have hVar : ∀ μ ν : Fin 4,
      connRicci4 Gamma x μ ν -
        (1 / 2 : ℝ) * (∑ a : Fin 4, ∑ b : Fin 4, gInv x a b * connRicci4 Gamma x a b) * g x μ ν =
      (8 * Real.pi * G) * T_stress x μ ν := by
    intro μ ν
    simpa [Matrix.of_apply] using palatini_metric_stationarity_derives_hVar G matterDensity
      (g x) (gInv x) (Matrix.of (connRicci4 Gamma x)) (T_stress x)
      hG (hgSymm x) (hInv x) (hDetNeg x) hRSymm hTSymm hMatter hMetricStat μ ν
  refine ⟨hMet, hGamma, ?_⟩
  ext μ ν
  have hRicci : ∀ a b : Fin 4, connRicci4 Gamma x a b = ricci4 g gInv x a b := by
    intro a b
    unfold connRicci4 ricci4 riemann4
    refine Finset.sum_congr rfl fun rho _ => ?_
    have hd1 : (fun y => Gamma y rho b a) = (fun y => christoffel4 g gInv y rho b a) :=
      funext fun y => hGamma y rho b a
    have hd2 : (fun y => Gamma y rho rho a) = (fun y => christoffel4 g gInv y rho rho a) :=
      funext fun y => hGamma y rho rho a
    rw [hd1, hd2]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [hGamma x rho rho lam, hGamma x lam b a, hGamma x rho b lam, hGamma x lam rho a]
  have hV := hVar μ ν
  simp_rw [hRicci] at hV
  simpa [nonlinearEinstein4, ricciScalar4, Matrix.smul_apply, smul_eq_mul] using hV

end

end LorentzianSpacetimeGravity
