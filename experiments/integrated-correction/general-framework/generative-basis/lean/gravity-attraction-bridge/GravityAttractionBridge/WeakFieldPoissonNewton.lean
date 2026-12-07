import GravityAttractionBridge.RaychaudhuriToEinstein

/-!
# Static Weak-Field Einstein Dust → Poisson Equation → 3D Newton Inverse-Square Attraction

Part 3 of `GravityAttractionBridge` (`CFP10b`). Derives Newton's inverse-square law of
gravitational attraction from `InevitableLaws.einsteinTensor`:

1. **`einstein_dust_implies_ricci00_eq_4piG_rho`:**
   From `InevitableLaws.einsteinTensor R = (8 * π * G) • T` with static dust stress-energy
   `T = diag(ρ, 0, 0, 0)`, proves `minkowskiTrace R = 8 * π * G * ρ` and `R 0 0 = 4 * π * G * ρ`.
2. **`einstein_dust_to_poisson_equation` & `cartesian_newton_potential_harmonic_3d`:**
   Bridges the static weak-field identification `R 0 0 = ∇² Φ` (`laplacian3D Φ x`) to the
   gravitational Poisson equation `∇² Φ = 4 * π * G * ρ`, and verifies `∇² (-G M / ‖x‖) = 0`
   for `x ≠ 0` in 3D Cartesian coordinates via `HasDerivAt`.
3. **3D Point-Mass Potential (`newtonPotential G M r = -G M / r`):**
   Proves `newton_potential_harmonic_3d` (`Φ'' + (2 / r) Φ' = 0`),
   `newton_gauss_flux_radius_invariant` (`4 π r² (-Φ'(r)) = -4 π G M`), and
   `newton_radial_attraction_inverse_square` (`-Φ'(r) = -G M / r² < 0`).
4. **Dimensional Isolation (`harmonic_potential_d_dim_force_law`):**
   In `d ≥ 3` spatial dimensions, `Φ_d(r) = -c / r^(d - 2)` satisfies
   `Φ_d'' + ((d - 1)/r) Φ_d' = 0` with force `-(d - 2) c / r^(d - 1)`, isolating `1 / r²`
   uniquely to `d = 3`.
-/

namespace GravityAttractionBridge

open scoped Matrix BigOperators Topology
open InevitableLaws

noncomputable section

/-! ## Section 1: Static Dust Einstein Tensor → `R 0 0 = 4 π G ρ` & Poisson Equation -/

/-- Static pressureless dust stress-energy tensor `T = diag(ρ, 0, 0, 0)` in Minkowski frame. -/
def staticDustStress (ρ : ℝ) : SpacetimeTensor :=
  Matrix.diagonal ![ρ, 0, 0, 0]

theorem staticDustStress_symm (ρ : ℝ) : (staticDustStress ρ)ᵀ = staticDustStress ρ := by
  simp [staticDustStress]

theorem minkowskiTrace_add (A B : SpacetimeTensor) :
    minkowskiTrace (A + B) = minkowskiTrace A + minkowskiTrace B := by
  simp [minkowskiTrace, Matrix.mul_add, Matrix.trace_add]

theorem minkowskiTrace_sub (A B : SpacetimeTensor) :
    minkowskiTrace (A - B) = minkowskiTrace A - minkowskiTrace B := by
  simp [minkowskiTrace, Matrix.mul_sub, Matrix.trace_sub]

theorem minkowskiTrace_smul (c : ℝ) (A : SpacetimeTensor) :
    minkowskiTrace (c • A) = c * minkowskiTrace A := by
  simp [minkowskiTrace, Matrix.trace_smul, smul_eq_mul]

theorem minkowskiTrace_einsteinTensor (R : SpacetimeTensor) :
    minkowskiTrace (einsteinTensor R) = -minkowskiTrace R := by
  unfold einsteinTensor
  rw [minkowskiTrace_sub, minkowskiTrace_smul, minkowskiTrace_eta]
  ring

theorem minkowskiTrace_staticDustStress (ρ : ℝ) :
    minkowskiTrace (staticDustStress ρ) = -ρ := by
  unfold minkowskiTrace staticDustStress minkowskiEta
  rw [Matrix.diagonal_mul_diagonal]
  simp only [Matrix.trace_diagonal, Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, neg_mul, one_mul, mul_zero, add_zero]

/-- **Static Dust Ricci `(0, 0)` Component (`einstein_dust_implies_ricci00_eq_4piG_rho`):**
From `InevitableLaws.einsteinTensor R = (8 * π * G) • staticDustStress ρ`, proves
`minkowskiTrace R = 8 * π * G * ρ` and `R 0 0 = 4 * π * G * ρ`. -/
theorem einstein_dust_implies_ricci00_eq_4piG_rho
    (R : SpacetimeTensor) (G ρ : ℝ)
    (hEin : einsteinTensor R = (8 * Real.pi * G) • staticDustStress ρ) :
    minkowskiTrace R = 8 * Real.pi * G * ρ ∧ R 0 0 = 4 * Real.pi * G * ρ := by
  have hTr := congrArg minkowskiTrace hEin
  rw [minkowskiTrace_einsteinTensor, minkowskiTrace_smul, minkowskiTrace_staticDustStress] at hTr
  have hTraceR : minkowskiTrace R = 8 * Real.pi * G * ρ := by linarith
  have h00 := congrFun (congrFun hEin 0) 0
  simp only [einsteinTensor, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    minkowskiEta, staticDustStress, Matrix.diagonal_apply_eq, Fin.isValue,
    Matrix.cons_val_zero] at h00
  rw [hTraceR] at h00
  have hR00 : R 0 0 = 4 * Real.pi * G * ρ := by linarith
  exact ⟨hTraceR, hR00⟩

/-- Directional second derivative along coordinate axis `i : Fin 3` in `ℝ³`. -/
def axisSecondDeriv (Φ : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => deriv (fun s => Φ (Function.update x i s)) t) (x i)

/-- Three-dimensional Cartesian Laplacian `∇² Φ(x) = Φ_xx + Φ_yy + Φ_zz`. -/
def laplacian3D (Φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, axisSecondDeriv Φ i x

/-- **Einstein Dust to Gravitational Poisson Equation (`einstein_dust_to_poisson_equation`):**
Combining the weak-field linearized identity `R 0 0 = laplacian3D Φ x` with the static-dust
Einstein equation `einsteinTensor R = (8 * π * G) • staticDustStress ρ` yields
`∇² Φ(x) = 4 * π * G * ρ`. -/
theorem einstein_dust_to_poisson_equation
    (R : SpacetimeTensor) (Φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (G ρ : ℝ)
    (hEin : einsteinTensor R = (8 * Real.pi * G) • staticDustStress ρ)
    (hWeak : R 0 0 = laplacian3D Φ x) :
    laplacian3D Φ x = 4 * Real.pi * G * ρ := by
  rw [← hWeak]
  exact (einstein_dust_implies_ricci00_eq_4piG_rho R G ρ hEin).2

/-- 3D Cartesian Euclidean norm squared `x₀² + x₁² + x₂²`. -/
def normSq3D (x : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, (x i) ^ 2

/-- 3D Cartesian point-mass gravitational potential `Φ(x) = -G * M / √(x₀² + x₁² + x₂²)`. -/
def cartesianNewtonPotential (G M : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  -G * M / Real.sqrt (normSq3D x)

theorem axisSecondDeriv_cartesian_newton (G M : ℝ) (x : Fin 3 → ℝ) (hx : normSq3D x ≠ 0)
    (i : Fin 3) :
    axisSecondDeriv (cartesianNewtonPotential G M) i x =
      G * M * (normSq3D x - 3 * (x i) ^ 2) /
        (normSq3D x * normSq3D x * Real.sqrt (normSq3D x)) := by
  let c : ℝ := normSq3D x - (x i) ^ 2
  have hNonneg : 0 ≤ normSq3D x := Finset.sum_nonneg fun j _ => sq_nonneg (x j)
  have hPos : 0 < normSq3D x := lt_of_le_of_ne hNonneg hx.symm
  have hc_nonneg : 0 ≤ c := by
    dsimp [c, normSq3D]
    have hle : (x i) ^ 2 ≤ ∑ j : Fin 3, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    linarith
  have hRad_eq : ∀ s : ℝ, normSq3D (Function.update x i s) = s ^ 2 + c := by
    intro s
    unfold normSq3D
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 3 => (Function.update x i s j) ^ 2)
      (Finset.mem_univ i)
    have hsplit_x := Finset.add_sum_erase Finset.univ (fun j : Fin 3 => (x j) ^ 2)
      (Finset.mem_univ i)
    have hrest :
        ∑ j ∈ Finset.univ.erase i, (Function.update x i s j) ^ 2 =
          ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    dsimp only at hsplit hsplit_x
    rw [← hsplit, Function.update_self, hrest]
    dsimp [c, normSq3D]
    linarith [hsplit_x]
  have hPos_near : ∀ s : ℝ, |s - x i| < Real.sqrt (normSq3D x) / 2 → 0 < s ^ 2 + c := by
    intro s hs_ball
    by_cases hc0 : c = 0
    · have hxi_ne : x i ≠ 0 := by
        intro h0
        have : normSq3D x = 0 := by dsimp [c] at hc0; rw [h0] at hc0; linarith
        exact hx this
      have hsq : (x i) ^ 2 = normSq3D x := by dsimp [c] at hc0; linarith
      have hs_ne : s ≠ 0 := by
        intro hs0
        rw [hs0, zero_sub, abs_neg] at hs_ball
        have hxi_abs : |x i| = Real.sqrt (normSq3D x) := by
          rw [← Real.sqrt_sq_eq_abs, hsq]
        have hrt : 0 < Real.sqrt (normSq3D x) := Real.sqrt_pos.mpr hPos
        linarith
      rw [hc0, add_zero]
      exact sq_pos_of_ne_zero hs_ne
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
      nlinarith [sq_nonneg s]
  let r0 : ℝ := Real.sqrt (normSq3D x) / 2
  have hr0 : 0 < r0 := half_pos (Real.sqrt_pos.mpr hPos)
  let U : Set ℝ := Metric.ball (x i) r0
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hxU : x i ∈ U := Metric.mem_ball_self hr0
  have hPosU : ∀ s ∈ U, 0 < s ^ 2 + c := fun s hs =>
    hPos_near s (by simpa [U, Metric.mem_ball, Real.dist_eq] using hs)
  let g1 : ℝ → ℝ := fun s => G * M * s / ((s ^ 2 + c) * Real.sqrt (s ^ 2 + c))
  have hg_first : ∀ s ∈ U,
      HasDerivAt (fun t => cartesianNewtonPotential G M (Function.update x i t)) (g1 s) s := by
    intro s hs
    have hsp : 0 < s ^ 2 + c := hPosU s hs
    have hrad : HasDerivAt (fun t => t ^ 2 + c) (2 * s) s := by
      convert (hasDerivAt_pow 2 s).add_const c using 1
      ring
    have hsqrt : HasDerivAt (fun t => Real.sqrt (t ^ 2 + c))
        ((2 * s) / (2 * Real.sqrt (s ^ 2 + c))) s :=
      hrad.sqrt hsp.ne'
    have hinv := hsqrt.inv (Real.sqrt_pos.mpr hsp).ne'
    have hmul := hinv.const_mul (-G * M)
    have hEqVal : ∀ t : ℝ, cartesianNewtonPotential G M (Function.update x i t) =
        (-G * M) * (Real.sqrt (t ^ 2 + c))⁻¹ := by
      intro t
      unfold cartesianNewtonPotential
      rw [hRad_eq t, div_eq_mul_inv]
    have hDerivEq : (-G * M) * (-((2 * s) / (2 * Real.sqrt (s ^ 2 + c))) /
        (Real.sqrt (s ^ 2 + c)) ^ 2) = g1 s := by
      have hsq : Real.sqrt (s ^ 2 + c) * Real.sqrt (s ^ 2 + c) = s ^ 2 + c :=
        Real.mul_self_sqrt hsp.le
      have hne : Real.sqrt (s ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr hsp).ne'
      dsimp [g1]
      field_simp [hne, hsp.ne']
      rw [show Real.sqrt (s ^ 2 + c) ^ 2 = s ^ 2 + c by rw [sq, hsq]]
    rw [show (fun t => cartesianNewtonPotential G M (Function.update x i t)) =
        (fun t => (-G * M) * (Real.sqrt (t ^ 2 + c))⁻¹) from funext hEqVal]
    exact hmul.congr_deriv (by simpa only [div_eq_mul_inv] using hDerivEq)
  have hEqDeriv : Set.EqOn (fun t => deriv (fun s => cartesianNewtonPotential G M (Function.update x i s)) t)
      g1 U := fun s hs => (hg_first s hs).deriv
  have hsc : 0 < (x i) ^ 2 + c := hPosU (x i) hxU
  have hsc_eq : (x i) ^ 2 + c = normSq3D x := by dsimp [c]; ring
  have hrad0 : HasDerivAt (fun t => t ^ 2 + c) (2 * x i) (x i) := by
    convert (hasDerivAt_pow 2 (x i)).add_const c using 1
    ring
  have hsqrt0 : HasDerivAt (fun t => Real.sqrt (t ^ 2 + c))
      ((2 * x i) / (2 * Real.sqrt ((x i) ^ 2 + c))) (x i) :=
    hrad0.sqrt hsc.ne'
  have hDen0 : HasDerivAt (fun t => (t ^ 2 + c) * Real.sqrt (t ^ 2 + c))
      ((2 * x i) * Real.sqrt ((x i) ^ 2 + c) +
        ((x i) ^ 2 + c) * ((2 * x i) / (2 * Real.sqrt ((x i) ^ 2 + c)))) (x i) :=
    hrad0.mul hsqrt0
  have hNum0 : HasDerivAt (fun t => G * M * t) (G * M) (x i) := by
    simpa only [mul_one] using (hasDerivAt_id (x i)).const_mul (G * M)
  have hDen_ne : (x i ^ 2 + c) * Real.sqrt (x i ^ 2 + c) ≠ 0 := by positivity
  have hg1_deriv := hNum0.div hDen0 hDen_ne
  have hg1_val :
      (G * M * ((x i ^ 2 + c) * Real.sqrt (x i ^ 2 + c)) -
        G * M * x i * ((2 * x i) * Real.sqrt (x i ^ 2 + c) +
          (x i ^ 2 + c) * ((2 * x i) / (2 * Real.sqrt (x i ^ 2 + c))))) /
          ((x i ^ 2 + c) * Real.sqrt (x i ^ 2 + c)) ^ 2 =
        G * M * (normSq3D x - 3 * (x i) ^ 2) /
          (normSq3D x * normSq3D x * Real.sqrt (normSq3D x)) := by
    have hsq : Real.sqrt ((x i) ^ 2 + c) * Real.sqrt ((x i) ^ 2 + c) = normSq3D x := by
      rw [Real.mul_self_sqrt hsc.le, hsc_eq]
    have hne_rt : Real.sqrt ((x i) ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr hsc).ne'
    rw [hsc_eq] at hDen_ne hne_rt ⊢
    field_simp [hne_rt, hPos.ne']
    rw [show Real.sqrt (normSq3D x) ^ 2 = normSq3D x by rw [sq]; exact Real.mul_self_sqrt hNonneg]
    ring
  have hSecond : HasDerivAt g1
      (G * M * (normSq3D x - 3 * (x i) ^ 2) /
        (normSq3D x * normSq3D x * Real.sqrt (normSq3D x))) (x i) :=
    hg1_deriv.congr_deriv hg1_val
  have hActual := hSecond.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) hEqDeriv)
  exact hActual.deriv

/-- **3D Cartesian Harmonicity of Newton's Potential (`cartesian_newton_potential_harmonic_3d`):**
For every `x ≠ 0` in `ℝ³`, `laplacian3D (cartesianNewtonPotential G M) x = 0`. -/
theorem cartesian_newton_potential_harmonic_3d (G M : ℝ) (x : Fin 3 → ℝ) (hx : normSq3D x ≠ 0) :
    laplacian3D (cartesianNewtonPotential G M) x = 0 := by
  unfold laplacian3D
  simp_rw [axisSecondDeriv_cartesian_newton G M x hx]
  rw [← Finset.sum_div]
  have hNum : ∑ i : Fin 3, G * M * (normSq3D x - 3 * (x i) ^ 2) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    rw [Fin.sum_univ_three]
    unfold normSq3D
    rw [Fin.sum_univ_three]
    ring
  rw [hNum, zero_div]

/-! ## Section 2: Point-Mass Radial Potential `Φ(r) = -G M / r` via `HasDerivAt` -/

/-- Point-mass Newtonian gravitational potential `Φ(r) = -G * M / r`. -/
def newtonPotential (G M r : ℝ) : ℝ := -G * M / r

theorem newton_potential_derivs {G M r : ℝ} (hr : 0 < r) :
    HasDerivAt (newtonPotential G M) (G * M / r ^ 2) r ∧
    HasDerivAt (fun x => G * M / x ^ 2) (-2 * G * M / r ^ 3) r ∧
    HasDerivAt (deriv (newtonPotential G M)) (-2 * G * M / r ^ 3) r := by
  have hFirst : HasDerivAt (newtonPotential G M) (G * M / r ^ 2) r := by
    have hinv := (hasDerivAt_id r).inv hr.ne'
    have hmul := hinv.const_mul (-G * M)
    have hEq : (-G * M) * (-1 / r ^ 2) = G * M / r ^ 2 := by ring
    have hmul' : HasDerivAt (newtonPotential G M) ((-G * M) * (-1 / r ^ 2)) r := by
      simpa only [newtonPotential, div_eq_mul_inv, id] using hmul
    exact hmul'.congr_deriv hEq
  have hSecond : HasDerivAt (fun x => G * M / x ^ 2) (-2 * G * M / r ^ 3) r := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hinv := hpow.inv (pow_ne_zero 2 hr.ne')
    have hmul := hinv.const_mul (G * M)
    have hEq : (G * M) * (-(2 * r) / (r ^ 2) ^ 2) = -2 * G * M / r ^ 3 := by
      field_simp [hr.ne']
    have hmul' : HasDerivAt (fun x => G * M / x ^ 2) ((G * M) * (-(2 * r) / (r ^ 2) ^ 2)) r := by
      simpa only [div_eq_mul_inv] using hmul
    exact hmul'.congr_deriv hEq
  have hFirstOn : Set.EqOn (deriv (newtonPotential G M)) (fun x => G * M / x ^ 2) (Set.Ioi 0) := by
    intro x hx
    have hx_inv := ((hasDerivAt_id x).inv (ne_of_gt hx)).const_mul (-G * M)
    have hEq : (-G * M) * (-1 / x ^ 2) = G * M / x ^ 2 := by ring
    have hdx' : HasDerivAt (newtonPotential G M) ((-G * M) * (-1 / x ^ 2)) x := by
      simpa only [newtonPotential, div_eq_mul_inv, id] using hx_inv
    exact (hdx'.congr_deriv hEq).deriv
  have hThird : HasDerivAt (deriv (newtonPotential G M)) (-2 * G * M / r ^ 3) r :=
    hSecond.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) hFirstOn)
  exact ⟨hFirst, hSecond, hThird⟩

/-- **3D Spherical Harmonicity (`newton_potential_harmonic_3d`):**
For all `r > 0`, `Φ''(r) + (2 / r) * Φ'(r) = 0`. -/
theorem newton_potential_harmonic_3d {G M r : ℝ} (hr : 0 < r) :
    deriv (deriv (newtonPotential G M)) r + (2 / r) * deriv (newtonPotential G M) r = 0 := by
  have hd := newton_potential_derivs (G := G) (M := M) hr
  rw [hd.1.deriv, hd.2.2.deriv]
  field_simp [hr.ne']
  ring

/-- **Gauss Flux Radius Invariance (`newton_gauss_flux_radius_invariant`):**
The radial gravitational flux `4 π r² (-Φ'(r))` equals `-4 π G M`, independent of radius `r > 0`. -/
theorem newton_gauss_flux_radius_invariant {G M r : ℝ} (hr : 0 < r) :
    4 * Real.pi * r ^ 2 * (-deriv (newtonPotential G M) r) = -4 * Real.pi * G * M := by
  have hd := (newton_potential_derivs (G := G) (M := M) hr).1.deriv
  rw [hd]
  field_simp [hr.ne']

/-- **Newton Inverse-Square Attraction (`newton_radial_attraction_inverse_square`):**
The radial force `-Φ'(r)` equals `-G * M / r²`, which is strictly inward (`< 0`) whenever
`G > 0`, `M > 0`, and `r > 0`. -/
theorem newton_radial_attraction_inverse_square {G M r : ℝ}
    (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) :
    -deriv (newtonPotential G M) r = -G * M / r ^ 2 ∧
    -deriv (newtonPotential G M) r < 0 := by
  have hd := (newton_potential_derivs (G := G) (M := M) hr).1.deriv
  rw [hd]
  refine ⟨by ring, ?_⟩
  have hpos : 0 < G * M / r ^ 2 := by positivity
  linarith

/-! ## Section 3: `d`-Dimensional Harmonic Potential & Isolation of `1 / r²` to `d = 3` -/

/-- `d`-dimensional radial harmonic potential `Φ_d(r) = -c / r^(d - 2)` (`d ≥ 3`). -/
def harmonicPotentialDim (d : ℕ) (c r : ℝ) : ℝ :=
  -c / r ^ (d - 2)

/-- **Dimensional Force Law (`harmonic_potential_d_dim_force_law`):**
In `d ≥ 3` spatial dimensions and `r > 0`:
1. `Φ_d'(r) = (d - 2) c / r^(d - 1)` and `Φ_d''(r) = -(d - 2)(d - 1) c / r^d`,
2. `Φ_d''(r) + ((d - 1)/r) Φ_d'(r) = 0`,
3. radial force `-Φ_d'(r) = -(d - 2) c / r^(d - 1)`, and
4. exact inverse-square scaling (`∃ C, ∀ r > 0, (-Φ_d'(r)) * r² = C`) for `c ≠ 0` holds iff `d = 3`. -/
theorem harmonic_potential_d_dim_force_law {d : ℕ} (hd : 3 ≤ d) (c : ℝ) :
    (∀ r : ℝ, 0 < r →
      HasDerivAt (harmonicPotentialDim d c) (((d - 2 : ℕ) : ℝ) * c / r ^ (d - 1)) r ∧
      deriv (deriv (harmonicPotentialDim d c)) r +
        (((d - 1 : ℕ) : ℝ) / r) * deriv (harmonicPotentialDim d c) r = 0 ∧
      -deriv (harmonicPotentialDim d c) r = -((d - 2 : ℕ) : ℝ) * c / r ^ (d - 1)) ∧
    (c ≠ 0 →
      ((∃ C : ℝ, ∀ r : ℝ, 0 < r → (-deriv (harmonicPotentialDim d c) r) * r ^ 2 = C) ↔
        d = 3)) := by
  have hd1 : d - 1 = (d - 2) + 1 := by omega
  have hd_eq : d = (d - 1) + 1 := by omega
  have hFirst : ∀ r : ℝ, 0 < r →
      HasDerivAt (harmonicPotentialDim d c) (((d - 2 : ℕ) : ℝ) * c / r ^ (d - 1)) r := by
    intro r hr
    have hpow : HasDerivAt (fun x : ℝ => x ^ (d - 2)) (((d - 2 : ℕ) : ℝ) * r ^ (d - 3)) r := by
      simpa using hasDerivAt_pow (d - 2) r
    have hinv := hpow.inv (pow_ne_zero (d - 2) hr.ne')
    have hmul := hinv.const_mul (-c)
    have hPowSplit : r ^ (d - 2) * r ^ (d - 2) = r ^ (d - 3) * r ^ (d - 1) := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hEq : (-c) * (-(((d - 2 : ℕ) : ℝ) * r ^ (d - 3)) / (r ^ (d - 2)) ^ 2) =
        ((d - 2 : ℕ) : ℝ) * c / r ^ (d - 1) := by
      rw [sq, hPowSplit]
      field_simp [hr.ne']
    have hmul' : HasDerivAt (harmonicPotentialDim d c)
        ((-c) * (-(((d - 2 : ℕ) : ℝ) * r ^ (d - 3)) / (r ^ (d - 2)) ^ 2)) r := by
      simpa only [harmonicPotentialDim, div_eq_mul_inv] using hmul
    exact hmul'.congr_deriv hEq
  have hAll : ∀ r : ℝ, 0 < r →
      HasDerivAt (harmonicPotentialDim d c) (((d - 2 : ℕ) : ℝ) * c / r ^ (d - 1)) r ∧
      deriv (deriv (harmonicPotentialDim d c)) r +
        (((d - 1 : ℕ) : ℝ) / r) * deriv (harmonicPotentialDim d c) r = 0 ∧
      -deriv (harmonicPotentialDim d c) r = -((d - 2 : ℕ) : ℝ) * c / r ^ (d - 1) := by
    intro r hr
    have h1 := hFirst r hr
    have hpow2 : HasDerivAt (fun x : ℝ => x ^ (d - 1)) (((d - 1 : ℕ) : ℝ) * r ^ (d - 2)) r := by
      simpa using hasDerivAt_pow (d - 1) r
    have hinv2 := hpow2.inv (pow_ne_zero (d - 1) hr.ne')
    have hmul2 := hinv2.const_mul (((d - 2 : ℕ) : ℝ) * c)
    have hPowSplit2 : r ^ (d - 1) * r ^ (d - 1) = r ^ (d - 2) * r ^ d := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    have hEq2 : (((d - 2 : ℕ) : ℝ) * c) *
          (-(((d - 1 : ℕ) : ℝ) * r ^ (d - 2)) / (r ^ (d - 1)) ^ 2) =
        -((d - 2 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * c / r ^ d := by
      rw [sq, hPowSplit2]
      field_simp [hr.ne']
    have h2' : HasDerivAt (fun x => ((d - 2 : ℕ) : ℝ) * c / x ^ (d - 1))
        ((((d - 2 : ℕ) : ℝ) * c) *
          (-(((d - 1 : ℕ) : ℝ) * r ^ (d - 2)) / (r ^ (d - 1)) ^ 2)) r := by
      simpa only [div_eq_mul_inv] using hmul2
    have h2 : HasDerivAt (fun x => ((d - 2 : ℕ) : ℝ) * c / x ^ (d - 1))
        (-((d - 2 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * c / r ^ d) r :=
      h2'.congr_deriv hEq2
    have hEqOn : Set.EqOn (deriv (harmonicPotentialDim d c))
        (fun x => ((d - 2 : ℕ) : ℝ) * c / x ^ (d - 1)) (Set.Ioi 0) :=
      fun x hx => (hFirst x hx).deriv
    have hD2 : HasDerivAt (deriv (harmonicPotentialDim d c))
        (-((d - 2 : ℕ) : ℝ) * ((d - 1 : ℕ) : ℝ) * c / r ^ d) r :=
      h2.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) hEqOn)
    have hHarm : deriv (deriv (harmonicPotentialDim d c)) r +
        (((d - 1 : ℕ) : ℝ) / r) * deriv (harmonicPotentialDim d c) r = 0 := by
      rw [hD2.deriv, h1.deriv]
      have hPowD : r ^ d = r ^ (d - 1) * r := by
        rw [← pow_succ, ← hd_eq]
      rw [hPowD]
      field_simp [hr.ne']
      ring
    have hForce : -deriv (harmonicPotentialDim d c) r = -((d - 2 : ℕ) : ℝ) * c / r ^ (d - 1) := by
      rw [h1.deriv]
      ring
    exact ⟨h1, hHarm, hForce⟩
  refine ⟨hAll, fun hc => ⟨?_, ?_⟩⟩
  · rintro ⟨C, hC⟩
    have h1 := hC 1 one_pos
    have h2 := hC 2 (by norm_num)
    rw [(hAll 1 one_pos).2.2] at h1
    rw [(hAll 2 (by norm_num)).2.2] at h2
    simp only [one_pow, div_one, mul_one] at h1
    have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by
      have : 0 < d - 2 := by omega
      exact Nat.cast_pos.mpr this
    have hpow2 : (2 : ℝ) ^ 2 = (2 : ℝ) ^ (d - 1) := by
      have hmul_ne : -((d - 2 : ℕ) : ℝ) * c ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr hd2_pos.ne') hc
      have hEqPow : (-((d - 2 : ℕ) : ℝ) * c / (2 : ℝ) ^ (d - 1)) * (2 : ℝ) ^ 2 =
          (-((d - 2 : ℕ) : ℝ) * c) := by
        linarith
      have h2ne : (2 : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      field_simp [h2ne, hmul_ne] at hEqPow
      linarith
    have hpow_nat : (2 : ℕ) ^ 2 = (2 : ℕ) ^ (d - 1) := by exact_mod_cast hpow2
    have hinj := Nat.pow_right_injective (by decide : 1 < 2) hpow_nat
    omega
  · rintro rfl
    refine ⟨-c, fun r hr => ?_⟩
    rw [(hAll r hr).2.2]
    norm_num
    field_simp [hr.ne']

end

end GravityAttractionBridge
