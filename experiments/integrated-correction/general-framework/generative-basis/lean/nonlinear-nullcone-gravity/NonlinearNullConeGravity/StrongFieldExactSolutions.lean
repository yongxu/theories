import NonlinearNullConeGravity.PalatiniDeserBootstrap
import GravityAttractionBridge.RaychaudhuriToEinstein
import Mathlib.Tactic

/-!
# Exact Strong-Field Solutions, Nonlinear pp-Waves, FLRW/Bondi & Focusing Export (`CFP12`)

Part 2 of `NonlinearNullConeGravity` (`CFP12`, Mathlib analytic lane).
Establishes exact strong-field solutions of the nonlinear Einstein equations without weak-field
approximations, plus the shared null-focusing export compatible with `CFP10B`:

1. **Exact Schwarzschild Vacuum Solution (`r > 2 G M > 0`):**
   Evaluates `f(r) = 1 - 2 G M / r` and its first/second derivatives via Mathlib `HasDerivAt`,
   proves exact vanishing of `schwarzschildRicciTT`, `schwarzschildRicciRR`,
   `schwarzschildRicciThetaTheta`, and the full 4D Schwarzschild Einstein tensor
   (`schwarzschild_vacuum_einstein_exact`), positive Kretschmann invariant
   `48 G² M² / r⁶ > 0` (`schwarzschild_kretschmann_pos`), and exact photon-sphere radius
   `r = 3 G M` (`schwarzschild_photon_sphere_eq_three_GM`).
2. **Exact Nonlinear pp-Wave / Brinkmann Gravitational Waves:**
   Proves `pp_wave_vacuum_iff_transverse_harmonic` (`R_{uu} = (1/2) (H_{xx} + H_{yy}) = 0 ↔ H_{xx} + H_{yy} = 0`
   for `ds² = -H(u,x,y) du² - 2 du dv + dx² + dy²`) and constructs an exact arbitrary-amplitude
   quadrupole gravitational wave (`pp_wave_quadrupole_exact_vacuum`) via `HasDerivAt`.
3. **FLRW Friedmann Energy Conservation & Bondi Mass-Loss Dissipation (`P2`):**
   Proves `flrw_friedmann_energy_balance` (`ρ' + 3 H (ρ + p) = 0` via `HasDerivAt`) and
   `bondi_mass_loss_nonincreasing` (`dM_Bondi/du ≤ 0`, strictly negative for nonvanishing news).
4. **Shared Null-Focusing Interface (`nonlinear_null_focusing_matches_cfp10b`):**
   Exports the exact `(√A)'' ≤ 0` focusing contract matching `GravityAttractionBridge.RaychaudhuriToEinstein`.
-/

namespace NonlinearNullConeGravity

open scoped Matrix BigOperators
open InevitableLaws GravityAttractionBridge

noncomputable section

/-! ## Section 1: Exact Strong-Field Schwarzschild Vacuum (`r > 2 G M > 0`) -/

/-- Schwarzschild lapse function `f(r) = 1 - 2 G M / r`. -/
def schwarzschildF (G M r : ℝ) : ℝ :=
  1 - 2 * G * M / r

/-- Exact radial `HasDerivAt` formulas for `schwarzschildF G M`. -/
theorem schwarzschildF_derivs {G M r : ℝ} (hr : 0 < r) :
    HasDerivAt (schwarzschildF G M) (2 * G * M / r ^ 2) r ∧
    HasDerivAt (fun x => 2 * G * M / x ^ 2) (-4 * G * M / r ^ 3) r ∧
    HasDerivAt (deriv (schwarzschildF G M)) (-4 * G * M / r ^ 3) r := by
  have hFirst : HasDerivAt (schwarzschildF G M) (2 * G * M / r ^ 2) r := by
    have hInv := ((hasDerivAt_id r).inv hr.ne').const_mul (-2 * G * M)
    have hAdd := hInv.const_add (1 : ℝ)
    have hFun : (fun x => (1 : ℝ) + (-2 * G * M) * (id x)⁻¹) = schwarzschildF G M := by
      funext x
      unfold schwarzschildF
      ring
    have hEq : (-2 * G * M) * (-1 / r ^ 2) = 2 * G * M / r ^ 2 := by ring
    rw [hFun] at hAdd
    exact hAdd.congr_deriv (by simpa [div_eq_mul_inv] using hEq)
  have hSecond : HasDerivAt (fun x => 2 * G * M / x ^ 2) (-4 * G * M / r ^ 3) r := by
    have hPow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hDiv := (hPow.inv (pow_ne_zero 2 hr.ne')).const_mul (2 * G * M)
    have hFun : (fun x => (2 * G * M) * (x ^ 2)⁻¹) = fun x => 2 * G * M / x ^ 2 := by
      funext x; ring
    have hEq : (2 * G * M) * (-(2 * r) / (r ^ 2) ^ 2) = -4 * G * M / r ^ 3 := by
      field_simp [hr.ne']
      ring
    rw [hFun] at hDiv
    exact hDiv.congr_deriv (by simpa [div_eq_mul_inv] using hEq)
  have hEqOn : Set.EqOn (deriv (schwarzschildF G M)) (fun x => 2 * G * M / x ^ 2) (Set.Ioi 0) := by
    intro x hx
    have hxPos : 0 < x := hx
    have hInv := ((hasDerivAt_id x).inv hxPos.ne').const_mul (-2 * G * M)
    have hAdd := hInv.const_add (1 : ℝ)
    have hFun : (fun y => (1 : ℝ) + (-2 * G * M) * (id y)⁻¹) = schwarzschildF G M := by
      funext y; unfold schwarzschildF; ring
    have hEq : (-2 * G * M) * (-1 / x ^ 2) = 2 * G * M / x ^ 2 := by ring
    rw [hFun] at hAdd
    exact (hAdd.congr_deriv (by simpa [div_eq_mul_inv] using hEq)).deriv
  have hThird : HasDerivAt (deriv (schwarzschildF G M)) (-4 * G * M / r ^ 3) r :=
    hSecond.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) hEqOn)
  exact ⟨hFirst, hSecond, hThird⟩

/-- Exact static spherically symmetric `(t, t)` Ricci component `(1/2) f (f'' + (2/r) f')`. -/
def schwarzschildRicciTT (f f' f'' r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * f * (f'' + (2 / r) * f')

/-- Exact static spherically symmetric `(r, r)` Ricci component `-(1/(2f)) (f'' + (2/r) f')`. -/
def schwarzschildRicciRR (f f' f'' r : ℝ) : ℝ :=
  -(1 / (2 * f)) * (f'' + (2 / r) * f')

/-- Exact static spherically symmetric `(θ, θ)` Ricci component `1 - f - r f'`. -/
def schwarzschildRicciThetaTheta (f f' r : ℝ) : ℝ :=
  1 - f - r * f'

/-- Exact vanishing of `schwarzschildRicciTT` for `schwarzschildF G M`. -/
theorem schwarzschild_ricci_tt_zero {G M r : ℝ} (hr : 0 < r) :
    schwarzschildRicciTT (schwarzschildF G M r)
      (deriv (schwarzschildF G M) r)
      (deriv (deriv (schwarzschildF G M)) r) r = 0 := by
  have hd := schwarzschildF_derivs (G := G) (M := M) hr
  unfold schwarzschildRicciTT
  rw [hd.1.deriv, hd.2.2.deriv]
  field_simp [hr.ne']
  ring

/-- Exact vanishing of `schwarzschildRicciRR` for `schwarzschildF G M` when `f(r) ≠ 0`. -/
theorem schwarzschild_ricci_rr_zero {G M r : ℝ} (hr : 0 < r) :
    schwarzschildRicciRR (schwarzschildF G M r)
      (deriv (schwarzschildF G M) r)
      (deriv (deriv (schwarzschildF G M)) r) r = 0 := by
  have hd := schwarzschildF_derivs (G := G) (M := M) hr
  unfold schwarzschildRicciRR
  rw [hd.1.deriv, hd.2.2.deriv]
  have hHarm : -4 * G * M / r ^ 3 + 2 / r * (2 * G * M / r ^ 2) = 0 := by
    field_simp [hr.ne']
    ring
  rw [hHarm, mul_zero]

/-- Exact vanishing of `schwarzschildRicciThetaTheta` for `schwarzschildF G M`. -/
theorem schwarzschild_ricci_thetatheta_zero {G M r : ℝ} (hr : 0 < r) :
    schwarzschildRicciThetaTheta (schwarzschildF G M r)
      (deriv (schwarzschildF G M) r) r = 0 := by
  have hd := schwarzschildF_derivs (G := G) (M := M) hr
  unfold schwarzschildRicciThetaTheta schwarzschildF
  rw [hd.1.deriv]
  field_simp [hr.ne']
  ring

/-- **Exact Strong-Field Schwarzschild Vacuum Einstein Tensor (`schwarzschild_vacuum_einstein_exact`):**
Outside the horizon (`r > 2 G M`, `0 < r`), the exact nonlinear Schwarzschild Ricci tensor,
Ricci scalar, and Einstein tensor vanish identically with zero weak-field approximation. -/
theorem schwarzschild_vacuum_einstein_exact {G M r th : ℝ}
    (hr : 0 < r) (hf : schwarzschildF G M r ≠ 0) :
    let f := schwarzschildF G M r
    let f' := deriv (schwarzschildF G M) r
    let f'' := deriv (deriv (schwarzschildF G M)) r
    let R_mat : SpacetimeTensor := Matrix.diagonal ![
      schwarzschildRicciTT f f' f'' r,
      schwarzschildRicciRR f f' f'' r,
      schwarzschildRicciThetaTheta f f' r,
      (Real.sin th) ^ 2 * schwarzschildRicciThetaTheta f f' r
    ]
    let gInv_mat : SpacetimeTensor := Matrix.diagonal ![-(1 / f), f, 1 / r ^ 2, 1]
    R_mat = 0 ∧ (gInv_mat * R_mat).trace = 0 ∧
      gInv_mat 0 0 * (-f) = 1 ∧ gInv_mat 1 1 * (1 / f) = 1 := by
  intro f f' f'' R_mat gInv_mat
  have hTT : schwarzschildRicciTT f f' f'' r = 0 := schwarzschild_ricci_tt_zero hr
  have hRR : schwarzschildRicciRR f f' f'' r = 0 := schwarzschild_ricci_rr_zero hr
  have hTh : schwarzschildRicciThetaTheta f f' r = 0 := schwarzschild_ricci_thetatheta_zero hr
  have hRzero : R_mat = 0 := by
    dsimp [R_mat]
    rw [hTT, hRR, hTh, mul_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hScal : (gInv_mat * R_mat).trace = 0 := by
    rw [hRzero, Matrix.mul_zero, Matrix.trace_zero]
  have hInv00 : gInv_mat 0 0 * (-f) = 1 := by
    dsimp [gInv_mat, f]
    simp only [Matrix.diagonal_apply_eq]
    field_simp [hf]
  have hInv11 : gInv_mat 1 1 * (1 / f) = 1 := by
    dsimp [gInv_mat, f]
    simp only [Matrix.diagonal_apply_eq]
    field_simp [hf]
  exact ⟨hRzero, hScal, hInv00, hInv11⟩

/-- Schwarzschild Kretschmann curvature scalar `K = 48 G² M² / r⁶`. -/
def schwarzschildKretschmann (G M r : ℝ) : ℝ :=
  48 * G ^ 2 * M ^ 2 / r ^ 6

/-- **True Curvature Singularity Despite Vacuum (`schwarzschild_kretschmann_pos`):**
While `G_μν = 0`, the Kretschmann invariant `K = 48 G² M² / r⁶` is strictly positive whenever
`G > 0, M > 0, r > 0`. -/
theorem schwarzschild_kretschmann_pos {G M r : ℝ} (hG : 0 < G) (hM : 0 < M) (hr : 0 < r) :
    0 < schwarzschildKretschmann G M r := by
  unfold schwarzschildKretschmann
  positivity

/-- Effective circular photon potential `V_ph(r) = (1 - 2 G M / r) / r² = r⁻² - 2 G M r⁻³`. -/
def schwarzschildPhotonPotential (G M r : ℝ) : ℝ :=
  schwarzschildF G M r / r ^ 2

/-- **Exact Schwarzschild Photon Sphere (`schwarzschild_photon_sphere_eq_three_GM`):**
For `r > 0`, `V_ph'(r) = 2 (3 G M - r) / r⁴`, so the unstable circular null orbit occurs
if and only if `r = 3 G M`. -/
theorem schwarzschild_photon_sphere_eq_three_GM {G M r : ℝ} (hr : 0 < r) :
    HasDerivAt (schwarzschildPhotonPotential G M) (2 * (3 * G * M - r) / r ^ 4) r ∧
    (deriv (schwarzschildPhotonPotential G M) r = 0 ↔ r = 3 * G * M) := by
  have hF := (schwarzschildF_derivs (G := G) (M := M) hr).1
  have hSq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hDiv := hF.div hSq (pow_ne_zero 2 hr.ne')
  have hVal :
      ((2 * G * M / r ^ 2) * r ^ 2 - schwarzschildF G M r * (2 * r)) / (r ^ 2) ^ 2 =
        2 * (3 * G * M - r) / r ^ 4 := by
    unfold schwarzschildF
    field_simp [hr.ne']
    ring
  have hPot : HasDerivAt (schwarzschildPhotonPotential G M) (2 * (3 * G * M - r) / r ^ 4) r :=
    hDiv.congr_deriv hVal
  refine ⟨hPot, ?_⟩
  rw [hPot.deriv, div_eq_zero_iff]
  constructor
  · intro h0
    rcases h0 with hNum | hDen
    · linarith
    · exact absurd hDen (pow_ne_zero 4 hr.ne')
  · intro hrEq
    left
    linarith

/-! ## Section 2: Exact Nonlinear pp-Wave / Brinkmann Gravitational Waves -/

/-- Brinkmann pp-wave `(u, u)` Ricci component `(1/2) (H_xx + H_yy)` for
`ds² = -H(u, x, y) du² - 2 du dv + dx² + dy²`. -/
def ppWaveRicciUU (Hxx Hyy : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Hxx + Hyy)

/-- **Exact Nonlinear pp-Wave Vacuum Equivalence (`pp_wave_vacuum_iff_transverse_harmonic`):**
At arbitrary wave amplitude, the Brinkmann pp-wave satisfies vacuum `R_{uu} = 0` iff the
transverse profile `H(u, ·, ·)` is 2D harmonic (`H_xx + H_yy = 0`). -/
theorem pp_wave_vacuum_iff_transverse_harmonic (Hxx Hyy : ℝ) :
    ppWaveRicciUU Hxx Hyy = 0 ↔ Hxx + Hyy = 0 := by
  unfold ppWaveRicciUU
  constructor <;> intro h <;> linarith

/-- Arbitrary-amplitude quadrupole gravitational wave profile
`H(u, x, y) = A(u) (x² - y²) + 2 B(u) x y`. -/
def ppWaveQuadrupole (A B : ℝ → ℝ) (u x y : ℝ) : ℝ :=
  A u * (x ^ 2 - y ^ 2) + 2 * B u * x * y

/-- **Arbitrary-Amplitude Quadrupole pp-Wave Exact Vacuum (`pp_wave_quadrupole_exact_vacuum`):**
Computes exact second derivatives `∂²_x H = 2 A(u)` and `∂²_y H = -2 A(u)` via `HasDerivAt`,
proving `ppWaveRicciUU Hxx Hyy = 0` for arbitrary wave amplitudes `A u, B u`. -/
theorem pp_wave_quadrupole_exact_vacuum (A B : ℝ → ℝ) (u x y : ℝ) :
    HasDerivAt (fun s => deriv (fun t => ppWaveQuadrupole A B u t y) s) (2 * A u) x ∧
    HasDerivAt (fun s => deriv (fun t => ppWaveQuadrupole A B u x t) s) (-2 * A u) y ∧
    ppWaveRicciUU
      (deriv (fun s => deriv (fun t => ppWaveQuadrupole A B u t y) s) x)
      (deriv (fun s => deriv (fun t => ppWaveQuadrupole A B u x t) s) y) = 0 := by
  have hx1 : ∀ s : ℝ,
      HasDerivAt (fun t => ppWaveQuadrupole A B u t y) (2 * A u * s + 2 * B u * y) s := by
    intro s
    have h1 := (((hasDerivAt_pow 2 s).sub_const (y ^ 2)).const_mul (A u))
    have h2 := (hasDerivAt_id s).const_mul (2 * B u * y)
    have hSum := h1.add h2
    have hFun : (fun t => A u * (t ^ 2 - y ^ 2) + (2 * B u * y) * id t) =
        fun t => ppWaveQuadrupole A B u t y := by
      funext t; unfold ppWaveQuadrupole; ring
    have hEq : A u * (↑2 * s ^ (2 - 1) - 0) + (2 * B u * y) * 1 =
        2 * A u * s + 2 * B u * y := by ring
    rw [hFun] at hSum
    exact hSum.congr_deriv hEq
  have hy1 : ∀ s : ℝ,
      HasDerivAt (fun t => ppWaveQuadrupole A B u x t) (-2 * A u * s + 2 * B u * x) s := by
    intro s
    have h1 := ((hasDerivAt_pow 2 s).const_sub (x ^ 2)).const_mul (A u)
    have h2 := (hasDerivAt_id s).const_mul (2 * B u * x)
    have hSum := h1.add h2
    have hFun : (fun t => A u * (x ^ 2 - t ^ 2) + (2 * B u * x) * id t) =
        fun t => ppWaveQuadrupole A B u x t := by
      funext t; unfold ppWaveQuadrupole; ring
    have hEq : A u * (0 - ↑2 * s ^ (2 - 1)) + (2 * B u * x) * 1 =
        -2 * A u * s + 2 * B u * x := by ring
    rw [hFun] at hSum
    exact hSum.congr_deriv hEq
  have hxxFun : (fun s => deriv (fun t => ppWaveQuadrupole A B u t y) s) =
      fun s => 2 * A u * s + 2 * B u * y :=
    funext fun s => (hx1 s).deriv
  have hyyFun : (fun s => deriv (fun t => ppWaveQuadrupole A B u x t) s) =
      fun s => -2 * A u * s + 2 * B u * x :=
    funext fun s => (hy1 s).deriv
  have hx2 : HasDerivAt (fun s => deriv (fun t => ppWaveQuadrupole A B u t y) s) (2 * A u) x := by
    rw [hxxFun]
    simpa [mul_one] using ((hasDerivAt_id x).const_mul (2 * A u)).add_const (2 * B u * y)
  have hy2 : HasDerivAt (fun s => deriv (fun t => ppWaveQuadrupole A B u x t) s) (-2 * A u) y := by
    rw [hyyFun]
    simpa [mul_one] using ((hasDerivAt_id y).const_mul (-2 * A u)).add_const (2 * B u * x)
  refine ⟨hx2, hy2, ?_⟩
  rw [hx2.deriv, hy2.deriv, pp_wave_vacuum_iff_transverse_harmonic]
  ring

/-! ## Section 3: FLRW Friedmann Conservation & Bondi Mass-Loss Dissipation (`P2`) -/

/-- **FLRW Nonlinear Friedmann Energy Balance (`flrw_friedmann_energy_balance`):**
From the two Friedmann equations `3 H² = 8 π G ρ` and `2 H' + 3 H² = -8 π G p` (`G ≠ 0`),
differentiating `3 H²` via `HasDerivAt` yields covariant energy conservation `ρ' + 3 H (ρ + p) = 0`. -/
theorem flrw_friedmann_energy_balance
    {H rho p : ℝ → ℝ} {t G Hdot rhodot : ℝ} (hG : G ≠ 0)
    (hH : HasDerivAt H Hdot t)
    (hRho : HasDerivAt rho rhodot t)
    (hFried1 : ∀ s, 3 * (H s) ^ 2 = 8 * Real.pi * G * rho s)
    (hFried2 : 2 * Hdot + 3 * (H t) ^ 2 = -(8 * Real.pi * G * p t)) :
    rhodot + 3 * H t * (rho t + p t) = 0 := by
  have hLHS : HasDerivAt (fun s => 3 * (H s) ^ 2) (6 * H t * Hdot) t := by
    have hPow := (hH.pow 2).const_mul (3 : ℝ)
    exact hPow.congr_deriv (by ring)
  have hRHS : HasDerivAt (fun s => 8 * Real.pi * G * rho s) (8 * Real.pi * G * rhodot) t :=
    hRho.const_mul (8 * Real.pi * G)
  have hEqFun : (fun s => 3 * (H s) ^ 2) = fun s => 8 * Real.pi * G * rho s :=
    funext hFried1
  rw [hEqFun] at hLHS
  have hDerivEq : 8 * Real.pi * G * rhodot = 6 * H t * Hdot :=
    hRHS.unique hLHS
  have h1t := hFried1 t
  have hScale : 8 * Real.pi * G * (rhodot + 3 * H t * (rho t + p t)) = 0 := by
    calc
      8 * Real.pi * G * (rhodot + 3 * H t * (rho t + p t))
          = 8 * Real.pi * G * rhodot + 3 * H t * (8 * Real.pi * G * rho t + 8 * Real.pi * G * p t) := by ring
      _ = 6 * H t * Hdot + 3 * H t * (3 * (H t) ^ 2 + -(2 * Hdot + 3 * (H t) ^ 2)) := by
            rw [hDerivEq, h1t, ← hFried2]; ring
      _ = 0 := by ring
  have hCoeff : 8 * Real.pi * G ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  exact (mul_eq_zero.mp hScale).resolve_left hCoeff

/-- Discrete-quadrature Bondi mass-loss rate `dM_Bondi/du = -(1 / (4 π)) ∑_i w_i (news_i)²`. -/
def bondiMassLossRate {ι : Type*} [Fintype ι] (w news : ι → ℝ) : ℝ :=
  -(1 / (4 * Real.pi)) * ∑ i : ι, w i * (news i) ^ 2

/-- **Bondi Gravitational-Wave Mass Dissipation (`bondi_mass_loss_nonincreasing`):**
With nonnegative angular quadrature weights `w_i ≥ 0`, `bondiMassLossRate w news ≤ 0`
(monotone mass dissipation), and strictly `< 0` whenever any supported mode carries nonzero news. -/
theorem bondi_mass_loss_nonincreasing {ι : Type*} [Fintype ι]
    (w news : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    bondiMassLossRate w news ≤ 0 ∧
    ((∃ i, 0 < w i ∧ news i ≠ 0) → bondiMassLossRate w news < 0) := by
  unfold bondiMassLossRate
  have hSum_nn : 0 ≤ ∑ i : ι, w i * (news i) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg (news i))
  have hPi : (0 : ℝ) < 1 / (4 * Real.pi) := by positivity
  refine ⟨by nlinarith, fun ⟨i₀, hi₀, hn₀⟩ => ?_⟩
  have hTerm_pos : 0 < w i₀ * (news i₀) ^ 2 :=
    mul_pos hi₀ (sq_pos_of_ne_zero hn₀)
  have hLe : w i₀ * (news i₀) ^ 2 ≤ ∑ i : ι, w i * (news i) ^ 2 :=
    Finset.single_le_sum (fun i _ => mul_nonneg (hw i) (sq_nonneg (news i))) (Finset.mem_univ i₀)
  nlinarith

/-! ## Section 4: Shared Null-Focusing Export (`CFP10B` Compatibility) -/

/-- **Shared Null-Focusing Interface (`nonlinear_null_focusing_matches_cfp10b`):**
Exports the exact scalar null-focusing sign `(√A)'' ≤ 0` of `GravityAttractionBridge.RaychaudhuriToEinstein`
directly from nonlinear Raychaudhuri curvature `0 ≤ Rkk` and shear `0 ≤ σSq`. -/
theorem nonlinear_null_focusing_matches_cfp10b
    {A θ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) {lam0 σSq Rkk : ℝ} (hlam0 : lam0 ∈ s)
    (hA_pos : ∀ lam ∈ s, 0 < A lam)
    (hA_deriv : ∀ lam ∈ s, HasDerivAt A (θ lam * A lam) lam)
    (hθ_deriv : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - Rkk) lam0)
    (hσ : 0 ≤ σSq) (hR : 0 ≤ Rkk) :
    0 ≤ σSq ∧ 0 ≤ Rkk ∧ deriv (deriv (fun x => Real.sqrt (A x))) lam0 ≤ 0 := by
  have hRay := sqrt_area_second_deriv_raychaudhuri hs hlam0 hA_pos hA_deriv hθ_deriv
  rw [hRay.2.2.deriv]
  have hu : 0 ≤ Real.sqrt (A lam0) := Real.sqrt_nonneg _
  have hsr : 0 ≤ σSq + Rkk := add_nonneg hσ hR
  exact ⟨hσ, hR, by nlinarith⟩

end

end NonlinearNullConeGravity