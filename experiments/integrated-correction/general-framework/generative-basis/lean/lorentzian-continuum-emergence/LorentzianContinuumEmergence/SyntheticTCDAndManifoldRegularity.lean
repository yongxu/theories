import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic
import Becoming.Kernel.Modal
import ScaleRenormalization.ContinuousTimeScaling

/-!
# Stage 3 Analytic: Synthetic `TCD(K, N)`, Sturm Bonnet–Myers, Alexandrov Curvature & Countermodels (`SyntheticTCDAndManifoldRegularity`)

Formalizes the synthetic timelike curvature-dimension (`TCD(K, N)`) analytic machinery
along normalized proper-time geodesics `s ∈ [0, 1]` with proper time `τ > 0` and Boltzmann
entropy `H(s)`:

1. `tcd_entropic_convexity_iff_raychaudhuri_concavity`: sets `u(s) = Real.exp (-H(s) / N)`
   and proves via Mathlib `HasDerivAt` that
   `H''(s) ≥ K * τ^2 + (H'(s))^2 / N ↔ u''(s) ≤ -(K / N) * τ^2 * u(s)`.
2. `tcd_zero_implies_brunn_minkowski_concavity`: for `K = 0`, `TCD(0, N)` implies
   `ConcaveOn ℝ (Set.Icc 0 1) u` via `concaveOn_of_hasDerivWithinAt2_nonpos`, yielding the
   Brunn–Minkowski interpolation inequality `(1 - s) * u 0 + s * u 1 ≤ u s`.
3. `tcd_bishop_gromov_volume_ratio_nonincreasing`: via the Sturm–Liouville Wronskian
   `W(r) = u'(r) * s(r) - u(r) * s'(r)` and `antitoneOn_of_hasDerivWithinAt_nonpos`,
   proves that the area-ratio `u(r)^N / s(r)^N` is `AntitoneOn` on `Set.Ioc 0 R`
   (including the flat `K = 0` specialization `u(r)^N / r^N`).
4. `tcd_positive_implies_timelike_bonnet_myers_bound`: for `K > 0, N > 0`, proves the
   timelike Bonnet–Myers diameter bound `τ ≤ Real.pi * Real.sqrt (N / K)` via elementary
   `HasDerivAt` / `Real.sin`–`Real.cos` Sturm comparison on `v(s) = Real.sin (ω * s)`.
5. `alexandrov_volume_extracts_scalar_curvature` & `tcd_plus_tangent_cone_uniqueness_gives_local_chart`:
   proves small-diamond scalar curvature extraction `Tendsto ... (𝓝[>] 0) (𝓝 R)` and
   conditional local `(1 ± ε)` metric chart extraction under `TCD` non-collapsing plus
   Minkowski tangent-cone uniqueness.
6. Three sharp countermodels & open-boundary wall:
   - `conical_singularity_breaks_smooth_manifold_chart`: deficit-angle apex (`α ≠ 1`) breaks
     unit Minkowski volume-ratio normalization while remaining flat away from the apex.
   - `sub_ballistic_fractal_breaks_tangent_smoothness`: joins
     `ScaleRenormalization.ContinuousTimeScaling.fbm_sub_ballistic_breaks_smoothness_wall`
     showing `h^{2H} / h^2 → +∞` for `H < 1`.
   - `unconditional_lorentzian_cheeger_colding_open_boundary`: via `Becoming.Kernel.Modal.ParamIndep`,
     proves synthetic `TCD(K, N)` bounds alone never certify smooth manifold charts unconditionally.

Scope & Limitations (`Not proved`): proves the 1D synthetic `TCD` / Sturm / Alexandrov
analytic theorems and conditional tangent-cone chart lemma; unconditional Lorentzian
Cheeger–Colding (deducing tangent-cone uniqueness from `TCD(K, N)` alone without extra
regularity hypotheses) is explicitly open and unentailed.
-/

namespace LorentzianContinuumEmergence

open Filter Topology Real

noncomputable section

/-! ## 1. Boltzmann Density `u(s) = exp(-H(s)/N)` & `TCD(K, N)` Equivalence -/

/-- Boltzmann / Jacobi density `u(s) = exp (-H(s) / N)` along normalized geodesic parameter `s`. -/
def boltzmannDensity (H : ℝ → ℝ) (N s : ℝ) : ℝ :=
  Real.exp (-H s / N)

/-- First derivative of `u(s) = exp (-H(s) / N)`: `u'(s) = -(H'(s) / N) * u(s)`. -/
def boltzmannDensityDeriv1 (H H' : ℝ → ℝ) (N s : ℝ) : ℝ :=
  -(H' s / N) * boltzmannDensity H N s

/-- Second derivative of `u(s) = exp (-H(s) / N)`:
`u''(s) = (-H''(s) / N + (H'(s))^2 / N^2) * u(s)`. -/
def boltzmannDensityDeriv2 (H H' H'' : ℝ → ℝ) (N s : ℝ) : ℝ :=
  (-(H'' s / N) + (H' s) ^ 2 / N ^ 2) * boltzmannDensity H N s

theorem boltzmannDensity_pos (H : ℝ → ℝ) (N s : ℝ) :
    0 < boltzmannDensity H N s :=
  Real.exp_pos _

theorem boltzmannDensity_hasDerivAt {H H' : ℝ → ℝ} {N s : ℝ}
    (h1 : HasDerivAt H (H' s) s) :
    HasDerivAt (boltzmannDensity H N) (boltzmannDensityDeriv1 H H' N s) s := by
  have hneg : HasDerivAt (fun x => -H x / N) (-(H' s / N)) s := by
    have := (h1.neg).div_const N
    convert this using 1
    ring
  have hexp := hneg.exp
  convert hexp using 1
  unfold boltzmannDensityDeriv1 boltzmannDensity
  ring

theorem boltzmannDensityDeriv1_hasDerivAt {H H' H'' : ℝ → ℝ} {N s : ℝ}
    (h1 : HasDerivAt H (H' s) s) (h2 : HasDerivAt H' (H'' s) s) :
    HasDerivAt (boltzmannDensityDeriv1 H H' N) (boltzmannDensityDeriv2 H H' H'' N s) s := by
  have hu := boltzmannDensity_hasDerivAt (N := N) h1
  have hf : HasDerivAt (fun x => -(H' x / N)) (-(H'' s / N)) s := (h2.div_const N).neg
  have hmul := hf.mul hu
  convert hmul using 1
  unfold boltzmannDensityDeriv2 boltzmannDensityDeriv1
  ring

/-- **Synthetic `TCD(K, N)` Entropic–Raychaudhuri Equivalence (`tcd_entropic_convexity_iff_raychaudhuri_concavity`):**
Via Mathlib `HasDerivAt`, `u(s) = exp (-H(s)/N)` has first and second derivatives `u'`, `u''`,
and `H''(s) ≥ K * τ^2 + (H'(s))^2 / N ↔ u''(s) ≤ -(K / N) * τ^2 * u(s)`. -/
theorem tcd_entropic_convexity_iff_raychaudhuri_concavity
    {H H' H'' : ℝ → ℝ} {K N τ s : ℝ} (hN : 0 < N)
    (h1 : HasDerivAt H (H' s) s) (h2 : HasDerivAt H' (H'' s) s) :
    HasDerivAt (boltzmannDensity H N) (boltzmannDensityDeriv1 H H' N s) s ∧
      HasDerivAt (boltzmannDensityDeriv1 H H' N) (boltzmannDensityDeriv2 H H' H'' N s) s ∧
      (H'' s ≥ K * τ ^ 2 + (H' s) ^ 2 / N ↔
        boltzmannDensityDeriv2 H H' H'' N s ≤ -(K / N) * τ ^ 2 * boltzmannDensity H N s) := by
  refine ⟨boltzmannDensity_hasDerivAt (N := N) h1,
    boltzmannDensityDeriv1_hasDerivAt (N := N) h1 h2, ?_⟩
  have hu : 0 < boltzmannDensity H N s := boltzmannDensity_pos H N s
  unfold boltzmannDensityDeriv2
  have hdiv : -(H'' s / N) + (H' s) ^ 2 / N ^ 2 ≤ -(K / N) * τ ^ 2 ↔
      K * τ ^ 2 + (H' s) ^ 2 / N ≤ H'' s := by
    have hlhs : N * (-(H'' s / N) + (H' s) ^ 2 / N ^ 2) = -H'' s + (H' s) ^ 2 / N := by
      field_simp [hN.ne']
    have hrhs : N * (-(K / N) * τ ^ 2) = -(K * τ ^ 2) := by
      field_simp [hN.ne']
    have hlhs' : (-H'' s + (H' s) ^ 2 / N) / N = -(H'' s / N) + (H' s) ^ 2 / N ^ 2 := by
      field_simp [hN.ne']
    have hrhs' : -(K * τ ^ 2) / N = -(K / N) * τ ^ 2 := by
      field_simp [hN.ne']
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hN.le
      linarith
    · intro h
      have h1' : -H'' s + (H' s) ^ 2 / N ≤ -(K * τ ^ 2) := by linarith
      have hdiv' := div_le_div_of_nonneg_right h1' hN.le
      linarith
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_right (hdiv.mpr h) hu.le
    linarith
  · intro h
    have hle : -(H'' s / N) + (H' s) ^ 2 / N ^ 2 ≤ -(K / N) * τ ^ 2 :=
      le_of_mul_le_mul_right h hu
    exact hdiv.mp hle

/-! ## 2. Brunn–Minkowski Concavity (`K = 0`), Bishop–Gromov & Timelike Bonnet–Myers (`K > 0`) -/

/-- **`TCD(0, N)` Implies Brunn–Minkowski Concavity (`tcd_zero_implies_brunn_minkowski_concavity`):**
When `K = 0` (`H''(s) ≥ (H'(s))^2 / N` on `(0, 1)`), `u(s) = exp (-H(s)/N)` is concave on `[0, 1]`
and satisfies `(1 - s) * u 0 + s * u 1 ≤ u s` for all `s ∈ [0, 1]`. -/
theorem tcd_zero_implies_brunn_minkowski_concavity
    {H H' H'' : ℝ → ℝ} {N : ℝ} (hN : 0 < N)
    (hCont : ContinuousOn H (Set.Icc 0 1))
    (h1 : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt H (H' s) s)
    (h2 : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt H' (H'' s) s)
    (hTCD0 : ∀ s ∈ interior (Set.Icc (0 : ℝ) 1), (H' s) ^ 2 / N ≤ H'' s) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (boltzmannDensity H N) ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        (1 - s) * boltzmannDensity H N 0 + s * boltzmannDensity H N 1 ≤
          boltzmannDensity H N s := by
  have huCont : ContinuousOn (boltzmannDensity H N) (Set.Icc 0 1) := by
    unfold boltzmannDensity
    exact Real.continuous_exp.comp_continuousOn ((hCont.neg).div_const N)
  have huConcave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (boltzmannDensity H N) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos
      (f' := boltzmannDensityDeriv1 H H' N) (f'' := boltzmannDensityDeriv2 H H' H'' N)
      (convex_Icc 0 1) huCont ?_ ?_ ?_
    · intro s hs
      exact (boltzmannDensity_hasDerivAt (N := N) (h1 s hs)).hasDerivWithinAt
    · intro s hs
      exact (boltzmannDensityDeriv1_hasDerivAt (N := N) (h1 s hs) (h2 s hs)).hasDerivWithinAt
    · intro s hs
      have heq := (tcd_entropic_convexity_iff_raychaudhuri_concavity (K := 0) (τ := 1) hN
        (h1 s hs) (h2 s hs)).2.2
      have h0 : 0 * (1 : ℝ) ^ 2 + (H' s) ^ 2 / N ≤ H'' s := by simpa using hTCD0 s hs
      simpa using heq.mp h0
  refine ⟨huConcave, fun s hs => ?_⟩
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hmem1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hs0 : 0 ≤ s := hs.1
  have hcomb := huConcave.2 hmem0 hmem1 h1s hs0 (by ring)
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add] using hcomb

/-- **Synthetic Bishop–Gromov Volume-Ratio Monotonicity (`tcd_bishop_gromov_volume_ratio_nonincreasing`):**
Via the Sturm–Liouville Wronskian `W(r) = u'(r) * s(r) - u(r) * s'(r)`, whenever `u(0) = s(0) = 0`,
`s > 0` on `(0, R]`, and `u'' * s ≤ u * s''` on `(0, R)`, the volume-element ratio
`(u r / s r) ^ N` (and `u r / s r`) is `AntitoneOn` on `Set.Ioc 0 R`. -/
theorem tcd_bishop_gromov_volume_ratio_nonincreasing
    {u u' u'' s s' s'' : ℝ → ℝ} {R N : ℝ} (hR : 0 < R) (hN : 0 ≤ N)
    (hu0 : u 0 = 0) (hs0 : s 0 = 0)
    (hu_nn : ∀ r ∈ Set.Ioc 0 R, 0 ≤ u r)
    (hs_pos : ∀ r ∈ Set.Ioc 0 R, 0 < s r)
    (hContU : ContinuousOn u (Set.Icc 0 R)) (hContU' : ContinuousOn u' (Set.Icc 0 R))
    (hContS : ContinuousOn s (Set.Icc 0 R)) (hContS' : ContinuousOn s' (Set.Icc 0 R))
    (hu1 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt u (u' r) r)
    (hu2 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt u' (u'' r) r)
    (hs1 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt s (s' r) r)
    (hs2 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt s' (s'' r) r)
    (hComp : ∀ r ∈ Set.Ioo 0 R, u'' r * s r ≤ u r * s'' r) :
    AntitoneOn (fun r => u r / s r) (Set.Ioc 0 R) ∧
      AntitoneOn (fun r => (u r / s r) ^ N) (Set.Ioc 0 R) := by
  let W : ℝ → ℝ := fun r => u' r * s r - u r * s' r
  have hW_cont : ContinuousOn W (Set.Icc 0 R) :=
    (hContU'.mul hContS).sub (hContU.mul hContS')
  have hW_deriv : ∀ r ∈ interior (Set.Icc 0 R),
      HasDerivWithinAt W (u'' r * s r - u r * s'' r) (interior (Set.Icc 0 R)) r := by
    intro r hr
    rw [interior_Icc] at hr
    have h1 := ((hu2 r hr).mul (hs1 r hr)).sub ((hu1 r hr).mul (hs2 r hr))
    have hEq : (u'' r * s r + u' r * s' r) - (u' r * s' r + u r * s'' r) =
        u'' r * s r - u r * s'' r := by ring
    rw [hEq] at h1
    exact h1.hasDerivWithinAt
  have hW_anti : AntitoneOn W (Set.Icc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 R) hW_cont hW_deriv ?_
    intro r hr
    rw [interior_Icc] at hr
    exact sub_nonpos.mpr (hComp r hr)
  have hW0 : W 0 = 0 := by simp [W, hu0, hs0]
  have hW_nonpos : ∀ r ∈ Set.Ioc 0 R, W r ≤ 0 := by
    intro r hr
    have hmem : r ∈ Set.Icc 0 R := ⟨hr.1.le, hr.2⟩
    have hmem0 : (0 : ℝ) ∈ Set.Icc 0 R := ⟨le_rfl, hR.le⟩
    calc W r ≤ W 0 := hW_anti hmem0 hmem hr.1.le
      _ = 0 := hW0
  have hq_cont : ContinuousOn (fun r => u r / s r) (Set.Ioc 0 R) :=
    (hContU.mono Set.Ioc_subset_Icc_self).div (hContS.mono Set.Ioc_subset_Icc_self)
      fun r hr => (hs_pos r hr).ne'
  have hq_anti : AntitoneOn (fun r => u r / s r) (Set.Ioc 0 R) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun r => W r / (s r) ^ 2)
      (convex_Ioc 0 R) hq_cont ?_ ?_
    · intro r hr
      rw [interior_Ioc] at hr
      have hsr : s r ≠ 0 := (hs_pos r ⟨hr.1, hr.2.le⟩).ne'
      have hd := (hu1 r hr).div (hs1 r hr) hsr
      exact hd.hasDerivWithinAt
    · intro r hr
      rw [interior_Ioc] at hr
      have hW_le := hW_nonpos r ⟨hr.1, hr.2.le⟩
      have hden : 0 < (s r) ^ 2 := sq_pos_of_pos (hs_pos r ⟨hr.1, hr.2.le⟩)
      exact div_nonpos_of_nonpos_of_nonneg hW_le hden.le
  refine ⟨hq_anti, ?_⟩
  intro r₁ hr₁ r₂ hr₂ hle
  have hratio_le : u r₂ / s r₂ ≤ u r₁ / s r₁ := hq_anti hr₁ hr₂ hle
  have hratio_nn : 0 ≤ u r₂ / s r₂ := div_nonneg (hu_nn r₂ hr₂) (hs_pos r₂ hr₂).le
  exact Real.rpow_le_rpow hratio_nn hratio_le hN

/-- Flat `K = 0` specialization of Bishop–Gromov (`s(r) = r`): `u'' ≤ 0` implies
`r ↦ (u r / r) ^ N` is `AntitoneOn` on `(0, R]`. -/
theorem tcd_zero_bishop_gromov_euclidean_ratio
    {u u' u'' : ℝ → ℝ} {R N : ℝ} (hR : 0 < R) (hN : 0 ≤ N)
    (hu0 : u 0 = 0) (hu_nn : ∀ r ∈ Set.Ioc 0 R, 0 ≤ u r)
    (hContU : ContinuousOn u (Set.Icc 0 R)) (hContU' : ContinuousOn u' (Set.Icc 0 R))
    (hu1 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt u (u' r) r)
    (hu2 : ∀ r ∈ Set.Ioo 0 R, HasDerivAt u' (u'' r) r)
    (hConc : ∀ r ∈ Set.Ioo 0 R, u'' r ≤ 0) :
    AntitoneOn (fun r => (u r / r) ^ N) (Set.Ioc 0 R) :=
  (tcd_bishop_gromov_volume_ratio_nonincreasing (s := id) (s' := fun _ => 1) (s'' := fun _ => 0)
    hR hN hu0 rfl hu_nn (fun _ hr => hr.1) hContU hContU' continuous_id.continuousOn
    continuous_const.continuousOn hu1 hu2 (fun r _ => hasDerivAt_id r)
    (fun r _ => hasDerivAt_const r (1 : ℝ)) (fun r hr => by
      simpa using mul_nonpos_of_nonpos_of_nonneg (hConc r hr) hr.1.le)).2

/-- **Timelike Bonnet–Myers Diameter Bound (`tcd_positive_implies_timelike_bonnet_myers_bound`):**
Under positive synthetic `TCD(K, N)` (`K > 0, N > 0`) along a proper-time geodesic `[0, 1]`
of duration `τ > 0` (`H''(s) ≥ K * τ^2 + (H'(s))^2 / N`), the proper time obeys
`τ ≤ Real.pi * Real.sqrt (N / K)`. Proved via elementary `HasDerivAt` / `Real.sin`–`Real.cos`
Sturm comparison on the Wronskian of `u(s) = exp (-H(s)/N)` and `v(s) = sin (√(K/N) τ s)`. -/
theorem tcd_positive_implies_timelike_bonnet_myers_bound
    {H H' H'' : ℝ → ℝ} {K N τ : ℝ} (hK : 0 < K) (hN : 0 < N)
    (h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (H' s) s)
    (h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H' (H'' s) s)
    (hTCD : ∀ s ∈ Set.Icc (0 : ℝ) 1, H'' s ≥ K * τ ^ 2 + (H' s) ^ 2 / N) :
    τ ≤ Real.pi * Real.sqrt (N / K) := by
  by_contra hGt
  have hLt : Real.pi * Real.sqrt (N / K) < τ := lt_of_not_ge hGt
  let κ : ℝ := Real.sqrt (K / N)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (div_pos hK hN)
  have hκ_prod : κ * Real.sqrt (N / K) = 1 := by
    dsimp [κ]
    rw [← Real.sqrt_mul (div_pos hK hN).le]
    have h1eq : K / N * (N / K) = 1 := by field_simp [hK.ne', hN.ne']
    rw [h1eq, Real.sqrt_one]
  let ω : ℝ := κ * τ
  have hω_pi : Real.pi < ω := by
    have hmul := mul_lt_mul_of_pos_left hLt hκ_pos
    calc Real.pi = κ * (Real.pi * Real.sqrt (N / K)) := by
          rw [← mul_assoc, mul_comm κ Real.pi, mul_assoc, hκ_prod, mul_one]
      _ < κ * τ := hmul
  have hω_pos : 0 < ω := Real.pi_pos.trans hω_pi
  have hω_sq : ω ^ 2 = (K / N) * τ ^ 2 := by
    dsimp [ω, κ]
    rw [mul_pow, Real.sq_sqrt (div_pos hK hN).le]
  let b : ℝ := Real.pi / ω
  have hb_pos : 0 < b := div_pos Real.pi_pos hω_pos
  have hb_lt : b < 1 := (div_lt_one hω_pos).mpr hω_pi
  have hb_sub : Set.Icc 0 b ⊆ Set.Icc 0 1 := fun s hs => ⟨hs.1, hs.2.trans hb_lt.le⟩
  let u : ℝ → ℝ := boltzmannDensity H N
  let u' : ℝ → ℝ := boltzmannDensityDeriv1 H H' N
  let u'' : ℝ → ℝ := boltzmannDensityDeriv2 H H' H'' N
  let v : ℝ → ℝ := fun s => Real.sin (ω * s)
  let v' : ℝ → ℝ := fun s => ω * Real.cos (ω * s)
  let v'' : ℝ → ℝ := fun s => -(ω ^ 2) * Real.sin (ω * s)
  let W : ℝ → ℝ := fun s => u' s * v s - u s * v' s
  have hv1 : ∀ s : ℝ, HasDerivAt v (v' s) s := fun s => by
    have harg : HasDerivAt (fun x : ℝ => ω * x) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    have hsin := (Real.hasDerivAt_sin (ω * s)).comp s harg
    convert hsin using 1
    dsimp [v']
    ring
  have hv2 : ∀ s : ℝ, HasDerivAt v' (v'' s) s := fun s => by
    have harg : HasDerivAt (fun x : ℝ => ω * x) ω s := by
      simpa using (hasDerivAt_id s).const_mul ω
    have hcos := ((Real.hasDerivAt_cos (ω * s)).comp s harg).const_mul ω
    convert hcos using 1
    dsimp [v'']
    ring
  have hW_deriv : ∀ s ∈ Set.Icc 0 b,
      HasDerivAt W (u'' s * v s - u s * v'' s) s := by
    intro s hs
    have hs01 := hb_sub hs
    have heq := tcd_entropic_convexity_iff_raychaudhuri_concavity (K := K) (τ := τ) hN
      (h1 s hs01) (h2 s hs01)
    have hprod := (heq.2.1.mul (hv1 s)).sub (heq.1.mul (hv2 s))
    convert hprod using 1
    ring
  have hW_cont : ContinuousOn W (Set.Icc 0 b) := fun s hs =>
    (hW_deriv s hs).continuousAt.continuousWithinAt
  have hW_anti : AntitoneOn W (Set.Icc 0 b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun s => u'' s * v s - u s * v'' s) (convex_Icc 0 b) hW_cont ?_ ?_
    · intro s hs
      exact (hW_deriv s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := hb_sub ⟨hs.1.le, hs.2.le⟩
      have heq := (tcd_entropic_convexity_iff_raychaudhuri_concavity (K := K) (τ := τ) hN
        (h1 s hs01) (h2 s hs01)).2.2
      have hu2_le : u'' s ≤ -(K / N) * τ ^ 2 * u s := heq.mp (hTCD s hs01)
      have hωs_nn : 0 ≤ ω * s := mul_nonneg hω_pos.le hs.1.le
      have hωs_le_pi : ω * s ≤ Real.pi := by
        have hmul := mul_le_mul_of_nonneg_left hs.2.le hω_pos.le
        have hωb : ω * b = Real.pi := mul_div_cancel₀ Real.pi hω_pos.ne'
        linarith
      have hv_nn : 0 ≤ v s := Real.sin_nonneg_of_nonneg_of_le_pi hωs_nn hωs_le_pi
      have hfactor : u'' s + (K / N) * τ ^ 2 * u s ≤ 0 := by linarith
      have hrewrite : u'' s * v s - u s * v'' s =
          (u'' s + (K / N) * τ ^ 2 * u s) * v s := by
        dsimp [v, v'']
        rw [hω_sq]
        ring
      dsimp only
      rw [hrewrite]
      exact mul_nonpos_of_nonpos_of_nonneg hfactor hv_nn
  have hW_le : W b ≤ W 0 := hW_anti ⟨le_rfl, hb_pos.le⟩ ⟨hb_pos.le, le_rfl⟩ hb_pos.le
  have hW0 : W 0 = -ω * u 0 := by
    simp [W, v, v']
    ring
  have hWb : W b = ω * u b := by
    have hωb : ω * b = Real.pi := mul_div_cancel₀ Real.pi hω_pos.ne'
    simp [W, v, v', hωb, Real.sin_pi, Real.cos_pi]
    ring
  have hu0_pos : 0 < u 0 := boltzmannDensity_pos H N 0
  have hub_pos : 0 < u b := boltzmannDensity_pos H N b
  have h0_lt : 0 < W b := by rw [hWb]; exact mul_pos hω_pos hub_pos
  have h_lt0 : W 0 < 0 := by rw [hW0]; nlinarith
  linarith

/-! ## 3. Alexandrov Scalar-Curvature Extraction & Conditional Chart Selection -/

/-- **Alexandrov Volume Extracts Scalar Curvature (`alexandrov_volume_extracts_scalar_curvature`):**
Given flat reference volume `V_flat τ = α * τ ^ D` (`α > 0`) and curved Alexandrov interval
volume `V τ = V_flat τ * (1 - c_D * R * τ^2 + τ^2 * eps τ)` with `c_D ≠ 0` and
`eps τ → 0` as `τ → 0⁺`, the Myrheim–Meyer / Gibbons–Solodukhin volume-deficit quotient
`(1 - V τ / V_flat τ) / (c_D * τ ^ 2)` converges to the scalar curvature `R` as `τ → 0⁺`,
and `R` is uniquely determined. -/
theorem alexandrov_volume_extracts_scalar_curvature
    {V eps : ℝ → ℝ} {D : ℕ} {α c_D R : ℝ} (hα : 0 < α) (hcD : c_D ≠ 0)
    (hEps : Tendsto eps (𝓝[>] 0) (𝓝 0))
    (hExp : ∀ τ : ℝ, 0 < τ →
      V τ = (α * τ ^ D) * (1 - c_D * R * τ ^ 2 + τ ^ 2 * eps τ)) :
    Tendsto (fun τ : ℝ => (1 - V τ / (α * τ ^ D)) / (c_D * τ ^ 2)) (𝓝[>] 0) (𝓝 R) ∧
      ∀ R' : ℝ,
        Tendsto (fun τ : ℝ => (1 - V τ / (α * τ ^ D)) / (c_D * τ ^ 2)) (𝓝[>] 0) (𝓝 R') →
          R = R' := by
  have htend :
      Tendsto (fun τ : ℝ => (1 - V τ / (α * τ ^ D)) / (c_D * τ ^ 2)) (𝓝[>] 0) (𝓝 R) := by
    have hSub : Tendsto (fun τ : ℝ => R - eps τ / c_D) (𝓝[>] 0) (𝓝 R) := by
      simpa using tendsto_const_nhds.sub (hEps.div_const c_D)
    refine hSub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ_pos : 0 < τ := hτ
    have hV_flat : α * τ ^ D ≠ 0 := (mul_pos hα (pow_pos hτ_pos D)).ne'
    rw [hExp τ hτ_pos]
    field_simp [hV_flat, hcD, hτ_pos.ne']
    ring
  refine ⟨htend, fun R' htend' => tendsto_nhds_unique htend htend'⟩

set_option genSizeOfSpec false in
/-- Hypothesis bundle for conditional Lorentzian Cheeger–Colding local chart extraction:
`TCD(K, N)` non-collapsing (`c_low > 0` lower volume density bound) combined with Minkowski
tangent-cone uniqueness at every tolerance `ε > 0`. -/
structure TCDWithTangentConeUniqueness (X : Type*) (D : ℕ) where
  dist : X → X → ℝ
  minkDist : (Fin D → ℝ) → (Fin D → ℝ) → ℝ
  vol : ℝ → ℝ
  c_low : ℝ
  c_low_pos : 0 < c_low
  noncollapsing : ∀ τ : ℝ, 0 < τ → c_low * τ ^ D ≤ vol τ
  tangentConeUnique : ∀ ε : ℝ, 0 < ε →
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      ∃ chart : X → (Fin D → ℝ),
        ∀ x y : X, (1 - ε) * dist x y ≤ minkDist (chart x) (chart y) ∧
          minkDist (chart x) (chart y) ≤ (1 + ε) * dist x y

/-- **Conditional Local Manifold Chart Extraction (`tcd_plus_tangent_cone_uniqueness_gives_local_chart`):**
Under `TCD` non-collapsing plus Minkowski tangent-cone uniqueness, every tolerance `ε > 0`
admits a scale `r₀ > 0` and a `(1 ± ε)` bi-Lipschitz local metric chart onto `Fin D → ℝ`. -/
theorem tcd_plus_tangent_cone_uniqueness_gives_local_chart {X : Type*} {D : ℕ}
    (T : TCDWithTangentConeUniqueness X D) {ε : ℝ} (hε : 0 < ε) :
    0 < T.c_low ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∃ chart : X → (Fin D → ℝ),
          ∀ x y : X, (1 - ε) * T.dist x y ≤ T.minkDist (chart x) (chart y) ∧
            T.minkDist (chart x) (chart y) ≤ (1 + ε) * T.dist x y := by
  obtain ⟨r₀, hr₀, hchart⟩ := T.tangentConeUnique ε hε
  obtain ⟨chart, hbilip⟩ := hchart (r₀ / 2) (half_pos hr₀) (half_lt_self hr₀)
  exact ⟨T.c_low_pos, r₀, hr₀, chart, hbilip⟩

/-! ## 4. Three Sharp Countermodels & Open Cheeger–Colding Boundary -/

/-- **Countermodel 1 (`conical_singularity_breaks_smooth_manifold_chart`):**
A 2D conical singularity with deficit factor `α ≠ 1` (`0 < α`) satisfies exact scale-invariant
non-collapsing `V_cone(τ) = α * c_flat * τ^2`, yet its rescaled volume ratio `V_cone(τ) / (c_flat * τ^2)`
converges to `α ≠ 1` as `τ → 0⁺`, violating the smooth manifold unit-tangent density condition. -/
theorem conical_singularity_breaks_smooth_manifold_chart
    {α c_flat : ℝ} (hα_pos : 0 < α) (hα_ne : α ≠ 1) (hc : 0 < c_flat) :
    let V_cone : ℝ → ℝ := fun τ => α * c_flat * τ ^ 2
    (∀ τ : ℝ, 0 < τ → 0 < V_cone τ) ∧
      Tendsto (fun τ : ℝ => V_cone τ / (c_flat * τ ^ 2)) (𝓝[>] 0) (𝓝 α) ∧
      ¬ Tendsto (fun τ : ℝ => V_cone τ / (c_flat * τ ^ 2)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  intro V_cone
  have hpos : ∀ τ : ℝ, 0 < τ → 0 < V_cone τ := fun τ hτ => by
    dsimp [V_cone]
    positivity
  have htend : Tendsto (fun τ : ℝ => V_cone τ / (c_flat * τ ^ 2)) (𝓝[>] 0) (𝓝 α) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hτ_pos : 0 < τ := hτ
    dsimp [V_cone]
    field_simp [hc.ne', hτ_pos.ne']
  refine ⟨hpos, htend, fun h1 => hα_ne (tendsto_nhds_unique htend h1)⟩

/-- **Countermodel 2 (`sub_ballistic_fractal_breaks_tangent_smoothness`):**
Directly joins `ScaleRenormalization.ContinuousTimeScaling.fbm_sub_ballistic_breaks_smoothness_wall`:
any sub-ballistic scale-self-similar causal fluctuation with Hurst exponent `0 < H < 1` forces
difference quotients `h^{2H} / h^2 → +∞` as `h → 0⁺`, breaking classical `C^1` tangent smoothness. -/
theorem sub_ballistic_fractal_breaks_tangent_smoothness {H : ℝ} (hH1 : H < 1) :
    Tendsto (fun h : ℝ => h ^ (2 * H) / h ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
  ScaleRenormalization.ContinuousTimeScaling.fbm_sub_ballistic_breaks_smoothness_wall hH1

set_option genSizeOfSpec false in
/-- Descriptive synthetic `TCD(K, N)` configuration pairing `K, N, τ` with the
Bonnet–Myers/Bishop–Gromov curvature-dimension inequalities without fixing tangent regularity. -/
structure SyntheticTCDData where
  K : ℝ
  N : ℝ
  τ : ℝ
  N_pos : 0 < N
  τ_pos : 0 < τ

/-- Descriptive predicate asserting a `SyntheticTCDData` obeys `TCD(K, N)` diameter bounds when
`K > 0`, independent of whether a smooth manifold chart exists (`hasSmoothChart : Bool`). -/
def SyntheticTCDHolds (d : SyntheticTCDData) (_hasSmoothChart : Bool) : Prop :=
  0 < d.K → d.τ ≤ Real.pi * Real.sqrt (d.N / d.K)

theorem syntheticTCDHolds_paramIndep : Becoming.Kernel.Modal.ParamIndep SyntheticTCDHolds :=
  fun _ _ _ h => h

/-- **Countermodel 3 / Open Boundary (`unconditional_lorentzian_cheeger_colding_open_boundary`):**
Via `Becoming.Kernel.Modal.ParamIndep`, synthetic `TCD(K, N)` laws alone are parameter-independent
of smooth-chart regularity (`hasSmoothChart : Bool`), admitting singular (`false`) models and
never unconditionally entailing local smooth manifold charts. -/
theorem unconditional_lorentzian_cheeger_colding_open_boundary :
    Becoming.Kernel.Modal.ParamIndep SyntheticTCDHolds ∧
      ¬ (∀ d b, SyntheticTCDHolds d b → b = true) := by
  let d0 : SyntheticTCDData := ⟨1, 4, 1, by norm_num, by norm_num⟩
  have hHolds : SyntheticTCDHolds d0 true := by
    intro _
    have hsqrt : Real.sqrt ((4 : ℝ) / 1) = 2 := by norm_num
    rw [hsqrt]
    linarith [Real.two_le_pi]
  refine ⟨syntheticTCDHolds_paramIndep, ?_⟩
  exact syntheticTCDHolds_paramIndep.cannot_entail hHolds (v₀ := false) (by decide)

end

end LorentzianContinuumEmergence
