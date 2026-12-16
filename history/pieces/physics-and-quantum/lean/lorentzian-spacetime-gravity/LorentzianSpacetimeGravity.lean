import LorentzianSpacetimeGravity.LorentzianLengthAndRadar
import LorentzianSpacetimeGravity.NonlinearStrongFieldAndNullCone
import LorentzianSpacetimeGravity.PalatiniVariation
import LorentzianSpacetimeGravity.FourDimAndSyntheticTCD
import LorentzianSpacetimeGravity.BusemannAndEllipticSplitting
import LorentzianSpacetimeGravity.PoissonSprinklingAndBMSBridge
import LorentzianSpacetimeGravity.C01AlexandrovRadarChartPeel
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import ScaleRenormalization.ContinuousTimeScaling
import CausalFlowPhysics.CurieWeissSSB
import InevitableLaws.HorizonThermodynamicsAndGravity
import GravityAttractionBridge.RaychaudhuriToEinstein
import GravityAttractionBridge.WeakFieldPoissonNewton
import QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets
import CFP9AnalyticFrontiers.UnifiedMotherLaw
import Mathlib.Tactic

/-!
# LorentzianSpacetimeGravity — Unified Analytic Lorentzian Spacetime & Nonlinear Gravity

Unified Mathlib analytic package (`3` standard axioms `["Classical.choice", "Quot.sound", "propext"]`;
zero `UniversalKernel`, `DiscreteCausalSpacetime`, or retired package imports) absorbing
`LorentzianContinuumEmergence` (`CFP11B`), `NonlinearNullConeGravity` (`CFP12`), and
`LorentzianSplittingTheorem` (`CFP13B`) over ONE canonical `LorentzianLengthSpace` and ONE
canonical `CausalZigzag` / Sormani–Vega `realRadarDist` mother structure:

1. **`LorentzianLengthAndRadar`:** Unified `LorentzianLengthSpace` (with `tau_zero_of_not_prec`),
   unified `CausalZigzag` and Sormani–Vega `realRadarDist` metric laws +
   `OperationalSpace.Distinguishability` bridge, `minkowskiProdSpace` (specializing to
   `minkowski2DSpace`), genuine asymptotic `∀ ε > 0` proof of `minkowskiProd_zero_busemann_gap`,
   `δ_n → 0` sprinkling convergence, and scale-stable continuum dimension power-law selection.
2. **`NonlinearStrongFieldAndNullCone` & `PalatiniVariation`:** 4D Palatini/Deser cubic bootstrap,
   explicit `HasDerivAt` Jacobi/Euler–Lagrange metric & connection variation deriving `hVar` and
   metricity (`christoffel4`), normal-frame Bianchi identity, weak-field `R_00 = ∇² Φ`, Schwarzschild
   vacuum/Kretschmann/photon sphere `r = 3GM`, pp-waves, FLRW, Bondi, UV damping, and Mogni walls.
3. **`FourDimAndSyntheticTCD`:** Loomis–Carlip KR phase suppression above `β_c`, synthetic
   `TCD(K, N)` Raychaudhuri–entropic equivalence, Brunn–Minkowski concavity, Wronskian
   Bishop–Gromov, timelike Bonnet–Myers bound, Alexandrov curvature extraction, conditional
   `ConnectedLorentzianTimeSpace` local chart extraction, conical/fractal countermodels, and
   exact `D = 3 + 1` Weyl + Keplerian orbital viability selection.
4. **`BusemannAndEllipticSplitting`:** Busemann calibration, steepness, co-ray line gluing,
   elliptic `p`-d'Alembertian convexity (`0 < p < 1`) vs. hyperbolic `p = 2` indefiniteness vs.
   2D flat-sliced de Sitter (`R_tt = -1 < 0`, strict positive Busemann gap), flat-strip and
   `ℝ × Slice` splitting isometries, tangent-cone blow-up `ε² * K → 0`, and the non-smooth
   Sobolev–Cheeger–Colding open boundary.

**Explicit Scope, Limitations & Open Frontiers (`Not proved`):**
- **Not proved — Unconditional non-smooth synthetic Cheeger–Colding splitting:** Neither
  `TCD(K, N)` bounds alone (`unconditional_lorentzian_cheeger_colding_open_boundary`) nor
  smooth/finite-slice elliptic splitting (`non_smooth_sobolev_cheeger_colding_open_boundary`)
  unconditionally entail Sobolev-to-metric manifold regularity on arbitrary pre-length spaces.
- **Not proved — General nonlinear hyperbolic PDE evolution or 4D non-perturbative QG:**
  Choquet–Bruhat well-posedness, Christodoulou–Klainerman global stability, and full 4D
  interacting quantum gravity resolving Mogni's three walls are not proved here.
- **Not proved — Unconditional selection of `D = 3 + 1`:** `D = 4` selection is conditional on
  propagating Weyl degrees of freedom (`W(D) > 0`) plus stable circular Keplerian bound orbits
  (`dimension_selection_conditional_not_absolute`).
- **Not proved — Finite-window / finite-log certification (`验 ⊭`):** Finite prefixes, finite
  scale windows `[ℓ_min, ℓ_max]`, and finite proper-time windows `[-T, T]` never certify eternal
  asymptotic suppression, eternal continuum scaling, or global splitting
  (`lorentzian_spacetime_finite_window_wall`).
- **Is–Ought Boundary (`独 ⊭`):** Descriptive spacetime/gravity laws never entail
  `Becoming.Unrestricted` or any evaluative orientation
  (`lorentzian_spacetime_evaluative_non_entails`, `lorentzian_spacetime_cannot_entail_target`).
-/

namespace LorentzianSpacetimeGravity

open scoped Matrix BigOperators Topology
open Filter Real
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open ScaleRenormalization.ContinuousTimeScaling
open InevitableLaws
open GravityAttractionBridge
open CFP9AnalyticFrontiers

noncomputable section

/-! ## Section 1: Unified Master Configuration & Synthesis Law -/

set_option genSizeOfSpec false in
/-- Master configuration bundling admissible physical and geometric parameters across
`CFP11B` (KR suppression, TCD, fractal/conical walls), `CFP12` (strong-field & Mogni UV), and
`CFP13B` (elliptic `0 < p < 1`, `dS_2` countermodel, blow-up & Jacobson horizon Newton constant). -/
structure LorentzianSpacetimeGravityConfig where
  beta : ℝ
  c_act : ℝ
  hc_act : 0 < c_act
  hbeta : criticalBetaKR c_act < beta
  C_kr : ℝ
  c_m0 : ℝ
  C_m : ℝ
  K_tcd : ℝ
  N_tcd : ℝ
  tau_tcd : ℝ
  hK_pos : 0 < K_tcd
  hN_pos : 0 < N_tcd
  htau_pos : 0 < tau_tcd
  hurst : ℝ
  hhurst_lt : hurst < 1
  coneAlpha : ℝ
  coneAlpha_pos : 0 < coneAlpha
  coneAlpha_ne : coneAlpha ≠ 1
  coneFlat : ℝ
  coneFlat_pos : 0 < coneFlat
  cUV : ℝ
  G_N : ℝ
  M : ℝ
  hbar : ℝ
  c₀ : ℝ
  hcUV : 0 < cUV
  hGN : 0 < G_N
  hM : 0 < M
  hhbar : 0 < hbar
  hc₀ : 0 < c₀
  p : ℝ
  x₀ : ℝ
  K_split : ℝ
  η_S : ℝ
  hp0 : 0 < p
  hp1 : p < 1
  hx₀Pos : 0 < |x₀|
  hx₀Lt : |x₀| < 1
  hη : 0 < η_S

/-- Canonical inhabited witness configuration for `LorentzianSpacetimeGravityConfig`. -/
def lorentzianSpacetimeGravityConfigWitness : LorentzianSpacetimeGravityConfig where
  beta := 1
  c_act := 1
  hc_act := one_pos
  hbeta := by
    unfold criticalBetaKR
    have hlog : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  C_kr := 1
  c_m0 := 1
  C_m := 1
  K_tcd := 1
  N_tcd := 4
  tau_tcd := 1
  hK_pos := one_pos
  hN_pos := by norm_num
  htau_pos := one_pos
  hurst := 1 / 2
  hhurst_lt := by norm_num
  coneAlpha := 1 / 2
  coneAlpha_pos := by norm_num
  coneAlpha_ne := by norm_num
  coneFlat := 1
  coneFlat_pos := one_pos
  cUV := 1
  G_N := 1
  M := 1
  hbar := 1
  c₀ := 1
  hcUV := one_pos
  hGN := one_pos
  hM := one_pos
  hhbar := one_pos
  hc₀ := one_pos
  p := 1 / 2
  x₀ := 1 / 2
  K_split := 1
  η_S := 1 / 4
  hp0 := by norm_num
  hp1 := by norm_num
  hx₀Pos := by norm_num
  hx₀Lt := by norm_num
  hη := by norm_num

/-- Master structural law unifying `CFP11B`, `CFP12`, and `CFP13B` over the single canonical
`LorentzianLengthSpace` and Sormani–Vega `realRadarDist` mother structure (using monomorphic
`Type` for `X` inside `busemannCalibrated` to avoid universe metavariables). -/
structure LorentzianSpacetimeGravityLaw (cfg : LorentzianSpacetimeGravityConfig) : Prop where
  stage1_kr_suppressed :
    Tendsto (krToManifoldRatio cfg.beta cfg.c_act cfg.C_kr cfg.c_m0 cfg.C_m) atTop (𝓝 0) ∧
      (∀ L : ℕ, 7 ≤ L → cubeBoundaryArea L < cubeVolume L) ∧
      Tendsto (fun L : ℕ => QuantumFrontierFoundations.causalSetBoundaryEntropy L /
        ((cubeVolume L : ℝ) * Real.log 2)) atTop (𝓝 0)
  stage2_radar_and_scaling :
    (∀ p : ℝ × ℝ, realRadarDist minkowski2DSpace (fun q => q.1) p p = 0) ∧
      (∀ p q : ℝ × ℝ, minkPrec p q →
        realRadarDist minkowski2DSpace (fun r => r.1) p q = q.1 - p.1) ∧
      (∀ {V a : ℝ → ℝ}, V 1 ≠ 0 → ContinuousOn a (Set.Ioi 0) → (∀ {x}, 0 < x → 0 < a x) →
        (∀ {lam τ}, 0 < lam → 0 < τ → V (lam * τ) = a lam * V τ) →
        ∃! d : ℝ, ∀ {τ}, 0 < τ → V τ = V 1 * τ ^ d)
  stage3_tcd_and_walls :
    (∀ (H H' H'' : ℝ → ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H (H' s) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt H' (H'' s) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, H'' s ≥ cfg.K_tcd * cfg.tau_tcd ^ 2 + (H' s) ^ 2 / cfg.N_tcd) →
      cfg.tau_tcd ≤ Real.pi * Real.sqrt (cfg.N_tcd / cfg.K_tcd)) ∧
      Tendsto (fun h : ℝ => h ^ (2 * cfg.hurst) / h ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      ¬ Tendsto (fun τ : ℝ => (cfg.coneAlpha * cfg.coneFlat * τ ^ 2) / (cfg.coneFlat * τ ^ 2))
        (𝓝[>] 0) (𝓝 (1 : ℝ))
  stage4_unique_4d :
    (∀ (d : ℕ) (L k r₀ : ℝ), 0 < k → 0 < r₀ → effPotDeriv1 d L k r₀ = 0 →
      (0 < weylComponents (d + 1) ∧ 0 < effPotDeriv2 d L k r₀ ↔ d + 1 = 4)) ∧
      (weylComponents 4 = 10 ∧ effPotDeriv1 3 1 1 1 = 0 ∧ 0 < effPotDeriv2 3 1 1 1)
  palatini_and_weak_field :
    (∀ eta h dGamma quadGamma : SpacetimeTensor,
      palatiniDensity (eta + h) dGamma quadGamma =
        fierzPauliLinearDensity eta h dGamma quadGamma +
        deserSelfCouplingDensity eta h dGamma quadGamma) ∧
      (∀ (Φ : (Fin 3 → ℝ) → ℝ),
        (∀ (x : Fin 3 → ℝ) (i : Fin 3),
          DifferentiableAt ℝ (fun s => Φ (Function.update x i s)) (x i)) →
        ∀ x : Fin 3 → ℝ, weakFieldLinearizedRicci00 Φ x = laplacian3D Φ x)
  strong_field_exact :
    (∀ r : ℝ, 0 < r →
      schwarzschildRicciTT (schwarzschildF cfg.G_N cfg.M r)
        (deriv (schwarzschildF cfg.G_N cfg.M) r)
        (deriv (deriv (schwarzschildF cfg.G_N cfg.M)) r) r = 0 ∧
      0 < schwarzschildKretschmann cfg.G_N cfg.M r) ∧
      (∀ (A B : ℝ → ℝ) (u x y : ℝ),
        ppWaveRicciUU
          (deriv (fun s => deriv (fun t => ppWaveQuadrupole A B u t y) s) x)
          (deriv (fun s => deriv (fun t => ppWaveQuadrupole A B u x t) s) y) = 0)
  null_cone_uv_and_mogni :
    Tendsto (fun k : ℝ => nullConeGaussianOverlap cfg.cUV cfg.G_N cfg.hbar k) atTop (𝓝 0) ∧
      (∀ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        C < clockLowerEdge cfg.c₀ N ∧ ¬ AdmitsStatesBelowCap C (cfg.c₀, N)) ∧
      (ParamIndep ClassicalBackgroundLaw ∧
        ¬ ∀ bg κ_comm, ClassicalBackgroundLaw bg κ_comm → κ_comm = 0) ∧
      (∀ (d : ℕ) (B : ℝ), identityGluingNormSq d ≤ B ↔ (d : ℝ) ≤ B)
  busemann_calibrated :
    ∀ {X : Type} {S : LorentzianLengthSpace X} {γ : ℝ → X},
      CompleteTimelikeLine S γ → ∀ s : ℝ, bPlus S γ (γ s) = s ∧ bMinus S γ (γ s) = s
  elliptic_p_vs_p2_and_desitter :
    (∀ {t x v_t v_x : ℝ}, 0 < t ^ 2 - x ^ 2 → (v_t, v_x) ≠ (0, 0) →
      0 < deriv (deriv (fun s => lorentzPHamiltonian cfg.p (t + s * v_t) (x + s * v_x))) 0) ∧
      WaveHamiltonianIndefinite ∧
      DeSitter2DStrictGapResult cfg.x₀
  blowup_and_horizon_newton :
    Tendsto (fun ε : ℝ => ε ^ 2 * cfg.K_split) (𝓝[>] 0) (𝓝 0) ∧
      0 < horizonNewtonConstant cfg.hbar cfg.η_S

/-- **Master Law Holds (`lorentzianSpacetimeGravityLaw_holds`):**
Proves `LorentzianSpacetimeGravityLaw cfg` for every admissible `LorentzianSpacetimeGravityConfig`. -/
theorem lorentzianSpacetimeGravityLaw_holds (cfg : LorentzianSpacetimeGravityConfig) :
    LorentzianSpacetimeGravityLaw cfg where
  stage1_kr_suppressed := by
    have hs := kr_suppressed_with_horizon_area_law cfg.hc_act cfg.hbeta cfg.C_kr cfg.c_m0 cfg.C_m
    exact ⟨hs.1, QuantumFrontierFoundations.causal_set_boundary_links_scale_below_bulk⟩
  stage2_radar_and_scaling :=
    ⟨fun p => realRadarDist_self minkowski2DSpace (fun q => q.1) p,
     fun p q hpq => realRadarDist_eq_time_diff_on_causal minkowski2DSpace (fun r => r.1)
       (fun h => ((minkPrec_iff_prodPrec _ _).mpr h).1) ((minkPrec_iff_prodPrec p q).mp hpq),
     fun hV1 hCont hPos hScale => scale_stable_volume_fixes_continuum_dim hV1 hCont hPos hScale⟩
  stage3_tcd_and_walls :=
    ⟨fun _ _ _ h1 h2 hTCD => tcd_positive_implies_timelike_bonnet_myers_bound
       cfg.hK_pos cfg.hN_pos h1 h2 hTCD,
     sub_ballistic_fractal_breaks_tangent_smoothness cfg.hhurst_lt,
     (conical_singularity_breaks_smooth_manifold_chart cfg.coneAlpha_pos cfg.coneAlpha_ne
       cfg.coneFlat_pos).2.2⟩
  stage4_unique_4d := spacetime_4d_unique_viable_gravity_dimension
  palatini_and_weak_field :=
    ⟨palatini_cubic_split_exact, weak_field_ricci00_eq_laplacian3D⟩
  strong_field_exact :=
    ⟨fun _ hr => ⟨schwarzschild_ricci_tt_zero hr, schwarzschild_kretschmann_pos cfg.hGN cfg.hM hr⟩,
     fun A B u x y => (pp_wave_quadrupole_exact_vacuum A B u x y).2.2⟩
  null_cone_uv_and_mogni :=
    ⟨finite_GN_null_focusing_damps_uv cfg.hcUV cfg.hGN cfg.hhbar,
     mogni_wall1_clock_cap_spectral_divergence cfg.hc₀,
     ⟨(mogni_wall2_classical_data_not_entails_zero_commutator 0 0 le_rfl le_rfl).1,
      (mogni_wall2_classical_data_not_entails_zero_commutator 0 0 le_rfl le_rfl).2.1⟩,
     mogni_wall3_identity_gluing_circularity⟩
  busemann_calibrated hγ s := busemann_eq_param_on_line hγ s
  elliptic_p_vs_p2_and_desitter :=
    ⟨fun hCone hv => lorentzian_p_hamiltonian_strictly_convex cfg.hp0 cfg.hp1 hCone hv,
     classical_p2_wave_hamiltonian_indefinite,
     desitter2d_negative_timelike_ricci_strict_gap cfg.hx₀Pos cfg.hx₀Lt⟩
  blowup_and_horizon_newton := by
    refine ⟨(tcd_blowup_curvature_tendsto_zero cfg.K_split).1, ?_⟩
    unfold horizonNewtonConstant
    have h1 := cfg.hhbar
    have h2 := cfg.hη
    positivity

theorem lorentzianSpacetimeGravityLaw_inhabited :
    LorentzianSpacetimeGravityLaw lorentzianSpacetimeGravityConfigWitness :=
  lorentzianSpacetimeGravityLaw_holds lorentzianSpacetimeGravityConfigWitness

/-! ## Section 2: Unified End-to-End Chain & `MotherSystem` Scale-Window Hook -/

/-- Named `Prop`-valued output for the end-to-end continuum-emergence, Raychaudhuri–Jacobson,
elliptic-splitting, and tangent-cone blow-up synthesis chain. -/
structure UnifiedSpacetimeGravityChainResult {Y Slice : Type*}
    (cfg : LorentzianSpacetimeGravityConfig)
    (C : LorentzianLengthSpace Y) (dSlice : OperationalSpace.Distinguishability Slice)
    (Φ : ℝ × Slice → Y) (p₀ : Slice) (x₀ : Y) (σMinus σPlus : ℝ → Y)
    (A : ℝ → ℝ) (lam0 : ℝ) : Prop where
  masterLaw : LorentzianSpacetimeGravityLaw cfg
  minkowskiMetricNonneg : ∀ p q : ℝ × ℝ, 0 ≤ minkowski2DTimeSpace.toDistinguishability.dist p q
  curieWeissAnalogue :
    ∀ {β J : ℝ}, 1 < β * J →
      ∃ δ > 0, ∃ c > 0,
        (∀ᶠ N : ℕ in atTop,
          CausalFlowPhysics.cwMass N β J 0 (fun y => |y| ≤ δ) ≤
            ((N : ℝ) + 1) ^ 2 * Real.exp (-(N : ℝ) * c)) ∧
        Tendsto (fun N => CausalFlowPhysics.cwMass N β J 0 (fun y => |y| ≤ δ)) atTop (𝓝 0)
  newtonConstPos : 0 < horizonNewtonConstant cfg.hbar cfg.η_S
  sqrtAreaConcaveAt : deriv (deriv (fun t => Real.sqrt (A t))) lam0 ≤ 0
  tangentConeSplits : TangentConeSplittingResult C dSlice Φ p₀ x₀ σMinus σPlus

/-- **End-to-End Unified Chain (`unified_spacetime_gravity_chain`):**
Unites `LorentzianSpacetimeGravityLaw`, `minkowski2DTimeSpace.toDistinguishability`,
`CausalFlowPhysics.cw_equator_exponential_suppression`, Raychaudhuri `√A` concavity,
Jacobson horizon Newton constant, and tangent-cone `ℝ × Slice` splitting. -/
theorem unified_spacetime_gravity_chain {Y Slice : Type*}
    (cfg : LorentzianSpacetimeGravityConfig)
    {C : LorentzianLengthSpace Y} {dSlice : OperationalSpace.Distinguishability Slice}
    {Φ : ℝ × Slice → Y} {p₀ q₀ : Slice} {x₀ : Y} {σMinus σPlus : ℝ → Y}
    (hData : TangentConeSplittingData C dSlice Φ p₀ q₀ x₀ σMinus σPlus)
    {A θ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) {lam0 σSq Rkk : ℝ} (hlam0 : lam0 ∈ s)
    (hA_pos : ∀ lam ∈ s, 0 < A lam)
    (hA_deriv : ∀ lam ∈ s, HasDerivAt A (θ lam * A lam) lam)
    (hθ_deriv : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - Rkk) lam0)
    (hσ : 0 ≤ σSq) (hR : 0 ≤ Rkk) :
    UnifiedSpacetimeGravityChainResult cfg C dSlice Φ p₀ x₀ σMinus σPlus A lam0 := by
  have hG : 0 < horizonNewtonConstant cfg.hbar cfg.η_S := by
    unfold horizonNewtonConstant
    have h1 := cfg.hhbar
    have h2 := cfg.hη
    positivity
  have hRay := (sqrt_area_second_deriv_raychaudhuri hs hlam0 hA_pos hA_deriv hθ_deriv).2.2
  have hConcave : deriv (deriv (fun t => Real.sqrt (A t))) lam0 ≤ 0 := by
    rw [hRay.deriv]
    have hSqrt : 0 ≤ Real.sqrt (A lam0) := Real.sqrt_nonneg _
    have hSR : 0 ≤ σSq + Rkk := add_nonneg hσ hR
    nlinarith
  exact {
    masterLaw := lorentzianSpacetimeGravityLaw_holds cfg
    minkowskiMetricNonneg := minkowski2DTimeSpace.toDistinguishability.dist_nonneg
    curieWeissAnalogue := fun h => CausalFlowPhysics.cw_equator_exponential_suppression h
    newtonConstPos := hG
    sqrtAreaConcaveAt := hConcave
    tangentConeSplits := tangent_cone_with_line_splits_time_factor hData
  }

/-- Configuration for the emergent continuum scale-window `MotherSystem`. -/
structure ScaleWindowConfig where
  gravityCfg : LorentzianSpacetimeGravityConfig
  ellP : ℝ
  hellP : 0 < ellP

/-- Canonical inhabited scale-window configuration (`ellP = 1`). -/
def canonicalScaleWindowConfig : ScaleWindowConfig where
  gravityCfg := lorentzianSpacetimeGravityConfigWitness
  ellP := 1
  hellP := one_pos

/-- **Thin `MotherSystem` Convergence Hook (`scaleWindowMotherSystem`):**
Projects physical length scale `x : ℝ` onto dimensionless quotient `x / ℓ_P` inside
`CFP9AnalyticFrontiers.MotherSystem`, anchoring `LorentzianSpacetimeGravityLaw`. -/
def scaleWindowMotherSystem (cfg : ScaleWindowConfig) : MotherSystem where
  State := ℝ
  Summary := ℝ
  Anchor := ℝ
  proj := fun x => x / cfg.ellP
  microStep := fun x₁ x₂ => x₁ / cfg.ellP = x₂ / cfg.ellP
  macroStep := fun q₁ q₂ => q₁ = q₂
  live := fun x => cfg.ellP < x
  forward_sound := fun _ _ h => h
  backward_lift := fun x _ h => ⟨x, rfl, h⟩
  deltaInvariant := fun x₁ x₂ _ => x₂ / cfg.ellP - x₁ / cfg.ellP
  anchor_invariant := fun _ _ _ _ => rfl
  anchorLaw := fun _ _ => LorentzianSpacetimeGravityLaw cfg.gravityCfg
  anchor_law_indep := fun _ _ _ h => h

/-- **`MotherSystem` Verification (`scale_window_mother_holds`):**
Proves `MotherLawProperties`, scale-anchor invariance, and non-entailment of any privileged
coordinate anchor `c₀`. -/
theorem scale_window_mother_holds (cfg : ScaleWindowConfig) (c₀ : ℝ) :
    MotherLawProperties (scaleWindowMotherSystem cfg) ∧
    (∀ x₁ x₂ a₁ a₂,
      (scaleWindowMotherSystem cfg).deltaInvariant x₁ x₂ a₁ =
        (scaleWindowMotherSystem cfg).deltaInvariant x₁ x₂ a₂) ∧
    ¬ (∀ x a, (scaleWindowMotherSystem cfg).anchorLaw x a → a = c₀) := by
  have hProp := motherLawProperties_holds (scaleWindowMotherSystem cfg)
  have hAnc := mother_anchor_non_entails_target (scaleWindowMotherSystem cfg)
    (s₀ := cfg.ellP + 1) (a₀ := c₀) (lorentzianSpacetimeGravityLaw_holds cfg.gravityCfg)
    (fun a : ℝ => a = c₀) (a₁ := c₀ + (1 : ℝ))
    (fun h => by have h0 := congrArg (· - c₀) h; norm_num at h0)
  exact ⟨hProp, hAnc.1, hAnc.2⟩

/-! ## Section 3: Unified Boundary 1 (`验 ⊭`) — Finite-Window Empirical Wall -/

/-- Agreement of two effective gravitational profiles across a finite scale window `[ℓ_min, ℓ_max]`. -/
def scaleWindowAgree (ell_min ell_max : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ ell : ℝ, ell_min ≤ ell → ell ≤ ell_max → f ell = g ell

/-- Scale-free continuum profile matching `1` across all positive length scales `ell > 0`. -/
def EternalContinuumScale (f : ℝ → ℝ) : Prop :=
  ∀ ell : ℝ, 0 < ell → f ell = 1

/-- Profile agreeing identically with `1` on `[ℓ_min, ℓ_max]` and decaying exponentially below `ℓ_min`. -/
def planckWallDeviation (ell_min ell_max : ℝ) (ell : ℝ) : ℝ :=
  Real.exp (-max 0 (ell_min - ell) - max 0 (ell - ell_max))

theorem planckWallDeviation_agrees (ell_min ell_max : ℝ) :
    scaleWindowAgree ell_min ell_max (fun _ => 1) (planckWallDeviation ell_min ell_max) := by
  intro ell hmin hmax
  unfold planckWallDeviation
  have h1 : ell_min - ell ≤ 0 := sub_nonpos.mpr hmin
  have h2 : ell - ell_max ≤ 0 := sub_nonpos.mpr hmax
  rw [max_eq_left h1, max_eq_left h2, neg_zero, sub_zero, Real.exp_zero]

theorem planckWallDeviation_breaks_subplanck {ell_min ell_max : ℝ}
    (hmin : 0 < ell_min) (hle : ell_min ≤ ell_max) :
    ¬ EternalContinuumScale (planckWallDeviation ell_min ell_max) := by
  intro hEt
  let ellSub := ell_min / 2
  have hSub_pos : 0 < ellSub := half_pos hmin
  have hEq := hEt ellSub hSub_pos
  unfold planckWallDeviation at hEq
  have h1 : max 0 (ell_min - ellSub) = ell_min / 2 := by
    rw [show ell_min - ellSub = ell_min / 2 by dsimp [ellSub]; ring]
    exact max_eq_right (by linarith)
  have h2 : max 0 (ellSub - ell_max) = 0 := by
    dsimp [ellSub]
    exact max_eq_left (by linarith)
  rw [h1, h2, sub_zero] at hEq
  have hNeg : -(ell_min / 2) < 0 := by linarith
  have hLt : Real.exp (-(ell_min / 2)) < 1 := Real.exp_lt_one_iff.mpr hNeg
  linarith

/-- Agreement of two timelike Ricci profiles on the finite proper-time window `[-T, T]`. -/
def ricciWindowAgree (T : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ T → f t = g t

/-- Global non-negative timelike Ricci convergence across all proper times `t : ℝ`. -/
def globalNonnegRicci (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ f t

/-- Counter-profile agreeing identically with `0` on `[-T, T]` and turning negative (`-1`) outside. -/
def screenedNegativeRicciProfile (T : ℝ) (t : ℝ) : ℝ :=
  if |t| ≤ T then 0 else -1

theorem screenedNegativeRicciProfile_agrees (T : ℝ) :
    ricciWindowAgree T (fun _ => 0) (screenedNegativeRicciProfile T) := by
  intro t ht
  simp [screenedNegativeRicciProfile, ht]

theorem screenedNegativeRicciProfile_breaks_global {T : ℝ} (hT : 0 ≤ T) :
    ¬ globalNonnegRicci (screenedNegativeRicciProfile T) := by
  intro hGlob
  have hOut := hGlob (T + 1)
  have hAbs : T < |T + 1| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hNot : ¬ |T + 1| ≤ T := not_le.mpr hAbs
  simp [screenedNegativeRicciProfile, hNot] at hOut
  linarith

/-- Unified `Prop`-valued `验 ⊭` empirical boundary combining finite-prefix undecidability,
continuous finite-horizon cutoff, finite scale-window non-certification (`[ℓ_min, ℓ_max]`), and
finite proper-time Ricci window non-certification (`[-T, T]`). -/
structure LorentzianEmpiricalBoundary
    {Tr Q : Type*} (prefixOf : ℕ → Tr → Q) (N : ℕ)
    (TailProp : Tr → Prop) (refutes : Q → Bool) (cert : Tr → Prop)
    (T_hor H : ℝ) : Prop where
  refuterPassesBad : ∀ {tGood tBad : Tr},
    prefixOf N tGood = prefixOf N tBad → TailProp tGood → refutes (prefixOf N tBad) = false
  classifierImpossible : ∀ {u₁ u₂ : Tr},
    prefixOf N u₁ = prefixOf N u₂ → TailProp u₁ → ¬ TailProp u₂ →
    ¬ ((∀ u, TailProp u → cert u) ∧ (∀ u, cert u → TailProp u))
  continuousHorizonWall :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Ioi 0) ∧
      (∀ t : ℝ, 0 < t → t ≤ T_hor → f t = t ^ H) ∧ f (2 * T_hor) ≠ (2 : ℝ) ^ H * f T_hor
  scaleWindowImpossible :
    ∀ {ell_min ell_max : ℝ}, 0 < ell_min → ell_min ≤ ell_max →
      ∀ (certS : (ℝ → ℝ) → Prop), Closed (scaleWindowAgree ell_min ell_max) certS →
      ((∀ f, certS f → EternalContinuumScale f) → ¬ certS (fun _ => 1)) ∧
      ((∀ f, EternalContinuumScale f → certS f) → certS (planckWallDeviation ell_min ell_max)) ∧
      ¬ ((∀ f, EternalContinuumScale f → certS f) ∧
         (∀ f, certS f → EternalContinuumScale f))
  ricciWindowImpossible :
    ∀ {T : ℝ}, 0 ≤ T →
      ∀ (certR : (ℝ → ℝ) → Prop), Closed (ricciWindowAgree T) certR →
      ((∀ f, certR f → globalNonnegRicci f) → ¬ certR (fun _ => 0)) ∧
      ((∀ f, globalNonnegRicci f → certR f) → certR (screenedNegativeRicciProfile T)) ∧
      ¬ ((∀ f, globalNonnegRicci f → certR f) ∧
         (∀ f, certR f → globalNonnegRicci f))

/-- **Unified Boundary 1 (`lorentzian_spacetime_finite_window_wall`, `验 ⊭`):**
Finite-prefix causal observations, finite-horizon power-law matches, finite scale windows
`[ℓ_min, ℓ_max]`, and finite proper-time Ricci windows `[-T, T]` never certify eternal
continuum suppression, eternal scale-free GR, or global splitting. -/
theorem lorentzian_spacetime_finite_window_wall
    {Tr Q : Type*} (prefixOf : ℕ → Tr → Q) (N : ℕ)
    (TailProp : Tr → Prop) (refutes : Q → Bool)
    (hSound : ∀ tr, TailProp tr → refutes (prefixOf N tr) = false)
    (cert : Tr → Prop)
    (hClosed : Closed (fun a b => prefixOf N a = prefixOf N b) cert)
    {T_hor H : ℝ} (hT : 0 < T_hor) (hH : H ≠ 0) :
    LorentzianEmpiricalBoundary prefixOf N TailProp refutes cert T_hor H where
  refuterPassesBad hAgree hYes :=
    sound_prefix_monitor_passes_bad prefixOf N hAgree hYes refutes hSound
  classifierImpossible hAgree hYes hNo :=
    (agree_refutes_exact_classifier
      (Agree := fun a b => prefixOf N a = prefixOf N b) hAgree hYes hNo cert hClosed).2.2
  continuousHorizonWall :=
    continuous_finite_horizon_cutoff_wall hT hH
  scaleWindowImpossible hmin hle certS hClosedS :=
    agree_refutes_exact_classifier
      (planckWallDeviation_agrees _ _)
      (fun _ _ => rfl)
      (planckWallDeviation_breaks_subplanck hmin hle)
      certS
      hClosedS
  ricciWindowImpossible hTw certR hClosedR :=
    agree_refutes_exact_classifier
      (screenedNegativeRicciProfile_agrees _)
      (fun _ => le_rfl)
      (screenedNegativeRicciProfile_breaks_global hTw)
      certR
      hClosedR

/-! ## Section 4: Open-Frontiers Honesty & Unified Boundary 2 (`独 ⊭`) -/

/-- Named `Prop`-valued summary confirming open frontiers remain unentailed across
`CFP11B` and `CFP13B`. -/
structure LorentzianOpenFrontiersUnentailed : Prop where
  cheegerColdingParamFree : ParamIndep SyntheticTCDHolds
  cheegerColdingNotEntailed : ¬ (∀ d b, SyntheticTCDHolds d b → b = true)
  dimSelectionParamFree : ParamIndep GravityDimConditionalLaw
  dimSelectionNotEntailed : ¬ (∀ g b, GravityDimConditionalLaw g b → b = true)
  sobolevCheegerColdingIndep : ParamIndep TangentConeDescriptiveLaw
  sobolevCheegerColdingUnentailed : ¬ (∀ cfg b, TangentConeDescriptiveLaw cfg b → b = true)
  deSitterStrictGapAtHalf :
    0 < bPlus deSitter2DSpace deSitter2DLine (0, 1 / 2) -
        bMinus deSitter2DSpace deSitter2DLine (0, 1 / 2)

/-- **Open-Frontiers Honesty (`lorentzian_spacetime_open_frontiers_not_entailed`):**
Explicitly records at the root module that unconditional Lorentzian Cheeger–Colding,
unconditional `D = 3 + 1` selection, and non-smooth synthetic `TCD_p(0, N)` Sobolev-to-metric
splitting remain unentailed open boundaries, alongside the 2D de Sitter countermodel. -/
theorem lorentzian_spacetime_open_frontiers_not_entailed :
    LorentzianOpenFrontiersUnentailed where
  cheegerColdingParamFree := unconditional_lorentzian_cheeger_colding_open_boundary.1
  cheegerColdingNotEntailed := unconditional_lorentzian_cheeger_colding_open_boundary.2
  dimSelectionParamFree := dimension_selection_conditional_not_absolute.1
  dimSelectionNotEntailed := dimension_selection_conditional_not_absolute.2
  sobolevCheegerColdingIndep := non_smooth_sobolev_cheeger_colding_open_boundary.1
  sobolevCheegerColdingUnentailed := non_smooth_sobolev_cheeger_colding_open_boundary.2
  deSitterStrictGapAtHalf :=
    (desitter2d_negative_timelike_ricci_strict_gap (x₀ := 1 / 2) (by norm_num) (by norm_num)).strict_gap

/-- Unified inhabited `OperationalSpace.MetaethicalFirewallWitness` over
`LorentzianSpacetimeGravityConfig`. -/
def lorentzianSpacetimeEvaluativeWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F LorentzianSpacetimeGravityConfig where
  Law := LorentzianSpacetimeGravityLaw
  d := lorentzianSpacetimeGravityConfigWitness
  holds := lorentzianSpacetimeGravityLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Unified Boundary 2 (`lorentzian_spacetime_evaluative_non_entails`, `独 ⊭`):**
Via `OperationalSpace.metaethical_firewall_universal`, `LorentzianSpacetimeGravityLaw` never
entails `Becoming.Unrestricted`, and admits an explicit non-unrestricted evaluation. -/
theorem lorentzian_spacetime_evaluative_non_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := lorentzianSpacetimeEvaluativeWitness p f
    ¬ (∀ cfg (sig : Pos → ℕ → F → Prop), w.Law cfg → Becoming.Unrestricted sig) ∧
      ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (lorentzianSpacetimeEvaluativeWitness p f)

/-- **Parameter Independence (`lorentzian_spacetime_cannot_entail_target`, `独 ⊭`):**
Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `LorentzianSpacetimeGravityLaw` cannot
entail any target falsified at a counter-parameter `v₀ : Eval`. -/
theorem lorentzian_spacetime_cannot_entail_target {Eval : Type}
    (target : Eval → Prop) (v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (cfg : LorentzianSpacetimeGravityConfig) (_ : Eval) =>
      LorentzianSpacetimeGravityLaw cfg) ∧
    ¬ ∀ cfg e, LorentzianSpacetimeGravityLaw cfg → target e := by
  let indLaw : LorentzianSpacetimeGravityConfig → Eval → Prop :=
    fun cfg _ => LorentzianSpacetimeGravityLaw cfg
  have hInd : ParamIndep indLaw := fun _ _ _ h => h
  have hWit : indLaw lorentzianSpacetimeGravityConfigWitness v₀ :=
    lorentzianSpacetimeGravityLaw_inhabited
  have hNot : ¬ ∀ cfg e, LorentzianSpacetimeGravityLaw cfg → target e := by
    simpa only [indLaw] using
      hInd.cannot_entail (d := lorentzianSpacetimeGravityConfigWitness) (v := v₀) (v₀ := v₀) hWit hFail
  exact ⟨hInd, hNot⟩

/-- Named `Prop`-valued synthesis bundle for the `B03` sprinkling concentration peel and
infinite-dimensional BMS supertranslation edge-mode bridge. -/
structure SprinklingAndBMSSynthesisResult (L : ℕ) : Prop where
  bmsNonabelian : ∃ F₁ F₂ : BMSFrame, (bmsCompose F₁ F₂).alpha 0 ≠ (bmsCompose F₂ F₁).alpha 0
  bmsCutoffBlindSpot : FiberSplit (bmsTruncate L) HasNonzeroSoftMemory
  concreteVoidSummable :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * poissonVoidProb (Real.log ((n : ℝ) + 1) + (n : ℝ) * Real.log 2))
  concreteSprinklingConverges :
    SprinklingConvergenceCertificate (fun a b : ℝ => a ≤ b)
      (fun n a b => max 0 (b - a) + 1 / ((n : ℝ) + 1)) (fun a b => max 0 (b - a))

/-- **Root `B03` & Infinite-Dim BMS Synthesis (`sprinkling_and_bms_bridge_synthesis`):**
Unites Borel–Cantelli Poisson void-decay summability, `SprinklingConvergenceCertificate`
(`B03` peel via `discrete_sprinkling_converges_to_lorentzian_limit`), non-Abelian BMS
boost–supertranslation semidirect holonomy, and the finite-`ℓ` multipole cutoff
`FiberSplit` blind spot. -/
theorem sprinkling_and_bms_bridge_synthesis (L : ℕ) :
    SprinklingAndBMSSynthesisResult L where
  bmsNonabelian := bms_semidirect_nonabelian
  bmsCutoffBlindSpot := bms_finite_cutoff_fiber_split L
  concreteVoidSummable := sprinkling_concrete_witness.1
  concreteSprinklingConverges := sprinkling_concrete_witness.2

/-- Bundled root synthesis result for the `C01` Alexandrov/Busemann radar-chart peel,
exact 1+1D Minkowski radar chart witness, and branching-excess finite-window obstruction. -/
structure C01RadarChartSynthesisResult (W : ℕ) : Prop where
  c01PeelChart :
    0 < minkowski2DRadarSplittingWitness.c_low ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧
        ∃ chart : (ℝ × ℝ) → (Fin 2 → ℝ),
          ∀ x y : ℝ × ℝ,
            (1 - (1 : ℝ) / 2) * realRadarDist minkowski2DSpace (fun p => p.1) x y ≤
                mink2DSupDist (chart x) (chart y) ∧
              mink2DSupDist (chart x) (chart y) ≤
                (1 + (1 : ℝ) / 2) * realRadarDist minkowski2DSpace (fun p => p.1) x y
  minkowskiExactRadar :
    ∀ x y : ℝ × ℝ,
      realRadarDist minkowski2DSpace (fun p => p.1) x y = max |x.1 - y.1| |x.2 - y.2|
  branchingBlindSpot : FiberSplit (radarScaleTruncate W) HasVanishingSplittingExcess
  windowObstruction :
    ∀ (cert : (ℕ → ℝ) → Prop),
      Closed (fun f g => radarScaleTruncate W f = radarScaleTruncate W g) cert →
      ¬ ((∀ f, HasVanishingSplittingExcess f → cert f) ∧
          (∀ f, cert f → HasVanishingSplittingExcess f)) ∧
      ¬ ∃ judge : (ℕ → ℝ) → Prop,
          ∀ f, HasVanishingSplittingExcess f ↔ judge (radarScaleTruncate W f)

/-- Unified root synthesis theorem for `C01AlexandrovRadarChartPeel` at finite window `W`. -/
theorem c01_radar_synthesis_holds (W : ℕ) :
    C01RadarChartSynthesisResult W where
  c01PeelChart := minkowski2D_radar_witness_gives_local_chart (by norm_num)
  minkowskiExactRadar := realRadarDist_minkowski2D_eq
  branchingBlindSpot := branching_excess_fiber_split W
  windowObstruction := fun cert hClosed =>
    finite_scale_window_radar_cannot_certify W cert hClosed

end

end LorentzianSpacetimeGravity
