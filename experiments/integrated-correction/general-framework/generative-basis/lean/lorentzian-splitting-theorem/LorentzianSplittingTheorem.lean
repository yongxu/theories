import LorentzianSplittingTheorem.BusemannAndCoRayFoliation
import LorentzianSplittingTheorem.EllipticPDalembertianRigidity
import LorentzianSplittingTheorem.FlatStripAndProductIsometry
import LorentzianSplittingTheorem.TangentConeBlowupSplitting
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import ScaleRenormalization.ContinuousTimeScaling
import InevitableLaws.HorizonThermodynamicsAndGravity
import GravityAttractionBridge.RaychaudhuriToEinstein

/-!
# LorentzianSplittingTheorem — Root Synthesis & Epistemic Boundaries (`CFP13B`)

Track 2 Mathlib Analytic lane (`CFP13B`, strictly Mathlib 3 axioms
`["Classical.choice", "Quot.sound", "propext"]`, zero `UniversalKernel`, zero `CFP11A`/`CFP11B`/`CFP13A`
imports). Unites four analytic pillars with `Becoming.Kernel.Modal`, `Becoming.FinitePrefixFirewall`,
`OperationalSpace.Base`, `ScaleRenormalization.ContinuousTimeScaling`,
`InevitableLaws.HorizonThermodynamicsAndGravity`, and `GravityAttractionBridge.RaychaudhuriToEinstein`:

1. `BusemannAndCoRayFoliation`: `LorentzianCausalSpace`, `CompleteTimelikeLine`, forward/backward
   Busemann approximant monotonicity (`bPlusApprox_antitone`, `bMinusApprox_monotone`),
   `busemann_minus_le_plus`, `busemann_eq_param_on_line`, `busemann_steep_time_function`, and
   `zero_gap_glues_complete_timelike_line` (Eschenburg–Galloway co-ray line gluing).
2. `EllipticPDalembertianRigidity`: 2024 ellipticity breakthrough proving via Mathlib `HasDerivAt`
   that `lorentzPHamiltonian p t x = -(1 / p) (t² - x²)^{p/2}` is strictly convex on `t² - x² > 0`
   for all `0 < p < 1` (`lorentzian_p_hamiltonian_strictly_convex`) in sharp contrast to hyperbolic
   indefinite `p = 2` (`classical_p2_wave_hamiltonian_indefinite`), discrete elliptic strong
   minimum principle (`elliptic_strong_min_forces_zero_busemann_gap`), and the sharp 2D flat-sliced
   de Sitter countermodel (`desitter2d_negative_timelike_ricci_strict_gap`, `R_tt = -1 < 0`,
   `bPlus(0, x₀) = -Real.log (1 - x₀²) > 0`, `bMinus(0, x₀) = 0`).
3. `FlatStripAndProductIsometry`: Sormani–Vega radar/null distance `realRadarDist` obeying all
   metric laws and embedding into `OperationalSpace.Distinguishability`, complete `ℝ × Σ`
   Minkowski causal space `minkowskiProdSpace`, `flat_strip_minkowski_isometry`, and global
   `lorentzian_splitting_isometry`.
4. `TangentConeBlowupSplitting`: blow-up curvature vanishing `ε² * K → 0` (`tcd_blowup_curvature_tendsto_zero`),
   tangent-cone time-factor splitting `ℝ × Σ` (`tangent_cone_with_line_splits_time_factor`), and
   the non-smooth `TCD_p(0, N)` Sobolev–Cheeger–Colding `ParamIndep` boundary.

**Explicit Scope, Limitations & Open Frontiers (`Not proved`):**
- **Not proved — Full non-smooth synthetic `TCD_p(0, N)` Cheeger–Colding Sobolev-to-metric splitting:**
  We prove smooth/finite-slice elliptic `p`-d'Alembertian convexity, discrete strong minimum gap
  collapse, co-ray line gluing, Minkowski product isometry, and blow-up curvature vanishing
  `ε² * K → 0`, while the full non-smooth synthetic Sobolev-to-metric Cheeger–Colding theorem on
  general Lorentzian pre-length spaces without smooth/finite-slice regularity remains an open
  frontier (`non_smooth_sobolev_cheeger_colding_open_boundary`,
  `lorentzian_splitting_open_frontiers_not_entailed`).
- **Not proved — Global nonlinear Einstein evolution or singularity resolution:** The
  Raychaudhuri–Jacobson bridge and 2D flat-sliced de Sitter countermodel operate on local congruence
  equations and exact symmetric spaces; global nonlinear PDE existence/stability is not proved.
- **Not proved — Finite-window empirical certification (`验 ⊭`):** Measuring `Ric ≥ 0` or zero
  Busemann gap on any bounded time window `[-T, T]` never certifies global non-negative Ricci or
  global `ℝ × Σ` splitting (`finite_window_cannot_certify_global_splitting`).
- **Not proved — Normative orientation (`独 ⊭`):** Descriptive Lorentzian splitting geometry
  never entails `Becoming.Unrestricted` or any evaluative orientation
  (`lorentzian_splitting_evaluative_non_entails`, `lorentzian_splitting_cannot_entail_target`).
-/

namespace LorentzianSplittingTheorem

open Filter Topology
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open ScaleRenormalization.ContinuousTimeScaling
open InevitableLaws
open GravityAttractionBridge

noncomputable section

/-! ## Section 1: Inhabited Configuration & Root Synthesis Law -/

/-- Configuration parameters for `LorentzianSplittingTheoremLaw`: elliptic exponent `0 < p < 1`,
de Sitter offset `0 < |x₀| < 1`, curvature scale `K`, and horizon coupling `(hbar, η_S)`. -/
structure LorentzianSplittingConfig where
  p : ℝ
  x₀ : ℝ
  K : ℝ
  hbar : ℝ
  η_S : ℝ
  hp0 : 0 < p
  hp1 : p < 1
  hx₀Pos : 0 < |x₀|
  hx₀Lt : |x₀| < 1
  hhbar : 0 < hbar
  hη : 0 < η_S

/-- Canonical inhabited witness configuration (`p = 1/2`, `x₀ = 1/2`, `K = 1`, `hbar = 1`, `η_S = 1/4`). -/
def lorentzianSplittingConfigWitness : LorentzianSplittingConfig where
  p := 1 / 2
  x₀ := 1 / 2
  K := 1
  hbar := 1
  η_S := 1 / 4
  hp0 := by norm_num
  hp1 := by norm_num
  hx₀Pos := by norm_num
  hx₀Lt := by norm_num
  hhbar := one_pos
  hη := by norm_num

/-- Master structural law uniting Busemann ordering/steepness, elliptic `0 < p < 1` convexity vs.
`p = 2` hyperbolicity, 2D de Sitter negative-Ricci countermodel, blow-up curvature vanishing, and
positive Jacobson–Raychaudhuri horizon Newton constant. -/
structure LorentzianSplittingTheoremLaw (cfg : LorentzianSplittingConfig) : Prop where
  busemannCalibrated :
    ∀ {X : Type} {S : LorentzianCausalSpace X} {γ : ℝ → X},
      CompleteTimelikeLine S γ → ∀ s : ℝ, bPlus S γ (γ s) = s ∧ bMinus S γ (γ s) = s
  ellipticPConvex :
    ∀ {t x v_t v_x : ℝ}, 0 < t ^ 2 - x ^ 2 → (v_t, v_x) ≠ (0, 0) →
      0 < deriv (deriv (fun s => lorentzPHamiltonian cfg.p (t + s * v_t) (x + s * v_x))) 0
  classicalP2Indefinite : WaveHamiltonianIndefinite
  deSitterCountermodel : DeSitter2DStrictGapResult cfg.x₀
  blowupCurvatureVanishes :
    Tendsto (fun ε : ℝ => ε ^ 2 * cfg.K) (𝓝[>] 0) (𝓝 0)
  horizonNewtonPos : 0 < horizonNewtonConstant cfg.hbar cfg.η_S

theorem lorentzianSplittingTheoremLaw_holds (cfg : LorentzianSplittingConfig) :
    LorentzianSplittingTheoremLaw cfg where
  busemannCalibrated hγ s := busemann_eq_param_on_line hγ s
  ellipticPConvex hCone hv :=
    lorentzian_p_hamiltonian_strictly_convex cfg.hp0 cfg.hp1 hCone hv
  classicalP2Indefinite := classical_p2_wave_hamiltonian_indefinite
  deSitterCountermodel := desitter2d_negative_timelike_ricci_strict_gap cfg.hx₀Pos cfg.hx₀Lt
  blowupCurvatureVanishes := (tcd_blowup_curvature_tendsto_zero cfg.K).1
  horizonNewtonPos := by
    unfold horizonNewtonConstant
    have h1 := cfg.hhbar
    have h2 := cfg.hη
    positivity

theorem lorentzianSplittingTheoremLaw_inhabited :
    LorentzianSplittingTheoremLaw lorentzianSplittingConfigWitness :=
  lorentzianSplittingTheoremLaw_holds lorentzianSplittingConfigWitness

/-! ## Section 2: End-to-End Raychaudhuri–Elliptic–Splitting–Blowup Chain -/

/-- Named output bundle for `splitting_to_tangent_cone_chain`. -/
structure SplittingToTangentConeChainResult {Y Slice : Type*}
    (C : LorentzianCausalSpace Y) (dSlice : OperationalSpace.Distinguishability Slice)
    (Φ : ℝ × Slice → Y) (p₀ : Slice) (x₀ : Y) (σMinus σPlus : ℝ → Y)
    (p_exp K hbar η_S : ℝ) (A : ℝ → ℝ) (lam0 : ℝ) : Prop where
  newtonConstPos : 0 < horizonNewtonConstant hbar η_S
  sqrtAreaConcaveAt : deriv (deriv (fun t => Real.sqrt (A t))) lam0 ≤ 0
  ellipticPConvexAt :
    ∀ {t x v_t v_x : ℝ}, 0 < t ^ 2 - x ^ 2 → (v_t, v_x) ≠ (0, 0) →
      0 < deriv (deriv (fun s => lorentzPHamiltonian p_exp (t + s * v_t) (x + s * v_x))) 0
  blowupLimitZero : Tendsto (fun ε : ℝ => ε ^ 2 * K) (𝓝[>] 0) (𝓝 0)
  tangentConeSplits : TangentConeSplittingResult C dSlice Φ p₀ x₀ σMinus σPlus

/-- **End-to-End Splitting-to-Tangent-Cone Chain (`splitting_to_tangent_cone_chain`):**
Chains Raychaudhuri `√A` concavity (`GravityAttractionBridge.sqrt_area_second_deriv_raychaudhuri`)
and positive horizon Newton constant (`InevitableLaws.horizonNewtonConstant`), elliptic `0 < p < 1`
d'Alembertian convexity, blow-up curvature vanishing `ε² * K → 0`, zero-gap co-ray line gluing,
and global `ℝ × Σ` Minkowski product splitting isometry. -/
theorem splitting_to_tangent_cone_chain {Y Slice : Type*}
    {C : LorentzianCausalSpace Y} {dSlice : OperationalSpace.Distinguishability Slice}
    {Φ : ℝ × Slice → Y} {p₀ q₀ : Slice} {x₀ : Y} {σMinus σPlus : ℝ → Y}
    (hData : TangentConeSplittingData C dSlice Φ p₀ q₀ x₀ σMinus σPlus)
    {p_exp K hbar η_S : ℝ} (hp0 : 0 < p_exp) (hp1 : p_exp < 1)
    (hhbar : 0 < hbar) (hη : 0 < η_S)
    {A θ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) {lam0 σSq Rkk : ℝ} (hlam0 : lam0 ∈ s)
    (hA_pos : ∀ lam ∈ s, 0 < A lam)
    (hA_deriv : ∀ lam ∈ s, HasDerivAt A (θ lam * A lam) lam)
    (hθ_deriv : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - Rkk) lam0)
    (hσ : 0 ≤ σSq) (hR : 0 ≤ Rkk) :
    SplittingToTangentConeChainResult C dSlice Φ p₀ x₀ σMinus σPlus p_exp K hbar η_S A lam0 := by
  have hG : 0 < horizonNewtonConstant hbar η_S := by
    unfold horizonNewtonConstant
    positivity
  have hRay := (sqrt_area_second_deriv_raychaudhuri hs hlam0 hA_pos hA_deriv hθ_deriv).2.2
  have hConcave : deriv (deriv (fun t => Real.sqrt (A t))) lam0 ≤ 0 := by
    rw [hRay.deriv]
    have hSqrt : 0 ≤ Real.sqrt (A lam0) := Real.sqrt_nonneg _
    have hSR : 0 ≤ σSq + Rkk := add_nonneg hσ hR
    nlinarith
  exact {
    newtonConstPos := hG
    sqrtAreaConcaveAt := hConcave
    ellipticPConvexAt := fun hCone hv =>
      lorentzian_p_hamiltonian_strictly_convex hp0 hp1 hCone hv
    blowupLimitZero := (tcd_blowup_curvature_tendsto_zero K).1
    tangentConeSplits := tangent_cone_with_line_splits_time_factor hData
  }

/-! ## Section 3: Boundary 1 (`验 ⊭`) — Finite-Window Observations Cannot Certify Global Splitting -/

/-- Agreement of two timelike Ricci profiles on the finite proper-time window `[-T, T]`. -/
def ricciWindowAgree (T : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ T → f t = g t

/-- Global non-negative timelike Ricci convergence across all proper times `t : ℝ`. -/
def globalNonnegRicci (f : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ f t

/-- Counter-profile agreeing identically with `0` on `[-T, T]` and turning negative (`-1`) outside `[-T, T]`. -/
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

/-- **Boundary 1 (`finite_window_cannot_certify_global_splitting`):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, no certificate `cert`
closed under finite-window agreement on `[-T, T]` can be both sound and complete for global
non-negative timelike Ricci convergence (and hence global splitting) across all `t : ℝ`. -/
theorem finite_window_cannot_certify_global_splitting {T : ℝ} (hT : 0 ≤ T)
    (cert : (ℝ → ℝ) → Prop) (hClosed : Closed (ricciWindowAgree T) cert) :
    ((∀ f, cert f → globalNonnegRicci f) → ¬ cert (fun _ => 0)) ∧
    ((∀ f, globalNonnegRicci f → cert f) → cert (screenedNegativeRicciProfile T)) ∧
    ¬ ((∀ f, globalNonnegRicci f → cert f) ∧
       (∀ f, cert f → globalNonnegRicci f)) :=
  agree_refutes_exact_classifier
    (screenedNegativeRicciProfile_agrees T)
    (fun _ => le_rfl)
    (screenedNegativeRicciProfile_breaks_global hT)
    cert
    hClosed

/-! ## Section 4: Boundary 2 (`独 ⊭`) & Open-Frontier Honesty -/

/-- Named `Prop`-valued summary confirming open frontiers remain unentailed by `LorentzianSplittingTheorem`. -/
structure LorentzianSplittingOpenFrontiers : Prop where
  sobolevCheegerColdingIndep : ParamIndep TangentConeDescriptiveLaw
  sobolevCheegerColdingUnentailed : ¬ (∀ cfg b, TangentConeDescriptiveLaw cfg b → b = true)
  deSitterStrictGapAtHalf :
    0 < bPlus deSitter2DSpace deSitter2DLine (0, 1 / 2) -
        bMinus deSitter2DSpace deSitter2DLine (0, 1 / 2)

/-- **Open-Frontiers Honesty (`lorentzian_splitting_open_frontiers_not_entailed`):**
Explicitly records that full non-smooth synthetic `TCD_p(0, N)` Cheeger–Colding Sobolev-to-metric
splitting is NOT proved or entailed, alongside the explicit 2D de Sitter countermodel. -/
theorem lorentzian_splitting_open_frontiers_not_entailed : LorentzianSplittingOpenFrontiers :=
  {
    sobolevCheegerColdingIndep := non_smooth_sobolev_cheeger_colding_open_boundary.1
    sobolevCheegerColdingUnentailed := non_smooth_sobolev_cheeger_colding_open_boundary.2
    deSitterStrictGapAtHalf :=
      (desitter2d_negative_timelike_ricci_strict_gap (x₀ := 1 / 2) (by norm_num) (by norm_num)).strict_gap
  }

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` over `LorentzianSplittingConfig`. -/
def lorentzianSplittingEvaluativeWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F LorentzianSplittingConfig where
  Law := LorentzianSplittingTheoremLaw
  d := lorentzianSplittingConfigWitness
  holds := lorentzianSplittingTheoremLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Boundary 2 (`lorentzian_splitting_evaluative_non_entails`):**
Via `OperationalSpace.metaethical_firewall_universal`, `LorentzianSplittingTheoremLaw` never
entails `Becoming.Unrestricted`, keeping normative orientation outside descriptive Lorentzian law. -/
theorem lorentzian_splitting_evaluative_non_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := lorentzianSplittingEvaluativeWitness p f
    ¬ (∀ cfg' (sig : Pos → Nat → F → Prop), w.Law cfg' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (lorentzianSplittingEvaluativeWitness p f)

/-- **Parameter Independence (`lorentzian_splitting_cannot_entail_target`):**
Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `LorentzianSplittingTheoremLaw` cannot
entail any evaluative target falsified at a counter-parameter `v₀ : Eval`. -/
theorem lorentzian_splitting_cannot_entail_target {Eval : Type}
    (target : Eval → Prop) (v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (cfg : LorentzianSplittingConfig) (_ : Eval) =>
      LorentzianSplittingTheoremLaw cfg) ∧
    ¬ ∀ cfg e, LorentzianSplittingTheoremLaw cfg → target e := by
  let indLaw : LorentzianSplittingConfig → Eval → Prop :=
    fun cfg _ => LorentzianSplittingTheoremLaw cfg
  have hInd : ParamIndep indLaw := fun _ _ _ h => h
  have hWit : indLaw lorentzianSplittingConfigWitness v₀ :=
    lorentzianSplittingTheoremLaw_inhabited
  have hNot : ¬ ∀ cfg e, LorentzianSplittingTheoremLaw cfg → target e := by
    simpa only [indLaw] using
      hInd.cannot_entail (d := lorentzianSplittingConfigWitness) (v := v₀) (v₀ := v₀) hWit hFail
  exact ⟨hInd, hNot⟩

end

end LorentzianSplittingTheorem
