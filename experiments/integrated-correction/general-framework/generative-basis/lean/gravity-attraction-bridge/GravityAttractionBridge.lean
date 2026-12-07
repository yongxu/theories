import GravityAttractionBridge.WeakFieldPoissonNewton
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets

/-!
# GravityAttractionBridge — Root Synthesis & Epistemic Boundaries (`CFP10b`)

Analytic Mathlib lane (`CFP10b`, strict 3 Mathlib axioms `["Classical.choice", "Quot.sound", "propext"]`,
zero `UniversalKernel` imports, zero `CausalMetricEquivalence` imports). Connects quantum
relative-entropy data processing (`UmegakiDPI`), quantum focusing and QNEC
(`QuantumFocusingAndQNEC`), null Raychaudhuri concavity & Jacobson–Einstein balance
(`RaychaudhuriToEinstein`), and weak-field static dust → Poisson → 3D Newton inverse-square
attraction (`WeakFieldPoissonNewton`):

1. `QuantumFocusingAndQNEC`: Tripartite strong subadditivity from `UmegakiDPI.umegakiRelEnt_dpi_kraus`
   via `traceCChannel`, discrete cut submodularity & holographic `mincut_submodular_ssa`,
   `qfc_and_raychaudhuri_entail_qnec`, `dpi_qnec_forces_null_focusing`, and three sharp
   countermodels (`negative_entropy_density_flips_to_repulsion`,
   `infinite_entropy_capacity_decouples_gravity`, `quantum_casimir_negative_energy_allowed_by_qnec`).
2. `RaychaudhuriToEinstein`: Exact `(√A)'' = -(1/2) √A (σ² + R_kk)` via `HasDerivAt`, concavity
   of `√A`, Hawking–Penrose caustic bound `T < 2 / |θ₀|` with exact saturation, and Jacobson
   Clausius + Bianchi bridge fixing `G = horizonNewtonConstant hbar η_S = 1 / (4 * hbar * η_S) > 0`
   and attractive null focusing.
3. `WeakFieldPoissonNewton`: Static dust `einsteinTensor R = (8 * π * G) • T` →
   `R 0 0 = 4 * π * G * ρ` → Poisson equation `∇² Φ = 4 * π * G * ρ` → 3D Cartesian & radial
   harmonicity (`Φ(r) = -G M / r`), Gauss flux invariance, inward `1 / r²` attraction, and
   uniqueness of `1 / r²` to `d = 3` spatial dimensions.
4. `GravityAttractionBridge`: Root `GravityAttractionBridgeLaw`, end-to-end
   `dpi_to_newton_attraction_chain`, Boundary 1 (`验 ⊭`: finite-window radial force measurements
   cannot certify eternal `1 / r²`), and Boundary 2 (`独 ⊭`: evaluative orientation `生生` /
   `Becoming.Unrestricted` is not entailed by gravitational dynamics).

**Explicit Scope, Limitations & Open Frontiers (`Not proved`):**
- **Not proved — Full nonlinear 4D Einstein field equations:** The Raychaudhuri–Jacobson bridge
  operates in local Minkowski tangent frames (`InevitableLaws.jacobson_clausius_iff_einstein_form`),
  and the Newtonian reduction uses the static dust linearized weak-field relation
  `R 0 0 = ∇² Φ`; full nonlinear curved-spacetime PDE dynamics and backreaction are not proved.
- **Not proved — Unbounded-algebra QNEC / full 4D quantum gravity:** Quantum SSA is proved on
  finite-dimensional matrix algebras (`DensityState`), and QFC/QNEC uses scalar entropy-density
  parameters `(hbar, η_S)` rather than interacting 4D Haag–Kastler QFT or non-perturbative 4D QG.
- **Not proved — Eternal empirical certification (`验 ⊭`):** Finite-window measurements on
  `[r_min, r_max]` never certify universal `1 / r²` attraction at arbitrarily large or small
  radii (`finite_radial_window_cannot_certify_inverse_square`).
- **Not proved — Normative orientation (`独 ⊭`):** Descriptive gravitational attraction and
  horizon thermodynamics never entail `Becoming.Unrestricted` or any evaluative orientation
  (`gravity_attraction_evaluative_non_entails`, `gravity_attraction_cannot_entail_target`).
-/

namespace GravityAttractionBridge

open scoped Matrix BigOperators Topology
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open QuantumOperatorLayer
open CausalFlowPhysics
open InevitableLaws
open QuantumFrontierFoundations

noncomputable section

/-! ## Section 1: Inhabited Configuration, Master Law & End-to-End Attraction Chain -/

/-- Configuration parameters for `GravityAttractionBridgeLaw`. -/
structure GravityAttractionBridgeConfig where
  hbar : ℝ
  η_S : ℝ
  M : ℝ
  ρ : ℝ
  hhbar : 0 < hbar
  hη : 0 < η_S
  hM : 0 < M

/-- Canonical inhabited configuration witness (`hbar = 1`, `η_S = 1 / 4`, `M = 1`, `ρ = 1`). -/
def gravityAttractionBridgeConfigWitness : GravityAttractionBridgeConfig where
  hbar := 1
  η_S := 1 / 4
  M := 1
  ρ := 1
  hhbar := one_pos
  hη := by norm_num
  hM := one_pos

/-- Joint structural law uniting DPI → tripartite SSA, QFC/QNEC focusing positivity,
Raychaudhuri `√A` concavity, Jacobson–Einstein positive `G`, and 3D Newton inverse-square
attraction. -/
structure GravityAttractionBridgeLaw (cfg : GravityAttractionBridgeConfig) : Prop where
  tripartiteSSA :
    ∀ {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] (ρ : DensityState (A × (B × C))),
      quantumMutualInfo (partialTraceC_density ρ) ≤ quantumMutualInfo ρ
  positiveG : 0 < horizonNewtonConstant cfg.hbar cfg.η_S
  qnecNullFocusing :
    ∀ {A_cross Rkk Tkk S_out_dd : ℝ}, 0 < A_cross →
      Rkk = 8 * Real.pi * horizonNewtonConstant cfg.hbar cfg.η_S * Tkk →
      (cfg.hbar / (2 * Real.pi * A_cross)) * S_out_dd ≤ Tkk →
      0 ≤ S_out_dd →
      0 ≤ Tkk ∧ 0 ≤ Rkk
  newtonAttraction :
    ∀ {r : ℝ}, 0 < r →
      -deriv (newtonPotential (horizonNewtonConstant cfg.hbar cfg.η_S) cfg.M) r =
        -(horizonNewtonConstant cfg.hbar cfg.η_S) * cfg.M / r ^ 2 ∧
      -deriv (newtonPotential (horizonNewtonConstant cfg.hbar cfg.η_S) cfg.M) r < 0
  cartesianHarmonic :
    ∀ (x : Fin 3 → ℝ), normSq3D x ≠ 0 →
      laplacian3D (cartesianNewtonPotential (horizonNewtonConstant cfg.hbar cfg.η_S) cfg.M) x = 0

theorem gravityAttractionBridgeLaw_holds (cfg : GravityAttractionBridgeConfig) :
    GravityAttractionBridgeLaw cfg where
  tripartiteSSA ρ := (tripartite_ssa_from_umegaki_dpi ρ).1
  positiveG := by
    unfold horizonNewtonConstant
    have h1 := cfg.hhbar
    have h2 := cfg.hη
    positivity
  qnecNullFocusing hA hEin hQNEC hDPI :=
    let h := dpi_qnec_forces_null_focusing cfg.hhbar cfg.hη hA hEin hQNEC hDPI
    ⟨h.1, h.2.1⟩
  newtonAttraction hr :=
    let hG : 0 < horizonNewtonConstant cfg.hbar cfg.η_S := by
      unfold horizonNewtonConstant
      have h1 := cfg.hhbar
      have h2 := cfg.hη
      positivity
    newton_radial_attraction_inverse_square hG cfg.hM hr
  cartesianHarmonic x hx :=
    cartesian_newton_potential_harmonic_3d (horizonNewtonConstant cfg.hbar cfg.η_S) cfg.M x hx

theorem gravityAttractionBridgeLaw_inhabited :
    GravityAttractionBridgeLaw gravityAttractionBridgeConfigWitness :=
  gravityAttractionBridgeLaw_holds gravityAttractionBridgeConfigWitness

/-- Named output bundle for `dpi_to_newton_attraction_chain`. -/
structure NewtonAttractionChainResult
    (hbar η_S M ρ : ℝ) (R_ric T_stress R_weak : SpacetimeTensor)
    (k : Fin 4 → ℝ) (A : ℝ → ℝ) (lam0 : ℝ) (Φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) (r : ℝ) : Prop where
  newtonConstPos : 0 < horizonNewtonConstant hbar η_S
  nullRicciNonneg : 0 ≤ k ⬝ᵥ (R_ric *ᵥ k)
  sqrtAreaConcaveAt : deriv (deriv (fun t => Real.sqrt (A t))) lam0 ≤ 0
  poissonEq : laplacian3D Φ x = 4 * Real.pi * horizonNewtonConstant hbar η_S * ρ
  radialAttraction :
    -deriv (newtonPotential (horizonNewtonConstant hbar η_S) M) r =
      -(horizonNewtonConstant hbar η_S) * M / r ^ 2 ∧
    -deriv (newtonPotential (horizonNewtonConstant hbar η_S) M) r < 0

/-- **End-to-End DPI-to-Newton Attraction Chain (`dpi_to_newton_attraction_chain`):**
Chains quantum DPI/QNEC positivity (`0 ≤ S_out_dd` + QNEC), Jacobson–Clausius horizon balance,
Raychaudhuri `(√A)'' ≤ 0`, weak-field static-dust Einstein equation (`∇² Φ = 4 π G ρ`), and
strictly inward `1 / r²` Newtonian attraction `-G M / r² < 0`. -/
theorem dpi_to_newton_attraction_chain
    {hbar κ η_S M ρ : ℝ} (hhbar : 0 < hbar) (hκ : 0 < κ) (hη : 0 < η_S) (hM : 0 < M)
    (R_ric T_stress R_weak : SpacetimeTensor)
    (hR : R_ricᵀ = R_ric) (hT : T_stressᵀ = T_stress)
    (hClausius : ∀ k, IsNullVector k →
      deltaQ T_stress k = T_unruh hbar κ * deltaS η_S κ R_ric k)
    (k : Fin 4 → ℝ) (hk : IsNullVector k)
    {A_cross S_out_dd : ℝ} (hA_cross : 0 < A_cross)
    (hQNEC : (hbar / (2 * Real.pi * A_cross)) * S_out_dd ≤ deltaQ T_stress k)
    (hDPI : 0 ≤ S_out_dd)
    {A θ : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s) {lam0 σSq : ℝ} (hlam0 : lam0 ∈ s)
    (hA_pos : ∀ lam ∈ s, 0 < A lam)
    (hA_deriv : ∀ lam ∈ s, HasDerivAt A (θ lam * A lam) lam)
    (hθ_deriv : HasDerivAt θ (-(1 / 2 : ℝ) * (θ lam0) ^ 2 - σSq - k ⬝ᵥ (R_ric *ᵥ k)) lam0)
    (hσ : 0 ≤ σSq)
    (Φ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ)
    (hEinDust : einsteinTensor R_weak = (8 * Real.pi * horizonNewtonConstant hbar η_S) • staticDustStress ρ)
    (hWeak : R_weak 0 0 = laplacian3D Φ x)
    {r : ℝ} (hr : 0 < r) :
    NewtonAttractionChainResult hbar η_S M ρ R_ric T_stress R_weak k A lam0 Φ x r := by
  have hRay := qnec_focusing_fixes_einstein_attraction_sign (Λ := 0) R_ric T_stress hR hT
    hhbar hκ hη hClausius k hk hA_cross hQNEC hDPI
  have hG : 0 < horizonNewtonConstant hbar η_S := hRay.1
  have hPoisson := einstein_dust_to_poisson_equation R_weak Φ x (horizonNewtonConstant hbar η_S) ρ
    hEinDust hWeak
  have hNewt := newton_radial_attraction_inverse_square hG hM hr
  exact {
    newtonConstPos := hG
    nullRicciNonneg := hRay.2.2.2.1
    sqrtAreaConcaveAt := hRay.2.2.2.2 hs hlam0 hA_pos hA_deriv hθ_deriv hσ
    poissonEq := hPoisson
    radialAttraction := hNewt
  }

/-! ## Section 2: Boundary 1 (`验 ⊭`) — Finite Radial Window Cannot Certify Eternal `1 / r²` -/

/-- Agreement of two radial force laws on the finite observational window `[r_min, r_max]`. -/
def radialWindowAgree (r_min r_max : ℝ) (f g : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, r_min ≤ r → r ≤ r_max → f r = g r

/-- Pure inverse-square Newtonian attraction law across all positive radii `r > 0`. -/
def eternalInverseSquareForce (G M : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → f r = -G * M / r ^ 2

/-- Modified force law agreeing identically with `-G M / r²` on the window `[r_min, r_max]`
and decaying exponentially outside `[r_min, r_max]` (UV/IR screening outside the observed band). -/
def yukawaScreenedForce (G M r_min r_max : ℝ) (r : ℝ) : ℝ :=
  (-G * M / r ^ 2) * Real.exp (-max 0 (r_min - r) - max 0 (r - r_max))

theorem yukawaScreenedForce_agrees (G M r_min r_max : ℝ) :
    radialWindowAgree r_min r_max (fun r => -G * M / r ^ 2) (yukawaScreenedForce G M r_min r_max) := by
  intro r hr_min hr_max
  unfold yukawaScreenedForce
  have h1 : r_min - r ≤ 0 := sub_nonpos.mpr hr_min
  have h2 : r - r_max ≤ 0 := sub_nonpos.mpr hr_max
  rw [max_eq_left h1, max_eq_left h2, neg_zero, sub_zero, Real.exp_zero, mul_one]

theorem yukawaScreenedForce_breaks_at_far_radius
    {G M r_min r_max : ℝ} (hG : 0 < G) (hM : 0 < M) (hr_le : r_min ≤ r_max) (hr_max : 0 < r_max) :
    ¬ eternalInverseSquareForce G M (yukawaScreenedForce G M r_min r_max) := by
  intro hEt
  let rFar := r_max + 1
  have hrFar : 0 < rFar := by dsimp [rFar]; linarith
  have hEq := hEt rFar hrFar
  unfold yukawaScreenedForce at hEq
  have hmin : max 0 (r_min - rFar) = 0 := max_eq_left (by dsimp [rFar]; linarith)
  have hmax : max 0 (rFar - r_max) = 1 := by
    dsimp [rFar]
    norm_num
  rw [hmin, hmax, neg_zero, zero_sub] at hEq
  have hForce_ne : -G * M / rFar ^ 2 ≠ 0 := by
    have hpos : 0 < G * M / rFar ^ 2 := by positivity
    intro h0
    have hneg : -G * M / rFar ^ 2 = -(G * M / rFar ^ 2) := by ring
    linarith
  have hExp : Real.exp (-1 : ℝ) = 1 := by
    have hmul : (-G * M / rFar ^ 2) * Real.exp (-1 : ℝ) = (-G * M / rFar ^ 2) * 1 := by
      simpa [mul_one] using hEq
    exact mul_left_cancel₀ hForce_ne hmul
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- **Boundary 1 (`finite_radial_window_cannot_certify_inverse_square`):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, no certificate `cert`
closed under finite-window radial agreement on `[r_min, r_max]` can be both sound and
complete for eternal `1 / r²` attraction across all `r > 0`. -/
theorem finite_radial_window_cannot_certify_inverse_square
    {G M r_min r_max : ℝ} (hG : 0 < G) (hM : 0 < M) (hr_le : r_min ≤ r_max) (hr_max : 0 < r_max)
    (cert : (ℝ → ℝ) → Prop)
    (hClosed : Closed (radialWindowAgree r_min r_max) cert) :
    ((∀ f, cert f → eternalInverseSquareForce G M f) → ¬ cert (fun r => -G * M / r ^ 2)) ∧
    ((∀ f, eternalInverseSquareForce G M f → cert f) → cert (yukawaScreenedForce G M r_min r_max)) ∧
    ¬ ((∀ f, eternalInverseSquareForce G M f → cert f) ∧
       (∀ f, cert f → eternalInverseSquareForce G M f)) :=
  agree_refutes_exact_classifier
    (yukawaScreenedForce_agrees G M r_min r_max)
    (fun _ _ => rfl)
    (yukawaScreenedForce_breaks_at_far_radius hG hM hr_le hr_max)
    cert
    hClosed

/-! ## Section 3: Boundary 2 (`独 ⊭`) — Descriptive Gravity Does Not Entail Orientation -/

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` over `GravityAttractionBridgeConfig`. -/
def gravityAttractionEvaluativeWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F GravityAttractionBridgeConfig where
  Law := GravityAttractionBridgeLaw
  d := gravityAttractionBridgeConfigWitness
  holds := gravityAttractionBridgeLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Boundary 2 (`gravity_attraction_evaluative_non_entails`):**
Via `OperationalSpace.metaethical_firewall_universal`, `GravityAttractionBridgeLaw` never
entails `Becoming.Unrestricted`, keeping normative orientation (`生生`) outside descriptive law. -/
theorem gravity_attraction_evaluative_non_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := gravityAttractionEvaluativeWitness p f
    ¬ (∀ cfg' (sig : Pos → Nat → F → Prop), w.Law cfg' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (gravityAttractionEvaluativeWitness p f)

/-- **Parameter Independence (`gravity_attraction_cannot_entail_target`):**
Via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `GravityAttractionBridgeLaw` cannot entail
any evaluative target falsified at a counter-parameter `v₀ : Eval`. -/
theorem gravity_attraction_cannot_entail_target {Eval : Type}
    (target : Eval → Prop) (v v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (cfg : GravityAttractionBridgeConfig) (_ : Eval) =>
      GravityAttractionBridgeLaw cfg) ∧
    ¬ ∀ cfg e, GravityAttractionBridgeLaw cfg → target e := by
  let indLaw : GravityAttractionBridgeConfig → Eval → Prop :=
    fun cfg _ => GravityAttractionBridgeLaw cfg
  have hInd : ParamIndep indLaw := fun _ _ _ h => h
  have hWit : indLaw gravityAttractionBridgeConfigWitness v :=
    gravityAttractionBridgeLaw_inhabited
  exact ⟨hInd, hInd.cannot_entail
    (d := gravityAttractionBridgeConfigWitness) (v := v) (v₀ := v₀) hWit hFail⟩

end

end GravityAttractionBridge
