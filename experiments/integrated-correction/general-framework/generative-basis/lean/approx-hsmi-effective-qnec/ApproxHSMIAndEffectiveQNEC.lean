import ApproxHSMIAndEffectiveQNEC.WeaklyCurvedApproxHSMI
import ApproxHSMIAndEffectiveQNEC.FiniteCapacityCoarseGrainedQNEC
import ApproxHSMIAndEffectiveQNEC.TwoSidedWindowAndMotherFold
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import Mathlib.Tactic

/-!
# ApproxHSMIAndEffectiveQNEC — Root Synthesis & Epistemic Boundaries (`CFP14`)

Unites three formal pillars for **Weakly Curved Approximate Half-Sided Modular Inclusion (`ApproxHSMI`)
and Finite-Capacity Effective QNEC** across a two-sided mesoscopic scale window, built strictly
downward from `TypeIIIQNEC`, `GravityAttractionBridge.RaychaudhuriToEinstein`,
`LorentzianContinuumEmergence.KRPhaseSuppression`, `CFP9AnalyticFrontiers`, `InevitableLaws`,
`QuantumFrontierFoundations`, `OperationalSpace.Base`, `Becoming.Kernel.Modal`, and
`Becoming.FinitePrefixFirewall`:

1. **`ApproxHSMIAndEffectiveQNEC.WeaklyCurvedApproxHSMI`:**
   `ApproxHSMI` on `VonNeumannAlgebra H` with operator-norm defect `ε_IR (1 + |λ| exp(-2π t))`
   and IR scaling `irDefect cσ cR σSq R Δx`, exact recovery at `ε_IR = 0`
   (`approxHSMI_zero_defect_eq_exact`), concrete inhabited operator witness `shearedL2ApproxHSMI`
   on `L2Real`, Mathlib `HasDerivAt` KMS-strip approximate QNEC (`approx_hsmi_implies_approx_qnec`),
   weakly curved CLPW Type II QFC survival (`weakly_curved_clpw_approx_qfc`,
   `shear_focusing_margin_vs_hsmi_defect`), and countermodel `strong_curvature_breaks_approx_qfc_window`.
2. **`ApproxHSMIAndEffectiveQNEC.FiniteCapacityCoarseGrainedQNEC`:**
   Planck length from finite horizon entropy capacity `η_S < ∞`
   (`planck_length_from_finite_entropy_capacity`), Mathlib 4th-order MVT/Taylor discrete
   second-difference bound (`discreteSecondDiff_ge_of_deriv4_bound`), UV coarse-graining bound
   `Δ_h² S_rel ≥ -uvDefect` above critical `β_c` (`finite_capacity_coarse_qnec_uv_bound`), and
   two sharp UV countermodels (`sub_planck_uv_window_breaks_effective_qnec`,
   `subcritical_kr_phase_destroys_coarse_window`).
3. **`ApproxHSMIAndEffectiveQNEC.TwoSidedWindowAndMotherFold`:**
   Full U-shaped two-sided defect `totalWindowDefect cUV cIR ℓP Lcurv Δx`, unique optimal
   mesoscopic scale `Δx_* = (cUV / cIR)^(1/4) √(ℓP Lcurv)` and minimum `ε_min` via Mathlib
   `HasDerivAt` and AM–GM (`two_sided_effective_window_optimal_scale`,
   `two_sided_window_nonempty_iff`), dual UV/IR breakdown (`breakdown_at_both_uv_and_ir_walls`),
   and thin Rule-4 fold `effectiveWindowMotherSystem` into `CFP9AnalyticFrontiers.MotherSystem`.

**Explicit Scope, Limitations & Open Frontiers (`Not proved`):**
- **Not proved — 4D continuum interacting QFT existence (`effective_window_cannot_entail_4d_continuum_qft`):**
  Mesoscopic two-sided effective QNEC windows do not prove or entail the existence of 4D
  interacting continuum Haag–Kastler / Wightman quantum field theories.
- **Not proved — Strong non-perturbative quantum gravity (`perturbative_curved_qfc_cannot_entail_strong_nonperturbative_qg`):**
  Weakly curved perturbative CLPW focusing (`ε_IR ≤ σSq A / (4 G)`) does not prove or entail
  full non-perturbative quantum gravity beyond semiclassical horizons.
- **Not proved — Eternal certification from finite defect logs (`验 ⊭`, `finite_window_defect_logs_never_certify_eternal_effective_law`):**
  Finite window defect observations on `0 ≤ n ≤ N` never certify eternal effective QNEC
  admissibility across all future scales.
- **Is–Ought Boundary (`独 ⊭`, `approx_hsmi_evaluative_non_entails`, `approx_hsmi_cannot_entail_target`):**
  Via `OperationalSpace.metaethical_firewall_universal` and `Becoming.Kernel.Modal.ParamIndep`,
  descriptive `ApproxHSMIEffectiveQNECLaw` never entails `Becoming.Unrestricted` or any evaluative target.
-/

namespace ApproxHSMIAndEffectiveQNEC

open scoped BigOperators
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open QuantumOperatorLayer
open InevitableLaws
open LorentzianContinuumEmergence
open QuantumFrontierFoundations
open CFP9AnalyticFrontiers
open UmegakiDPI

/-! ## Section 1: Inhabited Root Configuration & Joint `ApproxHSMIEffectiveQNECLaw` -/

set_option genSizeOfSpec false in
/-- Joint root configuration uniting sheared `L2Real` parameters `δ ∈ (0, π)`, finite entropy
capacity `(hbar, η_S, c)`, two-sided window scales `(cUV, cIR, Lcurv, Δx)`, KR regime
`(c_act, β > β_c)`, Powers `R_λ` parameters `(lamP, k, φk)`, CLPW `(G, cShift)`, and
window tolerance `τ`. -/
structure ApproxHSMIEffectiveQNECConfig where
  δ : ℝ
  hδ0 : 0 < δ
  hδpi : δ < Real.pi
  hbar : ℝ
  hHbar : 0 < hbar
  η_S : ℝ
  hη : 0 < η_S
  c : ℝ
  hc : 0 < c
  cUV : ℝ
  hcUV : 0 < cUV
  cIR : ℝ
  hcIR : 0 < cIR
  Lcurv : ℝ
  hLcurv : 0 < Lcurv
  Δx : ℝ
  hΔx : 0 < Δx
  c_act : ℝ
  hc_act : 0 < c_act
  β : ℝ
  hβ : criticalBetaKR c_act < β
  lamP : ℝ
  h0P : 0 < lamP
  k : ℕ
  φk : DensityState (QubitConfig k)
  G : ℝ
  hG : 0 < G
  cShift : ℝ
  τ : ℝ

set_option genSizeOfSpec false in
/-- Joint structural law satisfied by every admissible `ApproxHSMIEffectiveQNECConfig`, uniting
sheared `ApproxHSMI` on `L2Real` (exact HSMI broken, `ε_IR = 4 |δ|`), finite-capacity Planck
scale, two-sided window lower bound `ε_min ≤ totalWindowDefect`, Rule-4 `MotherLawProperties`,
Powers `R_λ` finite-cylinder UV stability, and CLPW crossed-product dynamics. -/
structure ApproxHSMIEffectiveQNECLaw (cfg : ApproxHSMIEffectiveQNECConfig) : Prop where
  shearedApproxHSMI :
    (shearedL2ApproxHSMI cfg.δ).ε_IR = 4 * |cfg.δ| ∧
    ¬ (∀ t lam : ℝ,
      (shearedL2ApproxHSMI cfg.δ).U t * (shearedL2ApproxHSMI cfg.δ).V lam *
        (shearedL2ApproxHSMI cfg.δ).U (-t) =
        (shearedL2ApproxHSMI cfg.δ).V (Real.exp (-2 * Real.pi * t) * lam))
  planckFromCapacity :
    let ℓP := planckLength cfg.hbar (horizonNewtonConstant cfg.hbar cfg.η_S) cfg.c
    ℓP ^ 2 = 1 / (4 * cfg.η_S * cfg.c ^ 3) ∧ 0 < ℓP
  optimalWindowLowerBound :
    let ℓP := planckLength cfg.hbar (horizonNewtonConstant cfg.hbar cfg.η_S) cfg.c
    minWindowDefect cfg.cUV cfg.cIR ℓP cfg.Lcurv ≤
      totalWindowDefect cfg.cUV cfg.cIR ℓP cfg.Lcurv cfg.Δx
  motherProperties : MotherLawProperties (effectiveWindowMotherSystem cfg.τ)
  powersFiniteLocal : ∀ m : ℕ, cfg.k ≤ m →
    umegakiRelEnt ((localPerturbSeq cfg.lamP cfg.h0P cfg.k cfg.φk).state m)
        (powersCylinderState cfg.lamP cfg.h0P m) =
      umegakiRelEnt cfg.φk (powersCylinderState cfg.lamP cfg.h0P cfg.k)
  clpwLaw : CrossedProductDynamicsLaw canonicalCrossedProductData cfg.cShift

theorem approxHSMIEffectiveQNECLaw_holds (cfg : ApproxHSMIEffectiveQNECConfig) :
    ApproxHSMIEffectiveQNECLaw cfg where
  shearedApproxHSMI := shearedL2ApproxHSMI_breaks_exact_hsmi cfg.hδ0 cfg.hδpi
  planckFromCapacity :=
    (planck_length_from_finite_entropy_capacity cfg.hbar cfg.c cfg.hHbar cfg.hc).1 cfg.η_S cfg.hη
  optimalWindowLowerBound := by
    have hℓ :=
      ((planck_length_from_finite_entropy_capacity cfg.hbar cfg.c cfg.hHbar cfg.hc).1
        cfg.η_S cfg.hη).2
    exact ((two_sided_effective_window_optimal_scale cfg.cUV cfg.cIR
      (planckLength cfg.hbar (horizonNewtonConstant cfg.hbar cfg.η_S) cfg.c)
      cfg.Lcurv cfg.hcUV cfg.hcIR hℓ cfg.hLcurv).2 cfg.Δx cfg.hΔx).1
  motherProperties := motherLawProperties_holds (effectiveWindowMotherSystem cfg.τ)
  powersFiniteLocal _ hkm := localPerturb_relEnt_eq_const cfg.h0P cfg.k cfg.φk hkm
  clpwLaw := crossed_product_law_holds canonicalCrossedProductData cfg.cShift

/-- Concrete inhabited root witness configuration for `ApproxHSMIEffectiveQNECLaw`. -/
noncomputable def approxHSMIEffectiveQNECConfigWitness : ApproxHSMIEffectiveQNECConfig where
  δ := 1 / 2
  hδ0 := by norm_num
  hδpi := by linarith [Real.two_le_pi]
  hbar := 1
  hHbar := one_pos
  η_S := 1
  hη := one_pos
  c := 1
  hc := one_pos
  cUV := 1
  hcUV := one_pos
  cIR := 1
  hcIR := one_pos
  Lcurv := 100
  hLcurv := by norm_num
  Δx := 1
  hΔx := one_pos
  c_act := 1
  hc_act := one_pos
  β := 1
  hβ := by
    unfold criticalBetaKR
    have hlog : Real.log 2 ≤ 1 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  lamP := 1 / 2
  h0P := by norm_num
  k := 1
  φk := powersCylinderState (1 / 2) (by norm_num) 1
  G := 1
  hG := one_pos
  cShift := 0
  τ := 1

theorem approxHSMIEffectiveQNECLaw_inhabited :
    ApproxHSMIEffectiveQNECLaw approxHSMIEffectiveQNECConfigWitness :=
  approxHSMIEffectiveQNECLaw_holds approxHSMIEffectiveQNECConfigWitness

/-! ## Section 2: Open-Frontier Honesty Walls (`ParamIndep`) -/

section OpenFrontierWalls

set_option genSizeOfSpec false in
/-- Parameter specification for 4D continuum interacting quantum field theory existence. -/
structure FourDContinuumQFTSpec where
  coupling : ℝ
  uvScale : ℝ
  continuumExists : Prop

def unproved4DContinuumQFT : FourDContinuumQFTSpec where
  coupling := 1
  uvScale := 1
  continuumExists := False

def EffectiveWindowWith4DQFT (cfg : ApproxHSMIEffectiveQNECConfig)
    (_ : FourDContinuumQFTSpec) : Prop :=
  ApproxHSMIEffectiveQNECLaw cfg

def FourDContinuumQFTCertified (spec : FourDContinuumQFTSpec) : Prop :=
  spec.continuumExists

/-- **Open Frontier 1 (`effective_window_cannot_entail_4d_continuum_qft`):**
Via `Becoming.Kernel.Modal.ParamIndep`, `ApproxHSMIEffectiveQNECLaw` never entails the existence
of 4D continuum interacting quantum field theories (`a → 0`). -/
theorem effective_window_cannot_entail_4d_continuum_qft
    (spec : FourDContinuumQFTSpec) :
    ParamIndep EffectiveWindowWith4DQFT ∧
    ¬ ∀ cfg s, EffectiveWindowWith4DQFT cfg s → FourDContinuumQFTCertified s := by
  have hInd : ParamIndep EffectiveWindowWith4DQFT := fun _ _ _ h => h
  have hWit : EffectiveWindowWith4DQFT approxHSMIEffectiveQNECConfigWitness spec :=
    approxHSMIEffectiveQNECLaw_inhabited
  have hFail : ¬ FourDContinuumQFTCertified unproved4DContinuumQFT := id
  exact ⟨hInd, hInd.cannot_entail
    (d := approxHSMIEffectiveQNECConfigWitness) (v := spec) (v₀ := unproved4DContinuumQFT)
    hWit hFail⟩

set_option genSizeOfSpec false in
/-- Parameter specification for strong non-perturbative curved-spacetime quantum gravity. -/
structure StrongNonPerturbativeQGSpec where
  curvatureScale : ℝ
  planckRatio : ℝ
  nonperturbativeCertified : Prop

def unprovedStrongNonPerturbativeQG : StrongNonPerturbativeQGSpec where
  curvatureScale := 1
  planckRatio := 1
  nonperturbativeCertified := False

def EffectiveWindowWithStrongQG (cfg : ApproxHSMIEffectiveQNECConfig)
    (_ : StrongNonPerturbativeQGSpec) : Prop :=
  ApproxHSMIEffectiveQNECLaw cfg

def StrongNonPerturbativeQGCertified (spec : StrongNonPerturbativeQGSpec) : Prop :=
  spec.nonperturbativeCertified

/-- **Open Frontier 2 (`perturbative_curved_qfc_cannot_entail_strong_nonperturbative_qg`):**
Via `Becoming.Kernel.Modal.ParamIndep`, `ApproxHSMIEffectiveQNECLaw` (weakly curved perturbative
CLPW focusing) never entails strong non-perturbative quantum gravity. -/
theorem perturbative_curved_qfc_cannot_entail_strong_nonperturbative_qg
    (spec : StrongNonPerturbativeQGSpec) :
    ParamIndep EffectiveWindowWithStrongQG ∧
    ¬ ∀ cfg s, EffectiveWindowWithStrongQG cfg s → StrongNonPerturbativeQGCertified s := by
  have hInd : ParamIndep EffectiveWindowWithStrongQG := fun _ _ _ h => h
  have hWit : EffectiveWindowWithStrongQG approxHSMIEffectiveQNECConfigWitness spec :=
    approxHSMIEffectiveQNECLaw_inhabited
  have hFail : ¬ StrongNonPerturbativeQGCertified unprovedStrongNonPerturbativeQG := id
  exact ⟨hInd, hInd.cannot_entail
    (d := approxHSMIEffectiveQNECConfigWitness) (v := spec) (v₀ := unprovedStrongNonPerturbativeQG)
    hWit hFail⟩

end OpenFrontierWalls

/-! ## Section 3: Boundary 1 (`验 ⊭`) & Boundary 2 (`独 ⊭`) -/

section EpistemicBoundaries

/-- Agreement of two window defect log sequences `log₁, log₂ : ℕ → ℝ` on all finite horizons
`n ≤ N`. -/
def WindowDefectLogAgree (N : ℕ) (log₁ log₂ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ≤ N → log₁ n = log₂ n

/-- Eternal admissibility of a window defect log under tolerance `τ`. -/
def EternalEffectiveWindowLog (τ : ℝ) (log : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, log n ≤ τ

/-- **Boundary 1 (`验 ⊭` — `finite_window_defect_logs_never_certify_eternal_effective_law`):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, for any finite log horizon
`N : ℕ` and tolerance `τ ≥ 0`, no prefix-closed certificate `cert` (`Closed (WindowDefectLogAgree N) cert`)
can be both sound and complete for `EternalEffectiveWindowLog τ`. -/
theorem finite_window_defect_logs_never_certify_eternal_effective_law (N : ℕ) (τ : ℝ)
    (hτ : 0 ≤ τ) (cert : (ℕ → ℝ) → Prop)
    (hClosed : Closed (WindowDefectLogAgree N) cert) :
    ¬ ((∀ s, EternalEffectiveWindowLog τ s → cert s) ∧
       (∀ s, cert s → EternalEffectiveWindowLog τ s)) := by
  let logGood : ℕ → ℝ := fun _ => 0
  let logBad : ℕ → ℝ := fun n => if n ≤ N then 0 else τ + 1
  have hAgree : WindowDefectLogAgree N logGood logBad := by
    intro n hn
    dsimp only [logGood, logBad]
    rw [if_pos hn]
  have hYes : EternalEffectiveWindowLog τ logGood := fun _ => hτ
  have hNo : ¬ EternalEffectiveWindowLog τ logBad := by
    intro hAll
    have hBad := hAll (N + 1)
    dsimp only [logBad] at hBad
    rw [if_neg (by omega)] at hBad
    linarith
  exact (agree_refutes_exact_classifier hAgree hYes hNo cert hClosed).2.2

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` over `ApproxHSMIEffectiveQNECConfig`. -/
noncomputable def approxHSMIBoundaryWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F ApproxHSMIEffectiveQNECConfig where
  Law := ApproxHSMIEffectiveQNECLaw
  d := approxHSMIEffectiveQNECConfigWitness
  holds := approxHSMIEffectiveQNECLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Boundary 2 (`独 ⊭` — `approx_hsmi_evaluative_non_entails`):**
Via `OperationalSpace.metaethical_firewall_universal`, descriptive `ApproxHSMIEffectiveQNECLaw`
never entails `Becoming.Unrestricted`, keeping normative orientation (`生生`) outside physical
dynamics. -/
theorem approx_hsmi_evaluative_non_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := approxHSMIBoundaryWitness p f
    ¬ (∀ cfg' (sig : Pos → Nat → F → Prop), w.Law cfg' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval := by
  have h := OperationalSpace.metaethical_firewall_universal (approxHSMIBoundaryWitness p f)
  exact ⟨h.1, h.2⟩

/-- **Boundary 2 Parameter Independence (`approx_hsmi_cannot_entail_target`):**
Via `Becoming.Kernel.Modal.ParamIndep`, `ApproxHSMIEffectiveQNECLaw` cannot entail any evaluative
target falsified at a counter-parameter `v₀ : Eval`. -/
theorem approx_hsmi_cannot_entail_target {Eval : Type}
    (target : Eval → Prop) (v v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (cfg : ApproxHSMIEffectiveQNECConfig) (_ : Eval) =>
      ApproxHSMIEffectiveQNECLaw cfg) ∧
    ¬ ∀ cfg e, ApproxHSMIEffectiveQNECLaw cfg → target e := by
  let indLaw : ApproxHSMIEffectiveQNECConfig → Eval → Prop :=
    fun cfg _ => ApproxHSMIEffectiveQNECLaw cfg
  have hInd : ParamIndep indLaw := fun _ _ _ h => h
  have hWit : indLaw approxHSMIEffectiveQNECConfigWitness v := approxHSMIEffectiveQNECLaw_inhabited
  exact ⟨hInd, hInd.cannot_entail
    (d := approxHSMIEffectiveQNECConfigWitness) (v := v) (v₀ := v₀) hWit hFail⟩

end EpistemicBoundaries

end ApproxHSMIAndEffectiveQNEC
