import ApproxHSMIAndEffectiveQNEC.WeaklyCurvedApproxHSMI
import ApproxHSMIAndEffectiveQNEC.PerturbativeBogoliubovDerivation
import ApproxHSMIAndEffectiveQNEC.PerturbativeCurvedQFC
import ApproxHSMIAndEffectiveQNEC.FiniteCapacityCoarseGrainedQNEC
import ApproxHSMIAndEffectiveQNEC.FiniteCapacityCoarseGraining
import ApproxHSMIAndEffectiveQNEC.TwoSidedWindowAndMotherFold
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import Mathlib.Tactic

/-!
# ApproxHSMIAndEffectiveQNEC — Unified Root Synthesis, `C04` Bogoliubov Peel & `CFP15/16` Fold

Unites **Weakly Curved Approximate Half-Sided Modular Inclusion (`ApproxHSMI`)**, **explicit
unitary Bogoliubov derivation (`C04` peel)**, **perturbative curved QFC (Approaching Wall 2)**,
**finite-capacity `O(a)` coarse-grained QNEC (Bypassing Wall 1)**, and the **two-sided
mesoscopic scale window folded into `CFP9b` (`UnifiedMotherLaw.MotherSystem`)**:

1. **`ApproxHSMIAndEffectiveQNEC.WeaklyCurvedApproxHSMI`:**
   `ApproxHSMI` on `VonNeumannAlgebra H` with operator-norm defect `ε_IR (1 + |λ| exp(-2π t))`
   and IR scaling `irDefect cσ cR σSq R Δx`, exact recovery at `ε_IR = 0`
   (`approxHSMI_zero_defect_eq_exact`), sheared witness `shearedL2ApproxHSMI`, Mathlib `HasDerivAt`
   KMS-strip approximate QNEC (`approx_hsmi_implies_approx_qnec`), weakly curved CLPW Type II QFC
   survival (`weakly_curved_clpw_approx_qfc`, `shear_focusing_margin_vs_hsmi_defect`), and
   countermodel `strong_curvature_breaks_approx_qfc_window`.
2. **`ApproxHSMIAndEffectiveQNEC.PerturbativeBogoliubovDerivation` (`C04` peel):**
   Derives both the `ApproxHSMI` operator-norm defect bound via `HasDerivAt` / Duhamel remainder
   bounds (`duhamel_unitary_flow_defect_bound`, `duhamel_approx_hsmi_defect_bound`,
   `bogoliubovL2ApproxHSMI`) AND the perturbative relative-entropy second-derivative lower bound
   `-ε_IR` and semi-convexity directly from `HasDerivAt` twice on an explicit `C²` unitary
   Bogoliubov perturbation (`bogoliubov_conjugation_second_deriv_bound`,
   `bogoliubov_derives_approx_qnec_lower_bound`, `l2_bogoliubov_derives_hsmi_and_qnec_bound`).
3. **`ApproxHSMIAndEffectiveQNEC.PerturbativeCurvedQFC` (folded `CFP16` Pillar 1):**
   Explicit `curvedErrorBudget`, `PerturbativeNullCut` grounded directly by Bogoliubov flow
   (`bogoliubov_flow_instantiates_perturbative_null_cut`), `sub_expansion_shear_assists_focusing`,
   `small_curvature_neighborhood_preserves_qfc`, `flat_stationary_limit_recovers_exact_clpw_qfc`,
   and countermodel `strong_expansion_tidal_defect_breaks_perturbative_qfc`.
4. **`ApproxHSMIAndEffectiveQNEC.FiniteCapacityCoarseGrainedQNEC` & `FiniteCapacityCoarseGraining`
   (folded `CFP16` Pillar 2):**
   Planck length from finite horizon entropy capacity `η_S < ∞`
   (`planck_length_from_finite_entropy_capacity`, `finite_capacity_fixes_planck_area_and_newton_G`),
   4th-order Taylor (`discreteSecondDiff_ge_of_deriv4_bound`) and 2nd-derivative Lipschitz `O(a)`
   bounds (`discrete_second_diff_qnec_error_bound`), supercritical `β > β_c` UV bound + Powers
   `R_λ` Connes-cocycle cutoff invariance, and UV countermodels
   (`sub_planck_uv_window_breaks_effective_qnec`, `subcritical_kr_phase_destroys_coarse_window`,
   `sub_planck_aliasing_breaks_discrete_qnec`).
5. **`ApproxHSMIAndEffectiveQNEC.TwoSidedWindowAndMotherFold`:**
   Full U-shaped two-sided defect `totalWindowDefect cUV cIR ℓP Lcurv Δx`, unique optimal
   mesoscopic scale `Δx_* = (cUV / cIR)^(1/4) √(ℓP Lcurv)` and minimum `ε_min` via Mathlib
   `HasDerivAt` and AM–GM (`two_sided_effective_window_optimal_scale`,
   `two_sided_window_nonempty_iff`), dual UV/IR breakdown (`breakdown_at_both_uv_and_ir_walls`),
   and thin Rule-4 fold `effectiveWindowMotherSystem` into `CFP9AnalyticFrontiers.MotherSystem`.

**Explicit Scope, Limitations & Open Frontiers (`Not proved`):**
- **Not proved — 4D continuum interacting QFT existence (`effective_window_cannot_entail_4d_continuum_qft`):**
  Mesoscopic two-sided effective QNEC windows and `O(a)` finite-capacity bounds never prove or
  entail the existence of `a = 0` 4D interacting continuum Haag–Kastler / Wightman QFTs.
- **Not proved — Strong non-perturbative quantum gravity (`perturbative_curved_qfc_cannot_entail_strong_nonperturbative_qg`):**
  Weakly curved perturbative CLPW focusing (`ε_IR ≤ σSq A / (4 G)`) and `curvedErrorBudget`
  never prove or entail full non-perturbative quantum gravity beyond semiclassical horizons.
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
open LorentzianSpacetimeGravity
open QuantumFrontierFoundations
open CFP9AnalyticFrontiers
open TypeIIIQNEC
open UmegakiDPI

/-! ## Section 1: Inhabited Root Configuration & Joint `ApproxHSMIEffectiveQNECLaw` -/

set_option genSizeOfSpec false in
/-- Joint root configuration uniting sheared & Bogoliubov `L2Real` parameters `δ ∈ (0, π)`,
finite entropy capacity `(hbar, η_S, c)`, two-sided window scales `(cUV, cIR, Lcurv, Δx)`, KR regime
`(c_act, β > β_c)`, Powers `R_λ` parameters `(lamP, h0P, h1P, k, φk, hφk)`, CLPW `(G, cShift)`,
window tolerance `τ`, perturbative curved null cut `cut`, and finite-capacity coarse-graining window `win`. -/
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
  hφk : IsPosDef φk.mat
  G : ℝ
  hG : 0 < G
  cShift : ℝ
  τ : ℝ
  cut : PerturbativeNullCut
  win : FiniteCapacityWindow

set_option genSizeOfSpec false in
/-- Joint structural law satisfied by every admissible `ApproxHSMIEffectiveQNECConfig`, uniting
sheared and Bogoliubov-derived `ApproxHSMI` on `L2Real`, finite-capacity Planck scale, two-sided
window lower bound `ε_min ≤ totalWindowDefect`, Rule-4 `MotherLawProperties`, Powers `R_λ`
Connes-cocycle cutoff independence and finite-cylinder UV stability, perturbative curved QFC error
budget, and CLPW crossed-product dynamics. -/
structure ApproxHSMIEffectiveQNECLaw (cfg : ApproxHSMIEffectiveQNECConfig) : Prop where
  shearedApproxHSMI :
    (shearedL2ApproxHSMI cfg.δ).ε_IR = 4 * |cfg.δ| ∧
    ¬ (∀ t lam : ℝ,
      (shearedL2ApproxHSMI cfg.δ).U t * (shearedL2ApproxHSMI cfg.δ).V lam *
        (shearedL2ApproxHSMI cfg.δ).U (-t) =
        (shearedL2ApproxHSMI cfg.δ).V (Real.exp (-2 * Real.pi * t) * lam))
  bogoliubovApproxHSMI :
    let ahsm := bogoliubovL2ApproxHSMI Real.sin 1 zero_le_one (fun x => Real.abs_sin_le_one x) cfg.δ
    ahsm.ε_IR = 4 * |cfg.δ| * 1 ∧
    ¬ (∀ t lam : ℝ,
      ahsm.U t * ahsm.V lam * ahsm.U (-t) = ahsm.V (Real.exp (-2 * Real.pi * t) * lam))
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
  cocycleCutoffIndep : ∀ {n : ℕ} (hkn : cfg.k ≤ n) (s : ℝ),
    matrixConnesCocycle (localPerturb_isPosDef cfg.h0P hkn cfg.hφk)
      (powersCylinderState_isPosDef cfg.h0P n) s =
      embedCylinderMat hkn
        (matrixConnesCocycle cfg.hφk (powersCylinderState_isPosDef cfg.h0P cfg.k) s)
  perturbativeEnv :
    |cutSGenDD cfg.cut + cutSRelDD cfg.cut| ≤ cutErrorBudget cfg.cut ∧
    cutSGenDD cfg.cut ≤ -cutSRelDD cfg.cut + cutErrorBudget cfg.cut
  capacityWindowProps :
    0 < windowG cfg.win ∧ 4 * cfg.win.hbar * cfg.win.η_S * windowG cfg.win = 1 ∧
    0 < planckArea cfg.win ∧ 0 < coarseRatio cfg.win ∧ coarseRatio cfg.win < 1
  clpwLaw : CrossedProductDynamicsLaw canonicalCrossedProductData cfg.cShift

theorem approxHSMIEffectiveQNECLaw_holds (cfg : ApproxHSMIEffectiveQNECConfig) :
    ApproxHSMIEffectiveQNECLaw cfg where
  shearedApproxHSMI := shearedL2ApproxHSMI_breaks_exact_hsmi cfg.hδ0 cfg.hδpi
  bogoliubovApproxHSMI := by
    have hExpPos : 0 < Real.exp (-2 * Real.pi) := Real.exp_pos _
    have hExpLt1 : Real.exp (-2 * Real.pi) < 1 := by
      rw [Real.exp_lt_one_iff]
      nlinarith [Real.pi_pos]
    have hPi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
    have hSinLt : Real.sin (Real.exp (-2 * Real.pi)) < Real.sin 1 :=
      Real.strictMonoOn_sin
        ⟨by linarith [Real.pi_pos], hExpLt1.le.trans hPi2⟩
        ⟨by linarith [Real.pi_pos], hPi2⟩ hExpLt1
    have hSinExpPos : 0 < Real.sin (Real.exp (-2 * Real.pi)) :=
      Real.sin_pos_of_pos_of_lt_pi hExpPos (hExpLt1.trans (by linarith [Real.two_le_pi]))
    have hSin1Le : Real.sin 1 ≤ 1 := Real.sin_le_one 1
    have hDiffPos : 0 < Real.sin 1 - Real.sin (Real.exp (-2 * Real.pi)) := sub_pos.mpr hSinLt
    have hDiffLt1 : Real.sin 1 - Real.sin (Real.exp (-2 * Real.pi)) < 1 := by linarith
    have hArgPos : 0 < cfg.δ * (Real.sin 1 - Real.sin (Real.exp (-2 * Real.pi))) :=
      mul_pos cfg.hδ0 hDiffPos
    have hArgLtPi : cfg.δ * (Real.sin 1 - Real.sin (Real.exp (-2 * Real.pi))) < Real.pi := by
      calc
        cfg.δ * (Real.sin 1 - Real.sin (Real.exp (-2 * Real.pi)))
            < cfg.δ * 1 := mul_lt_mul_of_pos_left hDiffLt1 cfg.hδ0
        _ = cfg.δ := mul_one _
        _ < Real.pi := cfg.hδpi
    have hSinNe : Real.sin (cfg.δ * (Real.sin 1 - Real.sin (Real.exp (-2 * Real.pi)))) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hArgPos hArgLtPi).ne'
    exact bogoliubov_derives_l2_approx_hsmi Real.sin 1 zero_le_one
      (fun x => Real.abs_sin_le_one x) cfg.δ Real.sin_zero hSinNe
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
  cocycleCutoffIndep hkn s :=
    (powersConnesCocycle_cutoff_independent cfg.h0P cfg.k cfg.φk cfg.hφk s).1 hkn
  perturbativeEnv := perturbative_curved_cut_realizes_approx_hsmi cfg.cut
  capacityWindowProps :=
    let hCap := finite_capacity_fixes_planck_area_and_newton_G cfg.win
    ⟨hCap.1.1, hCap.1.2, hCap.2.1.2, hCap.2.2.1, hCap.2.2.2⟩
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
  hφk := powersCylinderState_isPosDef (by norm_num) 1
  G := 1
  hG := one_pos
  cShift := 0
  τ := 1
  cut :=
    { A := 1
      G := 1
      θ := 0
      σSq := 0
      Rkk := 0
      R_tidal := 0
      T_kk := 0
      sOut'' := 0
      K_exp'' := 0
      hsmiDefect := 0
      hA := one_pos
      hG := one_pos
      hσ := le_rfl
      hRtidal := le_rfl
      hDefect := le_rfl
      hEin := by ring
      hModDefect := by simp }
  win :=
    { hbar := 1
      η_S := 1
      a := 1 / 4
      Δx := 1
      hhbar := one_pos
      hη := one_pos
      ha := by norm_num
      hScale := by norm_num }

theorem approxHSMIEffectiveQNECLaw_inhabited :
    ApproxHSMIEffectiveQNECLaw approxHSMIEffectiveQNECConfigWitness :=
  approxHSMIEffectiveQNECLaw_holds approxHSMIEffectiveQNECConfigWitness

/-- **Joint Wall 1 Bypass + Wall 2 Approach QFC Bound (`joint_wall1_bypass_wall2_approach_qfc`):**
When a curved cut `c` is probed inside a finite-capacity coarse-graining window `w` whose matter
QNEC profile `f` satisfies `cutSRelDD c = f'' lam` and Lipschitz `f''` regularity `L₃ ≥ 0` on
`[lam - w.a, lam + w.a]`:
1. Generalized focusing is controlled directly against the observable discrete difference
   `discreteSecondDiff f lam w.a` plus combined budget `cutErrorBudget c + L₃ * w.a`.
2. Whenever `cutErrorBudget c + L₃ * w.a ≤ discreteSecondDiff f lam w.a`, curved discrete QFC
   focusing (`cutSGenDD c ≤ 0`) holds strictly without ever taking continuum `a = 0`. -/
theorem joint_wall1_bypass_wall2_approach_qfc
    (c : PerturbativeNullCut) (w : FiniteCapacityWindow)
    {f f' f'' : ℝ → ℝ} {lam L₃ : ℝ} (hL : 0 ≤ L₃)
    (hRelMatch : cutSRelDD c = f'' lam)
    (hf1 : ∀ x ∈ Set.Icc (lam - w.a) (lam + w.a), HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Set.Icc (lam - w.a) (lam + w.a), HasDerivAt f' (f'' x) x)
    (hLip : ∀ x ∈ Set.Icc (lam - w.a) (lam + w.a), |f'' x - f'' lam| ≤ L₃ * |x - lam|) :
    cutSGenDD c ≤ -discreteSecondDiff f lam w.a + (cutErrorBudget c + L₃ * w.a) ∧
    (cutErrorBudget c + L₃ * w.a ≤ discreteSecondDiff f lam w.a → cutSGenDD c ≤ 0) := by
  have hCurv := (perturbative_curved_cut_realizes_approx_hsmi c).2
  have hDisc := (discrete_second_diff_qnec_error_bound w.ha hL hf1 hf2 hLip).1
  have hAbsDisc := abs_le.mp hDisc
  have hUpper : cutSGenDD c ≤ -discreteSecondDiff f lam w.a + (cutErrorBudget c + L₃ * w.a) := by
    linarith [hAbsDisc.2]
  have hFocus : cutErrorBudget c + L₃ * w.a ≤ discreteSecondDiff f lam w.a → cutSGenDD c ≤ 0 :=
    fun hDom => by linarith
  exact ⟨hUpper, hFocus⟩

/-! ## Section 2: Open-Frontier Non-Overclaim (`ParamIndep`) -/

section OpenFrontierWalls

set_option genSizeOfSpec false in
/-- Parameter specification for `a = 0` 4D continuum interacting quantum field theory existence. -/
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
