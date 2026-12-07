import ApproxHSMIAndFiniteCapacityQNEC.PerturbativeCurvedQFC
import ApproxHSMIAndFiniteCapacityQNEC.FiniteCapacityCoarseGraining
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import OperationalSpace.Base
import Mathlib.Tactic

/-!
# ApproxHSMIAndFiniteCapacityQNEC — Approaching Wall 2 & Bypassing Wall 1 (`CFP15`)

Unites the two constructive research cuts opened past `Wall2QuantumGravityNoGo` (`CFP14`):

1. **`ApproxHSMIAndFiniteCapacityQNEC.PerturbativeCurvedQFC` (Approaching Wall 2):**
   Deepens `ApproxHSMIData` with explicit Raychaudhuri + tidal + modular-defect bounds
   `curvedErrorBudget A G θ σSq R_tidal hsmiDefect = (|θ² / 2 - σSq| * A) / (4 * G) + R_tidal * A + hsmiDefect`,
   proves perturbative curved QFC (`cutSGenDD c ≤ 0` when `cutErrorBudget c ≤ cutSRelDD c` or when
   sub-expansion shear assists focusing), proves operator-norm stability around `affineBoostOp`/`affineTransOp`,
   recovers flat CLPW `ParamIndep` at zero curvature/shear/expansion, and exhibits the sharp
   out-of-neighborhood countermodel `strong_expansion_tidal_defect_breaks_perturbative_qfc`.
2. **`ApproxHSMIAndFiniteCapacityQNEC.FiniteCapacityCoarseGraining` (Bypassing Wall 1):**
   Works natively inside finite-information-capacity coarse-graining windows (`0 < η_S < ∞`,
   cutoff `0 < a < Δx`, `G = 1 / (4 * hbar * η_S)`), derives two-sided Mathlib `HasDerivAt`
   second-difference bounds `|discreteSecondDiff f a lam - f'' lam| ≤ L₃ * a`, joins finite-cutoff
   Powers `R_λ` Connes cocycles and UV-finite Araki relative entropy without assuming `a = 0`
   continuum QFT existence, and exhibits `sub_planck_aliasing_breaks_discrete_qnec`.
3. **Root Synthesis & Honest `ParamIndep` Frontiers (`ApproxHSMIAndFiniteCapacityQNEC`):**
   Combines both pillars into `joint_wall1_bypass_wall2_approach_qfc` (`curvedErrorBudget + L₃ * a`)
   and locks down Wall 1, Strong Wall 2, Boundary 1 (`验 ⊭`), and Boundary 2 (`独 ⊭`).

**Explicit Scope, Limitations & Non-Overclaim Boundaries (`Not proved`):**
- **Not proved — 4D continuum interacting QFT (`a = 0`) existence (Wall 1):** Coarse-grained
  `O(a)` bounds inside finite-capacity windows (`0 < η_S < ∞`, `a > 0`) never prove or entail the
  existence of continuum `4D` interacting Wightman/Haag–Kastler QFTs
  (`approx_hsmi_finite_capacity_cannot_entail_4d_continuum_qft`).
- **Not proved — Strong non-perturbative quantum gravity (Strong Wall 2):** Perturbative curved QFC
  never proves general QFC in arbitrary non-perturbative/horizon-free strong-curvature regimes
  beyond `curvedErrorBudget` (`approx_hsmi_finite_capacity_cannot_entail_nonperturbative_strong_qg`).
- **Not proved — Finite-window global certification (`验 ⊭`):** Finite-window error checks
  on `[0, N]` never certify global approximate QFC (`finite_window_error_check_cannot_certify_global_approx_qfc`).
- **Is–Ought Boundary (`独 ⊭`):** Descriptive perturbative/coarse-grained bounds never entail
  `Becoming.Unrestricted` or any normative stance (`approx_hsmi_finite_capacity_evaluative_non_entails`,
  `approx_hsmi_finite_capacity_cannot_entail_target`).
-/

namespace ApproxHSMIAndFiniteCapacityQNEC

open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace
open GravityAttractionBridge
open QuantumFrontierFoundations
open TypeIIIQNEC
open CFP9AnalyticFrontiers
open QuantumOperatorLayer
open Wall2QuantumGravityNoGo

noncomputable section

/-! ## Section 1: Inhabited Root Configuration & Joint Law -/

set_option genSizeOfSpec false in
/-- Joint configuration pairing a perturbative curved cut `cut`, finite-capacity coarse-graining
window `win`, and Powers `R_λ` local perturbation data `(lamPowers, k, φk, cShift)`. -/
structure ApproxHSMIFiniteCapacityConfig where
  cut : PerturbativeNullCut
  win : FiniteCapacityWindow
  lamPowers : ℝ
  h0 : 0 < lamPowers
  h1 : lamPowers < 1
  k : ℕ
  φk : DensityState (QubitConfig k)
  hφ : IsPosDef φk.mat
  cShift : ℝ

set_option genSizeOfSpec false in
/-- Joint structural law uniting perturbative curved QFC, finite-capacity Planck grounding,
Powers cocycle UV cutoff invariance, and CLPW `ParamIndep` shift invariance. -/
structure ApproxHSMIFiniteCapacityLaw (cfg : ApproxHSMIFiniteCapacityConfig) : Prop where
  perturbativeEnv :
    |cutSGenDD cfg.cut + cutSRelDD cfg.cut| ≤ cutErrorBudget cfg.cut ∧
    cutSGenDD cfg.cut ≤ -cutSRelDD cfg.cut + cutErrorBudget cfg.cut
  capacityFixesG :
    0 < windowG cfg.win ∧ 4 * cfg.win.hbar * cfg.win.η_S * windowG cfg.win = 1
  planckAndRatio :
    0 < planckArea cfg.win ∧ 0 < coarseRatio cfg.win ∧ coarseRatio cfg.win < 1
  cocycleCutoffIndep : ∀ {n : ℕ} (hkn : cfg.k ≤ n) (s : ℝ),
    matrixConnesCocycle (localPerturb_isPosDef cfg.h0 hkn cfg.hφ)
      (powersCylinderState_isPosDef cfg.h0 n) s =
      embedCylinderMat hkn
        (matrixConnesCocycle cfg.hφ (powersCylinderState_isPosDef cfg.h0 cfg.k) s)
  clpwParamIndep : ParamIndep CrossedProductDynamicsLaw

theorem approxHSMIFiniteCapacityLaw_holds (cfg : ApproxHSMIFiniteCapacityConfig) :
    ApproxHSMIFiniteCapacityLaw cfg where
  perturbativeEnv := perturbative_curved_cut_realizes_approx_hsmi cfg.cut
  capacityFixesG := (finite_capacity_fixes_planck_area_and_newton_G cfg.win).1
  planckAndRatio :=
    ⟨(finite_capacity_fixes_planck_area_and_newton_G cfg.win).2.1.2,
     (finite_capacity_fixes_planck_area_and_newton_G cfg.win).2.2⟩
  cocycleCutoffIndep hkn s :=
    (powersConnesCocycle_cutoff_independent cfg.h0 cfg.k cfg.φk cfg.hφ s).1 hkn
  clpwParamIndep := crossed_product_law_paramIndep

/-- Concrete inhabited witness configuration (`cut`, `win`, Powers `λ = 1/2`, `k = 1`). -/
def approxHSMIFiniteCapacityConfigWitness : ApproxHSMIFiniteCapacityConfig where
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
  lamPowers := 1 / 2
  h0 := by norm_num
  h1 := by norm_num
  k := 1
  φk := powersCylinderState (1 / 2) (by norm_num) 1
  hφ := powersCylinderState_isPosDef (by norm_num) 1
  cShift := 0

theorem approxHSMIFiniteCapacityLaw_inhabited :
    ApproxHSMIFiniteCapacityLaw approxHSMIFiniteCapacityConfigWitness :=
  approxHSMIFiniteCapacityLaw_holds approxHSMIFiniteCapacityConfigWitness

/-- **Joint Wall 1 Bypass + Wall 2 Approach QFC Bound (`joint_wall1_bypass_wall2_approach_qfc`):**
When a curved cut `c` is probed inside a finite-capacity coarse-graining window `w` whose matter
QNEC profile `f` satisfies `cutSRelDD c = f'' lam` and Lipschitz `f''` regularity `L₃ ≥ 0` on
`[lam - w.a, lam + w.a]`:
1. Generalized focusing is controlled directly against the observable discrete difference
   `discreteSecondDiff f w.a lam` plus combined budget `cutErrorBudget c + L₃ * w.a`.
2. Whenever `cutErrorBudget c + L₃ * w.a ≤ discreteSecondDiff f w.a lam`, curved discrete QFC
   focusing (`cutSGenDD c ≤ 0`) holds strictly without ever taking continuum `a = 0`. -/
theorem joint_wall1_bypass_wall2_approach_qfc
    (c : PerturbativeNullCut) (w : FiniteCapacityWindow)
    {f f' f'' : ℝ → ℝ} {lam L₃ : ℝ} (hL : 0 ≤ L₃)
    (hRelMatch : cutSRelDD c = f'' lam)
    (hf1 : ∀ x ∈ Set.Icc (lam - w.a) (lam + w.a), HasDerivAt f (f' x) x)
    (hf2 : ∀ x ∈ Set.Icc (lam - w.a) (lam + w.a), HasDerivAt f' (f'' x) x)
    (hLip : ∀ x ∈ Set.Icc (lam - w.a) (lam + w.a), |f'' x - f'' lam| ≤ L₃ * |x - lam|) :
    cutSGenDD c ≤ -discreteSecondDiff f w.a lam + (cutErrorBudget c + L₃ * w.a) ∧
    (cutErrorBudget c + L₃ * w.a ≤ discreteSecondDiff f w.a lam → cutSGenDD c ≤ 0) := by
  have hCurv := (perturbative_curved_cut_realizes_approx_hsmi c).2
  have hDisc := (discrete_second_diff_qnec_error_bound w.ha hL hf1 hf2 hLip).1
  have hAbsDisc := abs_le.mp hDisc
  have hUpper : cutSGenDD c ≤ -discreteSecondDiff f w.a lam + (cutErrorBudget c + L₃ * w.a) := by
    linarith [hAbsDisc.2]
  have hFocus : cutErrorBudget c + L₃ * w.a ≤ discreteSecondDiff f w.a lam → cutSGenDD c ≤ 0 :=
    fun hDom => by linarith
  exact ⟨hUpper, hFocus⟩

/-! ## Section 2: Open-Frontier Non-Overclaim (`ParamIndep`) -/

section OpenFrontierWalls

set_option genSizeOfSpec false in
/-- Specification for `a = 0` 4D continuum interacting constructive QFT existence (Wall 1). -/
structure FourDContinuumQFTSpec where
  coupling : ℝ
  continuumLimitExists : Prop

def unproved4DContinuumQFT : FourDContinuumQFTSpec where
  coupling := 1
  continuumLimitExists := False

def ApproxLawWith4DContinuum (cfg : ApproxHSMIFiniteCapacityConfig) (_ : FourDContinuumQFTSpec) :
    Prop :=
  ApproxHSMIFiniteCapacityLaw cfg

def FourDContinuumCertified (spec : FourDContinuumQFTSpec) : Prop :=
  spec.continuumLimitExists

/-- **Wall 1 Non-Overclaim (`approx_hsmi_finite_capacity_cannot_entail_4d_continuum_qft`):**
Via `Becoming.Kernel.Modal.ParamIndep`, finite-capacity coarse-grained approximate QNEC bounds
never prove or entail the existence of `a = 0` 4D interacting continuum QFT. -/
theorem approx_hsmi_finite_capacity_cannot_entail_4d_continuum_qft
    (spec : FourDContinuumQFTSpec) :
    ParamIndep ApproxLawWith4DContinuum ∧
    ¬ ∀ cfg s, ApproxLawWith4DContinuum cfg s → FourDContinuumCertified s := by
  have hInd : ParamIndep ApproxLawWith4DContinuum := fun _ _ _ h => h
  have hWit : ApproxLawWith4DContinuum approxHSMIFiniteCapacityConfigWitness spec :=
    approxHSMIFiniteCapacityLaw_inhabited
  have hFail : ¬ FourDContinuumCertified unproved4DContinuumQFT := id
  exact ⟨hInd, hInd.cannot_entail
    (d := approxHSMIFiniteCapacityConfigWitness) (v := spec) (v₀ := unproved4DContinuumQFT)
    hWit hFail⟩

set_option genSizeOfSpec false in
/-- Specification for strong non-perturbative quantum-gravity focusing beyond `curvedErrorBudget`. -/
structure StrongQGNonPerturbativeSpec where
  nonperturbativeScale : ℝ
  strongQGCertified : Prop

def unprovedStrongQG : StrongQGNonPerturbativeSpec where
  nonperturbativeScale := 1
  strongQGCertified := False

def ApproxLawWithStrongQG (cfg : ApproxHSMIFiniteCapacityConfig)
    (_ : StrongQGNonPerturbativeSpec) : Prop :=
  ApproxHSMIFiniteCapacityLaw cfg

def StrongQGCertified (spec : StrongQGNonPerturbativeSpec) : Prop :=
  spec.strongQGCertified

/-- **Strong Wall 2 Non-Overclaim (`approx_hsmi_finite_capacity_cannot_entail_nonperturbative_strong_qg`):**
Via `Becoming.Kernel.Modal.ParamIndep`, perturbative curved QFC inside small curvature/expansion
error budgets never entails general strong non-perturbative quantum-gravity QFC. -/
theorem approx_hsmi_finite_capacity_cannot_entail_nonperturbative_strong_qg
    (spec : StrongQGNonPerturbativeSpec) :
    ParamIndep ApproxLawWithStrongQG ∧
    ¬ ∀ cfg s, ApproxLawWithStrongQG cfg s → StrongQGCertified s := by
  have hInd : ParamIndep ApproxLawWithStrongQG := fun _ _ _ h => h
  have hWit : ApproxLawWithStrongQG approxHSMIFiniteCapacityConfigWitness spec :=
    approxHSMIFiniteCapacityLaw_inhabited
  have hFail : ¬ StrongQGCertified unprovedStrongQG := id
  exact ⟨hInd, hInd.cannot_entail
    (d := approxHSMIFiniteCapacityConfigWitness) (v := spec) (v₀ := unprovedStrongQG) hWit hFail⟩

end OpenFrontierWalls

/-! ## Section 3: Boundary 1 (`验 ⊭`) & Boundary 2 (`独 ⊭`) -/

section EpistemicBoundaries

def boundedErrorForever (seq : ℕ → ℝ) (tol : ℝ) : Prop :=
  ∀ n : ℕ, seq n ≤ tol

def errorPrefixAgree (N : ℕ) (a b : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ≤ N → a n = b n

/-- **Boundary 1 (`验 ⊭` — `finite_window_error_check_cannot_certify_global_approx_qfc`):**
Via `Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier`, any certificate invariant under
finite-horizon residual checks (`n ≤ N`) cannot be both sound and complete for global approximate
QFC residual boundedness (`seq n ≤ tol`). -/
theorem finite_window_error_check_cannot_certify_global_approx_qfc (N : ℕ) (tol : ℝ)
    (cert : (ℕ → ℝ) → Prop) (hClosed : Closed (errorPrefixAgree N) cert) :
    ¬ ((∀ s, boundedErrorForever s tol → cert s) ∧
       (∀ s, cert s → boundedErrorForever s tol)) := by
  let a : ℕ → ℝ := fun _ => tol
  let b : ℕ → ℝ := fun n => if n ≤ N then tol else tol + 1
  have hAgree : errorPrefixAgree N a b := fun n hn => by
    change tol = if n ≤ N then tol else tol + 1
    rw [if_pos hn]
  have hYes : boundedErrorForever a tol := fun _ => le_rfl
  have hNo : ¬ boundedErrorForever b tol := by
    intro hAll
    have hBad := hAll (N + 1)
    change (if N + 1 ≤ N then tol else tol + 1) ≤ tol at hBad
    rw [if_neg (Nat.not_succ_le_self N)] at hBad
    linarith
  exact (agree_refutes_exact_classifier hAgree hYes hNo cert hClosed).2.2

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` over `ApproxHSMIFiniteCapacityConfig`. -/
def approxHSMIBoundaryWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F ApproxHSMIFiniteCapacityConfig where
  Law := ApproxHSMIFiniteCapacityLaw
  d := approxHSMIFiniteCapacityConfigWitness
  holds := approxHSMIFiniteCapacityLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Boundary 2 (`独 ⊭` — `approx_hsmi_finite_capacity_evaluative_non_entails`):**
Via `OperationalSpace.metaethical_firewall_universal`, descriptive perturbative & coarse-grained
bounds never entail `Becoming.Unrestricted`, keeping normative stance (`生生`) outside physical laws. -/
theorem approx_hsmi_finite_capacity_evaluative_non_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := approxHSMIBoundaryWitness p f
    ¬ (∀ cfg' (sig : Pos → Nat → F → Prop), w.Law cfg' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval := by
  have h := OperationalSpace.metaethical_firewall_universal (approxHSMIBoundaryWitness p f)
  exact ⟨h.1, h.2⟩

/-- **Boundary 2 Parameter Independence (`approx_hsmi_finite_capacity_cannot_entail_target`):**
Via `Becoming.Kernel.Modal.ParamIndep`, `ApproxHSMIFiniteCapacityLaw` never entails any evaluative
target falsified at a counter-parameter `v₀ : Eval`. -/
theorem approx_hsmi_finite_capacity_cannot_entail_target {Eval : Type}
    (target : Eval → Prop) (v v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (cfg : ApproxHSMIFiniteCapacityConfig) (_ : Eval) =>
      ApproxHSMIFiniteCapacityLaw cfg) ∧
    ¬ ∀ cfg e, ApproxHSMIFiniteCapacityLaw cfg → target e := by
  let indLaw : ApproxHSMIFiniteCapacityConfig → Eval → Prop :=
    fun cfg _ => ApproxHSMIFiniteCapacityLaw cfg
  have hInd : ParamIndep indLaw := fun _ _ _ h => h
  have hWit : indLaw approxHSMIFiniteCapacityConfigWitness v :=
    approxHSMIFiniteCapacityLaw_inhabited
  exact ⟨hInd, hInd.cannot_entail
    (d := approxHSMIFiniteCapacityConfigWitness) (v := v) (v₀ := v₀) hWit hFail⟩

end EpistemicBoundaries

end

end ApproxHSMIAndFiniteCapacityQNEC
