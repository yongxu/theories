import Wall2QuantumGravityNoGo.ShearHSMINoGo
import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import TypeIIIQNEC.HalfSidedModularInclusion
import GravityAttractionBridge.RaychaudhuriToEinstein
import QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets
import Becoming.Kernel.Modal
import Mathlib.Tactic

/-!
# Pillar 1 — Approaching Wall 2: Explicit Curvature/Shear-Coupled Perturbative QFC & Approximate HSMI

Deepens `Wall2QuantumGravityNoGo.ApproxHSMIData` by deriving explicit Raychaudhuri + modular-defect
error bounds along general curved dynamical null cuts `(A, θ, σ², R_tidal, hsmiDefect)`:

1. `curvedErrorBudget`: Explicit nonnegative curvature/shear/modular error envelope
   `(|θ² / 2 - σ²| * A) / (4 * G) + R_tidal * A + hsmiDefect`.
2. `perturbative_curved_cut_realizes_approx_hsmi`: Shows every `PerturbativeNullCut` canonically
   instantiates `Wall2QuantumGravityNoGo.ApproxHSMIData`, proving
   `|cutSGenDD + cutSRelDD| ≤ curvedErrorBudget` and `cutSGenDD ≤ -cutSRelDD + curvedErrorBudget`.
3. `sub_expansion_shear_assists_focusing` & `small_curvature_neighborhood_preserves_qfc`: Proves
   that inside small curvature/expansion neighborhoods where QNEC dominates the error budget
   (`curvedErrorBudget ≤ cutSRelDD`), QFC (`cutSGenDD ≤ 0`) strictly survives—and in the
   shear-dominated regime (`θ² / 2 ≤ σ²`), shear actively helps focusing even for large `σ²`.
4. `perturbative_approx_hsmi_operator_bound`: Operator-norm stability on `L2Real →L[ℂ] L2Real`
   for approximate affine Borchers–Wiesbrock scaling `‖U(t) V(λ) U(-t) - V(e^{-2π t} λ)‖ ≤ ε_op`,
   recovering exact HSMI when `ε_op = 0`.
5. `flat_stationary_limit_recovers_exact_clpw_qfc`: Zero curvature/shear/expansion (`θ = σ² = R_tidal = hsmiDefect = 0`)
   recovers `cutSGenDD = -cutSRelDD` and exact CLPW `Type III → Type II` invariance (`ParamIndep`).
6. `strong_expansion_tidal_defect_breaks_perturbative_qfc`: Sharp countermodel demonstrating
   exact tightness outside the perturbative regime (`cutSGenDD > 0` at QNEC saturation when
   expansion or modular curvature defect overcomes shear).
-/

namespace ApproxHSMIAndFiniteCapacityQNEC

open Wall2QuantumGravityNoGo
open TypeIIIQNEC
open QuantumFrontierFoundations
open Becoming.Kernel.Modal

noncomputable section

/-- Explicit nonnegative curvature, expansion-shear mismatch, and modular-defect error budget
controlling how far `S_gen''` can deviate above `-S_rel''` away from stationary flat horizons. -/
def curvedErrorBudget (A G θ σSq R_tidal hsmiDefect : ℝ) : ℝ :=
  (|θ ^ 2 / 2 - σSq| * A) / (4 * G) + R_tidal * A + hsmiDefect

theorem curvedErrorBudget_nonneg {A G θ σSq R_tidal hsmiDefect : ℝ}
    (hA : 0 < A) (hG : 0 < G) (hR : 0 ≤ R_tidal) (hD : 0 ≤ hsmiDefect) :
    0 ≤ curvedErrorBudget A G θ σSq R_tidal hsmiDefect := by
  unfold curvedErrorBudget
  have h1 : 0 ≤ (|θ ^ 2 / 2 - σSq| * A) / (4 * G) := by positivity
  have h2 : 0 ≤ R_tidal * A := mul_nonneg hR hA.le
  linarith

set_option genSizeOfSpec false in
/-- Perturbative curved null cut pairing Raychaudhuri kinematics `(A, θ, σ², Rkk = 8π G T_kk)`,
matter entanglement second derivative `sOut''`, and approximate Bisognano–Wiesbrock modular
second derivative `K_exp''` within bounded tidal/HSMI defect `R_tidal * A + hsmiDefect`. -/
structure PerturbativeNullCut where
  A : ℝ
  G : ℝ
  θ : ℝ
  σSq : ℝ
  Rkk : ℝ
  R_tidal : ℝ
  T_kk : ℝ
  sOut'' : ℝ
  K_exp'' : ℝ
  hsmiDefect : ℝ
  hA : 0 < A
  hG : 0 < G
  hσ : 0 ≤ σSq
  hRtidal : 0 ≤ R_tidal
  hDefect : 0 ≤ hsmiDefect
  hEin : Rkk = 8 * Real.pi * G * T_kk
  hModDefect : |K_exp'' - 2 * Real.pi * A * T_kk| ≤ R_tidal * A + hsmiDefect

/-- Second derivative of Bekenstein–Hawking area entropy `(A / (4G))''` along a general null cut
with expansion `θ`, shear `σSq`, and null Ricci `Rkk`:
from `A' = θ A` and `θ' = -θ²/2 - σSq - Rkk`,
`(A / (4G))'' = (θ²/2 - σSq) * A / (4G) - A * Rkk / (4G)`. -/
def cutAreaDD (c : PerturbativeNullCut) : ℝ :=
  ((c.θ ^ 2 / 2 - c.σSq) * c.A - c.A * c.Rkk) / (4 * c.G)

def cutSGenDD (c : PerturbativeNullCut) : ℝ :=
  cutAreaDD c + c.sOut''

def cutSRelDD (c : PerturbativeNullCut) : ℝ :=
  c.K_exp'' - c.sOut''

def cutErrorBudget (c : PerturbativeNullCut) : ℝ :=
  curvedErrorBudget c.A c.G c.θ c.σSq c.R_tidal c.hsmiDefect

theorem cutAreaDD_eq_einstein_split (c : PerturbativeNullCut) :
    cutAreaDD c = ((c.θ ^ 2 / 2 - c.σSq) * c.A) / (4 * c.G) - 2 * Real.pi * c.A * c.T_kk := by
  unfold cutAreaDD
  rw [c.hEin]
  field_simp [c.hG.ne']
  ring

theorem cutSGenDD_add_cutSRelDD (c : PerturbativeNullCut) :
    cutSGenDD c + cutSRelDD c =
      ((c.θ ^ 2 / 2 - c.σSq) * c.A) / (4 * c.G) + (c.K_exp'' - 2 * Real.pi * c.A * c.T_kk) := by
  unfold cutSGenDD cutSRelDD
  rw [cutAreaDD_eq_einstein_split]
  ring

/-- Canonical `Wall2QuantumGravityNoGo.ApproxHSMIData` realization of a `PerturbativeNullCut`. -/
def toApproxHSMIData (c : PerturbativeNullCut) : ApproxHSMIData where
  S_gen_dd := cutSGenDD c
  S_rel_dd := cutSRelDD c
  ε_curv := cutErrorBudget c
  hε_nn := curvedErrorBudget_nonneg c.hA c.hG c.hRtidal c.hDefect
  hEnv := by
    rw [cutSGenDD_add_cutSRelDD]
    have hTri := abs_add_le (((c.θ ^ 2 / 2 - c.σSq) * c.A) / (4 * c.G))
      (c.K_exp'' - 2 * Real.pi * c.A * c.T_kk)
    have hKin : |((c.θ ^ 2 / 2 - c.σSq) * c.A) / (4 * c.G)| =
        (|c.θ ^ 2 / 2 - c.σSq| * c.A) / (4 * c.G) := by
      have hDenPos : (0 : ℝ) < 4 * c.G := mul_pos (by norm_num) c.hG
      rw [abs_div, abs_of_pos hDenPos, abs_mul, abs_of_pos c.hA]
    unfold cutErrorBudget curvedErrorBudget
    linarith [c.hModDefect]

/-- **Perturbative Curved QFC Realization (`perturbative_curved_cut_realizes_approx_hsmi`):**
Every `PerturbativeNullCut` satisfies `|cutSGenDD c + cutSRelDD c| ≤ cutErrorBudget c` and
inherits the `Wall2QuantumGravityNoGo.approx_hsmi_shear_error_envelope` focusing bound. -/
theorem perturbative_curved_cut_realizes_approx_hsmi (c : PerturbativeNullCut) :
    |cutSGenDD c + cutSRelDD c| ≤ cutErrorBudget c ∧
    cutSGenDD c ≤ -cutSRelDD c + cutErrorBudget c := by
  have hEnv := approx_hsmi_shear_error_envelope (toApproxHSMIData c)
  exact ⟨(toApproxHSMIData c).hEnv, hEnv.1⟩

/-- **Sub-Expansion Shear Assists Focusing (`sub_expansion_shear_assists_focusing`):**
Whenever shear dominates half-expansion (`c.θ ^ 2 / 2 ≤ c.σSq`), the kinematic Raychaudhuri term
is nonpositive, so `cutSGenDD c ≤ 0` survives whenever Araki QNEC dominates only the
tidal/modular defect `c.R_tidal * c.A + c.hsmiDefect ≤ cutSRelDD c`, even for arbitrarily large shear. -/
theorem sub_expansion_shear_assists_focusing (c : PerturbativeNullCut)
    (hShearDom : c.θ ^ 2 / 2 ≤ c.σSq)
    (hDom : c.R_tidal * c.A + c.hsmiDefect ≤ cutSRelDD c) :
    ((c.θ ^ 2 / 2 - c.σSq) * c.A) / (4 * c.G) ≤ 0 ∧ cutSGenDD c ≤ 0 := by
  have hKin : ((c.θ ^ 2 / 2 - c.σSq) * c.A) / (4 * c.G) ≤ 0 := by
    have hDiff : c.θ ^ 2 / 2 - c.σSq ≤ 0 := sub_nonpos.mpr hShearDom
    have hNum : (c.θ ^ 2 / 2 - c.σSq) * c.A ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hDiff c.hA.le
    have hDen : (0 : ℝ) < 4 * c.G := mul_pos (by norm_num) c.hG
    exact div_nonpos_of_nonpos_of_nonneg hNum hDen.le
  have hModLe := (abs_le.mp c.hModDefect).2
  have hSum := cutSGenDD_add_cutSRelDD c
  exact ⟨hKin, by linarith⟩

/-- **Small-Curvature Perturbative QFC (`small_curvature_neighborhood_preserves_qfc`):**
In any small-curvature/small-expansion neighborhood where Araki QNEC dominates the full
explicit error budget (`cutErrorBudget c ≤ cutSRelDD c`), quantum focusing (`cutSGenDD c ≤ 0`)
holds rigorously. -/
theorem small_curvature_neighborhood_preserves_qfc (c : PerturbativeNullCut)
    (hDom : cutErrorBudget c ≤ cutSRelDD c) :
    cutSGenDD c ≤ 0 :=
  (approx_hsmi_shear_error_envelope (toApproxHSMIData c)).2.1 hDom

/-- **Operator-Norm Approximate HSMI Bound (`perturbative_approx_hsmi_operator_bound`):**
For any boost/translation operator families `U, V` obeying approximate Borchers–Wiesbrock scaling
`‖U t * V lam * U (-t) - V (Real.exp (-2 * Real.pi * t) * lam)‖ ≤ ε_op`:
1. Any perturbation `W` within `‖W - V (Real.exp (-2 * Real.pi * t) * lam)‖ ≤ η` stays within
   `ε_op + η` of `U t * V lam * U (-t)`.
2. At `ε_op = 0`, exact Borchers–Wiesbrock commutation is recovered; concretely realized by
   `(affineBoostOp, affineTransOp)` on `L2Real` with `ε_op = 0`. -/
theorem perturbative_approx_hsmi_operator_bound
    (U V : ℝ → (L2Real →L[ℂ] L2Real)) (ε_op η : ℝ)
    (hApprox : ∀ t lam : ℝ,
      ‖U t * V lam * U (-t) - V (Real.exp (-2 * Real.pi * t) * lam)‖ ≤ ε_op)
    (W : L2Real →L[ℂ] L2Real) (t lam : ℝ)
    (hW : ‖V (Real.exp (-2 * Real.pi * t) * lam) - W‖ ≤ η) :
    ‖U t * V lam * U (-t) - W‖ ≤ ε_op + η ∧
    (ε_op = 0 → U t * V lam * U (-t) = V (Real.exp (-2 * Real.pi * t) * lam)) ∧
    ‖affineBoostOp t * affineTransOp lam * affineBoostOp (-t) -
      affineTransOp (Real.exp (-2 * Real.pi * t) * lam)‖ = 0 := by
  have hTri : ‖U t * V lam * U (-t) - W‖ ≤
      ‖U t * V lam * U (-t) - V (Real.exp (-2 * Real.pi * t) * lam)‖ +
        ‖V (Real.exp (-2 * Real.pi * t) * lam) - W‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hBound : ‖U t * V lam * U (-t) - W‖ ≤ ε_op + η :=
    le_trans hTri (add_le_add (hApprox t lam) hW)
  have hExact : ε_op = 0 → U t * V lam * U (-t) = V (Real.exp (-2 * Real.pi * t) * lam) := by
    intro hZ
    have hLe : ‖U t * V lam * U (-t) - V (Real.exp (-2 * Real.pi * t) * lam)‖ ≤ 0 :=
      hZ ▸ hApprox t lam
    have hNormZero : ‖U t * V lam * U (-t) - V (Real.exp (-2 * Real.pi * t) * lam)‖ = 0 :=
      le_antisymm hLe (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hNormZero)
  have hAff : ‖affineBoostOp t * affineTransOp lam * affineBoostOp (-t) -
      affineTransOp (Real.exp (-2 * Real.pi * t) * lam)‖ = 0 := by
    rw [affine_borchers_wiesbrock, sub_self, norm_zero]
  exact ⟨hBound, hExact, hAff⟩

/-- **Exact Flat/Stationary CLPW Recovery Limit (`flat_stationary_limit_recovers_exact_clpw_qfc`):**
Setting `θ = 0`, `σSq = 0`, `R_tidal = 0`, and `hsmiDefect = 0` collapses `cutErrorBudget c = 0`,
recovers `cutSGenDD c = -cutSRelDD c` (`0 ≤ cutSRelDD c ↔ cutSGenDD c ≤ 0`), and inherits
CLPW crossed-product `ParamIndep` renormalization invariance. -/
theorem flat_stationary_limit_recovers_exact_clpw_qfc (c : PerturbativeNullCut)
    (hθ : c.θ = 0) (hσ : c.σSq = 0) (hRt : c.R_tidal = 0) (hDef : c.hsmiDefect = 0) :
    (cutErrorBudget c = 0 ∧ cutSGenDD c = -cutSRelDD c) ∧
    (0 ≤ cutSRelDD c ↔ cutSGenDD c ≤ 0) ∧
    ParamIndep CrossedProductDynamicsLaw := by
  have hBud : cutErrorBudget c = 0 := by
    unfold cutErrorBudget curvedErrorBudget
    simp [hθ, hσ, hRt, hDef]
  have hEnv := (approx_hsmi_shear_error_envelope (toApproxHSMIData c)).2.2 hBud
  exact ⟨⟨hBud, hEnv.1⟩, hEnv.2, crossed_product_law_paramIndep⟩

/-- **Sharp Countermodel Outside Perturbative Neighborhood (`strong_expansion_tidal_defect_breaks_perturbative_qfc`):**
Even at QNEC saturation (`cutSRelDD c = 0`) with zero shear (`c.σSq = 0`), a strongly expanding
cut (`c.θ ≠ 0` with `c.K_exp'' = 2 * π * A * T_kk`) gives strictly positive `cutSGenDD c > 0`,
proving that QFC violation genuinely occurs once curvature/expansion escapes the error budget. -/
theorem strong_expansion_tidal_defect_breaks_perturbative_qfc
    (A G θ T_kk sOut'' : ℝ) (hA : 0 < A) (hG : 0 < G) (hθ : θ ≠ 0)
    (hSat : sOut'' = 2 * Real.pi * A * T_kk) :
    let c : PerturbativeNullCut :=
      { A := A
        G := G
        θ := θ
        σSq := 0
        Rkk := 8 * Real.pi * G * T_kk
        R_tidal := 0
        T_kk := T_kk
        sOut'' := sOut''
        K_exp'' := 2 * Real.pi * A * T_kk
        hsmiDefect := 0
        hA := hA
        hG := hG
        hσ := le_rfl
        hRtidal := le_rfl
        hDefect := le_rfl
        hEin := rfl
        hModDefect := by simp }
    cutSRelDD c = 0 ∧ 0 < cutSGenDD c := by
  dsimp only
  have hSRel : (2 * Real.pi * A * T_kk - sOut'') = 0 := by rw [hSat]; ring
  have hArea : ((θ ^ 2 / 2 - 0) * A - A * (8 * Real.pi * G * T_kk)) / (4 * G) + sOut'' =
      (θ ^ 2 / 2 * A) / (4 * G) := by
    rw [hSat]
    field_simp [hG.ne']
    ring
  have hThSq : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ
  have hPos : 0 < (θ ^ 2 / 2 * A) / (4 * G) := by positivity
  refine ⟨hSRel, ?_⟩
  unfold cutSGenDD cutAreaDD
  simpa only [hArea] using hPos

end

end ApproxHSMIAndFiniteCapacityQNEC
