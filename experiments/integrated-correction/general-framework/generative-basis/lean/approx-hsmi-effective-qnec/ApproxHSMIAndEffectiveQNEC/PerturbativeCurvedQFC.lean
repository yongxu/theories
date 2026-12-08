import ApproxHSMIAndEffectiveQNEC.PerturbativeBogoliubovDerivation
import Wall2QuantumGravityNoGo.ShearHSMINoGo
import TypeIIIQNEC.ArakiQNECAndCLPWBridge
import TypeIIIQNEC.HalfSidedModularInclusion
import GravityAttractionBridge.RaychaudhuriToEinstein
import QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets
import Becoming.Kernel.Modal
import Mathlib.Tactic

/-!
# Perturbative Curved QFC & Bogoliubov-Grounded `PerturbativeNullCut` (`ApproxHSMIAndEffectiveQNEC.PerturbativeCurvedQFC`)

Folded from `CFP16` into `ApproxHSMIAndEffectiveQNEC` (`CFP15`), uniting
`PerturbativeBogoliubovDerivation`, `Wall2QuantumGravityNoGo.ApproxHSMIData`, and Raychaudhuri
null kinematics `(A, θ, σ², R_tidal, hsmiDefect)`:

1. `curvedErrorBudget`: Explicit nonnegative curvature/shear/modular error envelope
   `(|θ² / 2 - σ²| * A) / (4 * G) + R_tidal * A + hsmiDefect`.
2. `perturbative_curved_cut_realizes_approx_hsmi`: Shows every `PerturbativeNullCut` canonically
   instantiates `Wall2QuantumGravityNoGo.ApproxHSMIData`, proving
   `|cutSGenDD + cutSRelDD| ≤ curvedErrorBudget` and `cutSGenDD ≤ -cutSRelDD + curvedErrorBudget`.
3. `bogoliubov_flow_instantiates_perturbative_null_cut`: Derives a concrete `PerturbativeNullCut`
   and `ApproxHSMIData` directly from the `L2Real` unitary Bogoliubov perturbation (`HasDerivAt`
   double commutator) rather than assuming an abstract scalar `hModDefect`/`hEnv`.
4. `sub_expansion_shear_assists_focusing` & `small_curvature_neighborhood_preserves_qfc`: Proves
   that inside small curvature/expansion neighborhoods where QNEC dominates the error budget
   (`curvedErrorBudget ≤ cutSRelDD`), QFC (`cutSGenDD ≤ 0`) strictly survives—and in the
   shear-dominated regime (`θ² / 2 ≤ σ²`), shear actively helps focusing even for large `σ²`.
5. `perturbative_approx_hsmi_operator_bound`, `flat_stationary_limit_recovers_exact_clpw_qfc`, and
   the sharp out-of-neighborhood countermodel `strong_expansion_tidal_defect_breaks_perturbative_qfc`.
-/

namespace ApproxHSMIAndEffectiveQNEC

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
matter entanglement second derivative `sOut''`, and approximate Bisognano–Wichmann modular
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

/-- **Bogoliubov Flow Grounds `PerturbativeNullCut` (`bogoliubov_flow_instantiates_perturbative_null_cut`):**
Peels `C04`: constructs a `PerturbativeNullCut` whose `hsmiDefect` and `hModDefect` bound are
**derived** from the `HasDerivAt` second derivative of the explicit `L2Real` unitary Bogoliubov
perturbation `bogPhaseOp (fun x => u * (δ * φ x))` rather than assumed as an abstract scalar. -/
theorem bogoliubov_flow_instantiates_perturbative_null_cut
    (A G θ σSq T_kk sOut'' : ℝ) (hA : 0 < A) (hG : 0 < G) (hσ : 0 ≤ σSq)
    (φ : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (hφ : ∀ x : ℝ, |φ x| ≤ M) (δ : ℝ)
    (K_obs : L2Real →L[ℂ] L2Real) (ψ : L2Real) (lam0 : ℝ) :
    let δφ : ℝ → ℝ := fun x => δ * φ x
    let hδφ : ∀ x : ℝ, |δφ x| ≤ |δ| * M := fun x => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hφ x) (abs_nonneg δ)
    let G_bog : L2Real →L[ℂ] L2Real := diagRealOp δφ (|δ| * M) (by positivity) hδφ
    let U_bog : ℝ → (L2Real →L[ℂ] L2Real) := fun u => bogPhaseOp (fun x => u * δφ x)
    let ψ_bog : ℝ → L2Real := fun u => U_bog u ψ
    let ψ' : ℝ → L2Real := fun u => (Complex.I • (G_bog * U_bog u)) ψ
    let ψ'' : ℝ → L2Real := fun u => (-(G_bog * G_bog * U_bog u)) ψ
    let k_bog'' : ℝ :=
      (inner ℂ (ψ'' lam0) (K_obs (ψ_bog lam0)) + 2 * inner ℂ (ψ' lam0) (K_obs (ψ' lam0)) +
        inner ℂ (ψ_bog lam0) (K_obs (ψ'' lam0))).re
    let ε_bog : ℝ := 4 * (|δ| * M) ^ 2 * ‖K_obs‖ * ‖ψ‖ ^ 2
    ∃ c : PerturbativeNullCut,
      c.A = A ∧ c.G = G ∧ c.θ = θ ∧ c.σSq = σSq ∧ c.T_kk = T_kk ∧ c.sOut'' = sOut'' ∧
      c.K_exp'' = 2 * Real.pi * A * T_kk + k_bog'' ∧ c.hsmiDefect = ε_bog ∧
      |cutSGenDD c + cutSRelDD c| ≤ cutErrorBudget c ∧
      (cutErrorBudget c ≤ cutSRelDD c → cutSGenDD c ≤ 0) := by
  dsimp only
  let δφ : ℝ → ℝ := fun x => δ * φ x
  have hδφ : ∀ x : ℝ, |δφ x| ≤ |δ| * M := fun x => by
    dsimp only [δφ]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hφ x) (abs_nonneg δ)
  let G_bog : L2Real →L[ℂ] L2Real := diagRealOp δφ (|δ| * M) (by positivity) hδφ
  let U_bog : ℝ → (L2Real →L[ℂ] L2Real) := fun u => bogPhaseOp (fun x => u * δφ x)
  let ψ_bog : ℝ → L2Real := fun u => U_bog u ψ
  let ψ' : ℝ → L2Real := fun u => (Complex.I • (G_bog * U_bog u)) ψ
  let ψ'' : ℝ → L2Real := fun u => (-(G_bog * G_bog * U_bog u)) ψ
  have hU_deriv : ∀ u : ℝ, HasDerivAt U_bog (Complex.I • (G_bog * U_bog u)) u :=
    bogPhaseOp_hasDerivAt δφ (|δ| * M) (by positivity) hδφ
  have hD1 : ∀ x : ℝ, HasDerivAt ψ_bog (ψ' x) x := fun x =>
    ((ContinuousLinearMap.apply ℂ L2Real ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      x (hU_deriv x)
  have hD2 : ∀ x : ℝ, HasDerivAt ψ' (ψ'' x) x := by
    intro x
    have hOp1 : HasDerivAt (fun u : ℝ => Complex.I • (G_bog * U_bog u))
        (Complex.I • (G_bog * (Complex.I • (G_bog * U_bog x)))) x := by
      simpa only [zero_mul, zero_add] using
        ((hasDerivAt_const x G_bog).mul (hU_deriv x)).const_smul Complex.I
    have hOpEq : Complex.I • (G_bog * (Complex.I • (G_bog * U_bog x))) =
        -(G_bog * G_bog * U_bog x) := by
      ext f
      simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.mul_apply, map_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [hOpEq] at hOp1
    exact ((ContinuousLinearMap.apply ℂ L2Real ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
      x hOp1
  have hG_norm : ‖G_bog‖ ≤ |δ| * M := diagRealOp_opNorm_le δφ (|δ| * M) (by positivity) hδφ
  have hB0 : ∀ x : ℝ, ‖ψ_bog x‖ ≤ ‖ψ‖ := fun x =>
    ((U_bog x).le_opNorm ψ).trans (by
      simpa [one_mul] using mul_le_mul_of_nonneg_right (bogPhaseOp_opNorm_le _) (norm_nonneg ψ))
  have hB1 : ∀ x : ℝ, ‖ψ' x‖ ≤ (|δ| * M) * ‖ψ‖ := fun x => by
    have hOp : ‖Complex.I • (G_bog * U_bog x)‖ ≤ |δ| * M := by
      rw [norm_smul, Complex.norm_I, one_mul]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        simpa [mul_one] using mul_le_mul hG_norm (bogPhaseOp_opNorm_le _)
          (norm_nonneg _) (by positivity))
    exact ((Complex.I • (G_bog * U_bog x)).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right hOp (norm_nonneg ψ))
  have hB2 : ∀ x : ℝ, ‖ψ'' x‖ ≤ (|δ| * M) ^ 2 * ‖ψ‖ := fun x => by
    have hOp : ‖-(G_bog * G_bog * U_bog x)‖ ≤ (|δ| * M) ^ 2 := by
      rw [norm_neg]
      have hGG : ‖G_bog * G_bog‖ ≤ (|δ| * M) ^ 2 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
          simpa [sq] using mul_le_mul hG_norm hG_norm (norm_nonneg G_bog) (by positivity))
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        simpa [mul_one] using mul_le_mul hGG (bogPhaseOp_opNorm_le _)
          (norm_nonneg _) (by positivity))
    exact ((-(G_bog * G_bog * U_bog x)).le_opNorm ψ).trans
      (mul_le_mul_of_nonneg_right hOp (norm_nonneg ψ))
  have hBog := (bogoliubov_conjugation_second_deriv_bound ψ_bog ψ' ψ'' K_obs ψ
    (|δ| * M) ((|δ| * M) ^ 2) (by positivity) (by positivity) hD1 hD2 hB0 hB1 hB2).2.2 lam0
  have hEpsEq : 2 * ((|δ| * M) ^ 2 + (|δ| * M) ^ 2) * ‖K_obs‖ * ‖ψ‖ ^ 2 =
      4 * (|δ| * M) ^ 2 * ‖K_obs‖ * ‖ψ‖ ^ 2 := by ring
  rw [hEpsEq] at hBog
  let k_bog'' : ℝ :=
    (inner ℂ (ψ'' lam0) (K_obs (ψ_bog lam0)) + 2 * inner ℂ (ψ' lam0) (K_obs (ψ' lam0)) +
      inner ℂ (ψ_bog lam0) (K_obs (ψ'' lam0))).re
  let ε_bog : ℝ := 4 * (|δ| * M) ^ 2 * ‖K_obs‖ * ‖ψ‖ ^ 2
  let c : PerturbativeNullCut :=
    { A := A
      G := G
      θ := θ
      σSq := σSq
      Rkk := 8 * Real.pi * G * T_kk
      R_tidal := 0
      T_kk := T_kk
      sOut'' := sOut''
      K_exp'' := 2 * Real.pi * A * T_kk + k_bog''
      hsmiDefect := ε_bog
      hA := hA
      hG := hG
      hσ := hσ
      hRtidal := le_rfl
      hDefect := by positivity
      hEin := rfl
      hModDefect := by
        have hDiff : 2 * Real.pi * A * T_kk + k_bog'' - 2 * Real.pi * A * T_kk = k_bog'' := by ring
        rw [hDiff, zero_mul, zero_add]
        exact hBog }
  have hEnv := (perturbative_curved_cut_realizes_approx_hsmi c).1
  have hQfc : cutErrorBudget c ≤ cutSRelDD c → cutSGenDD c ≤ 0 :=
    (approx_hsmi_shear_error_envelope (toApproxHSMIData c)).2.1
  exact ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hEnv, hQfc⟩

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

end ApproxHSMIAndEffectiveQNEC
