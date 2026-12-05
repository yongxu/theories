import RobustInternalModel
import OperationalSpace.WillemsDissipative
import Becoming.Viability
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Discrete-Time Exponential Stability & Lyapunov Viability for Linear Internal-Model Loops

Extends the purely algebraic discrete-time internal model theory of `Becoming.RobustInternalModel`
with real normed-space structure, operator-norm perturbation margins under Mathlib's `Prod` sup
norm, strictly coercive subadditive contracting Lyapunov metrics (`ContractingMetric`),
exponential convergence of every closed-loop run to its regulated course
(`exponential_convergence_to_regulated_course`), and direct Willems dissipativity /
eternal `Becoming.Viability.Kernel` certification with non-deadlocked continuing admissible runs
(`discrete_lyapunov_certifies_viability_kernel`).

Scope & Limitations:
- Proves quantitative exponential convergence and sublevel viability given an explicit
  `ContractingMetric` on the closed-loop step operator and a `RegulatedCourse`.
- Perturbation-robust existence of the perturbed `RegulatedCourse` and continuous-time
  Grönwall counterparts are proved in `RobustInternalModelStability.PerturbationRobustness`.
- Empirical verification that a physical plant satisfies the linear loop and contraction
  hypotheses lies outside the proof (Rule 2 correspondence boundary).
-/

namespace RobustInternalModelStability

open Becoming.RobustInternalModel
open Filter

section CoreStructures

variable {W P U Y V : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Bounded real-linear feedback loop in plant `P`, input `U`, error `Y`, and controller `V`
normed spaces (using Mathlib's `Prod` sup norm on `P × V`). -/
structure ContinuousLoop (P U Y V : Type*)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  A : P →L[ℝ] P
  B : U →L[ℝ] P
  C : P →L[ℝ] Y
  F : V →L[ℝ] V
  G : Y →L[ℝ] V
  K : V →L[ℝ] U

/-- Forget continuity to obtain the algebraic `Becoming.RobustInternalModel.Loop` over `ℝ`. -/
def ContinuousLoop.toLoop (CL : ContinuousLoop P U Y V) : Loop ℝ P U Y V where
  A := CL.A.toLinearMap
  B := CL.B.toLinearMap
  C := CL.C.toLinearMap
  F := CL.F.toLinearMap
  G := CL.G.toLinearMap
  K := CL.K.toLinearMap

/-- Unforced closed-loop step operator `(x, c) ↦ (A x + B (K c), F c + G (C x))` as a
bounded linear operator on `P × V`. -/
def ContinuousLoop.loopStepCLM (CL : ContinuousLoop P U Y V) : (P × V) →L[ℝ] (P × V) :=
  let x := ContinuousLinearMap.fst ℝ P V
  let c := ContinuousLinearMap.snd ℝ P V
  (CL.A.comp x + CL.B.comp (CL.K.comp c)).prod (CL.F.comp c + CL.G.comp (CL.C.comp x))

/-- Pointwise evaluation of `ContinuousLoop.loopStepCLM`. -/
theorem ContinuousLoop.loopStepCLM_apply (CL : ContinuousLoop P U Y V) (z : P × V) :
    CL.loopStepCLM z = (CL.A z.1 + CL.B (CL.K z.2), CL.F z.2 + CL.G (CL.C z.1)) :=
  rfl

/-- `ContinuousLoop.loopStepCLM` agrees as a linear map with `Becoming.RobustInternalModel.loopStep`. -/
theorem ContinuousLoop.loopStepCLM_toLinearMap (CL : ContinuousLoop P U Y V) :
    CL.loopStepCLM.toLinearMap = loopStep CL.toLoop :=
  LinearMap.ext fun _ => Prod.ext rfl rfl

/-- Iterates of `ContinuousLoop.loopStepCLM` agree with iterates of `loopStep CL.toLoop`. -/
theorem ContinuousLoop.loopStepCLM_pow_apply (CL : ContinuousLoop P U Y V) (t : ℕ) (z : P × V) :
    (CL.loopStepCLM ^ t) z = (loopStep CL.toLoop ^ t) z := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih, pow_succ', Module.End.mul_apply]
    exact LinearMap.congr_fun CL.loopStepCLM_toLinearMap _

/-- Exosystem forcing operator `w ↦ (E w, G (D w))` as a bounded linear operator `W →L[ℝ] P × V`. -/
def ContinuousLoop.loopInputCLM (CL : ContinuousLoop P U Y V)
    (E : W →L[ℝ] P) (D : W →L[ℝ] Y) : W →L[ℝ] (P × V) :=
  E.prod (CL.G.comp D)

/-- Pointwise evaluation of `ContinuousLoop.loopInputCLM`. -/
theorem ContinuousLoop.loopInputCLM_apply (CL : ContinuousLoop P U Y V)
    (E : W →L[ℝ] P) (D : W →L[ℝ] Y) (w : W) :
    CL.loopInputCLM E D w = (E w, CL.G (D w)) :=
  rfl

/-- `ContinuousLoop.loopInputCLM` agrees as a linear map with `Becoming.RobustInternalModel.loopInput`. -/
theorem ContinuousLoop.loopInputCLM_toLinearMap (CL : ContinuousLoop P U Y V)
    (E : W →L[ℝ] P) (D : W →L[ℝ] Y) :
    (CL.loopInputCLM E D).toLinearMap = loopInput CL.toLoop E.toLinearMap D.toLinearMap :=
  LinearMap.ext fun _ => Prod.ext rfl rfl

/-- Perturb the plant maps `(A, B, C)` by `(ΔA, ΔB, ΔC)` while keeping the controller `(F, G, K)`
strictly fixed so that any internal-model property `CarriesInternalModel F G S` persists unchanged. -/
def ContinuousLoop.perturb (CL : ContinuousLoop P U Y V)
    (ΔA : P →L[ℝ] P) (ΔB : U →L[ℝ] P) (ΔC : P →L[ℝ] Y) : ContinuousLoop P U Y V where
  A := CL.A + ΔA
  B := CL.B + ΔB
  C := CL.C + ΔC
  F := CL.F
  G := CL.G
  K := CL.K

/-- Operator-norm perturbation margin matched to Mathlib's `Prod` sup norm on `P × V`:
`max (‖ΔA‖ + ‖ΔB‖ * ‖K‖) (‖G‖ * ‖ΔC‖)`. -/
noncomputable def ContinuousLoop.pertMargin (CL : ContinuousLoop P U Y V)
    (ΔA : P →L[ℝ] P) (ΔB : U →L[ℝ] P) (ΔC : P →L[ℝ] Y) : ℝ :=
  max (‖ΔA‖ + ‖ΔB‖ * ‖CL.K‖) (‖CL.G‖ * ‖ΔC‖)

/-- The perturbation margin is always nonnegative. -/
theorem ContinuousLoop.pertMargin_nonneg (CL : ContinuousLoop P U Y V)
    (ΔA : P →L[ℝ] P) (ΔB : U →L[ℝ] P) (ΔC : P →L[ℝ] Y) :
    0 ≤ CL.pertMargin ΔA ΔB ΔC := by
  unfold ContinuousLoop.pertMargin
  exact le_trans (mul_nonneg (norm_nonneg CL.G) (norm_nonneg ΔC)) (le_max_right _ _)

/-- Exact difference between the perturbed and nominal closed-loop step operators. -/
theorem ContinuousLoop.loopStepCLM_perturb_sub_apply (CL : ContinuousLoop P U Y V)
    (ΔA : P →L[ℝ] P) (ΔB : U →L[ℝ] P) (ΔC : P →L[ℝ] Y) (z : P × V) :
    ((CL.perturb ΔA ΔB ΔC).loopStepCLM - CL.loopStepCLM) z =
      (ΔA z.1 + ΔB (CL.K z.2), CL.G (ΔC z.1)) := by
  rw [ContinuousLinearMap.sub_apply]
  apply Prod.ext
  · change (CL.A z.1 + ΔA z.1 + (CL.B (CL.K z.2) + ΔB (CL.K z.2))) -
        (CL.A z.1 + CL.B (CL.K z.2)) = ΔA z.1 + ΔB (CL.K z.2)
    abel
  · change (CL.F z.2 + CL.G (CL.C z.1 + ΔC z.1)) - (CL.F z.2 + CL.G (CL.C z.1)) =
        CL.G (ΔC z.1)
    rw [map_add]
    abel

/-- Under Mathlib's `Prod` sup norm, the operator-norm deviation of `loopStepCLM` under plant
perturbation `(ΔA, ΔB, ΔC)` is bounded by `CL.pertMargin ΔA ΔB ΔC`. -/
theorem ContinuousLoop.opNorm_loopStepCLM_perturb_sub_le (CL : ContinuousLoop P U Y V)
    (ΔA : P →L[ℝ] P) (ΔB : U →L[ℝ] P) (ΔC : P →L[ℝ] Y) :
    ‖(CL.perturb ΔA ΔB ΔC).loopStepCLM - CL.loopStepCLM‖ ≤ CL.pertMargin ΔA ΔB ΔC := by
  apply ContinuousLinearMap.opNorm_le_bound _ (CL.pertMargin_nonneg ΔA ΔB ΔC)
  intro z
  rw [CL.loopStepCLM_perturb_sub_apply, Prod.norm_def]
  have hz1 : ‖z.1‖ ≤ ‖z‖ := by
    rw [Prod.norm_def]
    exact le_max_left _ _
  have hz2 : ‖z.2‖ ≤ ‖z‖ := by
    rw [Prod.norm_def]
    exact le_max_right _ _
  refine max_le ?_ ?_
  · calc ‖ΔA z.1 + ΔB (CL.K z.2)‖
        ≤ ‖ΔA z.1‖ + ‖ΔB (CL.K z.2)‖ := norm_add_le _ _
      _ ≤ ‖ΔA‖ * ‖z.1‖ + ‖ΔB‖ * ‖CL.K z.2‖ :=
          add_le_add (ΔA.le_opNorm z.1) (ΔB.le_opNorm (CL.K z.2))
      _ ≤ ‖ΔA‖ * ‖z.1‖ + ‖ΔB‖ * (‖CL.K‖ * ‖z.2‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (CL.K.le_opNorm z.2) (norm_nonneg ΔB))
      _ ≤ ‖ΔA‖ * ‖z‖ + ‖ΔB‖ * (‖CL.K‖ * ‖z‖) :=
          add_le_add
            (mul_le_mul_of_nonneg_left hz1 (norm_nonneg ΔA))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hz2 (norm_nonneg CL.K))
              (norm_nonneg ΔB))
      _ = (‖ΔA‖ + ‖ΔB‖ * ‖CL.K‖) * ‖z‖ := by ring
      _ ≤ CL.pertMargin ΔA ΔB ΔC * ‖z‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg z)
  · calc ‖CL.G (ΔC z.1)‖
        ≤ ‖CL.G‖ * ‖ΔC z.1‖ := CL.G.le_opNorm _
      _ ≤ ‖CL.G‖ * (‖ΔC‖ * ‖z.1‖) :=
          mul_le_mul_of_nonneg_left (ΔC.le_opNorm z.1) (norm_nonneg CL.G)
      _ ≤ ‖CL.G‖ * (‖ΔC‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hz1 (norm_nonneg ΔC))
            (norm_nonneg CL.G)
      _ = (‖CL.G‖ * ‖ΔC‖) * ‖z‖ := by ring
      _ ≤ CL.pertMargin ΔA ΔB ΔC * ‖z‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg z)

end CoreStructures

section ContractingMetricSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A strictly coercive, norm-equivalent, subadditive contracting Lyapunov gauge `q : E → ℝ`
for a bounded linear operator `M : E →L[ℝ] E`, with strict lower bound `0 < c₁`. -/
structure ContractingMetric (M : E →L[ℝ] E) (q : E → ℝ) (c₁ c₂ ρ : ℝ) : Prop where
  c₁_pos : 0 < c₁
  c₂_pos : 0 < c₂
  subadd : ∀ z₁ z₂, q (z₁ + z₂) ≤ q z₁ + q z₂
  lower : ∀ z, c₁ * ‖z‖ ≤ q z
  upper : ∀ z, q z ≤ c₂ * ‖z‖
  rho_nonneg : 0 ≤ ρ
  rho_lt_one : ρ < 1
  contract : ∀ z, q (M z) ≤ ρ * q z

/-- Any `ContractingMetric` is everywhere nonnegative. -/
theorem ContractingMetric.nonneg {M : E →L[ℝ] E} {q : E → ℝ} {c₁ c₂ ρ : ℝ}
    (h : ContractingMetric M q c₁ c₂ ρ) (z : E) : 0 ≤ q z :=
  le_trans (mul_nonneg h.c₁_pos.le (norm_nonneg z)) (h.lower z)

/-- `t`-step exponential decay of `q` along iterates of `M`. -/
theorem ContractingMetric.iter {M : E →L[ℝ] E} {q : E → ℝ} {c₁ c₂ ρ : ℝ}
    (h : ContractingMetric M q c₁ c₂ ρ) (t : ℕ) (z : E) :
    q ((M ^ t) z) ≤ ρ ^ t * q z := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ContinuousLinearMap.mul_apply]
    calc q (M ((M ^ t) z))
        ≤ ρ * q ((M ^ t) z) := h.contract _
      _ ≤ ρ * (ρ ^ t * q z) := mul_le_mul_of_nonneg_left ih h.rho_nonneg
      _ = ρ ^ (t + 1) * q z := by rw [pow_succ']; ring

/-- Norm decay of iterates of `M` with overshoot factor `c₂ / c₁`. -/
theorem ContractingMetric.norm_pow_apply_le {M : E →L[ℝ] E} {q : E → ℝ} {c₁ c₂ ρ : ℝ}
    (h : ContractingMetric M q c₁ c₂ ρ) (t : ℕ) (z : E) :
    ‖(M ^ t) z‖ ≤ (c₂ / c₁) * ρ ^ t * ‖z‖ := by
  have h1 : c₁ * ‖(M ^ t) z‖ ≤ ρ ^ t * (c₂ * ‖z‖) :=
    calc c₁ * ‖(M ^ t) z‖
        ≤ q ((M ^ t) z) := h.lower _
      _ ≤ ρ ^ t * q z := h.iter t z
      _ ≤ ρ ^ t * (c₂ * ‖z‖) :=
          mul_le_mul_of_nonneg_left (h.upper z) (pow_nonneg h.rho_nonneg t)
  have hdiv : ‖(M ^ t) z‖ ≤ (ρ ^ t * (c₂ * ‖z‖)) / c₁ :=
    (le_div_iff₀ h.c₁_pos).mpr (by linarith)
  calc ‖(M ^ t) z‖
      ≤ (ρ ^ t * (c₂ * ‖z‖)) / c₁ := hdiv
    _ = (c₂ / c₁) * ρ ^ t * ‖z‖ := by ring

/-- Operator-norm bound `‖M ^ t‖ ≤ (c₂ / c₁) * ρ ^ t` induced by a `ContractingMetric`. -/
theorem ContractingMetric.opNorm_pow_le {M : E →L[ℝ] E} {q : E → ℝ} {c₁ c₂ ρ : ℝ}
    (h : ContractingMetric M q c₁ c₂ ρ) (t : ℕ) :
    ‖M ^ t‖ ≤ (c₂ / c₁) * ρ ^ t := by
  apply ContinuousLinearMap.opNorm_le_bound
  · have h1 : 0 ≤ c₂ / c₁ := div_nonneg h.c₂_pos.le h.c₁_pos.le
    exact mul_nonneg h1 (pow_nonneg h.rho_nonneg t)
  · exact h.norm_pow_apply_le t

/-- Enlarging the contraction factor within `[ρ₁, 1)` preserves `ContractingMetric`. -/
theorem ContractingMetric.mono_rho {M : E →L[ℝ] E} {q : E → ℝ} {c₁ c₂ ρ₁ ρ₂ : ℝ}
    (h : ContractingMetric M q c₁ c₂ ρ₁) (hle : ρ₁ ≤ ρ₂) (hlt : ρ₂ < 1) :
    ContractingMetric M q c₁ c₂ ρ₂ where
  c₁_pos := h.c₁_pos
  c₂_pos := h.c₂_pos
  subadd := h.subadd
  lower := h.lower
  upper := h.upper
  rho_nonneg := le_trans h.rho_nonneg hle
  rho_lt_one := hlt
  contract := fun z =>
    le_trans (h.contract z) (mul_le_mul_of_nonneg_right hle (h.nonneg z))

/-- Quantitative robustness of `ContractingMetric` under an additive operator perturbation
bounded by `m < (c₁ / c₂) * (1 - ρ)`, yielding contraction rate `ρ + (c₂ / c₁) * m < 1`. -/
theorem ContractingMetric.perturb_of_le {M M' : E →L[ℝ] E} {q : E → ℝ} {c₁ c₂ ρ m : ℝ}
    (h : ContractingMetric M q c₁ c₂ ρ) (hnorm : ‖M' - M‖ ≤ m)
    (hm : m < (c₁ / c₂) * (1 - ρ)) :
    ContractingMetric M' q c₁ c₂ (ρ + (c₂ / c₁) * m) := by
  have hm_nonneg : 0 ≤ m := le_trans (norm_nonneg _) hnorm
  have hratio_pos : 0 < c₂ / c₁ := div_pos h.c₂_pos h.c₁_pos
  have hrho'_nonneg : 0 ≤ ρ + (c₂ / c₁) * m :=
    add_nonneg h.rho_nonneg (mul_nonneg hratio_pos.le hm_nonneg)
  have hrho'_lt : ρ + (c₂ / c₁) * m < 1 := by
    have hmul : (c₂ / c₁) * m < (c₂ / c₁) * ((c₁ / c₂) * (1 - ρ)) :=
      mul_lt_mul_of_pos_left hm hratio_pos
    have hcancel : (c₂ / c₁) * ((c₁ / c₂) * (1 - ρ)) = 1 - ρ := by
      have hc1 : c₁ ≠ 0 := ne_of_gt h.c₁_pos
      have hc2 : c₂ ≠ 0 := ne_of_gt h.c₂_pos
      field_simp [hc1, hc2]
    linarith
  refine
    { c₁_pos := h.c₁_pos
      c₂_pos := h.c₂_pos
      subadd := h.subadd
      lower := h.lower
      upper := h.upper
      rho_nonneg := hrho'_nonneg
      rho_lt_one := hrho'_lt
      contract := fun z => ?_ }
  have hsplit : M' z = M z + (M' - M) z := by
    rw [ContinuousLinearMap.sub_apply]
    abel
  have hpert : q ((M' - M) z) ≤ (c₂ / c₁) * m * q z := by
    have hstep1 : q ((M' - M) z) ≤ c₂ * (m * ‖z‖) :=
      calc q ((M' - M) z)
          ≤ c₂ * ‖(M' - M) z‖ := h.upper _
        _ ≤ c₂ * (‖M' - M‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left ((M' - M).le_opNorm z) h.c₂_pos.le
        _ ≤ c₂ * (m * ‖z‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hnorm (norm_nonneg z))
              h.c₂_pos.le
    have hstep2 : c₂ * (m * ‖z‖) = (c₂ / c₁) * m * (c₁ * ‖z‖) := by
      have hc1 : c₁ ≠ 0 := ne_of_gt h.c₁_pos
      field_simp [hc1]
    calc q ((M' - M) z)
        ≤ (c₂ / c₁) * m * (c₁ * ‖z‖) := hstep2 ▸ hstep1
      _ ≤ (c₂ / c₁) * m * q z :=
          mul_le_mul_of_nonneg_left (h.lower z) (mul_nonneg hratio_pos.le hm_nonneg)
  calc q (M' z)
      = q (M z + (M' - M) z) := by rw [hsplit]
    _ ≤ q (M z) + q ((M' - M) z) := h.subadd _ _
    _ ≤ ρ * q z + (c₂ / c₁) * m * q z := add_le_add (h.contract z) hpert
    _ = (ρ + (c₂ / c₁) * m) * q z := by ring

/-- Specialization of `ContractingMetric.perturb_of_le` directly to `m = ‖M' - M‖`. -/
theorem ContractingMetric.perturb {M M' : E →L[ℝ] E} {q : E → ℝ} {c₁ c₂ ρ : ℝ}
    (h : ContractingMetric M q c₁ c₂ ρ) (hMargin : ‖M' - M‖ < (c₁ / c₂) * (1 - ρ)) :
    ContractingMetric M' q c₁ c₂ (ρ + (c₂ / c₁) * ‖M' - M‖) :=
  h.perturb_of_le le_rfl hMargin

end ContractingMetricSection

section PillarA

variable {W P U Y V : Type*}
  [AddCommGroup W] [Module ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Pillar A1 (Exponential Convergence to Regulated Course):**
Given a `RegulatedCourse` of a `ContinuousLoop` and a `ContractingMetric` on its closed-loop
step operator, every forced trajectory `IsRun` converges exponentially in state norm to the
regulated course `(π (S^t w), σ (S^t w))`, and its observed error `runError` decays
exponentially to `0`. -/
theorem exponential_convergence_to_regulated_course
    (CL : ContinuousLoop P U Y V) (S : Module.End ℝ W)
    (E : W →ₗ[ℝ] P) (D : W →ₗ[ℝ] Y) (π : W →ₗ[ℝ] P) (σ : W →ₗ[ℝ] V)
    {q : (P × V) → ℝ} {c₁ c₂ ρ : ℝ}
    (hReg : RegulatedCourse CL.toLoop S E D π σ)
    (hMet : ContractingMetric CL.loopStepCLM q c₁ c₂ ρ)
    (w : W) (ξ : ℕ → P × V) (hRun : IsRun CL.toLoop S E D w ξ) :
    (∀ t : ℕ, ‖ξ t - (π ((S ^ t) w), σ ((S ^ t) w))‖ ≤
        (c₂ / c₁) * ρ ^ t * ‖ξ 0 - (π w, σ w)‖) ∧
    (∀ t : ℕ, ‖runError CL.toLoop S D w ξ t‖ ≤
        ‖CL.C‖ * (c₂ / c₁) * ρ ^ t * ‖ξ 0 - (π w, σ w)‖) ∧
    Tendsto (fun t : ℕ => ξ t - (π ((S ^ t) w), σ ((S ^ t) w))) atTop (nhds 0) ∧
    Tendsto (fun t : ℕ => runError CL.toLoop S D w ξ t) atTop (nhds 0) := by
  let X : W →ₗ[ℝ] P × V := π.prod σ
  have hInv : InvariantCourse CL.toLoop S E D X :=
    invariantCourse_iff.mpr ⟨hReg.plant, hReg.controller⟩
  have hState : ∀ t : ℕ,
      ‖ξ t - (π ((S ^ t) w), σ ((S ^ t) w))‖ ≤
        (c₂ / c₁) * ρ ^ t * ‖ξ 0 - (π w, σ w)‖ := by
    intro t
    have hsub : ξ t - (π ((S ^ t) w), σ ((S ^ t) w)) =
        (CL.loopStepCLM ^ t) (ξ 0 - (π w, σ w)) := by
      rw [CL.loopStepCLM_pow_apply]
      exact hRun.sub_course hInv t
    rw [hsub]
    exact hMet.norm_pow_apply_le t (ξ 0 - (π w, σ w))
  have hErr : ∀ t : ℕ,
      ‖runError CL.toLoop S D w ξ t‖ ≤
        ‖CL.C‖ * (c₂ / c₁) * ρ ^ t * ‖ξ 0 - (π w, σ w)‖ := by
    intro t
    have herr := LinearMap.congr_fun hReg.error ((S ^ t) w)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at herr
    have hrunEq : runError CL.toLoop S D w ξ t =
        CL.C ((ξ t - (π ((S ^ t) w), σ ((S ^ t) w))).1) := by
      change CL.C (ξ t).1 + D ((S ^ t) w) = CL.C ((ξ t).1 - π ((S ^ t) w))
      have hzero : CL.C (π ((S ^ t) w)) + D ((S ^ t) w) = 0 := herr
      calc CL.C (ξ t).1 + D ((S ^ t) w)
          = CL.C (ξ t).1 + D ((S ^ t) w) - (CL.C (π ((S ^ t) w)) + D ((S ^ t) w)) := by
              rw [hzero, sub_zero]
        _ = CL.C (ξ t).1 - CL.C (π ((S ^ t) w)) := by abel
        _ = CL.C ((ξ t).1 - π ((S ^ t) w)) := (map_sub CL.C _ _).symm
    have hfst : ‖(ξ t - (π ((S ^ t) w), σ ((S ^ t) w))).1‖ ≤
        ‖ξ t - (π ((S ^ t) w), σ ((S ^ t) w))‖ := by
      rw [Prod.norm_def]
      exact le_max_left _ _
    rw [hrunEq]
    calc ‖CL.C ((ξ t - (π ((S ^ t) w), σ ((S ^ t) w))).1)‖
        ≤ ‖CL.C‖ * ‖(ξ t - (π ((S ^ t) w), σ ((S ^ t) w))).1‖ := CL.C.le_opNorm _
      _ ≤ ‖CL.C‖ * ‖ξ t - (π ((S ^ t) w), σ ((S ^ t) w))‖ :=
          mul_le_mul_of_nonneg_left hfst (norm_nonneg CL.C)
      _ ≤ ‖CL.C‖ * ((c₂ / c₁) * ρ ^ t * ‖ξ 0 - (π w, σ w)‖) :=
          mul_le_mul_of_nonneg_left (hState t) (norm_nonneg CL.C)
      _ = ‖CL.C‖ * (c₂ / c₁) * ρ ^ t * ‖ξ 0 - (π w, σ w)‖ := by ring
  have hPowZero : Tendsto (fun t : ℕ => ρ ^ t) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hMet.rho_nonneg hMet.rho_lt_one
  have hStateZero : Tendsto (fun t : ℕ => ξ t - (π ((S ^ t) w), σ ((S ^ t) w)))
      atTop (nhds 0) := by
    refine squeeze_zero_norm hState ?_
    simpa [mul_zero, zero_mul] using
      (hPowZero.const_mul (c₂ / c₁)).mul_const ‖ξ 0 - (π w, σ w)‖
  have hErrZero : Tendsto (fun t : ℕ => runError CL.toLoop S D w ξ t) atTop (nhds 0) := by
    refine squeeze_zero_norm hErr ?_
    have hlim : Tendsto (fun t : ℕ => (‖CL.C‖ * (c₂ / c₁)) * ρ ^ t * ‖ξ 0 - (π w, σ w)‖)
        atTop (nhds ((‖CL.C‖ * (c₂ / c₁)) * 0 * ‖ξ 0 - (π w, σ w)‖)) :=
      (hPowZero.const_mul (‖CL.C‖ * (c₂ / c₁))).mul_const ‖ξ 0 - (π w, σ w)‖
    simpa [mul_zero, zero_mul, mul_assoc] using hlim
  exact ⟨hState, hErr, hStateZero, hErrZero⟩

/-- Willems dissipative error-system component with quadratic Lyapunov storage `V(δ) = (q δ) ^ 2`
and strictly dissipative supply rate `-(1 - ρ ^ 2) * (q δ) ^ 2`. -/
noncomputable def errorLyapRelDissipative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (q : E → ℝ) (c₁ c₂ ρ : ℝ) (hMet : ContractingMetric M q c₁ c₂ ρ) :
    OperationalSpace.Willems.RelDissipative E Unit ℝ :=
  OperationalSpace.Willems.RelDissipative.ofDet
    (fun δ _ => M δ)
    (fun δ _ => q δ)
    (fun δ => (q δ) ^ 2)
    (fun _ y => -(1 - ρ ^ 2) * y ^ 2)
    (fun δ _ => by
      have hq : 0 ≤ q δ := hMet.nonneg δ
      have hqM : 0 ≤ q (M δ) := hMet.nonneg (M δ)
      have hc : q (M δ) ≤ ρ * q δ := hMet.contract δ
      have hsq : (q (M δ)) ^ 2 ≤ (ρ * q δ) ^ 2 := by nlinarith
      nlinarith)

/-- The Willems supply rate of `errorLyapRelDissipative` is everywhere nonpositive. -/
theorem errorLyapRelDissipative_supply_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (q : E → ℝ) (c₁ c₂ ρ : ℝ) (hMet : ContractingMetric M q c₁ c₂ ρ)
    (δ : E) (u : Unit) :
    (errorLyapRelDissipative M q c₁ c₂ ρ hMet).supplyRate u
      ((errorLyapRelDissipative M q c₁ c₂ ρ hMet).out δ u) ≤ 0 := by
  change -(1 - ρ ^ 2) * (q δ) ^ 2 ≤ 0
  have hrho2 : ρ ^ 2 ≤ 1 := by nlinarith [hMet.rho_nonneg, hMet.rho_lt_one]
  have h1 : 0 ≤ 1 - ρ ^ 2 := sub_nonneg.mpr hrho2
  have h2 : 0 ≤ (q δ) ^ 2 := sq_nonneg (q δ)
  nlinarith

/-- Explicit continuing admissible `Becoming.Run` for `errorLyapRelDissipative` from any initial
deviation `δ₀`, demonstrating non-vacuous (non-deadlocked) viability. -/
noncomputable def errorLyapRun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : E →L[ℝ] E) (q : E → ℝ) (c₁ c₂ ρ : ℝ) (hMet : ContractingMetric M q c₁ c₂ ρ)
    (δ₀ : E) :
    Becoming.Run
      ((errorLyapRelDissipative M q c₁ c₂ ρ hMet).toProcess (fun _ _ => True)) where
  state := fun t => (M ^ t) δ₀
  act := fun _ => ()
  step := fun t => ⟨trivial, by
    change (M ^ (t + 1)) δ₀ = M ((M ^ t) δ₀)
    rw [pow_succ', ContinuousLinearMap.mul_apply]⟩

/-- **Pillar A2 (Discrete Lyapunov Viability Kernel Certificate):**
For any `ContractingMetric` on `CL.loopStepCLM`, `V(δ) = (q δ)^2` instantiates
`OperationalSpace.Willems.RelDissipative` with nonpositive supply, certifying eternal
`Becoming.Viability.Kernel` on every sublevel `{δ | (q δ)^2 ≤ R}` inside `guard` and
exhibiting an explicit continuing admissible run from every starting deviation `δ₀` in that
sublevel. -/
theorem discrete_lyapunov_certifies_viability_kernel
    (CL : ContinuousLoop P U Y V) {q : (P × V) → ℝ} {c₁ c₂ ρ R : ℝ}
    (hMet : ContractingMetric CL.loopStepCLM q c₁ c₂ ρ)
    {guard : (P × V) → Prop} (hGuard : ∀ δ, (q δ) ^ 2 ≤ R → guard δ)
    {δ₀ : P × V} (hInit : (q δ₀) ^ 2 ≤ R) :
    let comp := errorLyapRelDissipative CL.loopStepCLM q c₁ c₂ ρ hMet
    let proc := comp.toProcess (fun _ _ => True)
    Becoming.Viability.Kernel proc guard δ₀ ∧
    ∃ r : Becoming.Run proc,
      r.state 0 = δ₀ ∧
      (∀ t : ℕ, r.state t = (CL.loopStepCLM ^ t) δ₀) ∧
      (∀ t : ℕ, (q (r.state t)) ^ 2 ≤ R ∧ guard (r.state t)) := by
  intro comp proc
  have hSup : ∀ δ u, (fun _ _ => True) δ u → comp.supplyRate u (comp.out δ u) ≤ 0 :=
    fun δ u _ => errorLyapRelDissipative_supply_nonpos CL.loopStepCLM q c₁ c₂ ρ hMet δ u
  have hKern : Becoming.Viability.Kernel proc guard δ₀ :=
    comp.sublevel_certifies_kernel R hSup hGuard hInit
  have hSubKern : Becoming.Viability.Kernel proc (fun δ => (q δ) ^ 2 ≤ R) δ₀ :=
    comp.sublevel_certifies_kernel R hSup (fun _ hx => hx) hInit
  let r := errorLyapRun CL.loopStepCLM q c₁ c₂ ρ hMet δ₀
  refine ⟨hKern, r, rfl, fun _ => rfl, fun t => ?_⟩
  have hsub : (q (r.state t)) ^ 2 ≤ R := hSubKern.run r t
  exact ⟨hsub, hGuard (r.state t) hsub⟩

/-- Joining `RegulatedCourse`, `IsRun`, and `discrete_lyapunov_certifies_viability_kernel`:
if the initial deviation from a regulated course lies in the Lyapunov sublevel `{δ | (q δ)^2 ≤ R}`,
then the deviation along the forced closed-loop run remains in that sublevel and inside `guard`
at every natural time. -/
theorem regulated_course_stays_in_lyapunov_tube
    (CL : ContinuousLoop P U Y V) (S : Module.End ℝ W)
    (E : W →ₗ[ℝ] P) (D : W →ₗ[ℝ] Y) (π : W →ₗ[ℝ] P) (σ : W →ₗ[ℝ] V)
    {q : (P × V) → ℝ} {c₁ c₂ ρ R : ℝ}
    (hReg : RegulatedCourse CL.toLoop S E D π σ)
    (hMet : ContractingMetric CL.loopStepCLM q c₁ c₂ ρ)
    {guard : (P × V) → Prop} (hGuard : ∀ δ, (q δ) ^ 2 ≤ R → guard δ)
    (w : W) (ξ : ℕ → P × V) (hRun : IsRun CL.toLoop S E D w ξ)
    (hInit : (q (ξ 0 - (π w, σ w))) ^ 2 ≤ R) :
    ∀ t : ℕ,
      (q (ξ t - (π ((S ^ t) w), σ ((S ^ t) w)))) ^ 2 ≤ R ∧
      guard (ξ t - (π ((S ^ t) w), σ ((S ^ t) w))) := by
  obtain ⟨_, r, _, hr_eq, hr_stay⟩ :=
    discrete_lyapunov_certifies_viability_kernel CL hMet hGuard hInit
  let X : W →ₗ[ℝ] P × V := π.prod σ
  have hInv : InvariantCourse CL.toLoop S E D X :=
    invariantCourse_iff.mpr ⟨hReg.plant, hReg.controller⟩
  intro t
  have hsub : ξ t - (π ((S ^ t) w), σ ((S ^ t) w)) = r.state t := by
    rw [hr_eq t, CL.loopStepCLM_pow_apply]
    exact hRun.sub_course hInv t
  rw [hsub]
  exact hr_stay t

end PillarA

end RobustInternalModelStability
