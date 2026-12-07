import InevitableLaws.UncertaintyAndFourier
import QuantumOperatorLayer.IncompatibleObservables
import CausalFlowPhysics.InternalEntropyProduction
import Becoming.Kernel.Enriched
import Becoming.Kernel.Modal
import Mathlib.Tactic

/-!
# Pillar 3 — Area–Expansion Uncertainty `[Â, θ̂] ~ iℏG`, Quantum Geometry Superposition (`P3`), & Non-Classical Entropy Mixing

Proves the third structural Wall 2 obstruction: why semiclassical focusing with simultaneously
sharp scalar area `A(λ)` and scalar null expansion `θ(λ)` breaks once geometry itself is quantum:

1. `area_expansion_uncertainty_no_go` & `no_simultaneous_sharp_area_and_expansion`: Via
   `InevitableLaws.heisenberg_robertson_uncertainty`, any nonzero canonical area–expansion
   commutator expectation `0 < c_grav ≤ ‖Tr(ρ [Â, θ̂])‖` forces `(1/2) * c_grav ≤ √Var(Â) √Var(θ̂)`
   and forbids simultaneous zero variance (`¬ (obsVar ρ A_hat = 0 ∨ obsVar ρ θ_hat = 0)`).
2. `concrete_area_expansion_uncertainty_witness`: Qubit representation `areaOp = pauliX`,
   `thetaOp c = (c : ℂ) • pauliY` (`c = ℏ * G > 0`) on `ket0State` attains the Robertson
   uncertainty floor `ℏ * G`, whereas `semiclassical_limit_recovers_commuting_area` recovers exact
   commutativity and zero variance when `ℏ * G = 0` (`ℏ = 0` or `G = 0`).
3. `geometry_superposition_causal_order_split` & `crossed_branch_geometries_refute_scalar_area_order`:
   Via the zero-axiom `Becoming.Kernel.Enriched.total_refutes_crossed_relations` mother theorem,
   two superposed causal-order branches (`x ≺ y` vs. `y ≺ x`) refute ANY global total scalar
   area/null-time ordering `le` preserving branch viability.
4. `branch_mixture_shannon_entropy_excess`: Via `CausalFlowPhysics.vonNeumannEnt_pure` and
   `CausalFlowPhysics.vonNeumannEnt_maxMixed`, the equal mixture `(1/2)|0⟩⟨0| + (1/2)|1⟩⟨1|`
   carries strictly positive Shannon branch-mixing entropy `Real.log 2 > 0` absent from pure
   semiclassical `⟨Â⟩/(4G)` snapshots.
-/

namespace Wall2QuantumGravityNoGo

open QuantumOperatorLayer
open Becoming.Kernel.Enriched
open scoped Matrix BigOperators

noncomputable section

/-- **Quantum Area–Expansion Uncertainty No-Go (`area_expansion_uncertainty_no_go`):**
For any density state `ρ`, Hermitian area observable `A_hat`, Hermitian expansion observable
`θ_hat`, and positive gravitational commutator bound `0 < c_grav ≤ ‖(ρ.mat * (A_hat * θ_hat - θ_hat * A_hat)).trace‖`:
1. `(1 / 2 : ℝ) * c_grav ≤ Real.sqrt (obsVar ρ A_hat) * Real.sqrt (obsVar ρ θ_hat)`.
2. Both variances are strictly positive (`0 < obsVar ρ A_hat ∧ 0 < obsVar ρ θ_hat`). -/
theorem area_expansion_uncertainty_no_go
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) {A_hat θ_hat : Matrix n n ℂ}
    (hA : IsHermitian A_hat) (hθ : IsHermitian θ_hat)
    {c_grav : ℝ} (hc_pos : 0 < c_grav)
    (hc_bound : c_grav ≤ ‖(ρ.mat * (A_hat * θ_hat - θ_hat * A_hat)).trace‖) :
    (1 / 2 : ℝ) * c_grav ≤ Real.sqrt (obsVar ρ A_hat) * Real.sqrt (obsVar ρ θ_hat) ∧
    (0 < obsVar ρ A_hat ∧ 0 < obsVar ρ θ_hat) := by
  have hRob : (1 / 2 : ℝ) * ‖(ρ.mat * (A_hat * θ_hat - θ_hat * A_hat)).trace‖ ≤
      Real.sqrt (obsVar ρ A_hat) * Real.sqrt (obsVar ρ θ_hat) :=
    InevitableLaws.heisenberg_robertson_uncertainty ρ hA hθ
  have hMulPos : (0 : ℝ) < Real.sqrt (obsVar ρ A_hat) * Real.sqrt (obsVar ρ θ_hat) := by
    have hHalf : (0 : ℝ) < (1 / 2 : ℝ) * c_grav := mul_pos (by norm_num) hc_pos
    have hLeft : (1 / 2 : ℝ) * c_grav ≤ (1 / 2 : ℝ) * ‖(ρ.mat * (A_hat * θ_hat - θ_hat * A_hat)).trace‖ :=
      mul_le_mul_of_nonneg_left hc_bound (by norm_num)
    exact lt_of_lt_of_le (lt_of_lt_of_le hHalf hLeft) hRob
  have hLeft : (1 / 2 : ℝ) * c_grav ≤ Real.sqrt (obsVar ρ A_hat) * Real.sqrt (obsVar ρ θ_hat) :=
    le_trans (mul_le_mul_of_nonneg_left hc_bound (by norm_num)) hRob
  have hVarA_nn : 0 ≤ obsVar ρ A_hat := obsVar_nonneg ρ hA
  have hVarT_nn : 0 ≤ obsVar ρ θ_hat := obsVar_nonneg ρ hθ
  have hA_pos : 0 < obsVar ρ A_hat := by
    by_contra hLe
    have hZero : obsVar ρ A_hat = 0 := le_antisymm (not_lt.mp hLe) hVarA_nn
    rw [hZero, Real.sqrt_zero, zero_mul] at hMulPos
    exact lt_irrefl (0 : ℝ) hMulPos
  have hT_pos : 0 < obsVar ρ θ_hat := by
    by_contra hLe
    have hZero : obsVar ρ θ_hat = 0 := le_antisymm (not_lt.mp hLe) hVarT_nn
    rw [hZero, Real.sqrt_zero, mul_zero] at hMulPos
    exact lt_irrefl (0 : ℝ) hMulPos
  exact ⟨hLeft, hA_pos, hT_pos⟩

/-- Nonzero canonical `[Â, θ̂]` expectation strictly forbids simultaneously sharp area or
expansion trajectories (`no_simultaneous_sharp_area_and_expansion`). -/
theorem no_simultaneous_sharp_area_and_expansion
    {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityState n) {A_hat θ_hat : Matrix n n ℂ}
    (hA : IsHermitian A_hat) (hθ : IsHermitian θ_hat)
    (hComm : 0 < ‖(ρ.mat * (A_hat * θ_hat - θ_hat * A_hat)).trace‖) :
    ¬ (obsVar ρ A_hat = 0 ∨ obsVar ρ θ_hat = 0) := by
  have hPos := (area_expansion_uncertainty_no_go ρ hA hθ hComm le_rfl).2
  rintro (hA0 | hT0)
  · rw [hA0] at hPos; exact lt_irrefl (0 : ℝ) hPos.1
  · rw [hT0] at hPos; exact lt_irrefl (0 : ℝ) hPos.2

/-- Canonical qubit quantum-area (`pauliX`) and quantum-expansion (`(ℏ * G) • pauliY`) model. -/
def qgAreaOp : Matrix (Fin 2) (Fin 2) ℂ := pauliX

def qgThetaOp (hbar G : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ((hbar * G : ℝ) : ℂ) • pauliY

theorem qgAreaOp_isHermitian : IsHermitian qgAreaOp := pauliX_isHermitian

theorem qgThetaOp_isHermitian (hbar G : ℝ) : IsHermitian (qgThetaOp hbar G) := by
  unfold qgThetaOp
  exact pauliY_isHermitian.smul_real (hbar * G)

/-- **Concrete `[Â, θ̂] ~ iℏG` Sharp Witness (`concrete_area_expansion_uncertainty_witness`):**
For any `0 < ℏ` and `0 < G`, `(ket0State, qgAreaOp, qgThetaOp hbar G)` satisfies
`‖Tr(ket0State [Â, θ̂])‖ = 2 * hbar * G > 0`, positive variances for both `Â` and `θ̂`, and
exact saturation `√Var(Â) * √Var(θ̂) = hbar * G`. -/
theorem concrete_area_expansion_uncertainty_witness (hbar G : ℝ) (hh : 0 < hbar) (hG : 0 < G) :
    ‖(ket0State.mat * (qgAreaOp * qgThetaOp hbar G - qgThetaOp hbar G * qgAreaOp)).trace‖ =
      2 * hbar * G ∧
    (0 < obsVar ket0State qgAreaOp ∧ 0 < obsVar ket0State (qgThetaOp hbar G)) ∧
    Real.sqrt (obsVar ket0State qgAreaOp) * Real.sqrt (obsVar ket0State (qgThetaOp hbar G)) =
      hbar * G := by
  have hcPos : 0 < hbar * G := mul_pos hh hG
  have hAtt := pauli_xy_robertson_attained
  have hCommMat : qgAreaOp * qgThetaOp hbar G - qgThetaOp hbar G * qgAreaOp =
      ((hbar * G : ℝ) : ℂ) • QuantumOperatorLayer.comm pauliX pauliY := by
    rw [qgAreaOp, qgThetaOp, QuantumOperatorLayer.comm, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_sub]
  have hNorm : ‖(ket0State.mat * (qgAreaOp * qgThetaOp hbar G - qgThetaOp hbar G * qgAreaOp)).trace‖ =
      2 * hbar * G := by
    rw [hCommMat, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hcPos]
    have hBaseNorm : ‖(ket0State.mat * QuantumOperatorLayer.comm pauliX pauliY).trace‖ = 2 := by
      have hSq : ‖(ket0State.mat * QuantumOperatorLayer.comm pauliX pauliY).trace‖ ^ 2 = 2 ^ 2 := by
        linarith [hAtt.2.2.1]
      nlinarith [norm_nonneg (ket0State.mat * QuantumOperatorLayer.comm pauliX pauliY).trace]
    rw [hBaseNorm]
    ring
  have hVarA : obsVar ket0State qgAreaOp = 1 := hAtt.1
  have hExpY : expect ket0State (qgThetaOp hbar G) = 0 := by
    have hexY : (ket0State.mat * pauliY).trace = 0 := by
      norm_num [ket0State_mat_eq, projZ0, pauliY, Matrix.trace, Fin.sum_univ_two]
    rw [expect, qgThetaOp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hexY, mul_zero,
      Complex.zero_re]
  have hCentY : centeredOp ket0State (qgThetaOp hbar G) = ((hbar * G : ℝ) : ℂ) • pauliY := by
    rw [centeredOp, hExpY, qgThetaOp]
    simp
  have hVarT : obsVar ket0State (qgThetaOp hbar G) = (hbar * G) ^ 2 := by
    rw [obsVar, hCentY]
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, pauliY_sq,
      Matrix.trace_smul, smul_eq_mul, ket0State.trace_one, mul_one]
    rw [← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  refine ⟨hNorm, ⟨by rw [hVarA]; norm_num, by rw [hVarT]; exact sq_pos_of_pos hcPos⟩, ?_⟩
  rw [hVarA, hVarT, Real.sqrt_one, one_mul, Real.sqrt_sq hcPos.le]

/-- **Semiclassical Limit Recovery (`semiclassical_limit_recovers_commuting_area`):**
When `hbar * G = 0` (`hbar = 0` or `G = 0`), `qgThetaOp hbar G = 0`, `[qgAreaOp, qgThetaOp] = 0`,
and classical commuting diagonal observables `(pauliZ, s • pauliZ)` satisfy `comm = 0` with zero
joint variance on `ket0State`. -/
theorem semiclassical_limit_recovers_commuting_area {hbar G : ℝ} (hLimit : hbar = 0 ∨ G = 0)
    (s : ℝ) :
    (qgThetaOp hbar G = 0 ∧
      qgAreaOp * qgThetaOp hbar G - qgThetaOp hbar G * qgAreaOp = 0 ∧
      obsVar ket0State (qgThetaOp hbar G) = 0) ∧
    (pauliZ * ((s : ℂ) • pauliZ) - ((s : ℂ) • pauliZ) * pauliZ = 0 ∧
      obsVar ket0State pauliZ = 0) := by
  have hZero : hbar * G = 0 := hLimit.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hOp : qgThetaOp hbar G = 0 := by simp [qgThetaOp, hZero]
  have hVar : obsVar ket0State (qgThetaOp hbar G) = 0 := by
    rw [hOp]
    simp [obsVar, centeredOp, expect]
  have hCommZ : pauliZ * ((s : ℂ) • pauliZ) - ((s : ℂ) • pauliZ) * pauliZ = 0 := by
    simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, sub_self]
  have hVarZ : obsVar ket0State pauliZ = 0 := by
    have hExpZ : expect ket0State pauliZ = 1 := by
      norm_num [expect, ket0State_mat_eq, projZ0, pauliZ, Matrix.trace, Fin.sum_univ_two]
    have hTrZ : (ket0State.mat * pauliZ).trace = 1 := by
      norm_num [ket0State_mat_eq, projZ0, pauliZ, Matrix.trace, Fin.sum_univ_two]
    have hSqZ : (pauliZ - (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (pauliZ - 1) =
        (2 : ℂ) • (1 - pauliZ) := by
      calc (pauliZ - (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (pauliZ - 1)
          = pauliZ * pauliZ - pauliZ - pauliZ + 1 := by noncomm_ring
        _ = (2 : ℂ) • (1 - pauliZ) := by
          rw [pauliZ_sq, two_smul]
          noncomm_ring
    rw [obsVar, centeredOp, hExpZ, Complex.ofReal_one, one_smul, hSqZ, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
      ket0State.trace_one, hTrZ, sub_self, mul_zero, Complex.zero_re]
  exact ⟨⟨hOp, by simp [hOp], hVar⟩, ⟨hCommZ, hVarZ⟩⟩

/-- Two superposed causal-order spacetime branches: `bFwd` (`x ≺ y`) and `bRev` (`y ≺ x`). -/
inductive CausalOrderBranch where
  | bFwd
  | bRev
  deriving DecidableEq

/-- Causal-order probe contexts: testing `x ≺ y` vs. `y ≺ x`. -/
inductive CausalOrderContext where
  | ctxFwd
  | ctxRev
  deriving DecidableEq

def causalOrderViable (c : CausalOrderContext) (b : CausalOrderBranch) : Prop :=
  match c, b with
  | .ctxFwd, .bFwd => True
  | .ctxFwd, .bRev => False
  | .ctxRev, .bFwd => False
  | .ctxRev, .bRev => True

set_option genSizeOfSpec false in
/-- Named `Prop` summary certifying the indefinite-causal-order crossed split across
`ctxFwd`, `ctxRev`, `bFwd`, and `bRev`. -/
structure CausalOrderCrossedSplit : Prop where
  fwdOnFwd : causalOrderViable .ctxFwd .bFwd
  notFwdOnRev : ¬ causalOrderViable .ctxFwd .bRev
  revOnRev : causalOrderViable .ctxRev .bRev
  notRevOnFwd : ¬ causalOrderViable .ctxRev .bFwd

/-- **Indefinite Causal Order Crossed Split (`geometry_superposition_causal_order_split`):**
The two superposed causal-order branches `bFwd`, `bRev` strictly cross across contexts
`ctxFwd`, `ctxRev`. -/
theorem geometry_superposition_causal_order_split : CausalOrderCrossedSplit :=
  ⟨trivial, id, trivial, id⟩

/-- **Zero-Axiom `P3` Anti-Ranking Applied to Superposed Geometry (`crossed_branch_geometries_refute_scalar_area_order`):**
Directly applying `Becoming.Kernel.Enriched.total_refutes_crossed_relations`, NO total relation
`le` on superposed causal-order branches (hence no scalar area function `area : CausalOrderBranch → ℝ`
inducing `le x y := area x ≤ area y`) can preserve causal viability uniformly across both
contexts. -/
theorem crossed_branch_geometries_refute_scalar_area_order
    (le : CausalOrderBranch → CausalOrderBranch → Prop)
    (hTotal : ∀ x y, le x y ∨ le y x) :
    ¬ (∀ x y, le x y → ∀ ctx, causalOrderViable ctx x → causalOrderViable ctx y) :=
  total_refutes_crossed_relations causalOrderViable le hTotal
    (a := .bFwd) (b := .bRev) (c := .ctxFwd) (d := .ctxRev)
    trivial id trivial id

set_option genSizeOfSpec false in
/-- Summary record for `branch_mixture_shannon_entropy_excess` comparing zero pure-branch
von Neumann entropy against strictly positive Shannon branch-mixing entropy `log 2`. -/
structure BranchMixtureEntropySummary : Prop where
  pure0Zero : CausalFlowPhysics.vonNeumannEnt (DensityState.pure ket0 ket0_norm) = 0
  pure1Zero : CausalFlowPhysics.vonNeumannEnt (DensityState.pure ket1 ket1_norm) = 0
  mixEqMaxMixed :
    ((1 / 2 : ℝ) : ℂ) • ket0State.mat + ((1 / 2 : ℝ) : ℂ) • ket1State.mat =
      (DensityState.maxMixed (Fin 2)).mat
  mixEntLog2 : CausalFlowPhysics.vonNeumannEnt (DensityState.maxMixed (Fin 2)) = Real.log 2
  mixEntPos : 0 < CausalFlowPhysics.vonNeumannEnt (DensityState.maxMixed (Fin 2))

/-- **Branch Mixture Shannon Entropy Excess (`branch_mixture_shannon_entropy_excess`):**
The pure computational branch states `ket0State`, `ket1State` each have zero von Neumann entropy,
whereas their equal branch superposition / decohered mixture equals `DensityState.maxMixed (Fin 2)`
with strictly positive Shannon mixing entropy `Real.log 2 > 0`. -/
theorem branch_mixture_shannon_entropy_excess : BranchMixtureEntropySummary := by
  have h0 : CausalFlowPhysics.vonNeumannEnt (DensityState.pure ket0 ket0_norm) = 0 :=
    CausalFlowPhysics.vonNeumannEnt_pure ket0 ket0_norm
  have h1 : CausalFlowPhysics.vonNeumannEnt (DensityState.pure ket1 ket1_norm) = 0 :=
    CausalFlowPhysics.vonNeumannEnt_pure ket1 ket1_norm
  have hMix : ((1 / 2 : ℝ) : ℂ) • ket0State.mat + ((1 / 2 : ℝ) : ℂ) • ket1State.mat =
      (DensityState.maxMixed (Fin 2)).mat := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ket0State_mat_eq, ket1State_mat_eq, projZ0, projZ1, DensityState.maxMixed]
  have hEnt : CausalFlowPhysics.vonNeumannEnt (DensityState.maxMixed (Fin 2)) = Real.log 2 := by
    simpa [Fintype.card_fin] using CausalFlowPhysics.vonNeumannEnt_maxMixed (Fin 2)
  have hPos : 0 < CausalFlowPhysics.vonNeumannEnt (DensityState.maxMixed (Fin 2)) := by
    rw [hEnt]
    exact Real.log_pos (by norm_num)
  exact ⟨h0, h1, hMix, hEnt, hPos⟩

end

end Wall2QuantumGravityNoGo
