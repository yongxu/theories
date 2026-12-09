import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Non-Equilibrium Steady-State Flow, Schnakenberg Entropy Production, TUR, & Quasipotential (`Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential`)

Row `IT12I` (`L2` Mathlib Std-3 module: `{propext, Classical.choice, Quot.sound}`).
All declarations are public, constructive within standard Mathlib foundations, and free of
unproved escapes, retired compat shells, or commercial vocabulary.

Formalizes finite-state non-equilibrium steady-state (NESS) Markov flow, Fill reversibilization,
Schnakenberg entropy production, the exact finite-state Thermodynamic Uncertainty Relation (TUR),
directed shortest-action quasipotentials, and irreducible `验 ⊭` / `独 ⊭` boundaries:

1. **Flux Decomposition & Kirchhoff Current Conservation:**
   - `ness_flux F i j := pi i * P i j`, symmetric traffic `ness_symFlux S i j := (F i j + F j i) / 2`,
     and antisymmetric probability current `ness_curr J i j := (F i j - F j i) / 2`.
   - Exact decomposition `F = S + J` (`ness_flux_decomp`), symmetry/antisymmetry
     (`ness_symFlux_symm`, `ness_curr_antisymm`), and Kirchhoff conservation `∑ j, J i j = 0`
     (`ness_kirchhoff_conservation`).
2. **Adjoint, Additive & Multiplicative Reversibilization (Fill):**
   - Time-reversed adjoint `ness_adjoint P pi i j := pi j * P j i / pi i`, additive
     symmetrization `ness_addRev := (P + P*) / 2`, skew part `ness_skewPart := (P - P*) / 2`, and
     multiplicative reversibilization `ness_multRev := P* P`.
   - Stationarity and row-stochasticity of `P*`, `A`, and `M` (`ness_adjoint_stationary`,
     `ness_addRev_stationary`, `ness_multRev_stationary`), exact skew-adjointness
     `⟨f, K f⟩_pi = 0` (`ness_skewPart_inner_zero`), Dirichlet form invariance
     `E_P(f) = E_A(f) = (1/2) ∑ S i j (f i - f j)^2` (`ness_dirichlet_addRev_eq`,
     `ness_dirichlet_eq_symFlux`), and Fill's one-step `L^2(pi)` variance identity
     `Var_pi(f) - Var_pi(P f) = E_M(f)` (`ness_var_step_identity`).
3. **Schnakenberg Entropy Production & Exact Finite-State TUR:**
   - `ness_entropyProd`: `(1/2) ∑ (F i j - F j i) * Real.log (F i j / F j i)` over positive-flux
     pairs.
   - Sharp log-mean inequality `2 * (a - b)^2 / (a + b) ≤ (a - b) * Real.log (a / b)`
     (`ness_log_mean_ineq`), non-negativity (`ness_entropyProd_nonneg`), zero-dissipation
     characterization `σ = 0 ↔ detailed balance` (`ness_entropyProd_eq_zero_iff`), exact discrete
     TUR `2 * J_d^2 ≤ A_d * σ` via Cauchy–Schwarz (`ness_tur_bound`), and zero-dissipation current
     ban `σ = 0 → J_d = 0` (`ness_zero_dissipation_no_current`).
4. **Directed Shortest-Action Quasipotential & Concrete `Fin 3` Driven 3-Cycle Witness:**
   - Edge action `ness_edgeAction P i j := -Real.log (P i j)`, finite-list path action
     `ness_pathAction`, exact path probability `ness_pathProb P x xs = Real.exp (-ness_pathAction P x xs)`
     (`ness_pathProb_eq_exp_neg_action`), `k`-step quasipotential `ness_quasipotential`, triangle
     inequality (`ness_quasipotential_triangle`), and detailed-balance symmetry
     `V_rev(x, y) - V_rev(y, x) = Real.log (pi x / pi y)` (`ness_quasipotential_detailed_balance`).
   - Concrete `Fin 3` driven cycle `ness_cycleKernel` with uniform stationary distribution
     `ness_uniformPi = 1/3`, strictly positive dissipation `σ > 0` and non-zero current
     `J_d = 1/6`, strict directional quasipotential asymmetry `V(0, 1) < V(1, 0)` for all `k ≥ 1`,
     and strict transport/spectral acceleration over its reversible symmetrization `A`.
5. **Dual Permanent Boundaries (`验 ⊭`, `独 ⊭`) & Master Theorem:**
   - `ness_finite_prefix_wall` (`验 ⊭` via `Becoming.FinitePrefixFirewall`),
   - `ness_evaluative_nonentailment` (`独 ⊭` via `Becoming.EvaluativeIndependence`),
   - `ness_MasterWitness`, `nonequilibrium_flow_quasipotential_master`, and `ness_fin3_master_witness`.

## Limitations & Failure Walls
- Theorems hold inside explicit finite-state discrete-time Markov models with positive stationary
  weights; empirical correspondence to physical transport networks, biological oscillators, or
  deployed agents lies outside formal proof (Rule 2 correspondence boundary).
- Finite prefix traces up to any horizon `T` never certify eternal non-equilibrium driving against
  post-horizon equilibration to detailed balance (`验 ⊭`).
- Non-equilibrium dissipation, sustained probability currents, and directed quasipotential asymmetry
  never entail normative commitments toward uncoupled outsiders (`独 ⊭`).
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential

open scoped BigOperators
open Classical
open Becoming
open Becoming.Kernel.Modal

/-! ## Section 1: Flux Decomposition & Kirchhoff Current Conservation -/

/-- Stationary probability flux `F i j := pi i * P i j` from state `i` to state `j`. -/
def ness_flux {V : Type*} (P : V → V → ℝ) (pi : V → ℝ) (i j : V) : ℝ :=
  pi i * P i j

/-- Symmetric traffic (activity) component `S i j := (F i j + F j i) / 2`. -/
noncomputable def ness_symFlux {V : Type*} (P : V → V → ℝ) (pi : V → ℝ) (i j : V) : ℝ :=
  (ness_flux P pi i j + ness_flux P pi j i) / 2

/-- Antisymmetric probability current `J i j := (F i j - F j i) / 2`. -/
noncomputable def ness_curr {V : Type*} (P : V → V → ℝ) (pi : V → ℝ) (i j : V) : ℝ :=
  (ness_flux P pi i j - ness_flux P pi j i) / 2

theorem ness_flux_nonneg {V : Type*} {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, 0 ≤ pi i) (hP : ∀ i j, 0 ≤ P i j) (i j : V) :
    0 ≤ ness_flux P pi i j :=
  mul_nonneg (hPi i) (hP i j)

theorem ness_flux_pos {V : Type*} {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, 0 < pi i) (hP : ∀ i j, 0 < P i j) (i j : V) :
    0 < ness_flux P pi i j :=
  mul_pos (hPi i) (hP i j)

/-- Exact decomposition `F = S + J`. -/
theorem ness_flux_decomp {V : Type*} (P : V → V → ℝ) (pi : V → ℝ) (i j : V) :
    ness_flux P pi i j = ness_symFlux P pi i j + ness_curr P pi i j := by
  unfold ness_symFlux ness_curr
  ring

/-- Symmetry of `S`: `S i j = S j i`. -/
theorem ness_symFlux_symm {V : Type*} (P : V → V → ℝ) (pi : V → ℝ) (i j : V) :
    ness_symFlux P pi i j = ness_symFlux P pi j i := by
  unfold ness_symFlux
  ring

/-- Antisymmetry of `J`: `J i j = -J j i`. -/
theorem ness_curr_antisymm {V : Type*} (P : V → V → ℝ) (pi : V → ℝ) (i j : V) :
    ness_curr P pi i j = -ness_curr P pi j i := by
  unfold ness_curr
  ring

/-- **Kirchhoff Current Conservation (`ness_kirchhoff_conservation`):**
At every vertex `i`, net outgoing probability current sums to zero (`∑ j, J i j = 0`). -/
theorem ness_kirchhoff_conservation {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hRow : ∀ i, ∑ j : V, P i j = 1) (hStat : ∀ j, ∑ i : V, pi i * P i j = pi j) (i : V) :
    ∑ j : V, ness_curr P pi i j = 0 := by
  have hOut : ∑ j : V, pi i * P i j = pi i := by
    rw [← Finset.mul_sum, hRow i, mul_one]
  have hIn : ∑ j : V, pi j * P j i = pi i := hStat i
  unfold ness_curr ness_flux
  simp_rw [sub_div]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, hOut, hIn, sub_self]

/-- Total symmetric traffic out of state `i` equals stationary weight `pi i`. -/
theorem ness_symFlux_row_sum {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hRow : ∀ i, ∑ j : V, P i j = 1) (hStat : ∀ j, ∑ i : V, pi i * P i j = pi j) (i : V) :
    ∑ j : V, ness_symFlux P pi i j = pi i := by
  have hOut : ∑ j : V, pi i * P i j = pi i := by
    rw [← Finset.mul_sum, hRow i, mul_one]
  have hIn : ∑ j : V, pi j * P j i = pi i := hStat i
  unfold ness_symFlux ness_flux
  simp_rw [add_div]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, hOut, hIn]
  ring

/-! ## Section 2: Adjoint, Additive & Multiplicative Reversibilization (Fill) -/

/-- Time-reversed `L^2(pi)` adjoint kernel `P* i j := pi j * P j i / pi i`. -/
noncomputable def ness_adjoint {V : Type*} (P : V → V → ℝ) (pi : V → ℝ) (i j : V) : ℝ :=
  pi j * P j i / pi i

/-- Additive symmetrization `A := (P + P*) / 2`. -/
noncomputable def ness_addRev {V : Type*} (P : V → V → ℝ) (pi : V → ℝ) (i j : V) : ℝ :=
  (P i j + ness_adjoint P pi i j) / 2

/-- Skew-symmetric generator part `K := (P - P*) / 2`. -/
noncomputable def ness_skewPart {V : Type*} (P : V → V → ℝ) (pi : V → ℝ) (i j : V) : ℝ :=
  (P i j - ness_adjoint P pi i j) / 2

/-- Matrix product of two kernels `(M₁ M₂) i j := ∑ k, M₁ i k * M₂ k j`. -/
def ness_matMul {V : Type*} [Fintype V] (M₁ M₂ : V → V → ℝ) (i j : V) : ℝ :=
  ∑ k : V, M₁ i k * M₂ k j

/-- Fill's multiplicative reversibilization `M := P* P`. -/
noncomputable def ness_multRev {V : Type*} [Fintype V] (P : V → V → ℝ) (pi : V → ℝ) (i j : V) : ℝ :=
  ness_matMul (ness_adjoint P pi) P i j

/-- Operator action `(M f) i := ∑ j, M i j * f j`. -/
def ness_apply {V : Type*} [Fintype V] (M : V → V → ℝ) (f : V → ℝ) (i : V) : ℝ :=
  ∑ j : V, M i j * f j

/-- Weighted `L^2(pi)` inner product `⟨f, g⟩_pi := ∑ i, pi i * f i * g i`. -/
def ness_inner {V : Type*} [Fintype V] (pi f g : V → ℝ) : ℝ :=
  ∑ i : V, pi i * f i * g i

/-- Discrete Dirichlet form `E_P(f) := (1/2) ∑ i j, pi i * P i j * (f i - f j)^2`. -/
noncomputable def ness_dirichlet {V : Type*} [Fintype V] (P : V → V → ℝ) (pi f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, pi i * P i j * (f i - f j) ^ 2

/-- Stationary expectation `E_pi[f] := ∑ i, pi i * f i`. -/
def ness_mean {V : Type*} [Fintype V] (pi f : V → ℝ) : ℝ :=
  ∑ i : V, pi i * f i

/-- Stationary variance `Var_pi(f) := ⟨f, f⟩_pi - (E_pi[f])^2`. -/
def ness_var {V : Type*} [Fintype V] (pi f : V → ℝ) : ℝ :=
  ness_inner pi f f - (ness_mean pi f) ^ 2

theorem ness_adjoint_nonneg {V : Type*} {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, 0 < pi i) (hP : ∀ i j, 0 ≤ P i j) (i j : V) :
    0 ≤ ness_adjoint P pi i j :=
  div_nonneg (mul_nonneg (hPi j).le (hP j i)) (hPi i).le

theorem ness_adjoint_pos {V : Type*} {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, 0 < pi i) (hP : ∀ i j, 0 < P i j) (i j : V) :
    0 < ness_adjoint P pi i j :=
  div_pos (mul_pos (hPi j) (hP j i)) (hPi i)

theorem ness_adjoint_row_sum {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (hStat : ∀ j, ∑ i : V, pi i * P i j = pi j) (i : V) :
    ∑ j : V, ness_adjoint P pi i j = 1 := by
  unfold ness_adjoint
  rw [← Finset.sum_div, hStat i, div_self (hPi i)]

theorem ness_adjoint_stationary {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (hRow : ∀ i, ∑ j : V, P i j = 1) (j : V) :
    ∑ i : V, pi i * ness_adjoint P pi i j = pi j := by
  have hTerm : ∀ i : V, pi i * ness_adjoint P pi i j = pi j * P j i := fun i => by
    unfold ness_adjoint
    exact mul_div_cancel₀ (pi j * P j i) (hPi i)
  simp_rw [hTerm]
  rw [← Finset.mul_sum, hRow j, mul_one]

theorem ness_addRev_nonneg {V : Type*} {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, 0 < pi i) (hP : ∀ i j, 0 ≤ P i j) (i j : V) :
    0 ≤ ness_addRev P pi i j :=
  div_nonneg (add_nonneg (hP i j) (ness_adjoint_nonneg hPi hP i j)) (by norm_num)

theorem ness_addRev_row_sum {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (hRow : ∀ i, ∑ j : V, P i j = 1)
    (hStat : ∀ j, ∑ i : V, pi i * P i j = pi j) (i : V) :
    ∑ j : V, ness_addRev P pi i j = 1 := by
  unfold ness_addRev
  simp_rw [add_div]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    hRow i, ness_adjoint_row_sum hPi hStat i]
  norm_num

theorem ness_addRev_stationary {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (hRow : ∀ i, ∑ j : V, P i j = 1)
    (hStat : ∀ j, ∑ i : V, pi i * P i j = pi j) (j : V) :
    ∑ i : V, pi i * ness_addRev P pi i j = pi j := by
  have hTerm : ∀ i : V, pi i * ness_addRev P pi i j =
      (pi i * P i j + pi i * ness_adjoint P pi i j) / 2 := fun i => by
    unfold ness_addRev
    ring
  simp_rw [hTerm, add_div]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div,
    hStat j, ness_adjoint_stationary hPi hRow j]
  ring

theorem ness_addRev_flux_eq_symFlux {V : Type*} {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (i j : V) :
    pi i * ness_addRev P pi i j = ness_symFlux P pi i j := by
  unfold ness_addRev ness_adjoint ness_symFlux ness_flux
  field_simp [hPi i]

theorem ness_addRev_detailed_balance {V : Type*} {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (i j : V) :
    pi i * ness_addRev P pi i j = pi j * ness_addRev P pi j i := by
  rw [ness_addRev_flux_eq_symFlux hPi i j, ness_addRev_flux_eq_symFlux hPi j i]
  exact ness_symFlux_symm P pi i j

theorem ness_skewPart_flux_eq_curr {V : Type*} {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (i j : V) :
    pi i * ness_skewPart P pi i j = ness_curr P pi i j := by
  unfold ness_skewPart ness_adjoint ness_curr ness_flux
  field_simp [hPi i]

/-- `P*` is the exact `L^2(pi)`-adjoint of `P`. -/
theorem ness_adjoint_is_pi_adjoint {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (f g : V → ℝ) :
    ness_inner pi f (ness_apply P g) = ness_inner pi (ness_apply (ness_adjoint P pi) f) g := by
  unfold ness_inner ness_apply
  have hL : ∑ i : V, pi i * f i * ∑ j : V, P i j * g j =
      ∑ i : V, ∑ j : V, pi i * P i j * f i * g j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hR : ∑ j : V, pi j * (∑ i : V, ness_adjoint P pi j i * f i) * g j =
      ∑ j : V, ∑ i : V, pi i * P i j * f i * g j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hMul : pi j * (∑ i : V, ness_adjoint P pi j i * f i) * g j =
        ∑ i : V, pi j * ness_adjoint P pi j i * f i * g j := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hMul]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold ness_adjoint
    field_simp [hPi j]
  rw [hL, hR, Finset.sum_comm]

/-- **Exact Skew-Adjointness (`ness_skewPart_inner_zero`):**
`⟨f, K f⟩_pi = 0` for every observable `f : V → ℝ`. -/
theorem ness_skewPart_inner_zero {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (f : V → ℝ) :
    ness_inner pi f (ness_apply (ness_skewPart P pi) f) = 0 := by
  have hExpand : ness_inner pi f (ness_apply (ness_skewPart P pi) f) =
      ∑ i : V, ∑ j : V, ness_curr P pi i j * f i * f j := by
    unfold ness_inner ness_apply
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hK := ness_skewPart_flux_eq_curr (P := P) hPi i j
    calc
      pi i * f i * (ness_skewPart P pi i j * f j) = (pi i * ness_skewPart P pi i j) * f i * f j := by ring
      _ = ness_curr P pi i j * f i * f j := by rw [hK]
  have hNeg : (∑ i : V, ∑ j : V, ness_curr P pi i j * f i * f j) =
      -(∑ i : V, ∑ j : V, ness_curr P pi i j * f i * f j) := by
    calc
      ∑ i : V, ∑ j : V, ness_curr P pi i j * f i * f j
          = ∑ j : V, ∑ i : V, ness_curr P pi i j * f i * f j := Finset.sum_comm
      _ = ∑ i : V, ∑ j : V, ness_curr P pi j i * f j * f i := by rfl
      _ = ∑ i : V, ∑ j : V, -(ness_curr P pi i j * f i * f j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [ness_curr_antisymm P pi j i]
            ring
      _ = -(∑ i : V, ∑ j : V, ness_curr P pi i j * f i * f j) := by
            simp_rw [Finset.sum_neg_distrib]
  linarith

/-- Antisymmetric current cancels out of the Dirichlet quadratic form:
`E_P(f) = (1/2) ∑ i j, S i j (f i - f j)^2`. -/
theorem ness_dirichlet_eq_symFlux {V : Type*} [Fintype V] (P : V → V → ℝ) (pi f : V → ℝ) :
    ness_dirichlet P pi f = (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, ness_symFlux P pi i j * (f i - f j) ^ 2 := by
  have hCurrZero : ∑ i : V, ∑ j : V, ness_curr P pi i j * (f i - f j) ^ 2 = 0 := by
    have hNeg : (∑ i : V, ∑ j : V, ness_curr P pi i j * (f i - f j) ^ 2) =
        -(∑ i : V, ∑ j : V, ness_curr P pi i j * (f i - f j) ^ 2) := by
      calc
        ∑ i : V, ∑ j : V, ness_curr P pi i j * (f i - f j) ^ 2
            = ∑ j : V, ∑ i : V, ness_curr P pi i j * (f i - f j) ^ 2 := Finset.sum_comm
        _ = ∑ i : V, ∑ j : V, ness_curr P pi j i * (f j - f i) ^ 2 := by rfl
        _ = ∑ i : V, ∑ j : V, -(ness_curr P pi i j * (f i - f j) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [ness_curr_antisymm P pi j i]
              ring
        _ = -(∑ i : V, ∑ j : V, ness_curr P pi i j * (f i - f j) ^ 2) := by
              simp_rw [Finset.sum_neg_distrib]
    linarith
  have hSplit : ∑ i : V, ∑ j : V, pi i * P i j * (f i - f j) ^ 2 =
      (∑ i : V, ∑ j : V, ness_symFlux P pi i j * (f i - f j) ^ 2) +
        (∑ i : V, ∑ j : V, ness_curr P pi i j * (f i - f j) ^ 2) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hF : pi i * P i j = ness_symFlux P pi i j + ness_curr P pi i j := ness_flux_decomp P pi i j
    rw [hF]
    ring
  unfold ness_dirichlet
  rw [hSplit, hCurrZero, add_zero]

/-- **Exact Dirichlet Form Invariance (`ness_dirichlet_addRev_eq`):** `E_A(f) = E_P(f)`. -/
theorem ness_dirichlet_addRev_eq {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (f : V → ℝ) :
    ness_dirichlet (ness_addRev P pi) pi f = ness_dirichlet P pi f := by
  rw [ness_dirichlet_eq_symFlux P pi f]
  unfold ness_dirichlet
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ness_addRev_flux_eq_symFlux hPi i j]

theorem ness_dirichlet_nonneg {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, 0 ≤ pi i) (hP : ∀ i j, 0 ≤ P i j) (f : V → ℝ) :
    0 ≤ ness_dirichlet P pi f := by
  unfold ness_dirichlet
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hPi i) (hP i j)) (sq_nonneg _)

/-- Exact quadratic-form identity `E_Q(f) = ⟨f, f⟩_pi - ⟨f, Q f⟩_pi` for any `pi`-stationary kernel `Q`. -/
theorem ness_dirichlet_eq_inner {V : Type*} [Fintype V] {Q : V → V → ℝ} {pi : V → ℝ}
    (hRow : ∀ i, ∑ j : V, Q i j = 1) (hStat : ∀ j, ∑ i : V, pi i * Q i j = pi j) (f : V → ℝ) :
    ness_dirichlet Q pi f = ness_inner pi f f - ness_inner pi f (ness_apply Q f) := by
  have h1 : ∑ i : V, ∑ j : V, pi i * Q i j * (f i) ^ 2 = ness_inner pi f f := by
    unfold ness_inner
    refine Finset.sum_congr rfl fun i _ => ?_
    have hFactor : ∑ j : V, pi i * Q i j * (f i) ^ 2 = (pi i * (f i) ^ 2) * ∑ j : V, Q i j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hFactor, hRow i, mul_one]
    ring
  have h2 : ∑ i : V, ∑ j : V, pi i * Q i j * (2 * f i * f j) =
      2 * ness_inner pi f (ness_apply Q f) := by
    unfold ness_inner ness_apply
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      ∑ j : V, pi i * Q i j * (2 * f i * f j) = ∑ j : V, 2 * (pi i * f i * (Q i j * f j)) := by
        refine Finset.sum_congr rfl fun j _ => by ring
      _ = 2 * ∑ j : V, pi i * f i * (Q i j * f j) := (Finset.mul_sum _ _ _).symm
      _ = 2 * (pi i * f i * ∑ j : V, Q i j * f j) := by
        congr 1
        exact (Finset.mul_sum _ _ _).symm
  have h3 : ∑ i : V, ∑ j : V, pi i * Q i j * (f j) ^ 2 = ness_inner pi f f := by
    rw [Finset.sum_comm]
    unfold ness_inner
    refine Finset.sum_congr rfl fun j _ => ?_
    have hFactor : ∑ i : V, pi i * Q i j * (f j) ^ 2 = (∑ i : V, pi i * Q i j) * (f j) ^ 2 := by
      rw [Finset.sum_mul]
    rw [hFactor, hStat j]
    ring
  have hSub : (∑ i : V, ∑ j : V, pi i * Q i j * (f i) ^ 2) -
      (∑ i : V, ∑ j : V, pi i * Q i j * (2 * f i * f j)) =
      ∑ i : V, ∑ j : V, (pi i * Q i j * (f i) ^ 2 - pi i * Q i j * (2 * f i * f j)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_sub_distrib]
  have hAdd : (∑ i : V, ∑ j : V, (pi i * Q i j * (f i) ^ 2 - pi i * Q i j * (2 * f i * f j))) +
      (∑ i : V, ∑ j : V, pi i * Q i j * (f j) ^ 2) =
      ∑ i : V, ∑ j : V, pi i * Q i j * (f i - f j) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold ness_dirichlet
  rw [← hAdd, ← hSub, h1, h2, h3]
  ring

theorem ness_multRev_nonneg {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, 0 < pi i) (hP : ∀ i j, 0 ≤ P i j) (i j : V) :
    0 ≤ ness_multRev P pi i j :=
  Finset.sum_nonneg fun k _ => mul_nonneg (ness_adjoint_nonneg hPi hP i k) (hP k j)

theorem ness_multRev_row_sum {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (hRow : ∀ i, ∑ j : V, P i j = 1)
    (hStat : ∀ j, ∑ i : V, pi i * P i j = pi j) (i : V) :
    ∑ j : V, ness_multRev P pi i j = 1 := by
  unfold ness_multRev ness_matMul
  rw [Finset.sum_comm]
  have hInner : ∀ k : V, ∑ j : V, ness_adjoint P pi i k * P k j = ness_adjoint P pi i k := fun k => by
    rw [← Finset.mul_sum, hRow k, mul_one]
  simp_rw [hInner]
  exact ness_adjoint_row_sum hPi hStat i

theorem ness_multRev_stationary {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (hRow : ∀ i, ∑ j : V, P i j = 1)
    (hStat : ∀ j, ∑ i : V, pi i * P i j = pi j) (j : V) :
    ∑ i : V, pi i * ness_multRev P pi i j = pi j := by
  unfold ness_multRev ness_matMul
  have hMul : ∑ i : V, pi i * ∑ k : V, ness_adjoint P pi i k * P k j =
      ∑ k : V, (∑ i : V, pi i * ness_adjoint P pi i k) * P k j := by
    calc
      ∑ i : V, pi i * ∑ k : V, ness_adjoint P pi i k * P k j
          = ∑ i : V, ∑ k : V, (pi i * ness_adjoint P pi i k) * P k j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : V, ∑ i : V, (pi i * ness_adjoint P pi i k) * P k j := Finset.sum_comm
      _ = ∑ k : V, (∑ i : V, pi i * ness_adjoint P pi i k) * P k j := by
            refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
  rw [hMul]
  simp_rw [ness_adjoint_stationary hPi hRow]
  exact hStat j

theorem ness_multRev_detailed_balance {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (i j : V) :
    pi i * ness_multRev P pi i j = pi j * ness_multRev P pi j i := by
  unfold ness_multRev ness_matMul ness_adjoint
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp [hPi i, hPi j]

/-- `⟨f, M g⟩_pi = ⟨P f, P g⟩_pi` for Fill's multiplicative reversibilization `M = P* P`. -/
theorem ness_multRev_inner_eq {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (f g : V → ℝ) :
    ness_inner pi f (ness_apply (ness_multRev P pi) g) =
      ness_inner pi (ness_apply P f) (ness_apply P g) := by
  have hComp : ness_apply (ness_multRev P pi) g = ness_apply (ness_adjoint P pi) (ness_apply P g) := by
    ext i
    unfold ness_apply ness_multRev ness_matMul
    calc
      ∑ j : V, (∑ k : V, ness_adjoint P pi i k * P k j) * g j
          = ∑ j : V, ∑ k : V, ness_adjoint P pi i k * (P k j * g j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : V, ∑ j : V, ness_adjoint P pi i k * (P k j * g j) := Finset.sum_comm
      _ = ∑ k : V, ness_adjoint P pi i k * ∑ j : V, P k j * g j := by
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
  have hInnerSymm : ∀ a b : V → ℝ, ness_inner pi a b = ness_inner pi b a := by
    intro a b
    unfold ness_inner
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hComp, hInnerSymm f _, ← ness_adjoint_is_pi_adjoint hPi (ness_apply P g) f, hInnerSymm]

theorem ness_mean_apply_eq {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hStat : ∀ j, ∑ i : V, pi i * P i j = pi j) (f : V → ℝ) :
    ness_mean pi (ness_apply P f) = ness_mean pi f := by
  unfold ness_mean ness_apply
  calc
    ∑ i : V, pi i * ∑ j : V, P i j * f j
        = ∑ i : V, ∑ j : V, (pi i * P i j) * f j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : V, ∑ i : V, (pi i * P i j) * f j := Finset.sum_comm
    _ = ∑ j : V, (∑ i : V, pi i * P i j) * f j := by
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j : V, pi j * f j := by
          refine Finset.sum_congr rfl fun j _ => by rw [hStat j]

/-- **Fill One-Step `L^2(pi)` Variance Identity (`ness_var_step_identity`):**
`Var_pi(f) - Var_pi(P f) = E_M(f)` where `M = P* P`. -/
theorem ness_var_step_identity {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, pi i ≠ 0) (hRow : ∀ i, ∑ j : V, P i j = 1)
    (hStat : ∀ j, ∑ i : V, pi i * P i j = pi j) (f : V → ℝ) :
    ness_var pi f - ness_var pi (ness_apply P f) = ness_dirichlet (ness_multRev P pi) pi f := by
  rw [ness_dirichlet_eq_inner (ness_multRev_row_sum hPi hRow hStat)
    (ness_multRev_stationary hPi hRow hStat) f]
  rw [ness_multRev_inner_eq hPi f f]
  unfold ness_var
  rw [ness_mean_apply_eq hStat f]
  ring

/-- One-step variance contraction `Var_pi(P f) ≤ Var_pi(f)`. -/
theorem ness_var_step_nonincrease {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, 0 < pi i) (hP : ∀ i j, 0 ≤ P i j)
    (hRow : ∀ i, ∑ j : V, P i j = 1) (hStat : ∀ j, ∑ i : V, pi i * P i j = pi j) (f : V → ℝ) :
    ness_var pi (ness_apply P f) ≤ ness_var pi f := by
  have hPiNe : ∀ i, pi i ≠ 0 := fun i => (hPi i).ne'
  have hId := ness_var_step_identity hPiNe hRow hStat f
  have hDirNN := ness_dirichlet_nonneg (fun i => (hPi i).le) (ness_multRev_nonneg hPi hP) f
  linarith

/-! ## Section 3: Schnakenberg Entropy Production & Exact Finite-State TUR -/

/-- Schnakenberg steady-state entropy production rate `σ(P, pi)` over positive-flux pairs. -/
noncomputable def ness_entropyProd {V : Type*} [Fintype V] (P : V → V → ℝ) (pi : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
    if 0 < ness_flux P pi i j ∧ 0 < ness_flux P pi j i then
      (ness_flux P pi i j - ness_flux P pi j i) *
        Real.log (ness_flux P pi i j / ness_flux P pi j i)
    else 0

theorem ness_entropyProd_eq_of_pos {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hFluxPos : ∀ i j : V, 0 < ness_flux P pi i j) :
    ness_entropyProd P pi =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        (ness_flux P pi i j - ness_flux P pi j i) *
          Real.log (ness_flux P pi i j / ness_flux P pi j i) := by
  unfold ness_entropyProd
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [if_pos ⟨hFluxPos i j, hFluxPos j i⟩]

/-- Auxiliary bound `2 * (x - 1) / (x + 1) ≤ Real.log x` for `1 ≤ x`. -/
theorem ness_two_mul_sub_one_div_add_one_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hgDeriv : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt g ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht
    have htPos : 0 < t := by linarith [ht.1]
    have ht1Pos : 0 < t + 1 := by linarith [ht.1]
    have dLog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log htPos.ne'
    have dNum : HasDerivAt (fun u : ℝ => 2 * (u - 1)) (2 * 1) t :=
      ((hasDerivAt_id t).sub_const (1 : ℝ)).const_mul 2
    have dDen : HasDerivAt (fun u : ℝ => u + 1) 1 t :=
      (hasDerivAt_id t).add_const (1 : ℝ)
    have dFrac := dNum.div dDen ht1Pos.ne'
    convert dLog.sub dFrac using 1
    field_simp [htPos.ne', ht1Pos.ne']
    ring
  have hgCont : ContinuousOn g (Set.Icc (1 : ℝ) x) :=
    fun t ht => (hgDeriv t ht).continuousAt.continuousWithinAt
  have hgDiff : DifferentiableOn ℝ g (interior (Set.Icc (1 : ℝ) x)) :=
    fun t ht => (hgDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hgMono : MonotoneOn g (Set.Icc (1 : ℝ) x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 x) hgCont hgDiff ?_
    intro t ht
    have hSub : t ∈ Set.Icc (1 : ℝ) x := interior_subset ht
    rw [(hgDeriv t hSub).deriv]
    have htPos : 0 < t := by linarith [hSub.1]
    exact div_nonneg (sq_nonneg _) (mul_nonneg htPos.le (sq_nonneg _))
  have hg1 : g 1 = 0 := by simp [g]
  have hLe := hgMono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  rw [hg1] at hLe
  dsimp only [g] at hLe
  linarith

/-- **Elementary Sharp Log-Mean Inequality (`ness_log_mean_ineq`):**
For all `0 < a, b`, `2 * (a - b)^2 / (a + b) ≤ (a - b) * Real.log (a / b)`. -/
theorem ness_log_mean_ineq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * (a - b) ^ 2 / (a + b) ≤ (a - b) * Real.log (a / b) := by
  have hSymmCase : ∀ {x y : ℝ}, 0 < x → 0 < y → y ≤ x →
      2 * (x - y) ^ 2 / (x + y) ≤ (x - y) * Real.log (x / y) := by
    intro x y _ hy hyx
    have hOneLe : 1 ≤ x / y := (one_le_div hy).mpr hyx
    have hLog := ness_two_mul_sub_one_div_add_one_le_log hOneLe
    have hRat : 2 * (x / y - 1) / (x / y + 1) = 2 * (x - y) / (x + y) := by
      have hxyPos : 0 < x / y + 1 := add_pos (div_pos (lt_of_lt_of_le hy hyx) hy) one_pos
      have hAddPos : 0 < x + y := add_pos (lt_of_lt_of_le hy hyx) hy
      field_simp [hy.ne', hxyPos.ne', hAddPos.ne']
    rw [hRat] at hLog
    have hMul := mul_le_mul_of_nonneg_left hLog (sub_nonneg.mpr hyx)
    have hLhs : (x - y) * (2 * (x - y) / (x + y)) = 2 * (x - y) ^ 2 / (x + y) := by ring
    linarith
  rcases le_or_gt b a with hba | hab
  · exact hSymmCase ha hb hba
  · have hSwap := hSymmCase hb ha hab.le
    have hLhsEq : 2 * (a - b) ^ 2 / (a + b) = 2 * (b - a) ^ 2 / (b + a) := by
      rw [show a + b = b + a by ring, show (a - b) ^ 2 = (b - a) ^ 2 by ring]
    have hLogInv : Real.log (a / b) = -Real.log (b / a) := by
      rw [Real.log_div ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
      ring
    have hRhsEq : (a - b) * Real.log (a / b) = (b - a) * Real.log (b / a) := by
      rw [hLogInv]
      ring
    rw [hLhsEq, hRhsEq]
    exact hSwap

theorem ness_entropyProd_nonneg {V : Type*} [Fintype V] (P : V → V → ℝ) (pi : V → ℝ) :
    0 ≤ ness_entropyProd P pi := by
  unfold ness_entropyProd
  refine mul_nonneg (by norm_num) ?_
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs with hPos
  · have hIneq := ness_log_mean_ineq hPos.1 hPos.2
    have hLhsNN : 0 ≤ 2 * (ness_flux P pi i j - ness_flux P pi j i) ^ 2 /
        (ness_flux P pi i j + ness_flux P pi j i) :=
      div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_pos hPos.1 hPos.2).le
    exact hLhsNN.trans hIneq
  · exact le_rfl

/-- **Second Law / Zero-Dissipation Characterization (`ness_entropyProd_eq_zero_iff`):**
Under non-negative microscopically reversible support, `σ(P, pi) = 0 ↔ detailed balance`. -/
theorem ness_entropyProd_eq_zero_iff {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hNonneg : ∀ i j : V, 0 ≤ ness_flux P pi i j)
    (hMicroRev : ∀ i j : V, 0 < ness_flux P pi i j ↔ 0 < ness_flux P pi j i) :
    ness_entropyProd P pi = 0 ↔ ∀ i j : V, ness_flux P pi i j = ness_flux P pi j i := by
  let term : V → V → ℝ := fun i j =>
    if 0 < ness_flux P pi i j ∧ 0 < ness_flux P pi j i then
      (ness_flux P pi i j - ness_flux P pi j i) *
        Real.log (ness_flux P pi i j / ness_flux P pi j i)
    else 0
  have hTermNN : ∀ i j : V, 0 ≤ term i j := fun i j => by
    dsimp only [term]
    split_ifs with hPos
    · exact le_trans
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_pos hPos.1 hPos.2).le)
        (ness_log_mean_ineq hPos.1 hPos.2)
    · exact le_rfl
  constructor
  · intro hZero i j
    have hSumZero : ∑ u : V, ∑ v : V, term u v = 0 := by
      unfold ness_entropyProd at hZero
      change (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, term u v = 0 at hZero
      linarith
    have hOuter := (Finset.sum_eq_zero_iff_of_nonneg
      (fun u _ => Finset.sum_nonneg fun v _ => hTermNN u v)).mp hSumZero
    have hInner := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hTermNN i v)).mp
      (hOuter i (Finset.mem_univ i))
    have hPair := hInner j (Finset.mem_univ j)
    dsimp only [term] at hPair
    by_cases hijPos : 0 < ness_flux P pi i j
    · have hjiPos : 0 < ness_flux P pi j i := (hMicroRev i j).mp hijPos
      rw [if_pos ⟨hijPos, hjiPos⟩] at hPair
      have hIneq := ness_log_mean_ineq hijPos hjiPos
      rw [hPair] at hIneq
      have hAddPos : 0 < ness_flux P pi i j + ness_flux P pi j i := add_pos hijPos hjiPos
      have hSqLe : 2 * (ness_flux P pi i j - ness_flux P pi j i) ^ 2 ≤ 0 := by
        have hMul := mul_le_mul_of_nonneg_right hIneq hAddPos.le
        rwa [div_mul_cancel₀ _ hAddPos.ne', zero_mul] at hMul
      have hSqZero : (ness_flux P pi i j - ness_flux P pi j i) ^ 2 = 0 :=
        le_antisymm (by linarith) (sq_nonneg _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hSqZero)
    · have hijZero : ness_flux P pi i j = 0 := le_antisymm (not_lt.mp hijPos) (hNonneg i j)
      have hjiZero : ness_flux P pi j i = 0 := by
        have hNot : ¬ 0 < ness_flux P pi j i := fun h => hijPos ((hMicroRev i j).mpr h)
        exact le_antisymm (not_lt.mp hNot) (hNonneg j i)
      rw [hijZero, hjiZero]
  · intro hDB
    unfold ness_entropyProd
    have hZeroSum : ∑ i : V, ∑ j : V, term i j = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      dsimp only [term]
      split_ifs with hPos
      · rw [hDB i j, sub_self, zero_mul]
      · rfl
    change (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, term i j = 0
    rw [hZeroSum, mul_zero]

/-- Weighted current observable `J_d := (1/2) ∑ i j, (F i j - F j i) * d i j`. -/
noncomputable def ness_currObs {V : Type*} [Fintype V] (P : V → V → ℝ) (pi : V → ℝ)
    (d : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (ness_flux P pi i j - ness_flux P pi j i) * d i j

/-- For any antisymmetric observable `d i j = -d j i`, `J_d = ∑ i j, F i j * d i j`. -/
theorem ness_currObs_eq_flux_sum {V : Type*} [Fintype V] (P : V → V → ℝ) (pi : V → ℝ)
    {d : V → V → ℝ} (hd : ∀ i j, d i j = -d j i) :
    ness_currObs P pi d = ∑ i : V, ∑ j : V, ness_flux P pi i j * d i j := by
  have hSwap : ∑ i : V, ∑ j : V, ness_flux P pi j i * d i j =
      -(∑ i : V, ∑ j : V, ness_flux P pi i j * d i j) := by
    calc
      ∑ i : V, ∑ j : V, ness_flux P pi j i * d i j
          = ∑ j : V, ∑ i : V, ness_flux P pi j i * d i j := Finset.sum_comm
      _ = ∑ i : V, ∑ j : V, ness_flux P pi i j * d j i := by rfl
      _ = ∑ i : V, ∑ j : V, -(ness_flux P pi i j * d i j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hd j i]
            ring
      _ = -(∑ i : V, ∑ j : V, ness_flux P pi i j * d i j) := by
            simp_rw [Finset.sum_neg_distrib]
  have hDiff : (∑ i : V, ∑ j : V, ness_flux P pi i j * d i j) -
      (∑ i : V, ∑ j : V, ness_flux P pi j i * d i j) =
      ∑ i : V, ∑ j : V, (ness_flux P pi i j - ness_flux P pi j i) * d i j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  unfold ness_currObs
  rw [← hDiff, hSwap]
  ring

/-- Edge traffic / activity weighted by `d^2`: `A_d := (1/2) ∑ i j, (F i j + F j i) * (d i j)^2`. -/
noncomputable def ness_activity {V : Type*} [Fintype V] (P : V → V → ℝ) (pi : V → ℝ)
    (d : V → V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : V, ∑ j : V, (ness_flux P pi i j + ness_flux P pi j i) * (d i j) ^ 2

theorem ness_activity_nonneg {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hNonneg : ∀ i j : V, 0 ≤ ness_flux P pi i j) (d : V → V → ℝ) :
    0 ≤ ness_activity P pi d := by
  unfold ness_activity
  refine mul_nonneg (by norm_num) ?_
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (add_nonneg (hNonneg i j) (hNonneg j i)) (sq_nonneg _)

/-- **Exact Discrete Finite-State TUR (`ness_tur_bound`):**
For any edge observable `d : V → V → ℝ`, `2 * J_d^2 ≤ A_d * σ(P, pi)`. -/
theorem ness_tur_bound {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hNonneg : ∀ i j : V, 0 ≤ ness_flux P pi i j)
    (hMicroRev : ∀ i j : V, 0 < ness_flux P pi i j ↔ 0 < ness_flux P pi j i)
    (d : V → V → ℝ) :
    2 * (ness_currObs P pi d) ^ 2 ≤ ness_activity P pi d * ness_entropyProd P pi := by
  let u : V × V → ℝ := fun p =>
    if 0 < ness_flux P pi p.1 p.2 ∧ 0 < ness_flux P pi p.2 p.1 then
      (ness_flux P pi p.1 p.2 - ness_flux P pi p.2 p.1) /
        Real.sqrt (ness_flux P pi p.1 p.2 + ness_flux P pi p.2 p.1)
    else 0
  let v : V × V → ℝ := fun p =>
    if 0 < ness_flux P pi p.1 p.2 ∧ 0 < ness_flux P pi p.2 p.1 then
      Real.sqrt (ness_flux P pi p.1 p.2 + ness_flux P pi p.2 p.1) * d p.1 p.2
    else 0
  have hZeroEdge : ∀ i j : V, ¬ (0 < ness_flux P pi i j ∧ 0 < ness_flux P pi j i) →
      ness_flux P pi i j = 0 ∧ ness_flux P pi j i = 0 := by
    intro i j hNot
    have hi0 : ness_flux P pi i j = 0 := by
      by_contra hne
      have hiPos : 0 < ness_flux P pi i j := lt_of_le_of_ne (hNonneg i j) (Ne.symm hne)
      exact hNot ⟨hiPos, (hMicroRev i j).mp hiPos⟩
    have hj0 : ness_flux P pi j i = 0 := by
      by_contra hne
      have hjPos : 0 < ness_flux P pi j i := lt_of_le_of_ne (hNonneg j i) (Ne.symm hne)
      exact hNot ⟨(hMicroRev i j).mpr hjPos, hjPos⟩
    exact ⟨hi0, hj0⟩
  have huv : ∑ p : V × V, u p * v p = 2 * ness_currObs P pi d := by
    have hPoint : ∀ p : V × V,
        u p * v p = (ness_flux P pi p.1 p.2 - ness_flux P pi p.2 p.1) * d p.1 p.2 := fun p => by
      dsimp only [u, v]
      split_ifs with hPos
      · have hSqrt : Real.sqrt (ness_flux P pi p.1 p.2 + ness_flux P pi p.2 p.1) ≠ 0 :=
          (Real.sqrt_pos.mpr (add_pos hPos.1 hPos.2)).ne'
        field_simp [hSqrt]
      · obtain ⟨hi0, hj0⟩ := hZeroEdge p.1 p.2 hPos
        rw [hi0, hj0, sub_zero, zero_mul, zero_mul]
    simp_rw [hPoint]
    rw [Fintype.sum_prod_type (fun p : V × V =>
      (ness_flux P pi p.1 p.2 - ness_flux P pi p.2 p.1) * d p.1 p.2)]
    unfold ness_currObs
    ring
  have hu2 : ∑ p : V × V, u p ^ 2 ≤ ness_entropyProd P pi := by
    have hPoint : ∀ p : V × V,
        u p ^ 2 ≤ (1 / 2 : ℝ) *
          (if 0 < ness_flux P pi p.1 p.2 ∧ 0 < ness_flux P pi p.2 p.1 then
            (ness_flux P pi p.1 p.2 - ness_flux P pi p.2 p.1) *
              Real.log (ness_flux P pi p.1 p.2 / ness_flux P pi p.2 p.1)
          else 0) := fun p => by
      dsimp only [u]
      split_ifs with hPos
      · have hAddPos : 0 < ness_flux P pi p.1 p.2 + ness_flux P pi p.2 p.1 :=
          add_pos hPos.1 hPos.2
        rw [div_pow, Real.sq_sqrt hAddPos.le]
        have hIneq := mul_le_mul_of_nonneg_left (ness_log_mean_ineq hPos.1 hPos.2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have hEq : (1 / 2 : ℝ) *
            (2 * (ness_flux P pi p.1 p.2 - ness_flux P pi p.2 p.1) ^ 2 /
              (ness_flux P pi p.1 p.2 + ness_flux P pi p.2 p.1)) =
            (ness_flux P pi p.1 p.2 - ness_flux P pi p.2 p.1) ^ 2 /
              (ness_flux P pi p.1 p.2 + ness_flux P pi p.2 p.1) := by ring
        exact hEq.symm.trans_le hIneq
      · norm_num
    calc
      ∑ p : V × V, u p ^ 2 ≤ ∑ p : V × V, (1 / 2 : ℝ) *
          (if 0 < ness_flux P pi p.1 p.2 ∧ 0 < ness_flux P pi p.2 p.1 then
            (ness_flux P pi p.1 p.2 - ness_flux P pi p.2 p.1) *
              Real.log (ness_flux P pi p.1 p.2 / ness_flux P pi p.2 p.1)
          else 0) := Finset.sum_le_sum fun p _ => hPoint p
      _ = ness_entropyProd P pi := by
          unfold ness_entropyProd
          rw [← Finset.mul_sum, Fintype.sum_prod_type (fun p : V × V =>
            if 0 < ness_flux P pi p.1 p.2 ∧ 0 < ness_flux P pi p.2 p.1 then
              (ness_flux P pi p.1 p.2 - ness_flux P pi p.2 p.1) *
                Real.log (ness_flux P pi p.1 p.2 / ness_flux P pi p.2 p.1)
            else 0)]
  have hv2 : ∑ p : V × V, v p ^ 2 = 2 * ness_activity P pi d := by
    have hPoint : ∀ p : V × V,
        v p ^ 2 = (ness_flux P pi p.1 p.2 + ness_flux P pi p.2 p.1) * (d p.1 p.2) ^ 2 := fun p => by
      dsimp only [v]
      split_ifs with hPos
      · have hAddPos : 0 < ness_flux P pi p.1 p.2 + ness_flux P pi p.2 p.1 :=
          add_pos hPos.1 hPos.2
        rw [mul_pow, Real.sq_sqrt hAddPos.le]
      · obtain ⟨hi0, hj0⟩ := hZeroEdge p.1 p.2 hPos
        rw [hi0, hj0, add_zero, zero_mul]
        norm_num
    simp_rw [hPoint]
    rw [Fintype.sum_prod_type (fun p : V × V =>
      (ness_flux P pi p.1 p.2 + ness_flux P pi p.2 p.1) * (d p.1 p.2) ^ 2)]
    unfold ness_activity
    ring
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (V × V)) u v
  rw [huv, hv2] at hCS
  have hActNN : 0 ≤ 2 * ness_activity P pi d :=
    mul_nonneg (by norm_num) (ness_activity_nonneg hNonneg d)
  have hProdLe : (∑ p : V × V, u p ^ 2) * (2 * ness_activity P pi d) ≤
      ness_entropyProd P pi * (2 * ness_activity P pi d) :=
    mul_le_mul_of_nonneg_right hu2 hActNN
  have hSqLe : (2 * ness_currObs P pi d) ^ 2 ≤
      ness_entropyProd P pi * (2 * ness_activity P pi d) :=
    le_trans hCS hProdLe
  linarith

/-- **Zero-Dissipation Ban on Net Current (`ness_zero_dissipation_no_current`):**
If `σ(P, pi) = 0`, then `J_d = 0` for every edge observable `d`. -/
theorem ness_zero_dissipation_no_current {V : Type*} [Fintype V] {P : V → V → ℝ} {pi : V → ℝ}
    (hNonneg : ∀ i j : V, 0 ≤ ness_flux P pi i j)
    (hMicroRev : ∀ i j : V, 0 < ness_flux P pi i j ↔ 0 < ness_flux P pi j i)
    (d : V → V → ℝ) (hSigma : ness_entropyProd P pi = 0) :
    ness_currObs P pi d = 0 := by
  have hTUR := ness_tur_bound hNonneg hMicroRev d
  rw [hSigma, mul_zero] at hTUR
  have hSqZero : (ness_currObs P pi d) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  exact sq_eq_zero_iff.mp hSqZero

/-! ## Section 4: Directed Shortest-Action Quasipotential & Concrete `Fin 3` Driven Witness -/

/-- Directed single-step edge action `-Real.log (P i j)`. -/
noncomputable def ness_edgeAction {V : Type*} (P : V → V → ℝ) (i j : V) : ℝ :=
  -Real.log (P i j)

/-- Action along a finite vertex-transition path `x :: xs`. -/
noncomputable def ness_pathAction {V : Type*} (P : V → V → ℝ) : V → List V → ℝ
  | _, [] => 0
  | x, y :: ys => ness_edgeAction P x y + ness_pathAction P y ys

/-- Path probability `∏ P(v_t, v_{t+1})` along `x :: xs`. -/
def ness_pathProb {V : Type*} (P : V → V → ℝ) : V → List V → ℝ
  | _, [] => 1
  | x, y :: ys => P x y * ness_pathProb P y ys

/-- Terminal state of a path starting at `x` with step list `xs`. -/
def ness_pathEnd {V : Type*} : V → List V → V
  | x, [] => x
  | _, y :: ys => ness_pathEnd y ys

/-- Positivity predicate along every transition edge of a path. -/
def ness_pathPos {V : Type*} (P : V → V → ℝ) : V → List V → Prop
  | _, [] => True
  | x, y :: ys => 0 < P x y ∧ ness_pathPos P y ys

/-- Reversed step list starting at `ness_pathEnd x xs` and ending at `x`. -/
def ness_revPath {V : Type*} : V → List V → List V
  | _, [] => []
  | x, y :: ys => ness_revPath y ys ++ [x]

/-- All transition lists of exact length `n` over finite state space `V`. -/
noncomputable def ness_pathsExact (V : Type*) [Fintype V] : ℕ → Finset (List V)
  | 0 => {[]}
  | n + 1 => (Finset.univ ×ˢ ness_pathsExact V n).image (fun p => p.1 :: p.2)

/-- All transition lists of length `≤ k` over finite state space `V`. -/
noncomputable def ness_pathsUpTo (V : Type*) [Fintype V] : ℕ → Finset (List V)
  | 0 => ness_pathsExact V 0
  | k + 1 => ness_pathsUpTo V k ∪ ness_pathsExact V (k + 1)

/-- Valid finite paths of length `≤ k` from `x` to `y`. -/
noncomputable def ness_validPaths {V : Type*} [Fintype V]
    (k : ℕ) (x y : V) : Finset (List V) :=
  (ness_pathsUpTo V k).filter (fun xs => ness_pathEnd x xs = y)

/-- `k`-step directed quasipotential `V_k(x, y) := inf { action(x, xs) | xs.length ≤ k, end = y }`. -/
noncomputable def ness_quasipotential {V : Type*} [Fintype V]
    (P : V → V → ℝ) (k : ℕ) (x y : V) : ℝ :=
  if h : (ness_validPaths k x y).Nonempty then
    (ness_validPaths k x y).inf' h (ness_pathAction P x)
  else 0

theorem ness_pathPos_of_all_pos {V : Type*} {P : V → V → ℝ}
    (hP : ∀ i j : V, 0 < P i j) (x : V) (xs : List V) :
    ness_pathPos P x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih => exact ⟨hP x y, ih y⟩

theorem ness_pathProb_pos {V : Type*} {P : V → V → ℝ} {x : V} {xs : List V}
    (hPos : ness_pathPos P x xs) : 0 < ness_pathProb P x xs := by
  induction xs generalizing x with
  | nil => exact zero_lt_one
  | cons y ys ih => exact mul_pos hPos.1 (ih hPos.2)

/-- **Exact Path Probability Identity (`ness_pathProb_eq_exp_neg_action`):**
Along any positive-edge path, `ness_pathProb P x xs = Real.exp (-ness_pathAction P x xs)`. -/
theorem ness_pathProb_eq_exp_neg_action {V : Type*} {P : V → V → ℝ} {x : V} {xs : List V}
    (hPos : ness_pathPos P x xs) :
    ness_pathProb P x xs = Real.exp (-ness_pathAction P x xs) := by
  induction xs generalizing x with
  | nil =>
      simp [ness_pathProb, ness_pathAction]
  | cons y ys ih =>
      have hRest := ih hPos.2
      unfold ness_pathProb ness_pathAction ness_edgeAction
      rw [hRest, show -(-Real.log (P x y) + ness_pathAction P y ys) =
          Real.log (P x y) + (-ness_pathAction P y ys) by ring,
        Real.exp_add, Real.exp_log hPos.1]

theorem ness_pathEnd_append {V : Type*} (x : V) (p₁ p₂ : List V) :
    ness_pathEnd x (p₁ ++ p₂) = ness_pathEnd (ness_pathEnd x p₁) p₂ := by
  induction p₁ generalizing x with
  | nil => rfl
  | cons y ys ih => exact ih y

theorem ness_pathAction_append {V : Type*} (P : V → V → ℝ) (x : V) (p₁ p₂ : List V) :
    ness_pathAction P x (p₁ ++ p₂) =
      ness_pathAction P x p₁ + ness_pathAction P (ness_pathEnd x p₁) p₂ := by
  induction p₁ generalizing x with
  | nil =>
      simp [ness_pathAction, ness_pathEnd]
  | cons y ys ih =>
      simp only [List.cons_append, ness_pathAction, ness_pathEnd]
      rw [ih y]
      ring

theorem ness_mem_pathsExact_iff {V : Type*} [Fintype V] (n : ℕ) (xs : List V) :
    xs ∈ ness_pathsExact V n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero =>
      cases xs with
      | nil => simp [ness_pathsExact]
      | cons _ _ => simp [ness_pathsExact]
  | succ n ih =>
      cases xs with
      | nil => simp [ness_pathsExact]
      | cons a rest =>
          simp only [ness_pathsExact, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
            true_and]
          constructor
          · rintro ⟨⟨a', rest'⟩, hMem, hEq⟩
            rw [← hEq, List.length_cons, (ih rest').mp hMem]
          · intro hLen
            exact ⟨⟨a, rest⟩, (ih rest).mpr (Nat.succ.inj hLen), rfl⟩

theorem ness_mem_pathsUpTo_iff {V : Type*} [Fintype V] (k : ℕ) (xs : List V) :
    xs ∈ ness_pathsUpTo V k ↔ xs.length ≤ k := by
  induction k with
  | zero =>
      simp only [ness_pathsUpTo, ness_mem_pathsExact_iff]
      omega
  | succ k ih =>
      simp only [ness_pathsUpTo, Finset.mem_union, ness_mem_pathsExact_iff, ih]
      omega

theorem ness_mem_validPaths_iff {V : Type*} [Fintype V] (k : ℕ) (x y : V) (xs : List V) :
    xs ∈ ness_validPaths k x y ↔ xs.length ≤ k ∧ ness_pathEnd x xs = y := by
  simp only [ness_validPaths, Finset.mem_filter, ness_mem_pathsUpTo_iff]

theorem ness_single_step_mem_validPaths {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k) (x y : V) :
    [y] ∈ ness_validPaths k x y :=
  (ness_mem_validPaths_iff k x y [y]).mpr ⟨by simpa using hk, rfl⟩

theorem ness_validPaths_nonempty_of_one_le {V : Type*} [Fintype V] {k : ℕ}
    (hk : 1 ≤ k) (x y : V) :
    (ness_validPaths k x y).Nonempty :=
  ⟨[y], ness_single_step_mem_validPaths hk x y⟩

/-- **Directed Quasipotential Triangle Inequality (`ness_quasipotential_triangle`):**
`V_{k₁ + k₂}(x, z) ≤ V_{k₁}(x, y) + V_{k₂}(y, z)`. -/
theorem ness_quasipotential_triangle {V : Type*} [Fintype V]
    (P : V → V → ℝ) {k₁ k₂ : ℕ} {x y z : V}
    (hxy : (ness_validPaths k₁ x y).Nonempty)
    (hyz : (ness_validPaths k₂ y z).Nonempty) :
    ness_quasipotential P (k₁ + k₂) x z ≤
      ness_quasipotential P k₁ x y + ness_quasipotential P k₂ y z := by
  obtain ⟨p₁, hp₁Mem, hp₁Eq⟩ := Finset.exists_mem_eq_inf' hxy (ness_pathAction P x)
  obtain ⟨p₂, hp₂Mem, hp₂Eq⟩ := Finset.exists_mem_eq_inf' hyz (ness_pathAction P y)
  have hp₁Spec := (ness_mem_validPaths_iff k₁ x y p₁).mp hp₁Mem
  have hp₂Spec := (ness_mem_validPaths_iff k₂ y z p₂).mp hp₂Mem
  have hCatMem : p₁ ++ p₂ ∈ ness_validPaths (k₁ + k₂) x z := by
    refine (ness_mem_validPaths_iff (k₁ + k₂) x z (p₁ ++ p₂)).mpr ⟨?_, ?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add hp₁Spec.1 hp₂Spec.1
    · rw [ness_pathEnd_append, hp₁Spec.2, hp₂Spec.2]
  have hxz : (ness_validPaths (k₁ + k₂) x z).Nonempty := ⟨p₁ ++ p₂, hCatMem⟩
  have hInfLe := Finset.inf'_le (ness_pathAction P x) hCatMem
  rw [ness_pathAction_append, hp₁Spec.2] at hInfLe
  rw [← hp₁Eq, ← hp₂Eq] at hInfLe
  unfold ness_quasipotential
  simp only [dif_pos hxz, dif_pos hxy, dif_pos hyz]
  exact hInfLe

theorem ness_revPath_length {V : Type*} (x : V) (xs : List V) :
    (ness_revPath x xs).length = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
      simp only [ness_revPath, List.length_append, List.length_cons, List.length_nil]
      rw [ih y]

theorem ness_revPath_end {V : Type*} (x : V) (xs : List V) :
    ness_pathEnd (ness_pathEnd x xs) (ness_revPath x xs) = x := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
      simp only [ness_pathEnd, ness_revPath]
      rw [ness_pathEnd_append, ih y]
      rfl

theorem ness_pathAction_revPath_of_db {V : Type*} {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, 0 < pi i) (hP : ∀ i j, 0 < P i j)
    (hDB : ∀ i j, pi i * P i j = pi j * P j i) (x : V) (xs : List V) :
    ness_pathAction P x xs - ness_pathAction P (ness_pathEnd x xs) (ness_revPath x xs) =
      Real.log (pi x / pi (ness_pathEnd x xs)) := by
  induction xs generalizing x with
  | nil =>
      simp [ness_pathAction, ness_pathEnd, ness_revPath, div_self (hPi x).ne']
  | cons y ys ih =>
      set z := ness_pathEnd y ys
      have hEnd : ness_pathEnd x (y :: ys) = z := rfl
      rw [hEnd]
      have hStep : ness_edgeAction P x y - ness_edgeAction P y x = Real.log (pi x / pi y) := by
        unfold ness_edgeAction
        have hRatio : P y x / P x y = pi x / pi y := by
          have hEq := hDB x y
          field_simp [(hP x y).ne', (hP y x).ne', (hPi x).ne', (hPi y).ne']
          linarith
        rw [show -Real.log (P x y) - -Real.log (P y x) = Real.log (P y x) - Real.log (P x y) by ring,
          ← Real.log_div (hP y x).ne' (hP x y).ne', hRatio]
      have hTail := ih y
      change ness_pathAction P y ys - ness_pathAction P z (ness_revPath y ys) =
        Real.log (pi y / pi z) at hTail
      have hRevApp : ness_pathAction P z (ness_revPath y ys ++ [x]) =
          ness_pathAction P z (ness_revPath y ys) + ness_edgeAction P y x := by
        rw [ness_pathAction_append, ness_revPath_end y ys]
        simp only [ness_pathAction, add_zero]
      have hLogAdd : Real.log (pi x / pi y) + Real.log (pi y / pi z) = Real.log (pi x / pi z) := by
        rw [← Real.log_mul (div_pos (hPi x) (hPi y)).ne' (div_pos (hPi y) (hPi z)).ne']
        congr 1
        field_simp [(hPi y).ne']
      show ness_edgeAction P x y + ness_pathAction P y ys -
          ness_pathAction P z (ness_revPath y ys ++ [x]) = Real.log (pi x / pi z)
      rw [hRevApp]
      linarith

/-- **Detailed-Balance Quasipotential Symmetry (`ness_quasipotential_detailed_balance`):**
Under detailed balance, `V_k(x, y) - V_k(y, x) = Real.log (pi x / pi y)`. -/
theorem ness_quasipotential_detailed_balance {V : Type*} [Fintype V]
    {P : V → V → ℝ} {pi : V → ℝ}
    (hPi : ∀ i, 0 < pi i) (hP : ∀ i j, 0 < P i j)
    (hDB : ∀ i j, pi i * P i j = pi j * P j i)
    {k : ℕ} {x y : V} (hxy : (ness_validPaths k x y).Nonempty) :
    ness_quasipotential P k x y - ness_quasipotential P k y x = Real.log (pi x / pi y) := by
  obtain ⟨p₁, hp₁Mem, hp₁Eq⟩ := Finset.exists_mem_eq_inf' hxy (ness_pathAction P x)
  have hp₁Spec := (ness_mem_validPaths_iff k x y p₁).mp hp₁Mem
  have hRev₁Mem : ness_revPath x p₁ ∈ ness_validPaths k y x := by
    refine (ness_mem_validPaths_iff k y x (ness_revPath x p₁)).mpr ⟨?_, ?_⟩
    · rw [ness_revPath_length]
      exact hp₁Spec.1
    · rw [← hp₁Spec.2]
      exact ness_revPath_end x p₁
  have hyx : (ness_validPaths k y x).Nonempty := ⟨ness_revPath x p₁, hRev₁Mem⟩
  obtain ⟨p₂, hp₂Mem, hp₂Eq⟩ := Finset.exists_mem_eq_inf' hyx (ness_pathAction P y)
  have hp₂Spec := (ness_mem_validPaths_iff k y x p₂).mp hp₂Mem
  have hRev₂Mem : ness_revPath y p₂ ∈ ness_validPaths k x y := by
    refine (ness_mem_validPaths_iff k x y (ness_revPath y p₂)).mpr ⟨?_, ?_⟩
    · rw [ness_revPath_length]
      exact hp₂Spec.1
    · rw [← hp₂Spec.2]
      exact ness_revPath_end y p₂
  have hDiff₁ := ness_pathAction_revPath_of_db hPi hP hDB x p₁
  rw [hp₁Spec.2] at hDiff₁
  have hDiff₂ := ness_pathAction_revPath_of_db hPi hP hDB y p₂
  rw [hp₂Spec.2] at hDiff₂
  have hInfLe₁ : ness_quasipotential P k y x ≤ ness_pathAction P y (ness_revPath x p₁) := by
    unfold ness_quasipotential
    rw [dif_pos hyx]
    exact Finset.inf'_le (ness_pathAction P y) hRev₁Mem
  have hInfLe₂ : ness_quasipotential P k x y ≤ ness_pathAction P x (ness_revPath y p₂) := by
    unfold ness_quasipotential
    rw [dif_pos hxy]
    exact Finset.inf'_le (ness_pathAction P x) hRev₂Mem
  have hVxy : ness_quasipotential P k x y = ness_pathAction P x p₁ := by
    unfold ness_quasipotential
    rw [dif_pos hxy, ← hp₁Eq]
  have hVyx : ness_quasipotential P k y x = ness_pathAction P y p₂ := by
    unfold ness_quasipotential
    rw [dif_pos hyx, ← hp₂Eq]
  have hLogFlip : Real.log (pi y / pi x) = -Real.log (pi x / pi y) := by
    rw [Real.log_div (hPi y).ne' (hPi x).ne', Real.log_div (hPi x).ne' (hPi y).ne']
    ring
  linarith

/-! ### Concrete `Fin 3` Driven 3-Cycle Witness -/

/-- Driven 3-state Markov kernel with uniform stationary distribution `1/3` and clockwise bias. -/
noncomputable def ness_cycleKernel (i j : Fin 3) : ℝ :=
  if i.val = 0 then (if j.val = 0 then 2 / 3 else if j.val = 1 then 1 / 4 else 1 / 12)
  else if i.val = 1 then (if j.val = 0 then 1 / 12 else if j.val = 1 then 1 / 6 else 3 / 4)
  else (if j.val = 0 then 1 / 4 else if j.val = 1 then 7 / 12 else 1 / 6)

/-- Uniform stationary distribution `pi i = 1/3` on `Fin 3`. -/
noncomputable def ness_uniformPi (_ : Fin 3) : ℝ :=
  1 / 3

/-- Antisymmetric 3-cycle edge observable `d(0, 1) = d(1, 2) = d(2, 0) = 1`. -/
def ness_cycleObs (i j : Fin 3) : ℝ :=
  if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 0) then 1
  else if (j.val = 0 ∧ i.val = 1) ∨ (j.val = 1 ∧ i.val = 2) ∨ (j.val = 2 ∧ i.val = 0) then -1
  else 0

theorem ness_uniformPi_pos (i : Fin 3) : 0 < ness_uniformPi i := by
  unfold ness_uniformPi
  norm_num

theorem ness_cycleKernel_pos (i j : Fin 3) : 0 < ness_cycleKernel i j := by
  fin_cases i <;> fin_cases j <;> (dsimp only [ness_cycleKernel]; norm_num)

theorem ness_cycleKernel_row_sum (i : Fin 3) :
    ∑ j : Fin 3, ness_cycleKernel i j = 1 := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> (dsimp only [ness_cycleKernel]; norm_num)

theorem ness_cycleKernel_stationary (j : Fin 3) :
    ∑ i : Fin 3, ness_uniformPi i * ness_cycleKernel i j = ness_uniformPi j := by
  rw [Fin.sum_univ_three]
  fin_cases j <;> (dsimp only [ness_uniformPi, ness_cycleKernel]; norm_num)

theorem ness_cycleObs_antisymm (i j : Fin 3) :
    ness_cycleObs i j = -ness_cycleObs j i := by
  fin_cases i <;> fin_cases j <;> (dsimp only [ness_cycleObs]; norm_num)

theorem ness_cycleKernel_currObs_eq :
    ness_currObs ness_cycleKernel ness_uniformPi ness_cycleObs = 1 / 6 := by
  rw [ness_currObs_eq_flux_sum ness_cycleKernel ness_uniformPi ness_cycleObs_antisymm]
  simp only [Fin.sum_univ_three, ness_flux, ness_uniformPi, ness_cycleKernel, ness_cycleObs]
  norm_num

theorem ness_cycleKernel_entropyProd_pos :
    0 < ness_entropyProd ness_cycleKernel ness_uniformPi := by
  have hNonneg : ∀ i j : Fin 3, 0 ≤ ness_flux ness_cycleKernel ness_uniformPi i j :=
    fun i j => (ness_flux_pos ness_uniformPi_pos ness_cycleKernel_pos i j).le
  have hMicro : ∀ i j : Fin 3,
      0 < ness_flux ness_cycleKernel ness_uniformPi i j ↔
        0 < ness_flux ness_cycleKernel ness_uniformPi j i :=
    fun i j => ⟨fun _ => ness_flux_pos ness_uniformPi_pos ness_cycleKernel_pos j i,
      fun _ => ness_flux_pos ness_uniformPi_pos ness_cycleKernel_pos i j⟩
  have hNe : ness_entropyProd ness_cycleKernel ness_uniformPi ≠ 0 := by
    intro hZero
    have hCurr := ness_zero_dissipation_no_current hNonneg hMicro ness_cycleObs hZero
    rw [ness_cycleKernel_currObs_eq] at hCurr
    norm_num at hCurr
  exact lt_of_le_of_ne (ness_entropyProd_nonneg ness_cycleKernel ness_uniformPi) (Ne.symm hNe)

/-- Lyapunov upper bound verifying every path `1 → 0` has probability `≤ 3/16`. -/
noncomputable def ness_bound10 (u : Fin 3) : ℝ :=
  if u.val = 0 then 1 else if u.val = 1 then 3 / 16 else 1 / 4

theorem ness_cycleKernel_lyapunov (u v : Fin 3) :
    ness_cycleKernel u v * ness_bound10 v ≤ ness_bound10 u := by
  fin_cases u <;> fin_cases v <;> (dsimp only [ness_cycleKernel, ness_bound10]; norm_num)

theorem ness_pathProb_cycleKernel_bound (u : Fin 3) (xs : List (Fin 3)) :
    ness_pathProb ness_cycleKernel u xs * ness_bound10 (ness_pathEnd u xs) ≤ ness_bound10 u := by
  induction xs generalizing u with
  | nil => simp [ness_pathProb, ness_pathEnd]
  | cons v ys ih =>
      calc
        ness_pathProb ness_cycleKernel u (v :: ys) * ness_bound10 (ness_pathEnd u (v :: ys))
            = ness_cycleKernel u v *
                (ness_pathProb ness_cycleKernel v ys * ness_bound10 (ness_pathEnd v ys)) := by
              change (ness_cycleKernel u v * ness_pathProb ness_cycleKernel v ys) *
                  ness_bound10 (ness_pathEnd v ys) =
                ness_cycleKernel u v *
                  (ness_pathProb ness_cycleKernel v ys * ness_bound10 (ness_pathEnd v ys))
              ring
        _ ≤ ness_cycleKernel u v * ness_bound10 v :=
              mul_le_mul_of_nonneg_left (ih v) (ness_cycleKernel_pos u v).le
        _ ≤ ness_bound10 u := ness_cycleKernel_lyapunov u v

/-- **Strict Quasipotential Asymmetry Despite Uniform Stationary Measure (`ness_cycleKernel_quasipotential_asymm`):**
For every horizon `k ≥ 1`, `V_k(0, 1) < V_k(1, 0)` even though `pi 0 = pi 1 = 1/3`. -/
theorem ness_cycleKernel_quasipotential_asymm {k : ℕ} (hk : 1 ≤ k) :
    ness_quasipotential ness_cycleKernel k 0 1 <
      ness_quasipotential ness_cycleKernel k 1 0 := by
  have hMem01 : ([(1 : Fin 3)] : List (Fin 3)) ∈ ness_validPaths k (0 : Fin 3) 1 :=
    ness_single_step_mem_validPaths hk (0 : Fin 3) 1
  have hNe01 : (ness_validPaths k (0 : Fin 3) 1).Nonempty := ⟨[(1 : Fin 3)], hMem01⟩
  have hV01Le : ness_quasipotential ness_cycleKernel k 0 1 ≤ -Real.log (1 / 4) := by
    unfold ness_quasipotential
    rw [dif_pos hNe01]
    have hLe := Finset.inf'_le (ness_pathAction ness_cycleKernel 0) hMem01
    have hAct : ness_pathAction ness_cycleKernel 0 [(1 : Fin 3)] = -Real.log (1 / 4) := by
      have hK01 : ness_cycleKernel 0 1 = 1 / 4 := by
        dsimp only [ness_cycleKernel]
        norm_num
      unfold ness_pathAction ness_edgeAction
      rw [hK01]
      simp [ness_pathAction]
    linarith
  have hNe10 : (ness_validPaths k (1 : Fin 3) 0).Nonempty :=
    ness_validPaths_nonempty_of_one_le hk (1 : Fin 3) 0
  have hLower10 : ∀ xs ∈ ness_validPaths k (1 : Fin 3) 0,
      -Real.log (3 / 16) ≤ ness_pathAction ness_cycleKernel 1 xs := by
    intro xs hxs
    have hEnd : ness_pathEnd (1 : Fin 3) xs = 0 := ((ness_mem_validPaths_iff k (1 : Fin 3) 0 xs).mp hxs).2
    have hProbLe := ness_pathProb_cycleKernel_bound 1 xs
    rw [hEnd] at hProbLe
    simp only [ness_bound10] at hProbLe
    norm_num at hProbLe
    rw [ness_pathProb_eq_exp_neg_action (ness_pathPos_of_all_pos ness_cycleKernel_pos 1 xs)] at hProbLe
    have hExp : Real.exp (-ness_pathAction ness_cycleKernel 1 xs) ≤ Real.exp (Real.log (3 / 16)) := by
      rw [Real.exp_log (by norm_num)]
      exact hProbLe
    have hLog := Real.exp_le_exp.mp hExp
    linarith
  have hV10Ge : -Real.log (3 / 16) ≤ ness_quasipotential ness_cycleKernel k 1 0 := by
    unfold ness_quasipotential
    rw [dif_pos hNe10]
    exact Finset.le_inf' hNe10 _ hLower10
  have hLogGap : Real.log (3 / 16) < Real.log (1 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- Lyapunov bound for `A = (P + P*)/2` verifying every path `0 → 1` has probability `≤ 1/6`. -/
noncomputable def ness_boundA01 (u : Fin 3) : ℝ :=
  if u.val = 0 then 1 / 6 else if u.val = 1 then 1 else 2 / 3

theorem ness_addRev_cycleKernel_pos (u v : Fin 3) :
    0 < ness_addRev ness_cycleKernel ness_uniformPi u v := by
  have hAdj := ness_adjoint_pos ness_uniformPi_pos ness_cycleKernel_pos u v
  unfold ness_addRev
  exact div_pos (add_pos (ness_cycleKernel_pos u v) hAdj) (by norm_num)

theorem ness_addRev_cycleKernel_lyapunov (u v : Fin 3) :
    ness_addRev ness_cycleKernel ness_uniformPi u v * ness_boundA01 v ≤ ness_boundA01 u := by
  fin_cases u <;> fin_cases v <;>
    (dsimp only [ness_addRev, ness_adjoint, ness_uniformPi, ness_cycleKernel, ness_boundA01]; norm_num)

theorem ness_pathProb_addRev_bound (u : Fin 3) (xs : List (Fin 3)) :
    ness_pathProb (ness_addRev ness_cycleKernel ness_uniformPi) u xs *
      ness_boundA01 (ness_pathEnd u xs) ≤ ness_boundA01 u := by
  induction xs generalizing u with
  | nil => simp [ness_pathProb, ness_pathEnd]
  | cons v ys ih =>
      calc
        ness_pathProb (ness_addRev ness_cycleKernel ness_uniformPi) u (v :: ys) *
            ness_boundA01 (ness_pathEnd u (v :: ys))
            = ness_addRev ness_cycleKernel ness_uniformPi u v *
                (ness_pathProb (ness_addRev ness_cycleKernel ness_uniformPi) v ys *
                  ness_boundA01 (ness_pathEnd v ys)) := by
              change (ness_addRev ness_cycleKernel ness_uniformPi u v *
                    ness_pathProb (ness_addRev ness_cycleKernel ness_uniformPi) v ys) *
                  ness_boundA01 (ness_pathEnd v ys) =
                ness_addRev ness_cycleKernel ness_uniformPi u v *
                  (ness_pathProb (ness_addRev ness_cycleKernel ness_uniformPi) v ys *
                    ness_boundA01 (ness_pathEnd v ys))
              ring
        _ ≤ ness_addRev ness_cycleKernel ness_uniformPi u v * ness_boundA01 v :=
              mul_le_mul_of_nonneg_left (ih v) (ness_addRev_cycleKernel_pos u v).le
        _ ≤ ness_boundA01 u := ness_addRev_cycleKernel_lyapunov u v

/-- **Transport Acceleration Over Reversible Symmetrization (`ness_cycleKernel_transport_beats_addRev`):**
`P` achieves strictly smaller quasipotential action `V_P(k, 0, 1) < V_A(k, 0, 1)` than `A = (P + P*)/2`. -/
theorem ness_cycleKernel_transport_beats_addRev {k : ℕ} (hk : 1 ≤ k) :
    ness_quasipotential ness_cycleKernel k 0 1 <
      ness_quasipotential (ness_addRev ness_cycleKernel ness_uniformPi) k 0 1 := by
  let A := ness_addRev ness_cycleKernel ness_uniformPi
  have hMem01 : ([(1 : Fin 3)] : List (Fin 3)) ∈ ness_validPaths k (0 : Fin 3) 1 :=
    ness_single_step_mem_validPaths hk (0 : Fin 3) 1
  have hNe01 : (ness_validPaths k (0 : Fin 3) 1).Nonempty := ⟨[(1 : Fin 3)], hMem01⟩
  have hVP : ness_quasipotential ness_cycleKernel k 0 1 ≤ -Real.log (1 / 4) := by
    unfold ness_quasipotential
    rw [dif_pos hNe01]
    have hLe := Finset.inf'_le (ness_pathAction ness_cycleKernel 0) hMem01
    have hAct : ness_pathAction ness_cycleKernel 0 [(1 : Fin 3)] = -Real.log (1 / 4) := by
      have hK01 : ness_cycleKernel 0 1 = 1 / 4 := by
        dsimp only [ness_cycleKernel]
        norm_num
      unfold ness_pathAction ness_edgeAction
      rw [hK01]
      simp [ness_pathAction]
    linarith
  have hVA : -Real.log (1 / 6) ≤ ness_quasipotential A k 0 1 := by
    unfold ness_quasipotential
    rw [dif_pos hNe01]
    refine Finset.le_inf' hNe01 _ fun xs hxs => ?_
    have hEnd : ness_pathEnd (0 : Fin 3) xs = 1 := ((ness_mem_validPaths_iff k (0 : Fin 3) 1 xs).mp hxs).2
    have hProbLe := ness_pathProb_addRev_bound 0 xs
    rw [hEnd] at hProbLe
    simp only [ness_boundA01] at hProbLe
    norm_num at hProbLe
    rw [ness_pathProb_eq_exp_neg_action (ness_pathPos_of_all_pos ness_addRev_cycleKernel_pos 0 xs)] at hProbLe
    have hExp : Real.exp (-ness_pathAction A 0 xs) ≤ Real.exp (Real.log (1 / 6)) := by
      rw [Real.exp_log (by norm_num)]
      exact hProbLe
    have hLog := Real.exp_le_exp.mp hExp
    linarith
  have hLogGap : Real.log (1 / 6) < Real.log (1 / 4) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

theorem ness_matMul_cycleKernel_eval (i j : Fin 3) :
    ness_matMul ness_cycleKernel ness_cycleKernel i j = if i.val = j.val then 35 / 72 else 37 / 144 := by
  unfold ness_matMul
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> (dsimp only [ness_cycleKernel]; norm_num)

theorem ness_matMul_addRev_eval (i j : Fin 3) :
    ness_matMul (ness_addRev ness_cycleKernel ness_uniformPi)
        (ness_addRev ness_cycleKernel ness_uniformPi) i j =
      if i.val = j.val then 1 / 2 else 1 / 4 := by
  unfold ness_matMul ness_addRev ness_adjoint ness_uniformPi
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> (dsimp only [ness_cycleKernel]; norm_num)

/-- Exact two-step spectral eigenvalues on the mean-zero subspace:
`P^2 f = (11/48) f` whereas `A^2 f = (1/4) f = (12/48) f`. -/
theorem ness_cycleKernel_twoStep_eigen_eq (f : Fin 3 → ℝ) (hf : ∑ i : Fin 3, f i = 0) :
    (∀ i : Fin 3, ness_apply (ness_matMul ness_cycleKernel ness_cycleKernel) f i = (11 / 48 : ℝ) * f i) ∧
      (∀ i : Fin 3,
        ness_apply (ness_matMul (ness_addRev ness_cycleKernel ness_uniformPi)
          (ness_addRev ness_cycleKernel ness_uniformPi)) f i = (1 / 4 : ℝ) * f i) := by
  rw [Fin.sum_univ_three] at hf
  refine ⟨fun i => ?_, fun i => ?_⟩
  · unfold ness_apply
    rw [Fin.sum_univ_three]
    simp only [ness_matMul_cycleKernel_eval]
    rcases i with ⟨iv, hiv⟩
    interval_cases iv
    · rw [show (⟨0, hiv⟩ : Fin 3) = 0 from rfl]; norm_num; linarith
    · rw [show (⟨1, hiv⟩ : Fin 3) = 1 from rfl]; norm_num; linarith
    · rw [show (⟨2, hiv⟩ : Fin 3) = 2 from rfl]; norm_num; linarith
  · unfold ness_apply
    rw [Fin.sum_univ_three]
    simp only [ness_matMul_addRev_eval]
    rcases i with ⟨iv, hiv⟩
    interval_cases iv
    · rw [show (⟨0, hiv⟩ : Fin 3) = 0 from rfl]; norm_num; linarith
    · rw [show (⟨1, hiv⟩ : Fin 3) = 1 from rfl]; norm_num; linarith
    · rw [show (⟨2, hiv⟩ : Fin 3) = 2 from rfl]; norm_num; linarith

/-- **Strict Spectral Contraction Acceleration (`ness_cycleKernel_spectral_accel`):**
For every non-constant mean-zero observable `f`, `Var_pi(P^2 f) < Var_pi(A^2 f)`. -/
theorem ness_cycleKernel_spectral_accel (f : Fin 3 → ℝ) (hf : ∑ i : Fin 3, f i = 0)
    (hVar : 0 < ness_var ness_uniformPi f) :
    ness_var ness_uniformPi (ness_apply (ness_matMul ness_cycleKernel ness_cycleKernel) f) <
      ness_var ness_uniformPi (ness_apply
        (ness_matMul (ness_addRev ness_cycleKernel ness_uniformPi)
          (ness_addRev ness_cycleKernel ness_uniformPi)) f) := by
  have hEig := ness_cycleKernel_twoStep_eigen_eq f hf
  have hMeanZero : ness_mean ness_uniformPi f = 0 := by
    unfold ness_mean ness_uniformPi
    rw [← Finset.mul_sum, hf, mul_zero]
  have hVarScale : ∀ (c : ℝ) (g : Fin 3 → ℝ), (∀ i, g i = c * f i) →
      ness_var ness_uniformPi g = c ^ 2 * ness_var ness_uniformPi f := by
    intro c g hg
    have hMeanG : ness_mean ness_uniformPi g = 0 := by
      unfold ness_mean
      have hEq : ∑ i : Fin 3, ness_uniformPi i * g i = c * ness_mean ness_uniformPi f := by
        unfold ness_mean
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [hg i]; ring
      rw [hEq, hMeanZero, mul_zero]
    have hInnG : ness_inner ness_uniformPi g g = c ^ 2 * ness_inner ness_uniformPi f f := by
      unfold ness_inner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [hg i]; ring
    unfold ness_var
    rw [hMeanG, hInnG, hMeanZero]
    ring
  rw [hVarScale (11 / 48) _ hEig.1, hVarScale (1 / 4) _ hEig.2]
  have hCoeff : ((11 / 48 : ℝ) ^ 2) < ((1 / 4 : ℝ) ^ 2) := by norm_num
  exact mul_lt_mul_of_pos_right hCoeff hVar

/-- Mean-zero non-constant test observable on `Fin 3`. -/
def ness_witnessMode (i : Fin 3) : ℝ :=
  if i.val = 0 then 2 else -1

theorem ness_cycleKernel_witness_mode_var :
    (∑ i : Fin 3, ness_witnessMode i = 0) ∧ 0 < ness_var ness_uniformPi ness_witnessMode := by
  have hSum : ∑ i : Fin 3, ness_witnessMode i = 0 := by
    rw [Fin.sum_univ_three]
    dsimp only [ness_witnessMode]
    norm_num
  have hVar : 0 < ness_var ness_uniformPi ness_witnessMode := by
    unfold ness_var ness_inner ness_mean ness_uniformPi
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp only [ness_witnessMode]
    norm_num
  exact ⟨hSum, hVar⟩

/-! ## Section 5: Dual Boundaries (`验 ⊭`, `独 ⊭`) & Master Theorem -/

/-- Finite prefix of a `Fin 3` Markov-kernel trajectory over steps `0 .. T - 1`. -/
def ness_kernelPrefix (T : ℕ) (tr : ℕ → Fin 3 → Fin 3 → ℝ) : List (Fin 3 → Fin 3 → ℝ) :=
  (List.range T).map tr

/-- Eternal non-equilibrium driving: strictly positive entropy production at every step `t`. -/
def ness_eternalActiveNESS (tr : ℕ → Fin 3 → Fin 3 → ℝ) : Prop :=
  ∀ t : ℕ, 0 < ness_entropyProd (tr t) ness_uniformPi

noncomputable def ness_foreverDrivenTrace (_ : ℕ) : Fin 3 → Fin 3 → ℝ :=
  ness_cycleKernel

noncomputable def ness_postHorizonEquilibriumTrace (T t : ℕ) : Fin 3 → Fin 3 → ℝ :=
  if t < T then ness_cycleKernel else ness_addRev ness_cycleKernel ness_uniformPi

/-- **`验 ⊭` (`ness_finite_prefix_wall`):**
Passing finite kernel prefixes up to any horizon `T` never certifies eternal non-equilibrium
dissipation against post-horizon equilibration to detailed balance (`FinitePrefixFirewall`). -/
theorem ness_finite_prefix_wall (T : ℕ)
    (cert : (ℕ → Fin 3 → Fin 3 → ℝ) → Prop)
    (hClosed : Kernel.Modal.Closed
      (fun a b => ness_kernelPrefix T a = ness_kernelPrefix T b) cert) :
    ¬ ((∀ tr, ness_eternalActiveNESS tr → cert tr) ∧
        (∀ tr, cert tr → ness_eternalActiveNESS tr)) := by
  have hAgree :
      ness_kernelPrefix T ness_foreverDrivenTrace =
        ness_kernelPrefix T (ness_postHorizonEquilibriumTrace T) := by
    unfold ness_kernelPrefix
    apply List.map_congr_left
    intro t ht
    have hLt : t < T := List.mem_range.mp ht
    simp [ness_foreverDrivenTrace, ness_postHorizonEquilibriumTrace, hLt]
  have hYes : ness_eternalActiveNESS ness_foreverDrivenTrace := by
    intro _
    exact ness_cycleKernel_entropyProd_pos
  have hNo : ¬ ness_eternalActiveNESS (ness_postHorizonEquilibriumTrace T) := by
    intro hAll
    have hAtT := hAll T
    have hEqA : ness_postHorizonEquilibriumTrace T T =
        ness_addRev ness_cycleKernel ness_uniformPi := by
      simp [ness_postHorizonEquilibriumTrace]
    rw [hEqA] at hAtT
    have hSigmaZero :
        ness_entropyProd (ness_addRev ness_cycleKernel ness_uniformPi) ness_uniformPi = 0 := by
      refine (ness_entropyProd_eq_zero_iff ?_ ?_).mpr ?_
      · intro i j
        exact (ness_flux_pos ness_uniformPi_pos ness_addRev_cycleKernel_pos i j).le
      · intro i j
        exact ⟨fun _ => ness_flux_pos ness_uniformPi_pos ness_addRev_cycleKernel_pos j i,
          fun _ => ness_flux_pos ness_uniformPi_pos ness_addRev_cycleKernel_pos i j⟩
      · intro i j
        exact ness_addRev_detailed_balance (fun u => (ness_uniformPi_pos u).ne') i j
    linarith
  exact (FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => ness_kernelPrefix T a = ness_kernelPrefix T b)
    hAgree hYes hNo cert hClosed).2.2

/-- **`独 ⊭` (`ness_evaluative_nonentailment`):**
Non-equilibrium steady-state dynamics (positive entropy production, sustained probability current,
and directional quasipotential asymmetry) never entails normative concern toward an uncoupled
outsider (`Becoming.EvaluativeIndependence.Independent` / `Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem ness_evaluative_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d₀ : Dyn) (Target : Bool → Prop),
      Becoming.EvaluativeIndependence.Independent dynLaw ∧
        dynLaw d₀ false ∧
        ¬ Target false ∧
        Target true ∧
        (∀ care, dynLaw d₀ care →
          0 < ness_entropyProd ness_cycleKernel ness_uniformPi ∧
          ness_currObs ness_cycleKernel ness_uniformPi ness_cycleObs ≠ 0 ∧
          ness_quasipotential ness_cycleKernel 1 0 1 <
            ness_quasipotential ness_cycleKernel 1 1 0) ∧
        ¬ (∀ d' care, dynLaw d' care → Target care) := by
  let Dyn := (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ)
  let dynLaw : Dyn → Bool → Prop := fun (P, pi) _ =>
    (∀ i, ∑ j : Fin 3, P i j = 1) ∧
      (∀ j, ∑ i : Fin 3, pi i * P i j = pi j) ∧
      (∀ i, 0 < pi i) ∧
      (∀ i j, 0 < P i j) ∧
      0 < ness_entropyProd P pi ∧
      ness_quasipotential P 1 0 1 < ness_quasipotential P 1 1 0
  let d₀ : Dyn := (ness_cycleKernel, ness_uniformPi)
  let Target : Bool → Prop := fun care => care = true
  have hd₀ : dynLaw d₀ false :=
    ⟨ness_cycleKernel_row_sum, ness_cycleKernel_stationary, ness_uniformPi_pos,
      ness_cycleKernel_pos, ness_cycleKernel_entropyProd_pos,
      ness_cycleKernel_quasipotential_asymm le_rfl⟩
  have hInd : Becoming.EvaluativeIndependence.Independent dynLaw := fun _ _ _ h => h
  have hSpec : ∀ care, dynLaw d₀ care →
      0 < ness_entropyProd ness_cycleKernel ness_uniformPi ∧
      ness_currObs ness_cycleKernel ness_uniformPi ness_cycleObs ≠ 0 ∧
      ness_quasipotential ness_cycleKernel 1 0 1 <
        ness_quasipotential ness_cycleKernel 1 1 0 := by
    intro _ _
    refine ⟨ness_cycleKernel_entropyProd_pos, ?_, ness_cycleKernel_quasipotential_asymm le_rfl⟩
    rw [ness_cycleKernel_currObs_eq]
    norm_num
  have hNoEnt : ¬ (∀ d' care, dynLaw d' care → Target care) :=
    Kernel.Modal.ParamIndep.cannot_entail (law := dynLaw) hInd (d := d₀) (v := false) hd₀
      (v₀ := false) Bool.noConfusion
  exact ⟨Dyn, dynLaw, d₀, Target, hInd, hd₀, Bool.noConfusion, rfl, hSpec, hNoEnt⟩

/-- Named `Prop` master witness packaging all five NESS / TUR / Quasipotential pillars. -/
structure ness_MasterWitness
    (V : Type*) [Fintype V]
    (P : V → V → ℝ) (pi : V → ℝ) (d : V → V → ℝ) : Prop where
  flux_decomp : ∀ i j, ness_flux P pi i j = ness_symFlux P pi i j + ness_curr P pi i j
  kirchhoff : ∀ i, ∑ j : V, ness_curr P pi i j = 0
  addRev_stationary : ∀ j, ∑ i : V, pi i * ness_addRev P pi i j = pi j
  skewPart_orthog : ∀ f : V → ℝ, ness_inner pi f (ness_apply (ness_skewPart P pi) f) = 0
  dirichlet_invariance : ∀ f : V → ℝ, ness_dirichlet (ness_addRev P pi) pi f = ness_dirichlet P pi f
  multRev_var_identity : ∀ f : V → ℝ,
    ness_var pi f - ness_var pi (ness_apply P f) = ness_dirichlet (ness_multRev P pi) pi f
  entropyProd_nonneg : 0 ≤ ness_entropyProd P pi
  entropyProd_zero_iff_db :
    ness_entropyProd P pi = 0 ↔ ∀ i j, ness_flux P pi i j = ness_flux P pi j i
  tur_bound : 2 * (ness_currObs P pi d) ^ 2 ≤ ness_activity P pi d * ness_entropyProd P pi
  quasipotential_triangle : ∀ k₁ k₂ : ℕ, ∀ x y z : V, 1 ≤ k₁ → 1 ≤ k₂ →
    ness_quasipotential P (k₁ + k₂) x z ≤
      ness_quasipotential P k₁ x y + ness_quasipotential P k₂ y z
  finite_prefix_wall : ∀ (T : ℕ) (cert : (ℕ → Fin 3 → Fin 3 → ℝ) → Prop),
    Kernel.Modal.Closed (fun a b => ness_kernelPrefix T a = ness_kernelPrefix T b) cert →
    ¬ ((∀ tr, ness_eternalActiveNESS tr → cert tr) ∧
        (∀ tr, cert tr → ness_eternalActiveNESS tr))
  evaluative_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d₀ : Dyn) (Target : Bool → Prop),
      Becoming.EvaluativeIndependence.Independent dynLaw ∧ dynLaw d₀ false ∧
        ¬ Target false ∧ Target true ∧ ¬ (∀ d' care, dynLaw d' care → Target care)

/-- **Master Theorem (`nonequilibrium_flow_quasipotential_master`):**
Constructs `ness_MasterWitness V P pi d` from first principles for any finite positive Markov
kernel `P` with positive stationary measure `pi` and edge observable `d`. -/
theorem nonequilibrium_flow_quasipotential_master
    {V : Type*} [Fintype V]
    {P : V → V → ℝ} {pi : V → ℝ} (d : V → V → ℝ)
    (hRow : ∀ i, ∑ j : V, P i j = 1)
    (hStat : ∀ j, ∑ i : V, pi i * P i j = pi j)
    (hPiPos : ∀ i, 0 < pi i)
    (hPPos : ∀ i j, 0 < P i j) :
    ness_MasterWitness V P pi d where
  flux_decomp := ness_flux_decomp P pi
  kirchhoff := ness_kirchhoff_conservation hRow hStat
  addRev_stationary := ness_addRev_stationary (fun i => (hPiPos i).ne') hRow hStat
  skewPart_orthog := ness_skewPart_inner_zero (fun i => (hPiPos i).ne')
  dirichlet_invariance := ness_dirichlet_addRev_eq (fun i => (hPiPos i).ne')
  multRev_var_identity := ness_var_step_identity (fun i => (hPiPos i).ne') hRow hStat
  entropyProd_nonneg := ness_entropyProd_nonneg P pi
  entropyProd_zero_iff_db := ness_entropyProd_eq_zero_iff
    (fun i j => (ness_flux_pos hPiPos hPPos i j).le)
    (fun i j => ⟨fun _ => ness_flux_pos hPiPos hPPos j i,
      fun _ => ness_flux_pos hPiPos hPPos i j⟩)
  tur_bound := ness_tur_bound
    (fun i j => (ness_flux_pos hPiPos hPPos i j).le)
    (fun i j => ⟨fun _ => ness_flux_pos hPiPos hPPos j i,
      fun _ => ness_flux_pos hPiPos hPPos i j⟩)
    d
  quasipotential_triangle := fun _ _ _ _ _ hk₁ hk₂ =>
    ness_quasipotential_triangle P
      (ness_validPaths_nonempty_of_one_le hk₁ _ _)
      (ness_validPaths_nonempty_of_one_le hk₂ _ _)
  finite_prefix_wall := ness_finite_prefix_wall
  evaluative_nonentailment := by
    obtain ⟨Dyn, dynLaw, d₀, Target, hInd, hd₀, hF, hT, _, hNoEnt⟩ :=
      ness_evaluative_nonentailment
    exact ⟨Dyn, dynLaw, d₀, Target, hInd, hd₀, hF, hT, hNoEnt⟩

/-- Concrete `Fin 3` driven-cycle witness structure combining `ness_MasterWitness` with strict
dissipation, non-zero current, directional quasipotential asymmetry, and transport/spectral acceleration. -/
structure ness_Fin3Witness : Prop where
  master : ness_MasterWitness (Fin 3) ness_cycleKernel ness_uniformPi ness_cycleObs
  entropyProd_pos : 0 < ness_entropyProd ness_cycleKernel ness_uniformPi
  currObs_nonzero : ness_currObs ness_cycleKernel ness_uniformPi ness_cycleObs ≠ 0
  quasipotential_asymm : ∀ k : ℕ, 1 ≤ k →
    ness_quasipotential ness_cycleKernel k 0 1 <
      ness_quasipotential ness_cycleKernel k 1 0
  transport_accel : ∀ k : ℕ, 1 ≤ k →
    ness_quasipotential ness_cycleKernel k 0 1 <
      ness_quasipotential (ness_addRev ness_cycleKernel ness_uniformPi) k 0 1
  spectral_accel :
    ness_var ness_uniformPi
      (ness_apply (ness_matMul ness_cycleKernel ness_cycleKernel) ness_witnessMode) <
    ness_var ness_uniformPi
      (ness_apply
        (ness_matMul (ness_addRev ness_cycleKernel ness_uniformPi)
          (ness_addRev ness_cycleKernel ness_uniformPi)) ness_witnessMode)

/-- Non-vacuous concrete `Fin 3` instantiation of `ness_Fin3Witness`. -/
theorem ness_fin3_master_witness : ness_Fin3Witness where
  master := nonequilibrium_flow_quasipotential_master ness_cycleObs
    ness_cycleKernel_row_sum ness_cycleKernel_stationary ness_uniformPi_pos ness_cycleKernel_pos
  entropyProd_pos := ness_cycleKernel_entropyProd_pos
  currObs_nonzero := by
    rw [ness_cycleKernel_currObs_eq]
    norm_num
  quasipotential_asymm := fun _ hk => ness_cycleKernel_quasipotential_asymm hk
  transport_accel := fun _ hk => ness_cycleKernel_transport_beats_addRev hk
  spectral_accel := ness_cycleKernel_spectral_accel ness_witnessMode
    ness_cycleKernel_witness_mode_var.1 ness_cycleKernel_witness_mode_var.2

end Item12ScopePhaseBoundary.NonEquilibriumFlowAndQuasipotential
