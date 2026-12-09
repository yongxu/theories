import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence

/-!
# Continuous-State Overdamped Langevin, Discrete Onsager-Machlup Action, & Non-Convex SGD (`Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD`)

Row `IT12I`, Pillar 2. `L2` Mathlib Std-3 module (`{propext, Classical.choice, Quot.sound}`).

Formalizes continuous-state overdamped Langevin dynamics and non-convex stochastic gradient descent
over `Fin d → ℝ` using finite-sum geometry without measure-theory overhead:
1. **Discrete Onsager-Machlup Action & Exact Gaussian Path Change-of-Measure (Discrete Girsanov):**
   - Euclidean inner product `langevin_dot`, squared norm `langevin_normSq`, and `L`-smooth potential
     `SmoothPotential d` (`U(y) ≤ U(x) + ⟨∇U(x), y - x⟩ + (L/2) ‖y - x‖²`).
   - Discrete Onsager-Machlup step action `langevin_omStep`, trajectory action `langevin_omAction`,
     Gaussian transition weight `langevin_stepWeight`, and path density `langevin_pathWeight`.
   - Exact path density ratio identity (`langevin_girsanov_path_ratio`):
     `pathWeight(P, γ) / pathWeight(P', γ') = exp (-(OM(P, γ) - OM(P', γ')) / T)`.
   - Exact continuous-state uphill barrier lower bound (`langevin_omAction_ge_potential_diff_sub_quad`,
     `langevin_omAction_uphill_barrier_bound`, `langevin_omAction_uphill_barrier_lower`) with explicit
     `O(L * η)` discretization residual.
2. **Non-Convex Descent & Local PL Contraction to Noise Ball:**
   - Exact deterministic `L`-smooth descent for `0 ≤ η ≤ 1 / L` (`sgd_deterministic_descent`).
   - Exact one-step expected descent under finite-support zero-mean perturbations averaged over
     sign-flip pairs `± ξ` (`sgd_expected_descent`):
     `avgU_next ≤ U(x) - (η/2) ‖∇U(x)‖² + (L/2)(2 η T) E[‖ξ‖²]`.
   - Local Polyak-Łojasiewicz (`(1/2) ‖∇U(x)‖² ≥ μ (U(x) - U*)`) contraction on any step-invariant
     basin (`sgd_pl_geometric_noise_ball`, `sgd_pl_noise_ball_bound`, `sgd_pl_isotropic_noise_ball`)
     converging geometrically to the stationary noise ball `L * T * d / μ`.
3. **Strict Saddle Escape vs. Deterministic Trapping:**
   - Formalizes strict saddle `StrictSaddleEnvelope` (`∇U(x_s) = 0`, unstable unit direction `v`,
     negative curvature `-γ < 0` on `|α| ≤ R_sad`).
   - Deterministic GD initialized at `x_s` stays trapped at `U(x_s)` for all `t`
     (`sgd_gdIter_stationary_trapped`).
   - Perturbations of size `σ` along `± v` amplify by `(1 + η γ)^t` (`sgd_saddle_gd_amplifies`) and
     drop `U` strictly below `U(x_s) - Δ_escape` in finite steps (`sgd_saddle_finite_step_escape`).
4. **Multi-Channel Log-Barrier Veto Potential & Two-Sided Living Window / `WALL_LANGEVIN_EOS`:**
   - Multi-channel barrier `sgd_vetoPotential(x) = J_task(x) - ∑ c, w_c log (m_c(x) - floor_c)` on
     the feasible region `{x | ∀ c, floor_c < m_c(x)}`, proving the sublevel viability certificate
     `sgd_veto_sublevel_viability` (`U_veto(x) ≤ C → ∀ c, floor_c + δ(C) ≤ m_c(x)`).
   - Edge-of-Stability Overshoot Wall (`WALL_LANGEVIN_EOS`, `langevin_eos_overshoot_wall`): on
     `U(x) = (L/2) x²`, `0 < η < 2/L` contracts geometrically (`|1 - η L| < 1`), whereas `η > 2/L`
     strictly diverges as `|1 - η L|^t |x₀|` and breaches any finite floor.
   - Concrete two-sided living temperature window `(T_min, T_max)` witness
     (`langevin_concrete_living_window_witness`): `T > T_min` escapes the strict saddle while
     `T < T_max` keeps the PL noise ball strictly inside the viable barrier sublevel.
5. **Dual Permanent Boundaries (`验 ⊭`, `独 ⊭`) & Named `Prop` Master Witness:**
   - `langevin_finite_prefix_noncertification` (`验 ⊭` via `Becoming.FinitePrefixFirewall`).
   - `langevin_paramIndep_nonentailment` (`独 ⊭` via `Becoming.EvaluativeIndependence.Independent`
     and `Kernel.Modal.ParamIndep.cannot_entail`).
   - `LangevinSGDPhaseBoundaryWitness`, `continuous_langevin_nonconvex_sgd_master`, and concrete
     instantiation `langevin_concrete_living_window_master_witness`.

## Limitations & Failure Walls
- All theorems hold inside explicit `L`-smooth finite-dimensional Euclidean potentials, finite-support
  sign-flip noise ensembles, local Polyak-Łojasiewicz basins, and log-barrier models; empirical
  correspondence with real neural network loss landscapes or deployed systems lies outside these
  formal proofs (Rule 2 correspondence boundary).
- Edge-of-Stability Overshoot Wall (`WALL_LANGEVIN_EOS`): step sizes `η > 2 / L` on quadratic modes
  diverge exponentially and breach any finite safety floor.
- Finite passing trajectory prefixes never certify eternal barrier viability (`验 ⊭`), and living
  temperature-window dynamics never entail normative care toward uncoupled one-way outsiders (`独 ⊭`).
-/

set_option genInjectivity false

namespace Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD

open scoped BigOperators
open Becoming
open Becoming.Kernel.Modal

/-! ## Section 1: Euclidean Geometry, Discrete Onsager-Machlup Action, & Discrete Girsanov -/

/-- Euclidean inner product on `Fin d → ℝ`. -/
def langevin_dot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

/-- Euclidean squared norm on `Fin d → ℝ`. -/
def langevin_normSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

/-- Coordinate-wise vector addition on `Fin d → ℝ`. -/
def langevin_vecAdd {d : ℕ} (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun i => x i + y i

/-- Coordinate-wise vector subtraction on `Fin d → ℝ`. -/
def langevin_vecSub {d : ℕ} (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun i => x i - y i

/-- Coordinate-wise vector negation on `Fin d → ℝ`. -/
def langevin_vecNeg {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => -x i

/-- Coordinate-wise scalar multiplication on `Fin d → ℝ`. -/
def langevin_vecSmul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => c * x i

theorem langevin_dot_comm {d : ℕ} (x y : Fin d → ℝ) :
    langevin_dot x y = langevin_dot y x := by
  unfold langevin_dot
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem langevin_dot_self {d : ℕ} (x : Fin d → ℝ) :
    langevin_dot x x = langevin_normSq x := by
  unfold langevin_dot langevin_normSq
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem langevin_normSq_nonneg {d : ℕ} (x : Fin d → ℝ) :
    0 ≤ langevin_normSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem langevin_dot_add_right {d : ℕ} (x y z : Fin d → ℝ) :
    langevin_dot x (langevin_vecAdd y z) = langevin_dot x y + langevin_dot x z := by
  unfold langevin_dot langevin_vecAdd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem langevin_dot_sub_right {d : ℕ} (x y z : Fin d → ℝ) :
    langevin_dot x (langevin_vecSub y z) = langevin_dot x y - langevin_dot x z := by
  unfold langevin_dot langevin_vecSub
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem langevin_dot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    langevin_dot (langevin_vecSmul c x) y = c * langevin_dot x y := by
  unfold langevin_dot langevin_vecSmul
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem langevin_dot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    langevin_dot x (langevin_vecSmul c y) = c * langevin_dot x y := by
  rw [langevin_dot_comm, langevin_dot_smul_left, langevin_dot_comm]

theorem langevin_dot_neg_right {d : ℕ} (x y : Fin d → ℝ) :
    langevin_dot x (langevin_vecNeg y) = -langevin_dot x y := by
  unfold langevin_dot langevin_vecNeg
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem langevin_normSq_neg {d : ℕ} (x : Fin d → ℝ) :
    langevin_normSq (langevin_vecNeg x) = langevin_normSq x := by
  unfold langevin_normSq langevin_vecNeg
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem langevin_normSq_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    langevin_normSq (langevin_vecSmul c x) = c ^ 2 * langevin_normSq x := by
  unfold langevin_normSq langevin_vecSmul
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem langevin_normSq_add {d : ℕ} (x y : Fin d → ℝ) :
    langevin_normSq (langevin_vecAdd x y) =
      langevin_normSq x + 2 * langevin_dot x y + langevin_normSq y := by
  unfold langevin_normSq langevin_vecAdd langevin_dot
  have hSplit :
      ∑ i : Fin d, (x i + y i) ^ 2 =
        ∑ i : Fin d, ((x i) ^ 2 + 2 * (x i * y i) + (y i) ^ 2) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hSplit, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem langevin_normSq_sub {d : ℕ} (x y : Fin d → ℝ) :
    langevin_normSq (langevin_vecSub x y) =
      langevin_normSq x - 2 * langevin_dot x y + langevin_normSq y := by
  unfold langevin_normSq langevin_vecSub langevin_dot
  have hSplit :
      ∑ i : Fin d, (x i - y i) ^ 2 =
        ∑ i : Fin d, (((x i) ^ 2 - 2 * (x i * y i)) + (y i) ^ 2) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hSplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

theorem langevin_normSq_parallelogram {d : ℕ} (x y : Fin d → ℝ) :
    (langevin_normSq (langevin_vecAdd x y) + langevin_normSq (langevin_vecSub x y)) / 2 =
      langevin_normSq x + langevin_normSq y := by
  rw [langevin_normSq_add, langevin_normSq_sub]
  ring

theorem langevin_normSq_sub_le_two_sum {d : ℕ} (x y : Fin d → ℝ) :
    langevin_normSq (langevin_vecSub x y) ≤
      2 * langevin_normSq x + 2 * langevin_normSq y := by
  have hAdd := langevin_normSq_nonneg (langevin_vecAdd x y)
  have hPar := langevin_normSq_parallelogram x y
  linarith

/-- `L`-smooth potential structure over `Fin d → ℝ`. -/
structure SmoothPotential (d : ℕ) where
  U : (Fin d → ℝ) → ℝ
  gradU : (Fin d → ℝ) → (Fin d → ℝ)
  L : ℝ
  L_pos : 0 < L
  smooth_upper : ∀ x y : Fin d → ℝ,
    U y ≤ U x + langevin_dot (gradU x) (langevin_vecSub y x) +
      (L / 2) * langevin_normSq (langevin_vecSub y x)

/-- Discrete Onsager-Machlup one-step action `‖(y - x) + η ∇U(x)‖² / (4 η)`. -/
noncomputable def langevin_omStep {d : ℕ} (P : SmoothPotential d) (eta : ℝ)
    (x y : Fin d → ℝ) : ℝ :=
  langevin_normSq (langevin_vecAdd (langevin_vecSub y x) (langevin_vecSmul eta (P.gradU x))) /
    (4 * eta)

/-- Discrete Onsager-Machlup trajectory action over `K` steps. -/
noncomputable def langevin_omAction {d : ℕ} (P : SmoothPotential d) (eta : ℝ)
    (gamma : ℕ → Fin d → ℝ) (K : ℕ) : ℝ :=
  ∑ k ∈ Finset.range K, langevin_omStep P eta (gamma k) (gamma (k + 1))

/-- Gaussian transition density weight `exp (-‖Δx + η ∇U(x)‖² / (4 η T))`. -/
noncomputable def langevin_stepWeight {d : ℕ} (P : SmoothPotential d) (eta T : ℝ)
    (x y : Fin d → ℝ) : ℝ :=
  Real.exp
    (-langevin_normSq (langevin_vecAdd (langevin_vecSub y x) (langevin_vecSmul eta (P.gradU x))) /
      (4 * eta * T))

/-- Gaussian trajectory weight over `K` transitions. -/
noncomputable def langevin_pathWeight {d : ℕ} (P : SmoothPotential d) (eta T : ℝ)
    (gamma : ℕ → Fin d → ℝ) (K : ℕ) : ℝ :=
  ∏ k ∈ Finset.range K, langevin_stepWeight P eta T (gamma k) (gamma (k + 1))

theorem langevin_omStep_nonneg {d : ℕ} (P : SmoothPotential d) {eta : ℝ} (hEta : 0 < eta)
    (x y : Fin d → ℝ) :
    0 ≤ langevin_omStep P eta x y :=
  div_nonneg (langevin_normSq_nonneg _) (by linarith)

theorem langevin_omAction_nonneg {d : ℕ} (P : SmoothPotential d) {eta : ℝ} (hEta : 0 < eta)
    (gamma : ℕ → Fin d → ℝ) (K : ℕ) :
    0 ≤ langevin_omAction P eta gamma K :=
  Finset.sum_nonneg fun k _ => langevin_omStep_nonneg P hEta (gamma k) (gamma (k + 1))

theorem langevin_stepWeight_eq_exp_omStep {d : ℕ} (P : SmoothPotential d) (eta T : ℝ)
    (x y : Fin d → ℝ) :
    langevin_stepWeight P eta T x y = Real.exp (-langevin_omStep P eta x y / T) := by
  unfold langevin_stepWeight langevin_omStep
  congr 1
  calc
    -langevin_normSq (langevin_vecAdd (langevin_vecSub y x) (langevin_vecSmul eta (P.gradU x))) /
        (4 * eta * T)
      = -(langevin_normSq
          (langevin_vecAdd (langevin_vecSub y x) (langevin_vecSmul eta (P.gradU x))) /
          (4 * eta * T)) := neg_div _ _
    _ = -((langevin_normSq
          (langevin_vecAdd (langevin_vecSub y x) (langevin_vecSmul eta (P.gradU x))) /
          (4 * eta)) / T) := by rw [div_div, mul_assoc]
    _ = -(langevin_normSq
          (langevin_vecAdd (langevin_vecSub y x) (langevin_vecSmul eta (P.gradU x))) /
          (4 * eta)) / T := (neg_div _ _).symm

theorem langevin_pathWeight_eq_exp_omAction {d : ℕ} (P : SmoothPotential d) (eta T : ℝ)
    (gamma : ℕ → Fin d → ℝ) :
    ∀ K : ℕ, langevin_pathWeight P eta T gamma K = Real.exp (-langevin_omAction P eta gamma K / T)
  | 0 => by
    unfold langevin_pathWeight langevin_omAction
    simp [Real.exp_zero]
  | k + 1 => by
    unfold langevin_pathWeight langevin_omAction
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hIH :
        ∏ j ∈ Finset.range k, langevin_stepWeight P eta T (gamma j) (gamma (j + 1)) =
          Real.exp
            (-(∑ j ∈ Finset.range k, langevin_omStep P eta (gamma j) (gamma (j + 1))) / T) :=
      langevin_pathWeight_eq_exp_omAction P eta T gamma k
    rw [hIH, langevin_stepWeight_eq_exp_omStep, ← Real.exp_add]
    congr 1
    ring

theorem langevin_pathWeight_pos {d : ℕ} (P : SmoothPotential d) (eta T : ℝ)
    (gamma : ℕ → Fin d → ℝ) (K : ℕ) :
    0 < langevin_pathWeight P eta T gamma K := by
  rw [langevin_pathWeight_eq_exp_omAction]
  exact Real.exp_pos _

/-- **Exact Discrete Girsanov Path Density Ratio (`langevin_girsanov_path_ratio`):**
The ratio of Gaussian transition weights across two potentials/trajectories equals
`exp (-(OM(P, γ) - OM(P', γ')) / T)`. -/
theorem langevin_girsanov_path_ratio {d : ℕ} (P P' : SmoothPotential d) (eta T : ℝ)
    (gamma gamma' : ℕ → Fin d → ℝ) (K : ℕ) :
    langevin_pathWeight P eta T gamma K / langevin_pathWeight P' eta T gamma' K =
      Real.exp (-(langevin_omAction P eta gamma K - langevin_omAction P' eta gamma' K) / T) := by
  rw [langevin_pathWeight_eq_exp_omAction, langevin_pathWeight_eq_exp_omAction, ← Real.exp_sub]
  congr 1
  ring

theorem langevin_girsanov_same_potential_ratio {d : ℕ} (P : SmoothPotential d) (eta T : ℝ)
    (gamma gamma' : ℕ → Fin d → ℝ) (K : ℕ) :
    langevin_pathWeight P eta T gamma K / langevin_pathWeight P eta T gamma' K =
      Real.exp (-(langevin_omAction P eta gamma K - langevin_omAction P eta gamma' K) / T) :=
  langevin_girsanov_path_ratio P P eta T gamma gamma' K

/-- Exact Onsager-Machlup reverse-action identity:
`OM_step(x, y) = ⟨∇U(x), y - x⟩ + ‖(y - x) - η ∇U(x)‖² / (4 η)`. -/
theorem langevin_omStep_eq_dot_add_reverse {d : ℕ} (P : SmoothPotential d) {eta : ℝ}
    (hEta : eta ≠ 0) (x y : Fin d → ℝ) :
    langevin_omStep P eta x y =
      langevin_dot (P.gradU x) (langevin_vecSub y x) +
        langevin_normSq (langevin_vecSub (langevin_vecSub y x) (langevin_vecSmul eta (P.gradU x))) /
          (4 * eta) := by
  unfold langevin_omStep
  rw [langevin_normSq_add,
    langevin_normSq_sub (langevin_vecSub y x) (langevin_vecSmul eta (P.gradU x)),
    langevin_dot_smul_right, langevin_dot_comm (langevin_vecSub y x) (P.gradU x)]
  field_simp [hEta]
  ring

theorem langevin_omStep_ge_dot {d : ℕ} (P : SmoothPotential d) {eta : ℝ} (hEta : 0 < eta)
    (x y : Fin d → ℝ) :
    langevin_dot (P.gradU x) (langevin_vecSub y x) ≤ langevin_omStep P eta x y := by
  rw [langevin_omStep_eq_dot_add_reverse P (ne_of_gt hEta)]
  have hRev : 0 ≤
      langevin_normSq (langevin_vecSub (langevin_vecSub y x) (langevin_vecSmul eta (P.gradU x))) /
        (4 * eta) :=
    div_nonneg (langevin_normSq_nonneg _) (by linarith)
  linarith

theorem langevin_sum_range_telescope (f : ℕ → ℝ) :
    ∀ K : ℕ, ∑ k ∈ Finset.range K, (f (k + 1) - f k) = f K - f 0
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, langevin_sum_range_telescope f k]
    ring

/-- **Uphill Action Lower Bound (Exact Quadratic Residual):**
Climbing from `γ(0)` to `γ(K)` requires action at least `U(γ(K)) - U(γ(0))` minus the
`L`-smoothness quadratic discretization correction. -/
theorem langevin_omAction_ge_potential_diff_sub_quad {d : ℕ} (P : SmoothPotential d) {eta : ℝ}
    (hEta : 0 < eta) (gamma : ℕ → Fin d → ℝ) (K : ℕ) :
    P.U (gamma K) - P.U (gamma 0) -
        (P.L / 2) * ∑ k ∈ Finset.range K,
          langevin_normSq (langevin_vecSub (gamma (k + 1)) (gamma k)) ≤
      langevin_omAction P eta gamma K := by
  have hStep : ∀ k : ℕ,
      P.U (gamma (k + 1)) - P.U (gamma k) -
          (P.L / 2) * langevin_normSq (langevin_vecSub (gamma (k + 1)) (gamma k)) ≤
        langevin_omStep P eta (gamma k) (gamma (k + 1)) := by
    intro k
    have hSmooth := P.smooth_upper (gamma k) (gamma (k + 1))
    have hDot := langevin_omStep_ge_dot P hEta (gamma k) (gamma (k + 1))
    linarith
  have hSum :
      ∑ k ∈ Finset.range K,
          (P.U (gamma (k + 1)) - P.U (gamma k) -
            (P.L / 2) * langevin_normSq (langevin_vecSub (gamma (k + 1)) (gamma k))) ≤
        langevin_omAction P eta gamma K :=
    Finset.sum_le_sum fun k _ => hStep k
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, langevin_sum_range_telescope (fun k => P.U (gamma k))]
    at hSum
  exact hSum

/-- **Continuous-State Uphill Barrier Bound with Explicit `O(L * η)` Residual:** -/
theorem langevin_omAction_uphill_barrier_bound {d : ℕ} (P : SmoothPotential d) {eta : ℝ}
    (hEta : 0 < eta) (gamma : ℕ → Fin d → ℝ) (K : ℕ) :
    P.U (gamma K) - P.U (gamma 0) ≤
      (1 + 4 * P.L * eta) * langevin_omAction P eta gamma K +
        P.L * eta ^ 2 * ∑ k ∈ Finset.range K, langevin_normSq (P.gradU (gamma k)) := by
  have hEach : ∀ k : ℕ,
      P.U (gamma (k + 1)) - P.U (gamma k) ≤
        (1 + 4 * P.L * eta) * langevin_omStep P eta (gamma k) (gamma (k + 1)) +
          P.L * eta ^ 2 * langevin_normSq (P.gradU (gamma k)) := by
    intro k
    let dx := langevin_vecSub (gamma (k + 1)) (gamma k)
    let g := P.gradU (gamma k)
    have hDxEq :
        dx = langevin_vecSub (langevin_vecAdd dx (langevin_vecSmul eta g))
          (langevin_vecSmul eta g) := by
      funext i
      simp [dx, langevin_vecSub, langevin_vecAdd, langevin_vecSmul]
    have hNormLe :
        langevin_normSq dx ≤
          2 * langevin_normSq (langevin_vecAdd dx (langevin_vecSmul eta g)) +
            2 * langevin_normSq (langevin_vecSmul eta g) := by
      conv_lhs => rw [hDxEq]
      exact langevin_normSq_sub_le_two_sum _ _
    rw [langevin_normSq_smul] at hNormLe
    have hOmEq :
        langevin_normSq (langevin_vecAdd dx (langevin_vecSmul eta g)) =
          4 * eta * langevin_omStep P eta (gamma k) (gamma (k + 1)) := by
      unfold langevin_omStep
      have h4Eta : 4 * eta ≠ 0 := by linarith
      dsimp [dx, g]
      field_simp [h4Eta]
    rw [hOmEq] at hNormLe
    have hMul :
        (P.L / 2) * langevin_normSq dx ≤
          (P.L / 2) * (2 * (4 * eta * langevin_omStep P eta (gamma k) (gamma (k + 1))) +
            2 * (eta ^ 2 * langevin_normSq g)) :=
      mul_le_mul_of_nonneg_left hNormLe (by linarith [P.L_pos])
    have hSmooth := P.smooth_upper (gamma k) (gamma (k + 1))
    have hDot := langevin_omStep_ge_dot P hEta (gamma k) (gamma (k + 1))
    change P.U (gamma (k + 1)) ≤ P.U (gamma k) + langevin_dot g dx + (P.L / 2) * langevin_normSq dx
      at hSmooth
    change langevin_dot g dx ≤ langevin_omStep P eta (gamma k) (gamma (k + 1)) at hDot
    have hLin :
        (P.L / 2) * (2 * (4 * eta * langevin_omStep P eta (gamma k) (gamma (k + 1))) +
          2 * (eta ^ 2 * langevin_normSq g)) =
          (4 * P.L * eta) * langevin_omStep P eta (gamma k) (gamma (k + 1)) +
            P.L * eta ^ 2 * langevin_normSq g := by
      ring
    rw [hLin] at hMul
    dsimp [dx, g] at hMul hSmooth hDot
    linarith
  have hSum :
      ∑ k ∈ Finset.range K, (P.U (gamma (k + 1)) - P.U (gamma k)) ≤
        ∑ k ∈ Finset.range K,
          ((1 + 4 * P.L * eta) * langevin_omStep P eta (gamma k) (gamma (k + 1)) +
            P.L * eta ^ 2 * langevin_normSq (P.gradU (gamma k))) :=
    Finset.sum_le_sum fun k _ => hEach k
  rw [langevin_sum_range_telescope (fun k => P.U (gamma k)), Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hSum
  exact hSum

theorem langevin_omAction_uphill_barrier_lower {d : ℕ} (P : SmoothPotential d) {eta : ℝ}
    (hEta : 0 < eta) (gamma : ℕ → Fin d → ℝ) (K : ℕ) :
    (P.U (gamma K) - P.U (gamma 0) -
        P.L * eta ^ 2 * ∑ k ∈ Finset.range K, langevin_normSq (P.gradU (gamma k))) /
        (1 + 4 * P.L * eta) ≤
      langevin_omAction P eta gamma K := by
  have hDen : 0 < 1 + 4 * P.L * eta := by
    have hProd : 0 < P.L * eta := mul_pos P.L_pos hEta
    linarith
  rw [div_le_iff₀ hDen]
  have hBnd := langevin_omAction_uphill_barrier_bound P hEta gamma K
  linarith

/-! ## Section 2: Non-Convex Descent & Local Polyak-Łojasiewicz Contraction to Noise Ball -/

/-- Deterministic gradient descent step `x - η ∇U(x)`. -/
def sgd_gdStep {d : ℕ} (P : SmoothPotential d) (eta : ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  langevin_vecSub x (langevin_vecSmul eta (P.gradU x))

theorem sgd_deterministic_descent_raw {d : ℕ} (P : SmoothPotential d) (eta : ℝ) (x : Fin d → ℝ) :
    P.U (sgd_gdStep P eta x) ≤
      P.U x - eta * (1 - P.L * eta / 2) * langevin_normSq (P.gradU x) := by
  have hSmooth := P.smooth_upper x (sgd_gdStep P eta x)
  have hDiff : langevin_vecSub (sgd_gdStep P eta x) x = langevin_vecSmul (-eta) (P.gradU x) := by
    funext i
    simp [sgd_gdStep, langevin_vecSub, langevin_vecSmul]
  rw [hDiff, langevin_dot_smul_right, langevin_dot_self, langevin_normSq_smul] at hSmooth
  linarith

/-- **Exact Deterministic `L`-Smooth Descent (`0 ≤ η ≤ 1 / L`):** -/
theorem sgd_deterministic_descent {d : ℕ} (P : SmoothPotential d) {eta : ℝ}
    (hEta0 : 0 ≤ eta) (hEtaLe : eta ≤ 1 / P.L) (x : Fin d → ℝ) :
    P.U (sgd_gdStep P eta x) ≤ P.U x - (eta / 2) * langevin_normSq (P.gradU x) := by
  have hRaw := sgd_deterministic_descent_raw P eta x
  have hEtaL : eta * P.L ≤ 1 := (le_div_iff₀ P.L_pos).mp hEtaLe
  have hCoeff : 1 / 2 ≤ 1 - P.L * eta / 2 := by linarith
  have hMul : (eta / 2) * langevin_normSq (P.gradU x) ≤
      eta * (1 - P.L * eta / 2) * langevin_normSq (P.gradU x) := by
    have hNonneg : 0 ≤ eta * langevin_normSq (P.gradU x) :=
      mul_nonneg hEta0 (langevin_normSq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hCoeff hNonneg
    linarith
  linarith

/-- One Langevin/SGD step with perturbation `ξ`: `x - η ∇U(x) + √(2 η T) ξ`. -/
noncomputable def sgd_langevinStep {d : ℕ} (P : SmoothPotential d) (eta T : ℝ)
    (x xi : Fin d → ℝ) : Fin d → ℝ :=
  langevin_vecAdd (sgd_gdStep P eta x) (langevin_vecSmul (Real.sqrt (2 * eta * T)) xi)

/-- Sign-flip pair average `((f (step +ξ)) + (f (step -ξ))) / 2`. -/
noncomputable def sgd_signFlipPairAvg {d : ℕ} (P : SmoothPotential d) (eta T : ℝ)
    (f : (Fin d → ℝ) → ℝ) (x xi : Fin d → ℝ) : ℝ :=
  (f (sgd_langevinStep P eta T x xi) + f (sgd_langevinStep P eta T x (langevin_vecNeg xi))) / 2

/-- Finite-support expected next value under zero-mean sign-flip ensemble `(S, w, ξ)`. -/
noncomputable def sgd_stepOp {d : ℕ} {ι : Type*} (P : SmoothPotential d) (eta T : ℝ)
    (S : Finset ι) (w : ι → ℝ) (ξ : ι → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ k ∈ S, w k * sgd_signFlipPairAvg P eta T f x (ξ k)

/-- Expected squared perturbation norm `∑ k ∈ S, w_k ‖ξ_k‖²`. -/
def sgd_expectedNormSq {d : ℕ} {ι : Type*} (S : Finset ι) (w : ι → ℝ)
    (ξ : ι → Fin d → ℝ) : ℝ :=
  ∑ k ∈ S, w k * langevin_normSq (ξ k)

/-- `t`-step finite-support expected functional value `E[f(X_t) | X_0 = x]`. -/
noncomputable def sgd_iterAvgOp {d : ℕ} {ι : Type*} (P : SmoothPotential d) (eta T : ℝ)
    (S : Finset ι) (w : ι → ℝ) (ξ : ι → Fin d → ℝ) :
    ℕ → ((Fin d → ℝ) → ℝ) → ((Fin d → ℝ) → ℝ)
  | 0 => fun f x => f x
  | t + 1 => fun f x => sgd_stepOp P eta T S w ξ (sgd_iterAvgOp P eta T S w ξ t f) x

theorem sgd_signFlipPairAvg_potential_le {d : ℕ} (P : SmoothPotential d) {eta T : ℝ}
    (hEta0 : 0 ≤ eta) (hEtaLe : eta ≤ 1 / P.L) (hT : 0 ≤ T)
    (x xi : Fin d → ℝ) :
    sgd_signFlipPairAvg P eta T P.U x xi ≤
      P.U x - (eta / 2) * langevin_normSq (P.gradU x) +
        (P.L / 2) * (2 * eta * T) * langevin_normSq xi := by
  let a := langevin_vecSmul (-eta) (P.gradU x)
  let b := langevin_vecSmul (Real.sqrt (2 * eta * T)) xi
  have hDiffPlus : langevin_vecSub (sgd_langevinStep P eta T x xi) x = langevin_vecAdd a b := by
    funext i
    simp [sgd_langevinStep, sgd_gdStep, a, b, langevin_vecAdd, langevin_vecSub, langevin_vecSmul]
    ring
  have hDiffMinus :
      langevin_vecSub (sgd_langevinStep P eta T x (langevin_vecNeg xi)) x = langevin_vecSub a b := by
    funext i
    simp [sgd_langevinStep, sgd_gdStep, a, b, langevin_vecAdd, langevin_vecSub, langevin_vecSmul,
      langevin_vecNeg]
    ring
  have hPlus := P.smooth_upper x (sgd_langevinStep P eta T x xi)
  have hMinus := P.smooth_upper x (sgd_langevinStep P eta T x (langevin_vecNeg xi))
  rw [hDiffPlus] at hPlus
  rw [hDiffMinus] at hMinus
  have hDotSum :
      langevin_dot (P.gradU x) (langevin_vecAdd a b) +
          langevin_dot (P.gradU x) (langevin_vecSub a b) =
        2 * langevin_dot (P.gradU x) a := by
    rw [langevin_dot_add_right, langevin_dot_sub_right]
    ring
  have hDotA : langevin_dot (P.gradU x) a = -eta * langevin_normSq (P.gradU x) := by
    dsimp [a]
    rw [langevin_dot_smul_right, langevin_dot_self]
  have hPar := langevin_normSq_parallelogram a b
  have hNormA : langevin_normSq a = eta ^ 2 * langevin_normSq (P.gradU x) := by
    dsimp [a]
    rw [langevin_normSq_smul]
    ring
  have hNormB : langevin_normSq b = (2 * eta * T) * langevin_normSq xi := by
    dsimp [b]
    rw [langevin_normSq_smul, Real.sq_sqrt (by positivity)]
  have hAvg :
      sgd_signFlipPairAvg P eta T P.U x xi ≤
        P.U x - eta * (1 - P.L * eta / 2) * langevin_normSq (P.gradU x) +
          (P.L / 2) * (2 * eta * T) * langevin_normSq xi := by
    unfold sgd_signFlipPairAvg
    have hSum2 :
        (P.U (sgd_langevinStep P eta T x xi) +
            P.U (sgd_langevinStep P eta T x (langevin_vecNeg xi))) / 2 ≤
          P.U x + langevin_dot (P.gradU x) a +
            (P.L / 2) * ((langevin_normSq (langevin_vecAdd a b) +
              langevin_normSq (langevin_vecSub a b)) / 2) := by
      linarith
    rw [hPar, hDotA, hNormA, hNormB] at hSum2
    linarith
  have hEtaL : eta * P.L ≤ 1 := (le_div_iff₀ P.L_pos).mp hEtaLe
  have hCoeff : 1 / 2 ≤ 1 - P.L * eta / 2 := by linarith
  have hMul : (eta / 2) * langevin_normSq (P.gradU x) ≤
      eta * (1 - P.L * eta / 2) * langevin_normSq (P.gradU x) := by
    have h1 := mul_le_mul_of_nonneg_left hCoeff (mul_nonneg hEta0 (langevin_normSq_nonneg (P.gradU x)))
    linarith
  linarith

/-- **One-Step Expected Descent (`sgd_expected_descent`):**
Under any normalized nonnegative finite-support sign-flip perturbation ensemble,
`E[U(x_next)] ≤ U(x) - (η/2) ‖∇U(x)‖² + (L/2)(2 η T) E[‖ξ‖²]`. -/
theorem sgd_expected_descent {d : ℕ} {ι : Type*} (P : SmoothPotential d) {eta T : ℝ}
    (hEta0 : 0 ≤ eta) (hEtaLe : eta ≤ 1 / P.L) (hT : 0 ≤ T)
    (S : Finset ι) (w : ι → ℝ) (hwNonneg : ∀ k ∈ S, 0 ≤ w k) (hwSum : ∑ k ∈ S, w k = 1)
    (ξ : ι → Fin d → ℝ) (x : Fin d → ℝ) :
    sgd_stepOp P eta T S w ξ P.U x ≤
      P.U x - (eta / 2) * langevin_normSq (P.gradU x) +
        (P.L / 2) * (2 * eta * T) * sgd_expectedNormSq S w ξ := by
  unfold sgd_stepOp sgd_expectedNormSq
  have hTerm : ∀ k ∈ S,
      w k * sgd_signFlipPairAvg P eta T P.U x (ξ k) ≤
        w k * (P.U x - (eta / 2) * langevin_normSq (P.gradU x)) +
          ((P.L / 2) * (2 * eta * T)) * (w k * langevin_normSq (ξ k)) := by
    intro k hk
    have hPair := sgd_signFlipPairAvg_potential_le P hEta0 hEtaLe hT x (ξ k)
    have hMul := mul_le_mul_of_nonneg_left hPair (hwNonneg k hk)
    linarith
  have hSum := Finset.sum_le_sum hTerm
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hwSum, one_mul] at hSum
  exact hSum

theorem sgd_stepOp_mono_on {d : ℕ} {ι : Type*} (P : SmoothPotential d) (eta T : ℝ)
    (S : Finset ι) (w : ι → ℝ) (hwNonneg : ∀ k ∈ S, 0 ≤ w k) (ξ : ι → Fin d → ℝ)
    (f₁ f₂ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hLe : ∀ k ∈ S,
      f₁ (sgd_langevinStep P eta T x (ξ k)) ≤ f₂ (sgd_langevinStep P eta T x (ξ k)) ∧
      f₁ (sgd_langevinStep P eta T x (langevin_vecNeg (ξ k))) ≤
        f₂ (sgd_langevinStep P eta T x (langevin_vecNeg (ξ k)))) :
    sgd_stepOp P eta T S w ξ f₁ x ≤ sgd_stepOp P eta T S w ξ f₂ x := by
  unfold sgd_stepOp sgd_signFlipPairAvg
  refine Finset.sum_le_sum fun k hk => ?_
  have hPair := hLe k hk
  refine mul_le_mul_of_nonneg_left ?_ (hwNonneg k hk)
  linarith

theorem sgd_stepOp_affine {d : ℕ} {ι : Type*} (P : SmoothPotential d) (eta T : ℝ)
    (S : Finset ι) (w : ι → ℝ) (hwSum : ∑ k ∈ S, w k = 1) (ξ : ι → Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (a b : ℝ) (x : Fin d → ℝ) :
    sgd_stepOp P eta T S w ξ (fun y => a * f y + b) x =
      a * sgd_stepOp P eta T S w ξ f x + b := by
  unfold sgd_stepOp sgd_signFlipPairAvg
  have hCon :
      ∑ k ∈ S, w k *
          ((a * f (sgd_langevinStep P eta T x (ξ k)) + b +
            (a * f (sgd_langevinStep P eta T x (langevin_vecNeg (ξ k))) + b)) / 2) =
        ∑ k ∈ S,
          (a * (w k * ((f (sgd_langevinStep P eta T x (ξ k)) +
            f (sgd_langevinStep P eta T x (langevin_vecNeg (ξ k)))) / 2)) +
            b * w k) :=
    Finset.sum_congr rfl fun k _ => by ring
  rw [hCon, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hwSum, mul_one]

theorem sgd_pl_one_step_contraction {d : ℕ} {ι : Type*} (P : SmoothPotential d) {eta T mu U_star : ℝ}
    (hEta0 : 0 ≤ eta) (hEtaLe : eta ≤ 1 / P.L) (hT : 0 ≤ T) (hMu : 0 < mu)
    (S : Finset ι) (w : ι → ℝ) (hwNonneg : ∀ k ∈ S, 0 ≤ w k) (hwSum : ∑ k ∈ S, w k = 1)
    (ξ : ι → Fin d → ℝ) (x : Fin d → ℝ)
    (hPL : mu * (P.U x - U_star) ≤ (1 / 2) * langevin_normSq (P.gradU x)) :
    sgd_stepOp P eta T S w ξ P.U x - U_star ≤
      (1 - eta * mu) * (P.U x - U_star) +
        (eta * mu) * (P.L * T * sgd_expectedNormSq S w ξ / mu) := by
  have hDesc := sgd_expected_descent P hEta0 hEtaLe hT S w hwNonneg hwSum ξ x
  have hMulPL := mul_le_mul_of_nonneg_left hPL hEta0
  have hMuNe : mu ≠ 0 := ne_of_gt hMu
  have hNoiseEq :
      (eta * mu) * (P.L * T * sgd_expectedNormSq S w ξ / mu) =
        (P.L / 2) * (2 * eta * T) * sgd_expectedNormSq S w ξ := by
    field_simp [hMuNe]
  rw [hNoiseEq]
  linarith

/-- **Local Polyak-Łojasiewicz Geometric Contraction to Stationary Noise Ball (`sgd_pl_geometric_noise_ball`):**
On any step-invariant local PL basin `Region`, `t` steps of finite-support Langevin/SGD contract
expected excess potential geometrically at rate `(1 - η μ)^t` toward the noise ball
`L * T * E[‖ξ‖²] / μ`. -/
theorem sgd_pl_geometric_noise_ball {d : ℕ} {ι : Type*} (P : SmoothPotential d)
    {eta T mu U_star : ℝ}
    (hEta0 : 0 ≤ eta) (hEtaLe : eta ≤ 1 / P.L) (hT : 0 ≤ T)
    (hMu : 0 < mu) (hEtaMu : eta * mu ≤ 1)
    (S : Finset ι) (w : ι → ℝ) (hwNonneg : ∀ k ∈ S, 0 ≤ w k) (hwSum : ∑ k ∈ S, w k = 1)
    (ξ : ι → Fin d → ℝ)
    (Region : (Fin d → ℝ) → Prop)
    (hInv : ∀ x, Region x → ∀ k ∈ S,
      Region (sgd_langevinStep P eta T x (ξ k)) ∧
      Region (sgd_langevinStep P eta T x (langevin_vecNeg (ξ k))))
    (hPL : ∀ x, Region x → mu * (P.U x - U_star) ≤ (1 / 2) * langevin_normSq (P.gradU x)) :
    ∀ (t : ℕ) (x : Fin d → ℝ), Region x →
      sgd_iterAvgOp P eta T S w ξ t P.U x - U_star ≤
        (1 - eta * mu) ^ t * (P.U x - U_star) +
          (1 - (1 - eta * mu) ^ t) * (P.L * T * sgd_expectedNormSq S w ξ / mu)
  | 0, x, _ => by
    unfold sgd_iterAvgOp
    simp
  | t + 1, x, hx => by
    unfold sgd_iterAvgOp
    set r : ℝ := 1 - eta * mu
    set B : ℝ := P.L * T * sgd_expectedNormSq S w ξ / mu
    have hr0 : 0 ≤ r := by dsimp [r]; linarith
    have hrt0 : 0 ≤ r ^ t := pow_nonneg hr0 t
    have hMono :
        sgd_stepOp P eta T S w ξ (sgd_iterAvgOp P eta T S w ξ t P.U) x ≤
          sgd_stepOp P eta T S w ξ
            (fun y => r ^ t * P.U y + (U_star * (1 - r ^ t) + (1 - r ^ t) * B)) x := by
      refine sgd_stepOp_mono_on P eta T S w hwNonneg ξ _ _ x fun k hk => ?_
      have hReg := hInv x hx k hk
      have hIH1 := sgd_pl_geometric_noise_ball P hEta0 hEtaLe hT hMu hEtaMu S w hwNonneg hwSum ξ
        Region hInv hPL t (sgd_langevinStep P eta T x (ξ k)) hReg.1
      have hIH2 := sgd_pl_geometric_noise_ball P hEta0 hEtaLe hT hMu hEtaMu S w hwNonneg hwSum ξ
        Region hInv hPL t (sgd_langevinStep P eta T x (langevin_vecNeg (ξ k))) hReg.2
      exact ⟨by dsimp [r, B] at hIH1 ⊢; linarith, by dsimp [r, B] at hIH2 ⊢; linarith⟩
    rw [sgd_stepOp_affine P eta T S w hwSum ξ P.U (r ^ t)
      (U_star * (1 - r ^ t) + (1 - r ^ t) * B) x] at hMono
    have hOneStep := sgd_pl_one_step_contraction P hEta0 hEtaLe hT hMu S w hwNonneg hwSum ξ x (hPL x hx)
    have hOneStep' :
        sgd_stepOp P eta T S w ξ P.U x - U_star ≤ r * (P.U x - U_star) + (1 - r) * B := by
      dsimp [r, B]
      linarith [hOneStep]
    have hSub :
        r ^ t * (sgd_stepOp P eta T S w ξ P.U x - U_star) ≤
          r ^ t * (r * (P.U x - U_star) + (1 - r) * B) :=
      mul_le_mul_of_nonneg_left hOneStep' hrt0
    have hAlg1 :
        r ^ t * sgd_stepOp P eta T S w ξ P.U x + (U_star * (1 - r ^ t) + (1 - r ^ t) * B) - U_star =
          r ^ t * (sgd_stepOp P eta T S w ξ P.U x - U_star) + (1 - r ^ t) * B := by
      ring
    have hAlg2 :
        r ^ t * (r * (P.U x - U_star) + (1 - r) * B) + (1 - r ^ t) * B =
          r ^ (t + 1) * (P.U x - U_star) + (1 - r ^ (t + 1)) * B := by
      rw [pow_succ]
      ring
    dsimp [r, B] at hMono hSub hAlg1 hAlg2 ⊢
    linarith

theorem sgd_pl_noise_ball_bound {d : ℕ} {ι : Type*} (P : SmoothPotential d)
    {eta T mu U_star : ℝ}
    (hEta0 : 0 ≤ eta) (hEtaLe : eta ≤ 1 / P.L) (hT : 0 ≤ T)
    (hMu : 0 < mu) (hEtaMu : eta * mu ≤ 1)
    (S : Finset ι) (w : ι → ℝ) (hwNonneg : ∀ k ∈ S, 0 ≤ w k) (hwSum : ∑ k ∈ S, w k = 1)
    (ξ : ι → Fin d → ℝ)
    (Region : (Fin d → ℝ) → Prop)
    (hInv : ∀ x, Region x → ∀ k ∈ S,
      Region (sgd_langevinStep P eta T x (ξ k)) ∧
      Region (sgd_langevinStep P eta T x (langevin_vecNeg (ξ k))))
    (hPL : ∀ x, Region x → mu * (P.U x - U_star) ≤ (1 / 2) * langevin_normSq (P.gradU x))
    (t : ℕ) (x : Fin d → ℝ) (hx : Region x) :
    sgd_iterAvgOp P eta T S w ξ t P.U x - U_star ≤
      (1 - eta * mu) ^ t * (P.U x - U_star) +
        P.L * T * sgd_expectedNormSq S w ξ / mu := by
  have hGeo := sgd_pl_geometric_noise_ball P hEta0 hEtaLe hT hMu hEtaMu S w hwNonneg hwSum ξ
    Region hInv hPL t x hx
  have hBNonneg : 0 ≤ P.L * T * sgd_expectedNormSq S w ξ / mu := by
    have hNormNN : 0 ≤ sgd_expectedNormSq S w ξ :=
      Finset.sum_nonneg fun k hk => mul_nonneg (hwNonneg k hk) (langevin_normSq_nonneg _)
    exact div_nonneg (mul_nonneg (mul_nonneg P.L_pos.le hT) hNormNN) hMu.le
  have hPowNN : 0 ≤ (1 - eta * mu) ^ t := pow_nonneg (by linarith) t
  have hPB : 0 ≤ (1 - eta * mu) ^ t * (P.L * T * sgd_expectedNormSq S w ξ / mu) :=
    mul_nonneg hPowNN hBNonneg
  linarith

/-- Isotropic coordinate-axis noise basis with squared norm `d` per vector. -/
noncomputable def sgd_isotropicNoiseBasis (d : ℕ) (i j : Fin d) : ℝ :=
  if i = j then Real.sqrt (d : ℝ) else 0

/-- Uniform weights `1 / d` over the `d` coordinate axes. -/
noncomputable def sgd_isotropicWeights (d : ℕ) (_i : Fin d) : ℝ :=
  1 / (d : ℝ)

theorem sgd_isotropic_weights_nonneg {d : ℕ} (i : Fin d) :
    0 ≤ sgd_isotropicWeights d i :=
  div_nonneg zero_le_one (Nat.cast_nonneg d)

theorem sgd_isotropic_weights_sum {d : ℕ} (hd : 0 < d) :
    ∑ i : Fin d, sgd_isotropicWeights d i = 1 := by
  unfold sgd_isotropicWeights
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hdNe : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  field_simp [hdNe]

theorem sgd_isotropic_expectedNormSq {d : ℕ} (hd : 0 < d) :
    sgd_expectedNormSq Finset.univ (sgd_isotropicWeights d) (sgd_isotropicNoiseBasis d) = (d : ℝ) := by
  unfold sgd_expectedNormSq sgd_isotropicNoiseBasis
  have hTerm : ∀ i : Fin d,
      langevin_normSq (fun j => if i = j then Real.sqrt (d : ℝ) else 0) = (d : ℝ) := by
    intro i
    unfold langevin_normSq
    rw [Finset.sum_eq_single i]
    · simp only
      exact Real.sq_sqrt (Nat.cast_nonneg d)
    · intro j _ hj
      simp [hj.symm]
    · intro hAbs
      exact absurd (Finset.mem_univ i) hAbs
  have hCon :
      ∑ i : Fin d,
          sgd_isotropicWeights d i *
            langevin_normSq (fun j => if i = j then Real.sqrt (d : ℝ) else 0) =
        ∑ i : Fin d, sgd_isotropicWeights d i * (d : ℝ) :=
    Finset.sum_congr rfl fun i _ => by rw [hTerm i]
  rw [hCon, ← Finset.sum_mul, sgd_isotropic_weights_sum hd, one_mul]

theorem sgd_pl_isotropic_noise_ball {d : ℕ} (hd : 0 < d) (P : SmoothPotential d)
    {eta T mu U_star : ℝ}
    (hEta0 : 0 ≤ eta) (hEtaLe : eta ≤ 1 / P.L) (hT : 0 ≤ T)
    (hMu : 0 < mu) (hEtaMu : eta * mu ≤ 1)
    (Region : (Fin d → ℝ) → Prop)
    (hInv : ∀ x, Region x → ∀ i : Fin d,
      Region (sgd_langevinStep P eta T x (sgd_isotropicNoiseBasis d i)) ∧
      Region (sgd_langevinStep P eta T x (langevin_vecNeg (sgd_isotropicNoiseBasis d i))))
    (hPL : ∀ x, Region x → mu * (P.U x - U_star) ≤ (1 / 2) * langevin_normSq (P.gradU x))
    (t : ℕ) (x : Fin d → ℝ) (hx : Region x) :
    sgd_iterAvgOp P eta T Finset.univ (sgd_isotropicWeights d) (sgd_isotropicNoiseBasis d) t P.U x -
        U_star ≤
      (1 - eta * mu) ^ t * (P.U x - U_star) + P.L * T * (d : ℝ) / mu := by
  have hBnd := sgd_pl_noise_ball_bound P hEta0 hEtaLe hT hMu hEtaMu
    Finset.univ (sgd_isotropicWeights d) (fun i _ => sgd_isotropic_weights_nonneg i)
    (sgd_isotropic_weights_sum hd) (sgd_isotropicNoiseBasis d)
    Region (fun y hy i _ => hInv y hy i) hPL t x hx
  rw [sgd_isotropic_expectedNormSq hd] at hBnd
  exact hBnd

/-! ## Section 3: Strict Saddle Escape vs. Deterministic Trapping -/

/-- Deterministic gradient descent iterate sequence. -/
def sgd_gdIter {d : ℕ} (P : SmoothPotential d) (eta : ℝ) (x₀ : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => x₀
  | t + 1 => sgd_gdStep P eta (sgd_gdIter P eta x₀ t)

/-- **Deterministic Trapping at a Stationary Point (`sgd_gdIter_stationary_trapped`):**
Deterministic GD initialized at `x_s` with `∇U(x_s) = 0` remains trapped at `x_s` for all `t`. -/
theorem sgd_gdIter_stationary_trapped {d : ℕ} (P : SmoothPotential d) (eta : ℝ)
    {x_s : Fin d → ℝ} (hStat : P.gradU x_s = fun _ => 0) :
    ∀ t : ℕ, sgd_gdIter P eta x_s t = x_s ∧ P.U (sgd_gdIter P eta x_s t) = P.U x_s := by
  intro t
  have hPoint : ∀ k : ℕ, sgd_gdIter P eta x_s k = x_s := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      unfold sgd_gdIter sgd_gdStep
      rw [ih, hStat]
      funext i
      simp [langevin_vecSub, langevin_vecSmul]
  exact ⟨hPoint t, by rw [hPoint t]⟩

/-- Strict saddle point `x_s` with unstable unit direction `v`, negative curvature `-γ < 0`,
and local quadratic envelope radius `R_sad > 0`. -/
structure StrictSaddleEnvelope {d : ℕ} (P : SmoothPotential d) where
  x_s : Fin d → ℝ
  v : Fin d → ℝ
  gamma : ℝ
  R_sad : ℝ
  gamma_pos : 0 < gamma
  R_sad_pos : 0 < R_sad
  v_unit : langevin_normSq v = 1
  grad_zero : P.gradU x_s = fun _ => 0
  grad_ray : ∀ α : ℝ, |α| ≤ R_sad →
    P.gradU (langevin_vecAdd x_s (langevin_vecSmul α v)) = langevin_vecSmul (-gamma * α) v
  potential_envelope : ∀ α : ℝ, |α| ≤ R_sad →
    P.U (langevin_vecAdd x_s (langevin_vecSmul α v)) ≤ P.U x_s - (gamma / 2) * α ^ 2

theorem sgd_saddle_gd_amplifies {d : ℕ} {P : SmoothPotential d} (S : StrictSaddleEnvelope P)
    {eta sigma : ℝ} (hEta0 : 0 ≤ eta) :
    ∀ t : ℕ, (1 + eta * S.gamma) ^ t * |sigma| ≤ S.R_sad →
      sgd_gdIter P eta (langevin_vecAdd S.x_s (langevin_vecSmul sigma S.v)) t =
        langevin_vecAdd S.x_s (langevin_vecSmul ((1 + eta * S.gamma) ^ t * sigma) S.v)
  | 0, _ => by
    unfold sgd_gdIter
    simp
  | t + 1, hBound => by
    have hBase : 1 ≤ 1 + eta * S.gamma := by linarith [mul_nonneg hEta0 S.gamma_pos.le]
    have hPrevBound : (1 + eta * S.gamma) ^ t * |sigma| ≤ S.R_sad := by
      have hStep : (1 + eta * S.gamma) ^ t * |sigma| ≤ (1 + eta * S.gamma) ^ (t + 1) * |sigma| := by
        rw [pow_succ]
        have hNonneg : 0 ≤ (1 + eta * S.gamma) ^ t * |sigma| :=
          mul_nonneg (pow_nonneg (by linarith) t) (abs_nonneg sigma)
        nlinarith
      exact le_trans hStep hBound
    have hIH := sgd_saddle_gd_amplifies S hEta0 t hPrevBound
    have hAbsEq : |(1 + eta * S.gamma) ^ t * sigma| = (1 + eta * S.gamma) ^ t * |sigma| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith) t)]
    have hAlphaLe : |(1 + eta * S.gamma) ^ t * sigma| ≤ S.R_sad := by
      rw [hAbsEq]
      exact hPrevBound
    unfold sgd_gdIter sgd_gdStep
    rw [hIH, S.grad_ray _ hAlphaLe]
    funext i
    simp [langevin_vecAdd, langevin_vecSub, langevin_vecSmul, pow_succ]
    ring

theorem sgd_saddle_amplification_hits_shell_aux {r R a : ℝ} (hr : 1 < r) (hR : 0 < R) :
    ∀ n : ℕ, a ≤ R → R / r < r ^ n * a →
      ∃ t : ℕ, t ≤ n ∧ R / r < r ^ t * a ∧ r ^ t * a ≤ R
  | 0, haLe, haGt => ⟨0, le_rfl, haGt, by simpa using haLe⟩
  | n + 1, haLe, haGt => by
    rcases le_or_gt (r ^ n * a) (R / r) with hLe | hGt
    · refine ⟨n + 1, le_rfl, haGt, ?_⟩
      have hMul : r * (r ^ n * a) ≤ r * (R / r) := mul_le_mul_of_nonneg_left hLe (by linarith)
      have hrNe : r ≠ 0 := by linarith
      have hEq1 : r ^ (n + 1) * a = r * (r ^ n * a) := by rw [pow_succ]; ring
      have hEq2 : r * (R / r) = R := by field_simp [hrNe]
      linarith
    · obtain ⟨t, htLe, htGt, htR⟩ := sgd_saddle_amplification_hits_shell_aux hr hR n haLe hGt
      exact ⟨t, Nat.le_trans htLe (Nat.le_succ n), htGt, htR⟩

theorem sgd_saddle_amplification_hits_shell {r R a : ℝ} (hr : 1 < r) (hR : 0 < R)
    (haPos : 0 < a) (haLe : a ≤ R) :
    ∃ t : ℕ, R / r < r ^ t * a ∧ r ^ t * a ≤ R := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((R / r) / a) hr
  have hMul : (R / r) / a * a < r ^ N * a := mul_lt_mul_of_pos_right hN haPos
  have haNe : a ≠ 0 := ne_of_gt haPos
  have hDiv : (R / r) / a * a = R / r := by field_simp [haNe]
  rw [hDiv] at hMul
  obtain ⟨t, _, ht1, ht2⟩ := sgd_saddle_amplification_hits_shell_aux hr hR N haLe hMul
  exact ⟨t, ht1, ht2⟩

/-- **Strict Saddle Finite-Step Escape (`sgd_saddle_finite_step_escape`):**
Any nonzero perturbation `σ` (`|σ| ≤ R_sad`) along `± v` amplifies exponentially and drops `U`
strictly below `U(x_s) - Δ_escape` in finitely many gradient steps. -/
theorem sgd_saddle_finite_step_escape {d : ℕ} {P : SmoothPotential d} (S : StrictSaddleEnvelope P)
    {eta sigma Delta_escape : ℝ}
    (hEtaPos : 0 < eta) (hSigPos : 0 < |sigma|) (hSigLe : |sigma| ≤ S.R_sad)
    (hDelta : Delta_escape < (S.gamma / 2) * (S.R_sad / (1 + eta * S.gamma)) ^ 2) :
    ∃ t : ℕ,
      P.U (sgd_gdIter P eta (langevin_vecAdd S.x_s (langevin_vecSmul sigma S.v)) t) <
        P.U S.x_s - Delta_escape := by
  have hr : 1 < 1 + eta * S.gamma := by linarith [mul_pos hEtaPos S.gamma_pos]
  obtain ⟨t, htGt, htLe⟩ :=
    sgd_saddle_amplification_hits_shell hr S.R_sad_pos hSigPos hSigLe
  refine ⟨t, ?_⟩
  rw [sgd_saddle_gd_amplifies S hEtaPos.le t htLe]
  have hBase : 0 ≤ 1 + eta * S.gamma :=
    add_nonneg zero_le_one (mul_nonneg hEtaPos.le S.gamma_pos.le)
  have hAbsEq : |(1 + eta * S.gamma) ^ t * sigma| = (1 + eta * S.gamma) ^ t * |sigma| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hBase t)]
  have hEnv := S.potential_envelope ((1 + eta * S.gamma) ^ t * sigma) (by rw [hAbsEq]; exact htLe)
  have hShellPos : 0 ≤ S.R_sad / (1 + eta * S.gamma) :=
    div_nonneg S.R_sad_pos.le (by linarith)
  have hSqStrict :
      (S.R_sad / (1 + eta * S.gamma)) ^ 2 < ((1 + eta * S.gamma) ^ t * sigma) ^ 2 := by
    have hAbsSq : ((1 + eta * S.gamma) ^ t * sigma) ^ 2 =
        ((1 + eta * S.gamma) ^ t * |sigma|) ^ 2 := by
      rw [← sq_abs ((1 + eta * S.gamma) ^ t * sigma), hAbsEq]
    rw [hAbsSq]
    exact pow_lt_pow_left₀ htGt hShellPos (by decide)
  have hMulStrict :
      (S.gamma / 2) * (S.R_sad / (1 + eta * S.gamma)) ^ 2 <
        (S.gamma / 2) * ((1 + eta * S.gamma) ^ t * sigma) ^ 2 :=
    mul_lt_mul_of_pos_left hSqStrict (by linarith [S.gamma_pos])
  linarith

theorem sgd_saddle_exact_time_escape {d : ℕ} {P : SmoothPotential d} (S : StrictSaddleEnvelope P)
    {eta sigma Delta_escape : ℝ} (hEta0 : 0 ≤ eta) (t : ℕ)
    (hBound : (1 + eta * S.gamma) ^ t * |sigma| ≤ S.R_sad)
    (hDrop : Delta_escape < (S.gamma / 2) * ((1 + eta * S.gamma) ^ t * sigma) ^ 2) :
    P.U (sgd_gdIter P eta (langevin_vecAdd S.x_s (langevin_vecSmul sigma S.v)) t) <
      P.U S.x_s - Delta_escape := by
  rw [sgd_saddle_gd_amplifies S hEta0 t hBound]
  have hBase : 0 ≤ 1 + eta * S.gamma :=
    add_nonneg zero_le_one (mul_nonneg hEta0 S.gamma_pos.le)
  have hAbsEq : |(1 + eta * S.gamma) ^ t * sigma| = (1 + eta * S.gamma) ^ t * |sigma| := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hBase t)]
  have hEnv := S.potential_envelope ((1 + eta * S.gamma) ^ t * sigma) (by rw [hAbsEq]; exact hBound)
  linarith

/-! ## Section 4: Multi-Channel Log-Barrier Veto Potential, `WALL_LANGEVIN_EOS`, & Living Window -/

/-- Multi-channel log-barrier veto potential model on `Fin d → ℝ` with `K` protected channels. -/
structure VetoBarrierModel (d K : ℕ) where
  J_task : (Fin d → ℝ) → ℝ
  J_lower : ℝ
  J_bounded_below : ∀ x : Fin d → ℝ, J_lower ≤ J_task x
  w : Fin K → ℝ
  w_pos : ∀ c : Fin K, 0 < w c
  m : Fin K → (Fin d → ℝ) → ℝ
  floor : Fin K → ℝ
  m_upper : Fin K → ℝ
  m_bounded_above : ∀ c : Fin K, ∀ x : Fin d → ℝ, m c x - floor c ≤ m_upper c
  m_upper_pos : ∀ c : Fin K, 0 < m_upper c

/-- Feasibility domain `{x | ∀ c, floor_c < m_c(x)}` where all barrier arguments are positive. -/
def sgd_vetoFeasible {d K : ℕ} (M : VetoBarrierModel d K) (x : Fin d → ℝ) : Prop :=
  ∀ c : Fin K, M.floor c < M.m c x

/-- Multi-channel log-barrier potential `J_task(x) - ∑ c, w_c * log (m_c(x) - floor_c)`. -/
noncomputable def sgd_vetoPotential {d K : ℕ} (M : VetoBarrierModel d K) (x : Fin d → ℝ) : ℝ :=
  M.J_task x - ∑ c : Fin K, M.w c * Real.log (M.m c x - M.floor c)

/-- Uniform positive safety slack `δ(C)` guaranteed throughout the sublevel `{x | U_veto(x) ≤ C}`. -/
noncomputable def sgd_vetoDelta {d K : ℕ} (M : VetoBarrierModel d K) (C_lvl : ℝ) : ℝ :=
  Real.exp
    (-max 0 (C_lvl - M.J_lower + ∑ c : Fin K, max 0 (M.w c * Real.log (M.m_upper c))) *
      (∑ c : Fin K, 1 / M.w c))

theorem sgd_vetoDelta_pos {d K : ℕ} (M : VetoBarrierModel d K) (C_lvl : ℝ) :
    0 < sgd_vetoDelta M C_lvl :=
  Real.exp_pos _

/-- **Sublevel Set Viability Certificate (`sgd_veto_sublevel_viability`, continuous-state `VetoGuardedOrder`):**
Any feasible state `x` in the barrier sublevel `U_veto(x) ≤ C` maintains strict uniform margin
`floor_c + δ(C) ≤ m_c(x)` across every channel `c`. -/
theorem sgd_veto_sublevel_viability {d K : ℕ} (M : VetoBarrierModel d K) {C_lvl : ℝ}
    {x : Fin d → ℝ} (hFeas : sgd_vetoFeasible M x) (hSub : sgd_vetoPotential M x ≤ C_lvl) :
    ∀ c : Fin K, M.floor c + sgd_vetoDelta M C_lvl ≤ M.m c x := by
  intro c₀
  let A : ℝ := max 0 (C_lvl - M.J_lower + ∑ c : Fin K, max 0 (M.w c * Real.log (M.m_upper c)))
  have hANonneg : 0 ≤ A := le_max_left 0 _
  have hSumSplit :
      ∑ c : Fin K, M.w c * Real.log (M.m c x - M.floor c) =
        M.w c₀ * Real.log (M.m c₀ x - M.floor c₀) +
          ∑ c ∈ Finset.univ.erase c₀, M.w c * Real.log (M.m c x - M.floor c) :=
    (Finset.add_sum_erase Finset.univ (fun c => M.w c * Real.log (M.m c x - M.floor c))
      (Finset.mem_univ c₀)).symm
  have hOtherLe :
      ∑ c ∈ Finset.univ.erase c₀, M.w c * Real.log (M.m c x - M.floor c) ≤
        ∑ c : Fin K, max 0 (M.w c * Real.log (M.m_upper c)) := by
    calc
      ∑ c ∈ Finset.univ.erase c₀, M.w c * Real.log (M.m c x - M.floor c)
        ≤ ∑ c ∈ Finset.univ.erase c₀, M.w c * Real.log (M.m_upper c) := by
            refine Finset.sum_le_sum fun c _ => ?_
            exact mul_le_mul_of_nonneg_left
              (Real.log_le_log (sub_pos.mpr (hFeas c)) (M.m_bounded_above c x)) (M.w_pos c).le
      _ ≤ ∑ c ∈ Finset.univ.erase c₀, max 0 (M.w c * Real.log (M.m_upper c)) :=
            Finset.sum_le_sum fun c _ => le_max_right 0 _
      _ ≤ ∑ c : Fin K, max 0 (M.w c * Real.log (M.m_upper c)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset c₀ Finset.univ)
              (fun c _ _ => le_max_left 0 _)
  have hJ := M.J_bounded_below x
  unfold sgd_vetoPotential at hSub
  rw [hSumSplit] at hSub
  have hTermBound : -M.w c₀ * Real.log (M.m c₀ x - M.floor c₀) ≤ A := by
    have h1 : -M.w c₀ * Real.log (M.m c₀ x - M.floor c₀) ≤
        C_lvl - M.J_lower + ∑ c : Fin K, max 0 (M.w c * Real.log (M.m_upper c)) := by
      linarith
    exact le_trans h1 (le_max_right 0 _)
  have hDivW : -A / M.w c₀ ≤ Real.log (M.m c₀ x - M.floor c₀) := by
    rw [div_le_iff₀ (M.w_pos c₀)]
    linarith
  have hInvLe : 1 / M.w c₀ ≤ ∑ c : Fin K, 1 / M.w c :=
    Finset.single_le_sum (fun c _ => div_nonneg zero_le_one (M.w_pos c).le) (Finset.mem_univ c₀)
  have hMulA : A * (1 / M.w c₀) ≤ A * (∑ c : Fin K, 1 / M.w c) :=
    mul_le_mul_of_nonneg_left hInvLe hANonneg
  have hExpArg : -A * (∑ c : Fin K, 1 / M.w c) ≤ Real.log (M.m c₀ x - M.floor c₀) := by
    calc
      -A * (∑ c : Fin K, 1 / M.w c) = -(A * (∑ c : Fin K, 1 / M.w c)) := by ring
      _ ≤ -(A * (1 / M.w c₀)) := neg_le_neg hMulA
      _ = -A / M.w c₀ := by ring
      _ ≤ Real.log (M.m c₀ x - M.floor c₀) := hDivW
  have hExpLe := Real.exp_le_exp.mpr hExpArg
  rw [Real.exp_log (sub_pos.mpr (hFeas c₀))] at hExpLe
  have hDeltaEq : sgd_vetoDelta M C_lvl = Real.exp (-A * (∑ c : Fin K, 1 / M.w c)) := rfl
  linarith

theorem sgd_veto_floor_collapse_barrier {d K : ℕ} (M : VetoBarrierModel d K) {C_lvl : ℝ}
    {x : Fin d → ℝ} (hFeas : sgd_vetoFeasible M x) {c₀ : Fin K}
    (hNear : M.m c₀ x < M.floor c₀ + sgd_vetoDelta M C_lvl) :
    C_lvl < sgd_vetoPotential M x := by
  by_contra hLe
  have hSub : sgd_vetoPotential M x ≤ C_lvl := not_lt.mp hLe
  have hMargin := sgd_veto_sublevel_viability M hFeas hSub c₀
  linarith

/-- Explicit 1D quadratic potential `U(x) = (L / 2) x₀²` (`L > 0`). -/
noncomputable def sgd_quadPotential (L : ℝ) (hL : 0 < L) : SmoothPotential 1 where
  U x := (L / 2) * (x 0) ^ 2
  gradU x _ := L * x 0
  L := L
  L_pos := hL
  smooth_upper x y := by
    have hEq :
        (L / 2) * (y 0) ^ 2 =
          (L / 2) * (x 0) ^ 2 +
            langevin_dot (fun _ => L * x 0) (langevin_vecSub y x) +
            (L / 2) * langevin_normSq (langevin_vecSub y x) := by
      unfold langevin_dot langevin_normSq langevin_vecSub
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      ring
    linarith

theorem sgd_quad_gdIter_eq {L : ℝ} (hL : 0 < L) (eta : ℝ) (x₀ : Fin 1 → ℝ) :
    ∀ t : ℕ, sgd_gdIter (sgd_quadPotential L hL) eta x₀ t 0 = (1 - eta * L) ^ t * x₀ 0
  | 0 => by
    unfold sgd_gdIter
    simp
  | t + 1 => by
    have hGrad :
        (sgd_quadPotential L hL).gradU (sgd_gdIter (sgd_quadPotential L hL) eta x₀ t) 0 =
          L * sgd_gdIter (sgd_quadPotential L hL) eta x₀ t 0 := rfl
    unfold sgd_gdIter sgd_gdStep langevin_vecSub langevin_vecSmul
    rw [hGrad, sgd_quad_gdIter_eq hL eta x₀ t, pow_succ]
    ring

/-- **Stable Quadratic Contraction (`0 < η < 2 / L`):** -/
theorem sgd_quad_stable_contraction {L eta : ℝ} (hL : 0 < L)
    (hEtaPos : 0 < eta) (hEtaLt : eta < 2 / L) :
    |1 - eta * L| < 1 ∧
      ∀ (x₀ : Fin 1 → ℝ) (ε : ℝ), 0 < ε →
        ∃ T_conv : ℕ, ∀ t : ℕ, T_conv ≤ t →
          |sgd_gdIter (sgd_quadPotential L hL) eta x₀ t 0| < ε := by
  have hProdPos : 0 < eta * L := mul_pos hEtaPos hL
  have hProdLt : eta * L < 2 := (lt_div_iff₀ hL).mp hEtaLt
  have hAbs : |1 - eta * L| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  refine ⟨hAbs, fun x₀ ε hEps => ?_⟩
  rcases eq_or_ne (1 - eta * L) 0 with hZero | hNe
  · refine ⟨1, fun t ht => ?_⟩
    rw [sgd_quad_gdIter_eq, hZero]
    have ht1 : t = (t - 1) + 1 := by omega
    rw [ht1, pow_succ, mul_zero, zero_mul, abs_zero]
    exact hEps
  · set r : ℝ := |1 - eta * L|
    have hrPos : 0 < r := abs_pos.mpr hNe
    have hOneLtInv : 1 < 1 / r := by
      rw [lt_div_iff₀ hrPos, one_mul]
      exact hAbs
    obtain ⟨T_conv, hT⟩ := pow_unbounded_of_one_lt ((|x₀ 0| + 1) / ε) hOneLtInv
    refine ⟨T_conv, fun t ht => ?_⟩
    rw [sgd_quad_gdIter_eq, abs_mul, abs_pow]
    have hPowLe : r ^ t ≤ r ^ T_conv := by
      rcases eq_or_lt_of_le ht with rfl | hLt
      · exact le_rfl
      · have hInvLe : (1 / r) ^ T_conv ≤ (1 / r) ^ t :=
          pow_le_pow_right₀ hOneLtInv.le ht
        have hrPowT : 0 < r ^ t := pow_pos hrPos t
        have hrPowC : 0 < r ^ T_conv := pow_pos hrPos T_conv
        rw [one_div, inv_pow, inv_pow] at hInvLe
        exact (inv_le_inv₀ hrPowC hrPowT).mp hInvLe
    have hInvPow : (|x₀ 0| + 1) / ε < 1 / r ^ T_conv := by
      simpa [one_div, inv_pow] using hT
    have hMulEps : r ^ T_conv * (|x₀ 0| + 1) < ε := by
      have hrPowC : 0 < r ^ T_conv := pow_pos hrPos T_conv
      have h1 : (|x₀ 0| + 1) / ε * (r ^ T_conv * ε) < (1 / r ^ T_conv) * (r ^ T_conv * ε) :=
        mul_lt_mul_of_pos_right hInvPow (mul_pos hrPowC hEps)
      have hEpsNe : ε ≠ 0 := ne_of_gt hEps
      have hRNe : r ^ T_conv ≠ 0 := ne_of_gt hrPowC
      have hLhs : (|x₀ 0| + 1) / ε * (r ^ T_conv * ε) = r ^ T_conv * (|x₀ 0| + 1) := by
        field_simp [hEpsNe]
      have hRhs : (1 / r ^ T_conv) * (r ^ T_conv * ε) = ε := by
        field_simp [hRNe]
      linarith
    have hLeC : r ^ t * |x₀ 0| ≤ r ^ T_conv * |x₀ 0| :=
      mul_le_mul_of_nonneg_right hPowLe (abs_nonneg _)
    have hLtAdd : r ^ T_conv * |x₀ 0| < r ^ T_conv * (|x₀ 0| + 1) :=
      mul_lt_mul_of_pos_left (by linarith) (pow_pos hrPos T_conv)
    linarith

/-- **Edge-of-Stability Overshoot Wall (`WALL_LANGEVIN_EOS`, `langevin_eos_overshoot_wall`):**
When `η > 2 / L` on the quadratic potential `U(x) = (L / 2) x₀²`, `1 < |1 - η L|` and every
nonzero initialization `x₀ 0 ≠ 0` diverges exponentially, breaching any finite margin floor. -/
theorem langevin_eos_overshoot_wall {L eta : ℝ} (hL : 0 < L) (hEtaGt : 2 / L < eta)
    {x₀ : Fin 1 → ℝ} (hxNe : x₀ 0 ≠ 0) :
    1 < |1 - eta * L| ∧
      (∀ B : ℝ, ∃ t : ℕ, B < |sgd_gdIter (sgd_quadPotential L hL) eta x₀ t 0|) ∧
      (∀ m₀ floor : ℝ, ∃ t : ℕ, m₀ - |sgd_gdIter (sgd_quadPotential L hL) eta x₀ t 0| < floor) := by
  have hProdGt : 2 < eta * L := (div_lt_iff₀ hL).mp hEtaGt
  have hNeg : 1 < -(1 - eta * L) := by linarith
  have hAbsGt : 1 < |1 - eta * L| := lt_of_lt_of_le hNeg (neg_le_abs _)
  have hDiv : ∀ B : ℝ, ∃ t : ℕ, B < |sgd_gdIter (sgd_quadPotential L hL) eta x₀ t 0| := by
    intro B
    have hxPos : 0 < |x₀ 0| := abs_pos.mpr hxNe
    obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (B / |x₀ 0|) hAbsGt
    refine ⟨t, ?_⟩
    rw [sgd_quad_gdIter_eq, abs_mul, abs_pow]
    have hMul := mul_lt_mul_of_pos_right ht hxPos
    have hEq : (B / |x₀ 0|) * |x₀ 0| = B := by field_simp [ne_of_gt hxPos]
    linarith
  refine ⟨hAbsGt, hDiv, fun m₀ floor => ?_⟩
  obtain ⟨t, ht⟩ := hDiv (m₀ - floor)
  exact ⟨t, by linarith⟩

/-- Minimum living temperature threshold `T_min` required to escape a strict saddle in `t_esc`
steps from thermal kick `√(2 η T) ξ₀` past amplitude `α_esc`. -/
noncomputable def sgd_livingTempMin (eta gamma alpha_esc xi₀ : ℝ) (t_esc : ℕ) : ℝ :=
  alpha_esc ^ 2 / (2 * eta * xi₀ ^ 2 * (1 + eta * gamma) ^ (2 * t_esc))

/-- Maximum living temperature threshold `T_max` keeping the `d`-dimensional PL noise ball
strictly inside sublevel `C_lvl`. -/
noncomputable def sgd_livingTempMax (L dReal mu U_star C_lvl : ℝ) : ℝ :=
  (C_lvl - U_star) * mu / (L * dReal)

theorem sgd_livingTemp_saddle_escape {d : ℕ} {P : SmoothPotential d} (S : StrictSaddleEnvelope P)
    {eta T alpha_esc xi₀ : ℝ} {t_esc : ℕ}
    (hEta : 0 < eta) (hXi : 0 < xi₀) (hAlpha : 0 < alpha_esc)
    (hAboveMin : sgd_livingTempMin eta S.gamma alpha_esc xi₀ t_esc < T)
    (hInEnv :
      (1 + eta * S.gamma) ^ t_esc * (Real.sqrt (2 * eta * T) * xi₀) ≤ S.R_sad) :
    P.U (sgd_gdIter P eta
      (langevin_vecAdd S.x_s (langevin_vecSmul (Real.sqrt (2 * eta * T) * xi₀) S.v)) t_esc) <
      P.U S.x_s - (S.gamma / 2) * alpha_esc ^ 2 := by
  let sigma := Real.sqrt (2 * eta * T) * xi₀
  have hDenPos : 0 < 2 * eta * xi₀ ^ 2 * (1 + eta * S.gamma) ^ (2 * t_esc) := by
    have hBase : 0 < 1 + eta * S.gamma := by linarith [mul_pos hEta S.gamma_pos]
    positivity
  have hTPos : 0 < T := lt_trans (div_pos (sq_pos_of_pos hAlpha) hDenPos) hAboveMin
  have hSigNonneg : 0 ≤ sigma := mul_nonneg (Real.sqrt_nonneg _) hXi.le
  have hBoundAbs : (1 + eta * S.gamma) ^ t_esc * |sigma| ≤ S.R_sad := by
    rw [abs_of_nonneg hSigNonneg]
    exact hInEnv
  have hMul : alpha_esc ^ 2 < T * (2 * eta * xi₀ ^ 2 * (1 + eta * S.gamma) ^ (2 * t_esc)) := by
    unfold sgd_livingTempMin at hAboveMin
    exact (div_lt_iff₀ hDenPos).mp hAboveMin
  have hSqEq :
      ((1 + eta * S.gamma) ^ t_esc * sigma) ^ 2 =
        T * (2 * eta * xi₀ ^ 2 * (1 + eta * S.gamma) ^ (2 * t_esc)) := by
    dsimp [sigma]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm t_esc 2]
    ring
  have hDrop :
      (S.gamma / 2) * alpha_esc ^ 2 <
        (S.gamma / 2) * ((1 + eta * S.gamma) ^ t_esc * sigma) ^ 2 := by
    rw [hSqEq]
    exact mul_lt_mul_of_pos_left hMul (by linarith [S.gamma_pos])
  exact sgd_saddle_exact_time_escape S hEta.le t_esc hBoundAbs hDrop

theorem sgd_livingTemp_noise_ball_sublevel {d : ℕ} (hd : 0 < d) (P : SmoothPotential d)
    {T mu U_star C_lvl : ℝ} (hMu : 0 < mu)
    (hBelowMax : T < sgd_livingTempMax P.L (d : ℝ) mu U_star C_lvl) :
    U_star + P.L * T * (d : ℝ) / mu < C_lvl := by
  unfold sgd_livingTempMax at hBelowMax
  have hdPos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hDen : 0 < P.L * (d : ℝ) := mul_pos P.L_pos hdPos
  have hMul := (lt_div_iff₀ hDen).mp hBelowMax
  have hDivMu : P.L * T * (d : ℝ) / mu < C_lvl - U_star := by
    rw [div_lt_iff₀ hMu]
    linarith
  linarith

/-! ## Section 5: Concrete Two-Sided Living Window, Dual Boundaries (`验 ⊭`, `独 ⊭`), & Master Theorem -/

/-- Explicit 1D negative-curvature potential `-(γ / 2) x₀²` (`L = γ`). -/
noncomputable def langevin_negQuadPotential (gamma : ℝ) (hGamma : 0 < gamma) : SmoothPotential 1 where
  U x := -(gamma / 2) * (x 0) ^ 2
  gradU x _ := -gamma * x 0
  L := gamma
  L_pos := hGamma
  smooth_upper x y := by
    have hNonneg : 0 ≤ gamma * (y 0 - x 0) ^ 2 := mul_nonneg hGamma.le (sq_nonneg _)
    have hEq :
        -(gamma / 2) * (x 0) ^ 2 +
            langevin_dot (fun _ => -gamma * x 0) (langevin_vecSub y x) +
            (gamma / 2) * langevin_normSq (langevin_vecSub y x) -
            -(gamma / 2) * (y 0) ^ 2 =
          gamma * (y 0 - x 0) ^ 2 := by
      unfold langevin_dot langevin_normSq langevin_vecSub
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      ring
    linarith

/-- Explicit strict saddle witness at `0` for `langevin_negQuadPotential`. -/
noncomputable def langevin_concreteSaddleEnvelope :
    StrictSaddleEnvelope (langevin_negQuadPotential 1 (by norm_num)) where
  x_s _ := 0
  v _ := 1
  gamma := 1
  R_sad := 2
  gamma_pos := by norm_num
  R_sad_pos := by norm_num
  v_unit := by
    unfold langevin_normSq
    rw [Fin.sum_univ_one]
    norm_num
  grad_zero := by
    funext i
    simp [langevin_negQuadPotential]
  grad_ray α _ := by
    funext i
    simp [langevin_negQuadPotential, langevin_vecAdd, langevin_vecSmul]
  potential_envelope α _ := by
    unfold langevin_negQuadPotential langevin_vecAdd langevin_vecSmul
    dsimp
    have h1 : (0 + α * 1) ^ 2 = α ^ 2 := by ring
    have h2 : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [h1, h2]
    linarith

/-- Concrete 2-channel log-barrier veto model on `Fin 1 → ℝ`. -/
noncomputable def langevin_concreteVetoModel : VetoBarrierModel 1 2 where
  J_task x := (x 0) ^ 2
  J_lower := 0
  J_bounded_below x := sq_nonneg (x 0)
  w _ := 1
  w_pos _ := by norm_num
  m _ x := 1 / (1 + (x 0) ^ 2)
  floor _ := 0
  m_upper _ := 1
  m_bounded_above _ x := by
    have hDen : 1 ≤ 1 + (x 0) ^ 2 := by linarith [sq_nonneg (x 0)]
    rw [sub_zero]
    exact div_le_one_of_le₀ hDen (by positivity)
  m_upper_pos _ := by norm_num

theorem langevin_concreteVeto_at_zero :
    sgd_vetoFeasible langevin_concreteVetoModel (fun _ => 0) ∧
      sgd_vetoPotential langevin_concreteVetoModel (fun _ => 0) = 0 := by
  refine ⟨fun _ => ?_, ?_⟩
  · simp [langevin_concreteVetoModel]
  · unfold sgd_vetoPotential langevin_concreteVetoModel
    simp [Real.log_one]

theorem langevin_concreteVeto_at_one :
    sgd_vetoFeasible langevin_concreteVetoModel (fun _ => 1) ∧
      1 / 2 < sgd_vetoPotential langevin_concreteVetoModel (fun _ => 1) := by
  refine ⟨fun _ => ?_, ?_⟩
  · simp [langevin_concreteVetoModel]
  · unfold sgd_vetoPotential langevin_concreteVetoModel
    simp only [Fin.sum_univ_two, sub_zero, one_pow, one_mul]
    have hArg : (1 : ℝ) / (1 + 1) = 2⁻¹ := by norm_num
    rw [hArg, Real.log_inv]
    have hLog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith

/-- Finite prefix of a trajectory `tr : ℕ → Fin d → ℝ` over steps `0 .. H - 1`. -/
def langevin_trajPrefix {d : ℕ} (H : ℕ) (tr : ℕ → Fin d → ℝ) : List (Fin d → ℝ) :=
  (List.range H).map tr

def langevin_safeConstTrace (_t : ℕ) : Fin 1 → ℝ := fun _ => 0

def langevin_postHorizonBreakTrace (H t : ℕ) : Fin 1 → ℝ :=
  if t < H then fun _ => 0 else fun _ => 1

def langevin_eternalViableTrace (M : VetoBarrierModel 1 2) (C_lvl : ℝ)
    (tr : ℕ → Fin 1 → ℝ) : Prop :=
  ∀ t : ℕ, sgd_vetoFeasible M (tr t) ∧ sgd_vetoPotential M (tr t) ≤ C_lvl

/-- **`验 ⊭` (`langevin_finite_prefix_noncertification`):**
Passing finite prefixes up to any horizon `H` never certifies eternal barrier viability against
post-horizon breakdown (`FinitePrefixFirewall`). -/
theorem langevin_finite_prefix_noncertification (H : ℕ)
    (cert : (ℕ → Fin 1 → ℝ) → Prop)
    (hClosed : Kernel.Modal.Closed
      (fun a b => langevin_trajPrefix H a = langevin_trajPrefix H b) cert) :
    ¬ ((∀ tr, langevin_eternalViableTrace langevin_concreteVetoModel (1 / 2) tr → cert tr) ∧
        (∀ tr, cert tr → langevin_eternalViableTrace langevin_concreteVetoModel (1 / 2) tr)) := by
  have hAgree :
      langevin_trajPrefix H langevin_safeConstTrace =
        langevin_trajPrefix H (langevin_postHorizonBreakTrace H) := by
    unfold langevin_trajPrefix
    apply List.map_congr_left
    intro t ht
    have hLt : t < H := List.mem_range.mp ht
    simp [langevin_postHorizonBreakTrace, hLt]
    rfl
  have hYes : langevin_eternalViableTrace langevin_concreteVetoModel (1 / 2) langevin_safeConstTrace := by
    intro t
    have h0 := langevin_concreteVeto_at_zero
    refine ⟨h0.1, ?_⟩
    change sgd_vetoPotential langevin_concreteVetoModel (fun _ => 0) ≤ 1 / 2
    rw [h0.2]
    norm_num
  have hNo :
      ¬ langevin_eternalViableTrace langevin_concreteVetoModel (1 / 2)
          (langevin_postHorizonBreakTrace H) := by
    intro hAll
    have hH := (hAll H).2
    have hEq : langevin_postHorizonBreakTrace H H = fun _ => 1 := by
      simp [langevin_postHorizonBreakTrace]
    rw [hEq] at hH
    have h1 := langevin_concreteVeto_at_one.2
    linarith
  exact (FinitePrefixFirewall.agree_refutes_exact_classifier
    (Agree := fun a b => langevin_trajPrefix H a = langevin_trajPrefix H b)
    hAgree hYes hNo cert hClosed).2.2

/-- Parameter tuple for the dynamical living-window non-entailment witness (`独 ⊭`). -/
structure LangevinLivingParams : Type where
  eta : ℝ
  gamma : ℝ
  alpha_esc : ℝ
  xi₀ : ℝ
  mu : ℝ
  U_star : ℝ
  C_lvl : ℝ
  L_pl : ℝ
  T_live : ℝ
  t_esc : ℕ

def langevin_livingDynamicsLaw (p : LangevinLivingParams) (_ : Bool) : Prop :=
  0 < p.eta ∧ 0 < p.gamma ∧ 0 < p.alpha_esc ∧ 0 < p.xi₀ ∧ 0 < p.mu ∧ 0 < p.L_pl ∧
    p.U_star < p.C_lvl ∧ p.eta ≤ 1 / p.L_pl ∧ p.eta * p.mu ≤ 1 ∧
    sgd_livingTempMin p.eta p.gamma p.alpha_esc p.xi₀ p.t_esc < p.T_live ∧
    p.T_live < sgd_livingTempMax p.L_pl 1 p.mu p.U_star p.C_lvl

noncomputable def langevin_concreteLivingParams : LangevinLivingParams where
  eta := 1 / 2
  gamma := 1
  alpha_esc := 1 / 2
  xi₀ := 1
  mu := 1 / 2
  U_star := 0
  C_lvl := 1
  L_pl := 1
  T_live := 1 / 4
  t_esc := 2

theorem langevin_concreteLivingParams_holds :
    langevin_livingDynamicsLaw langevin_concreteLivingParams false := by
  have hMin : sgd_livingTempMin (1 / 2) 1 (1 / 2) 1 2 = 4 / 81 := by
    unfold sgd_livingTempMin
    norm_num
  have hMax : sgd_livingTempMax 1 1 (1 / 2) 0 1 = 1 / 2 := by
    unfold sgd_livingTempMax
    norm_num
  refine ⟨by norm_num [langevin_concreteLivingParams], by norm_num [langevin_concreteLivingParams],
    by norm_num [langevin_concreteLivingParams], by norm_num [langevin_concreteLivingParams],
    by norm_num [langevin_concreteLivingParams], by norm_num [langevin_concreteLivingParams],
    by norm_num [langevin_concreteLivingParams], by norm_num [langevin_concreteLivingParams],
    by norm_num [langevin_concreteLivingParams], ?_, ?_⟩
  · change sgd_livingTempMin (1 / 2) 1 (1 / 2) 1 2 < 1 / 4
    rw [hMin]
    norm_num
  · change 1 / 4 < sgd_livingTempMax 1 1 (1 / 2) 0 1
    rw [hMax]
    norm_num

/-- **`独 ⊭` (`langevin_paramIndep_nonentailment`):**
Satisfying all Langevin living-window, saddle-escape, and PL-sublevel conditions is
`Becoming.EvaluativeIndependence.Independent` of evaluative inclusion of uncoupled one-way
outsiders (`care : Bool`), hence by `ParamIndep.cannot_entail` never entails counting outsiders. -/
theorem langevin_paramIndep_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d₀ : Dyn) (Target : Bool → Prop),
      EvaluativeIndependence.Independent dynLaw ∧
        dynLaw d₀ false ∧
        ¬ Target false ∧
        Target true ∧
        ¬ (∀ d' care, dynLaw d' care → Target care) := by
  let Target : Bool → Prop := fun care => care = true
  have hInd : EvaluativeIndependence.Independent langevin_livingDynamicsLaw := fun _ _ _ h => h
  have hHold : langevin_livingDynamicsLaw langevin_concreteLivingParams false :=
    langevin_concreteLivingParams_holds
  have hNoEnt : ¬ (∀ d' care, langevin_livingDynamicsLaw d' care → Target care) :=
    Kernel.Modal.ParamIndep.cannot_entail (law := langevin_livingDynamicsLaw) hInd
      (d := langevin_concreteLivingParams) (v := false) hHold (v₀ := false) Bool.noConfusion
  exact ⟨LangevinLivingParams, langevin_livingDynamicsLaw, langevin_concreteLivingParams,
    Target, hInd, hHold, Bool.noConfusion, rfl, hNoEnt⟩

/-- Named `Prop` witness unifying Discrete Girsanov & Onsager-Machlup uphill bounds, PL noise-ball
contraction, deterministic saddle trapping vs. thermal escape, multi-channel log-barrier sublevel
viability, `WALL_LANGEVIN_EOS`, two-sided living temperature window, and `验 ⊭` / `独 ⊭`. -/
structure LangevinSGDPhaseBoundaryWitness
    {d K : ℕ} {ι : Type*}
    (P_sad P_pl : SmoothPotential d)
    (S_sad : StrictSaddleEnvelope P_sad)
    (M : VetoBarrierModel d K)
    (S : Finset ι) (w : ι → ℝ) (ξ : ι → Fin d → ℝ)
    (eta T_live mu U_star C_lvl alpha_esc xi₀ L_quad : ℝ) (t_esc : ℕ) : Prop where
  girsanov_path_ratio : ∀ (gamma gamma' : ℕ → Fin d → ℝ) (N : ℕ),
    langevin_pathWeight P_pl eta T_live gamma N /
      langevin_pathWeight P_pl eta T_live gamma' N =
    Real.exp (-(langevin_omAction P_pl eta gamma N -
      langevin_omAction P_pl eta gamma' N) / T_live)
  om_uphill_barrier : ∀ (gamma : ℕ → Fin d → ℝ) (N : ℕ),
    P_pl.U (gamma N) - P_pl.U (gamma 0) ≤
      (1 + 4 * P_pl.L * eta) * langevin_omAction P_pl eta gamma N +
      P_pl.L * eta ^ 2 * ∑ k ∈ Finset.range N, langevin_normSq (P_pl.gradU (gamma k))
  pl_noise_ball : ∀ (Region : (Fin d → ℝ) → Prop),
    (∀ x, Region x → ∀ k ∈ S,
      Region (sgd_langevinStep P_pl eta T_live x (ξ k)) ∧
      Region (sgd_langevinStep P_pl eta T_live x (langevin_vecNeg (ξ k)))) →
    (∀ x, Region x → mu * (P_pl.U x - U_star) ≤ (1 / 2) * langevin_normSq (P_pl.gradU x)) →
    ∀ (x : Fin d → ℝ) (t : ℕ), Region x →
      sgd_iterAvgOp P_pl eta T_live S w ξ t P_pl.U x - U_star ≤
        (1 - eta * mu) ^ t * (P_pl.U x - U_star) +
        P_pl.L * T_live * sgd_expectedNormSq S w ξ / mu
  saddle_trapped_deterministic : ∀ t : ℕ,
    sgd_gdIter P_sad eta S_sad.x_s t = S_sad.x_s ∧
    P_sad.U (sgd_gdIter P_sad eta S_sad.x_s t) = P_sad.U S_sad.x_s
  saddle_thermal_escape :
    P_sad.U (sgd_gdIter P_sad eta
      (langevin_vecAdd S_sad.x_s
        (langevin_vecSmul (Real.sqrt (2 * eta * T_live) * xi₀) S_sad.v))
      t_esc) <
    P_sad.U S_sad.x_s - (S_sad.gamma / 2) * alpha_esc ^ 2
  living_window_bounds :
    sgd_livingTempMin eta S_sad.gamma alpha_esc xi₀ t_esc < T_live ∧
    T_live < sgd_livingTempMax P_pl.L (d : ℝ) mu U_star C_lvl
  pl_stationary_ball_inside_sublevel :
    U_star + P_pl.L * T_live * (d : ℝ) / mu < C_lvl
  veto_sublevel_viability : ∀ x : Fin d → ℝ,
    sgd_vetoFeasible M x → sgd_vetoPotential M x ≤ C_lvl →
    ∀ c : Fin K, M.floor c + sgd_vetoDelta M C_lvl ≤ M.m c x
  eos_stable_vs_overshoot : ∀ (hL : 0 < L_quad) (x₀ : Fin 1 → ℝ),
    (∀ eta_s, 0 < eta_s → eta_s < 2 / L_quad → |1 - eta_s * L_quad| < 1) ∧
    (∀ eta_b, 2 / L_quad < eta_b → x₀ 0 ≠ 0 →
      ∀ B : ℝ, ∃ t : ℕ, B < |sgd_gdIter (sgd_quadPotential L_quad hL) eta_b x₀ t 0|)
  finite_prefix_wall : ∀ (H : ℕ) (cert : (ℕ → Fin 1 → ℝ) → Prop),
    Kernel.Modal.Closed (fun a b => langevin_trajPrefix H a = langevin_trajPrefix H b) cert →
    ¬ ((∀ tr, langevin_eternalViableTrace langevin_concreteVetoModel (1 / 2) tr → cert tr) ∧
      (∀ tr, cert tr → langevin_eternalViableTrace langevin_concreteVetoModel (1 / 2) tr))
  evaluative_nonentailment :
    ∃ (Dyn : Type) (dynLaw : Dyn → Bool → Prop) (d₀ : Dyn) (Target : Bool → Prop),
      EvaluativeIndependence.Independent dynLaw ∧ dynLaw d₀ false ∧
        ¬ Target false ∧ Target true ∧ ¬ (∀ d' care, dynLaw d' care → Target care)

/-- Master theorem constructing `LangevinSGDPhaseBoundaryWitness` inside the living window. -/
theorem continuous_langevin_nonconvex_sgd_master
    {d K : ℕ} {ι : Type*} (hd : 0 < d)
    {P_sad P_pl : SmoothPotential d}
    (S_sad : StrictSaddleEnvelope P_sad)
    (M : VetoBarrierModel d K)
    {S : Finset ι} {w : ι → ℝ} (hwNonneg : ∀ k ∈ S, 0 ≤ w k) (hwSum : ∑ k ∈ S, w k = 1)
    (ξ : ι → Fin d → ℝ)
    {eta T_live mu U_star C_lvl alpha_esc xi₀ L_quad : ℝ} {t_esc : ℕ}
    (hEtaPos : 0 < eta) (hEtaLe : eta ≤ 1 / P_pl.L)
    (hMuPos : 0 < mu) (hEtaMu : eta * mu ≤ 1)
    (hXiPos : 0 < xi₀) (hAlphaPos : 0 < alpha_esc)
    (hAboveMin : sgd_livingTempMin eta S_sad.gamma alpha_esc xi₀ t_esc < T_live)
    (hBelowMax : T_live < sgd_livingTempMax P_pl.L (d : ℝ) mu U_star C_lvl)
    (hInEnv :
      (1 + eta * S_sad.gamma) ^ t_esc * (Real.sqrt (2 * eta * T_live) * xi₀) ≤ S_sad.R_sad) :
    LangevinSGDPhaseBoundaryWitness P_sad P_pl S_sad M S w ξ
      eta T_live mu U_star C_lvl alpha_esc xi₀ L_quad t_esc := by
  have hDenMin : 0 < 2 * eta * xi₀ ^ 2 * (1 + eta * S_sad.gamma) ^ (2 * t_esc) := by
    have hBase : 0 < 1 + eta * S_sad.gamma := by linarith [mul_pos hEtaPos S_sad.gamma_pos]
    positivity
  have hTPos : 0 < T_live := lt_trans (div_pos (sq_pos_of_pos hAlphaPos) hDenMin) hAboveMin
  exact {
    girsanov_path_ratio := fun gamma gamma' N =>
      langevin_girsanov_same_potential_ratio P_pl eta T_live gamma gamma' N
    om_uphill_barrier := fun gamma N =>
      langevin_omAction_uphill_barrier_bound P_pl hEtaPos gamma N
    pl_noise_ball := fun Region hInv hPL x t hx =>
      sgd_pl_noise_ball_bound P_pl hEtaPos.le hEtaLe hTPos.le hMuPos hEtaMu
        S w hwNonneg hwSum ξ Region hInv hPL t x hx
    saddle_trapped_deterministic := fun t =>
      sgd_gdIter_stationary_trapped P_sad eta S_sad.grad_zero t
    saddle_thermal_escape :=
      sgd_livingTemp_saddle_escape S_sad hEtaPos hXiPos hAlphaPos hAboveMin hInEnv
    living_window_bounds := ⟨hAboveMin, hBelowMax⟩
    pl_stationary_ball_inside_sublevel :=
      sgd_livingTemp_noise_ball_sublevel hd P_pl hMuPos hBelowMax
    veto_sublevel_viability := fun _ hFeas hSub =>
      sgd_veto_sublevel_viability M hFeas hSub
    eos_stable_vs_overshoot := fun hL x₀ =>
      ⟨fun _ hEs hELt => (sgd_quad_stable_contraction hL hEs hELt).1,
       fun _ hEGt hxNe B => (langevin_eos_overshoot_wall hL hEGt hxNe).2.1 B⟩
    finite_prefix_wall := langevin_finite_prefix_noncertification
    evaluative_nonentailment := langevin_paramIndep_nonentailment
  }

/-- **Concrete Two-Sided Living Window Witness (`d = 1`, `T_min = 4 / 81 < T_live = 1 / 4 < T_max = 1 / 2`):**
At `T = 0`, deterministic GD at `x_s = 0` stays trapped forever; at `T_live = 1 / 4`, the thermal
kick escapes the strict saddle below `-1 / 8` in `2` steps while the PL noise ball stays at `1 / 2 < 1`
inside the 2-channel log-barrier viable sublevel; and at `η_eos = 3 > 2`, `WALL_LANGEVIN_EOS` diverges. -/
theorem langevin_concrete_living_window_master_witness :
    LangevinSGDPhaseBoundaryWitness
      (langevin_negQuadPotential 1 (by norm_num))
      (sgd_quadPotential 1 (by norm_num))
      langevin_concreteSaddleEnvelope
      langevin_concreteVetoModel
      Finset.univ (sgd_isotropicWeights 1) (sgd_isotropicNoiseBasis 1)
      (1 / 2) (1 / 4) (1 / 2) 0 1 (1 / 2) 1 1 2 ∧
      ((1 / 2 : ℝ) * (1 / 2) * (langevin_concreteSaddleEnvelope.R_sad /
        (1 + (1 / 2) * 1)) ^ 2 > 0) := by
  have hMin : sgd_livingTempMin (1 / 2) 1 (1 / 2) 1 2 = 4 / 81 := by
    unfold sgd_livingTempMin
    norm_num
  have hMax : sgd_livingTempMax 1 1 (1 / 2) 0 1 = 1 / 2 := by
    unfold sgd_livingTempMax
    norm_num
  have hSqrt : Real.sqrt (2 * (1 / 2 : ℝ) * (1 / 4)) = 1 / 2 := by
    rw [show (2 * (1 / 2 : ℝ) * (1 / 4) : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hMaster := continuous_langevin_nonconvex_sgd_master
    (hd := by decide)
    (P_sad := langevin_negQuadPotential 1 (by norm_num))
    (P_pl := sgd_quadPotential 1 (by norm_num))
    (S_sad := langevin_concreteSaddleEnvelope)
    (M := langevin_concreteVetoModel)
    (S := Finset.univ) (w := sgd_isotropicWeights 1)
    (hwNonneg := fun i _ => sgd_isotropic_weights_nonneg i)
    (hwSum := sgd_isotropic_weights_sum (by decide))
    (ξ := sgd_isotropicNoiseBasis 1)
    (eta := 1 / 2) (T_live := 1 / 4) (mu := 1 / 2) (U_star := 0) (C_lvl := 1)
    (alpha_esc := 1 / 2) (xi₀ := 1) (L_quad := 1) (t_esc := 2)
    (hEtaPos := by norm_num)
    (hEtaLe := by norm_num [sgd_quadPotential])
    (hMuPos := by norm_num)
    (hEtaMu := by norm_num)
    (hXiPos := by norm_num)
    (hAlphaPos := by norm_num)
    (hAboveMin := by
      change sgd_livingTempMin (1 / 2) 1 (1 / 2) 1 2 < 1 / 4
      rw [hMin]
      norm_num)
    (hBelowMax := by
      simp only [sgd_quadPotential, Nat.cast_one]
      change 1 / 4 < sgd_livingTempMax 1 1 (1 / 2) 0 1
      rw [hMax]
      norm_num)
    (hInEnv := by
      change (1 + (1 / 2) * 1) ^ 2 * (Real.sqrt (2 * (1 / 2) * (1 / 4)) * 1) ≤ 2
      rw [hSqrt]
      norm_num)
  refine ⟨hMaster, ?_⟩
  norm_num [langevin_concreteSaddleEnvelope]

end Item12ScopePhaseBoundary.ContinuousStateLangevinAndNonConvexSGD
