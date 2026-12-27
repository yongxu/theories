import Dao.Learning.Neural.SymmetrySplitting
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Quantitative saddle-escape amplification dynamics, phase boundaries, and observation splits

This module extends the static second-variation analysis of
`Dao.Learning.Neural.SymmetrySplitting` to discrete and continuous **quantitative
saddle-escape amplification dynamics** for `m ≥ 2` identical units trained under a
permutation-invariant loss with no preset role menu and no preset splitting direction
in the update rule. It does **not** prove qualitative distinction genesis from exact
symmetry (the trajectory premise `hpriv : w₀ 0 ≠ w₀ 1` already separates `NonzeroInput`
qualitatively at `t = 0`).

**Main theorem.** `transversePhaseDichotomy`: around a symmetric saddle with
self-adjoint transverse curvature `M` and identity weight decay `γ`, the
critical decay `γ_c = -λ_M` separates exponential separation in explicit finite
steps (`γ < γ_c`, from any private perturbation with nonzero projection on a
negative transverse eigendirection) from exponential collapse back to the
identical-unit diagonal (`γ > γ_c`, under the tight gradient step-size bound).
**Main theorem.** `nlBreakingFiniteSeparation`: for a concrete permutation-symmetric
two-unit nonlinear committee loss with quadratic activation and L₂ decay (with no
linearization), exact gradient descent from any off-diagonal point in the basin
for `0 ≤ γ < 1` separates the units beyond any macroscopic threshold `ε < 2√(1-γ)`
in explicit finite steps and remains separated thereafter, whereas `γ > 1`
collapses exponentially (`nlCollapseAboveThreshold`) and diagonal starts stay
trapped (`nlDiagonalTrapsEvenBelowThreshold`).
**Main theorem.** `nlSplittingBreaksClosedInputIntrinsic`: once exact nonlinear
gradient descent crosses the separation threshold, both the permutation-invariant
committee output (at the symmetric saddle) and the permutation-invariant unit
spread (relative to the entire identical-unit diagonal) strictly refine the
coarse observation relation via `Dao.Core.Kernel.Observation.wideningRefinesSeparates`
and turn an input-intrinsic predicate from `FiberSplit` into `Observation.Closed`.
**Main theorem.** `finiteLogCannotCertifyNoBreak` and `symmetryDynamicsDoesNotEntailNorm`:
finite-horizon threshold logs cannot certify either that a symmetric saddle will
never break or that an emerged split will persist under a later decay jump
(`Dao.Core.Kernel.FiniteLog`), and symmetry-breaking dynamics alone entails no
normative evaluation admitting a rival stance (`Dao.Core.Kernel.Boundaries.ParamIndep`).

Honest scope (narrowed):
- Proved here: iterated equivariant and common-noise diagonal trapping; exact
  discrete and continuous linearized transverse trajectories in any real inner
  product space with `m ≥ 2` identical units; exact phase dichotomy at `γ_c` and
  non-amplification when `M = 0`; an exact non-linearized two-unit quartic
  committee witness (breaking, collapse, diagonal trap, and non-vacuous numerical
  instantiation); observation widening via `Dao.Core.Kernel.Observation`; and the
  finite-log and parameter-independence walls.
- **Qualitative vs. quantitative separation note:** in `nlBreakingFiniteSeparation` and
  `nlSplittingBreaksClosedInputIntrinsic`, the premise `hpriv : w₀ 0 ≠ w₀ 1` already
  separates `NonzeroInput` qualitatively at `t = 0` (via `unitSpread w₀`, since
  `(w₀ 0 - w₀ 1)^2 > 0`); the substantive role of `nlTraj` is quantitative amplitude
  amplification to `|w_t 0 - w_t 1| ≥ ε` in explicit finite steps.
- **Empirical cross-check (`empirical/synthetic/rediscovering-rigor-v1/RESULTS.md`, Exp 2):**
  `F5crit` passes (`4/4` conditions within `2.03%–20.57%` of pre-registered `γ_c`, `0` ordering
  violations); deterministic `51:49` `tinybias_gd` matches the same `γ_c` boundary (`6.7%–21.8%`
  rel. error), confirming the transverse Hessian instability governs the phase boundary regardless
  of asymmetry source. The secondary modular-relearning payoff `F5b` is `DEFEATED` (`p = 0.952`).
- Not proved here: stochastic differential equation exit times under private
  finite-sample noise, deep multi-layer non-convex architectures beyond the
  block-Hessian model and the two-unit nonlinear committee witness, or any
  normative claim about whether role specialization is desirable.
-/

namespace Dao.Learning.Neural.SymmetrySplittingDynamics

noncomputable section

open scoped BigOperators RealInnerProductSpace
open Finset
open Dao.Learning.Neural.SymmetrySplitting
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries

/-! ## 1. Permutation-equivariant trajectories and diagonal trapping -/

section EquivariantTrajectories

variable {X : Type*} {m : ℕ}

/-- An update rule commutes with all unit permutations (no role labels or unit privilege). -/
def PermEquivariant (U : (Fin m → X) → (Fin m → X)) : Prop :=
  ∀ (σ : Equiv.Perm (Fin m)) (w : Fin m → X), U (w ∘ σ) = U w ∘ σ

/-- All `m` units carry the exact same parameter vector. -/
def OnDiagonal (w : Fin m → X) : Prop :=
  ∀ i j : Fin m, w i = w j

/-- Discrete trajectory generated by iterating `U` from `w₀`. -/
def traj (U : (Fin m → X) → (Fin m → X)) (w₀ : Fin m → X) : ℕ → (Fin m → X)
  | 0 => w₀
  | t + 1 => U (traj U w₀ t)

@[simp] theorem trajZero (U : (Fin m → X) → (Fin m → X)) (w₀ : Fin m → X) :
    traj U w₀ 0 = w₀ := rfl

@[simp] theorem trajSucc (U : (Fin m → X) → (Fin m → X)) (w₀ : Fin m → X) (t : ℕ) :
    traj U w₀ (t + 1) = U (traj U w₀ t) := rfl

/-- Permuting the initial units permutes every step of an equivariant trajectory. -/
theorem equivariantTrajCommutes {U : (Fin m → X) → (Fin m → X)}
    (hU : PermEquivariant U) (σ : Equiv.Perm (Fin m)) (w₀ : Fin m → X) :
    ∀ t : ℕ, traj U (w₀ ∘ σ) t = traj U w₀ t ∘ σ
  | 0 => rfl
  | t + 1 => by
      simp only [trajSucc, equivariantTrajCommutes hU σ w₀ t, hU σ]

/-- Any permutation-equivariant update traps diagonal initial states on the diagonal forever. -/
theorem equivariantTrajKeepsDiagonal {U : (Fin m → X) → (Fin m → X)}
    (hU : PermEquivariant U) {w₀ : Fin m → X} (hDiag : OnDiagonal w₀) :
    ∀ t : ℕ, OnDiagonal (traj U w₀ t)
  | 0 => hDiag
  | t + 1 => fun i j =>
      equivariantKeepsDiagonal U hU (traj U w₀ t) (equivariantTrajKeepsDiagonal hU hDiag t) i j

/-- Trajectory driven by a local rule reading a permutation-invariant shared statistic `S`
and a time-varying common noise draw `ξ t` broadcast identically to all units. -/
def commonNoiseTraj {Y N : Type*} (F : X → Y → N → X) (S : (Fin m → X) → Y)
    (ξ : ℕ → N) (w₀ : Fin m → X) : ℕ → (Fin m → X)
  | 0 => w₀
  | t + 1 => fun i => F (commonNoiseTraj F S ξ w₀ t i) (S (commonNoiseTraj F S ξ w₀ t)) (ξ t)

/-- Shared broadcast statistics and common noise draws can never split identical units at any step. -/
theorem commonNoiseTrajKeepsDiagonal {Y N : Type*} (F : X → Y → N → X)
    (S : (Fin m → X) → Y) (hS : ∀ (σ : Equiv.Perm (Fin m)) w, S (w ∘ σ) = S w)
    (ξ : ℕ → N) {w₀ : Fin m → X} (hDiag : OnDiagonal w₀) :
    ∀ t : ℕ, OnDiagonal (commonNoiseTraj F S ξ w₀ t)
  | 0 => hDiag
  | t + 1 => fun i j =>
      commonNoiseKeepsDiagonal F S hS (ξ t) (commonNoiseTraj F S ξ w₀ t)
        (commonNoiseTrajKeepsDiagonal F S hS ξ hDiag t) i j

/-- On a normed parameter space, any equivariant trajectory from a diagonal start keeps all
pairwise unit distances identically zero at every step. -/
theorem onDiagonalNormDiffZero {V : Type*} [NormedAddCommGroup V]
    {U : (Fin m → V) → (Fin m → V)} (hU : PermEquivariant U)
    {w₀ : Fin m → V} (hDiag : OnDiagonal w₀) (t : ℕ) (i j : Fin m) :
    ‖traj U w₀ t i - traj U w₀ t j‖ = 0 := by
  rw [equivariantTrajKeepsDiagonal hU hDiag t i j, sub_self, norm_zero]

end EquivariantTrajectories

/-! ## 2. General `m`-unit block-Hessian discrete and continuous dynamics -/

section LinearizedDynamics

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Self-adjointness of a linear operator with respect to the real inner product. -/
def IsSymmOp (T : V →ₗ[ℝ] V) : Prop :=
  ∀ x y : V, ⟪T x, y⟫ = ⟪x, T y⟫

/-- Bilinear form induced by a linear operator `T` via `⟪x, T y⟫`. -/
def toBilin (T : V →ₗ[ℝ] V) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ (fun x y => ⟪x, T y⟫)
    (fun x₁ x₂ y => inner_add_left x₁ x₂ (T y))
    (fun c x y => real_inner_smul_left x (T y) c)
    (fun x y₁ y₂ => by dsimp only; rw [map_add, inner_add_right])
    (fun c x y => by dsimp only; rw [map_smul, real_inner_smul_right]; rfl)

@[simp] theorem toBilinApply (T : V →ₗ[ℝ] V) (x y : V) :
    toBilin T x y = ⟪x, T y⟫ := rfl

theorem toBilinSub (A_op B_op : V →ₗ[ℝ] V) :
    toBilin A_op - toBilin B_op = toBilin (A_op - B_op) := by
  ext x y
  simp [toBilinApply, inner_sub_right]

theorem toBilinAdd (A_op B_op : V →ₗ[ℝ] V) :
    toBilin A_op + toBilin B_op = toBilin (A_op + B_op) := by
  ext x y
  simp [toBilinApply, inner_add_right]

theorem toBilinSmul (c : ℝ) (T : V →ₗ[ℝ] V) :
    c • toBilin T = toBilin (c • T) := by
  ext x y
  simp [toBilinApply, real_inner_smul_right]

theorem isSymmOpAdd {S T : V →ₗ[ℝ] V} (hS : IsSymmOp S) (hT : IsSymmOp T) :
    IsSymmOp (S + T) := by
  intro x y
  simp [inner_add_left, inner_add_right, hS x y, hT x y]

theorem isSymmOpSub {S T : V →ₗ[ℝ] V} (hS : IsSymmOp S) (hT : IsSymmOp T) :
    IsSymmOp (S - T) := by
  intro x y
  simp [inner_sub_left, inner_sub_right, hS x y, hT x y]

theorem isSymmOpSmul (c : ℝ) {T : V →ₗ[ℝ] V} (hT : IsSymmOp T) :
    IsSymmOp (c • T) := by
  intro x y
  simp [real_inner_smul_left, real_inner_smul_right, hT x y]

theorem isSymmOpId : IsSymmOp (LinearMap.id : V →ₗ[ℝ] V) :=
  fun _ _ => rfl

/-- Permutation-equivariant block Hessian operator at a symmetric point:
`(H_sym v) i = (A_op - B_op) (v i) + B_op (∑ j, v j)`. -/
def symBlockOp {m : ℕ} (A_op B_op : V →ₗ[ℝ] V) (v : Fin m → V) : Fin m → V :=
  fun i => (A_op - B_op) (v i) + B_op (∑ j, v j)

/-- `symBlockOp` commutes with every permutation of the `m` units. -/
theorem symBlockOpPermEquivariant {m : ℕ} (A_op B_op : V →ₗ[ℝ] V) :
    PermEquivariant (symBlockOp (m := m) A_op B_op) := by
  intro σ v
  funext i
  simp only [symBlockOp, Function.comp_apply]
  congr 1
  congr 1
  exact Equiv.sum_comp σ v

/-- The quadratic form of `symBlockOp A_op B_op` equals `SymmetrySplitting.blockForm`. -/
theorem symBlockOpQuadFormEqBlockForm {m : ℕ} (A_op B_op : V →ₗ[ℝ] V) (v : Fin m → V) :
    ∑ i, ⟪v i, symBlockOp A_op B_op v i⟫ = blockForm (toBilin A_op) (toBilin B_op) v := by
  rw [blockIdentity, toBilinSub]
  simp only [symBlockOp, inner_add_right, Finset.sum_add_distrib, toBilinApply]
  congr 1
  rw [← sum_inner]

/-- Discrete gradient descent step around the symmetric critical point `w* = (u_star, ..., u_star)`
with Hessian blocks `(A_op + γ • R_op, B_op)` and step size `η`. -/
def gdStepQuad {m : ℕ} (A_op B_op R_op : V →ₗ[ℝ] V) (γ η : ℝ) (u_star : V)
    (w : Fin m → V) : Fin m → V :=
  fun i => w i - η • symBlockOp (A_op + γ • R_op) B_op (fun j => w j - u_star) i

/-- `gdStepQuad` is strictly permutation-equivariant: no unit index or role target enters the rule. -/
theorem gdStepQuadPermEquivariant {m : ℕ} (A_op B_op R_op : V →ₗ[ℝ] V) (γ η : ℝ) (u_star : V) :
    PermEquivariant (gdStepQuad (m := m) A_op B_op R_op γ η u_star) := by
  intro σ w
  funext i
  simp only [gdStepQuad, Function.comp_apply]
  have h := congrFun (symBlockOpPermEquivariant (A_op + γ • R_op) B_op σ (fun j => w j - u_star)) i
  simpa [Function.comp_def] using congrArg (fun z => w (σ i) - η • z) h

/-- Exact one-step pairwise decoupling: the collective term `B_op (∑ ...)` cancels identically,
so `w_{t+1}(i) - w_{t+1}(j)` evolves purely by `Id - η • (M + γ • R_op)` where `M = A_op - B_op`. -/
theorem gdStepQuadDiff {m : ℕ} (A_op B_op R_op : V →ₗ[ℝ] V) (γ η : ℝ) (u_star : V)
    (w : Fin m → V) (i j : Fin m) :
    gdStepQuad A_op B_op R_op γ η u_star w i - gdStepQuad A_op B_op R_op γ η u_star w j =
      ((LinearMap.id : V →ₗ[ℝ] V) - η • ((A_op - B_op) + γ • R_op)) (w i - w j) := by
  simp only [gdStepQuad, symBlockOp, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, map_sub]
  module

/-- Exact `t`-step pairwise evolution of the linearized gradient trajectory. -/
theorem gdTrajDiffEq {m : ℕ} (A_op B_op R_op : V →ₗ[ℝ] V) (γ η : ℝ) (u_star : V)
    (w₀ : Fin m → V) (i j : Fin m) :
    ∀ t : ℕ,
      traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
        traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j =
        (((LinearMap.id : V →ₗ[ℝ] V) - η • ((A_op - B_op) + γ • R_op))^[t]) (w₀ i - w₀ j)
  | 0 => rfl
  | t + 1 => by
      rw [trajSucc, gdStepQuadDiff, gdTrajDiffEq A_op B_op R_op γ η u_star w₀ i j t,
        Function.iterate_succ_apply']

/-- Exact scalar projection of `w_t(i) - w_t(j)` onto any eigenvector `e` of the self-adjoint
transverse operator `H_⊥ = (A_op - B_op) + γ • R_op`. The eigenvector `e` does not appear
in `gdStepQuad`. -/
theorem gdTransverseProjEq {m : ℕ} (A_op B_op R_op : V →ₗ[ℝ] V) (γ η : ℝ) (u_star : V)
    (hSymm : IsSymmOp ((A_op - B_op) + γ • R_op))
    {e : V} {lam : ℝ} (heig : ((A_op - B_op) + γ • R_op) e = lam • e)
    (w₀ : Fin m → V) (i j : Fin m) :
    ∀ t : ℕ,
      ⟪e, traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
          traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j⟫ =
        (1 - η * lam) ^ t * ⟪e, w₀ i - w₀ j⟫
  | 0 => by simp
  | t + 1 => by
      rw [trajSucc, gdStepQuadDiff]
      set d := traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
        traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j
      have hstep :
          ⟪e, ((LinearMap.id : V →ₗ[ℝ] V) - η • ((A_op - B_op) + γ • R_op)) d⟫ =
            (1 - η * lam) * ⟪e, d⟫ := by
        simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
          inner_sub_right, real_inner_smul_right]
        rw [← hSymm e d, heig, real_inner_smul_left]
        ring
      rw [hstep, gdTransverseProjEq A_op B_op R_op γ η u_star hSymm heig w₀ i j t]
      ring

/-- A negative transverse eigenvalue yields `SymmetrySplitting.Breaks` and a negative
value of `blockForm` on a role-splitting direction whenever `m ≥ 2`. -/
theorem negEigenvalueImpliesBreaks {m : ℕ} (hm : 2 ≤ m)
    (A_op B_op R_op : V →ₗ[ℝ] V) (γ : ℝ)
    {e : V} {lam : ℝ} (he : e ≠ 0) (hlam : lam < 0)
    (heig : ((A_op - B_op) + γ • R_op) e = lam • e) :
    Breaks (toBilin (A_op - B_op)) (toBilin R_op) γ ∧
      ∃ v : Fin m → V, ∑ i, v i = 0 ∧
        blockForm (toBilin (A_op + γ • R_op)) (toBilin B_op) v < 0 := by
  have hnorm_pos : 0 < ⟪e, e⟫ := real_inner_self_pos.mpr he
  have hval : toBilin (A_op - B_op) e e + γ * toBilin R_op e e < 0 := by
    have heq : toBilin (A_op - B_op) e e + γ * toBilin R_op e e = lam * ⟪e, e⟫ := by
      have h1 : ((A_op - B_op) + γ • R_op) e = (A_op - B_op) e + γ • R_op e := rfl
      calc
        toBilin (A_op - B_op) e e + γ * toBilin R_op e e
            = ⟪e, (A_op - B_op) e + γ • R_op e⟫ := by
                simp [toBilinApply, inner_add_right, real_inner_smul_right]
        _ = ⟪e, ((A_op - B_op) + γ • R_op) e⟫ := by rw [← h1]
        _ = ⟪e, lam • e⟫ := by rw [heig]
        _ = lam * ⟪e, e⟫ := by rw [real_inner_smul_right]
    rw [heq]
    exact mul_neg_of_neg_of_pos hlam hnorm_pos
  refine ⟨⟨e, hval⟩, (transverseBreakIff (toBilin (A_op + γ • R_op)) (toBilin B_op) hm).mpr ⟨e, ?_⟩⟩
  have hsub : (toBilin (A_op + γ • R_op) - toBilin B_op) e e =
      toBilin (A_op - B_op) e e + γ * toBilin R_op e e := by
    simp [toBilinApply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_sub_right, real_inner_smul_right]
    ring
  rw [hsub]
  exact hval

/-- Explicit logarithmic finite escape step count to amplify a private projection `δ₀ > 0`
to macroscopic threshold `ε > 0` at growth rate `1 - η * lam > 1` (`lam < 0`, `η > 0`). -/
def escapeSteps (ε δ₀ lam η : ℝ) : ℕ :=
  Nat.ceil (Real.log (ε / δ₀) / Real.log (1 - η * lam))

/-- Elementary exponential crossing lemma: for `r > 1`, `δ₀ > 0`, `ε > 0`, every
`t ≥ Nat.ceil (Real.log (ε / δ₀) / Real.log r)` satisfies `r ^ t * δ₀ ≥ ε`. -/
theorem powMulGeOfGeCeilLog {r ε δ₀ : ℝ} (hr : 1 < r) (hε : 0 < ε) (hδ : 0 < δ₀)
    {t : ℕ} (ht : Nat.ceil (Real.log (ε / δ₀) / Real.log r) ≤ t) :
    ε ≤ r ^ t * δ₀ := by
  have hr0 : 0 < r := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos hr
  have ht_real : Real.log (ε / δ₀) / Real.log r ≤ (t : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr ht)
  have hmul : Real.log (ε / δ₀) ≤ (t : ℝ) * Real.log r :=
    (div_le_iff₀ hlogr).mp ht_real
  have hlog_pow : Real.log (ε / δ₀) ≤ Real.log (r ^ t) := by
    rw [Real.log_pow]
    exact hmul
  have hratio : ε / δ₀ ≤ r ^ t := by
    have hexp := Real.exp_le_exp.mpr hlog_pow
    rwa [Real.exp_log (div_pos hε hδ), Real.exp_log (pow_pos hr0 t)] at hexp
  exact (div_le_iff₀ hδ).mp hratio

/-- **Positive discrete exponential growth (no role menu):** when `H_⊥ = (A_op - B_op) + γ • R_op`
has a negative eigenvalue `lam < 0` on a unit vector `e`, any initial private perturbation with
nonzero projection `δ₀ = |⟪e, w₀ i - w₀ j⟫|` amplifies at least exponentially as
`(1 - η * lam)^t * δ₀`. -/
theorem gdTransverseExpGrowth {m : ℕ} (A_op B_op R_op : V →ₗ[ℝ] V) (γ η : ℝ) (u_star : V)
    (hSymm : IsSymmOp ((A_op - B_op) + γ • R_op))
    {e : V} {lam : ℝ} (he_norm : ‖e‖ = 1) (hlam : lam < 0) (hη : 0 < η)
    (heig : ((A_op - B_op) + γ • R_op) e = lam • e)
    (w₀ : Fin m → V) (i j : Fin m) (t : ℕ) :
    (1 - η * lam) ^ t * |⟪e, w₀ i - w₀ j⟫| ≤
      ‖traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
        traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j‖ := by
  have hr : 0 ≤ 1 - η * lam := by nlinarith
  have hproj := gdTransverseProjEq A_op B_op R_op γ η u_star hSymm heig w₀ i j t
  have hcs := abs_real_inner_le_norm e
    (traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
      traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j)
  rw [he_norm, one_mul, hproj, abs_mul, abs_pow, abs_of_nonneg hr] at hcs
  exact hcs

/-- **Explicit finite escape time (discrete):** after `T_sep = escapeSteps ε δ₀ lam η` steps,
the pairwise separation exceeds any macroscopic threshold `ε > 0` for all `t ≥ T_sep`. -/
theorem gdFiniteEscapeSteps {m : ℕ} (A_op B_op R_op : V →ₗ[ℝ] V) (γ η : ℝ) (u_star : V)
    (hSymm : IsSymmOp ((A_op - B_op) + γ • R_op))
    {e : V} {lam : ℝ} (he_norm : ‖e‖ = 1) (hlam : lam < 0) (hη : 0 < η)
    (heig : ((A_op - B_op) + γ • R_op) e = lam • e)
    (w₀ : Fin m → V) (i j : Fin m)
    (hpriv : ⟪e, w₀ i - w₀ j⟫ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ} (ht : escapeSteps ε |⟪e, w₀ i - w₀ j⟫| lam η ≤ t) :
    ε ≤ |⟪e, traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
            traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j⟫| ∧
    ε ≤ ‖traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
          traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j‖ := by
  have hr : 1 < 1 - η * lam := by nlinarith
  have hδ : 0 < |⟪e, w₀ i - w₀ j⟫| := abs_pos.mpr hpriv
  have hpow : ε ≤ (1 - η * lam) ^ t * |⟪e, w₀ i - w₀ j⟫| :=
    powMulGeOfGeCeilLog hr hε hδ ht
  have hproj := gdTransverseProjEq A_op B_op R_op γ η u_star hSymm heig w₀ i j t
  have hproj_abs :
      |⟪e, traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
          traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j⟫| =
        (1 - η * lam) ^ t * |⟪e, w₀ i - w₀ j⟫| := by
    rw [hproj, abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ 1 - η * lam)]
  refine ⟨by rw [hproj_abs]; exact hpow,
    le_trans hpow (gdTransverseExpGrowth A_op B_op R_op γ η u_star hSymm he_norm hlam hη heig w₀ i j t)⟩

/-- Spectral interval `[λ_min, L_max]` for a linear operator `H_⊥` on a real inner product space,
stated without requiring finite dimensionality. -/
structure SpectralBounds (H_op : V →ₗ[ℝ] V) (lam_min L_max : ℝ) : Prop where
  leBounds : lam_min ≤ L_max
  lower : ∀ d : V, lam_min * ‖d‖ ^ 2 ≤ ⟪d, H_op d⟫
  interval : ∀ d : V, 0 ≤ ⟪H_op d - lam_min • d, L_max • d - H_op d⟫

/-- Shifting a self-adjoint operator by `γ • Id` shifts its spectral interval by `γ`. -/
theorem spectralBoundsAddSmulId {M : V →ₗ[ℝ] V} {lam_M L_M : ℝ}
    (hB : SpectralBounds M lam_M L_M) (γ : ℝ) :
    SpectralBounds (M + γ • (LinearMap.id : V →ₗ[ℝ] V)) (lam_M + γ) (L_M + γ) where
  leBounds := by linarith [hB.leBounds]
  lower d := by
    have hlow := hB.lower d
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    nlinarith
  interval d := by
    have hint := hB.interval d
    have h1 : (M + γ • (LinearMap.id : V →ₗ[ℝ] V)) d - (lam_M + γ) • d = M d - lam_M • d := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_smul]
      abel
    have h2 : (L_M + γ) • d - (M + γ • (LinearMap.id : V →ₗ[ℝ] V)) d = L_M • d - M d := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_smul]
      abel
    rw [h1, h2]
    exact hint

/-- Exact one-step norm contraction of `Id - η • H_op` under the tight step-size bound
`η * (lam_min + L_max) ≤ 2` and `0 ≤ lam_min`. -/
theorem gdOneStepContraction {H_op : V →ₗ[ℝ] V} {lam_min L_max η : ℝ}
    (hB : SpectralBounds H_op lam_min L_max)
    (hη : 0 < η) (hstab : η * (lam_min + L_max) ≤ 2) (d : V) :
    ‖((LinearMap.id : V →ₗ[ℝ] V) - η • H_op) d‖ ≤ (1 - η * lam_min) * ‖d‖ := by
  have h1_nonneg : 0 ≤ 1 - η * lam_min := by
    have h2 : 2 * lam_min ≤ lam_min + L_max := by linarith [hB.leBounds]
    nlinarith
  have hint := hB.interval d
  have hquad : ‖H_op d‖ ^ 2 + lam_min * L_max * ‖d‖ ^ 2 ≤ (lam_min + L_max) * ⟪d, H_op d⟫ := by
    have hexp :
        ⟪H_op d - lam_min • d, L_max • d - H_op d⟫ =
          (lam_min + L_max) * ⟪d, H_op d⟫ - ‖H_op d‖ ^ 2 - lam_min * L_max * ‖d‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm (H_op d) d]
      ring
    linarith
  have hnorm_sq :
      ‖((LinearMap.id : V →ₗ[ℝ] V) - η • H_op) d‖ ^ 2 =
        ‖d‖ ^ 2 - 2 * η * ⟪d, H_op d⟫ + η ^ 2 * ‖H_op d‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_comm (H_op d) d,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hlow := hB.lower d
  have hsq_le : ‖((LinearMap.id : V →ₗ[ℝ] V) - η • H_op) d‖ ^ 2 ≤ ((1 - η * lam_min) * ‖d‖) ^ 2 := by
    have hdiff :
        ‖((LinearMap.id : V →ₗ[ℝ] V) - η • H_op) d‖ ^ 2 - ((1 - η * lam_min) * ‖d‖) ^ 2 ≤
          η * (2 - η * (lam_min + L_max)) * (lam_min * ‖d‖ ^ 2 - ⟪d, H_op d⟫) := by
      rw [hnorm_sq]
      nlinarith [sq_nonneg η, hquad]
    have hnonpos :
        η * (2 - η * (lam_min + L_max)) * (lam_min * ‖d‖ ^ 2 - ⟪d, H_op d⟫) ≤ 0 := by
      have hfac : 0 ≤ η * (2 - η * (lam_min + L_max)) := mul_nonneg hη.le (by linarith)
      have hterm : lam_min * ‖d‖ ^ 2 - ⟪d, H_op d⟫ ≤ 0 := by linarith
      exact mul_nonpos_of_nonneg_of_nonpos hfac hterm
    linarith
  have h_abs := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg h1_nonneg (norm_nonneg d))] at h_abs

/-- **Collapse phase (discrete):** when `H_⊥ = (A_op - B_op) + γ • R_op` has spectral interval
`[lam_min, L_max]` with `0 ≤ lam_min` and `η * (lam_min + L_max) ≤ 2`, every private perturbation
contracts as `(1 - η * lam_min)^t * ‖w₀ i - w₀ j‖`. When `lam_min > 0`, `transversePosIff`
also holds and the contraction is strictly exponential. -/
theorem gdTransverseCollapse {m : ℕ} (A_op B_op R_op : V →ₗ[ℝ] V) (γ η : ℝ) (u_star : V)
    {lam_min L_max : ℝ} (hB : SpectralBounds ((A_op - B_op) + γ • R_op) lam_min L_max)
    (hη : 0 < η) (hstab : η * (lam_min + L_max) ≤ 2)
    (w₀ : Fin m → V) (i j : Fin m) :
    ∀ t : ℕ,
      ‖traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
        traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j‖ ≤
        (1 - η * lam_min) ^ t * ‖w₀ i - w₀ j‖
  | 0 => by simp
  | t + 1 => by
      rw [trajSucc, gdStepQuadDiff]
      have hstep := gdOneStepContraction hB hη hstab
        (traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
          traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j)
      have h1_nonneg : 0 ≤ 1 - η * lam_min := by
        have h2 : 2 * lam_min ≤ lam_min + L_max := by linarith [hB.leBounds]
        nlinarith
      calc
        ‖((LinearMap.id : V →ₗ[ℝ] V) - η • ((A_op - B_op) + γ • R_op))
            (traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
              traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j)‖
            ≤ (1 - η * lam_min) *
                ‖traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t i -
                  traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t j‖ := hstep
        _ ≤ (1 - η * lam_min) * ((1 - η * lam_min) ^ t * ‖w₀ i - w₀ j‖) :=
              mul_le_mul_of_nonneg_left
                (gdTransverseCollapse A_op B_op R_op γ η u_star hB hη hstab w₀ i j t)
                h1_nonneg
        _ = (1 - η * lam_min) ^ (t + 1) * ‖w₀ i - w₀ j‖ := by ring

/-- Positive lower spectral bound implies `SymmetrySplitting.transversePosIff` for `m ≥ 2`. -/
theorem posSpectralBoundsImpliesTransversePos {m : ℕ} (hm : 2 ≤ m)
    (A_op B_op R_op : V →ₗ[ℝ] V) (γ : ℝ)
    {lam_min L_max : ℝ} (hB : SpectralBounds ((A_op - B_op) + γ • R_op) lam_min L_max)
    (hlam : 0 < lam_min) :
    ∀ v : Fin m → V, ∑ i, v i = 0 → v ≠ 0 →
      0 < blockForm (toBilin (A_op + γ • R_op)) (toBilin B_op) v := by
  refine (transversePosIff (toBilin (A_op + γ • R_op)) (toBilin B_op) hm).mpr ?_
  intro u hu
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hlow := hB.lower u
  have hsub : (toBilin (A_op + γ • R_op) - toBilin B_op) u u =
      ⟪u, ((A_op - B_op) + γ • R_op) u⟫ := by
    simp [toBilinApply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      inner_add_right, inner_sub_right, real_inner_smul_right]
    ring
  rw [hsub]
  exact lt_of_lt_of_le (mul_pos hlam hnorm_pos) hlow

/-- **Exact Phase Dichotomy at `γ_c = -λ_M` (identity weight decay `R_op = id`):**
1. Below threshold (`γ < γ_c`): transverse block breaks, and any private perturbation with
   nonzero projection on a unit eigenvector `e` of `M = A_op - B_op` at `λ_M` crosses every
   macroscopic threshold `ε > 0` by `escapeSteps ε |⟪e, w₀ i - w₀ j⟫| (λ_M + γ) η`.
2. Above threshold (`γ > γ_c`, step size `η * (λ_M + L_M + 2γ) ≤ 2`): transverse block is
   positive definite (`transversePosIff`) and every private perturbation collapses exponentially
   at rate `(1 - η * (γ - γ_c))^t`. -/
theorem transversePhaseDichotomy {m : ℕ} (hm : 2 ≤ m)
    (A_op B_op : V →ₗ[ℝ] V) (hSymmM : IsSymmOp (A_op - B_op))
    {lam_M L_M : ℝ} (hBM : SpectralBounds (A_op - B_op) lam_M L_M)
    {e : V} (he_norm : ‖e‖ = 1) (heigM : (A_op - B_op) e = lam_M • e) :
    let γ_c := -lam_M
    (∀ γ η u_star (w₀ : Fin m → V) (i j : Fin m) (ε : ℝ),
      γ < γ_c → 0 < η → ⟪e, w₀ i - w₀ j⟫ ≠ 0 → 0 < ε →
      Breaks (toBilin (A_op - B_op)) (toBilin LinearMap.id) γ ∧
      ∀ t : ℕ, escapeSteps ε |⟪e, w₀ i - w₀ j⟫| (lam_M + γ) η ≤ t →
        ε ≤ ‖traj (gdStepQuad A_op B_op LinearMap.id γ η u_star) w₀ t i -
              traj (gdStepQuad A_op B_op LinearMap.id γ η u_star) w₀ t j‖) ∧
    (∀ γ η u_star (w₀ : Fin m → V) (i j : Fin m),
      γ_c < γ → 0 < η → η * (lam_M + L_M + 2 * γ) ≤ 2 →
      (∀ v : Fin m → V, ∑ k, v k = 0 → v ≠ 0 →
        0 < blockForm (toBilin (A_op + γ • LinearMap.id)) (toBilin B_op) v) ∧
      ∀ t : ℕ,
        ‖traj (gdStepQuad A_op B_op LinearMap.id γ η u_star) w₀ t i -
          traj (gdStepQuad A_op B_op LinearMap.id γ η u_star) w₀ t j‖ ≤
          (1 - η * (γ - γ_c)) ^ t * ‖w₀ i - w₀ j‖) := by
  dsimp only
  have he_ne : e ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he_norm
    norm_num at he_norm
  refine ⟨?_, ?_⟩
  · intro γ η u_star w₀ i j ε hγ hη hpriv hε
    have hSymmH : IsSymmOp ((A_op - B_op) + γ • LinearMap.id) :=
      isSymmOpAdd hSymmM (isSymmOpSmul γ isSymmOpId)
    have heigH : ((A_op - B_op) + γ • (LinearMap.id : V →ₗ[ℝ] V)) e = (lam_M + γ) • e := by
      simp [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, heigM, add_smul]
    have hlam_neg : lam_M + γ < 0 := by linarith
    refine ⟨(negEigenvalueImpliesBreaks hm A_op B_op LinearMap.id γ he_ne hlam_neg heigH).1, ?_⟩
    intro t ht
    exact (gdFiniteEscapeSteps A_op B_op LinearMap.id γ η u_star hSymmH he_norm hlam_neg hη
      heigH w₀ i j hpriv hε ht).2
  · intro γ η u_star w₀ i j hγ hη hstab
    have hBH : SpectralBounds ((A_op - B_op) + γ • LinearMap.id) (lam_M + γ) (L_M + γ) :=
      spectralBoundsAddSmulId hBM γ
    have hlam_pos : 0 < lam_M + γ := by linarith
    have hstab' : η * ((lam_M + γ) + (L_M + γ)) ≤ 2 := by linarith
    refine ⟨posSpectralBoundsImpliesTransversePos hm A_op B_op LinearMap.id γ hBH hlam_pos, ?_⟩
    intro t
    have hcol := gdTransverseCollapse A_op B_op LinearMap.id γ η u_star hBH
      hη hstab' w₀ i j t
    simpa [sub_neg_eq_add, add_comm] using hcol

/-- **No amplification without curvature (`M = 0`, discrete):** when `A_op = B_op` (corresponding
to linear activations or zero residual where `ensembleSecondVariation` + `gaussNewtonCancels`
yield `M = 0`), `SymmetrySplitting.noBreakWithoutCurvature` rules out breaking for every `γ ≥ 0`,
and under the stability condition `η * (γ * L_R) ≤ 2` no private perturbation can ever grow. -/
theorem noAmplificationWithoutCurvature {m : ℕ}
    (B_op R_op : V →ₗ[ℝ] V)
    {L_R : ℝ} (hBR : SpectralBounds R_op 0 L_R)
    {γ η : ℝ} (hγ : 0 ≤ γ) (hη : 0 < η) (hstab : η * (γ * L_R) ≤ 2)
    (u_star : V) (w₀ : Fin m → V) (i j : Fin m) :
    ¬ Breaks (0 : LinearMap.BilinForm ℝ V) (toBilin R_op) γ ∧
    ∀ t : ℕ,
      ‖traj (gdStepQuad B_op B_op R_op γ η u_star) w₀ t i -
        traj (gdStepQuad B_op B_op R_op γ η u_star) w₀ t j‖ ≤ ‖w₀ i - w₀ j‖ := by
  have hR_psd : ∀ u : V, 0 ≤ toBilin R_op u u := fun u => by
    have := hBR.lower u
    simpa [toBilinApply] using this
  refine ⟨noBreakWithoutCurvature (toBilin R_op) hR_psd hγ, ?_⟩
  have hH_eq : (B_op - B_op) + γ • R_op = γ • R_op := by simp
  have hBH : SpectralBounds ((B_op - B_op) + γ • R_op) 0 (γ * L_R) := by
    rw [hH_eq]
    refine ⟨mul_nonneg hγ hBR.leBounds, fun d => ?_, fun d => ?_⟩
    · simp only [LinearMap.smul_apply, real_inner_smul_right, zero_mul]
      exact mul_nonneg hγ (hR_psd d)
    · have hint := hBR.interval d
      have h1 : (γ • R_op) d - (0 : ℝ) • d = γ • (R_op d - (0 : ℝ) • d) := by simp
      have h2 : (γ * L_R) • d - (γ • R_op) d = γ • (L_R • d - R_op d) := by
        simp [mul_smul, smul_sub]
      rw [h1, h2, real_inner_smul_left, real_inner_smul_right]
      exact mul_nonneg hγ (mul_nonneg hγ hint)
  intro t
  have hcol := gdTransverseCollapse B_op B_op R_op γ η u_star hBH
    hη (by linarith) w₀ i j t
  simpa using hcol

/-- Link to `SymmetrySplitting.ensembleSecondVariation` + `gaussNewtonCancels`: for an averaged
ensemble with linear unit responses (`κ = 0`) or zero common residual (`c = y`), the second
variation of the loss along every role-splitting direction vanishes identically. -/
theorem ensembleZeroCurvatureVanishes {ι : Type*} [Fintype ι] {m : ℕ} (hm : (m : ℝ) ≠ 0)
    (μ y c : ι → ℝ) (ψ ψ' : Fin m → ι → ℝ → ℝ) (κ : Fin m → ι → ℝ)
    (hψ : ∀ i k t, HasDerivAt (ψ i k) (ψ' i k t) t)
    (hψ' : ∀ i k, HasDerivAt (ψ' i k) (κ i k) 0)
    (hsym : ∀ i k, ψ i k 0 = c k)
    (ℓ : ι → V →ₗ[ℝ] ℝ) (v : Fin m → V) (hv : ∑ i, v i = 0)
    (hlin : ∀ i k, ψ' i k 0 = ℓ k (v i))
    (hZero : (∀ i k, κ i k = 0) ∨ (∀ k, c k = y k)) :
    HasDerivAt (fun t => ∑ k, μ k * (((∑ i, ψ i k t) / m - y k) * ((∑ i, ψ' i k t) / m))) 0 0 := by
  have hcancel : ∀ k, ∑ i, ψ' i k 0 = 0 := fun k => by
    simp_rw [hlin]
    exact gaussNewtonCancels (ℓ k) v hv
  have h2 := (ensembleSecondVariation hm μ y c ψ ψ' κ hψ hψ' hsym hcancel).2
  convert h2 using 1
  rcases hZero with hκ | hr
  · simp [hκ]
  · simp [hr]

/-! ### Continuous gradient flow around a symmetric saddle -/

/-- Exact scalar projection along a continuous permutation-equivariant gradient flow
`w'(t) = - symBlockOp (A_op + γ • R_op) B_op (w(t) - u_star)`. -/
theorem contFlowTransverseProjEq {m : ℕ} (A_op B_op R_op : V →ₗ[ℝ] V) (γ : ℝ) (u_star : V)
    (hSymm : IsSymmOp ((A_op - B_op) + γ • R_op))
    {e : V} {lam : ℝ} (heig : ((A_op - B_op) + γ • R_op) e = lam • e)
    (w : ℝ → Fin m → V)
    (hflow : ∀ t i, HasDerivAt (fun s => w s i)
      (- symBlockOp (A_op + γ • R_op) B_op (fun j => w t j - u_star) i) t)
    (i j : Fin m) (t : ℝ) :
    ⟪e, w t i - w t j⟫ = Real.exp (-lam * t) * ⟪e, w 0 i - w 0 j⟫ := by
  let p : ℝ → ℝ := fun s => ⟪e, w s i - w s j⟫
  have hp : ∀ s, HasDerivAt p (-lam * p s) s := by
    intro s
    have hdiff : HasDerivAt (fun r => w r i - w r j)
        (- ((A_op - B_op) + γ • R_op) (w s i - w s j)) s := by
      have hsub := (hflow s i).sub (hflow s j)
      refine hsub.congr_deriv ?_
      simp only [symBlockOp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sub]
      module
    have hinner := (hasDerivAt_const s e).inner ℝ hdiff
    refine hinner.congr_deriv ?_
    simp only [inner_zero_left, add_zero, inner_neg_right]
    rw [← hSymm e (w s i - w s j), heig, real_inner_smul_left]
    ring
  let g : ℝ → ℝ := fun s => Real.exp (lam * s) * p s
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hexp : HasDerivAt (fun r => Real.exp (lam * r)) (Real.exp (lam * s) * lam) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul lam).exp
    have hmul := hexp.mul (hp s)
    refine hmul.congr_deriv ?_
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have h0 : g 0 = p 0 := by simp [g]
  have hgt : Real.exp (lam * t) * p t = p 0 := hconst.trans h0
  calc
    p t = Real.exp (-lam * t) * (Real.exp (lam * t) * p t) := by
          rw [← mul_assoc, ← Real.exp_add]
          ring_nf
          simp
    _ = Real.exp (-lam * t) * p 0 := by rw [hgt]

/-- **Continuous gradient flow finite escape time:** for `lam < 0` and any private perturbation
with `⟪e, w 0 i - w 0 j⟫ ≠ 0`, separation crosses `ε > 0` for all `t ≥ max 0 (log(ε/δ₀) / (-lam))`. -/
theorem contFlowFiniteEscapeTime {m : ℕ} (A_op B_op R_op : V →ₗ[ℝ] V) (γ : ℝ) (u_star : V)
    (hSymm : IsSymmOp ((A_op - B_op) + γ • R_op))
    {e : V} {lam : ℝ} (he_norm : ‖e‖ = 1) (hlam : lam < 0)
    (heig : ((A_op - B_op) + γ • R_op) e = lam • e)
    (w : ℝ → Fin m → V)
    (hflow : ∀ t i, HasDerivAt (fun s => w s i)
      (- symBlockOp (A_op + γ • R_op) B_op (fun j => w t j - u_star) i) t)
    (i j : Fin m) (hpriv : ⟪e, w 0 i - w 0 j⟫ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : max 0 (Real.log (ε / |⟪e, w 0 i - w 0 j⟫|) / (-lam)) ≤ t) :
    ε ≤ ‖w t i - w t j‖ := by
  have hδ : 0 < |⟪e, w 0 i - w 0 j⟫| := abs_pos.mpr hpriv
  have hmlam : 0 < -lam := by linarith
  have hproj := contFlowTransverseProjEq A_op B_op R_op γ u_star hSymm heig w hflow i j t
  have hcs := abs_real_inner_le_norm e (w t i - w t j)
  rw [he_norm, one_mul, hproj, abs_mul, abs_of_pos (Real.exp_pos _)] at hcs
  have ht2 : Real.log (ε / |⟪e, w 0 i - w 0 j⟫|) / (-lam) ≤ t := le_trans (le_max_right _ _) ht
  have hmul : Real.log (ε / |⟪e, w 0 i - w 0 j⟫|) ≤ -lam * t := by
    have := (div_le_iff₀ hmlam).mp ht2
    linarith
  have hexp : ε / |⟪e, w 0 i - w 0 j⟫| ≤ Real.exp (-lam * t) := by
    have := Real.exp_le_exp.mpr hmul
    rwa [Real.exp_log (div_pos hε hδ)] at this
  have hεle : ε ≤ Real.exp (-lam * t) * |⟪e, w 0 i - w 0 j⟫| :=
    (div_le_iff₀ hδ).mp hexp
  exact le_trans hεle hcs

/-- **Continuous gradient flow collapse & no-curvature non-amplification (no step-size bound):**
whenever `∀ d, lam_min * ‖d‖^2 ≤ ⟪d, H_⊥ d⟫` (covering both `lam_min > 0` exponential collapse
and `lam_min = 0` no-curvature non-amplification for all `γ ≥ 0`), we have
`‖w t i - w t j‖ ≤ exp (-lam_min * t) * ‖w 0 i - w 0 j‖` for all `t ≥ 0`. -/
theorem contFlowCollapse {m : ℕ} (A_op B_op R_op : V →ₗ[ℝ] V) (γ : ℝ) (u_star : V)
    {lam_min : ℝ} (hlow : ∀ d : V, lam_min * ‖d‖ ^ 2 ≤ ⟪d, ((A_op - B_op) + γ • R_op) d⟫)
    (w : ℝ → Fin m → V)
    (hflow : ∀ t i, HasDerivAt (fun s => w s i)
      (- symBlockOp (A_op + γ • R_op) B_op (fun j => w t j - u_star) i) t)
    (i j : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    ‖w t i - w t j‖ ≤ Real.exp (-lam_min * t) * ‖w 0 i - w 0 j‖ := by
  let d : ℝ → V := fun s => w s i - w s j
  let E : ℝ → ℝ := fun s => ⟪d s, d s⟫
  have hE : ∀ s, HasDerivAt E (-2 * ⟪d s, ((A_op - B_op) + γ • R_op) (d s)⟫) s := by
    intro s
    have hd : HasDerivAt d (- ((A_op - B_op) + γ • R_op) (d s)) s := by
      have hsub := (hflow s i).sub (hflow s j)
      refine hsub.congr_deriv ?_
      simp only [symBlockOp, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sub, d]
      module
    have hinner := hd.inner ℝ hd
    refine hinner.congr_deriv ?_
    rw [inner_neg_right, inner_neg_left, real_inner_comm (((A_op - B_op) + γ • R_op) (d s)) (d s)]
    ring
  let F : ℝ → ℝ := fun s => Real.exp (2 * lam_min * s) * E s
  have hF_deriv : ∀ s, HasDerivAt F
      (2 * Real.exp (2 * lam_min * s) * (lam_min * ‖d s‖ ^ 2 - ⟪d s, ((A_op - B_op) + γ • R_op) (d s)⟫)) s := by
    intro s
    have hexp : HasDerivAt (fun r => Real.exp (2 * lam_min * r))
        (Real.exp (2 * lam_min * s) * (2 * lam_min)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (2 * lam_min)).exp
    have hmul := hexp.mul (hE s)
    refine hmul.congr_deriv ?_
    have hEq : E s = ‖d s‖ ^ 2 := real_inner_self_eq_norm_sq (d s)
    rw [hEq]
    ring
  have hanti : Antitone F := antitone_of_deriv_nonpos
    (fun s => (hF_deriv s).differentiableAt)
    (fun s => by
      rw [(hF_deriv s).deriv]
      have hpos : 0 ≤ 2 * Real.exp (2 * lam_min * s) := by positivity
      have hneg : lam_min * ‖d s‖ ^ 2 - ⟪d s, ((A_op - B_op) + γ • R_op) (d s)⟫ ≤ 0 := by
        linarith [hlow (d s)]
      exact mul_nonpos_of_nonneg_of_nonpos hpos hneg)
  have hFt : F t ≤ F 0 := hanti ht
  have hF0 : F 0 = ‖d 0‖ ^ 2 := by simp [F, E]
  have hFteq : F t = Real.exp (2 * lam_min * t) * ‖d t‖ ^ 2 := by
    simp [F, E]
  rw [hF0, hFteq] at hFt
  have hsq : ‖d t‖ ^ 2 ≤ (Real.exp (-lam_min * t) * ‖d 0‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hFt (Real.exp_pos (-2 * lam_min * t)).le
    have hcancel : Real.exp (-2 * lam_min * t) * (Real.exp (2 * lam_min * t) * ‖d t‖ ^ 2) = ‖d t‖ ^ 2 := by
      rw [← mul_assoc, ← Real.exp_add]
      ring_nf
      simp
    have hrhs : Real.exp (-2 * lam_min * t) * ‖d 0‖ ^ 2 = (Real.exp (-lam_min * t) * ‖d 0‖) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    linarith
  have h_abs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)] at h_abs

/-- Continuous-flow no-curvature non-amplification: when `M = 0` (`A_op = B_op`) and `R_op` is
positive semidefinite, for every `γ ≥ 0` and every `t ≥ 0` (with no step-size condition),
pairwise unit separation never exceeds its initial value. -/
theorem contFlowNoAmplificationWithoutCurvature {m : ℕ}
    (B_op R_op : V →ₗ[ℝ] V) (hR_psd : ∀ d : V, 0 ≤ ⟪d, R_op d⟫)
    {γ : ℝ} (hγ : 0 ≤ γ) (u_star : V)
    (w : ℝ → Fin m → V)
    (hflow : ∀ t i, HasDerivAt (fun s => w s i)
      (- symBlockOp (B_op + γ • R_op) B_op (fun j => w t j - u_star) i) t)
    (i j : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    ‖w t i - w t j‖ ≤ ‖w 0 i - w 0 j‖ := by
  have hcol := contFlowCollapse B_op B_op R_op γ u_star (lam_min := 0)
    (fun d => by
      simp only [sub_self, zero_add, LinearMap.smul_apply, real_inner_smul_right, zero_mul]
      exact mul_nonneg hγ (hR_psd d)) w hflow i j ht
  simpa using hcol

end LinearizedDynamics

/-! ## 3. Permutation-invariant ensemble variance readout and breaking `Observation.Closed` -/

section ObservationBreak

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Permutation-invariant ensemble response variance across `m` identical units on input `x`:
`Var_i(⟪w i, x⟫) = (1 / (2 m^2)) ∑_i ∑_j ⟪w i - w j, x⟫^2`.
Uses no unit index or role assignment. -/
def ensembleVar {m : ℕ} (w : Fin m → V) (x : V) : ℝ :=
  (∑ i : Fin m, ∑ j : Fin m, ⟪w i - w j, x⟫ ^ 2) / (2 * (m : ℝ) ^ 2)

/-- `ensembleVar` is strictly invariant under all unit permutations. -/
theorem ensembleVarPermInvariant {m : ℕ} (σ : Equiv.Perm (Fin m)) (w : Fin m → V) (x : V) :
    ensembleVar (w ∘ σ) x = ensembleVar w x := by
  unfold ensembleVar
  congr 1
  simp only [Function.comp_apply]
  have hinner : ∀ i : Fin m,
      ∑ j : Fin m, ⟪w (σ i) - w (σ j), x⟫ ^ 2 =
        ∑ j : Fin m, ⟪w (σ i) - w j, x⟫ ^ 2 :=
    fun i => Equiv.sum_comp σ (fun y => ⟪w (σ i) - w y, x⟫ ^ 2)
  simp_rw [hinner]
  exact Equiv.sum_comp σ (fun y => ∑ j : Fin m, ⟪w y - w j, x⟫ ^ 2)

/-- On every diagonal weight configuration, `ensembleVar` vanishes identically on all inputs. -/
theorem ensembleVarZeroOnDiagonal {m : ℕ} {w : Fin m → V} (hDiag : OnDiagonal w) (x : V) :
    ensembleVar w x = 0 := by
  unfold ensembleVar
  have hzero : ∀ i j : Fin m, ⟪w i - w j, x⟫ ^ 2 = 0 := by
    intro i j
    rw [hDiag i j, sub_self, inner_zero_left, sq, mul_zero]
  simp [hzero]

theorem ensembleVarZeroInput {m : ℕ} (w : Fin m → V) : ensembleVar w 0 = 0 := by
  simp [ensembleVar]

/-- Lower bound on `ensembleVar w x` from any single separated unit pair `(i, j)`. -/
theorem ensembleVarGePair {m : ℕ} (hm : 0 < m) (w : Fin m → V) (x : V)
    {i j : Fin m} (hij : i ≠ j) :
    ⟪w i - w j, x⟫ ^ 2 / (m : ℝ) ^ 2 ≤ ensembleVar w x := by
  unfold ensembleVar
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hm)
  have hsum_ge :
      2 * ⟪w i - w j, x⟫ ^ 2 ≤ ∑ a : Fin m, ∑ b : Fin m, ⟪w a - w b, x⟫ ^ 2 := by
    have hrow_i : ⟪w i - w j, x⟫ ^ 2 ≤ ∑ b : Fin m, ⟪w i - w b, x⟫ ^ 2 :=
      Finset.single_le_sum (f := fun b => ⟪w i - w b, x⟫ ^ 2) (fun b _ => sq_nonneg _) (mem_univ j)
    have hrow_j : ⟪w j - w i, x⟫ ^ 2 ≤ ∑ b : Fin m, ⟪w j - w b, x⟫ ^ 2 :=
      Finset.single_le_sum (f := fun b => ⟪w j - w b, x⟫ ^ 2) (fun b _ => sq_nonneg _) (mem_univ i)
    have hpair : (∑ b : Fin m, ⟪w i - w b, x⟫ ^ 2) + (∑ b : Fin m, ⟪w j - w b, x⟫ ^ 2) ≤
        ∑ a : Fin m, ∑ b : Fin m, ⟪w a - w b, x⟫ ^ 2 := by
      have hsub : ({i, j} : Finset (Fin m)) ⊆ univ := subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => ∑ b : Fin m, ⟪w a - w b, x⟫ ^ 2)
        hsub (fun a _ _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
      rw [Finset.sum_pair hij] at hle
      exact hle
    have hsym : ⟪w j - w i, x⟫ ^ 2 = ⟪w i - w j, x⟫ ^ 2 := by
      rw [show w j - w i = -(w i - w j) by abel, inner_neg_left, neg_sq]
    linarith
  have hdiv : 2 * ⟪w i - w j, x⟫ ^ 2 / (2 * (m : ℝ) ^ 2) ≤
      (∑ a : Fin m, ∑ b : Fin m, ⟪w a - w b, x⟫ ^ 2) / (2 * (m : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right hsum_ge (by positivity)
  have hsimp : 2 * ⟪w i - w j, x⟫ ^ 2 / (2 * (m : ℝ) ^ 2) = ⟪w i - w j, x⟫ ^ 2 / (m : ℝ) ^ 2 := by
    field_simp
  linarith

/-- **Spontaneous symmetry splitting breaks `Observation.Closed` / `FiberSplit`:**
after `T_sep = escapeSteps ε |⟪e, w₀ i - w₀ j⟫| lam η` steps, the permutation-invariant readout
`ensembleVar w_t` strictly refines every diagonal configuration `w_diag` (where `e` and `0` are
merged and `FiberSplit` holds), yielding an exact `Observation.Closed` separation via
`Observation.wideningRefinesSeparates`. -/
theorem splittingBreaksObservationClosed {m : ℕ} (hm : 2 ≤ m)
    (A_op B_op R_op : V →ₗ[ℝ] V) (γ η : ℝ) (u_star : V)
    (hSymm : IsSymmOp ((A_op - B_op) + γ • R_op))
    {e : V} {lam : ℝ} (he_norm : ‖e‖ = 1) (hlam : lam < 0) (hη : 0 < η)
    (heig : ((A_op - B_op) + γ • R_op) e = lam • e)
    (w₀ : Fin m → V) {i j : Fin m} (hij : i ≠ j)
    (hpriv : ⟪e, w₀ i - w₀ j⟫ ≠ 0) {ε : ℝ} (hε : 0 < ε)
    {t : ℕ} (ht : escapeSteps ε |⟪e, w₀ i - w₀ j⟫| lam η ≤ t)
    {w_diag : Fin m → V} (hDiag : OnDiagonal w_diag) :
    let w_t := traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t
    let AgreeCoarse : V → V → Prop := fun x y => ensembleVar w_diag x = ensembleVar w_diag y
    let AgreeWide : V → V → Prop := fun x y => ensembleVar w_t x = ensembleVar w_t y
    let Excited : V → Prop := fun x => 0 < ensembleVar w_t x
    ε ^ 2 / (m : ℝ) ^ 2 ≤ ensembleVar w_t e ∧
    FiberSplit (ensembleVar w_diag) Excited ∧
    ¬ FiberSplit (ensembleVar w_t) Excited ∧
    Closed AgreeWide Excited ∧
    ((∀ cert : V → Prop, Closed AgreeCoarse cert → Closed AgreeWide cert) ∧
     (¬ ∃ cert : V → Prop, Closed AgreeCoarse cert ∧ ∀ x, cert x ↔ Excited x) ∧
     (¬ AgreeWide e 0) ∧
     (∃ x y, AgreeCoarse x y ∧ ¬ AgreeWide x y)) := by
  dsimp only
  set w_t := traj (gdStepQuad A_op B_op R_op γ η u_star) w₀ t
  have hesc := (gdFiniteEscapeSteps A_op B_op R_op γ η u_star hSymm he_norm hlam hη heig w₀ i j hpriv hε ht).1
  have hm_pos : 0 < m := by omega
  have hvar_ge : ε ^ 2 / (m : ℝ) ^ 2 ≤ ensembleVar w_t e := by
    have hpair := ensembleVarGePair hm_pos w_t e hij
    have hsq : ε ^ 2 ≤ ⟪w_t i - w_t j, e⟫ ^ 2 := by
      rw [real_inner_comm, ← sq_abs ⟪e, w_t i - w_t j⟫]
      exact pow_le_pow_left₀ hε.le hesc 2
    exact le_trans (div_le_div_of_nonneg_right hsq (by positivity)) hpair
  have hvar_pos : 0 < ensembleVar w_t e :=
    lt_of_lt_of_le (div_pos (sq_pos_of_pos hε) (sq_pos_of_pos (Nat.cast_pos.mpr hm_pos))) hvar_ge
  have hvar_zero : ¬ (0 < ensembleVar w_t 0) := by
    rw [ensembleVarZeroInput]
    exact lt_irrefl 0
  have hCoarseEq : ∀ x y : V, ensembleVar w_diag x = ensembleVar w_diag y := fun x y => by
    rw [ensembleVarZeroOnDiagonal hDiag x, ensembleVarZeroOnDiagonal hDiag y]
  have hWideClosed : Closed (fun x y => ensembleVar w_t x = ensembleVar w_t y)
      (fun x => 0 < ensembleVar w_t x) := by
    intro x hx y hxy
    rw [← hxy]
    exact hx
  have hwiden := wideningRefinesSeparates
    (AgreeCoarse := fun x y => ensembleVar w_diag x = ensembleVar w_diag y)
    (AgreeWide := fun x y => ensembleVar w_t x = ensembleVar w_t y)
    (PropU := fun x => 0 < ensembleVar w_t x)
    (fun x y _ => hCoarseEq x y)
    (hCoarseEq e 0) hvar_pos hvar_zero ⟨fun x => 0 < ensembleVar w_t x, hWideClosed, fun _ => Iff.rfl⟩
  exact ⟨hvar_ge, ⟨e, 0, hCoarseEq e 0, hvar_pos, hvar_zero⟩,
    closedNotFiberSplit hWideClosed, hWideClosed, hwiden⟩

end ObservationBreak

/-! ## 4. Concrete non-vacuous nonlinear 2-unit committee witness (no linearization) -/

section NonlinearWitness

/-- Permutation-symmetric 2-unit nonlinear committee squared loss with L₂ weight decay `γ`:
sample 1 (quadratic activation `φ₂(u) = u^2`, target `1`, weight `1`) plus
sample 2 (linear mean activation `φ₁(u) = u`, target `0`, weight `4`) plus `(γ/2) ∑ u_i^2`. -/
def nlLoss (γ : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  ((∑ j : Fin 2, (w j) ^ 2) / 2 - 1) ^ 2 / 2 +
    2 * ((∑ j : Fin 2, w j) / 2) ^ 2 +
    γ * (∑ j : Fin 2, (w j) ^ 2) / 2

/-- Exact gradient `∇ L_γ(w)` of `nlLoss γ`. -/
def nlGrad (γ : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => ((∑ j : Fin 2, (w j) ^ 2) / 2 + γ - 1) * w i + ∑ j : Fin 2, w j

/-- Exact nonlinear discrete gradient descent step `w' = w - η ∇ L_γ(w)`. -/
def nlStep (γ η : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => w i - η * nlGrad γ w i

/-- Exact nonlinear gradient trajectory `traj (nlStep γ η) w₀`. -/
def nlTraj (γ η : ℝ) (w₀ : Fin 2 → ℝ) : ℕ → (Fin 2 → ℝ) :=
  traj (nlStep γ η) w₀

/-- Collective mean coordinate `s = (w 0 + w 1) / 2`. -/
def nlMean (w : Fin 2 → ℝ) : ℝ := (w 0 + w 1) / 2

/-- Transverse half-difference coordinate `z = (w 0 - w 1) / 2`. -/
def nlHalfDiff (w : Fin 2 → ℝ) : ℝ := (w 0 - w 1) / 2

/-- `nlLoss γ` is strictly invariant under permuting the two units. -/
theorem nlLossPermInvariant (γ : ℝ) (σ : Equiv.Perm (Fin 2)) (w : Fin 2 → ℝ) :
    nlLoss γ (w ∘ σ) = nlLoss γ w := by
  unfold nlLoss
  have h1 : ∑ j : Fin 2, (w ∘ σ) j = ∑ j : Fin 2, w j := Equiv.sum_comp σ w
  have h2 : ∑ j : Fin 2, ((w ∘ σ) j) ^ 2 = ∑ j : Fin 2, (w j) ^ 2 :=
    Equiv.sum_comp σ (fun i => (w i) ^ 2)
  rw [h1, h2]

/-- `nlGrad γ` is strictly permutation-equivariant (no role menu). -/
theorem nlGradPermEquivariant (γ : ℝ) : PermEquivariant (nlGrad γ) := by
  intro σ w
  funext i
  unfold nlGrad
  have h1 : ∑ j : Fin 2, w (σ j) = ∑ j : Fin 2, w j := Equiv.sum_comp σ w
  have h2 : ∑ j : Fin 2, (w (σ j)) ^ 2 = ∑ j : Fin 2, (w j) ^ 2 :=
    Equiv.sum_comp σ (fun k => (w k) ^ 2)
  simp only [Function.comp_apply]
  rw [h1, h2]

/-- `nlStep γ η` is strictly permutation-equivariant (no role menu). -/
theorem nlStepPermEquivariant (γ η : ℝ) : PermEquivariant (nlStep γ η) := by
  intro σ w
  funext i
  simp only [nlStep, Function.comp_apply, congrFun (nlGradPermEquivariant γ σ w) i]

/-- Verification that `nlGrad γ w i` is the exact partial derivative of `nlLoss γ` in unit `i`. -/
theorem nlGradIsPartialDeriv (γ : ℝ) (w : Fin 2 → ℝ) (i : Fin 2) :
    HasDerivAt (fun u => nlLoss γ (Function.update w i u)) (nlGrad γ w i) (w i) := by
  fin_cases i
  · change HasDerivAt (fun u => nlLoss γ (Function.update w 0 u)) (nlGrad γ w 0) (w 0)
    have hfn : (fun u => nlLoss γ (Function.update w 0 u)) =
        fun u => ((u ^ 2 + (w 1) ^ 2) / 2 - 1) ^ 2 / 2 +
          2 * ((u + w 1) / 2) ^ 2 + γ * (u ^ 2 + (w 1) ^ 2) / 2 := by
      funext u
      simp [nlLoss, Fin.sum_univ_two]
    rw [hfn]
    have h1 : HasDerivAt (fun u : ℝ => ((u ^ 2 + (w 1) ^ 2) / 2 - 1) ^ 2 / 2)
        ((((w 0) ^ 2 + (w 1) ^ 2) / 2 - 1) * w 0) (w 0) := by
      have hu2 : HasDerivAt (fun u : ℝ => (u ^ 2 + (w 1) ^ 2) / 2 - 1) (w 0) (w 0) := by
        have := ((((hasDerivAt_id (w 0)).pow 2).add_const ((w 1) ^ 2)).div_const 2).sub_const 1
        refine this.congr_deriv ?_
        simp only [id]
        ring
      have := (hu2.pow 2).div_const 2
      refine this.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun u : ℝ => 2 * ((u + w 1) / 2) ^ 2) (w 0 + w 1) (w 0) := by
      have hu : HasDerivAt (fun u : ℝ => (u + w 1) / 2) (1 / 2) (w 0) := by
        simpa using ((hasDerivAt_id (w 0)).add_const (w 1)).div_const 2
      have := (hu.pow 2).const_mul 2
      refine this.congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun u : ℝ => γ * (u ^ 2 + (w 1) ^ 2) / 2) (γ * w 0) (w 0) := by
      have := ((((hasDerivAt_id (w 0)).pow 2).add_const ((w 1) ^ 2)).const_mul γ).div_const 2
      refine this.congr_deriv ?_
      simp only [id]
      ring
    have htot := (h1.add h2).add h3
    refine htot.congr_deriv ?_
    simp [nlGrad, Fin.sum_univ_two]
    ring
  · change HasDerivAt (fun u => nlLoss γ (Function.update w 1 u)) (nlGrad γ w 1) (w 1)
    have hfn : (fun u => nlLoss γ (Function.update w 1 u)) =
        fun u => (((w 0) ^ 2 + u ^ 2) / 2 - 1) ^ 2 / 2 +
          2 * ((w 0 + u) / 2) ^ 2 + γ * ((w 0) ^ 2 + u ^ 2) / 2 := by
      funext u
      simp [nlLoss, Fin.sum_univ_two]
    rw [hfn]
    have h1 : HasDerivAt (fun u : ℝ => (((w 0) ^ 2 + u ^ 2) / 2 - 1) ^ 2 / 2)
        ((((w 0) ^ 2 + (w 1) ^ 2) / 2 - 1) * w 1) (w 1) := by
      have hu2 : HasDerivAt (fun u : ℝ => ((w 0) ^ 2 + u ^ 2) / 2 - 1) (w 1) (w 1) := by
        have := ((((hasDerivAt_id (w 1)).pow 2).const_add ((w 0) ^ 2)).div_const 2).sub_const 1
        refine this.congr_deriv ?_
        simp only [id]
        ring
      have := (hu2.pow 2).div_const 2
      refine this.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun u : ℝ => 2 * ((w 0 + u) / 2) ^ 2) (w 0 + w 1) (w 1) := by
      have hu : HasDerivAt (fun u : ℝ => (w 0 + u) / 2) (1 / 2) (w 1) := by
        simpa using ((hasDerivAt_id (w 1)).const_add (w 0)).div_const 2
      have := (hu.pow 2).const_mul 2
      refine this.congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun u : ℝ => γ * ((w 0) ^ 2 + u ^ 2) / 2) (γ * w 1) (w 1) := by
      have := ((((hasDerivAt_id (w 1)).pow 2).const_add ((w 0) ^ 2)).const_mul γ).div_const 2
      refine this.congr_deriv ?_
      simp only [id]
      ring
    have htot := (h1.add h2).add h3
    refine htot.congr_deriv ?_
    simp [nlGrad, Fin.sum_univ_two]
    ring

theorem nlRadiusEq (w : Fin 2 → ℝ) :
    (∑ j : Fin 2, (w j) ^ 2) / 2 = nlMean w ^ 2 + nlHalfDiff w ^ 2 := by
  simp [Fin.sum_univ_two, nlMean, nlHalfDiff]
  ring

theorem nlDiffEqTwoMulHalfDiff (w : Fin 2 → ℝ) :
    w 0 - w 1 = 2 * nlHalfDiff w := by
  simp [nlHalfDiff]
  ring

/-- Exact one-step nonlinear update of the collective mean `s = (w 0 + w 1)/2` (no approximation). -/
theorem nlMeanStep (γ η : ℝ) (w : Fin 2 → ℝ) :
    nlMean (nlStep γ η w) =
      (1 - η * (1 + γ + nlMean w ^ 2 + nlHalfDiff w ^ 2)) * nlMean w := by
  simp only [nlMean, nlHalfDiff, nlStep, nlGrad, Fin.sum_univ_two]
  ring

/-- Exact one-step nonlinear update of the transverse half-difference `z = (w 0 - w 1)/2`
(no approximation). -/
theorem nlHalfDiffStep (γ η : ℝ) (w : Fin 2 → ℝ) :
    nlHalfDiff (nlStep γ η w) =
      (1 + η * (1 - γ - nlMean w ^ 2 - nlHalfDiff w ^ 2)) * nlHalfDiff w := by
  simp only [nlMean, nlHalfDiff, nlStep, nlGrad, Fin.sum_univ_two]
  ring

/-- Invariant basin, monotone collective contraction, and monotone transverse non-decrease
in the exact nonlinear breaking phase `0 ≤ γ < 1`, `0 < η ≤ 1/4`. -/
theorem nlBreakingBasinStep {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) {w : Fin 2 → ℝ}
    (hbasin : nlMean w ^ 2 + nlHalfDiff w ^ 2 ≤ 1 - γ) :
    nlMean (nlStep γ η w) ^ 2 + nlHalfDiff (nlStep γ η w) ^ 2 ≤ 1 - γ ∧
    |nlMean (nlStep γ η w)| ≤ (1 - η) * |nlMean w| ∧
    |nlHalfDiff w| ≤ |nlHalfDiff (nlStep γ η w)| ∧
    |nlHalfDiff (nlStep γ η w)| ≤ (1 + η * (1 - γ)) * |nlHalfDiff w| := by
  set μ := 1 - γ
  set s := nlMean w
  set z := nlHalfDiff w
  set r := s ^ 2 + z ^ 2
  have hμ_pos : 0 < μ := by linarith
  have hμ_le1 : μ ≤ 1 := by linarith
  have hr_nonneg : 0 ≤ r := by positivity
  have hs_fac_nonneg : 0 ≤ 1 - η * (1 + γ + r) := by
    have : 1 + γ + r ≤ 2 := by linarith
    nlinarith
  have hs_fac_le : 1 - η * (1 + γ + r) ≤ 1 - η := by
    nlinarith
  have hz_fac_ge1 : 1 ≤ 1 + η * (μ - r) := by
    have : 0 ≤ μ - r := by linarith
    nlinarith
  have hz_fac_nonneg : 0 ≤ 1 + η * (μ - r) := by linarith
  have hz_fac_le : 1 + η * (μ - r) ≤ 1 + η * μ := by
    nlinarith
  have hs_step : nlMean (nlStep γ η w) = (1 - η * (1 + γ + r)) * s := by
    rw [nlMeanStep]
    simp only [r, s, z]
    ring
  have hz_step : nlHalfDiff (nlStep γ η w) = (1 + η * (μ - r)) * z := by
    rw [nlHalfDiffStep]
    simp only [μ, r, s, z]
    ring
  have hs_abs : |nlMean (nlStep γ η w)| ≤ (1 - η) * |s| := by
    rw [hs_step, abs_mul, abs_of_nonneg hs_fac_nonneg]
    exact mul_le_mul_of_nonneg_right hs_fac_le (abs_nonneg s)
  have hs_sq_le : nlMean (nlStep γ η w) ^ 2 ≤ s ^ 2 := by
    have hfac1 : 1 - η * (1 + γ + r) ≤ 1 := by linarith
    rw [hs_step, mul_pow]
    have : (1 - η * (1 + γ + r)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg s]
  have hz_abs_ge : |z| ≤ |nlHalfDiff (nlStep γ η w)| := by
    rw [hz_step, abs_mul, abs_of_nonneg hz_fac_nonneg]
    nlinarith [abs_nonneg z]
  have hz_abs_le : |nlHalfDiff (nlStep γ η w)| ≤ (1 + η * μ) * |z| := by
    rw [hz_step, abs_mul, abs_of_nonneg hz_fac_nonneg]
    exact mul_le_mul_of_nonneg_right hz_fac_le (abs_nonneg z)
  have hbasin' : nlMean (nlStep γ η w) ^ 2 + nlHalfDiff (nlStep γ η w) ^ 2 ≤ μ := by
    have hrem : η * r * (2 + η * μ) ≤ 1 := by
      have hr1 : r ≤ 1 := le_trans hbasin hμ_le1
      have h2 : 2 + η * μ ≤ 9 / 4 := by nlinarith
      have h3 : η * r ≤ 1 / 4 := by nlinarith
      nlinarith
    have hrem_nonneg : 0 ≤ (μ - r) * (1 - η * r * (2 + η * μ)) :=
      mul_nonneg (by linarith) (by linarith)
    have hz_sq_bound :
        nlHalfDiff (nlStep γ η w) ^ 2 ≤ z ^ 2 + r * η * (μ - r) * (2 + η * μ) := by
      rw [hz_step, mul_pow]
      have hz_le_r : z ^ 2 ≤ r := by linarith [sq_nonneg s]
      have hfac_nonneg : 0 ≤ η * (μ - r) * (2 + η * (μ - r)) := by
        have : 0 ≤ μ - r := by linarith
        nlinarith
      have hfac_le : η * (μ - r) * (2 + η * (μ - r)) ≤ η * (μ - r) * (2 + η * μ) := by
        have : 0 ≤ η * (μ - r) := mul_nonneg hη0.le (by linarith)
        nlinarith
      have h1 : (1 + η * (μ - r)) ^ 2 * z ^ 2 = z ^ 2 + z ^ 2 * (η * (μ - r) * (2 + η * (μ - r))) := by ring
      rw [h1]
      have h2 : z ^ 2 * (η * (μ - r) * (2 + η * (μ - r))) ≤ r * (η * (μ - r) * (2 + η * μ)) :=
        mul_le_mul hz_le_r hfac_le hfac_nonneg hr_nonneg
      linarith
    linarith
  exact ⟨hbasin', hs_abs, hz_abs_ge, hz_abs_le⟩

/-- Iterated basin invariance, collective contraction, and transverse monotonicity/upper bound. -/
theorem nlBreakingBasinIter {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) {w₀ : Fin 2 → ℝ}
    (hbasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ) :
    ∀ t : ℕ,
      nlMean (nlTraj γ η w₀ t) ^ 2 + nlHalfDiff (nlTraj γ η w₀ t) ^ 2 ≤ 1 - γ ∧
      |nlMean (nlTraj γ η w₀ t)| ≤ (1 - η) ^ t * |nlMean w₀| ∧
      |nlHalfDiff w₀| ≤ |nlHalfDiff (nlTraj γ η w₀ t)| ∧
      |nlHalfDiff (nlTraj γ η w₀ t)| ≤ (1 + η * (1 - γ)) ^ t * |nlHalfDiff w₀|
  | 0 => by simp [nlTraj, hbasin]
  | t + 1 => by
      obtain ⟨hb, hs, hz_ge, hz_le⟩ := nlBreakingBasinIter hγ0 hγ1 hη0 hη1 hbasin t
      obtain ⟨hb', hs', hz_ge', hz_le'⟩ := nlBreakingBasinStep hγ0 hγ1 hη0 hη1 hb
      have h1_nonneg : 0 ≤ 1 - η := by linarith
      have h2_nonneg : 0 ≤ 1 + η * (1 - γ) := by nlinarith
      refine ⟨hb', ?_, le_trans hz_ge hz_ge', ?_⟩
      · calc
          |nlMean (nlTraj γ η w₀ (t + 1))| ≤ (1 - η) * |nlMean (nlTraj γ η w₀ t)| := hs'
          _ ≤ (1 - η) * ((1 - η) ^ t * |nlMean w₀|) := mul_le_mul_of_nonneg_left hs h1_nonneg
          _ = (1 - η) ^ (t + 1) * |nlMean w₀| := by ring
      · calc
          |nlHalfDiff (nlTraj γ η w₀ (t + 1))| ≤ (1 + η * (1 - γ)) * |nlHalfDiff (nlTraj γ η w₀ t)| := hz_le'
          _ ≤ (1 + η * (1 - γ)) * ((1 + η * (1 - γ)) ^ t * |nlHalfDiff w₀|) :=
                mul_le_mul_of_nonneg_left hz_le h2_nonneg
          _ = (1 + η * (1 - γ)) ^ (t + 1) * |nlHalfDiff w₀| := by ring

/-- Monotonicity of `|nlHalfDiff|` between any two times `t₁ ≤ t₂` inside the breaking basin. -/
theorem nlHalfDiffMonoInBasin {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) {w₀ : Fin 2 → ℝ}
    (hbasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    |nlHalfDiff (nlTraj γ η w₀ t₁)| ≤ |nlHalfDiff (nlTraj γ η w₀ t₂)| := by
  induction hle with
  | refl => exact le_refl _
  | @step k hk ih =>
      have hb := (nlBreakingBasinIter hγ0 hγ1 hη0 hη1 hbasin k).1
      exact le_trans ih (nlBreakingBasinStep hγ0 hγ1 hη0 hη1 hb).2.2.1

/-- Explicit finite separation horizon for the exact nonlinear 2-unit committee dynamics
(burn-in for the stable collective coordinate plus logarithmic amplification of `|z|`). -/
def nlEscapeSteps (γ η ε δ_half : ℝ) : ℕ :=
  let μ := 1 - γ
  let gap := (μ - (ε / 2) ^ 2) / 2
  Nat.ceil (Real.log (μ / gap) / Real.log (1 / (1 - η))) +
    escapeSteps (ε / 2) δ_half (-gap) η

/-- **Exact nonlinear spontaneous symmetry breaking (no linearization, no role menu):**
for `0 ≤ γ < 1`, `0 < η ≤ 1/4`, any initial point in the basin `s₀^2 + z₀^2 ≤ 1 - γ` with
any nonzero private difference `w₀ 0 ≠ w₀ 1` (without requiring `s₀ = 0`), and any macroscopic
threshold `0 < ε` with `(ε / 2)^2 < 1 - γ`, exact nonlinear gradient descent reaches
`|w_t 0 - w_t 1| ≥ ε` by `T_nl = nlEscapeSteps γ η ε |nlHalfDiff w₀|` and stays separated
for all `t ≥ T_nl`. -/
theorem nlBreakingFiniteSeparation {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) {w₀ : Fin 2 → ℝ}
    (hbasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ) (hpriv : w₀ 0 ≠ w₀ 1)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : (ε / 2) ^ 2 < 1 - γ) :
    ∀ t : ℕ, nlEscapeSteps γ η ε |nlHalfDiff w₀| ≤ t →
      ε ≤ |nlTraj γ η w₀ t 0 - nlTraj γ η w₀ t 1| := by
  set μ := 1 - γ
  set gap := (μ - (ε / 2) ^ 2) / 2
  set T_s := Nat.ceil (Real.log (μ / gap) / Real.log (1 / (1 - η)))
  set T_grow := escapeSteps (ε / 2) |nlHalfDiff w₀| (-gap) η
  have hμ_pos : 0 < μ := by linarith
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  have hz0_pos : 0 < |nlHalfDiff w₀| := abs_pos.mpr (by
    simp only [nlHalfDiff]
    intro h0
    apply hpriv
    linarith)
  -- Collective mode shrinks below `gap` for all `t ≥ T_s`.
  have hs_small : ∀ t : ℕ, T_s ≤ t → nlMean (nlTraj γ η w₀ t) ^ 2 ≤ gap := by
    intro t ht
    have hiter := nlBreakingBasinIter hγ0 hγ1 hη0 hη1 hbasin t
    have h1m : 0 < 1 - η := by linarith
    have hr : 1 < 1 / (1 - η) := by
      rw [one_lt_div h1m]
      linarith
    have hpow := powMulGeOfGeCeilLog hr hμ_pos hgap_pos ht
    have hinv_pow : (1 / (1 - η)) ^ t = ((1 - η) ^ t)⁻¹ := by
      rw [one_div, inv_pow]
    rw [hinv_pow] at hpow
    have hdecay : (1 - η) ^ t * μ ≤ gap := by
      have hpos_pow : 0 < (1 - η) ^ t := pow_pos h1m t
      have := mul_le_mul_of_nonneg_left hpow hpos_pow.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos_pow.ne', one_mul] at this
      linarith
    have hs0_sq : nlMean w₀ ^ 2 ≤ μ := by linarith [sq_nonneg (nlHalfDiff w₀)]
    have hpow_le : (1 - η) ^ (2 * t) ≤ (1 - η) ^ t := by
      rw [pow_mul]
      have hsq_le : ((1 - η) ^ 2) ≤ 1 - η := by nlinarith
      exact pow_le_pow_left₀ (sq_nonneg _) hsq_le t
    have hs_sq : nlMean (nlTraj γ η w₀ t) ^ 2 ≤ (1 - η) ^ (2 * t) * nlMean w₀ ^ 2 := by
      have h1 : nlMean (nlTraj γ η w₀ t) ^ 2 = |nlMean (nlTraj γ η w₀ t)| ^ 2 := (sq_abs _).symm
      have h2 : ((1 - η) ^ t * |nlMean w₀|) ^ 2 = (1 - η) ^ (2 * t) * nlMean w₀ ^ 2 := by
        rw [mul_pow, sq_abs, ← pow_mul, mul_comm t 2]
      rw [h1, ← h2]
      exact pow_le_pow_left₀ (abs_nonneg _) hiter.2.1 2
    calc
      nlMean (nlTraj γ η w₀ t) ^ 2 ≤ (1 - η) ^ (2 * t) * nlMean w₀ ^ 2 := hs_sq
      _ ≤ (1 - η) ^ t * μ := mul_le_mul hpow_le hs0_sq (sq_nonneg _) (pow_nonneg h1m.le t)
      _ ≤ gap := hdecay
  -- Prove `ε / 2 ≤ |nlHalfDiff (nlTraj γ η w₀ (T_s + T_grow))|` by contradiction.
  have hreach : ε / 2 ≤ |nlHalfDiff (nlTraj γ η w₀ (T_s + T_grow))| := by
    by_contra hlt
    push Not at hlt
    have hgrow : ∀ k : ℕ, k ≤ T_grow →
        (1 + η * gap) ^ k * |nlHalfDiff w₀| ≤ |nlHalfDiff (nlTraj γ η w₀ (T_s + k))| := by
      intro k hk
      induction k with
      | zero =>
          simp only [pow_zero, one_mul, add_zero]
          exact (nlBreakingBasinIter hγ0 hγ1 hη0 hη1 hbasin T_s).2.2.1
      | succ k ih =>
          have hk_le : k ≤ T_grow := Nat.le_of_succ_le hk
          have hih := ih hk_le
          have hzk_lt : |nlHalfDiff (nlTraj γ η w₀ (T_s + k))| < ε / 2 :=
            lt_of_le_of_lt
              (nlHalfDiffMonoInBasin hγ0 hγ1 hη0 hη1 hbasin (Nat.add_le_add_left hk_le T_s))
              hlt
          have hzk_sq : nlHalfDiff (nlTraj γ η w₀ (T_s + k)) ^ 2 < (ε / 2) ^ 2 := by
            rw [← sq_abs (nlHalfDiff (nlTraj γ η w₀ (T_s + k)))]
            exact pow_lt_pow_left₀ hzk_lt (abs_nonneg _) (by norm_num)
          have hsk_sq : nlMean (nlTraj γ η w₀ (T_s + k)) ^ 2 ≤ gap :=
            hs_small (T_s + k) (Nat.le_add_right T_s k)
          have hmargin : gap ≤ μ - nlMean (nlTraj γ η w₀ (T_s + k)) ^ 2 -
              nlHalfDiff (nlTraj γ η w₀ (T_s + k)) ^ 2 := by
            have hgap_def : 2 * gap = μ - (ε / 2) ^ 2 := by dsimp only [gap]; ring
            linarith
          have hstep_eq : nlHalfDiff (nlTraj γ η w₀ (T_s + (k + 1))) =
              (1 + η * (μ - nlMean (nlTraj γ η w₀ (T_s + k)) ^ 2 -
                nlHalfDiff (nlTraj γ η w₀ (T_s + k)) ^ 2)) *
                nlHalfDiff (nlTraj γ η w₀ (T_s + k)) := by
            have := nlHalfDiffStep γ η (nlTraj γ η w₀ (T_s + k))
            simpa [nlTraj, Nat.add_assoc, μ] using this
          have hfac_ge : 1 + η * gap ≤
              1 + η * (μ - nlMean (nlTraj γ η w₀ (T_s + k)) ^ 2 -
                nlHalfDiff (nlTraj γ η w₀ (T_s + k)) ^ 2) := by nlinarith
          have hfac_nonneg : 0 ≤ 1 + η * (μ - nlMean (nlTraj γ η w₀ (T_s + k)) ^ 2 -
              nlHalfDiff (nlTraj γ η w₀ (T_s + k)) ^ 2) := by nlinarith
          have hstep_abs : (1 + η * gap) * |nlHalfDiff (nlTraj γ η w₀ (T_s + k))| ≤
              |nlHalfDiff (nlTraj γ η w₀ (T_s + (k + 1)))| := by
            rw [hstep_eq, abs_mul, abs_of_nonneg hfac_nonneg]
            exact mul_le_mul_of_nonneg_right hfac_ge (abs_nonneg _)
          calc
            (1 + η * gap) ^ (k + 1) * |nlHalfDiff w₀|
                = (1 + η * gap) * ((1 + η * gap) ^ k * |nlHalfDiff w₀|) := by ring
            _ ≤ (1 + η * gap) * |nlHalfDiff (nlTraj γ η w₀ (T_s + k))| :=
                  mul_le_mul_of_nonneg_left hih (by nlinarith)
            _ ≤ |nlHalfDiff (nlTraj γ η w₀ (T_s + (k + 1)))| := hstep_abs
    have hfinal := hgrow T_grow (le_refl T_grow)
    have hpow : ε / 2 ≤ (1 + η * gap) ^ T_grow * |nlHalfDiff w₀| := by
      have hceil : Nat.ceil (Real.log ((ε / 2) / |nlHalfDiff w₀|) / Real.log (1 + η * gap)) ≤ T_grow := by
        simp [T_grow, escapeSteps, mul_neg, sub_neg_eq_add]
      exact powMulGeOfGeCeilLog (by nlinarith) (by linarith) hz0_pos hceil
    linarith
  intro t ht
  have hmono := nlHalfDiffMonoInBasin hγ0 hγ1 hη0 hη1 hbasin ht
  have hge : ε / 2 ≤ |nlHalfDiff (nlTraj γ η w₀ t)| := le_trans hreach hmono
  rw [nlDiffEqTwoMulHalfDiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- **Exact nonlinear collapse phase (`γ > 1`):** above the critical decay `γ_c = 1`, for any
initial energy bound `s₀^2 + z₀^2 ≤ B` and step size `0 < η` with `η * (γ + 1 + B) ≤ 1`,
the exact nonlinear gradient step contracts unit separation exponentially as
`(1 - η * (γ - 1))^t * |w₀ 0 - w₀ 1|`. -/
theorem nlCollapseAboveThreshold {γ η B : ℝ} (hγ : 1 < γ) (hη : 0 < η)
    (hstab : η * (γ + 1 + B) ≤ 1) {w₀ : Fin 2 → ℝ}
    (hB : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ B) :
    ∀ t : ℕ,
      nlMean (nlTraj γ η w₀ t) ^ 2 + nlHalfDiff (nlTraj γ η w₀ t) ^ 2 ≤ B ∧
      |nlTraj γ η w₀ t 0 - nlTraj γ η w₀ t 1| ≤
        (1 - η * (γ - 1)) ^ t * |w₀ 0 - w₀ 1| := by
  have hB0 : 0 ≤ B := le_trans (by positivity) hB
  intro t
  induction t with
  | zero => simp [nlTraj, hB]
  | succ t ih =>
      obtain ⟨hBt, hdt⟩ := ih
      set w := nlTraj γ η w₀ t
      set r := nlMean w ^ 2 + nlHalfDiff w ^ 2
      have hr0 : 0 ≤ r := by positivity
      have hfac_z_nonneg : 0 ≤ 1 - η * (γ - 1 + r) := by nlinarith
      have hfac_z_le : 1 - η * (γ - 1 + r) ≤ 1 - η * (γ - 1) := by nlinarith
      have hfac_s_nonneg : 0 ≤ 1 - η * (γ + 1 + r) := by nlinarith
      have hfac_s_le : 1 - η * (γ + 1 + r) ≤ 1 - η * (γ - 1) := by nlinarith
      have hrate_nonneg : 0 ≤ 1 - η * (γ - 1) := by nlinarith
      have hrate_le1 : 1 - η * (γ - 1) ≤ 1 := by nlinarith
      have hs_eq : nlMean (nlStep γ η w) = (1 - η * (γ + 1 + r)) * nlMean w := by
        rw [nlMeanStep]; simp only [r]; ring
      have hz_eq : nlHalfDiff (nlStep γ η w) = (1 - η * (γ - 1 + r)) * nlHalfDiff w := by
        rw [nlHalfDiffStep]; simp only [r]; ring
      have hBt' : nlMean (nlStep γ η w) ^ 2 + nlHalfDiff (nlStep γ η w) ^ 2 ≤ B := by
        rw [hs_eq, hz_eq, mul_pow, mul_pow]
        have hs1 : (1 - η * (γ + 1 + r)) ^ 2 ≤ 1 := by nlinarith
        have hz1 : (1 - η * (γ - 1 + r)) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg (nlMean w), sq_nonneg (nlHalfDiff w)]
      have hdt' : |nlStep γ η w 0 - nlStep γ η w 1| ≤
          (1 - η * (γ - 1)) ^ (t + 1) * |w₀ 0 - w₀ 1| := by
        rw [nlDiffEqTwoMulHalfDiff, hz_eq,
          show 2 * ((1 - η * (γ - 1 + r)) * nlHalfDiff w) =
            (1 - η * (γ - 1 + r)) * (w 0 - w 1) by simp [nlHalfDiff]; ring,
          abs_mul, abs_of_nonneg hfac_z_nonneg]
        calc
          (1 - η * (γ - 1 + r)) * |w 0 - w 1|
              ≤ (1 - η * (γ - 1)) * |w 0 - w 1| :=
                mul_le_mul_of_nonneg_right hfac_z_le (abs_nonneg _)
          _ ≤ (1 - η * (γ - 1)) * ((1 - η * (γ - 1)) ^ t * |w₀ 0 - w₀ 1|) :=
                mul_le_mul_of_nonneg_left hdt hrate_nonneg
          _ = (1 - η * (γ - 1)) ^ (t + 1) * |w₀ 0 - w₀ 1| := by ring
      exact ⟨hBt', hdt'⟩

/-- **Diagonal trapping even below threshold:** without private perturbation (`w₀ 0 = w₀ 1`),
the exact nonlinear trajectory stays on the diagonal forever (even when `0 ≤ γ < 1`), and
in the basin it contracts back to the symmetric saddle `(0, 0)`. -/
theorem nlDiagonalTrapsEvenBelowThreshold {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) {w₀ : Fin 2 → ℝ}
    (hDiag : OnDiagonal w₀) (hbasin : nlMean w₀ ^ 2 ≤ 1 - γ) (t : ℕ) :
    OnDiagonal (nlTraj γ η w₀ t) ∧
    |nlTraj γ η w₀ t 0 - nlTraj γ η w₀ t 1| = 0 ∧
    |nlMean (nlTraj γ η w₀ t)| ≤ (1 - η) ^ t * |nlMean w₀| := by
  have hz0 : nlHalfDiff w₀ = 0 := by simp [nlHalfDiff, hDiag 0 1]
  have hb : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ := by simpa [hz0] using hbasin
  have hdiag_t : OnDiagonal (nlTraj γ η w₀ t) :=
    equivariantTrajKeepsDiagonal (nlStepPermEquivariant γ η) hDiag t
  refine ⟨hdiag_t, by rw [hdiag_t 0 1, sub_self, abs_zero],
    (nlBreakingBasinIter hγ0 hγ1 hη0 hη1 hb t).2.1⟩

/-- Exact nonlinear trajectory started at the symmetric saddle `(0, 0)` stays at `(0, 0)` forever. -/
theorem nlSaddleFixed (γ η : ℝ) : ∀ t : ℕ, nlTraj γ η (fun _ => 0) t = fun _ => 0
  | 0 => rfl
  | t + 1 => by
      rw [nlTraj, trajSucc, ← nlTraj, nlSaddleFixed γ η t]
      funext i
      simp [nlStep, nlGrad]

/-! ### Breaking `Observation.Closed` in the nonlinear witness (input-intrinsic predicate) -/

/-- Permutation-invariant quadratic committee output on input `x : ℝ`. -/
def committeeOut (w : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  ((w 0) ^ 2 + (w 1) ^ 2) / 2 * x ^ 2

/-- Permutation-invariant unit spread readout on input `x : ℝ`, blind on the entire diagonal. -/
def unitSpread (w : Fin 2 → ℝ) (x : ℝ) : ℝ :=
  (w 0 - w 1) ^ 2 * x ^ 2

/-- Input-intrinsic predicate distinguishing nonzero inputs from `0` (does not mention weights). -/
def NonzeroInput (x : ℝ) : Prop := x ≠ 0

theorem committeeOutPermInvariant (σ : Equiv.Perm (Fin 2)) (w : Fin 2 → ℝ) (x : ℝ) :
    committeeOut (w ∘ σ) x = committeeOut w x := by
  unfold committeeOut
  have h : ∑ j : Fin 2, ((w ∘ σ) j) ^ 2 = ∑ j : Fin 2, (w j) ^ 2 :=
    Equiv.sum_comp σ (fun k => (w k) ^ 2)
  simp only [Fin.sum_univ_two, Function.comp_apply] at h ⊢
  rw [h]

theorem unitSpreadPermInvariant (σ : Equiv.Perm (Fin 2)) (w : Fin 2 → ℝ) (x : ℝ) :
    unitSpread (w ∘ σ) x = unitSpread w x := by
  unfold unitSpread
  simp only [Function.comp_apply]
  have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  generalize h0 : σ 0 = a at hne ⊢
  generalize h1 : σ 1 = b at hne ⊢
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · rfl
  · change (w 1 - w 0) ^ 2 * x ^ 2 = (w 0 - w 1) ^ 2 * x ^ 2
    ring
  · exact absurd rfl hne

theorem unitSpreadZeroOnDiagonal {w : Fin 2 → ℝ} (hDiag : OnDiagonal w) (x : ℝ) :
    unitSpread w x = 0 := by
  simp [unitSpread, hDiag 0 1]

/-- **Input-intrinsic observation separation from exact nonlinear symmetry breaking (narrowed):**
the premise `hpriv : w₀ 0 ≠ w₀ 1` already separates `NonzeroInput` qualitatively at `t = 0`
(under `unitSpread w₀`, because `(w₀ 0 - w₀ 1)^2 > 0`). What `nlTraj` adds after
`T_nl = nlEscapeSteps γ η ε |nlHalfDiff w₀|` exact nonlinear gradient steps is **quantitative
amplitude amplification** to `|w_t 0 - w_t 1| ≥ ε` (hence `ε^2 / 4 ≤ committeeOut w_t 1` and
`ε^2 ≤ unitSpread w_t 1`):
1. `committeeOut` breaks the symmetric saddle `(0, 0)` blindness for `NonzeroInput`
   (`FiberSplit` at `(0,0)` → `Observation.Closed` and `¬ FiberSplit` at `w_t`, plus
   `Observation.wideningRefinesSeparates`);
2. `unitSpread` (100% permutation-invariant) is blind on the **entire** identical-unit diagonal
   `∀ w_diag, OnDiagonal w_diag → FiberSplit (unitSpread w_diag) NonzeroInput`, and breaks that
   diagonal blindness into exact `Observation.Closed` separation at `w_t` via
   `Observation.wideningRefinesSeparates`. -/
theorem nlSplittingBreaksClosedInputIntrinsic {γ η : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) {w₀ : Fin 2 → ℝ}
    (hbasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ) (hpriv : w₀ 0 ≠ w₀ 1)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : (ε / 2) ^ 2 < 1 - γ)
    {t : ℕ} (ht : nlEscapeSteps γ η ε |nlHalfDiff w₀| ≤ t) :
    let w_t := nlTraj γ η w₀ t
    -- (1) Committee output separates `NonzeroInput` relative to the symmetric saddle `(0,0)`
    (ε ^ 2 / 4 ≤ committeeOut w_t 1 ∧
     FiberSplit (committeeOut (fun _ => 0)) NonzeroInput ∧
     ¬ FiberSplit (committeeOut w_t) NonzeroInput ∧
     Closed (fun x y => committeeOut w_t x = committeeOut w_t y) NonzeroInput ∧
     (¬ ∃ cert : ℝ → Prop, Closed (fun x y => committeeOut (fun _ => 0) x = committeeOut (fun _ => 0) y) cert ∧
        ∀ x, cert x ↔ NonzeroInput x) ∧
     committeeOut w_t 1 ≠ committeeOut w_t 0) ∧
    -- (2) Permutation-invariant `unitSpread` separates `NonzeroInput` relative to EVERY diagonal point
    (ε ^ 2 ≤ unitSpread w_t 1 ∧
     (∀ w_diag : Fin 2 → ℝ, OnDiagonal w_diag →
       FiberSplit (unitSpread w_diag) NonzeroInput ∧
       (¬ ∃ cert : ℝ → Prop,
          Closed (fun x y => unitSpread w_diag x = unitSpread w_diag y) cert ∧
          ∀ x, cert x ↔ NonzeroInput x)) ∧
     ¬ FiberSplit (unitSpread w_t) NonzeroInput ∧
     Closed (fun x y => unitSpread w_t x = unitSpread w_t y) NonzeroInput ∧
     unitSpread w_t 1 ≠ unitSpread w_t 0) := by
  dsimp only
  set w_t := nlTraj γ η w₀ t
  have hsep : ε ≤ |w_t 0 - w_t 1| :=
    nlBreakingFiniteSeparation hγ0 hγ1 hη0 hη1 hbasin hpriv hε hε_lt t ht
  have hdiff_sq : ε ^ 2 ≤ (w_t 0 - w_t 1) ^ 2 := by
    rw [← sq_abs (w_t 0 - w_t 1)]
    exact pow_le_pow_left₀ hε.le hsep 2
  have hcoeff_out : ε ^ 2 / 4 ≤ ((w_t 0) ^ 2 + (w_t 1) ^ 2) / 2 := by
    have hid : ((w_t 0) ^ 2 + (w_t 1) ^ 2) / 2 =
        ((w_t 0 + w_t 1) / 2) ^ 2 + (w_t 0 - w_t 1) ^ 2 / 4 := by ring
    linarith [sq_nonneg ((w_t 0 + w_t 1) / 2)]
  have hcoeff_out_pos : 0 < ((w_t 0) ^ 2 + (w_t 1) ^ 2) / 2 := by nlinarith
  have hdiff_sq_pos : 0 < (w_t 0 - w_t 1) ^ 2 := by nlinarith
  have hClosedOut : Closed (fun x y => committeeOut w_t x = committeeOut w_t y) NonzeroInput := by
    intro x hx y hxy
    simp only [committeeOut] at hxy
    have hsq : x ^ 2 = y ^ 2 := mul_left_cancel₀ hcoeff_out_pos.ne' hxy
    intro hy
    apply hx
    have : x ^ 2 = 0 := by rw [hsq, hy]; ring
    exact sq_eq_zero_iff.mp this
  have hClosedSpread : Closed (fun x y => unitSpread w_t x = unitSpread w_t y) NonzeroInput := by
    intro x hx y hxy
    simp only [unitSpread] at hxy
    have hsq : x ^ 2 = y ^ 2 := mul_left_cancel₀ hdiff_sq_pos.ne' hxy
    intro hy
    apply hx
    have : x ^ 2 = 0 := by rw [hsq, hy]; ring
    exact sq_eq_zero_iff.mp this
  have h10_yes : NonzeroInput 1 := one_ne_zero
  have h10_no : ¬ NonzeroInput 0 := fun h => h rfl
  have hwidenOut := wideningRefinesSeparates
    (AgreeCoarse := fun x y => committeeOut (fun _ => 0) x = committeeOut (fun _ => 0) y)
    (AgreeWide := fun x y => committeeOut w_t x = committeeOut w_t y)
    (PropU := NonzeroInput)
    (fun x y _ => by simp [committeeOut])
    (by simp [committeeOut]) h10_yes h10_no ⟨NonzeroInput, hClosedOut, fun _ => Iff.rfl⟩
  refine ⟨⟨by simpa [committeeOut] using hcoeff_out,
    ⟨1, 0, by simp [committeeOut], h10_yes, h10_no⟩,
    closedNotFiberSplit hClosedOut, hClosedOut, hwidenOut.2.1, hwidenOut.2.2.1⟩, ?_⟩
  refine ⟨by simpa [unitSpread] using hdiff_sq, ?_,
    closedNotFiberSplit hClosedSpread, hClosedSpread, ?_⟩
  · intro w_diag hDiag
    have hCoarseEq : ∀ x y : ℝ, unitSpread w_diag x = unitSpread w_diag y := fun x y => by
      rw [unitSpreadZeroOnDiagonal hDiag x, unitSpreadZeroOnDiagonal hDiag y]
    have hwidenSp := wideningRefinesSeparates
      (AgreeCoarse := fun x y => unitSpread w_diag x = unitSpread w_diag y)
      (AgreeWide := fun x y => unitSpread w_t x = unitSpread w_t y)
      (PropU := NonzeroInput)
      (fun x y _ => hCoarseEq x y)
      (hCoarseEq 1 0) h10_yes h10_no ⟨NonzeroInput, hClosedSpread, fun _ => Iff.rfl⟩
    exact ⟨⟨1, 0, hCoarseEq 1 0, h10_yes, h10_no⟩, hwidenSp.2.1⟩
  · have h1 : unitSpread w_t 1 = (w_t 0 - w_t 1) ^ 2 := by simp [unitSpread]
    have h0 : unitSpread w_t 0 = 0 := by simp [unitSpread]
    rw [h1, h0]
    exact hdiff_sq_pos.ne'

/-- Non-vacuous concrete numerical instantiation of the nonlinear 2-unit witness
(`γ = 1/2`, `η = 1/4`, `w₀ = ![1/10, -1/10]`, `ε = 1`). -/
theorem nlConcreteWitness :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (1 : ℝ) ≤ |nlTraj (1 / 2) (1 / 4) ![1 / 10, -(1 / 10)] t 0 -
                 nlTraj (1 / 2) (1 / 4) ![1 / 10, -(1 / 10)] t 1| ∧
      Closed (fun x y => unitSpread (nlTraj (1 / 2) (1 / 4) ![1 / 10, -(1 / 10)] t) x =
                          unitSpread (nlTraj (1 / 2) (1 / 4) ![1 / 10, -(1 / 10)] t) y)
        NonzeroInput := by
  let w₀ : Fin 2 → ℝ := ![1 / 10, -(1 / 10)]
  have hbasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - (1 / 2 : ℝ) := by
    norm_num [w₀, nlMean, nlHalfDiff]
  have hpriv : w₀ 0 ≠ w₀ 1 := by norm_num [w₀]
  have hε_lt : ((1 : ℝ) / 2) ^ 2 < 1 - (1 / 2 : ℝ) := by norm_num
  refine ⟨nlEscapeSteps (1 / 2) (1 / 4) 1 |nlHalfDiff w₀|, fun t ht => ?_⟩
  refine ⟨nlBreakingFiniteSeparation (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hbasin hpriv (by norm_num) hε_lt t ht, ?_⟩
  exact (nlSplittingBreaksClosedInputIntrinsic (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hbasin hpriv (by norm_num) hε_lt ht).2.2.2.2.1

end NonlinearWitness

/-! ## 5. Dual permanent boundaries (`FiniteLog` and `Boundaries.ParamIndep`) -/

section DualBoundaries

/-- Boolean threshold stream recording whether two units have separated by at least `ε`. -/
def splitFlag (ε : ℝ) (w : ℕ → Fin 2 → ℝ) (t : ℕ) : Bool :=
  decide (ε ≤ |w t 0 - w t 1|)

/-- Streams produced by genuine exact nonlinear trajectories starting in the breaking basin. -/
def AdmittedNLStream (γ η ε : ℝ) (x : ℕ → Bool) : Prop :=
  ∃ w₀ : Fin 2 → ℝ,
    nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ ∧
    x = splitFlag ε (nlTraj γ η w₀)

/-- **Finite-log boundary (`验 ⊭`, no certification of "never breaks"):**
for `0 ≤ γ < 1`, `0 < η ≤ 1/4`, and `0 < ε` with `(ε/2)^2 < 1 - γ`, at EVERY finite horizon `T`
there exist two genuine exact nonlinear gradient trajectories—the symmetric saddle `(0, 0)` and a
tiny private perturbation `(δ_T, -δ_T)`—whose threshold streams share the exact same `T`-prefix,
while the first never breaks (`NeverAlarm`) and the second crosses `ε` after `T`.
Hence every sound `T`-prefix alarm misses a genuine breaking trajectory, and no exact `T`-prefix
certificate of "never breaks" exists. -/
theorem finiteLogCannotCertifyNoBreak {γ η ε : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hε : 0 < ε) (hε_lt : (ε / 2) ^ 2 < 1 - γ) (T : ℕ) :
    PrefixSplit streamPrefix (AdmittedNLStream γ η ε) NeverAlarm T ∧
    (∀ alarm : List Bool → Bool,
      SoundAlarm streamPrefix (AdmittedNLStream γ η ε) NeverAlarm T alarm →
      ∃ b, AdmittedNLStream γ η ε b ∧ ¬ NeverAlarm b ∧ alarm (streamPrefix T b) = false) ∧
    ¬ ExactPrefixCert streamPrefix (AdmittedNLStream γ η ε) NeverAlarm T := by
  have hSplit : ∀ H : ℕ, PrefixSplit streamPrefix (AdmittedNLStream γ η ε) NeverAlarm H := by
    intro H
    set μ := 1 - γ
    have hμ_pos : 0 < μ := by linarith
    set δ : ℝ := min (ε / (4 * (1 + η * μ) ^ H)) (Real.sqrt μ / 2)
    have hbase_ge1 : 1 ≤ 1 + η * μ := by nlinarith
    have hpow_pos : 0 < (1 + η * μ) ^ H := pow_pos (by linarith) H
    have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (div_pos (Real.sqrt_pos.mpr hμ_pos) (by norm_num))
    let w_pert : Fin 2 → ℝ := ![δ, -δ]
    have hmean_p : nlMean w_pert = 0 := by simp [w_pert, nlMean]
    have hhalf_p : nlHalfDiff w_pert = δ := by simp [w_pert, nlHalfDiff]
    have hδ_le_sqrt : δ ≤ Real.sqrt μ / 2 := min_le_right _ _
    have hδ_sq_le : δ ^ 2 ≤ μ := by
      have h1 : δ ^ 2 ≤ (Real.sqrt μ / 2) ^ 2 :=
        pow_le_pow_left₀ hδ_pos.le hδ_le_sqrt 2
      have h2 : (Real.sqrt μ / 2) ^ 2 = μ / 4 := by
        rw [div_pow, Real.sq_sqrt hμ_pos.le]; ring
      linarith
    have hbasin_p : nlMean w_pert ^ 2 + nlHalfDiff w_pert ^ 2 ≤ 1 - γ := by
      rw [hmean_p, hhalf_p]
      simpa [μ] using hδ_sq_le
    have hbasin_0 : nlMean (fun _ : Fin 2 => (0 : ℝ)) ^ 2 +
        nlHalfDiff (fun _ : Fin 2 => (0 : ℝ)) ^ 2 ≤ 1 - γ := by
      simp only [nlMean, nlHalfDiff]
      linarith
    have hpriv_p : w_pert 0 ≠ w_pert 1 := by
      simp only [w_pert, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    have hgood_never : NeverAlarm (splitFlag ε (nlTraj γ η (fun _ => 0))) := by
      intro t
      rw [splitFlag, nlSaddleFixed]
      simp [not_le.mpr hε]
    have hbad_breaks : ¬ NeverAlarm (splitFlag ε (nlTraj γ η w_pert)) := by
      intro hall
      set T_hit := nlEscapeSteps γ η ε |nlHalfDiff w_pert|
      have hsep := nlBreakingFiniteSeparation hγ0 hγ1 hη0 hη1 hbasin_p hpriv_p hε hε_lt
        T_hit (le_refl _)
      have hfalse := hall T_hit
      rw [splitFlag, decide_eq_true hsep] at hfalse
      exact Bool.noConfusion hfalse
    have hagree : ∀ t : ℕ, t ≤ H →
        splitFlag ε (nlTraj γ η (fun _ => 0)) t = splitFlag ε (nlTraj γ η w_pert) t := by
      intro t ht
      rw [hgood_never t]
      symm
      rw [splitFlag, decide_eq_false_iff_not, not_le]
      have hup := (nlBreakingBasinIter hγ0 hγ1 hη0 hη1 hbasin_p t).2.2.2
      rw [hhalf_p, abs_of_pos hδ_pos] at hup
      have hpow_le : (1 + η * μ) ^ t ≤ (1 + η * μ) ^ H := pow_le_pow_right₀ hbase_ge1 ht
      have hδ_le_eps : δ ≤ ε / (4 * (1 + η * μ) ^ H) := min_le_left _ _
      have hdiff_lt : |nlTraj γ η w_pert t 0 - nlTraj γ η w_pert t 1| ≤ ε / 2 := by
        rw [nlDiffEqTwoMulHalfDiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have h1 : (1 + η * μ) ^ t * δ ≤ (1 + η * μ) ^ H * (ε / (4 * (1 + η * μ) ^ H)) :=
          mul_le_mul hpow_le hδ_le_eps hδ_pos.le hpow_pos.le
        have h2 : (1 + η * μ) ^ H * (ε / (4 * (1 + η * μ) ^ H)) = ε / 4 := by
          field_simp [hpow_pos.ne']
        linarith
      linarith
    exact ⟨splitFlag ε (nlTraj γ η (fun _ => 0)), splitFlag ε (nlTraj γ η w_pert),
      ⟨fun _ => 0, hbasin_0, rfl⟩, ⟨w_pert, hbasin_p, rfl⟩,
      streamPrefixEqOfAgree hagree, hgood_never, hbad_breaks⟩
  have hnev := neverCertified hSplit T
  exact ⟨hSplit T, hnev.1, hnev.2⟩

/-- Trajectory that follows `nlStep γ η` up to step `K` and switches to decay `γ'` afterwards. -/
def regimeSwitchTraj (γ γ' η : ℝ) (K : ℕ) (w₀ : Fin 2 → ℝ) : ℕ → (Fin 2 → ℝ)
  | 0 => w₀
  | t + 1 =>
      if t < K then nlStep γ η (regimeSwitchTraj γ γ' η K w₀ t)
      else nlStep γ' η (regimeSwitchTraj γ γ' η K w₀ t)

theorem regimeSwitchTrajLe (γ γ' η : ℝ) (K : ℕ) (w₀ : Fin 2 → ℝ) :
    ∀ t : ℕ, t ≤ K → regimeSwitchTraj γ γ' η K w₀ t = nlTraj γ η w₀ t
  | 0, _ => rfl
  | t + 1, ht => by
      have hlt : t < K := Nat.lt_of_succ_le ht
      rw [regimeSwitchTraj, if_pos hlt, regimeSwitchTrajLe γ γ' η K w₀ t (Nat.le_of_lt hlt)]
      rfl

theorem regimeSwitchTrajShift (γ γ' η : ℝ) (K : ℕ) (w₀ : Fin 2 → ℝ) :
    ∀ k : ℕ, regimeSwitchTraj γ γ' η K w₀ (K + k) =
      nlTraj γ' η (nlTraj γ η w₀ K) k
  | 0 => by simpa using regimeSwitchTrajLe γ γ' η K w₀ K (le_refl K)
  | k + 1 => by
      have hadd : K + (k + 1) = (K + k) + 1 := (Nat.add_assoc K k 1).symm
      rw [hadd, regimeSwitchTraj, if_neg (by omega), regimeSwitchTrajShift γ γ' η K w₀ k]
      rfl

/-- Streams produced by nonlinear trajectories with an optional later decay jump to `γ' > 1`. -/
def AdmittedRegimeStream (γ γ' η ε : ℝ) (w₀ : Fin 2 → ℝ) (x : ℕ → Bool) : Prop :=
  x = splitFlag ε (nlTraj γ η w₀) ∨
  ∃ K : ℕ, x = splitFlag ε (regimeSwitchTraj γ γ' η K w₀)

/-- Predicate that a threshold stream remains separated (`true`) at every step. -/
def AlwaysSplit (x : ℕ → Bool) : Prop := ∀ t, x t = true

/-- **Finite-log boundary (`验 ⊭`, no certification that an emerged split persists forever):**
starting from an already separated state `|w₀ 0 - w₀ 1| ≥ ε` in the breaking basin (`0 ≤ γ < 1`),
at every horizon `T` the persistent trajectory (`γ` constant) and the post-`T` regime-shifted
trajectory (`γ' > 1` after step `T`) share the exact same `T`-prefix of threshold readings,
while the first stays separated forever (`AlwaysSplit`) and the second collapses below `ε`
exponentially by `nlCollapseAboveThreshold`. -/
theorem finiteLogCannotCertifyPermanentSplit {γ γ' η ε : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hγ' : 1 < γ')
    (hη0 : 0 < η) (hη1 : η ≤ 1 / 4) (hstab' : η * (γ' + 1 + (1 - γ)) ≤ 1)
    {w₀ : Fin 2 → ℝ} (hbasin : nlMean w₀ ^ 2 + nlHalfDiff w₀ ^ 2 ≤ 1 - γ)
    (hε : 0 < ε) (hinit : ε ≤ |w₀ 0 - w₀ 1|) (T : ℕ) :
    PrefixSplit streamPrefix (AdmittedRegimeStream γ γ' η ε w₀) AlwaysSplit T ∧
    (∀ alarm : List Bool → Bool,
      SoundAlarm streamPrefix (AdmittedRegimeStream γ γ' η ε w₀) AlwaysSplit T alarm →
      ∃ b, AdmittedRegimeStream γ γ' η ε w₀ b ∧ ¬ AlwaysSplit b ∧
        alarm (streamPrefix T b) = false) ∧
    ¬ ExactPrefixCert streamPrefix (AdmittedRegimeStream γ γ' η ε w₀) AlwaysSplit T := by
  have hSplit : ∀ H : ℕ, PrefixSplit streamPrefix (AdmittedRegimeStream γ γ' η ε w₀) AlwaysSplit H := by
    intro H
    have hgood : AlwaysSplit (splitFlag ε (nlTraj γ η w₀)) := by
      intro t
      rw [splitFlag, decide_eq_true_eq]
      have hmono := (nlBreakingBasinIter hγ0 hγ1 hη0 hη1 hbasin t).2.2.1
      rw [nlDiffEqTwoMulHalfDiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [nlDiffEqTwoMulHalfDiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hinit
      linarith
    have hagree : ∀ t : ℕ, t ≤ H →
        splitFlag ε (nlTraj γ η w₀) t = splitFlag ε (regimeSwitchTraj γ γ' η H w₀) t := by
      intro t ht
      simp only [splitFlag, regimeSwitchTrajLe γ γ' η H w₀ t ht]
    have hbad : ¬ AlwaysSplit (splitFlag ε (regimeSwitchTraj γ γ' η H w₀)) := by
      intro hall
      set wH := nlTraj γ η w₀ H
      have hbasinH : nlMean wH ^ 2 + nlHalfDiff wH ^ 2 ≤ 1 - γ :=
        (nlBreakingBasinIter hγ0 hγ1 hη0 hη1 hbasin H).1
      set rate := 1 - η * (γ' - 1)
      have hrate_pos : 0 < rate := by nlinarith
      have hrate_lt1 : rate < 1 := by nlinarith
      have hinv_gt1 : 1 < 1 / rate := by
        rw [one_lt_div hrate_pos]
        exact hrate_lt1
      set dH := |wH 0 - wH 1|
      have hdH_pos : 0 < dH := by
        have hsepH := hgood H
        rw [splitFlag, decide_eq_true_eq] at hsepH
        exact lt_of_lt_of_le hε hsepH
      set K_col := Nat.ceil (Real.log (2 * dH / ε) / Real.log (1 / rate))
      have hpow := powMulGeOfGeCeilLog hinv_gt1 (by linarith : 0 < 2 * dH) hε (le_refl K_col)
      rw [one_div, inv_pow] at hpow
      have hdecay : rate ^ K_col * dH ≤ ε / 2 := by
        have hpos_p : 0 < rate ^ K_col := pow_pos hrate_pos K_col
        have h1 : rate ^ K_col * (2 * dH) ≤ rate ^ K_col * ((rate ^ K_col)⁻¹ * ε) :=
          mul_le_mul_of_nonneg_left hpow hpos_p.le
        have h2 : rate ^ K_col * ((rate ^ K_col)⁻¹ * ε) = ε := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos_p.ne', one_mul]
        linarith
      have hcol := (nlCollapseAboveThreshold hγ' hη0 hstab' hbasinH K_col).2
      have htrue := hall (H + K_col)
      rw [splitFlag, decide_eq_true_eq, regimeSwitchTrajShift] at htrue
      linarith
    exact ⟨splitFlag ε (nlTraj γ η w₀), splitFlag ε (regimeSwitchTraj γ γ' η H w₀),
      Or.inl rfl, Or.inr ⟨H, rfl⟩, streamPrefixEqOfAgree hagree, hgood, hbad⟩
  have hnev := neverCertified hSplit T
  exact ⟨hSplit T, hnev.1, hnev.2⟩

/-- **Evaluative independence boundary (`独 ⊭`):**
a descriptive symmetry-splitting dynamical law (witnessed by our concrete nonlinear 2-unit
symmetry-breaking trajectory) is independent of any evaluative stance `v : Eval`
(`Boundaries.ParamIndep`). Whenever a normative target `Target : Eval → Prop` admits a rival
valuation `v₀` with `¬ Target v₀`, the dynamics cannot entail `Target`, and no `Eval`-independent
dynamical law can act as a sound-and-complete certificate for `Target`. -/
theorem symmetryDynamicsDoesNotEntailNorm {Eval : Type*} {Target : Eval → Prop}
    (v v₀ : Eval) (hYes : Target v) (hNo : ¬ Target v₀) :
    let DynState := ℕ → (Fin 2 → ℝ)
    let BreakingLaw : DynState → Eval → Prop := fun w _ =>
      ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
        (1 : ℝ) ≤ |w t 0 - w t 1| ∧
        Closed (fun x y => unitSpread (w t) x = unitSpread (w t) y) NonzeroInput
    ParamIndep BreakingLaw ∧
    (∃ w : DynState, BreakingLaw w v) ∧
    (¬ ∀ w v', BreakingLaw w v' → Target v') ∧
    (∀ w : DynState,
      ((∀ p : DynState × Eval, BreakingLaw p.1 p.2 → Target p.2) → ¬ BreakingLaw w v) ∧
      ((∀ p : DynState × Eval, Target p.2 → BreakingLaw p.1 p.2) → BreakingLaw w v₀) ∧
      ¬ ((∀ p : DynState × Eval, Target p.2 → BreakingLaw p.1 p.2) ∧
         (∀ p : DynState × Eval, BreakingLaw p.1 p.2 → Target p.2))) := by
  dsimp only
  let DynState := ℕ → (Fin 2 → ℝ)
  let BreakingLaw : DynState → Eval → Prop := fun w _ =>
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (1 : ℝ) ≤ |w t 0 - w t 1| ∧
      Closed (fun x y => unitSpread (w t) x = unitSpread (w t) y) NonzeroInput
  have hInd : ParamIndep BreakingLaw := paramIndepOfDynamics _
  have hWit : ∃ w : DynState, BreakingLaw w v :=
    ⟨nlTraj (1 / 2) (1 / 4) ![1 / 10, -(1 / 10)], nlConcreteWitness⟩
  obtain ⟨w_wit, hw_wit⟩ := hWit
  refine ⟨hInd, ⟨w_wit, hw_wit⟩, hInd.cannotEntail (v := v) hw_wit hNo,
    fun w => paramIndepRefutesClosedCert hInd hYes hNo⟩

end DualBoundaries

end

end Dao.Learning.Neural.SymmetrySplittingDynamics
