import OperationalSpace.Base
import OperationalSpace.Classicality
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Core Kernel II — Classical Simplex Base-Norm Space (`OperationalSpace.SimplexBase`)

Extracted from `Models/ClassicalL2.lean` so `OperationalSpace` remains purely in `Layer 0c`
with zero upward imports into `ObservationalChannels` or `Becoming.HandoffOptionEntry`:
- `real_eq_pos_sub_neg`, `abs_eq_pos_add_neg`: positive/negative part decomposition on `ℝ`.
- `classicalUnit`, `classicalBaseNormSpace`, `classical_baseSeminorm_eq_l1`, `classical_isSeparated`.
- `classicalDiracVec`, `classicalDiracState`, `vec_eq_sum_dirac`, `linearMap_classical_eq_sum`,
  `classicalWeightForm`, `l2_all_effects_joint_compatible`.
-/

namespace OperationalSpace.SimplexBase

open scoped BigOperators
open OperationalSpace

/-- Elementary positive/negative part decomposition `x = max x 0 - max (-x) 0`. -/
theorem real_eq_pos_sub_neg (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- Elementary absolute-value identity `|x| = max x 0 + max (-x) 0`. -/
theorem abs_eq_pos_add_neg (x : ℝ) : |x| = max x 0 + max (-x) 0 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), add_zero]
  · rw [abs_of_nonpos hx, max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_add]

/-- Summation trace functional `f ↦ ∑ u, f u` on finite real functions `U → ℝ`. -/
def classicalUnit (U : Type*) [Fintype U] : (U → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ u : U, f u
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

theorem classicalUnit_apply {U : Type*} [Fintype U] (f : U → ℝ) :
    classicalUnit U f = ∑ u : U, f u :=
  rfl

/-- Classical finite-dimensional base-norm space `(U → ℝ)` with nonnegative cone `∀ u, 0 ≤ f u`
and summation trace functional `∑ u, f u`. -/
def classicalBaseNormSpace (U : Type*) [Fintype U] : BaseNormSpace (U → ℝ) where
  cone f := ∀ u : U, 0 ≤ f u
  cone_zero _ := le_rfl
  cone_add hf hg u := add_nonneg (hf u) (hg u)
  cone_smul hc hf u := mul_nonneg hc (hf u)
  generating f :=
    ⟨fun u => max (f u) 0, fun u => max (-f u) 0,
     fun _ => le_max_right _ _, fun _ => le_max_right _ _,
     funext fun u => real_eq_pos_sub_neg (f u)⟩
  trace := classicalUnit U
  trace_nonneg hf := Finset.sum_nonneg fun u _ => hf u

/-- **Exact `ℓ¹` Characterization (`classical_baseSeminorm_eq_l1`):**
On `classicalBaseNormSpace U`, the intrinsic split base seminorm equals `∑ u, |f u|`. -/
theorem classical_baseSeminorm_eq_l1 {U : Type*} [Fintype U] (f : U → ℝ) :
    (classicalBaseNormSpace U).baseSeminorm f = ∑ u : U, |f u| := by
  apply le_antisymm
  · let p : U → ℝ := fun u => max (f u) 0
    let q : U → ℝ := fun u => max (-f u) 0
    have hp : (classicalBaseNormSpace U).cone p := fun _ => le_max_right _ _
    have hq : (classicalBaseNormSpace U).cone q := fun _ => le_max_right _ _
    have hEq : f = p - q := funext fun u => real_eq_pos_sub_neg (f u)
    have hle := (classicalBaseNormSpace U).baseSeminorm_le_of_split hp hq hEq
    have hsum : (classicalBaseNormSpace U).trace p + (classicalBaseNormSpace U).trace q =
        ∑ u : U, |f u| := by
      change (∑ u : U, max (f u) 0) + (∑ u : U, max (-f u) 0) = ∑ u : U, |f u|
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ => (abs_eq_pos_add_neg (f u)).symm
    rwa [hsum] at hle
  · refine (classicalBaseNormSpace U).le_baseSeminorm fun p q hp hq hEq => ?_
    change ∑ u : U, |f u| ≤ (∑ u : U, p u) + (∑ u : U, q u)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have hu : f u = p u - q u := congrFun hEq u
    rw [hu]
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (hp u), abs_of_nonneg (hq u)])

/-- `classicalBaseNormSpace U` is separated: `baseSeminorm f = 0 → f = 0`. -/
theorem classical_isSeparated (U : Type*) [Fintype U] :
    (classicalBaseNormSpace U).IsSeparated := by
  intro f hf
  rw [classical_baseSeminorm_eq_l1] at hf
  have hall : ∀ u ∈ (Finset.univ : Finset U), |f u| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u _ => abs_nonneg (f u)).mp hf
  funext u
  exact abs_eq_zero.mp (hall u (Finset.mem_univ u))

/-- Point-mass indicator vector `u' ↦ if u' = u then 1 else 0` on a finite carrier `U`. -/
def classicalDiracVec {U : Type*} [DecidableEq U] (u : U) : U → ℝ :=
  fun u' => if u' = u then 1 else 0

/-- Normalized Dirac point-mass state at `u : U` in `classicalBaseNormSpace U`. -/
def classicalDiracState {U : Type*} [Fintype U] [DecidableEq U] (u : U) :
    State (classicalBaseNormSpace U) where
  val := classicalDiracVec u
  pos u' := by
    dsimp only [classicalDiracVec]
    split_ifs <;> norm_num
  unit_one := by
    change ∑ u' : U, (if u' = u then (1 : ℝ) else 0) = 1
    simp

/-- Expansion of any function `f : U → ℝ` in the classical Dirac basis. -/
theorem vec_eq_sum_dirac {U : Type*} [Fintype U] [DecidableEq U] (f : U → ℝ) :
    f = ∑ u : U, f u • classicalDiracVec u := by
  funext u₀
  rw [Finset.sum_apply]
  change f u₀ = ∑ u : U, f u * (if u₀ = u then (1 : ℝ) else 0)
  rw [Finset.sum_eq_single u₀]
  · simp
  · intro u _ hu
    simp [Ne.symm hu]
  · intro hmem
    exact absurd (Finset.mem_univ u₀) hmem

/-- Every linear functional `φ : (U → ℝ) →ₗ[ℝ] ℝ` evaluates as a weighted sum against its
values on Dirac basis vectors. -/
theorem linearMap_classical_eq_sum {U : Type*} [Fintype U] [DecidableEq U]
    (φ : (U → ℝ) →ₗ[ℝ] ℝ) (x : U → ℝ) :
    φ x = ∑ u : U, x u * φ (classicalDiracVec u) := by
  conv_lhs => rw [vec_eq_sum_dirac x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Weighted summation functional `x ↦ ∑ u, x u * w u`. -/
def classicalWeightForm {U : Type*} [Fintype U] (w : U → ℝ) : (U → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ u : U, x u * w u
  map_add' _ _ := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- **Tier +1 Property 1 (`l2_all_effects_joint_compatible`):**
Every pair of classical effects `e, f : Effect (classicalBaseNormSpace U)` admits a 4-outcome
positive joint refinement via pointwise multiplication of their `[0, 1]` response weights. -/
theorem l2_all_effects_joint_compatible {U : Type*} [Fintype U]
    (e f : Effect (classicalBaseNormSpace U)) :
    BinaryEffectCompatible (classicalBaseNormSpace U) e f := by
  classical
  let we : U → ℝ := fun u => e.form (classicalDiracVec u)
  let wf : U → ℝ := fun u => f.form (classicalDiracVec u)
  have hwe : ∀ u, 0 ≤ we u ∧ we u ≤ 1 := fun u => e.eval_bounds (classicalDiracState u)
  have hwf : ∀ u, 0 ≤ wf u ∧ wf u ≤ 1 := fun u => f.eval_bounds (classicalDiracState u)
  let g : Bool × Bool → ((U → ℝ) →ₗ[ℝ] ℝ) := fun ab =>
    cond ab.1
      (cond ab.2
        (classicalWeightForm fun u => we u * wf u)
        (classicalWeightForm fun u => we u * (1 - wf u)))
      (cond ab.2
        (classicalWeightForm fun u => (1 - we u) * wf u)
        (classicalWeightForm fun u => (1 - we u) * (1 - wf u)))
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · intro ab x hx
    rcases ab with ⟨a, b⟩
    cases a <;> cases b
    · exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (hx u) (mul_nonneg (sub_nonneg.mpr (hwe u).2) (sub_nonneg.mpr (hwf u).2))
    · exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (hx u) (mul_nonneg (sub_nonneg.mpr (hwe u).2) (hwf u).1)
    · exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (hx u) (mul_nonneg (hwe u).1 (sub_nonneg.mpr (hwf u).2))
    · exact Finset.sum_nonneg fun u _ =>
        mul_nonneg (hx u) (mul_nonneg (hwe u).1 (hwf u).1)
  · intro x
    change (∑ u : U, x u * (we u * wf u)) + (∑ u : U, x u * (we u * (1 - wf u))) = e.form x
    rw [← Finset.sum_add_distrib, linearMap_classical_eq_sum e.form x]
    exact Finset.sum_congr rfl fun u _ => by ring
  · intro x
    change (∑ u : U, x u * ((1 - we u) * wf u)) +
        (∑ u : U, x u * ((1 - we u) * (1 - wf u))) =
      (∑ u : U, x u) - e.form x
    rw [← Finset.sum_add_distrib, linearMap_classical_eq_sum e.form x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  · intro x
    change (∑ u : U, x u * (we u * wf u)) + (∑ u : U, x u * ((1 - we u) * wf u)) = f.form x
    rw [← Finset.sum_add_distrib, linearMap_classical_eq_sum f.form x]
    exact Finset.sum_congr rfl fun u _ => by ring
  · intro x
    change (∑ u : U, x u * (we u * (1 - wf u))) +
        (∑ u : U, x u * ((1 - we u) * (1 - wf u))) =
      (∑ u : U, x u) - f.form x
    rw [← Finset.sum_add_distrib, linearMap_classical_eq_sum f.form x, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring

/-- **Classical Finite-Outcome POVM Compatibility (`l2_all_povms_joint_compatible`):**
On any classical finite simplex `classicalBaseNormSpace U`, EVERY pair of finite-outcome POVMs
`M₁` (`κ₁`) and `M₂` (`κ₂`) is jointly compatible via pointwise multiplication of their Dirac
response weights. -/
theorem l2_all_povms_joint_compatible {U κ₁ κ₂ : Type*} [Fintype U] [Fintype κ₁] [Fintype κ₂]
    (M₁ : FinitePOVM (classicalBaseNormSpace U) κ₁)
    (M₂ : FinitePOVM (classicalBaseNormSpace U) κ₂) :
    JointPOVMCompatible (classicalBaseNormSpace U) M₁ M₂ := by
  classical
  let w₁ : κ₁ → U → ℝ := fun a u => (M₁.effect a).form (classicalDiracVec u)
  let w₂ : κ₂ → U → ℝ := fun b u => (M₂.effect b).form (classicalDiracVec u)
  have hw₁_nn : ∀ a u, 0 ≤ w₁ a u := fun a u => ((M₁.effect a).eval_bounds (classicalDiracState u)).1
  have hw₂_nn : ∀ b u, 0 ≤ w₂ b u := fun b u => ((M₂.effect b).eval_bounds (classicalDiracState u)).1
  have hw₁_sum : ∀ u, ∑ a : κ₁, w₁ a u = 1 := fun u => by
    have h := M₁.sum_eq_unit (classicalDiracVec u)
    have htr : (classicalBaseNormSpace U).trace (classicalDiracVec u) = 1 :=
      (classicalDiracState u).unit_one
    exact h.trans htr
  have hw₂_sum : ∀ u, ∑ b : κ₂, w₂ b u = 1 := fun u => by
    have h := M₂.sum_eq_unit (classicalDiracVec u)
    have htr : (classicalBaseNormSpace U).trace (classicalDiracVec u) = 1 :=
      (classicalDiracState u).unit_one
    exact h.trans htr
  refine ⟨fun ab => classicalWeightForm fun u => w₁ ab.1 u * w₂ ab.2 u, ?_, ?_, ?_⟩
  · intro ab x hx
    exact Finset.sum_nonneg fun u _ =>
      mul_nonneg (hx u) (mul_nonneg (hw₁_nn ab.1 u) (hw₂_nn ab.2 u))
  · intro a x
    change ∑ b : κ₂, ∑ u : U, x u * (w₁ a u * w₂ b u) = (M₁.effect a).form x
    rw [Finset.sum_comm, linearMap_classical_eq_sum (M₁.effect a).form x]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc ∑ b : κ₂, x u * (w₁ a u * w₂ b u)
        = (x u * w₁ a u) * ∑ b : κ₂, w₂ b u := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ => by ring
      _ = x u * w₁ a u := by rw [hw₂_sum u, mul_one]
  · intro b x
    change ∑ a : κ₁, ∑ u : U, x u * (w₁ a u * w₂ b u) = (M₂.effect b).form x
    rw [Finset.sum_comm, linearMap_classical_eq_sum (M₂.effect b).form x]
    refine Finset.sum_congr rfl fun u _ => ?_
    calc ∑ a : κ₁, x u * (w₁ a u * w₂ b u)
        = (x u * w₂ b u) * ∑ a : κ₁, w₁ a u := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = x u * w₂ b u := by rw [hw₁_sum u, mul_one]

end OperationalSpace.SimplexBase
