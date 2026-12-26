import Dao.Analysis.Geometry.SignalDimension
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module

/-!
# When a return experiment selects three directions

**Main theorem.** `dimension`: under the explicit `Steering` control premise, stability `ε`, and contrast gap `8 * (T.accept T.reset + ε) < 3 * T.accept T.keep`, the local direction space must have dimension `D = 3`.

A device acts linearly on a local direction. The receiver may have kept a reference.
We compare the receiver's acceptance of a uniform mixture of operations that erases
every direction with acceptance of a fresh replacement. Stability of that comparison
and sufficient contrast select dimension three under explicit control assumptions.
Sufficient contrast means `8 * (reset acceptance + ε) < 3 * pass acceptance`. The control needed
(`Steering`) depends on whether the dimension is even, odd or one. Both are premises.

Adapted from Ren and AI collaborators, propagation/carriers, ReturnTest, DirectionDeck,
ProperControls and QuarterRate. The conclusion concerns the directions acted on.
The signal capacity consequence uses that *same* space in the flat propagation law.
-/

noncomputable section
namespace Dao.Analysis.Geometry.ReturnDimension

open Module
open scoped RealInnerProductSpace

/-- The program determines both the local action and a joint acceptance probability.
Programs with equal local action need not have equal joint acceptance. -/
structure Test (V P : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  port : P → V →ₗ[ℝ] V
  accept : P → ℝ
  probability : ∀ a, 0 ≤ accept a ∧ accept a ≤ 1
  keep : P
  reset : P
  through : port keep = LinearMap.id
  empty : port reset = 0

namespace Test
variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : Test V P) {ε : ℝ}

/-- Mix k unmodified passes and n other programs, with repetitions allowed.
Only mixtures indistinguishable from reset at the port are constrained. -/
def Stable (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ (n k : ℕ) (a : Fin n → P),
    (k : ℝ) • T.port T.keep + ∑ i, T.port (a i) = ((k : ℝ) + n) • T.port T.reset →
    |(k : ℝ) * T.accept T.keep + ∑ i, T.accept (a i) - ((k : ℝ) + n) * T.accept T.reset|
      ≤ ((k : ℝ) + n) * ε

/-- Every pass contributes its full acceptance probability even in a mixture.
The other terms have nonnegative probability. -/
theorem passBound (stable : T.Stable ε)
    (gap : 8 * (T.accept T.reset + ε) < 3 * T.accept T.keep)
    {n k : ℕ} (a : Fin n → P) (hk : 0 < k)
    (erase : ∀ x, (k : ℝ) • x + ∑ i, T.port (a i) x = 0) :
    5 * k < 3 * n := by
  have eq : (k : ℝ) • T.port T.keep + ∑ i, T.port (a i) = ((k : ℝ) + n) • T.port T.reset := by
    ext x
    rw [T.through, T.empty, smul_zero, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.sum_apply, LinearMap.zero_apply, erase]
  have upper := (abs_le.mp (stable.2 n k a eq)).2
  have lower : 0 ≤ ∑ i, T.accept (a i) := Finset.sum_nonneg fun _ _ => (T.probability _).1
  have pos := add_nonneg (T.probability T.reset).1 stable.1
  by_contra! h
  have le : 3 * (n : ℝ) ≤ 5 * k := by exact_mod_cast h
  linarith only [upper, lower, mul_le_mul_of_nonneg_right le pos,
    mul_lt_mul_of_pos_left gap (by exact_mod_cast hk : 0 < (k : ℝ))]

local notation "D" => finrank ℝ V

/-- Even dimensions allow total inversion. In dimension one we separately
require a swap of the ends. In odd dimensions we use rotations about axes
that reverse the orthogonal complement. -/
structure Steering : Prop where
  invert : Even D ∨ D = 1 → ∃ a, ∀ x, T.port a x = -x
  around : Odd D → ∀ u : V, ‖u‖ = 1 → ∃ a, ∀ x, T.port a x = (2 * ⟪u, x⟫) • u - x

/-- Access to every proper rotation (and a swap in dimension one) suffices. -/
theorem steeringOfRotations (control : ∀ F : V →ₗ[ℝ] V, (∀ x, ‖F x‖ = ‖x‖) →
    LinearMap.det F = 1 ∨ D = 1 → ∃ a, T.port a = F) : T.Steering := by
  constructor
  · intro e
    let F := (-1 : ℝ) • (LinearMap.id : V →ₗ[ℝ] V)
    have neg (x : V) : F x = -x := by simp [F]
    have d : LinearMap.det F = 1 ∨ D = 1 := e.imp_left fun h => by
      unfold F
      rw [LinearMap.det_smul, h.neg_one_pow, LinearMap.det_id, one_mul]
    obtain ⟨a, eq⟩ := control F (fun x => by rw [neg, norm_neg]) d
    exact ⟨a, fun x => by rw [eq, neg]⟩
  · rintro ⟨j, h⟩ u hu
    have ne : u ≠ 0 := by rintro rfl; simp at hu
    haveI : Fact (D = 2 * j + 1) := ⟨h⟩
    let R := (Submodule.span ℝ ({u} : Set V)).reflection
    have det : LinearMap.det R.toLinearMap = 1 := by
      rw [Submodule.det_reflection, Submodule.finrank_orthogonal_span_singleton (n := 2 * j) ne,
        (even_two_mul j).neg_one_pow]
    obtain ⟨a, eq⟩ := control R.toLinearMap R.norm_map (Or.inl det)
    refine ⟨a, fun x => ?_⟩
    rw [eq]
    change R x = _
    unfold R
    rw [Submodule.reflection_singleton_apply]
    change 2 • (⟪u, x⟫ / ‖u‖ ^ 2) • u - x = _
    rw [hu, one_pow, div_one, two_smul, two_mul, add_smul]

variable [FiniteDimensional ℝ V]

/-- Inversion and one pass cancel. In the remaining odd dimensions the sum
of all axis rotations is (2 − D) times the identity. -/
theorem dimension (control : T.Steering) (stable : T.Stable ε)
    (gap : 8 * (T.accept T.reset + ε) < 3 * T.accept T.keep) : D = 3 := by
  have exclude : ¬ (Even D ∨ D = 1) := by
    intro h
    obtain ⟨a, ha⟩ := control.invert h
    have bad := T.passBound stable gap (fun _ : Fin 1 => a) (k := 1) (by decide)
      (fun x => by simp [ha])
    omega
  have odd := Nat.not_even_iff_odd.mp (not_or.mp exclude).1
  have large : 2 < D := by
    obtain ⟨j, hj⟩ := odd
    have := (not_or.mp exclude).2
    omega
  let B := stdOrthonormalBasis ℝ V
  choose a ha using fun i => control.around odd (B i) (B.orthonormal.1 i)
  have erase (x : V) : ((D - 2 : ℕ) : ℝ) • x + ∑ i, T.port (a i) x = 0 := by
    have twice : ∑ i, (2 * ⟪B i, x⟫) • B i = (2 : ℝ) • x := by
      simp only [mul_smul, ← Finset.smul_sum, B.sum_repr']
    simp only [ha, Finset.sum_sub_distrib, twice, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub large.le, Nat.cast_ofNat]
    module
  have limit := T.passBound stable gap a (k := D - 2) (by omega) erase
  obtain ⟨j, hj⟩ := odd
  omega

/-- Coordinates are chosen, with no claim about a unique orientation. -/
def coordinates (control : T.Steering) (stable : T.Stable ε)
    (gap : 8 * (T.accept T.reset + ε) < 3 * T.accept T.keep) :
    V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ((stdOrthonormalBasis ℝ V).reindex (finCongr (T.dimension control stable gap))).repr

open SignalDimension in
theorem signalCapacity (control : T.Steering) (stable : T.Stable ε)
    (gap : 8 * (T.accept T.reset + ε) < 3 * T.accept T.keep) :
    Allows (Reaches (V := V)) 4 ∧ ¬ Allows (Reaches (V := V)) 5 :=
  four.mpr (T.dimension control stable gap)

end Test

/-! ## A three-dimensional witness -/

/-- Only the identity, replacement and turns about unit axes are needed here. -/
inductive Program (V : Type*) [NormedAddCommGroup V] where
  | pass
  | replace
  | turn (u : V) (unit : ‖u‖ = 1)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private def action : Program V → V →ₗ[ℝ] V
  | .pass => LinearMap.id
  | .replace => 0
  | .turn u _ => (2 : ℝ) • (innerₗ V u).smulRight u - LinearMap.id

/-- A candidate probability law on this specific set of operations.
It makes no assertion about physical implementation. -/
def quarter (dim : finrank ℝ V = 3) : Test V (Program V) where
  port := action
  accept a := (1 + LinearMap.trace ℝ V (action a)) / 4
  probability a := by
    cases a <;> norm_num [action, LinearMap.trace_id, dim, real_inner_self_eq_norm_sq, *]
  keep := .pass
  reset := .replace
  through := rfl
  empty := rfl

/-- Stability holds for every erasing lottery, including repeated turns. -/
theorem quarterStable (dim : finrank ℝ V = 3) : (quarter dim).Stable 0 := by
  refine ⟨le_rfl, fun n k a eq => ?_⟩
  have tr := congrArg (LinearMap.trace ℝ V) eq
  simp only [quarter, map_add, map_smul, map_sum, smul_eq_mul] at tr
  simp only [quarter, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_zero, abs_nonpos_iff]
  linarith only [tr]

/-- The test with exact probabilities and these controls is feasible precisely
in dimension three. For the witness, pass has probability one and reset one quarter. -/
theorem possible :
    (∃ T : Test V (Program V), T.Steering ∧ T.Stable 0 ∧
      8 * T.accept T.reset < 3 * T.accept T.keep) ↔ finrank ℝ V = 3 := by
  constructor
  · rintro ⟨T, control, stable, gap⟩
    exact T.dimension control stable (by simpa using gap)
  intro dim
  refine ⟨quarter dim, ?_, quarterStable dim, ?_⟩
  · constructor
    · rw [dim]
      intro h
      exact ((by decide : ¬ (Even 3 ∨ (3 : ℕ) = 1)) h).elim
    intro _ u hu
    refine ⟨.turn u hu, fun x => ?_⟩
    simp only [quarter, action, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.smulRight_apply, innerₗ_apply_apply, smul_smul, LinearMap.id_apply]
  · norm_num [quarter, action, LinearMap.trace_id, dim]

end Dao.Analysis.Geometry.ReturnDimension
