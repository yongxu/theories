import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! A change of readings need only respect concatenation and send
attainable intervals to attainable intervals. Even continuity in the
interval follows. No inverse, rotation group or quadratic form is used. -/
namespace Radar
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def Future (z : ℝ × V) := ‖z.2‖ ≤ z.1

theorem Future.mix {α β : ℝ} (ha : 0 ≤ α) (hb : 0 ≤ β) {x y : ℝ × V} (i : Future x) (j : Future y) :
    Future (α • x + β • y) := by
  change ‖α • x.2 + β • y.2‖ ≤ α*x.1+β*y.1
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left i ha) (mul_le_mul_of_nonneg_left j hb)

theorem Future.stretch {α : ℝ} (ha : 0 ≤ α) {x : ℝ × V} (i : Future x) :
    Future (α • x) := by
  simpa using (Future.mix ha (show (0:ℝ) ≤ 0 from le_rfl) i i)

structure Chart (V : Type*) [NormedAddCommGroup V] where
  act : (ℝ × V) →+ (ℝ × V)
  moves : ∀ z, Future z → Future (act z)

namespace Chart
variable (F : Chart V)

theorem bounded (z : ℝ × V) (small : ‖z‖ ≤ 1) : ‖F.act z‖ ≤ (F.act (2,0)).1 := by
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le] at small
  have a := F.moves ((2,0) + z) (by
    simp only [Future,Prod.snd_add,Prod.fst_add,zero_add]
    linarith [small.1.1,small.2])
  have b := F.moves ((2,0) - z) (by
    simp only [Future,Prod.snd_sub,Prod.fst_sub,zero_sub,norm_neg]
    linarith [small.1.2,small.2])
  simp only [Future,map_add,map_sub,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub] at a b
  rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_le]
  constructor
  · constructor <;> linarith [norm_nonneg ((F.act (2,0)).2 + (F.act z).2),
      norm_nonneg ((F.act (2,0)).2 - (F.act z).2)]
  · have h := norm_sub_le ((F.act (2,0)).2 + (F.act z).2) ((F.act (2,0)).2 - (F.act z).2)
    have eq (x y : V) : x+y-(x-y) = y+y := by abel
    rw [eq,← two_smul ℝ,norm_smul,Real.norm_eq_abs,abs_of_pos
      (by norm_num : (0:ℝ) < 2)] at h
    linarith

theorem continuous : Continuous F.act := by
  apply continuous_of_continuousAt_zero
  rw [Metric.continuousAt_iff]
  intro ε pos
  let C := (F.act (2,0)).1
  obtain ⟨n,h⟩ := exists_nat_gt (max (C/ε) 0)
  obtain ⟨le,p⟩ := max_lt_iff.mp h
  refine ⟨1/n,div_pos one_pos p,?_⟩
  intro x hx
  rw [dist_zero_right] at hx
  rw [map_zero,dist_zero_right]
  have mul (z : ℝ × V) : ‖n • z‖ = n * ‖z‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,abs_of_nonneg p.le]
  have b := F.bounded (n • x) (by rw [mul]; exact ((lt_div_iff₀' p).mp hx).le)
  rw [map_nsmul,mul] at b
  exact lt_of_mul_lt_mul_left (b.trans_lt ((div_lt_iff₀ pos).mp le)) p.le

theorem linear (r : ℝ) (z : ℝ × V) : F.act (r • z) = r • F.act z :=
  map_real_smul _ F.continuous r z

end Chart

/-- A two-sided differentiable variation through the identity.
The derivative is initially just a function of the interval. -/
structure Motion (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  atTime : ℝ → Chart V
  start : ∀ z, (atTime 0).act z = z
  slope : ℝ × V → ℝ × V
  smooth : ∀ z, HasDerivAt (fun s => (atTime s).act z) (slope z) 0

namespace Motion
variable (m : Motion V)

def tangent : (ℝ × V) →ₗ[ℝ] (ℝ × V) where
  toFun := m.slope
  map_add' z w := by
    have h := m.smooth (z+w)
    simp only [map_add] at h
    exact h.unique ((m.smooth z).add (m.smooth w))
  map_smul' t z := by
    have h := m.smooth (t • z)
    simp only [Chart.linear] at h
    exact h.unique ((m.smooth z).const_smul t)

def drift := (m.tangent (1,0)).2
def shear := (LinearMap.fst ℝ ℝ V).comp (m.tangent.comp (LinearMap.inr ℝ ℝ V))

end Motion

/-- All first-order drifts together span the measured space. -/
def Mobile (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  Submodule.span ℝ (Set.range (Motion.drift (V := V))) = ⊤

end
end Radar
