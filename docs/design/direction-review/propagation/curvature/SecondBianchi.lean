import CurvatureDerivative

/-! The differential identity. The second derivative terms reduce
to the commutators of ordinary frame derivatives, the remaining
frame terms to Jacobi. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {P : Sort*} [Metric.Resolves g P] (p : P)
  {x : U}

theorem exterior_cycle (h : x ∈ F.region) (u v w z : W) :
    F.exterior p x u v w z + F.exterior p x v w u z + F.exterior p x w u v z = 0 := by
  have s := F.smooth_omega p h
  have c (i j : W) := F.commutator h s i j
  have q := F.jacobi h u v w
  calc
    _ = -(F.omega p x
        (F.changeBracket x u v w + F.changeBracket x v w u + F.changeBracket x w u v) z) := by
      unfold exterior
      rw [F.D_riem p h,F.D_riem p h,F.D_riem p h]
      unfold riem changeBracket
      rw [F.bracket_skew x (F.bracket x u v) w,F.bracket_skew x (F.bracket x v w) u,
        F.bracket_skew x (F.bracket x w u) v,← c u v,← c v w,← c w u]
      simp only [map_add,map_sub,map_neg,ContinuousLinearMap.add_apply,
        ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply]
      abel
    _ = 0 := by rw [q,map_zero,ContinuousLinearMap.zero_apply,neg_zero]

theorem second_bianchi (h : x ∈ F.region) (u v w z : W) :
    F.nabla p x u v w z + F.nabla p x v w u z + F.nabla p x w u v z = 0 := by
  rw [F.convert_nabla,F.convert_nabla,F.convert_nabla]
  refine Eq.trans ?_ (F.exterior_cycle p h u v w z)
  abel

end
end Radar.LocalFrame
