import DarkVariation
import TraceShape

/-! The rate Hessian consists exactly of a metric multiple
and one positive rank-one null term before the onset. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Dark
variable [FiniteDimensional ℝ V] (S : Sheet g)
  {e a b : V} (p : g.Basis3 e a b)

omit [FiniteDimensional ℝ V] in
theorem axis (x v : W) :
    S.Ω start x v S.l =
      -(S.b start x * S.α v) • S.l + S.c start x • S.P v := by
  rw [Sheet.Ω,S.turn_apply,S.R_apply,S.h_sym v S.l,S.h_l,S.ll,S.kl]
  simp

theorem transverse (i : x ∈ S.zone) (v : W) :
    (S.frame start).omega p x v (N S x) = slope (S.α x) • S.P v := by
  rw [N,map_add,map_smul,map_smul,S.match_omega start p i,S.match_omega start p i,
    axis,S.Ωk,S.L_apply,Sheet.c]
  rcases le_total (S.α x) 0 with a|a
  · rw [(off S i a).1,(off S i a).2.1]
    simp only [mul_zero,zero_mul,neg_zero,zero_smul,smul_zero,zero_add,smul_smul]
    rw [mul_right_comm,S.cancels i,one_mul]
  simp [(after S a).1,(after S a).2.1]

theorem hessian (full : S.Full) (i : x ∈ S.zone) (v : W) :
    (alternative S).hess p x v =
      slope (S.α x) • v + (S.β x * change (S.α x) * S.α v) • S.k := by
  rw [LocalFrame.Units.hess_apply,variation S p i,gradient S p i,transverse S p i,Sheet.speed]
  rcases le_total (S.α x) 0 with a|a
  · rw [(off S i a).1]
    have h : S.β v • S.k + S.α v • S.l + S.P v = v := full v
    linear_combination (norm := module) slope (S.α x) • h
  simp [(after S a).2.1,(after S a).2.2]

theorem shaped (full : S.Full) (i : x ∈ S.zone) :
    (alternative S).Shape p x S.k (S.β x * change (S.α x)) :=
  ⟨_,hessian S p full i⟩

end Dark
end
end Radar.Optics
