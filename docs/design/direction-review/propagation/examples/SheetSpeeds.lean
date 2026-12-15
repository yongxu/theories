import SheetRiders

/-! Each tidal reading uses a unit spacelike arm orthogonal
to that observer's four-velocity. Both boosts have gamma 5/4. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

def gauge (g : Metric V) (v a : W) :=
  g.tensor v v = 1 ∧ 0 < v.1 ∧ g.tensor a a = -1 ∧ g.tensor a v = 0

variable {S} {b : ℝ × V} (s : S.Rider v)
include s

theorem Rider.rates (d : S.Second b) :
    S.α (boost v (S.turn v)) = S.α v / 2 ∧
    S.α (boost v b) = 5/4*S.α v ∧ S.β (boost v b) = 5/4*S.β v ∧
    S.P (boost v b) = (3/4:ℝ) • b ∧ S.pol (boost v b) = 0 := by
  simp only [boost,map_add,map_smul,smul_eq_mul,s.direction.1,d.first,d.last,
    s.screen,d.onPlane,s.polar,d.pol]
  refine ⟨by ring,by ring,by ring,by simp,by ring⟩

theorem Rider.gauges (d : S.Second b) (one : S.k.1 = 1) :
    gauge g v S.a ∧ gauge g v (S.turn v) ∧
    gauge g (boost v (S.turn v)) S.a ∧ gauge g (boost v b) S.a ∧
    g.tensor v (boost v (S.turn v)) = 5/4 ∧ g.tensor v (boost v b) = 5/4 := by
  have a := S.positive_time one s.unit s.forward
  have q := s.side d
  obtain ⟨_,_,r,t⟩ := s.direction
  have n : g.tensor (boost v b) (boost v b) = 1 := by
    simp only [boost,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      smul_eq_mul,s.unit,d.unit,g.tensor_symm b v,q]
    norm_num
  have i : 0 < S.α (boost v b) := by rw [(s.rates d).2.1]; exact mul_pos (by norm_num) s.forward
  refine ⟨⟨s.unit,a,S.aa,s.polar⟩,⟨s.unit,a,r,t⟩,
    ⟨s.front.unit,S.positive_time one s.front.unit s.front.forward,S.aa,s.front.polar⟩,
    ⟨n,S.positive_time one n i,S.aa,(s.rates d).2.2.2.2⟩,?_,?_⟩ <;>
    simp only [boost,map_add,map_smul,smul_eq_mul,s.unit,g.tensor_symm v (S.turn v),t,q] <;>
    norm_num

end Sheet
end
end Radar.Optics
