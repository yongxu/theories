import ConeUnits

/-! The second observer is specified by a positive tangent ray
and the unit condition in the second metric. No external conversion
factor is passed to the observer. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace Overlap.SameCones
variable {C : Overlap F H} (d : C.SameCones g)

theorem only_unit (i : x ∈ F.region) {v z : W} (u : g.tensor v v = 1)
    (w : g.tensor z z = 1) (line : ∃ c : ℝ, 0 < c ∧ z = c • C.matrix x v) :
    z = ((d.units p).normal C).matrix x v := by
  obtain ⟨c,a,rfl⟩ := line
  rw [LocalFrame.Units.matrix]
  have t := d.relation p i
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,d.scale i,u,mul_one] at w
  have s : c^2 = (d.units p).rate x ^ 2 := by
    apply mul_right_cancel₀ (d.positive i).ne'
    rw [t,sq,mul_assoc,w]
  rw [(sq_eq_sq₀ a.le ((d.units p).pos x).le).mp s]

end Overlap.SameCones
end
end Radar
