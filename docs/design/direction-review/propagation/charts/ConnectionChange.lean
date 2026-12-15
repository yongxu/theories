import CompatibleReadings

/-! How far the two connections disagree. With only the cones
fixed, the entire discrepancy is given by the gradient of the
scale. No inverse function for the chart is needed. -/
namespace Radar.Overlap
noncomputable section
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  (C : Overlap F H) {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n)

def adapted (x : U) (u v : W) :=
  F.D u C.matrix x v + H.omega q (C.atPoint x) (C.matrix x u) (C.matrix x v)

def difference (x : U) (u v : W) :=
  C.adapted q x u v - C.matrix x (F.omega p x u v)

theorem symmetric (h : x ∈ F.region) (u v : W) :
    C.difference p q x u v = C.difference p q x v u := by
  have z : C.adapted q x u v - C.adapted q x v u =
      C.matrix x (F.omega p x u v) - C.matrix x (F.omega p x v u) := by
    rw [← map_sub,F.torsion,C.bracket h,← H.torsion q,adapted,adapted]
    abel
  rw [difference,difference]
  rw [sub_eq_iff_eq_add.mp z]
  abel

namespace SameCones
variable {C} (d : C.SameCones g)
include d

theorem measure (h : x ∈ F.region) (u v w : W) :
    g.tensor (C.difference p q x u v) (C.matrix x w) +
    g.tensor (C.difference p q x u w) (C.matrix x v) =
      F.D u (C.factor g) x * g.tensor v w := by
  have t := d.derivative p h u v w
  have m := H.metric q (C.atPoint x) (C.matrix x u) (C.matrix x v) (C.matrix x w)
  have a := congrArg (fun r => C.factor g x * r) (F.metric p x u v w)
  rw [g.tensor_symm (C.matrix x v)] at t m
  rw [g.tensor_symm v] at a
  simp only [difference,adapted,map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply,d.scale h]
  linarith only [t,m,a]

theorem formula (h : x ∈ F.region) (u v w : W) :
    2 * g.tensor (C.difference p q x u v) (C.matrix x w) =
      F.D u (C.factor g) x * g.tensor v w +
      F.D v (C.factor g) x * g.tensor u w -
      F.D w (C.factor g) x * g.tensor u v := by
  have a := d.measure p q h u v w
  have b := d.measure p q h v u w
  have c := d.measure p q h w u v
  rw [C.symmetric p q h v u] at b
  rw [C.symmetric p q h w u,C.symmetric p q h w v] at c
  linarith only [a,b,c]

theorem no_change (h : x ∈ F.region) (s : ∀ w, F.D w (C.factor g) x = 0) (u v : W) :
    C.difference p q x u v = 0 := by
  apply g.nondegenerate
  intro z
  obtain ⟨w,rfl⟩ := d.surjective p h z
  have a := d.formula p q h u v w
  rw [s,s,s] at a
  rw [map_zero,LinearMap.zero_apply]
  linarith

end SameCones

theorem Calibrated.transform {C : Overlap F H} (c : C.Calibrated g) (h : x ∈ F.region)
    (u v : W) : C.matrix x (F.omega p x u v) = F.D u C.matrix x v +
      H.omega q (C.atPoint x) (C.matrix x u) (C.matrix x v) :=
  (sub_eq_zero.mp (c.future.no_change p q h (c.stationary h) u v)).symm

end
end Radar.Overlap
