import ConnectionChange
import FieldLaw

/-! Can free fall replace a calibration at every point? Null
directions alone see no change of course. Two nonparallel
timelike directions at each point suffice. -/
namespace Radar.Overlap
noncomputable section
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  (C : Overlap F H) {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n)

/-- The change in acceleration is purely longitudinal. -/
def Course (x : U) (u : W) :=
  ∃ t : ℝ, C.difference p q x u u = t • C.matrix x u

def TwoCourses :=
  ∀ x ∈ F.region, ∃ u v : W, Future u ∧ Future v ∧
    0 < g.tensor u u ∧ 0 < g.tensor v v ∧ (¬∃ t : ℝ, v = t • u) ∧
    C.Course p q x u ∧ C.Course p q x v

namespace SameCones
variable {C} (d : C.SameCones g)
include d

theorem null_change (h : x ∈ F.region) (u : W) (null : g.tensor u u = 0) :
    C.difference p q x u u = (F.D u (C.factor g) x / C.factor g x) • C.matrix x u := by
  apply g.nondegenerate
  intro z
  obtain ⟨w,rfl⟩ := d.surjective p h z
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,d.scale h,← mul_assoc,
    div_mul_cancel₀ _ (d.positive h).ne']
  have s := d.formula p q h u u w
  rw [null,mul_zero] at s
  linarith

theorem gradient (h : x ∈ F.region) {u : W} (t : 0 < g.tensor u u)
    (a : C.Course p q x u) :
    ∃ r : ℝ, ∀ w, F.D w (C.factor g) x = r * g.tensor u w := by
  obtain ⟨j₁,j⟩ := a
  refine ⟨(2*F.D u (C.factor g) x - 2*j₁*C.factor g x) / g.tensor u u,fun w => ?_⟩
  have s := d.formula p q h u u w
  rw [j,map_smul,LinearMap.smul_apply,smul_eq_mul,d.scale h] at s
  rw [div_mul_eq_mul_div,eq_div_iff t.ne']
  linarith only [s]

theorem stationary (h : x ∈ F.region) {u v : W}
    (t : 0 < g.tensor u u) (s : 0 < g.tensor v v) (diff : ¬∃ r : ℝ, v = r • u)
    (a : C.Course p q x u) (b : C.Course p q x v) (w : W) :
    F.D w (C.factor g) x = 0 := by
  obtain ⟨c,dc⟩ := d.gradient p q h t a
  obtain ⟨j,dj⟩ := d.gradient p q h s b
  by_cases z : j = 0
  · rw [dj,z,zero_mul]
  exfalso
  apply diff
  refine ⟨c/j,g.nondegenerate ?_⟩
  intro i
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul,div_mul_eq_mul_div,← dc,eq_div_iff z,dj,mul_comm]

theorem fixed (two : C.TwoCourses p q) : ∃ c, ∀ y ∈ F.region, C.factor g y = c := by
  refine (F.patch p).constant_from_gradient
    (fun y h => (C.smooth_factor p h).differentiableAt (by simp)) ?_
  intro y h w
  obtain ⟨u,v,_,_,t,s,j,a,b⟩ := two y h
  exact d.stationary p q h t s j a b w

theorem calibrate (two : C.TwoCourses p q) (h : x ∈ F.region) (tick : C.factor g x = 1) :
    C.Calibrated g := by
  obtain ⟨c,r⟩ := d.fixed p q two
  exact ⟨d,fun y hy => (r y hy).trans ((r x h).symm.trans tick)⟩

end SameCones
end
end Radar.Overlap
