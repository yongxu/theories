import Conformal

/-! Calibrating a single unit tick at each event eliminates the
remaining scalar factor. -/
namespace Radar.Overlap
noncomputable section
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  (C : Overlap F H) {g : Metric V} {x : U} {e a b l m n : V}
  (p : g.Basis3 e a b) (q : g.Basis3 l m n)

structure Calibrated (g : Metric V) : Prop where
  future : C.SameCones g
  tick : ∀ x ∈ F.region, C.factor g x = 1

namespace Calibrated
variable {C} (c : C.Calibrated g)
include c

theorem iso (h : x ∈ F.region) (u v : W) :
    g.tensor (C.matrix x u) (C.matrix x v) = g.tensor u v := by
  rw [c.future.scale h,c.tick _ h,one_mul]

theorem injective (h : x ∈ F.region) : Function.Injective (C.matrix x) :=
  c.future.injective h

include p in
theorem surjective (h : x ∈ F.region) : Function.Surjective (C.matrix x) :=
  c.future.surjective p h

theorem stationary (h : x ∈ F.region) (v : W) : F.D v (C.factor g) x = 0 := by
  rw [F.D_congr h (g := fun _ => 1) c.tick]
  simp [LocalFrame.D]

end Calibrated
end
end Radar.Overlap
