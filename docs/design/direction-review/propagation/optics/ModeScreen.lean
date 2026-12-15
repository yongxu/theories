import Waves
import DirectionReadings

/-! The actual modes for a normalized plane front realise precisely
the transverse screen. Slipping along the ray is invisible for
exactly the same pairs of offsets as in the causality test. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

open Metric
variable {e u : V}

theorem paired (g : Metric V) (e : V) : g.tensor (1,e) (1,0) = 1 := by
  simp [tensor_apply]

theorem same_screen : polar g (1,e) a = polar g (1,e) b ↔ screen e a = screen e b :=
  (same_polar (paired g e)).trans screen_iff.symm

theorem recover_side (g : Metric V) (e : V) (a : W) :
    polar g (1,e) a (1,0) = (0,screen e a) := by
  apply Prod.ext <;> simp [polar_apply,screen_apply,tensor_apply]

theorem recover_mode (g : Metric V) (e u : V) :
    polar g (1,e) (0,u) (1,0) = (0,u) := by
  simp [recover_side,screen_apply]

variable [FiniteDimensional ℝ V]

theorem Mode.detect (t : Mode g (1,e) A) (n : A ≠ 0) : A (1,0) ≠ 0 := by
  intro v
  apply n
  rw [t.form (paired g e),v]
  ext x <;> simp [polar_apply]

theorem Mode.to_screen (t : Mode g (1,e) A) (n : A ≠ 0) :
    g.dot e e = 1 ∧ ∃ u : V, u ≠ 0 ∧ side e u ∧ A = polar g (1,e) (0,u) := by
  have m := t.null n
  rw [tensor_apply,one_mul,sub_eq_zero] at m
  change 1 = g.dot e e at m
  have h := t.form (paired g e)
  have z : A (1,0) = (0,Metric.screen e (A (1,0))) :=
    (LinearMap.congr_fun h _).trans (recover_side _ _ _)
  refine ⟨m.symm,Metric.screen e (A (1,0)),fun w => t.detect n (by rw [z,w]; rfl),?_,?_⟩
  · apply (beside_iff m.symm).mpr
    rw [← z,← neg_eq_zero,← t.1,(transverse t.1).mp t.2.2]
    simp
  · exact h.trans (congrArg (polar g (1,e)) z)

theorem screen_beam (ee : g.dot e e = 1) (p : side e u) :
    FreeAt g (fun _ => 1) (beam g (1,e) (polar g (1,e) (0,u))) 0 := by
  apply beam_iff.mpr
  exact polar_mode (by simp [tensor_apply,ee]) ((g.tensor_symm _ _).trans ((beside_iff ee).mp p))

end
end Radar.Maxwell
