import TraceEstimate

/-! After removing the ray and one unit polarization, the rest
may contain any finite number of directions. Its trace is the
sum left after those two measurements have been subtracted. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

open LinearMap

def rest (g : Metric V) (e u : V) : End V :=
  g.foot e - (g.dot u).smulRight u

theorem rest_apply (g : Metric V) (e u y : V) :
    g.rest e u y = y - g.dot e y • e - g.dot u y • u := rfl

theorem rest_sym (g : Metric V) (e u v w : V) : g.dot v (g.rest e u w) = g.dot (g.rest e u v) w := by
  simp only [rest_apply,map_sub,LinearMap.sub_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,g.sym v e,g.sym v u]
  ring

variable (ee : g.dot e e = 1) (uu : g.dot u u = 1) (eu : g.dot e u = 0)
include ee uu eu

theorem remaining (v : V) : g.dot e (g.rest e u v) = 0 ∧ g.dot u (g.rest e u v) = 0 := by
  simp [rest_apply,g.sym u e,ee,uu,eu]

theorem remaining_twice : (g.rest e u).comp (g.rest e u) = g.rest e u := by
  ext v
  obtain ⟨a,b⟩ := remaining ee uu eu v
  rw [LinearMap.comp_apply,rest_apply _ _ _ (g.rest e u v),a,b,zero_smul,zero_smul]
  simp

variable [FiniteDimensional ℝ V]

omit ee uu eu in
theorem remove_two (g : Metric V) (e u : V) (U : End V) :
    trace ℝ V (U.comp (g.rest e u)) =
      trace ℝ V U - g.dot e (U e) - g.dot u (U u) := by
  have eq : U.comp (g.rest e u) =
      U - (g.dot e).smulRight (U e) - (g.dot u).smulRight (U u) := by
    ext v
    simp only [comp_apply,rest_apply,map_sub,map_smul,LinearMap.sub_apply,smulRight_apply]
  rw [eq,map_sub,map_sub,trace_smulRight,trace_smulRight]

omit eu in
theorem rest_size :
    trace ℝ V (g.rest e u) = (Module.finrank ℝ V : ℝ) - 2 := by
  rw [rest,foot,map_sub,map_sub,trace_id,trace_smulRight,trace_smulRight,ee,uu]
  ring

theorem size_test (U : End V) (one : trace ℝ V (U.comp (g.rest e u)) = 1)
    (close : ∀ v, g.dot e v = 0 → g.dot u v = 0 → v ≠ 0 →
      g.dot v v < 2 * g.dot v (U v)) : Module.finrank ℝ V = 3 := by
  have q := count_others (remaining_twice ee uu eu) (g.rest_sym e u) one
    (fun y => close _ (remaining ee uu eu y).1 (remaining ee uu eu y).2)
  rw [rest_size ee uu] at q
  have s : 2 < Module.finrank ℝ V := by exact_mod_cast (show (2:ℝ) < Module.finrank ℝ V by linarith)
  have t : Module.finrank ℝ V < 4 := by exact_mod_cast (show (Module.finrank ℝ V : ℝ) < 4 by linarith)
  omega

end
end Radar.Metric
