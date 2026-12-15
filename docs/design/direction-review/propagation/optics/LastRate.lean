import RestTrace

/-! In spatial dimension three any further transverse direction
orthogonal to the polarization accounts for the entire residual
trace. This gives the reverse implication as well. -/
namespace Radar.Metric
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
  {e a b u v : V} {P Q R : End V}

open LinearMap

variable [FiniteDimensional ℝ V]

theorem Triad.full (t : g.Triad e u v) (d : Module.finrank ℝ V = 3) :
    g.Basis3 e u v := by
  have onto : Function.Surjective (g.coords e u v) := fun ⟨i,j,k⟩ => ⟨_,t.onto i j k⟩
  have inj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod,d])).mpr onto
  refine t.complete (fun x y z w => inj ?_)
  simp [coords,y,z,w]

theorem Triad.last (t : g.Triad e u v) (d : Module.finrank ℝ V = 3) (U : End V) :
    trace ℝ V (U.comp (g.rest e u)) = g.dot v (U v) := by
  have q : U.comp (g.rest e u) = (g.dot v).smulRight (U v) := by
    ext x
    rw [comp_apply,rest_apply,smulRight_apply,← map_smul]
    exact congrArg U (by
      have h := (t.full d).covers x
      exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mpr (h.trans (by abel))))
  rw [q,trace_smulRight]

/-- A ratio on each further direction. No upper bound is needed. -/
def HalfBound (g : Metric V) (e u : V) (U : End V) :=
  ∀ v, g.dot e v = 0 → g.dot u v = 0 → g.dot v v = 1 →
    1 < 2*(g.dot v (U v)/g.dot u (U u))

theorem half_test (ee : g.dot e e = 1) (uu : g.dot u u = 1) (eu : g.dot e u = 0)
    (U : End V) (n : g.dot u (U u) ≠ 0)
    (balance : 2*g.dot u (U u) = trace ℝ V U - g.dot e (U e)) :
    g.HalfBound e u U ↔ Module.finrank ℝ V = 3 := by
  have sum : trace ℝ V (U.comp (g.rest e u)) = g.dot u (U u) := by
    rw [remove_two,← balance]
    ring
  constructor
  · intro h
    let B := (g.dot u (U u))⁻¹ • U
    have one : trace ℝ V (B.comp (g.rest e u)) = 1 := by
      change trace ℝ V ((g.dot u (U u))⁻¹ • (U.comp (g.rest e u))) = _
      rw [map_smul,sum,smul_eq_mul,inv_mul_cancel₀ n]
    apply size_test ee uu eu B one
    intro v ev uv nz
    have j := h (unit v) (g.unit_right ev) (g.unit_right uv) (g.dot_unit nz)
    have w : g.dot (unit v) (unit v) < 2*g.dot (unit v) (B (unit v)) := by
      rw [g.dot_unit nz,show B = (g.dot u (U u))⁻¹ • U from rfl,LinearMap.smul_apply,map_smul,smul_eq_mul,mul_comm (g.dot u (U u))⁻¹]
      simpa only [div_eq_mul_inv] using j
    have b := mul_lt_mul_of_pos_left w (pow_pos (norm_pos_iff.mpr nz) 2)
    conv => lhs; rw [← recover v]
    conv => rhs; rw [← recover v]
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    linarith
  · intro d v ev uv vv
    have t : g.Triad e u v := ⟨ee,uu,vv,eu,ev,uv⟩
    rw [← t.last d,sum,div_self n]
    norm_num

end
end Radar.Metric
