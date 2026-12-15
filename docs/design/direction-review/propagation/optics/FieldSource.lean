import FieldChangeAtPoint

/-! The obstruction for a fixed covariant two-form is a single
contraction. Vanishing for a particular wave can either be a
dimension effect or a zero contraction with the change of ruler. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]

theorem extra_trace (h : Skew g A) (b v : W) :
    trace ℝ (W) (extra g b A v) =
      ((Module.finrank ℝ (W) : ℝ)-4) * g.tensor b (A v) := by
  simp only [extra,map_add,map_sub,map_smul,trace_smulRight,trace_id,
    smul_eq_mul,h.traceless,g.tensor_symm (A v) b,g.tensor_symm v (A b),h b v]
  ring

theorem source (h : Skew g A) (b : W) (s : ℝ) (P : (ℝ × V) → (Op)) (v : W) :
    trace ℝ (W) (revised g b s A P v) =
      (s^2)⁻¹ * (trace ℝ (W) (P v) +
        ((Module.finrank ℝ (W) : ℝ)-4) * g.tensor b (A v)) := by
  rw [revised,map_smul,map_add,extra_trace h,smul_eq_mul]

theorem no_source (h : Skew g A) (b : W) {s : ℝ} (n : 0 < s) (z : Silent P) :
    Silent (revised g b s A P) ↔ Module.finrank ℝ (W) = 4 ∨ A b = 0 := by
  constructor
  · intro t
    by_cases m : Module.finrank ℝ (W) = 4
    · exact .inl m
    right
    have k : (Module.finrank ℝ (W) : ℝ) - 4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast m)
    apply g.nondegenerate
    intro v
    have q := t v
    rw [source h,z v,zero_add,show g.tensor b (A v) = -g.tensor (A b) v by rw [h b v,neg_neg]] at q
    rw [map_zero,LinearMap.zero_apply]
    exact neg_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp q).resolve_left
      (inv_ne_zero (pow_ne_zero _ n.ne')))).resolve_left k)
  · intro d v
    rw [source h,z v]
    rcases d with m|m
    · simp [m]
    · rw [show g.tensor b (A v) = -g.tensor (A b) v by rw [h b v,neg_neg],m]
      simp

theorem FreeAt.change (flat : FreeAt g (fun _ => 1) F x) (d : Gradient g r x b) :
    FreeAt g r F x ↔ Module.finrank ℝ (W) = 4 ∨ F x b = 0 := by
  obtain ⟨_,w,P,p,c,z⟩ := flat
  have q := (flat_data.mp p).revise d
  rw [q.read d w,no_source w b d.1 z]
  exact and_iff_right (revised_closed b w _ c)

theorem FreeAt.test (flat : FreeAt g (fun _ => 1) F x) (d : Gradient g r x b)
    (live : F x b ≠ 0) : FreeAt g r F x ↔ Module.finrank ℝ V = 3 := by
  rw [flat.change d,or_iff_left live,Module.finrank_prod,Module.finrank_self]
  omega

end
end Radar.Maxwell
