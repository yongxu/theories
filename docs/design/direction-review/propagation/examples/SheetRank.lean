import SheetRicci

/-! Count the directions that actually expand. Independently,
test whether anything is left out by the projection. -/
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

variable [FiniteDimensional ℝ V] (m : Potential)

theorem projection_trace (A : Op) (h : ∀ v, A (A v) = A v) :
    trace ℝ (W) A = (Module.finrank ℝ (LinearMap.range A) : ℝ) := by
  have q : A.rangeRestrict ∘ₗ (LinearMap.range A).subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨u,⟨v,rfl⟩⟩
    exact Subtype.ext (h v)
  have a := trace_comp_comm' A.rangeRestrict (LinearMap.range A).subtype
  rw [q,trace_id] at a
  exact a

theorem active_rank :
    S.active = (Module.finrank ℝ (LinearMap.range S.P) : ℝ) :=
  projection_trace _ S.proj

def visible := S.axis + S.P
def Full := ∀ v, S.visible v = v

omit [FiniteDimensional ℝ V] in
theorem visible_proj (v : W) : S.visible (S.visible v) = S.visible v := by
  simp [visible,S.axis_apply,map_add,map_smul,S.kk,S.kl,S.lk,S.ll,S.kP,S.lP,S.pk,S.pl,S.proj]

omit [FiniteDimensional ℝ V] in
theorem visible_read (v w : W) :
    g.tensor (S.visible v) w = S.α v*S.β w + S.β v*S.α w + S.H v w := by
  simp only [visible,LinearMap.add_apply,S.axis_apply,map_add,map_smul,
    LinearMap.smul_apply,smul_eq_mul,S.h_apply,α,β]
  ring

theorem count : trace ℝ (W) S.visible = 2 + S.active := by
  simp only [visible,axis,map_add,trace_smulRight,S.kl,S.lk,active]
  ring

theorem all_iff :
    S.Full ↔ (Module.finrank ℝ (W) : ℝ) = 2 + S.active := by
  constructor
  · intro h
    rw [← S.count,show S.visible = LinearMap.id from LinearMap.ext h,trace_id]
  intro h
  rw [← S.count,projection_trace _ S.visible_proj] at h
  have full : LinearMap.range S.visible = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by exact_mod_cast h.symm)
  intro v
  obtain ⟨u,rfl⟩ := LinearMap.range_eq_top.mp full v
  exact S.visible_proj u

theorem all_four (n : S.active = 2) : S.Full ↔ Module.finrank ℝ (W) = 4 := by
  rw [S.all_iff,n,show (2:ℝ)+2 = 4 by norm_num]
  exact_mod_cast Iff.rfl

end Sheet
end
end Radar.Optics
