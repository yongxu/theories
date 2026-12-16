import SheetClass
import SheetPlane

/-! The active directions and the whole transverse screen agree
exactly when the measured directional rates are isotropic. An
unseen direction can stay parallel without altering the source. -/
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

omit [FiniteDimensional ℝ V] in
theorem round (p : S.Full) (x : W) : Round g S.k (S.L m x) (S.δ x) := by
  intro v h
  change S.α v = 0 at h
  have q := S.visible_read v v
  rw [p v,h,zero_mul,mul_zero,zero_add,zero_add] at q
  rw [S.L_read,h,q]
  ring

theorem round_full (i : x ∈ S.zone) {θ : ℝ} (p : Round g S.k (S.L m x) θ) : S.Full := by
  have val : θ = S.δ x := by
    have j := p S.a S.ka
    rw [S.L_read,S.ka,S.h_a,S.aa,show g.tensor S.a S.a = -1 from S.aa] at j
    linarith
  have sym (v w : W) : g.tensor (S.L m x v) w = g.tensor v (S.L m x w) := by
    rw [g.tensor_symm v,S.L_read,S.L_read,S.h_sym v w]
    ring
  have z : S.L m x S.k = 0 := by simp [S.L_apply,S.kk,S.pk]
  have j := transverse_trace S.kl sym S.axes.beam.1 z p
  rw [S.trace_L,val,mul_comm] at j
  have a := mul_right_cancel₀ (S.positive i).ne' j
  exact S.all_iff.mpr (by linarith)

theorem Solution.isotropic {S : Sheet g} {m : Potential} {q : (ℝ × V) → ℝ}
    {j Λ : ℝ} (p : S.Solution m q j Λ) (i : x ∈ S.zone) :
    OpenBeam (S.frame m) g S.α (fun _ => S.k) (S.arm q) x ↔ S.Full := by
  constructor
  · rintro ⟨Ω,L,M,θ,d,u⟩
    have e := d.metric.unique (S.levi m i)
    subst Ω
    have r : L = S.L m x := by
      apply LinearMap.ext
      intro v
      exact (d.direction.2 v).trans ((S.direction_cov m x).2 v).symm
    rw [r] at u
    exact S.round_full m i u
  intro f
  exact ⟨_,_,_,_,S.pulse m _ i (p.regular _ i) (p.free _ i),S.round m f x⟩

end Sheet
end
end Radar.Optics
