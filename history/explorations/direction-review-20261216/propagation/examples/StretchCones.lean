import SheetResize

/-! The event map preserves both future cones and their
boundary, while every proper length receives the same multiplier. -/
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

variable {c l : ℝ} {Λ j : ℝ} {M : Mass} {f : ℝ → ℝ} {q : (ℝ × V) → ℝ}

namespace Matches
variable {S m} (k : S.Matches m q j Λ M f) (d : S.Full) (r : 0 < c)
include k d

theorem cones : (S.resize m M Λ r).SameCones g := by
  intro y i v
  obtain ⟨u,rfl⟩ := (S.frame m).move y |>.surjective v
  rw [LocalFrame.causal_iff,LocalFrame.causal_iff]
  change Future ((S.frame m).back y ((S.frame m).vec y u)) ↔
    Future ((S.resize m M Λ r).matrix y u)
  rw [LocalFrame.retract,k.tangent d r i]
  simp only [Future,Prod.smul_fst,Prod.smul_snd,norm_smul_of_nonneg r.le,smul_eq_mul,
    mul_le_mul_iff_right₀ r]

theorem factor (i : x ∈ S.zone) :
    (S.resize m M Λ r).factor g x = c^2 := by
  rw [Overlap.factor,k.tangent d r i]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,g.clock_unit,mul_one,sq]

end Matches
end Sheet
end
end Radar.Optics
