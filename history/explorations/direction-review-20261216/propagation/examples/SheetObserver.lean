import SheetDrift
import SheetBalance

/-! Normalize the expansion in the receiver's frame and remove
radial motion from the measured curvature drift. The velocity may
also have transverse components. -/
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

variable {b : ℝ × V} (d : S.Second b)

def opening (x v : W) :=
  -g.tensor (S.Ω m x S.a S.k) S.a / S.α v

def tilt (v : W) := 2*S.α v*S.β v

omit [FiniteDimensional ℝ V] in
theorem opening_eq (x v : W) : S.opening m x v = S.δ x / S.α v := by
  have a : g.tensor S.a S.a = -1 := S.aa
  simp [opening,S.Ωk,S.L_apply,S.ka,S.pa,a]

omit [FiniteDimensional ℝ V] in
theorem opening_pos (i : x ∈ S.zone) (p : 0 < S.α v) : 0 < S.opening m x v := by
  rw [S.opening_eq]
  exact div_pos (S.positive i) p

theorem motion (i : x ∈ S.zone) (p : 0 < S.α v) :
    S.tilt v*S.opening m x v^2-S.sectionValue m d x = 2*S.opening m x v*S.R m x v := by
  rw [tilt,S.opening_eq,S.actual m d i,S.R_apply,c]
  field_simp
  ring

def response (x v : W) :=
  let θ := S.opening m x v
  let c := S.sectionValue m d x
  (θ*(S.frame m).D v (S.sectionValue m d) x +
    (c-S.mixedValue m d x)*(S.tilt v*θ^2-c))/(2*θ^2)

theorem corrected (i : x ∈ S.zone) (p : 0 < S.α v) :
    S.response m d x v = S.J m x*S.α v^2 := by
  dsimp only [response]
  rw [S.drift m d i,S.motion m d i p,S.opening_eq]
  have a := S.positive i
  field_simp
  ring

theorem observed (q : W → ℝ) (x v : W) :
    S.matter q x v v = q x^2*S.α v^2 := by
  rw [S.matter_eq,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,flux_apply,α,sq (g.tensor S.k v)]

theorem source_test (i : x ∈ S.zone) (p : 0 < S.α v) (q : W → ℝ) (j : ℝ) :
    S.response m d x v = j*S.matter q x v v ↔ S.J m x = j*q x^2 := by
  rw [S.corrected m d i p,S.observed,← mul_assoc j]
  exact ⟨mul_right_cancel₀ (pow_ne_zero 2 p.ne'),fun e => by rw [e]⟩

end Sheet
end
end Radar.Optics
