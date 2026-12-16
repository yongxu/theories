import OneCoupling

/-! If both trace coefficients are changed at once,
adding a multiple of the trace of the residual preserves every
solution. Identify exactly when the residual can be recovered. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace TraceChoice
open Source
variable {A Y : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {κ α β Λ t : ℝ}

local notation "O" => ((1,0) : ℝ × V)
local notation "D" => (Module.finrank ℝ (ℝ × V) : ℝ)

def error (Y A : Op) (κ α β Λ : ℝ) : Op :=
  Y - κ • A.comp A +
    (Λ - α * trace ℝ (W) Y + κ*β * trace ℝ (W) (A.comp A)) • LinearMap.id

def adjust (t : ℝ) (B : Op) : Op := B + (t * trace ℝ (W) B) • LinearMap.id

def left (n t : ℝ) := 1/2 + t*(n/2-1)
def right (n t : ℝ) := 1/4 + t*(n/4-1)
def scale (n t : ℝ) := 1 + t*n

theorem normalized : LocalLaw g Y A κ Λ ↔ error Y A κ (1/2) (1/4) Λ = 0 := by
  constructor
  · intro h
    have e := h.operator
    calc
      _ = (Y - (trace ℝ (W) Y / 2) • LinearMap.id + Λ • LinearMap.id) -
          κ • (A.comp A - (trace ℝ (W) (A.comp A) / 4) • LinearMap.id) := by
        unfold error
        module
      _ = 0 := sub_eq_zero.mpr e
  intro h v w
  have e := congrArg (fun B : (Op) => g.tensor (B v) w) h
  simp only [error,stress,LinearMap.comp_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,LinearMap.zero_apply,map_add,map_sub,map_smul,smul_eq_mul,
    map_zero] at e ⊢
  linarith only [e]

theorem on_null (h : error Y A κ α β Λ = 0) (s : Skew g A) :
    RayBalance g Y A κ := by
  intro v
  have e := congrArg (fun B : (Op) => g.tensor (B (‖v‖,v)) (‖v‖,v)) h
  simp only [error,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.id_apply,LinearMap.zero_apply,LinearMap.comp_apply,map_add,map_sub,map_smul,
    map_zero,smul_eq_mul,g.null,s (A (‖v‖,v)),mul_zero,add_zero] at e
  exact sub_eq_zero.mp e

variable [FiniteDimensional ℝ V]

theorem transform (Y A : Op) (κ Λ t : ℝ) :
    error Y A κ (left D t) (right D t) (scale D t * Λ) =
      adjust t (error Y A κ (1/2) (1/4) Λ) := by
  simp only [adjust,error,left,right,scale,map_add,map_sub,map_smul,trace_id,smul_eq_mul]
  module

theorem reversible (h : scale D t ≠ 0) :
    error Y A κ (left D t) (right D t) (scale D t * Λ) = 0 ↔ LocalLaw g Y A κ Λ := by
  rw [transform,normalized]
  generalize error Y A κ (1/2) (1/4) Λ = B
  constructor
  · intro p
    have e := congrArg (trace ℝ (W)) p
    simp only [adjust,map_add,map_smul,trace_id,smul_eq_mul,map_zero] at e
    have b : scale D t * trace ℝ (W) B = 0 := by unfold scale; linarith only [e]
    simpa [adjust,(mul_eq_zero.mp b).resolve_left h] using p
  intro p
  simp [p,adjust]

end TraceChoice
end
end Radar.Optics
