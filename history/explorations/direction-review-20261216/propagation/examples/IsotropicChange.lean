import FieldSquare

/-! Add an arbitrary isotropic term to a scaled tensor.
Its contribution to the divergence is the derivative of the
scalar, while its contribution to the trace counts all axes. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Source
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : LocalFrame U (ℝ × V)} {z : U}
  {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {A B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {H : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {P : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "COp" => (ℝ × V) →L[ℝ] (ℝ × V)

variable {f : U → ℝ} {κ : ℝ}

def mix (κ : ℝ) (H : U → (Op)) (f : U → ℝ) (z : U) : Op :=
  κ • H z + f z • LinearMap.id

def delta (F : LocalFrame U (ℝ × V)) (z : U) (f : U → ℝ) : (W) →ₗ[ℝ] ℝ :=
  (fderiv ℝ f z).toLinearMap.comp (F.move z).toContinuousLinearMap.toLinearMap

def mixed (F : LocalFrame U (ℝ × V)) (z : U) (κ : ℝ) (P : W → (Op)) (f : U → ℝ)
    (v : W) : Op := κ • P v + (delta F z f).smulRight v

omit [NormedAddCommGroup U] [NormedSpace ℝ U] in
theorem trace_mix (κ : ℝ) (H : U → (Op)) (f : U → ℝ) (z : U) :
    trace ℝ (W) (mix κ H f z) =
      κ * trace ℝ (W) (H z) + f z * Module.finrank ℝ (W) := by
  simp only [mix,map_add,map_smul,trace_id,smul_eq_mul]

theorem trace_mixed (F : LocalFrame U (ℝ × V)) (z : U) (κ : ℝ)
    (P : W → (Op)) (f : U → ℝ) (v : W) :
    trace ℝ (W) (mixed F z κ P f v) = κ * trace ℝ (W) (P v) + F.D v f z := by
  rw [mixed,map_add,map_smul,trace_smulRight]
  rfl

omit [FiniteDimensional ℝ V] in
theorem smooth_mix (κ : ℝ) (h : Columns H z) (d : DifferentiableAt ℝ f z) :
    Columns (mix κ H f) z := fun v =>
  ((h v).const_smul κ).add (d.smul_const v)

omit [FiniteDimensional ℝ V] in
theorem change_mix (l : Levi F g z Ω) (κ : ℝ) (h : Columns H z)
    (m : Change F Ω z H P) (d : DifferentiableAt ℝ f z) :
    Change F Ω z (mix κ H f) (mixed F z κ P f) := by
  intro u v
  have r : fderiv ℝ (fun y => κ • H y v + f y • v) z =
      κ • fderiv ℝ (fun y => H y v) z + (fderiv ℝ f z).smulRight v :=
    (((h v).hasFDerivAt.const_smul κ).add (d.hasFDerivAt.smul_const v)).fderiv
  change κ • P v u + F.D u f z • v =
    F.D u (fun y => κ • H y v + f y • v) z +
    rotation l u (κ • H z v + f z • v) - (κ • H z (Ω u v) + f z • Ω u v)
  rw [m,map_add,map_smul,map_smul]
  simp only [LocalFrame.D,r,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_sub,smul_add]
  change _ = _ + (κ • Ω u (H z v) + f z • Ω u v) - _
  abel

end Source
end
end Radar.Optics
