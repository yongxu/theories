import TwoArms

/-! Every symmetric second-order coefficient is realized by a
smooth, positive change of scale on flat spacetime. It agrees with
the flat ruler in value and first derivative at the origin. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Control
variable {n a b z : ℝ × V}

variable [FiniteDimensional ℝ V] (g : Metric V) (D : (ℝ × V) →ₗ[ℝ] (ℝ × V))

def rate (x : W) := Real.exp ((1/2:ℝ)*g.tensor (D x) x)

theorem rate_smooth : ContDiff ℝ ∞ (rate g D) := by
  let H : (W) →ₗ[ℝ] (W) →L[ℝ] ℝ := {
    toFun := fun y => (g.tensor y).toContinuousLinearMap
    map_add' := fun i j => ContinuousLinearMap.ext fun k => LinearMap.congr_fun (map_add g.tensor i j) k
    map_smul' := fun t i => ContinuousLinearMap.ext fun k => LinearMap.congr_fun (map_smul g.tensor t i) k }
  have d : ContDiff ℝ ∞ (fun x => g.tensor (D x) x) :=
    (H.toContinuousLinearMap.contDiff.comp D.toContinuousLinearMap.contDiff).clm_apply contDiff_id
  exact (contDiff_const.mul d).exp

def model : Ruler (ℝ × V) where
  region := univ
  opened := isOpen_univ
  connected := isPreconnected_univ
  rate := rate g D
  positive _ _ := Real.exp_pos _
  smooth _ _ := (rate_smooth g D).contDiffAt

def normal (x : W) := rate g D x • D x

omit [FiniteDimensional ℝ V] in
theorem at_zero : rate g D 0 = 1 ∧ normal g D 0 = 0 := by simp [rate,normal]

theorem normal_rate (v : W) : (model g D).frame.D v (normal g D) 0 = D v := by
  have h := ((rate_smooth g D).differentiable (by simp) 0).hasFDerivAt.smul
    (D.toContinuousLinearMap.hasFDerivAt (x := 0))
  change (model g D).frame.D v (rate g D • ⇑D.toContinuousLinearMap) 0 = _
  rw [LocalFrame.D,h.fderiv,Ruler.vec (model g D) (mem_univ 0)]
  simp [model,(at_zero g D).1]

variable {g D}

def Symmetric (g : Metric V) (D : (ℝ × V) →ₗ[ℝ] (ℝ × V)) :=
  ∀ u v, g.tensor (D u) v = g.tensor u (D v)

theorem normal_gradient (h : Symmetric g D) :
    (model g D).Gradient g (normal g D) := by
  constructor
  · intro y _
    exact ((rate_smooth g D).smul D.toContinuousLinearMap.contDiff).contDiffAt
  intro x _ u
  have k := D.toContinuousLinearMap.hasFDerivAt (x := x)
  have l := hasFDerivAt_id (𝕜 := ℝ) (x := x)
  have e := ((pair_deriv g k.differentiableAt l.differentiableAt).const_mul (1/2:ℝ)).exp
  change fderiv ℝ (fun y => Real.exp ((1/2:ℝ)*g.tensor (D.toContinuousLinearMap y) (id y))) x u = _
  rw [e.fderiv,k.fderiv,l.fderiv]
  simp only [normal,rate,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply,coe_toContinuousLinearMap',ContinuousLinearMap.id_apply,_root_.id_eq,
    map_smul,LinearMap.smul_apply,smul_eq_mul,← h x u]
  ring

end Control
end
end Radar.Optics
