import FrameMaxwell

/-! Eliminate a possible isotropic stress without inserting
a trace coefficient. First exchange two slots of the actual
field derivative. No timelike direction or volume form is used. -/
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

def Alternates (g : Metric V) (P : W → (Op)) :=
  ∀ u v w, g.tensor (P v u) w = -g.tensor (P w u) v

theorem signed (i : z ∈ F.region) (c : ∀ y ∈ F.region, Skew g (H y))
    (r : Read F Ω g z H P) : Alternates g P := by
  intro u v w
  have d := F.D_congr i (f := fun y => g.tensor (H y v) w)
    (g := fun y => -g.tensor (H y w) v) (fun y h => (c y h).swap v w) u
  rw [r,r,d]
  simp only [LocalFrame.D,fderiv_fun_neg,ContinuousLinearMap.neg_apply]
  linarith only [(c z i).swap (Ω u v) w,(c z i).swap (Ω u w) v]

variable [FiniteDimensional ℝ V]

def adj (g : Metric V) (B : Op) : Op :=
  (identify g).symm.toLinearMap.comp ((Module.Dual.transpose B).comp (identify g).toLinearMap)

theorem adjoint (g : Metric V) (B : Op) (u v : W) :
    g.tensor (adj g B u) v = g.tensor u (B v) := by
  change identify g (adj g B u) v = _
  rw [adj,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
  rfl

theorem paired_trace (s : Skew g A) (B : Op) :
    trace ℝ (W) (A.comp (adj g B)) = -trace ℝ (W) (A.comp B) := by
  let i := identify g
  have h : i.conj (A.comp (adj g B)) = -Module.Dual.transpose (B.comp A) := by
    apply LinearMap.ext
    intro f
    obtain ⟨u,rfl⟩ := i.surjective f
    rw [LinearEquiv.conj_apply,comp_apply,comp_apply]
    change i ((A.comp (adj g B)) (i.symm (i u))) = _
    rw [i.symm_apply_apply]
    apply LinearMap.ext
    intro v
    change g.tensor (A (adj g B u)) v = -g.tensor u (B (A v))
    rw [s,adjoint]
  have w := trace_conj' (A.comp (adj g B)) i
  have t := (trace ℝ (Module.Dual ℝ (W))).map_neg (Module.Dual.transpose (B.comp A))
  rw [trace_transpose',trace_comp_comm' A B] at t
  rw [h,t] at w
  exact w.symm

def along (g : Metric V) (P : W → (Op)) (v : W) : Op := P v - adj g (P v)

theorem exchange (s : Alternates g P) (c : Closed g P) (u v : W) :
    along g P u v = P v u := by
  apply g.nondegenerate
  intro w
  rw [along,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,adjoint,g.tensor_symm v (P u w)]
  linarith only [c u v w,s v w u,s w u v]

theorem paired_double (s : Skew g A) (P : W → (Op)) (u : W) :
    trace ℝ (W) (A.comp (along g P u)) = 2*trace ℝ (W) (A.comp (P u)) := by
  rw [along,LinearMap.comp_sub,map_sub,paired_trace s]
  ring

end Source
end
end Radar.Optics
