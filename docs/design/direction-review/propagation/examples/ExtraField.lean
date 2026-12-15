import ExtraGeometry

/-! A constant magnetic two-form on the surface has zero
covariant derivative even though the coordinate frame moves.
Lift both Maxwell conditions, including the divergence trace. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)

namespace Split
variable (P : Split g h)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
variable (M : Model U V) (μ B : ℝ) {x : U × Plane}

def derivative (T : (W) → (Op)) (v : L) : OpL := P.block (T (P.base v)) 0

theorem D_scalar {f : U → ℝ} (a : DifferentiableAt ℝ f x.1) (r : ℝ) (u : L) :
    (P.frame M.frame μ).D u (fun y => f y.1 - r) x = M.frame.D (P.base u) f x.1 := by
  have p := a.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ U Plane).hasFDerivAt
  exact DFunLike.congr_fun (p.sub_const r).fderiv _

variable [FiniteDimensional ℝ V]

theorem lifted_read {T : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
    (d : ∀ v, DifferentiableAt ℝ (fun y => M.field y v) x.1)
    (t : Read M.frame (M.Ω x.1) g x.1 M.field T) :
    Read (P.frame M.frame μ) ((P.extend M μ B).Ω x) h x
      (P.extend M μ B).field (P.derivative T) := by
  intro u v w
  have a : DifferentiableAt ℝ (fun y => g.tensor (M.field y (P.base v)) (P.base w)) x.1 :=
    (pair_deriv g (d _) (differentiableAt_const _)).differentiableAt
  simp only [extend,derivative,addFlux,P.units,P.block_apply,P.base_both,P.side_both,
    LinearMap.zero_apply,LinearMap.smul_apply]
  rw [P.D_scalar M μ a,t (P.base u) (P.base v) (P.base w)]
  simp only [turn,dot,rotate,Prod.smul_fst,Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,smul_eq_mul]
  ring

theorem lifted_vacuum (a : Vacuum M.frame (M.Ω x.1) g x.1 M.field) :
    Vacuum (P.frame M.frame μ) ((P.extend M μ B).Ω x) h x (P.extend M μ B).field := by
  obtain ⟨s,d,T,t,c,l⟩ := a
  refine ⟨P.flux_skew s B,?_,P.derivative T,P.lifted_read M μ B d t,?_,?_⟩
  · intro v
    exact P.both_diff (d (P.base v)) (differentiableAt_const _)
  · intro u v w
    simpa [derivative,P.units,P.block_apply,dot] using c (P.base u) (P.base v) (P.base w)
  intro v
  rw [derivative,P.trace_block,l,map_zero,add_zero]

variable {κ Λ c : ℝ}

theorem solution (p : M.Solution g κ Λ) (f : M.Fixed κ Λ c) :
    (P.extend M (c-κ*B^2) B).Solution h κ (Λ+c-κ*B^2/2) := by
  refine ⟨p.positive,fun _ i => P.geometry M _ B i (p.geometry _ i.1),
    fun _ i => P.lifted_vacuum M _ B (p.free _ i.1),fun y i => ?_⟩
  exact (P.extension_iff (p.gravity y.1 i.1) B _ _).mpr (by rw [f _ i.1]; exact ⟨rfl,rfl⟩)

theorem fixed (f : M.Fixed κ Λ c) :
    (P.extend M (c-κ*B^2) B).Fixed κ (Λ+c-κ*B^2/2) c := by
  intro y i
  have z := P.same_shift (M.Y y.1) (M.field y.1) κ Λ B
  rw [f _ i.1] at z
  exact z

end Split
end
end Radar.Optics.Extra
