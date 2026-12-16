import FrameCurvature

/-! The curvature endomorphisms are skew in the two remaining
slots. This follows by differentiating metric compatibility. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {P : Sort*} [Metric.Resolves g P] (p : P)
  {x : U}

include p in
theorem D_tensor {f : U → W} (a : ContDiffAt ℝ ∞ f x) (u w : W) :
    F.D u (fun y => g.tensor w (f y)) x = g.tensor w (F.D u f x) := by
  haveI := (Metric.Resolves.data (g := g) p).finite
  have d := (g.tensor w).toContinuousLinearMap.hasFDerivAt.comp x
    (a.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun d.fderiv (F.vec x u)

theorem D_metric (h : x ∈ F.region) (u v w z : W) :
    g.tensor (F.D u (F.omega p) x v w) z + g.tensor w (F.D u (F.omega p) x v z) = 0 := by
  have s := F.smooth_omega p h
  have t (i : W) : ContDiffAt ℝ ∞ (fun y => F.omega p y v i) x :=
    (s.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have eq : (fun y => g.tensor z (F.omega p y v w) + g.tensor w (F.omega p y v z)) =
      (fun _ => 0) := by
    funext y
    rw [g.tensor_symm z,F.metric]
  have d := congrArg (fun f : U → ℝ => F.D u f x) eq
  change F.D u (fun y => g.tensor z (F.omega p y v w) + g.tensor w (F.omega p y v z)) x =
    F.D u (fun _ => (0:ℝ)) x at d
  rw [F.D_add ((Metric.Resolves.data (g := g) p).linear_smooth (g.tensor z) (t w)) ((Metric.Resolves.data (g := g) p).linear_smooth (g.tensor w) (t z)),
    F.D_tensor p (t w),F.D_tensor p (t z),F.omega_deriv p h,F.omega_deriv p h,
    g.tensor_symm z] at d
  exact d.trans (by simp [D])

theorem skew_last (h : x ∈ F.region) (u v w z : W) :
    g.tensor (F.riem p x u v w) z + g.tensor (F.riem p x u v z) w = 0 := by
  rw [g.tensor_symm _ w]
  simp only [riem,map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  linarith only [F.D_metric p h u v w z,F.D_metric p h v u w z,
    F.metric p x u (F.omega p x v w) z,F.metric p x v (F.omega p x u w) z,
    F.metric p x u w (F.omega p x v z),F.metric p x v w (F.omega p x u z),
    F.metric p x (F.bracket x u v) w z]

theorem end_zero (h : x ∈ F.region) (u v w : W) : g.tensor (F.riem p x u v w) w = 0 := by
  linarith [F.skew_last p h u v w w]

theorem start_zero (x : U) (u v : W) : F.riem p x u u v = 0 := by
  have q : (2:ℝ) • F.riem p x u u v = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (F.skew p x u u v)
  exact (smul_eq_zero.mp q).resolve_left two_ne_zero

theorem ricci_pair (h : x ∈ F.region) (u v w : W) :
    g.tensor (F.riem p x w u v) w = g.tensor (F.riem p x w v u) w := by
  have r := congrArg (fun t => g.tensor t w) (F.first_bianchi p h w u v)
  simp only [map_add,LinearMap.add_apply,map_zero,LinearMap.zero_apply,
    F.end_zero p h,F.skew p x v w u,map_neg,LinearMap.neg_apply] at r
  linarith

end
end Radar.LocalFrame
