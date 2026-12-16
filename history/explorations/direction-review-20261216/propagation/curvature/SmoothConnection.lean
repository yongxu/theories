import Koszul
import MovingFrame
import ResolutionSmooth

/-! Smoothness of the reconstructed connection and the induced
patch for divergence. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {P : Sort*} [Metric.Resolves g P] (p : P)
  {x : U}

def patch : Patch U g where
  region := F.region
  opened := F.opened
  connected := F.connected
  frame y := (F.move y).toLinearEquiv
  connection := F.connection p
  compatible y _ := F.compatible p y

def omega (x : U) : (W) →L[ℝ] (W) →L[ℝ] W := by
  haveI := (Metric.Resolves.data (g := g) p).finite
  let A : (W) →ₗ[ℝ] (W) →L[ℝ] W := {
    toFun := fun u => (F.connection p x u).toContinuousLinearMap
    map_add' := by
      intro u v
      apply ContinuousLinearMap.ext
      intro w
      exact LinearMap.congr_fun (map_add (F.connection p x) u v) w
    map_smul' := by
      intro s u
      apply ContinuousLinearMap.ext
      intro w
      exact LinearMap.congr_fun (map_smul (F.connection p x) s u) w }
  exact A.toContinuousLinearMap

theorem omega_apply (x : U) (u v : W) :
    F.omega p x u v = F.connection p x u v := rfl

theorem torsion (x : U) (u v : W) :
    F.omega p x u v - F.omega p x v u = F.bracket x u v := F.torsion_free p x u v

theorem metric (x : U) (u v w : W) :
    g.tensor (F.omega p x u v) w + g.tensor v (F.omega p x u w) = 0 :=
  F.compatible p x u v w

include p in
theorem smooth_koszul (h : x ∈ F.region) (u v w : W) :
    ContDiffAt ℝ ∞ (fun y => F.koszul g y u v w) x := by
  have t (i j k : W) : ContDiffAt ℝ ∞ (fun y => g.tensor (F.bracket y i j) k) x := by
    simp_rw [g.tensor_symm _ k]
    exact (Metric.Resolves.data (g := g) p).linear_smooth _ (F.smooth_bracket h i j)
  exact (((t u v w).sub (t v w u)).add (t w u v)).div_const _

theorem smooth_omega (h : x ∈ F.region) : ContDiffAt ℝ ∞ (F.omega p) x := by
  apply (Metric.Resolves.data (g := g) p).clm_smooth
  intro u
  apply (Metric.Resolves.data (g := g) p).clm_smooth
  intro v
  exact (Metric.Resolves.data (g := g) p).smooth_raise (F.smooth_koszul p h u v)

theorem omega_deriv (h : x ∈ F.region) (u v w : W) :
    F.D u (fun y => F.omega p y v w) x = F.D u (F.omega p) x v w := by
  have s := F.smooth_omega p h
  rw [F.D_fixed (s.clm_apply contDiffAt_const),F.D_fixed s]

end
end Radar.LocalFrame
