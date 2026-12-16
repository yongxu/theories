import VectorFields
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Two commuting fields in a geodesic variation. Derive the
relative acceleration. Transport back to the frame of the event
along the central geodesic. All requirements are local. -/
namespace Radar.LocalFrame
noncomputable section
open scoped ContDiff
open Filter Topology
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : U} {K Y : U → ℝ × V}

theorem covariant_congr {A B : U → W} (eq : A =ᶠ[𝓝 x] B) (X : U → W) :
    F.covariant p X A x = F.covariant p X B x := by
  rw [covariant,covariant,D,D,eq.fderiv_eq,eq.self_of_nhds]

theorem deviation (h : x ∈ F.region) (s : ContDiffAt ℝ ∞ K x) (t : ContDiffAt ℝ ∞ Y x)
    (affine : ∀ᶠ y in 𝓝 x, F.covariant p K K y = 0)
    (commute : ∀ᶠ y in 𝓝 x, F.lie K Y y = 0) :
    F.covariant p K (F.covariant p K Y) x = -F.riem p x (Y x) (K x) (K x) := by
  have eq : F.covariant p K Y =ᶠ[𝓝 x] F.covariant p Y K := by
    filter_upwards [commute] with y hy
    exact sub_eq_zero.mp ((F.torsion_action p K Y y).trans hy)
  have m := F.commutator_covariant p h s t s
  have k : F.covariant p Y (F.covariant p K K) x = 0 := by
    rw [F.covariant_congr p (B := fun _ => 0) affine]
    simp [covariant,D]
  have l : F.covariant p (F.lie K Y) K x = 0 := by
    rw [covariant,commute.self_of_nhds]
    simp [D]
  rw [k,l,sub_zero,sub_zero,F.skew] at m
  exact (F.covariant_congr p eq K).trans m

structure Ray (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b) (x : U) (k : ℝ × V) where
  tangent : U → W
  atEvent : tangent x = k
  smooth : ContDiffAt ℝ ∞ tangent x
  null : ∀ᶠ y in 𝓝 x, g.tensor (tangent y) (tangent y) = 0
  affine : ∀ᶠ y in 𝓝 x, F.covariant p tangent tangent y = 0
  path : ℝ → U
  origin : path 0 = x
  moves : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt path (F.vec (path s) (tangent (path s))) s
  transport : ℝ → (W) →L[ℝ] W
  initial : transport 0 = ContinuousLinearMap.id ℝ (W)
  parallel : ∀ᶠ s in 𝓝 (0:ℝ), HasDerivAt transport
    ((transport s).comp (F.omega p (path s) (tangent (path s)))) s

namespace Ray
variable {F p} {k : ℝ × V} (r : F.Ray p x k)

def read (Y : U → W) (s : ℝ) := r.transport s (Y (r.path s))

theorem starts (Y : U → W) : r.read Y 0 = Y x := by simp [read,r.initial,r.origin]

theorem derivative {s : ℝ}
    (v : HasDerivAt r.path (F.vec (r.path s) (r.tangent (r.path s))) s)
    (a : HasDerivAt r.transport
      ((r.transport s).comp (F.omega p (r.path s) (r.tangent (r.path s)))) s)
    (b : DifferentiableAt ℝ Y (r.path s)) :
    HasDerivAt (r.read Y) (r.read (F.covariant p r.tangent Y) s) s := by
  have z := a.clm_apply (b.hasFDerivAt.comp_hasDerivAt s v)
  rw [ContinuousLinearMap.comp_apply,← map_add,add_comm] at z
  exact z

theorem at_origin (b : DifferentiableAt ℝ Y x) :
    HasDerivAt (r.read Y) (F.covariant p r.tangent Y x) 0 := by
  have t := r.derivative (Y := Y) r.moves.self_of_nhds r.parallel.self_of_nhds
    (by rwa [r.origin])
  rwa [r.starts] at t

end Ray
end
end Radar.LocalFrame
