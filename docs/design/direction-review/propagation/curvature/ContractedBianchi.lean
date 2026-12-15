import DerivativeSymmetry
import SecondBianchi
import FieldLaw

/-! Twice-contract the differential identity. The factor one half
is fixed by the two equal contributions. -/
namespace Radar.LocalFrame
noncomputable section
open Metric
variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {P : Sort*} [Metric.Resolves g P] (p : P)
  {x : U}

theorem two_terms (h : x ∈ F.region) (t i j : W) :
    g.tensor (F.nabla p x t i j j) i =
      g.tensor (F.nabla p x i j t i) j + g.tensor (F.nabla p x j i t j) i := by
  have m := congrArg (fun v => g.tensor v i) (F.second_bianchi p h t i j j)
  simp only [map_add,LinearMap.add_apply,map_zero,LinearMap.zero_apply] at m
  linarith only [m,F.nabla_last p h i j t j i,F.nabla_first p h j t i j i]

theorem double_trace (h : x ∈ F.region) (t : W) :
    (Resolves.data (g := g) p).diagonal (fun i => (F.patch p).cov (F.ricci p) x t i i) =
    2 * (Resolves.data (g := g) p).diagonal (fun j => (F.patch p).cov (F.ricci p) x j j t) := by
  have s (j : W) := F.cov_sym p h j j t
  simp_rw [s,F.cov_ricci p h,F.two_terms p h t]
  exact (Resolves.data (g := g) p).twice (fun i j => g.tensor (F.nabla p x i j t i) j)

theorem contracted (h : x ∈ F.region) (t : W) :
    F.D t (fun y => (Resolves.data (g := g) p).diagonal (fun i => F.ricci p y i i)) x =
      2 * (Resolves.data (g := g) p).diagonal (fun j => (F.patch p).cov (F.ricci p) x j j t) :=
  (F.cov_diagonal p (A := F.ricci p) (fun i => F.smooth_ricci p h i i) t).symm.trans
    (F.double_trace p h t)

theorem contracted_bianchi {e a b : V} (m : g.Basis3 e a b) : (F.patch m).Bianchi e a b (F.ricci m) := by
  intro x h t
  let f := fun y => diagonal e a b (fun i => F.ricci m y i i)
  have smooth := F.smooth_ricci m (x := x) h
  have df : DifferentiableAt ℝ f x := by
    have q := (((smooth (1,0) (1,0)).sub (smooth (0,e) (0,e))).sub
      (smooth (0,a) (0,a))).sub (smooth (0,b) (0,b))
    exact q.differentiableAt (by simp)
  have half : (F.patch m).along (Patch.halfTrace e a b (F.ricci m)) x t =
      (1/2:ℝ) * F.D t f x :=
    DFunLike.congr_fun (df.hasFDerivAt.const_mul (1/2:ℝ)).fderiv (F.vec x t)
  have eq : F.D t f x = 2 * (F.patch m).div e a b (F.ricci m) x t := by
    have q := F.contracted m h t
    simp_rw [m.diagonal_eq] at q
    exact q
  rw [half,eq]
  ring

end
end Radar.LocalFrame
