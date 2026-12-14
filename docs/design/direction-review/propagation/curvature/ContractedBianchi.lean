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
variable (F : LocalFrame U (ℝ × V)) {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : U}

theorem two_terms (h : x ∈ F.region) (t i j : W) :
    g.tensor (F.nabla p x t i j j) i =
      g.tensor (F.nabla p x i j t i) j + g.tensor (F.nabla p x j i t j) i := by
  have m := congrArg (fun v => g.tensor v i) (F.second_bianchi p h t i j j)
  simp only [map_add,LinearMap.add_apply,map_zero,LinearMap.zero_apply] at m
  linarith only [m,F.nabla_last p h i j t j i,F.nabla_first p h j t i j i]

omit [NormedSpace ℝ V] in
theorem sum_twice (e a b : V) (f : (W) → (W) → ℝ) :
    diagonal e a b (fun j => diagonal e a b (fun i => f i j + f j i)) =
    2 * diagonal e a b (fun j => diagonal e a b (f j)) := by
  unfold diagonal
  ring

theorem double_trace (h : x ∈ F.region) (t : W) :
    diagonal e a b (fun i => (F.patch p).cov (F.ricci p) x t i i) =
    2 * (F.patch p).div e a b (F.ricci p) x t := by
  change _ = 2 * diagonal e a b (fun j => (F.patch p).cov (F.ricci p) x j j t)
  have s (j : W) := F.cov_sym p h j j t
  simp_rw [s,F.cov_ricci p h,F.two_terms p h t]
  exact sum_twice e a b (fun i j => g.tensor (F.nabla p x i j t i) j)

theorem contracted_bianchi : (F.patch p).Bianchi e a b (F.ricci p) := by
  intro x h t
  let f := fun y => diagonal e a b (fun i => F.ricci p y i i)
  have smooth := F.smooth_ricci p (x := x) h
  have df : DifferentiableAt ℝ f x := by
    have q := (((smooth (1,0) (1,0)).sub (smooth (0,e) (0,e))).sub
      (smooth (0,a) (0,a))).sub (smooth (0,b) (0,b))
    exact q.differentiableAt (by simp)
  have half : (F.patch p).along (Patch.halfTrace e a b (F.ricci p)) x t =
      (1/2:ℝ) * F.D t f x :=
    DFunLike.congr_fun (df.hasFDerivAt.const_mul (1/2:ℝ)).fderiv (F.vec x t)
  have eq : F.D t f x = 2 * (F.patch p).div e a b (F.ricci p) x t :=
    (F.cov_diagonal p (A := F.ricci p) (fun i => smooth i i) t).symm.trans
      (F.double_trace p h t)
  rw [half,eq]
  ring

end
end Radar.LocalFrame
