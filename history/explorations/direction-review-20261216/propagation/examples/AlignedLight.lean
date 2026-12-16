import MixedLight

/-! The mixed derivatives force the length scale to vary
only along the measured electromagnetic phase. No symmetry of
the scale or ansatz for its gradient is assumed. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

namespace Illuminated
variable (t : Illuminated A p j) (d : A.Gradient g N)
include t d

theorem stops (h : x ∈ A.region) :
    fderiv ℝ (residue A g N j) x = 0 := by
  let L := fderiv ℝ (residue A g N j) x
  have z : L (0,b) = 0 := by
    have q := congrArg (g.tensor (0,a)) (t.commute d h (0,a) (0,b))
    simpa [L,Metric.tensor_apply,p.ea,p.eb,p.aa,p.ab,g.sym a e] using q.symm
  apply ContinuousLinearMap.ext
  intro u
  have q := congrArg (g.tensor (0,b)) (t.commute d h u (0,b))
  change fderiv ℝ (residue A g N j) x (0,b) = 0 at z
  simpa [Metric.tensor_apply,z,p.eb,p.bb,g.sym b e] using q

theorem aligned (nz : j ≠ 0) (h : x ∈ A.region) :
    N x = (N x).1 • ((1,e) : W) := by
  have w : 3*j*A.rate x^2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) nz)
    (pow_ne_zero _ (A.positive x h).ne')
  apply g.nondegenerate
  intro v
  have q := congrArg Prod.fst (t.commute d h v O)
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ w
  simp only [t.stops d h,ContinuousLinearMap.zero_apply,zero_smul,add_zero,
    Prod.smul_fst,smul_eq_mul,Front.clock_form,mul_one] at q
  rw [q]
  ring

theorem derivative_aligned (nz : j ≠ 0) (h : x ∈ A.region) (v : W) :
    fderiv ℝ N x v = (fderiv ℝ N x v).1 • ((1,e) : W) := by
  let M := ContinuousLinearMap.fst ℝ ℝ V
  have s := ((d.1 x h).differentiableAt (by simp)).hasFDerivAt
  have r := ((M.hasFDerivAt.comp x s).smul_const ((1,e) : W)).congr_of_eventuallyEq
    (f₁ := N) (by filter_upwards [A.opened.mem_nhds h] with y h' using t.aligned d nz h')
  exact DFunLike.congr_fun (s.unique r) v

theorem no_residue (nz : j ≠ 0) (h : x ∈ A.region) :
    residue A g N j x = 0 := by
  have i := (t.derivative_aligned d nz h (0,a)).symm.trans (t.second d h (0,a))
  have m := congrArg (g.tensor (0,a)) i
  simpa [Metric.tensor_apply,p.aa,p.ea,g.sym a e] using m.symm

end Illuminated
end
end Radar.Radiation
