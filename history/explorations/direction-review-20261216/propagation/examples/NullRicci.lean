import NullDerivative

/-! Contract null curvature for an arbitrary smooth scale
with null gradient and rank-one second derivative. A special
pair of profiles is checked at the end. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

variable (p) (d : A.Gradient g N)
    (h : x ∈ A.region) (z : g.tensor (N x) (N x) = 0)
    (w : ∀ u, A.frame.D u N x = (j*g.tensor k u) • k)

include d h z w

theorem radial (v r : W) :
    A.frame.radial p x v r =
      j • ((g.tensor k).smulRight (g.tensor v r • k - g.tensor k r • v) -
        g.tensor k v • (g.tensor r).smulRight k +
        (g.tensor k v * g.tensor k r) • LinearMap.id) := by
  apply LinearMap.ext
  intro u
  change A.frame.riem p x u v r = _
  rw [d.curvature p h,w,w,z]
  simp only [map_smul,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
    LinearMap.id_apply,smulRight_apply,smul_eq_mul,g.tensor_symm r u]
  module

theorem null_ricci (n : g.tensor k k = 0) :
    A.frame.ricci p x = (2*j) • flux g k := by
  haveI := p.finite
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro u
  have m : Module.finrank ℝ (W) = 4 := (show g.Three from ⟨e,a,b,p⟩).spacetime
  rw [LocalFrame.ricci_trace,radial p d h z w]
  simp only [map_add,map_sub,map_smul,trace_smulRight,trace_id,LinearMap.smul_apply,
    smul_eq_mul,flux_apply,m,n,g.tensor_symm u k]
  norm_num
  ring

omit d h z w in
theorem ricci [FiniteDimensional ℝ V] (unit : s^2 = 1) (n : g.tensor k k = 0)
    (i : x ∈ interval g k) :
    (model g k unit).frame.ricci p x =
      (4*(model g k unit).rate x^4) • flux g k := by
  have r := null_ricci p (gradient unit g k) i (by simp [B,n]) (frame_deriv unit i) n
  rw [r]
  congr 1
  ring

end
end Radar.Radiation
