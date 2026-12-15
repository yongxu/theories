import AlignedLight
import AlongSegments

/-! A two-scalar initial state for an entire connected region.
It follows from the null light tests and mixed derivatives, not
from an assumed one-variable dependence of the clock rate. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

variable {A H : Ruler (ℝ × V)} {N : (ℝ × V) → ℝ × V} {p : g.Basis3 e a b} {j : ℝ}

def state (A : Ruler (ℝ × V)) (N : W → W) (x : W) := (A.rate x,(N x).1)

def flow (g : Metric V) (k : W) (j : ℝ) (v : W) (z : ℝ × ℝ) :=
  g.tensor k v • (z.2,j*z.1^3)

theorem smooth_flow (g : Metric V) (k : W) (j : ℝ) (v : W) :
    ContDiff ℝ 1 (flow g k j v) := by
  unfold flow
  fun_prop

namespace Illuminated
variable (t : Illuminated A p j) (d : A.Gradient g N) (nz : j ≠ 0)
include t d nz

theorem phase_rule (h : x ∈ A.region) (v : W) :
    fderiv ℝ N x v = (j*A.rate x^3*g.tensor (1,e) v) • ((1,e) : W) := by
  rw [t.second d h,t.no_residue d nz h,zero_smul,add_zero]

theorem evolves : Evolves A.region (flow g (1,e) j) (state A N) := by
  intro y h
  have s := ((d.1 y h).differentiableAt (by simp)).hasFDerivAt
  have u := ((A.smooth y h).differentiableAt (by simp)).hasFDerivAt
  have q := u.prodMk ((ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp y s)
  refine ⟨q.differentiableAt,fun v => ?_⟩
  erw [q.fderiv]
  apply Prod.ext
  · change fderiv ℝ A.rate y v = g.tensor (1,e) v * (N y).1
    rw [d.2 y h,t.aligned d nz h,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Prod.smul_fst,smul_eq_mul,mul_one,mul_comm]
  · change (fderiv ℝ N y v).1 = g.tensor (1,e) v * (j*A.rate y^3)
    rw [t.phase_rule d nz h,Prod.smul_fst,smul_eq_mul,mul_one,mul_comm]

theorem same_state {M : (ℝ × V) → ℝ × V} (u : Illuminated H p j) (r : H.Gradient g M)
    (region : H.region = A.region) (h : x ∈ A.region)
    (first : A.rate x = H.rate x) (second : (N x).1 = (M x).1) :
    EqOn A.rate H.rate A.region := by
  have w := u.evolves r nz
  rw [region] at w
  have f := determined A.opened A.connected (smooth_flow g (1,e) j) (t.evolves d nz) w h
    (Prod.ext first second : state A N x = state H M x)
  exact fun _ i => congrArg Prod.fst (f i)

end Illuminated
end
end Radar.Radiation
