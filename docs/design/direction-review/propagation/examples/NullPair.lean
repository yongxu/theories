import MatchedVacua
import FromEnergy

/-! Two conformal metrics on the same open slab. Their clocks
and orthonormal frames agree on a whole light front. A fixed
nonzero covariant electromagnetic field will source both of them. -/
namespace Radar.Radiation
noncomputable section
open Filter Topology Set Maxwell LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "W" => ℝ × V
local notation "O" => ((1,0) : ℝ × V)
variable {g : Metric V} {e a b : V} {k x l : ℝ × V} {s : ℝ}

def interval (g : Metric V) (k : W) :=
  {y | (-1:ℝ) < g.tensor k y} ∩ {y | g.tensor k y < 1}

def factor (g : Metric V) (k : W) (s : ℝ) (y : W) := 1-s*g.tensor k y

omit [FiniteDimensional ℝ V] in
theorem factor_pos (unit : s^2 = 1) (h : x ∈ interval g k) : 0 < factor g k s x := by
  obtain ⟨p,q⟩ := h
  change -1 < g.tensor k x at p
  change g.tensor k x < 1 at q
  unfold factor
  rcases sq_eq_one_iff.mp unit with rfl|rfl <;> linarith

def model (g : Metric V) (k : W) (unit : s^2 = 1) : Ruler (ℝ × V) where
  region := interval g k
  opened := by
    have c : Continuous (g.tensor k) := (g.tensor k).toContinuousLinearMap.continuous
    exact (isOpen_lt continuous_const c).inter (isOpen_lt c continuous_const)
  connected := ((convex_halfSpace_gt (𝕜 := ℝ) (g.tensor k).isLinear _).inter
    (convex_halfSpace_lt (𝕜 := ℝ) (g.tensor k).isLinear _)).isPreconnected
  rate y := (factor g k s y)⁻¹
  positive _ h := inv_pos.mpr (factor_pos unit h)
  smooth y h := by
    have d : ContDiffAt ℝ ∞ (g.tensor k) y :=
      (g.tensor k).toContinuousLinearMap.contDiff.contDiffAt
    exact (contDiffAt_const.sub (contDiffAt_const.mul d)).inv (factor_pos unit h).ne'

omit [FiniteDimensional ℝ V] in
theorem origin (g : Metric V) (k : W) : (0 : W) ∈ interval g k := by
  simp [interval]

theorem initial (g : Metric V) (k : W) (unit : s^2 = 1) :
    (model g k unit).rate 0 = 1 := by simp [model,factor]

theorem value (unit : s^2 = 1) (h : x ∈ interval g k) (v w : W) :
    (model g k unit).frame.metricAt g x v w =
      (factor g k s x)^2 * g.tensor v w := by
  rw [(model g k unit).value g h]
  simp [model]

theorem all_paths (g : Metric V) (k : W) {t : ℝ}
    (u : s^2 = 1) (v : t^2 = 1) (y z : W) :
    LocalFrame.Joined (interval g k) ((model g k u).frame.causal g) y z ↔
    LocalFrame.Joined (interval g k) ((model g k v).frame.causal g) y z :=
  ((model g k u).paths g y z).symm.trans ((model g k v).paths g y z)

theorem same_slice (unit : s^2 = 1) (zero : g.tensor k x = 0) (v : W) :
    (model g k unit).frame.vec x v = v := by
  have h : x ∈ interval g k := by simp [interval,zero]
  rw [(model g k unit).vec h]
  simp [model,factor,zero]

theorem factor_gradient (unit : s^2 = 1) (h : x ∈ interval g k) :
    Maxwell.Gradient g (factor g k s) x
      ((-s*(model g k unit).rate x) • k) := by
  refine ⟨factor_pos unit h,fun u => ?_⟩
  have q := ((phase g k x u).const_mul s).const_sub 1
  convert q using 1
  rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
  have d := (factor_pos unit h).ne'
  change factor g k s x * (-s*(factor g k s x)⁻¹ * _) = _
  field_simp

end
end Radar.Radiation
