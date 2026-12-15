import MatchedVacua
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Even knowing one freely falling timelike track through every
event and the calibration on an entire reference slice does not
fix the ruler. Both geometries in the example are vacuum solutions. -/
namespace Radar.Ruler
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {g : Metric V} {e a b : V} (p : g.Basis3 e a b)
  {x : ℝ × V}
open Real

def expanding (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : Ruler (ℝ × V) where
  region := {x | -1 < x.1}
  opened := isOpen_lt continuous_const continuous_fst
  connected := (convex_halfSpace_gt (𝕜 := ℝ)
    (LinearMap.fst ℝ ℝ V).isLinear _).isPreconnected
  rate x := 1 + x.1
  positive x h := by change -1 < x.1 at h; linarith
  smooth _ _ := contDiffAt_const.add contDiffAt_fst

theorem linear_rate (g : Metric V) (x : W) (_ : x ∈ (expanding V).region) :
    (expanding V).rate x = potential g (1,0) 0 x + 1 := by
  simp [expanding,potential,Metric.tensor_apply,add_comm]

theorem expanding_vacuum : (expanding V).frame.Vacuum p (-3) := by
  simpa [g.clock_unit] using (expanding V).vacuum_of_profile p (linear_rate g)

def vertical (x : ℝ × V) (s : ℝ) : W := ((1+x.1)*exp s-1,x.2)

theorem vertical_live (h : x ∈ (expanding V).region) (s : ℝ) : vertical x s ∈ (expanding V).region := by
  have t : 0 < 1+x.1 := (expanding V).positive x h
  change -1 < (1+x.1)*exp s-1
  linarith [mul_pos t (exp_pos s)]

theorem vertical_rate (h : x ∈ (expanding V).region) (s : ℝ) :
    HasDerivAt (vertical x) ((expanding V).frame.vec (vertical x s) (1,0)) s := by
  rw [(expanding V).vec (vertical_live h s)]
  convert (((Real.hasDerivAt_exp s).const_mul (1+x.1)).sub_const 1).prodMk
    (hasDerivAt_const s x.2) using 1
  ext <;> simp [expanding,vertical]

theorem vertical_free (h : x ∈ (expanding V).region) :
    (expanding V).frame.omega p x (1,0) (1,0) = 0 := by
  rw [((expanding V).gradient_profile p (linear_rate g)).omega p h]
  simp [profile]

def comoving (h : x ∈ (expanding V).region) : (expanding V).frame.FreeFall p x (1,0) where
  pos := vertical x
  vel _ := (1,0)
  start := by simp [vertical]
  initial := rfl
  moves := Eventually.of_forall (vertical_rate h)
  geodesic := Eventually.of_forall fun s => by
    rw [vertical_free p (vertical_live h _),neg_zero]
    exact hasDerivAt_const _ _

private theorem upright_near (h : x ∈ (expanding V).region) :
    ∀ᶠ s in 𝓝 (0:ℝ), (x.1+s,x.2) ∈ (expanding V).region := by
  change -1 < x.1 at h
  filter_upwards [lt_mem_nhds (show -1-x.1<0 by linarith)] with s k
  change -1 < x.1+s
  linarith

def upright (h : x ∈ (expanding V).region) : (expanding V).flat.frame.FreeFall p x (1,0) where
  pos s := (x.1+s,x.2)
  vel _ := (1,0)
  start := by simp
  initial := rfl
  moves := by
    have near : ∀ᶠ s in 𝓝 (0:ℝ), (x.1+s,x.2) ∈ (expanding V).flat.region :=
      upright_near h
    filter_upwards [near] with s k
    rw [(expanding V).flat.vec k]
    simpa only [flat,one_smul] using
      (((hasDerivAt_id' s).const_add x.1).prodMk (hasDerivAt_const s x.2))
  geodesic := by
    have near : ∀ᶠ s in 𝓝 (0:ℝ), (x.1+s,x.2) ∈ (expanding V).region :=
      upright_near h
    filter_upwards [near] with s k
    rw [(expanding V).flat_zero p k,neg_zero]
    exact hasDerivAt_const _ _

end
end Radar.Ruler
