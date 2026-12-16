import RunningProbes
import LaunchJet
import ScaledArrival

/-! An outgoing and an incoming signal use opposite
transverse speeds. The unknown quadratic drift of the clock
cancels exactly, leaving its initial rate. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Model
variable {M : Model U V} {x : U} {u : ℝ × V} {e : ℝ}

open LocalFrame Jet
variable {σ : ℝ → ℝ} {k z : ℝ} (p : M.Probe x u 1) (q : M.Probe x u 0)

def leg (A : Op) (u : W) (k a b : ℝ) := (a*k) • u + b • A u

theorem leg_form {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)} (s : Skew g A)
    (t : g.tensor u u = 1) (k a b : ℝ) :
    g.tensor (leg A u k a b) (leg A u k a b) = (a*k)^2 - b^2 * electricSq g A u ∧
    g.tensor u (leg A u k a b) = a*k := by
  have h : g.tensor u (A u) = 0 := (g.tensor_symm _ _).trans (s.diagonal u)
  simp only [leg,electricSq,map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,t,h,s.diagonal]
  constructor <;> ring

theorem electric_nonnegative {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)} (s : Skew g A)
    (t : g.tensor u u = 1) (l : 0 < u.1) : 0 ≤ electricSq g A u := by
  have h : g.tensor u (A u) = 0 := (g.tensor_symm _ _).trans (s.diagonal u)
  by_contra! f
  have p : 0 < g.tensor (A u) (A u) := neg_lt_zero.mp f
  have a := (Radiation.against t l).mpr ⟨p.le,h.ge⟩
  have b : Future (-(A u)) :=
    (Radiation.against t l).mpr ⟨by simpa using p.le,by simp [h]⟩
  have d := Relay.pointed a b
  simp [d] at p

theorem leg_sign {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)} (s : Skew g A)
    (t : g.tensor u u = 1) (l : 0 < u.1) (m : 0 < k) {a b : ℝ}
    (r : 0 < a) (e : b^2 = k^4/4) :
    (k^2 * electricSq g A u < 4*a^2 → 0 < slack (leg A u k a b)) ∧
    (4*a^2 < k^2 * electricSq g A u → slack (leg A u k a b) < 0) := by
  obtain ⟨d,j⟩ := leg_form s t k a b
  rw [e] at d
  have z : 0 < k^2/4 := by positivity
  constructor
  · intro h
    have f : 0 < g.tensor (leg A u k a b) (leg A u k a b) := by
      nlinarith only [d,mul_lt_mul_of_pos_left h z]
    have y := (Radiation.against t l).mpr ⟨f.le,j.symm ▸ (mul_pos r m).le⟩
    exact sub_pos.mpr (lt_of_le_of_ne y (by
      intro w
      rw [Metric.tensor_apply,g.square,w] at f
      nlinarith))
  intro h
  have f : g.tensor (leg A u k a b) (leg A u k a b) < 0 := by
    nlinarith only [d,mul_lt_mul_of_pos_left h z]
  exact sub_neg.mpr (lt_of_not_ge fun d => f.not_ge ((g.future_iff _).mp d).2)

variable [FiniteDimensional ℝ V]
theorem outgoing (c : Jet σ 0 k z) (a : ℝ) :
    LimitRay M.frame x (fun r => (r^2)⁻¹)
      ((q.path ∘ σ) ∘ offset (-a)) (p.path ∘ σ)
      (leg (M.field x) u k a (k^2/2)) := by
  haveI := (M.frame.move x).toLinearEquiv.finiteDimensional
  have m := p.jet.clock c
  have n := (q.jet.clock c).delayed (-a)
  refine ⟨?_,n.tend,m.tend,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r h
    exact inv_pos.mpr (sq_pos_of_pos (show 0 < r from h))
  convert m.apart n using 2
  simp only [drift,leg,one_smul,zero_smul,zero_sub,map_sub,map_neg,map_add,map_smul]
  module

theorem incoming (c : Jet σ 0 k z) (a : ℝ) :
    LimitRay M.frame x (fun r => (r^2)⁻¹)
      (p.path ∘ σ) ((q.path ∘ σ) ∘ offset a)
      (leg (M.field x) u k a (-(k^2/2))) := by
  haveI := (M.frame.move x).toLinearEquiv.finiteDimensional
  have m := p.jet.clock c
  have n := (q.jet.clock c).delayed a
  refine ⟨?_,m.tend,n.tend,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r h
    exact inv_pos.mpr (sq_pos_of_pos (show 0 < r from h))
  convert n.apart m using 2
  simp only [drift,leg,one_smul,zero_smul,zero_sub,map_sub,map_neg,map_add,map_smul]
  module

end Model
end
end Radar.Optics.Extra
