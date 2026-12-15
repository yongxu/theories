import ObserverFlux

/-! The test uses the local energy density minus the outward
energy flux in the observed direction. It is unchanged by relabelling
the ray or changing the frequency used to specify it. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace ObserverFlux
local notation "O" => ((1,0) : ℝ × V)
variable [FiniteDimensional ℝ V] {k : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

def sight (g : Metric V) (v k : W) := (g.tensor k v)⁻¹ • k - v

omit [FiniteDimensional ℝ V] in
theorem freq_ne (nonzero : k ≠ 0) (n : g.tensor k k = 0)
    (f : Future v) (t : g.tensor v v = 1) : g.tensor k v ≠ 0 :=
  fun z => n.not_lt (g.oriented.index_one f (t.symm ▸ zero_lt_one : 0 < g.tensor v v)
    ((g.tensor_symm _ _).trans z) nonzero)

omit [FiniteDimensional ℝ V] in
theorem unit_sight (nonzero : k ≠ 0) (n : g.tensor k k = 0)
    (f : Future v) (t : g.tensor v v = 1) :
    g.tensor v (sight g v k) = 0 ∧ g.tensor (sight g v k) (sight g v k) = -1 := by
  have h := freq_ne nonzero n f t
  simp only [sight,map_sub,map_smul,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul,
    g.tensor_symm v k,t,n,inv_mul_cancel₀ h]
  norm_num
  exact inv_mul_cancel₀ h

omit [FiniteDimensional ℝ V] in
theorem rescale (g : Metric V) (v k : W) {c : ℝ} (a : c ≠ 0) :
    sight g v (c • k) = sight g v k := by
  rw [sight,sight,map_smul,LinearMap.smul_apply,smul_eq_mul,mul_inv_rev,smul_smul,
    mul_assoc,inv_mul_cancel₀ a,mul_one]

omit [FiniteDimensional ℝ V] in
theorem reading (A : Op) (nonzero : k ≠ 0) (n : g.tensor k k = 0)
    (f : Future v) (t : g.tensor v v = 1) :
    stress g A v v = -stress g A v (sight g v k) ↔ stress g A v k = 0 := by
  have h := freq_ne nonzero n f t
  rw [sight,map_sub,map_smul,smul_eq_mul,neg_sub]
  constructor
  · intro e
    exact (mul_eq_zero.mp (show (g.tensor k v)⁻¹ * stress g A v k = 0 by linarith)).resolve_left
      (inv_ne_zero h)
  intro e
  rw [e,mul_zero,_root_.sub_zero]

/-- A longitudinal electric field fools a detector which uses
only the double null contraction. -/
theorem misses {l : ℝ × V} (n : g.tensor k k = 0) (r : g.tensor k l = 1) :
    let B := polar g k l
    Skew g B ∧ stress g B k k = 0 ∧ ∀ v, stress g B v k = g.tensor k v / 2 := by
  have a (v) : stress g (polar g k l) v k = g.tensor k v / 2 := by
    rw [stress_apply (polar_skew _ _ _),polar_square g n]
    simp only [polar_apply,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
      smul_eq_mul,g.tensor_symm v k,g.tensor_symm l k,r,n]
    ring
  exact ⟨polar_skew _ _ _,by rw [a,n,zero_div],a⟩

end ObserverFlux
end
end Radar.Optics
