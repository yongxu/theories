import RadialDirection
import Observers

/-! Label the outgoing fronts using any common clock. A
receiver obtains a rate from the labels on nearby fronts. This
does not presume a carrier frequency of the electromagnetic field. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology LinearMap
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x k a b : ℝ × V} {A : (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable {r : (ℝ × V) → ℝ} {F : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {C : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {P Q : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

namespace Cone
open Metric Set
local notation "O" => ((1,0) : ℝ × V)
variable {e p q : V} {t T : ℝ}

def stamp (x : W) := x.1 - ‖x.2‖

omit [NormedSpace ℝ V] in
theorem last (z : W) (s : ℝ) : Future (z - (s,0)) ↔ s ≤ stamp z := by
  simp only [Future,Prod.snd_sub,sub_zero,Prod.fst_sub,stamp]
  constructor <;> intro h <;> linarith

theorem pass (e : V) (one : ‖e‖ = 1) (h : 0 < t) :
    stamp (t • ((1,e):W)) = 0 := by
  simp [stamp,norm_smul,one,abs_of_pos h]

theorem stamp_rate {c : ℝ → ℝ × V} {u : ℝ × V}
    (g : Metric V) (h : (c 0).2 ≠ 0) (m : HasDerivAt c u 0) :
    HasDerivAt (fun s => stamp (c s)) (g.tensor (ray (c 0)) u) 0 := by
  letI := g.spaceProduct
  have n := norm_ne_zero_iff.mpr h
  have v : HasDerivAt (fun t => (c t).2) u.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ V).hasFDerivAt.comp_hasDerivAt 0 m
  have f : HasDerivAt (fun t => (c t).1) u.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ V).hasFDerivAt.comp_hasDerivAt 0 m
  have z := v.norm_sq.sqrt (pow_ne_zero 2 n)
  simp only [Real.sqrt_sq (norm_nonneg _)] at z
  convert f.sub z using 1
  change g.tensor (ray (c 0)) u = u.1 - 2*g.dot (c 0).2 u.2 / (2*‖(c 0).2‖)
  simp only [Metric.tensor_apply,ray,unit,map_smul,LinearMap.smul_apply,smul_eq_mul]
  field_simp

def frequency (g : Metric V) (r : W → ℝ) (x v : W) (a : ℝ) :=
  a * g.tensor (ray x) v / r x

theorem receiver {c : ℝ → ℝ × V} {v : ℝ × V} {label : ℝ → ℝ} {a : ℝ}
    (h : x.2 ≠ 0) (start : c 0 = x) (m : HasDerivAt c ((r x)⁻¹ • v) 0)
    (d : HasDerivAt label a (stamp x)) :
    HasDerivAt (fun s => label (stamp (c s))) (frequency g r x v a) 0 := by
  subst x
  have z := d.comp 0 (stamp_rate g h m)
  convert z using 1
  rw [frequency,map_smul,smul_eq_mul,div_eq_mul_inv]
  ring

variable [FiniteDimensional ℝ V]

def intensity (g : Metric V) (F : W → (Op)) (x : W) := -g.tensor (F x O) (F x O)

def reading (g : Metric V) (r : W → ℝ) (F : W → (Op)) (x v : W) (a : ℝ) :=
  stress g (raised r F x) v v / frequency g r x v a ^ 2

theorem power (h : Along g k A) (v : W) :
    stress g A v v = (-g.tensor (A O) (A O)) * g.tensor k v ^ 2 := by
  have q := (g.tensor_symm k _).trans (h.cross O)
  have zero : trace ℝ (W) (A.comp A) = 0 := by
    have z := polar_square g h.2.1 (A O)
    rwa [← h.2.2.form h.1,q,zero_pow (by decide : 2 ≠ 0),mul_zero] at z
  rw [stress_apply h.2.2.1,zero,h.value v]
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    h.cross O,q,h.2.1]
  ring

theorem local_reading {v : ℝ × V} {a : ℝ} (pos : 0 < r x)
    (h : Along g (ray x) (F x)) (receive : g.tensor (ray x) v ≠ 0) :
    reading g r F x v a = intensity g F x / ((r x)^2*a^2) := by
  rw [reading,frequency,raised,stress_changes,power h,intensity]
  by_cases d : a = 0
  · simp [d]
  have z := pos.ne'
  field_simp

end Cone
end
end Radar.Maxwell
