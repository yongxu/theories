import TraceEstimate
import BeamStress

/-! A field with zero electric part has nonpositive trace of
the square. Equality forces the entire field to vanish. The
spatial basis is introduced only to prove this assertion. -/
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

variable [FiniteDimensional ℝ V] {K : (ℝ × V) → ℝ × V} {L : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
local notation "O" => ((1,0) : ℝ × V)

open Metric

omit [FiniteDimensional ℝ V] in
theorem spatial_skew (h : Skew g A) (z : A O = 0) (v : W) : (A v).1 = 0 := by
  have q := h v O
  simpa [Metric.tensor_apply,z] using q

def part (A : (Op)) : End V := (LinearMap.snd ℝ ℝ V).comp (A.comp (LinearMap.inr ℝ ℝ V))

omit [FiniteDimensional ℝ V] in
theorem spatial_value (h : Skew g A) (z : A O = 0) (v : W) : A v = (0, part A v.2) := by
  have q : A v = A (0,v.2) := by
    calc
      _ = A (v.1 • O + (0,v.2)) := congrArg A (by ext <;> simp)
      _ = _ := by rw [map_add,map_smul,z,smul_zero,zero_add]
  have e := congrArg Prod.snd q
  exact Prod.ext (spatial_skew h z _) e

theorem trace_space (h : Skew g A) (z : A O = 0) :
    trace ℝ (W) (A.comp A) = trace ℝ V ((part A).comp (part A)) := by
  let H := (part A).comp (LinearMap.snd ℝ ℝ V)
  let I := LinearMap.inr ℝ ℝ V
  have f : A.comp A = I.comp ((part A).comp H) := by
    apply LinearMap.ext
    intro v
    rw [comp_apply,spatial_value h z v,spatial_value h z (0,_)]
    rfl
  rw [f,trace_comp_comm']
  rfl

omit [FiniteDimensional ℝ V] in
theorem spatial_square (h : Skew g A) (z : A O = 0) (v : V) :
    g.dot v (part A (part A v)) = -‖part A v‖^2 := by
  have i := h (0,v) (A (0,v))
  rw [spatial_value h z (0,v),spatial_value h z (0,_)] at i
  simp only [Metric.tensor_apply,g.square,zero_mul,zero_sub,neg_neg] at i
  exact i.symm

theorem no_magnetism (h : Skew g A) (z : A O = 0)
    (w : 0 ≤ trace ℝ (W) (A.comp A)) : A = 0 := by
  letI := g.spaceProduct
  let f := stdOrthonormalBasis ℝ V
  rw [trace_space h z,trace_eq_sum_inner _ f] at w
  change 0 ≤ ∑ i, g.dot (f i) (part A (part A (f i))) at w
  simp only [spatial_square h z,Finset.sum_neg_distrib,le_neg,neg_zero] at w
  have t : part A = 0 := by
    apply f.toBasis.ext
    intro i
    have j := le_trans (Finset.single_le_sum (f := fun l => ‖part A (f l)‖^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)) w
    change part A (f i) = 0
    change ‖part A (f i)‖^2 ≤ 0 at j
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (part A (f i))])
  exact LinearMap.ext fun v => (spatial_value h z v).trans (by rw [t]; rfl)

end
end Radar.Maxwell
