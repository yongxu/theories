import TwoTrace
import Coordinates

/-! Two dimensions hide every alternating field on the
null cone. Above two, vanishing response on the cone forces
the field invariant to vanish. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Source
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : LocalFrame U (ℝ × V)} {z : U}
  {Ω : (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {A B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {H : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {P : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "COp" => (ℝ × V) →L[ℝ] (ℝ × V)

variable {f : U → ℝ} {κ : ℝ}

variable {Γ : U → (ℝ × V) → (ℝ × V) → (ℝ × V)}
  {S : U → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

local notation "O" => ((1,0) : ℝ × V)

def Dark (g : Metric V) (A : Op) := ∀ w : V, electricSq g A (‖w‖,w) = 0

theorem dark_small (n : Module.finrank ℝ V ≤ 1) (a : Skew g A) : Dark g A := by
  intro w
  by_cases d : w = 0
  · rw [d,norm_zero]
    change electricSq g A 0 = 0
    simp [electricSq]
  haveI : Nontrivial V := ⟨w,0,d⟩
  have r : Module.finrank ℝ V = 1 := le_antisymm n Module.finrank_pos
  let k : W := (‖w‖,w)
  obtain ⟨j,e⟩ := exists_smul_eq_of_finrank_eq_one r d (A k).2
  have b : (A k).1 = j * ‖w‖ := by
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr d)
    have f := a.diagonal k
    change (A k).1 * ‖w‖ - g.dot (A k).2 w = 0 at f
    rw [← e,map_smul,LinearMap.smul_apply,smul_eq_mul,g.square] at f
    linarith
  have u : A k = j • k := Prod.ext b e.symm
  change -g.tensor (A k) (A k) = 0
  rw [u,map_smul g.tensor,LinearMap.smul_apply,map_smul,show g.tensor k k = 0 from g.null w]
  simp

omit [FiniteDimensional ℝ V] in
theorem dark_large (n : 1 < Module.finrank ℝ V) (a : Skew g A) (d : Dark g A) :
    A.comp A = 0 := by
  have p : RayBalance g 0 A 1 := fun w => by simp [d w]
  have e := p.shift (fun v w => by simp) a (show g.tensor O O = 1 by simp [Metric.tensor_apply])
  let b := electricSq g A O
  have t : (A O).1 = 0 := by simpa [Metric.tensor_apply] using a.diagonal O
  have z : 0 ≤ b := by
    simp only [b,electricSq,Metric.tensor_apply,t,g.square,zero_mul,zero_sub,neg_neg]
    exact sq_nonneg _
  let L := (LinearMap.fst ℝ ℝ V).comp (A.comp (LinearMap.inr ℝ ℝ V))
  obtain ⟨v,nv,i⟩ := Metric.missing L (by rwa [Module.finrank_self])
  change (A (0,v)).1 = 0 at i
  have u := congrArg (fun T : (Op) => g.tensor (T (0,v)) (0,v)) e
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.id_apply,
    LinearMap.zero_apply,map_add,map_zero,map_smul,smul_eq_mul,one_mul,one_smul,zero_sub,
    a (A (0,v))] at u
  change 0 = -g.tensor (A (0,v)) (A (0,v)) + -b * g.tensor (0,v) (0,v) at u
  simp only [Metric.tensor_apply,i,zero_mul,zero_sub,neg_neg,g.square] at u
  have h : b = 0 := by
    by_contra ne
    have f := mul_pos (lt_of_le_of_ne z (Ne.symm ne)) (pow_pos (norm_pos_iff.mpr nv) 2)
    linarith only [u,f,sq_nonneg ‖(A (0,v)).2‖]
  simpa [show electricSq g A O = 0 from h] using e.symm

end Source
end
end Radar.Optics
