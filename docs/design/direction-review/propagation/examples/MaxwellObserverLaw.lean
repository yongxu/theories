import BeamStress

/-! Pointwise Einstein equation with Maxwell as the entire source.
Y denotes raised Ricci. Nothing about the multiplicity, codimension,
propagation or shape of a pulse enters the following elimination. -/
namespace Radar.Maxwell
noncomputable section
open Filter Topology Set LinearMap
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

variable [FiniteDimensional ℝ V]
  {A Y : (ℝ × V) →ₗ[ℝ] (ℝ × V)} {κ Λ : ℝ}

def LocalLaw (g : Metric V) (Y A : Op) (κ Λ : ℝ) :=
  ∀ v w, g.tensor (Y v) w - trace ℝ (W) Y / 2 * g.tensor v w +
    Λ * g.tensor v w = κ * stress g A v w

def electricSq (g : Metric V) (A : Op) (u : W) := -g.tensor (A u) (A u)

omit [FiniteDimensional ℝ V] in
theorem LocalLaw.operator (p : LocalLaw g Y A κ Λ) :
    Y - (trace ℝ (W) Y / 2) • LinearMap.id + Λ • LinearMap.id =
      κ • (A.comp A - (trace ℝ (W) (A.comp A) / 4) • LinearMap.id) := by
  apply LinearMap.ext
  intro v
  apply g.nondegenerate
  intro w
  simpa only [stress,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    LinearMap.smul_apply,LinearMap.id_apply,map_add,map_sub,map_smul,smul_eq_mul] using p v w

theorem LocalLaw.scalar (p : LocalLaw g Y A κ Λ) :
    let n : ℝ := Module.finrank ℝ (W)
    trace ℝ (W) Y - trace ℝ (W) Y / 2 * n + Λ*n =
      κ * (trace ℝ (W) (A.comp A) - trace ℝ (W) (A.comp A) / 4 * n) := by
  simpa only [map_add,map_sub,map_smul,trace_id,smul_eq_mul] using
    congrArg (trace ℝ (W)) p.operator

omit [FiniteDimensional ℝ V] in
theorem LocalLaw.force (p : LocalLaw g Y A κ Λ) (h : Skew g A)
    (light : g.tensor v v = 0) :
    g.tensor (Y v) v = κ * electricSq g A v := by
  simpa only [stress_apply h,light,mul_zero,sub_zero,add_zero,electricSq] using p v v

theorem LocalLaw.reading (p : LocalLaw g Y A κ Λ) (h : Skew g A)
    (t : g.tensor u u = 1) :
    ((Module.finrank ℝ (W) : ℝ)-4)*(g.tensor (Y u) u - κ * electricSq g A u) =
      2*(Λ-g.tensor (Y u) u + κ * stress g A u u) := by
  have m := p u u
  rw [t,mul_one,mul_one] at m
  have s := stress_apply h u u
  rw [t,mul_one] at s
  have e := p.scalar
  dsimp only at e
  unfold electricSq
  linear_combination ((Module.finrank ℝ (W) : ℝ)-2)*m +
    ((Module.finrank ℝ (W) : ℝ)-4)*κ*s - e

theorem LocalLaw.rank (p : LocalLaw g Y A κ Λ) (h : Skew g A)
    (t : g.tensor u u = 1) (live : g.tensor (Y u) u ≠ κ * electricSq g A u) :
    (Module.finrank ℝ (W) : ℝ) = 4 +
      2*(Λ-g.tensor (Y u) u + κ * stress g A u u)/(g.tensor (Y u) u - κ * electricSq g A u) := by
  rw [add_comm (4:ℝ),← sub_eq_iff_eq_add,(eq_div_iff (sub_ne_zero.mpr live))]
  exact p.reading h t

theorem LocalLaw.four (p : LocalLaw g Y A κ Λ) (h : Skew g A)
    (t : g.tensor u u = 1) (live : g.tensor (Y u) u ≠ κ * electricSq g A u) :
    Module.finrank ℝ (W) = 4 ↔ g.tensor (Y u) u = Λ + κ * stress g A u u := by
  have z := p.reading h t
  constructor
  · intro n
    rw [n] at z
    norm_num only [Nat.cast_ofNat] at z
    linarith
  intro r
  have w : ((Module.finrank ℝ (W) : ℝ)-4)*(g.tensor (Y u) u - κ * electricSq g A u) = 0 :=
    z.trans (by rw [r];ring)
  have o := sub_eq_zero.mp ((mul_eq_zero.mp w).resolve_right (sub_ne_zero.mpr live))
  exact_mod_cast o

/-- With the tidal and electric readings of a four-dimensional
null solution already matched, the energy difference is fixed.
No geometric hypothesis on the alternative solution is used. -/
theorem LocalLaw.matched (p : LocalLaw g Y A κ Λ) (h : Skew g A)
    (t : g.tensor u u = 1)
    (r : g.tensor (Y u) u = Λ + κ * electricSq g A u) :
    2*κ*(stress g A u u - electricSq g A u) =
      ((Module.finrank ℝ (W) : ℝ)-4)*Λ := by
  have z := p.reading h t
  rw [r,add_sub_cancel_right] at z
  linarith

/-- Two different local responses can remove an unknown constant Λ.
The two readings may be in different laboratories of the same model. -/
theorem LocalLaw.change {B Z : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
    (p : LocalLaw g Y A κ Λ) (q : LocalLaw g Z B κ Λ)
    (a : Skew g A) (b : Skew g B) (s : g.tensor u u = 1) (t : g.tensor v v = 1) :
    ((Module.finrank ℝ (W) : ℝ)-4) *
      ((g.tensor (Y u) u - κ * electricSq g A u) - (g.tensor (Z v) v - κ * electricSq g B v)) =
    2*(κ*(stress g A u u - stress g B v v) - (g.tensor (Y u) u - g.tensor (Z v) v)) := by
  linear_combination p.reading a s - q.reading b t

theorem LocalLaw.blind (p : LocalLaw g Y A κ Λ) (h : Skew g A)
    (t : g.tensor u u = 1) (zero : g.tensor (Y u) u = κ * electricSq g A u) :
    Λ = κ * (electricSq g A u - stress g A u u) := by
  have z := p.reading h t
  rw [zero,sub_self,mul_zero] at z
  linarith

end
end Radar.Maxwell
