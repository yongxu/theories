import FirstTurn

/-! The stationary frames need no common orientation. Each
fixed spatial axis is nonrotating along its own worldline. The
covariant derivative has only a time component. -/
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

variable {s S : ℝ} {c : ℝ → ℝ}

theorem fixed_axis (d : Gradient g r x b) (u : V) :
    let z := ((0,u):W)
    HasDerivAt (fun s : ℝ => (r (x+s • O))⁻¹ • z)
      ((g.tensor b z / r x) • O - correction g b O ((r x)⁻¹ • z)) 0 := by
  dsimp only
  have m := ((d.2 O).inv (by simpa using d.1.ne')).smul_const ((0,u):W)
  convert m using 1
  have j := d.1.ne'
  simp only [correction,map_smul,smul_eq_mul,zero_smul,add_zero]
  have q : g.tensor O ((0,u):W) = 0 := by simp [Metric.tensor_apply]
  have l : -(r x * g.tensor b O) / r x ^ 2 = -((r x)⁻¹ * g.tensor b O) := by field_simp
  rw [l,q]
  simp only [mul_zero,zero_smul,sub_zero,div_eq_mul_inv]
  module

theorem increasing {r : ℝ × V → ℝ} {e : V} {u : ℝ}
    (a : Clock r e t S c) (positive : ∀ s ∈ Icc 0 S, 0 < r (event e s t))
    (i : u ∈ Icc 0 S) (j : s ∈ Icc 0 S) (l : u < s) :
    c u < c s := by
  have sub : Icc u s ⊆ Icc 0 S := Icc_subset_Icc i.1 j.2
  obtain ⟨y,p,z⟩ := exists_hasDerivAt_eq_slope c (fun z => r (event e z t)) l
    (fun _ h => (a _ (sub h)).continuousAt.continuousWithinAt)
    (fun _ h => a _ (sub (Ioo_subset_Icc_self h)))
  have k := (positive _ (sub (Ioo_subset_Icc_self p))).trans_eq z
  rw [lt_div_iff₀ (sub_pos.mpr l),zero_mul] at k
  exact sub_pos.mp k

theorem flat_clock (e : V) (t S : ℝ) : Clock (fun _ => 1) e t S id :=
  fun _ _ => hasDerivAt_id _

end Cone
end
end Radar.Maxwell
