import Generator

/-! Two powers with no assumed electromagnetic profile.
The electric component measures the expansion rank. The magnetic square has
exponent four even when some directions are missing. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
open Source Extra
variable {S : Sheet g} {m : Potential} {κ Λ : ℝ}
  {A : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {B : (ℝ × V) →ₗ[ℝ] (ℝ × V)}
  {T : (ℝ × V) → (ℝ × V) →ₗ[ℝ] (ℝ × V)}

variable [FiniteDimensional ℝ V]
local notation "q" => (S.electric A)

def magnetic (S : Sheet g) (A : W → (Op)) := -imageSquare g A S.a

variable {y : ℝ × V}
local notation "M" => (S.magnetic A)
local notation "N" => (Module.finrank ℝ (LinearMap.range S.P))

theorem Interacts.electric_scale (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (e : S.Next x y) : (S.β y/S.β x)^N * q y = q x := by
  apply e.ratio m i (fun _ j => h.smooth j)
  intro z j
  rw [h.radial_rate j,S.active_rank]

private theorem full_scale (h : S.Interacts m A κ) (full : S.Full)
    (i : x ∈ S.zone) (e : S.Next x y) : (S.β y/S.β x)^4 * M y = M x := by
  have t (z) (j : z ∈ S.zone) :
      (S.frame m).D S.k (imageSquare g A S.a) z =
        -(↑(4:ℕ):ℝ)*S.δ z*imageSquare g A S.a z := by
    have a := h.screen j S.ka
    have c : g.tensor (S.P (A z S.a)) (A z S.a) = imageSquare g A S.a z := by
      have f := S.visible_read (A z S.a) (A z S.a)
      rw [full,a,S.h_apply] at f
      unfold imageSquare
      linarith only [f]
    rw [h.side_rate j S.ka,c,S.pa]
    unfold imageSquare
    push_cast
    ring
  have z := e.ratio m i (fun z j => h.image_diff j S.a) 4 t
  simp only [magnetic,Pi.neg_apply,mul_neg,z]

theorem Interacts.magnetic_scale (h : S.Interacts m A κ)
    (i : x ∈ S.zone) (e : S.Next x y) : (S.β y/S.β x)^4 * M y = M x := by
  by_cases a : S.Full
  · exact full_scale h a i e
  have b (z) (j : z ∈ S.zone) : M z = q z ^ 2 :=
    (eq_neg_of_add_eq_zero_left (h.hidden_balance a j)).symm
  have c := h.electric_scale i e
  rw [b _ i,b _ (e.inside i)]
  by_cases n : q x = 0
  · have t := (mul_eq_zero.mp (c.trans n)).resolve_left
      (pow_ne_zero _ (div_pos (show 0 < S.β y from e.inside i) (show 0 < S.β x from i)).ne')
    simp [t,n]
  have r : N = 2 := by exact_mod_cast S.active_rank.symm.trans (h.hidden_rank a i n)
  rw [r] at c
  rw [← c,mul_pow,← pow_mul]

theorem Interacts.still_electric (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (e : S.Next x y) (p : q x ≠ 0) : q y ≠ 0 := by
  intro z
  apply p
  rw [← h.electric_scale i e,z,mul_zero]

theorem Interacts.still_magnetic (h : S.Interacts m A κ)
    (i : x ∈ S.zone) (e : S.Next x y) (p : M x ≠ 0) : M y ≠ 0 := by
  intro z
  apply p
  rw [← h.magnetic_scale i e,z,mul_zero]

end Sheet
end
end Radar.Optics
