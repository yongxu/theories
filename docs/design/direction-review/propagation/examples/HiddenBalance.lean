import TideRate

/-! If a transverse direction is absent, electric and
sideways readings cancel identically. Zero transverse curvature
at the event alone cannot evade the test. -/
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

local notation "Y" => (S.raisedRic m)
local notation "G" => (S.baseRic m)
local notation "Z" => (S.sideRic m)
local notation "C" => (S.offset m A κ)

private theorem nearby_response (h : S.Interacts m A κ) (i : x ∈ S.zone)
    (a : 0 < (q x)^2 - imageSquare g A S.a x)
    {p : W → Prop} (c : ∀ᶠ y in 𝓝 x, p y) :
    ∃ y ∈ S.zone, p y ∧ Z y ≠ 0 := by
  by_contra! b
  have t : Z =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [S.open_zone.mem_nhds i,c] with y j k using b y j k
  have u : (S.frame m).D S.k Z x = 0 := by simp [LocalFrame.D,t.fderiv_eq]
  rw [h.geometric_rate i] at u
  exact (mul_pos (mul_pos (mul_pos two_pos (S.positive i)) h.positive) a).ne' u

theorem Interacts.hidden_balance (h : S.Interacts m A κ) (n : ¬ S.Full) (i : x ∈ S.zone) :
    (q x)^2 + imageSquare g A S.a x = 0 := by
  obtain ⟨w,d⟩ := absent n
  by_contra b
  have s : imageSquare g A S.a x ≤ 0 := normal_sign (h.screen i S.ka)
  have a : 0 < (q x)^2 - imageSquare g A S.a x := by
    by_contra! c
    exact b (by linarith only [c,s,sq_nonneg (q x)])
  have e := ((h.smooth i).continuousAt.pow 2).add (h.image_diff i S.a).continuousAt
  obtain ⟨y,j,f,l⟩ := nearby_response h i a (e.eventually_ne b)
  have t := (h.geometric_rate j).symm.trans (h.side_comparison j d l)
  apply f
  apply (mul_eq_zero.mp (show 2*S.δ y*κ*((q y)^2 + imageSquare g A S.a y) = 0 by
    linear_combination t)).resolve_left
  exact (mul_pos (mul_pos two_pos (S.positive j)) h.positive).ne'

theorem Interacts.hidden_rank (h : S.Interacts m A κ) (n : ¬ S.Full)
    (i : x ∈ S.zone) (lit : q x ≠ 0) : S.active = 2 := by
  have s : imageSquare g A S.a x ≤ 0 := normal_sign (h.screen i S.ka)
  have a : 0 < (q x)^2 - imageSquare g A S.a x :=
    sub_pos.mpr (lt_of_le_of_lt s (sq_pos_of_ne_zero lit))
  obtain ⟨y,j,f,l⟩ := nearby_response h i a ((h.smooth i).continuousAt.eventually_ne lit)
  have z : (S.frame m).D S.k (fun z => q z ^ 2 + imageSquare g A S.a z) y = 0 := by
    rw [(S.frame m).D_congr j (g := fun _ => 0) (fun _ d => h.hidden_balance n d)]
    simp [LocalFrame.D]
  have d := h.smooth j
  have c := h.image_diff j S.a
  have t := S.point m ((d.pow 2).add c) S.k
  have b := t.unique (((S.point m d S.k).pow 2).add (S.point m c S.k))
  have a₀ := b.symm.trans z
  rw [h.radial_rate j,h.expanding_rate j l] at a₀
  simp only [zero_smul,add_zero] at a₀
  have e : (S.active-2) * (2*S.δ y*(q y)^2) = 0 := by
    linear_combination -a₀ - 4*S.δ y*(h.hidden_balance n j)
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right
    (mul_pos (mul_pos two_pos (S.positive j)) (sq_pos_of_ne_zero f)).ne')

end Sheet
end
end Radar.Optics
