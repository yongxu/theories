import CurvatureKernel
import DarkPair
import SheetCompass

/-! The original solution never passes the kernel test.
It is flat through the onset. Afterwards the accumulated
energy gives a strictly nonzero axial tidal component. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace SideWave
open Dark
variable (S : Sheet g) (o : ℝ × V) (d : ℝ) {e a b : V} (p : g.Basis3 e a b)

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem mass_positive {s : ℝ} (u : 0 < s) : 0 < mass.value s := by
  have t := Maxwell.Cone.increases (smooth.continuous.pow 2) u (fun y j =>
    pow_pos (show 0 < glow y from expNegInvGlue.pos_of_pos j.1) _)
  change 0 < mass.value s - mass.value 0 at t
  rwa [zero_mass le_rfl,sub_zero] at t

omit [FiniteDimensional ℝ V] in
theorem axial (i : x ∈ S.zone) :
    S.bb start x = 2*mass.value (S.α x)/S.β x^3 := by
  rw [Sheet.bb,Sheet.coord,start,mass.dsize2 0 _ (show 0 < S.β x from i),zero_div,add_zero]

theorem straddles (i : x ∈ S.zone) :
    S.α ((S.frame start).riem p x S.k S.l S.l) = -S.bb start x := by
  rw [Sheet.α,g.tensor_symm,S.match_riem start p i,S.tidal_reading start i]
  simp only [S.kk,S.ll,S.kl,S.lk,S.h_k,S.h_l]
  ring

theorem original_excludes (n : S.active = 2) (i : x ∈ S.zone) :
    ¬ (S.frame start).ImageInKernel p x := by
  rintro ⟨⟨v,w,f⟩,h⟩
  have l : S.strength glow x ≠ 0 := by
    intro r
    apply f
    rw [Dark.incoming S p n i,r]
    ring
  have r := (switched S i).mp l
  have t : 0 < S.bb start x := by
    rw [axial S i]
    exact div_pos (mul_pos zero_lt_two (mass_positive r)) (pow_pos (show 0 < S.β x from i) _)
  have z := h S.k S.l S.l S.l
  rw [Dark.incoming S p n i,straddles S p i,S.kl,mul_one] at z
  exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 l)) (neg_ne_zero.mpr t.ne') z

end SideWave
end
end Radar.Optics
