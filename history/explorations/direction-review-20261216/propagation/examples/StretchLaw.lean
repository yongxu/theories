import SheetStretch

/-! Change the length unit by c and the field amplitude by
an independent positive factor l. Both field equations are
checked again, with the resulting coupling. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Sheet
variable (S : Sheet g)

variable [FiniteDimensional ℝ V] (m : Potential)

variable {c l : ℝ} {Λ j : ℝ} {M : Mass} {f : ℝ → ℝ} {q : (ℝ × V) → ℝ}

def resizedPulse (f : ℝ → ℝ) (c l t : ℝ) := l*f (t/c)

namespace Matches
variable {S m} (k : S.Matches m q j Λ M f)
include k

theorem transformed (v : 0 < j) (n : S.active = 2) (d : S.Full)
    (r : 0 < c) (u : 0 < l) :
    S.Solution ((M.stretched c).make (Λ/c^2)) (S.strength (resizedPulse f c l))
      (j/l^2) (Λ/c^2) := by
  have s (x : ℝ) : HasDerivAt (fun t : ℝ => t/c) (1/c) x :=
    (hasDerivAt_id' x).div_const _
  apply make_solution S _ _ (div_pos v (sq_pos_of_pos u)) n (Or.inr d)
  · exact fun t => ((k.1 _).comp t (s t).differentiableAt).const_mul _
  intro t
  have z := ((k.2.1 (t/c)).comp t (s t)).const_mul c
  have eq : c * (j*f (t/c)^2 * (1/c)) = j/l^2 * resizedPulse f c l t ^ 2 := by
    unfold resizedPulse
    field_simp
  rw [← eq]
  exact z

omit [FiniteDimensional ℝ V] in
theorem amplitude_change (r : 0 < c) (i : x ∈ S.zone) (l : ℝ) :
    S.strength (resizedPulse f c l) (S.stretch c x) = l / c * q x := by
  rw [k.2.2.1 i,strength,strength,resizedPulse,S.stretch_phase,mul_div_cancel_left₀ _ r.ne',
    δ,δ,S.stretch_radius,mul_inv_rev]
  ring

end Matches
end Sheet
end
end Radar.Optics
