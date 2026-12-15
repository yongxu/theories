import SheetFixed
import SheetClass

/-! Evaluate the obstruction using the mass inferred from the
solution. The cosmological term cancels. -/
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

variable {e a b : V} {p : g.Basis3 e a b} {S m} {A : (S.frame m).Units}

variable {q : (ℝ × V) → ℝ} {j Λ : ℝ} {M : Mass} {f : ℝ → ℝ}

namespace Matches
variable (d : S.Matches m q j Λ M f)
include d

omit [FiniteDimensional ℝ V] in
theorem contrast (i : x ∈ S.zone) :
    S.bb m x - S.cross m x = 3 * M.value (S.α x) / S.β x ^ 3 := by
  have r : 0 < S.β x := i
  obtain ⟨_,a,b⟩ := partials m d.2.2.2 (S.α x) _ r
  rw [cross,bb,Sheet.b,coord,a,b,M.dsize Λ _ r,M.dsize2 Λ _ r,δ]
  field_simp
  ring

theorem fixed (h : S.Aligned m p A) (i : x ∈ S.zone) (full : S.Full)
    (z : M.value (S.α x) ≠ 0) :
    A.grad p x = 0 ∧ ∀ v, A.hess p x v = 0 := by
  have c := M.smooth.continuous.comp S.alpha_smooth.continuous
  apply h.no_shift i full
  filter_upwards [S.open_zone.mem_nhds i,c.continuousAt.eventually_ne z] with y t k
  apply sub_ne_zero.mp
  rw [d.contrast t]
  exact div_ne_zero (mul_ne_zero (by norm_num) k)
    (pow_ne_zero _ (show 0 < S.β y from t).ne')

end Matches
end Sheet
end
end Radar.Optics
