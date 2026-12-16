import DarkProfile
import SheetClass
import RatePair

/-! An illuminated expanding solution with a flat past, and
a competing positive rate equal to one at and after the onset. -/
namespace Radar.Optics
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Metric V}
local notation "W" => ℝ × V
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
variable {x u v w : ℝ × V}

namespace Dark
variable [FiniteDimensional ℝ V] (S : Sheet g)
  {e a b : V} (p : g.Basis3 e a b)

def start := mass.make 0

theorem solution (n : S.active = 2) :
    S.Solution start (S.strength glow) 1 0 :=
  Sheet.make_solution S mass glow one_pos n (.inl rfl) (smooth.differentiable (by simp)) rate

def proposed (x : W) := 1 + S.β x * offset (S.α x)

def ruler : Ruler (W) where
  region := S.zone
  opened := S.open_zone
  connected := (S.frame start).connected
  rate := proposed S
  positive y i := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (show 0 < S.β y from i).le (offset_nonneg _))
  smooth _ _ :=
    (contDiff_const.add (S.beta_smooth.mul (offset_smooth.comp S.alpha_smooth))).contDiffAt

def alternative : (S.frame start).Units := ⟨ruler S,rfl⟩

theorem scale (i : x ∈ S.zone) :
    (alternative S).rate x = 1 + S.β x * offset (S.α x) := by
  classical
  change (if x ∈ S.zone then proposed S x else 1) = _
  rw [if_pos i]
  rfl

theorem later (i : x ∈ S.zone) (v : 0 ≤ S.α x) : (alternative S).rate x = 1 := by
  rw [scale S i,offset,second_zero (neg_nonpos.mpr v),mul_zero,add_zero]

theorem earlier (i : x ∈ S.zone) (v : S.α x < 0) : 1 < (alternative S).rate x := by
  rw [scale S i]
  exact lt_add_of_pos_right _ (mul_pos (show 0 < S.β x from i)
    (second_pos (neg_pos.mpr v)))

omit [FiniteDimensional ℝ V] in
theorem off (i : x ∈ S.zone) (v : S.α x ≤ 0) :
    S.B start x = 0 ∧ S.b start x = 0 ∧ S.strength glow x = 0 := by
  have u : 0 < S.β x := i
  rw [Sheet.b,Sheet.coord,start,mass.dsize 0 _ u]
  simp [Sheet.B,Sheet.coord,Mass.make,zero_mass v,Sheet.strength,glow,v]

omit [FiniteDimensional ℝ V] in
theorem after (v : 0 ≤ S.α x) :
    offset (S.α x) = 0 ∧ slope (S.α x) = 0 ∧ change (S.α x) = 0 := by
  have u := neg_nonpos.mpr v
  exact ⟨second_zero u,neg_eq_zero.mpr (first_zero u),expNegInvGlue.zero_of_nonpos u⟩

end Dark
end
end Radar.Optics
