import DarkStress

/-! A second family of null planes in the original flat part.
Only the transverse displacement from o matters. The positive
delay keeps a whole open collar free of the second field. -/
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

def Y (x : W) := S.P (x-o)
def height (x : W) := -g.tensor (Y S o x) (Y S o x) / 2
def phase (x : W) := d + S.α x + S.β x * height S o x
def K (x : W) := S.k + height S o x • S.l - Y S o x
def E (x : W) := S.a + S.pol (Y S o x) • S.l

theorem axis_ne : S.k ≠ 0 := by
  intro h
  have t : g.tensor S.k S.l = 1 := S.kl
  simp [h] at t

theorem nonpos (v : W) (side : S.α v = 0) : g.tensor v v ≤ 0 := by
  by_contra! pos
  have r : g.tensor v S.k = 0 := (g.tensor_symm _ _).trans side
  have kk : g.tensor S.k S.k = 0 := S.kk
  rcases le_total 0 v.1 with a|a
  · exact kk.not_lt (g.oriented.index_one ((g.future_iff v).mpr ⟨a,pos.le⟩)
      pos r (axis_ne S))
  have t : 0 < g.tensor (-v) (-v) := by simpa using pos
  have j : 0 ≤ (-v).1 := neg_nonneg.mpr a
  exact kk.not_lt (g.oriented.index_one ((g.future_iff (-v)).mpr ⟨j,t.le⟩)
    t (by rw [map_neg,LinearMap.neg_apply,r,neg_zero]) (axis_ne S))

theorem elevated (x : W) : 0 ≤ height S o x :=
  div_nonneg (neg_nonneg.mpr (nonpos S _ (S.kP _))) zero_le_two

theorem delayed (i : x ∈ S.zone) : d + S.α x ≤ phase S o d x :=
  le_add_of_nonneg_right (mul_nonneg (show 0 < S.β x from i).le (elevated S o x))

theorem center (x : W) : phase S x d x = d + S.α x := by
  simp [phase,height,Y]

theorem direction (x v : W) :
    g.tensor (K S o x) v = S.α v + height S o x * S.β v - g.tensor (Y S o x) v := by
  rw [K,map_sub,LinearMap.sub_apply,map_add,LinearMap.add_apply,map_smul,
    LinearMap.smul_apply,smul_eq_mul]
  rfl

theorem leg (x : W) : g.tensor (K S o x) S.l = 1 := by
  rw [direction,S.kl,S.ll,g.tensor_symm _ S.l]
  change 1 + _ * 0 - S.β (S.P _) = 1
  rw [S.lP,mul_zero,add_zero,sub_zero]

end SideWave
end
end Radar.Optics
