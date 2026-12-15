import RadarRatio

/-! A signal from one clock to the other. A cut is specified
only by eventually successful and eventually unsuccessful trials.
No convention is made for the boundary itself. -/
namespace Radar.Optics.Extra
noncomputable section
open Filter Topology Set LinearMap Maxwell
open scoped ContDiff

variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {g : Metric V} {h : Metric Z}
local notation "W" => ℝ × V
local notation "L" => ℝ × Z
local notation "Op" => (ℝ × V) →ₗ[ℝ] (ℝ × V)
local notation "OpL" => (ℝ × Z) →ₗ[ℝ] (ℝ × Z)
variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

namespace Model
variable {M : Model U V} {x : U} {u : ℝ × V} {e : ℝ}

open LocalFrame Radiation

variable {v : ℝ × V}

def Cut (T : ℝ → ℝ → Prop) (c : ℝ) :=
  0 < c ∧ ∀ a : ℝ, 0 < a →
    (c < a → ∀ᶠ t in 𝓝[>] (0:ℝ), T a t) ∧
    (a < c → ∀ᶠ t in 𝓝[>] (0:ℝ), ¬T a t)

theorem Cut.unique {T : ℝ → ℝ → Prop} {b c : ℝ} (p : Cut T b) (q : Cut T c) : b = c := by
  have le {b c : ℝ} (l : Cut T b) (r : Cut T c) : c ≤ b := by
    by_contra! n
    obtain ⟨a,u,w⟩ := exists_between n
    have z := l.1.trans u
    obtain ⟨_,t,j⟩ := (((l.2 a z).1 u).and ((r.2 a z).2 w)).exists
    exact j t
  exact le_antisymm (le q p) (le p q)

variable {r a : ℝ}
theorem cut_sign (t : g.tensor u u = 1) (i : g.tensor v v = 1) (j : 0 < v.1)
    (d : 1 < g.tensor u v) (h : 1 < r) (e : 2*r*g.tensor u v = r^2+1) :
    (r < a → 0 < slack (a • v - u)) ∧ (a < r → slack (a • v - u) < 0) := by
  have p := zero_lt_one.trans h
  have c (b : 1 < a) : 0 < a*r-1 := by nlinarith
  have f : r*(a^2+1-2*a*g.tensor v u) = (a-r)*(a*r-1) := by
    rw [g.tensor_symm v u]
    linear_combination -a*e
  constructor
  · intro w
    have b := h.trans w
    have q := mul_pos (sub_pos.mpr w) (c b)
    rw [← f] at q
    exact (ratio_sign i j t b).1 (sub_pos.mp (pos_of_mul_pos_right q p.le))
  intro w
  by_cases b : 1 < a
  · have q := mul_neg_of_neg_of_pos (sub_neg.mpr w) (c b)
    rw [← f] at q
    exact (ratio_sign i j t b).2 (sub_neg.mp (neg_of_mul_neg_right q p.le))
  apply sub_neg.mpr
  refine lt_of_not_ge fun z => ?_
  have v' := ((against i j).mp z).2
  rw [map_sub,map_smul,smul_eq_mul,i,mul_one,g.tensor_symm v u] at v'
  exact b (lt_of_lt_of_le d (sub_nonneg.mp v'))

end Model
end
end Radar.Optics.Extra
