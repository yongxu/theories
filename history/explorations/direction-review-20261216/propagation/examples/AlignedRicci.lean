import RateRicci

/-! Keep only the radiation term of the Ricci tensor. Its
metric part can be any scalar, possibly different at each event. -/
namespace Radar
noncomputable section
open Filter Topology Set
open scoped ContDiff
variable {U Z V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => ℝ × V
variable {F : LocalFrame U (ℝ × V)} {H : LocalFrame Z (ℝ × V)}
  {g : Metric V} {x : U} {e a b l m n : V} (p : g.Basis3 e a b) (q : g.Basis3 l m n)

namespace LocalFrame

def AlongRay (F : LocalFrame U (ℝ × V)) (p : g.Basis3 e a b)
    (x : U) (k : W) (j : ℝ) :=
  ∃ c : ℝ, ∀ u v, F.ricci p x u v = c * g.tensor u v + j * g.tensor k u * g.tensor k v

namespace Units
variable (A : Units F)

def Shape (p : g.Basis3 e a b) (x : U) (k : W) (t : ℝ) :=
  ∃ s : ℝ, ∀ v, A.hess p x v = s • v + (t * g.tensor k v) • k

theorem shape (i : x ∈ F.region) (k : W) {j J : ℝ}
    (h : F.AlongRay p x k j) (d : A.frame.AlongRay p x k J) :
    A.Shape p x k ((J - A.rate x ^ 2 * j) / (2 * A.rate x)) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨c',d⟩ := d
  refine ⟨(c' - A.rate x ^ 2 * c - A.rate x * LinearMap.trace ℝ (W) (A.hess p x) +
    3 * g.tensor (A.grad p x) (A.grad p x)) / (2 * A.rate x),?_⟩
  intro v
  apply g.nondegenerate
  intro w
  have z := d v w
  rw [A.ricci p i,h] at z
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  have t := (A.pos x).ne'
  field_simp
  linarith only [z]

end Units
end LocalFrame
end
end Radar
