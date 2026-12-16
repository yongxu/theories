import Superpose
import Passage

/-! Redshift and the rate of arrival cancel exactly, even
for an accelerating receiver. This uses the actual measured
stress, rather than a prescribed inverse-square intensity law. -/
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

variable {s u : ℝ} {R C₀ M D N H : ℝ → ℝ} {v : ℝ × V}

variable [FiniteDimensional ℝ V]

def OpenPath (g : Metric V) (r : W → ℝ) (F : W → (Op)) (x : W) :=
  Outward g r F x ∧ ∃ b, Gradient g r x b

def density (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V) (s t : ℝ) :=
  Real.sqrt (intensity g F (event e s t) / r (event e s t)^2)

theorem converted {c : ℝ} (w : Outward g r F x) (pos : 0 < c)
    (rel : c / r x * g.tensor (ray x) v = 1) :
    c * Real.sqrt (energy g r F x v) = Real.sqrt (intensity g F x) / r x := by
  by_cases a : F x = 0
  · simp [intensity,energy,raised,a,stress]
  have h := w.here
  have d := (lit_iff.mp h).2
  have j := h.1.1
  have i : 0 < intensity g F x := neg_pos.mpr (d.negative a)
  have n : 0 ≤ energy g r F x v := by
    rw [energy,raised,stress_changes,power d]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg i.le (sq_nonneg _))
  apply (sq_eq_sq₀ (mul_nonneg pos.le (Real.sqrt_nonneg _)) (div_nonneg (Real.sqrt_nonneg _) j.le)).mp
  rw [mul_pow,Real.sq_sqrt n,div_pow,Real.sq_sqrt i.le,energy,raised,stress_changes,power d]
  have m : g.tensor (ray x) v = r x / c := by
    field_simp at rel ⊢
    linarith
  rw [intensity,m]
  field_simp

theorem density_at (h : Outward g r F (event e s t)) :
    density g r F e s t = Real.sqrt (intensity g F (event e s t)) / r (event e s t) := by
  unfold density
  rw [Real.sqrt_div' _ (sq_nonneg _),Real.sqrt_sq h.here.1.1.le]

theorem Passage.per_front (p : Passage g r F e R C₀ M) (one : ‖e‖ = 1)
    (i : s ∈ Ioo (0:ℝ) 1) (w : OpenPath g r F (position e R s)) :
    HasDerivAt M (density g r F e s (R s)) s := by
  obtain ⟨c,v,z,_,_,a,_,m⟩ := p.measures s i
  rw [converted w.1 z (front_rate g one i p.inside a)] at m
  rw [density_at w.1]
  exact m

end Cone
end
end Radar.Maxwell
