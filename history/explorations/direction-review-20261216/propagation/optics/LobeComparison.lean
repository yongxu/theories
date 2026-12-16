import DoubleFlash

/-! Check that the sign is strict in arbitrary detector units.
The mean-value theorem avoids relying on the profile within each lobe. -/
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

theorem quotient {J : ℝ → ℝ} (m : Continuous M) (n : Continuous N) (lt : s < u)
    (h : ∀ y ∈ Ioo s u, M y = J y * N y) (k : ∀ y ∈ Ioo s u, 0 < N y) :
    ∃ c ∈ Ioo s u, totalTo M u - totalTo M s = J c * (totalTo N u - totalTo N s) := by
  obtain ⟨c,i,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (totalTo M) M lt
    (total_cont m).continuousOn (fun y _ => total_deriv m y)
    (totalTo N) N (total_cont n).continuousOn (fun y _ => total_deriv n y)
  refine ⟨c,i,?_⟩
  apply mul_right_cancel₀ (k c i).ne'
  rw [h c i] at e
  linear_combination -e

theorem strict_signal (m : Continuous M) (n : Continuous N)
    (h : ∀ y, LitTime y → M y = (2+y) * N y) (k : ∀ y, LitTime y → 0 < N y) :
    0 < contrast (totalTo M) (totalTo N) (1/3) (2/3) := by
  have a : (0:ℝ) < 1/3 := by norm_num
  have b : (2/3:ℝ) < 1 := by norm_num
  have c := increases n a (fun y i => k y (.inl i))
  have d := increases n b (fun y i => k y (.inr i))
  obtain ⟨s,i,e⟩ := quotient (J := fun y => 2+y) m n a
    (fun y z => h y (.inl z)) (fun y z => k y (.inl z))
  obtain ⟨u,j,f⟩ := quotient (J := fun y => 2+y) m n b
    (fun y z => h y (.inr z)) (fun y z => k y (.inr z))
  unfold contrast Early Late
  rw [e,f]
  have p : 0 < u-s := by linarith [i.2,j.1]
  convert mul_pos p (mul_pos c d) using 1
  ring

end Cone
end
end Radar.Maxwell
