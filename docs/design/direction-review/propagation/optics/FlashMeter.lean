import Flash

/-! An actual clock and a nonnegative local counter for a whole flash. -/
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

variable [FiniteDimensional ℝ V] (d : Plane g e p) (w : Admissible g r)
include d w

theorem fixed_passage {c : ℝ} (h : 0 < t) (m : 0 < c)
    (z : ∀ s, r (event e s t) = c) :
    Passage g r (flash g e p) e (fun _ => t) (fun s => c*s) (fun s => count s / (t*c)) := by
  refine ⟨fun _ _ => h, by fun_prop, by unfold count; fun_prop, fun s i => ?_⟩
  have j : c / r (event e s t) * g.tensor (ray (event e s t)) O = 1 := by
    rw [z,div_self m.ne',one_mul]
    simp [ray,Metric.tensor_apply]
  refine ⟨c,O,m,zero_lt_one,by simp [Metric.tensor_apply],?_,?_,?_⟩
  · unfold position
    rw [z,div_self m.ne',one_smul]
    simpa [event] using (((hasDerivAt_id' s).smul_const O).const_add (t • ((1,e):W)))
  · simpa using (hasDerivAt_id' s).const_mul c
  unfold position
  unfold flash
  rw [converted (train_open d w packet_diff s h).1 m j,z,envelope d packet s h,abs_of_pos (pulse_pos i)]
  convert (count_rate i).div_const (t*c) using 1
  ring

def Watch (g : Metric V) (r : W → ℝ) (F : W → (Op)) (e : V) (t a : ℝ) :=
  ∃ C M, Passage g r F e (fun _ => t) C M ∧ M 1 - M 0 = a

theorem total {c : ℝ} (h : 0 < t) (m : 0 < c) (z : ∀ s, r (event e s t) = c) :
    Watch g r (flash g e p) e t (1/30/(t*c)) := by
  refine ⟨_,_,fixed_passage d w h m z,?_⟩
  rw [← sub_div,count_total]

end Cone
end
end Radar.Maxwell
