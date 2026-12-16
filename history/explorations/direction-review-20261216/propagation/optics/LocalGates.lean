import MovingStation
import LobeComparison
import FlashPair

/-! A moving experiment with both gates visible to any local
observer. Changing either instrument by an arbitrary positive gain and
offset cannot change the conclusion. -/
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

theorem both_flashes (h : Continuous M) (z : ∀ s, M s ≠ 0 ↔ LitTime s)
    {a c : ℝ} (b d : ℝ) (i : 0 < a) (j : 0 < c) :
    0 < contrast (units a b (totalTo (atRest M))) (units c d (totalTo (aboard M)))
      (1/3) (2/3) := by
  rw [contrast_sign _ _ _ _ _ _ i j]
  apply strict_signal (smooth_rest h) (smooth_aboard h)
  · intro y k
    have p : 0 < y := k.elim (fun t => t.1) (fun t => by linarith [t.1])
    rw [atRest,aboard,max_eq_left p.le,mul_div_cancel₀ _ (by linarith : 2+y ≠ 0)]
  intro y k
  exact div_pos (abs_pos.mpr ((z y).mpr k)) (add_pos_of_pos_of_nonneg zero_lt_two (le_max_right _ _))

variable [FiniteDimensional ℝ V]

theorem visible (l : Plane g e p) (h : Admissible g r) (d : Differentiable ℝ M)
    (t' : 0 < t) (time : g.tensor v v = 1) (future : 0 < v.1) :
    0 < energy g r (train g e p M) (event e s t) v ↔ M s ≠ 0 := by
  have a := (train_open l h d s t').1
  have n : 0 < g.tensor (ray (event e s t)) v := by
    rw [event_ray e (plane_unit l.pp) t',Metric.tensor_apply,one_mul]
    rw [Metric.tensor_apply,g.square] at time
    have u : ‖v.2‖ < v.1 := by nlinarith [norm_nonneg v.2]
    exact sub_pos.mpr ((g.cauchy_unit l.pp _).trans_lt u)
  have k := a.here.1.1
  have w := div_pos k n
  have j := converted (v := v) a w (by field_simp)
  rw [envelope l M s t'] at j
  rw [← Real.sqrt_pos,← mul_pos_iff_of_pos_left w,j,div_pos_iff_of_pos_right k,
    div_pos_iff_of_pos_right t',abs_pos]

def LocalGates (g : Metric V) (e p : V) (M : ℝ → ℝ) :=
  (∀ s t, 0 < t → ∀ v : W, g.tensor v v = 1 → 0 < v.1 →
    (0 < energy g (fun _ => 1) (train g e p M) (event e s t) v ↔ LitTime s)) ∧
  Between g (fun _ => 1) (train g e p M) e (fun _ => 1) cruise ∧
  Passage g (fun _ => 1) (train g e p M) e (fun _ => 1) (fun s => 1*s) (totalTo (atRest M)) ∧
  Passage g (fun _ => 1) (train g e p M) e cruise (fun s => Real.sqrt 3*s) (totalTo (aboard M)) ∧
  ∀ a b c d : ℝ, 0 < a → 0 < c →
    0 < contrast (units a b (totalTo (atRest M))) (units c d (totalTo (aboard M))) (1/3) (2/3)

theorem local_gates (l : Plane g e p) (rank : Module.finrank ℝ (W) = 4)
    (d : Differentiable ℝ M) (f : ∀ s, M s ≠ 0 ↔ LitTime s) : LocalGates g e p M :=
  ⟨fun s _ j _ k i => (visible l (static g rank) d j k i).trans (f s),
    joined l (static g rank) d (fun _ _ => zero_lt_one) (fun _ i => away i),
    resting l rank d,moving l rank d,fun _ b _ m => both_flashes d.continuous f b m⟩

open Relay.Lattice

omit [FiniteDimensional ℝ V] in
theorem attained_gates : ∃ e p, LocalGates (euclidean 3) e p blink := by
  obtain ⟨e,p,d⟩ := pick_plane (euclidean 3) (by simp [E])
  exact ⟨_,_,local_gates d (by simp [E]) blink_diff blink_on⟩

end Cone
end
end Radar.Maxwell
