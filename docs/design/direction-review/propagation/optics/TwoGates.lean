import Passage

/-! A comparison using only local readings in arbitrary affine
counter units. Two flashes can be delimited by a dark interval.
Matching the physical channel is a separate requirement. -/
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

def Early (M : ℝ → ℝ) (s : ℝ) := M s - M 0
def Late (M : ℝ → ℝ) (u : ℝ) := M 1 - M u

def contrast (M N : ℝ → ℝ) (s u : ℝ) :=
  Late M u * Early N s - Early M s * Late N u

def units (a b : ℝ) (M : ℝ → ℝ) (t : ℝ) := a * M t + b

theorem rescaled (M N : ℝ → ℝ) (s u a b c d : ℝ) :
    contrast (units a b M) (units c d N) s u = a * c * contrast M N s u := by
  unfold contrast Late Early units
  ring

theorem contrast_sign (M N : ℝ → ℝ) (s u : ℝ) {a c : ℝ} (b d : ℝ)
    (m : 0 < a) (n : 0 < c) :
    0 < contrast (units a b M) (units c d N) s u ↔ 0 < contrast M N s u := by
  rw [rescaled,mul_pos_iff_of_pos_left (mul_pos m n)]

theorem common_rate (m : ContinuousOn M (Icc 0 1)) (n : ContinuousOn N (Icc 0 1))
    (v : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (M-N) 0 s) (i : s ∈ Icc 0 1) :
    Early M s = Early N s := by
  rcases i.1.eq_or_lt with h|h
  · simp [Early,← h]
  obtain ⟨t,_,d⟩ := exists_hasDerivAt_eq_slope (M-N) (fun _ => 0) h
    ((m.sub n).mono (Icc_subset_Icc_right i.2))
    (fun z a => v _ ⟨a.1,a.2.trans_le i.2⟩)
  have e := (div_eq_zero_iff.mp d.symm).resolve_right (sub_pos.mpr h).ne'
  simp only [Pi.sub_apply] at e
  unfold Early
  linarith

theorem no_contrast (m : ∀ z ∈ Icc (0:ℝ) 1, Early M z = Early N z)
    (i : s ∈ Icc 0 1) (j : u ∈ Icc 0 1) : contrast M N s u = 0 := by
  have a := m _ j
  have b := m 1 (right_mem_Icc.mpr zero_le_one)
  have z : Late M u = Late N u := by unfold Late; unfold Early at a b; linarith
  rw [contrast,z,m _ i,mul_comm,sub_self]

end Cone
end
end Radar.Maxwell
