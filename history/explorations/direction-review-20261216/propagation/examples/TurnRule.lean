import TurnThreshold
import TurnSign

/-! An integer rule for recognizing the sign. No
unknown real parameters occur in either comparison. Here D is
the dilation of one whole block. For each fixed D > 1, accepting
is safe early enough. Acceptance is guaranteed for D > 128. -/
namespace Radar.Radiation.Signal.Counting
noncomputable section
open Filter Topology Set Menu

variable {s D t u v a b ε : ℝ} {F : ℝ → ℝ} {i j k n : ℕ}

variable {p q r : ℕ}

def Good (s : ℝ) (p q r : ℕ) :=
  (p*r < q^2 ↔ s = 1) ∧ (q^2 < p*r ↔ s = -1)

theorem good (d : s^2 = 1) (h : 0 < s*((q:ℝ)^2-(p:ℝ)*r)) : Good s p q r := by
  unfold Good
  rcases sq_eq_one_iff.mp d with m|m
  · rw [m,one_mul,sub_pos] at h
    have v : p*r < q^2 := by exact_mod_cast h
    norm_num [m,v,v.not_gt]
  rw [m,neg_one_mul,neg_pos,sub_neg] at h
  have v : q^2 < p*r := by exact_mod_cast h
  norm_num [m,v,v.not_gt]

def Ready (F : ℝ → ℝ) (s t D : ℝ) :=
  (∃ p q r, Blocks F t D p q r) ∧
  (∀ p q r, Blocks F t D p q r →
    (128 < D → 64*q < p) ∧ (64*q < p → Good s p q r))

variable (d : s^2 = 1) (h : Tendsto (correctionAt F 1) (𝓝[>] 0) (𝓝 (1+s)))
include d h

theorem ready (o : 1 < D) : ∀ᶠ t in 𝓝[>] 0, Ready F s t D := by
  filter_upwards [self_mem_nhdsWithin,shots h o,long_enough o] with t i f b
  have l := (Real.log_pos o).le
  refine ⟨three_blocks d o i f,fun p q r k => ?_⟩
  have v := reading d o f k
  constructor
  · intro g
    exact_mod_cast v.upper d g l b
  intro u
  have k : 64*(q:ℝ) < p := by exact_mod_cast u
  have a := v.lower d o l b k
  exact good d (v.sign d a (enough a) (Nat.cast_nonneg q) k)

end
end Radar.Radiation.Signal.Counting
