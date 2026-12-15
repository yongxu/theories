import EchoExpansion

/-! Compare two sends t and y. Swapping the order of
a charged response and its rescaling cancels the unknown
quartic term. A strict interval of second sends works. -/
namespace Radar.Radiation.Signal
noncomputable section
open Filter Topology Set Maxwell LinearMap Optics.Extra
open scoped ContDiff

namespace Expansion

variable {F : ℝ → ℝ} {s C M t : ℝ}

def Room (s M δ : ℝ) := 0 < s*δ ∧ 0 < s*(s*M*(M-1)-δ)

theorem room (d : s^2 = 1) (i : 1 < M) :
    ∃ x y, x < y ∧ Room s M x ∧ Room s M y := by
  have u := mul_pos (one_pos.trans i) (sub_pos.mpr i)
  refine ⟨s*M*(M-1)/2-M*(M-1)/4,s*M*(M-1)/2+M*(M-1)/4,?_,?_⟩
  · linarith
  rcases sq_eq_one_iff.mp d with rfl|rfl <;> unfold Room <;>
    constructor <;> constructor <;> linarith

theorem difference (s C M δ : ℝ) :
    finalTerm (1+s) C 1 M 0 - finalTerm (1+s) C M 1 δ =
      s*M*(M-1)-δ := by
  unfold finalTerm
  ring

variable (h : Tendsto (err (1+s) F) (𝓝[>] 0) (𝓝 C))
include h

theorem swap_response (i : 1 < M) (δ : ℝ)
    (j : 0 < s*(s*M*(M-1)-δ)) : ∀ᶠ t in 𝓝[>] 0,
    0 < s*(F (M*F t) - M*F (step F M δ t)) := by
  have a := one_pos.trans i
  have k := ((mix_limit h 0 one_pos a).sub (mix_limit h δ a one_pos)).const_mul s
  rw [difference] at k
  filter_upwards [k.eventually (lt_mem_nhds j),self_mem_nhdsWithin,
    (step_limit h 0 one_pos).eventually self_mem_nhdsWithin,
    (step_limit h δ a).eventually self_mem_nhdsWithin] with t b u v w
  have r : 0 < t := u
  have l := expand (1+s) F 0 one_pos a r v
  have m := expand (1+s) F δ a one_pos r w
  rw [show step F 1 0 t = F t by simp [step]] at l
  rw [show step F M 0 (F t) = F (M*F t)/M by simp [step]] at l
  rw [show step F 1 0 (step F M δ t) = F (step F M δ t) by simp [step]] at m
  have e : s*(F (M*F t)-M*F (step F M δ t)) =
      s*(mix (1+s) F 1 M 0 t-mix (1+s) F M 1 δ t)*M*t^4 := by
    have n := (div_eq_iff a.ne').mp l
    rw [n,m]
    ring
  rw [e]
  exact mul_pos (mul_pos b a) (pow_pos r 4)

theorem both_orders (i : 1 < M) {δ : ℝ} (o : Room s M δ) : ∀ᶠ t in 𝓝[>] 0,
    0 < s*(M * step F M δ t - F (M*t)) ∧
    0 < s*(F (M*F t) - M*F (step F M δ t)) := by
  obtain ⟨w,j⟩ := o
  filter_upwards [self_mem_nhdsWithin,swap_response h i δ j] with t u b
  have a := one_pos.trans i
  refine ⟨?_,b⟩
  have e : s*(M*step F M δ t-F (M*t)) = s*δ*M*t^4 := by
    unfold step
    field_simp
    ring
  rw [e]
  exact mul_pos (mul_pos w a) (pow_pos (show 0 < t from u) 4)

theorem later (δ : ℝ) (i : 1 < M) : ∀ᶠ t in 𝓝[>] 0, t < step F M δ t := by
  have k := one_pos.trans i
  filter_upwards [self_mem_nhdsWithin,
    (rate_limit h δ k).eventually (lt_mem_nhds k)] with t j r
  have u : 0 < t := j
  rw [shift (1+s) F _ k u,rel,mul_add,mul_one]
  exact lt_add_of_pos_right _ (mul_pos u (mul_pos u r))

end Expansion
end
end Radar.Radiation.Signal
