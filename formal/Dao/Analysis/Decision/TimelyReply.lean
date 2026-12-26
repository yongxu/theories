import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A chance to correct the decision before commitment

**Main theorem.** `scarce`, `frequent`, and `overlap`: characterize the exact minimax error-rate threshold achievable by a binary randomized policy using a timely positive reply with rates bounded by `a` and `b`.

For one binary decision a check can arrive before the deadline. When
the extra action helps, a positive reply arrives with probability at
least a. When the action is unnecessary it arrives with probability at
most b. No news, a negative reply and late replies are pooled here.
No baseline prevalence, independence between need and arrival, or
perfect return channel is assumed. The guarantees on a and b are inputs.

The criterion is the larger of two conditional error rates, with equal
weights. Randomized policies are permitted. This is one explicitly chosen
criterion, not a prescription to randomize people's access to services.
-/

namespace Dao.Analysis.Decision.TimelyReply

/-- Probabilities of choosing the extra action without and with a positive
reply. These two numbers are all a binary randomized policy needs. -/
structure Rule where
  x : ℝ
  y : ℝ
  x₀ : 0 ≤ x
  x₁ : x ≤ 1
  y₀ : 0 ≤ y
  y₁ : y ≤ 1

def rate (r : Rule) (p : ℝ) : ℝ := (1 - p) * r.x + p * r.y

/-- Includes the extreme channel (a,b). -/
def protects (r : Rule) (a b t : ℝ) : Prop :=
  ∀ u v : ℝ, a ≤ u → u ≤ 1 → 0 ≤ v → v ≤ b →
    1 - rate r u ≤ t ∧ rate r v ≤ t

variable {a b t : ℝ}

private theorem monotone (r : Rule) (order : r.x ≤ r.y)
    {s u : ℝ} (le : s ≤ u) : rate r s ≤ rate r u := by
  unfold rate
  linarith only [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr order)]

private theorem enough (r : Rule) (order : r.x ≤ r.y)
    (miss : 1 - rate r a ≤ t) (extra : rate r b ≤ t) : protects r a b t :=
  fun _ _ au _ _ vb => ⟨(sub_le_sub_left (monotone r order au) 1).trans miss,
    (monotone r order vb).trans extra⟩

private theorem half (a b : ℝ) (t : ℝ) (le : 1/2 ≤ t) : ∃ r, protects r a b t := by
  let r : Rule := ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨r, enough r le_rfl ?_ ?_⟩ <;> dsimp [rate, r] <;> linarith

/-- If both situations may produce exactly the same reading, a fair
coin is minimax among policies restricted to that reading. -/
theorem overlap (ha : 0 ≤ a) (ha' : a ≤ 1) (h : a ≤ b) :
    (∃ r, protects r a b t) ↔ 1/2 ≤ t := by
  constructor
  · rintro ⟨r, ok⟩
    obtain ⟨miss, extra⟩ := ok a a le_rfl ha' ha h
    linarith
  · exact half a b t

/-- When a+b ≤ 1, act on a positive and randomize on its absence. -/
theorem scarce (hb : 0 ≤ b) (sep : b ≤ a) (small : a+b ≤ 1) :
    (∃ r, protects r a b t) ↔ (1-a)/(2-a-b) ≤ t := by
  have pos : 0 < 2-a-b := by linarith
  rw [div_le_iff₀ pos]
  constructor
  · rintro ⟨r, ok⟩
    obtain ⟨miss, extra⟩ := ok a b le_rfl (by linarith) hb le_rfl
    unfold rate at *
    linarith only [mul_le_mul_of_nonneg_left miss (show 0 ≤ 1-b by linarith),
      mul_le_mul_of_nonneg_left extra (show 0 ≤ 1-a by linarith),
      mul_nonneg (sub_nonneg.mpr sep) (sub_nonneg.mpr r.y₁)]
  · intro can
    have lo : 0 ≤ (1-a-b)/(2-a-b) := div_nonneg (by linarith) pos.le
    have hi : (1-a-b)/(2-a-b) ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
    let r : Rule := ⟨_, 1, lo, hi, zero_le_one, le_rfl⟩
    refine ⟨r, enough r hi ?_ ?_⟩ <;> dsimp [rate, r] <;> field_simp <;> linarith

/-- Frequent positive replies. Hold on silence; randomize on a positive. -/
theorem frequent (ha : a ≤ 1) (sep : b ≤ a) (large : 1 ≤ a+b) :
    (∃ r, protects r a b t) ↔ b/(a+b) ≤ t := by
  have pos : 0 < a+b := by linarith
  rw [div_le_iff₀ pos]
  constructor
  · rintro ⟨r, ok⟩
    obtain ⟨miss, extra⟩ := ok a b le_rfl ha (by linarith) le_rfl
    unfold rate at *
    linarith only [mul_le_mul_of_nonneg_left miss (show 0 ≤ b by linarith),
      mul_le_mul_of_nonneg_left extra (show 0 ≤ a by linarith),
      mul_nonneg (sub_nonneg.mpr sep) r.x₀]
  · intro can
    have lo : 0 ≤ 1/(a+b) := div_nonneg zero_le_one pos.le
    have hi : 1/(a+b) ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
    let r : Rule := ⟨0, _, le_rfl, zero_le_one, lo, hi⟩
    refine ⟨r, enough r lo ?_ ?_⟩ <;> dsimp [rate, r] <;> field_simp <;> linarith

/-- Two competing explanations of silence. Only the current silence is
conditioned on. The numbers are from COGNITION-AND-PAIN.zh.md, not estimates.
Treat the latent fault as the condition in which an extra action is useful.
This extra modeling assumption is not part of the report model. -/
def error (r : Rule) (u v prior : ℝ) : ℝ :=
  prior * (1 - rate r u) + (1 - prior) * rate r v

def both (r : Rule) (u v t : ℝ) : Prop :=
  error r u v (1/21) ≤ t ∧ error r u v (16/21) ≤ t

/-- A signal arriving after the choice cannot change this decision.
The same bound holds when a positive is never delivered in time. -/
theorem late : (∃ r, both r 0 0 t) ↔ 1/2 ≤ t := by
  constructor
  · rintro ⟨r, lo, hi⟩
    unfold error rate at lo hi
    linarith only [lo, hi]
  · intro h
    refine ⟨⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by norm_num⟩, ?_, ?_⟩ <;>
      dsimp [error, rate] <;> linarith

/-- An imperfect timely return. Even if we know that one of the two priors
is correct, the bound here is as sharp as for arbitrary prevalence. -/
theorem early :
    (∃ r, ∀ u v : ℝ, 3/5 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1/10 → both r u v t) ↔
      4/13 ≤ t := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨lo, hi⟩ := h (3/5) (1/10) le_rfl (by norm_num) (by norm_num) le_rfl
    unfold error rate at lo hi
    linarith only [lo, hi, r.y₁]
  · intro bound
    obtain ⟨r, h⟩ := (scarce (a := 3/5) (b := 1/10) (t := t)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num; linarith)
    refine ⟨r, fun u v hu hu' hv hv' => ?_⟩
    obtain ⟨miss, extra⟩ := h u v hu hu' hv hv'
    constructor <;> unfold error <;> linarith only [miss, extra]

/-! A separate comparison under *one* expected-payoff rule and the same
subjective probabilities for both objectives. All quantities below are
conditional on the initial silence, before buying access to the reply.
The numerical bounds are hypothetical inputs, not estimated probabilities.
The cost of acting is charged exactly once. -/

/-- Positive reply probability. g₀ and g₁ below are the joint contributions
of the two replies to the gross expected private return of always acting.
Dependence between private return, need and reply is allowed. -/
def positive (p u v : ℝ) := p * u + (1-p) * v

def privateNet (r : Rule) (p u v g₀ g₁ : ℝ) : ℝ :=
  r.x * (g₀ - (1 - positive p u v)) + r.y * (g₁ - positive p u v)

/-- Each potential observation has mass greater than the whole private
benefit budget. Even a free reply cannot improve on abstention. -/
theorem noPrivateGain {p u v g₀ g₁ : ℝ} (r : Rule)
    (pl : 1/21 ≤ p) (ph : p ≤ 16/21) (ul : 3/5 ≤ u) (uh : u ≤ 1)
    (vl : 0 ≤ v) (vh : v ≤ 1/10)
    (g0 : 0 ≤ g₀) (g1 : 0 ≤ g₁) (cap : g₀ + g₁ ≤ 1/100) :
    privateNet r p u v g₀ g₁ ≤ 0 := by
  have pp : 0 ≤ p := by linarith
  have pc : 0 ≤ 1-p := by linarith
  have lo : 1/35 ≤ positive p u v := by
    unfold positive
    linarith only [pl, mul_le_mul_of_nonneg_left ul pp, mul_nonneg pc vl]
  have hi : positive p u v ≤ 11/14 := by
    unfold positive
    linarith only [ph, mul_le_mul_of_nonneg_left uh pp, mul_le_mul_of_nonneg_left vh pc]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos r.x₀ (by linarith))
    (mul_nonpos_of_nonneg_of_nonpos r.y₀ (by linarith))

/-- Add two units for an effective intervention. Before seeing the bit,
the best expected return is the larger of zero and the return of always
acting. Even after a fee of 1/10, acting only on a positive beats both
throughout the interval. The added valuation is supplied, not learned. -/
theorem matters {p u v g₀ g₁ : ℝ}
    (pl : 2/5 ≤ p) (ph : p ≤ 3/5) (ul : 3/5 ≤ u) (vh : v ≤ 1/10)
    (g1 : 0 ≤ g₁) (cap : g₀ + g₁ ≤ 1/100) :
    max 0 (g₀ + g₁ + 2*p - 1) < g₁ + 2*p*u - positive p u v - 1/10 := by
  have yes := mul_le_mul_of_nonneg_left ul (show 0 ≤ p by linarith)
  have no := mul_le_mul_of_nonneg_left vh (show 0 ≤ 1-p by linarith)
  unfold positive
  exact max_lt (by linarith) (by linarith)

end Dao.Analysis.Decision.TimelyReply
