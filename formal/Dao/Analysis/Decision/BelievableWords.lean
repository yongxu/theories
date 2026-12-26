import Dao.Analysis.Decision.InformationGap
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# How many words for an amount can still be believed

**Main theorem.** `believableIff`: for positive miss share `d` and nonnegative push gain `g`, `N` believable interval words exist iff `g * (N * (N - 1)) < d`.

A speaker knows a point `s` in `[0,1]`. A listener hears one word and answers with a number `a`.
The speaker bears a share `d` of the listener's squared miss, and gains `g` for each unit by which
the listener is pushed up. `d` may be any positive number; only `g/d` matters for the words. When
`g` is not zero, the speaker has a reason to move the listener. How many different words can still
be believed, and what survives?

A set of words is believable when both sides do their best: no other word serves the speaker better,
and no other answer serves the listener better. The speaker's side is asked only inside each
interval. That both words are best at a cut then follows (`bestAtCuts`).

What is proved. Here `d > 0`:

* the speaker does best when the answer is `s + g/(2d)`;
* each answer is the middle of its interval, and each interval is `2g/d` wider than the one before;
* for `g ≥ 0` and `N ≥ 1`, `N` believable words exist exactly when `g N(N-1) < d`;
* `N` believable words leave a mean squared miss of `1/(12 N²) + (g/d)² (N²-1)/12`;
* between two given answers, a comparison is spoiled by a difference between the two pushes or
  between the two shares, and by nothing else (`comparison`, `evenShares`, `unevenSharesBend`);
* a message from `N` words loses at least what a finite source tells about a target, less `log N`.

Limits. Points are equally likely on `[0,1]`. The words cut the line into intervals by assumption.
When `g ≠ 0`, Crawford and Sobel show that every stable outcome gives the same answers as such a
cut. That is not proved here. When `g = 0` the speaker can also just name the point, and that is not
covered. Words that get the same answer count as one. Saying nothing useful is always also stable,
so the theorem says how many words can stay believable, not that they will.

The comparison is one choice of the speaker between two given answers, not a full game. The two
answers are swaps of each other, and nothing here says that they are best for the listener. The two
matters simply add. The last item is about finite sources and shares only the word count with the
rest.

Credit: Crawford and Sobel (1982) for the game; Chakraborty and Harbaugh (2007) for comparisons. The
bound on the number of words, and that both sides do their best at such cuts, were first formalised
in this project before v1.0 (tag `archive/v1-final`, `MultiLevelCodes.DynamicsTheory`).
-/

namespace Dao.Analysis.Decision.BelievableWords

open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.Coding
open Dao.Analysis.Decision.InformationGap

/-- **What the speaker gets when the point is `s` and the listener answers `a`.** `d` is the share
of the listener's miss that the speaker bears, and `g` is the gain per unit of push. -/
def speaker (d g s a : ℝ) : ℝ := -d * (a - s) ^ 2 + g * a

/-- **The speaker does best when the answer is `s + g / (2d)`.** This holds when `d > 0`. The square
is zero there, and the rest does not depend on the answer. -/
theorem wishedAct {d : ℝ} (hd : 0 < d) (g s a : ℝ) :
    speaker d g s a = -d * (a - (s + g / (2 * d))) ^ 2 + (g * s + g ^ 2 / (4 * d)) := by
  unfold speaker
  field_simp
  ring

/-- **`N` words are believable when each side does its best.** The points `x` cut `[0,1]` into `N`
intervals, and `a i` is the answer to word `i`. No other word gives the speaker more, and no other
answer gives the listener a smaller total squared miss on the interval. -/
structure Believable (d g : ℝ) (N : ℕ) (x a : ℕ → ℝ) : Prop where
  start : x 0 = 0
  stop : x N = 1
  apart : ∀ i, i < N → x i < x (i + 1)
  speakerBest : ∀ i, i < N → ∀ s, x i < s → s < x (i + 1) → ∀ j, j < N →
    speaker d g s (a j) ≤ speaker d g s (a i)
  listenerBest : ∀ i, i < N → ∀ b : ℝ,
    ∫ s in x i..x (i + 1), (a i - s) ^ 2 ≤ ∫ s in x i..x (i + 1), (b - s) ^ 2

/-- There is at least one word, since the first cut is `0` and the last is `1`. -/
private theorem someWord {d g : ℝ} {N : ℕ} {x a : ℕ → ℝ} (h : Believable d g N x a) : 0 < N := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  exact zero_ne_one (h.start.symm.trans h.stop)

/-- **At a cut the word on either side is still best for the speaker.** What the speaker gets is
continuous in the point, so what holds inside an interval holds at its ends. -/
theorem bestAtCuts {d g : ℝ} {N : ℕ} {x a : ℕ → ℝ} (h : Believable d g N x a) {i j : ℕ} {s : ℝ}
    (hi : i < N) (h1 : x i ≤ s) (h2 : s ≤ x (i + 1)) (hj : j < N) :
    speaker d g s (a j) ≤ speaker d g s (a i) := by
  have hc (b : ℝ) : Continuous fun s => speaker d g s b := by unfold speaker; fun_prop
  refine le_on_closure (s := Set.Ioo (x i) (x (i + 1)))
    (fun s hs => h.speakerBest i hi s hs.1 hs.2 j hj) (hc _).continuousOn (hc _).continuousOn ?_
  rw [closure_Ioo (h.apart i hi).ne]
  exact ⟨h1, h2⟩

/-- The squared miss on an interval: a part from missing the middle, and a part from the width. -/
private theorem intervalMiss (b u v : ℝ) :
    ∫ s in u..v, (b - s) ^ 2 = (v - u) * ((u + v) / 2 - b) ^ 2 + (v - u) ^ 3 / 12 := by
  rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => t ^ 2), integral_pow]
  push_cast
  ring

/-- **Each answer is the middle of its interval.** This follows from the listener's side. -/
theorem answersAreMiddles {d g : ℝ} {N : ℕ} {x a : ℕ → ℝ} (h : Believable d g N x a) :
    ∀ i, i < N → a i = (x i + x (i + 1)) / 2 := by
  intro i hi
  have hw : 0 < x (i + 1) - x i := sub_pos.mpr (h.apart i hi)
  have hb := h.listenerBest i hi ((x i + x (i + 1)) / 2)
  rw [intervalMiss, intervalMiss, sub_self] at hb
  have h1 : (x (i + 1) - x i) * ((x i + x (i + 1)) / 2 - a i) ^ 2 ≤ 0 := by linarith
  have h2 : ((x i + x (i + 1)) / 2 - a i) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h1 hw) (sq_nonneg _)
  have h3 := pow_eq_zero_iff two_ne_zero |>.mp h2
  linarith

/-- **Each interval is `2g/d` wider than the one before.** This holds when `d > 0`. At a cut both
words are best for the speaker, so the speaker is indifferent there. -/
theorem nextWidth {d g : ℝ} (hd : 0 < d) {N : ℕ} {x a : ℕ → ℝ} (h : Believable d g N x a)
    (i : ℕ) (hi : i + 1 < N) :
    x (i + 2) - x (i + 1) = x (i + 1) - x i + 2 * g / d := by
  have hab := h.apart i (by omega)
  have hbc : x (i + 1) < x (i + 2) := h.apart (i + 1) hi
  have h01 := bestAtCuts h (by omega) hab.le le_rfl hi
  have h10 := bestAtCuts h hi le_rfl hbc.le (show i < N by omega)
  have he := le_antisymm h10 h01
  rw [answersAreMiddles h i (by omega), answersAreMiddles h (i + 1) hi,
    show i + 1 + 1 = i + 2 from rfl] at he
  unfold speaker at he
  have hs : 0 < x (i + 2) - x i := by linarith
  have h1 : (x (i + 2) - x i) *
      (d * ((x (i + 2) - x (i + 1)) - (x (i + 1) - x i)) - 2 * g) = 0 := by
    linear_combination 4 * he
  have h2 := (mul_eq_zero.mp h1).resolve_left hs.ne'
  field_simp
  linarith

/-- **The widths and the cut points are fixed by the first width.** This holds when `d > 0`. -/
theorem cutsAt {d g : ℝ} (hd : 0 < d) {N : ℕ} {x a : ℕ → ℝ} (h : Believable d g N x a) :
    ∀ i, i < N → x (i + 1) - x i = x 1 + 2 * g / d * i ∧
      x i = i * x 1 + g / d * (i * (i - 1)) := by
  intro i
  induction i with
  | zero => intro _; simp [h.start]
  | succ i ih =>
    intro hi
    obtain ⟨hw, hx⟩ := ih (by omega)
    have hn := nextWidth hd h i hi
    push_cast
    constructor
    · rw [show i + 1 + 1 = i + 2 from rfl, hn, hw]
      ring
    · have : x (i + 1) = x i + (x 1 + 2 * g / d * i) := by linarith
      rw [this, hx]
      ring

/-- The last cut is `1`, which ties the first width to the number of words. -/
private theorem firstWidth {d g : ℝ} (hd : 0 < d) {m : ℕ} {x a : ℕ → ℝ}
    (h : Believable d g (m + 1) x a) : ((m : ℝ) + 1) * x 1 = 1 - g / d * ((m + 1) * m) := by
  obtain ⟨hw, hx⟩ := cutsAt hd h m (by omega)
  have hstop := h.stop
  have e : x (m + 1) = x m + (x 1 + 2 * g / d * m) := by linarith
  rw [e, hx] at hstop
  have r : (m : ℝ) * x 1 + g / d * (m * (m - 1)) + (x 1 + 2 * g / d * m) =
      (m + 1) * x 1 + g / d * ((m + 1) * m) := by ring
  linarith

/-- Cuts whose widths grow by `2g/d` give believable words, with the middles as answers. -/
private theorem buildWords {d g w : ℝ} (hd : 0 < d) (hg : 0 ≤ g) (hw : 0 < w) {N : ℕ}
    {x a : ℕ → ℝ} (hx : ∀ n : ℕ, x n = n * w + g / d * (n * (n - 1)))
    (ha : ∀ n, a n = (x n + x (n + 1)) / 2) (hstop : x N = 1) : Believable d g N x a := by
  have hgd : 0 ≤ g / d := div_nonneg hg hd.le
  have hstep : ∀ n : ℕ, x (n + 1) - x n = w + 2 * (g / d) * n := by
    intro n
    rw [hx, hx]
    push_cast
    ring
  have hlt : ∀ n, x n < x (n + 1) := by
    intro n
    have : 0 ≤ 2 * (g / d) * n := mul_nonneg (by linarith) (Nat.cast_nonneg n)
    linarith [hstep n]
  have hmono : Monotone a := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [ha, ha]
    linarith [hlt n, hlt (n + 1)]
  -- Halfway between two neighbouring answers lies `g/(2d)` above the cut between them.
  have hmid : ∀ n, (a n + a (n + 1)) / 2 = x (n + 1) + g / (2 * d) := by
    intro n
    rw [ha, ha, hx, hx, hx]
    push_cast
    ring
  have hdiff : ∀ s p q : ℝ, speaker d g s p - speaker d g s q =
      (q - p) * (2 * d * ((p + q) / 2 - (s + g / (2 * d)))) := by
    intro s p q
    rw [wishedAct hd, wishedAct hd]
    ring
  refine ⟨by simp [hx], hstop, fun n _ => hlt n, ?_, ?_⟩
  · intro i _ s hlo hhi j _
    have key : 0 ≤ (a j - a i) * (2 * d * ((a i + a j) / 2 - (s + g / (2 * d)))) := by
      rcases lt_trichotomy i j with hij | rfl | hji
      · have h1 : a (i + 1) ≤ a j := hmono hij
        refine mul_nonneg (sub_nonneg.mpr (hmono hij.le)) (mul_nonneg (by linarith) ?_)
        linarith [hmid i]
      · simp
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
        have h1 : a j ≤ a k := hmono (Nat.le_of_lt_succ hji)
        refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hmono hji.le))
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) ?_)
        linarith [hmid k]
    linarith [hdiff s (a i) (a j)]
  · intro i _ b
    rw [intervalMiss, intervalMiss, ha, sub_self]
    have : 0 ≤ (x (i + 1) - x i) * ((x i + x (i + 1)) / 2 - b) ^ 2 :=
      mul_nonneg (sub_nonneg.mpr (hlt i).le) (sq_nonneg _)
    linarith

/-- **`N` words can be believed exactly when `g N(N-1) < d`.** This holds for `d > 0`, `g ≥ 0` and
`N > 0`. The share borne must outweigh the gain from a push `N(N-1)` times over. -/
theorem believableIff {d g : ℝ} (hd : 0 < d) (hg : 0 ≤ g) {N : ℕ} (hN : 0 < N) :
    (∃ x a, Believable d g N x a) ↔ g * (N * (N - 1)) < d := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · rintro ⟨x, a, h⟩
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have h0 : 0 < x 1 := by
      have := h.apart 0 (by omega)
      rwa [h.start] at this
    have h1 := firstWidth hd h
    have h2 : g / d * ((m + 1) * m) < 1 := by
      have : 0 < ((m : ℝ) + 1) * x 1 := mul_pos (by positivity) h0
      linarith
    rw [div_mul_eq_mul_div, div_lt_one hd] at h2
    push_cast
    calc g * ((m + 1) * (m + 1 - 1)) = g * ((m + 1) * m) := by ring
      _ < d := h2
  · intro hlt
    have hw : 0 < (1 - g / d * (N * (N - 1))) / N := by
      refine div_pos ?_ hN'
      rw [div_mul_eq_mul_div, sub_pos, div_lt_one hd]
      exact hlt
    let x : ℕ → ℝ := fun n =>
      n * ((1 - g / d * (N * (N - 1))) / N) + g / d * (n * (n - 1))
    refine ⟨x, fun n => (x n + x (n + 1)) / 2,
      buildWords hd hg hw (fun _ => rfl) (fun _ => rfl) ?_⟩
    simp only [x]
    field_simp
    ring

/-- **A gain of at least half the share borne leaves one word.** This holds for `d > 0` and
`d ≤ 2g`. One word says nothing. -/
theorem contentionSilences {d g : ℝ} (hd : 0 < d) (hc : d ≤ 2 * g) {N : ℕ}
    {x a : ℕ → ℝ} (h : Believable d g N x a) : N = 1 := by
  have hN := someWord h
  have hg : 0 ≤ g := by linarith
  have hlt := (believableIff hd hg hN).mp ⟨x, a, h⟩
  by_contra hne
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
  have : (2 : ℝ) ≤ N * (N - 1) := by nlinarith
  nlinarith

/-- **With no gain from a push, any finite number of words can be believed.** This holds for
`d > 0` and `N > 0`. -/
theorem anyNumberWithoutPush {d : ℝ} (hd : 0 < d) {N : ℕ} (hN : 0 < N) :
    ∃ x a, Believable d 0 N x a :=
  (believableIff hd le_rfl hN).mpr (by simpa using hd)

private theorem sumCubes (a c : ℝ) : ∀ n : ℕ, ∑ i ∈ Finset.range n, (a + 2 * c * i) ^ 3 =
    n * a ^ 3 + 3 * a ^ 2 * c * (n * (n - 1)) + 2 * a * c ^ 2 * (n * (n - 1) * (2 * n - 1)) +
      2 * c ^ 3 * (n * (n - 1)) ^ 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- **The mean squared miss left by `N` believable words is `1/(12 N²) + (g/d)² (N²-1)/12`.** This
holds when `d > 0`. -/
theorem missOfWords {d g : ℝ} (hd : 0 < d) {N : ℕ} {x a : ℕ → ℝ} (h : Believable d g N x a) :
    ∑ i ∈ Finset.range N, ∫ s in x i..x (i + 1), (a i - s) ^ 2 =
      1 / (12 * (N : ℝ) ^ 2) + (g / d) ^ 2 * ((N : ℝ) ^ 2 - 1) / 12 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr (someWord h)
  have hw : ∀ i ∈ Finset.range (m + 1), ∫ s in x i..x (i + 1), (a i - s) ^ 2 =
      (x 1 + 2 * (g / d) * i) ^ 3 / 12 := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [intervalMiss, answersAreMiddles h i hi', sub_self, (cutsAt hd h i hi').1]
    ring
  rw [Finset.sum_congr rfl hw, ← Finset.sum_div, sumCubes]
  have h1 := firstWidth hd h
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  generalize g / d = c at h1 ⊢
  have h2 : x 1 = 1 / ((m : ℝ) + 1) - c * m := by
    field_simp
    linarith
  rw [h2]
  field_simp
  ring

/-- **What the speaker gets on two matters at once.** `d₁` and `d₂` are the shares borne on the first
matter and on the second, and `g₁` and `g₂` the gains per unit of push. -/
def speaker₂ (d₁ d₂ g₁ g₂ s₁ s₂ a₁ a₂ : ℝ) : ℝ := speaker d₁ g₁ s₁ a₁ + speaker d₂ g₂ s₂ a₂

/-- **What a comparison between two matters turns on.** The listener answers `(p, q)` to "the first is
larger" and `(q, p)` to "the second is larger", with `q < p`. Measure both points from the middle of
the two answers and weigh each by the share borne on it. The speaker does at least as well with "the
first is larger" exactly when the second, so weighed, is above the first by at most half the
difference of the pushes. An equal push on both matters drops out. -/
theorem comparison {p q : ℝ} (hpq : q < p) (d₁ d₂ g₁ g₂ s₁ s₂ : ℝ) :
    speaker₂ d₁ d₂ g₁ g₂ s₁ s₂ q p ≤ speaker₂ d₁ d₂ g₁ g₂ s₁ s₂ p q ↔
      d₂ * (s₂ - (p + q) / 2) ≤ d₁ * (s₁ - (p + q) / 2) + (g₁ - g₂) / 2 := by
  have e : speaker₂ d₁ d₂ g₁ g₂ s₁ s₂ p q - speaker₂ d₁ d₂ g₁ g₂ s₁ s₂ q p =
      (p - q) * 2 * (d₁ * (s₁ - (p + q) / 2) + (g₁ - g₂) / 2 - d₂ * (s₂ - (p + q) / 2)) := by
    unfold speaker₂ speaker
    ring
  have hp : 0 < (p - q) * 2 := mul_pos (sub_pos.mpr hpq) two_pos
  rw [← sub_nonneg, e, mul_nonneg_iff_of_pos_left hp, sub_nonneg]

/-- **With equal shares, only the difference of the two pushes moves the comparison**, by that
difference over twice the share `d > 0`. -/
theorem evenShares {d p q : ℝ} (hd : 0 < d) (hpq : q < p) (g₁ g₂ s₁ s₂ : ℝ) :
    speaker₂ d d g₁ g₂ s₁ s₂ q p ≤ speaker₂ d d g₁ g₂ s₁ s₂ p q ↔
      s₂ - s₁ ≤ (g₁ - g₂) / (2 * d) := by
  rw [comparison hpq, le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> linarith

/-- **An even push of any strength leaves the comparison true.** The speaker does at least as
well by saying "the first is larger" exactly when it is at least as large. This holds for `q < p`
and `d > 0`, with the same share `d` on both matters. -/
theorem relationOutlivesAmount {d p q : ℝ} (hd : 0 < d) (hpq : q < p) (g s₁ s₂ : ℝ) :
    speaker₂ d d g g s₁ s₂ q p ≤ speaker₂ d d g g s₁ s₂ p q ↔ s₂ ≤ s₁ := by
  rw [evenShares hd hpq]
  simp

/-- **With unequal shares the comparison bends even without a push.** If the speaker bears more on the
first matter, there are points, as near as you like to the middle of the two answers, where the
second is larger and the speaker still does better by saying that the first is. An equal push `g`,
large or zero, makes no difference. -/
theorem unevenSharesBend {d₁ d₂ p q : ℝ} (h₂ : 0 < d₂) (more : d₂ < d₁) (hpq : q < p) (g : ℝ)
    {near : ℝ} (hn : 0 < near) :
    ∃ s₁ s₂, s₁ < s₂ ∧ (p + q) / 2 < s₁ ∧ s₂ < (p + q) / 2 + near ∧
      speaker₂ d₁ d₂ g g s₁ s₂ q p < speaker₂ d₁ d₂ g g s₁ s₂ p q := by
  have h₁ : 0 < d₁ := h₂.trans more
  have ht : 0 < near / (2 * d₁) := by positivity
  have hm : near / (2 * d₁) * d₁ = near / 2 := by field_simp
  generalize near / (2 * d₁) = t at ht hm
  have k₂ : 0 < t * d₂ := mul_pos ht h₂
  have k : t * d₂ < t * d₁ := mul_lt_mul_of_pos_left more ht
  refine ⟨(p + q) / 2 + t * d₂, (p + q) / 2 + (t * d₁ + t * d₂) / 2, by linarith, by linarith,
    by linarith, ?_⟩
  have e : speaker₂ d₁ d₂ g g ((p + q) / 2 + t * d₂) ((p + q) / 2 + (t * d₁ + t * d₂) / 2) p q -
      speaker₂ d₁ d₂ g g ((p + q) / 2 + t * d₂) ((p + q) / 2 + (t * d₁ + t * d₂) / 2) q p =
        (p - q) * (d₂ * (t * d₁ - t * d₂)) := by
    unfold speaker₂ speaker
    ring
  have : 0 < (p - q) * (d₂ * (t * d₁ - t * d₂)) :=
    mul_pos (sub_pos.mpr hpq) (mul_pos h₂ (sub_pos.mpr k))
  linarith

/-- **`N` words lose at least what the source tells about the target, less `log N`.** Amounts are in
nats. This says something only when the source tells more than `log N`. The source and the target
are finite. This holds for every prior, every target law and every message channel. -/
theorem fewWordsLeaveAGap {X Z : Type*} [Fintype X] [Fintype Z] {N : ℕ} (μ : FinDist X)
    (P : FinKernel X Z) (K : FinKernel X (Fin N)) :
    mutualInfo (jointOfKernel μ P) - Real.log N ≤ gap μ P K := by
  rw [gapEqInformationLoss]
  set J := jointOfKernel (pushKernel K μ) (posterior μ P K)
  have h := mutualInfoEqSubCondEntropy J
  have h1 := condEntropyNonneg J
  have h2 := shannonEntropyLeLogCard (pushKernel K μ)
  rw [margFstJointOfKernel] at h
  rw [Fintype.card_fin] at h2
  linarith

end Dao.Analysis.Decision.BelievableWords
