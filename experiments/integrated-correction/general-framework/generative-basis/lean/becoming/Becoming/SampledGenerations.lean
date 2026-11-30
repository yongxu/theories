import Becoming.Drift
import Becoming.FreeEnergyCounting

/-!
# Sampled generations with weights read from the count

In a cohort of fixed size `N=M+1`, each new member is drawn with weights `P c,Q c` read from
the current count `c`. Of the total draw weight `(P c + Q c)^N`, the two pure outcomes have
weights `(P c)^N` and `(Q c)^N` (`varied_weight`). Two consequences follow.

* If both ends absorb, the mixed share from a mixed start at generation `k` is at most
  `((2^M-1)/2^M)^k` (`varied_vanishes`). From a pure start it is zero. The per-step escape
  bound uses `pow_add_le`. If only zero absorbs, a positive floor `δ/τ` on all-second draws
  bounds the share of cohorts still holding the first kind by `((τ-δ)/τ)^k` (`held_vanishes`). Both are cases
  of `vanishes_of_escape`. Argued: the size bound improves on the neutral bound of
  `Drift.varied_vanishes` from size three on and agrees at two.
* At size at least two, if each kind always has a positive share of the draw, bounded below by
  `v/T,u/T`, then at every positive horizon the mixed share is at least `2uv/T²` from every
  start (`varied_stays`, using `pow_add_ge`). Reading: absorption and persistent variation
  are two different consequences of the same one-generation partition.

Under `Whole`, scaling by `m c` gives the same whole `D` at every valid count. All share claims
assume `D > 0`. Reading: dividing history weights by `D^k` gives their probabilities for
independent draws within each generation. A common scaling exists for all weights, with positive
whole if all draw totals are positive (`whole_scaled`, `common_pos`). Counts as weights and
unit scaling recover `Drift.sampled` (`sampledBy_neutral`).

A pointwise one-step inequality for a reading gives a comparison between consecutive generations
and an iterated power bound (`sampledBy_step_le`, `sampledBy_step_ge`, `sampledBy_decays`,
`sampledBy_grows`). These carry the count, escape and tilt inequalities. In particular an
absorbing endpoint has nondecreasing share (`fixed_rises`, `lost_rises`). If both ends absorb
and the starting weights and scaling are positive, both ends retain positive weight (`ends_ge`).
`Drift.expected_ones` gives the chain's one-generation mean (`count_one`). If the listed
share is pointwise nondecreasing or nonincreasing, the sampled mean count moves in the
corresponding direction at every step (`count_rises_step`, `count_falls_step`).
The mixed-share floor and the affine mean use composition and constant readings. Under the
affine rule `T·S₁f=D·(lam·f+κ)`, with `T=lam+w` and positive `w,D`, the mean's signed
deviation from `κ/w` is its initial deviation times `(lam/T)^k` (`affine_mean`).

The selected specialization identifies the listed selection term at each current count
(`SampledFixation.sampled_selection_term`). Open here: an exponential one-generation fallback bound. The common arithmetic tactic rewrites using natural-number
equalities and matches summands and factors.
-/

namespace Becoming

namespace SampledGenerations

open Typicality

private theorem addHead {a x : Nat} (b : Nat) (h : a = x) : a + b = x + b := congrArg (· + b) h
private theorem addLast {b x : Nat} (a : Nat) (h : b = x) : a + b = x + a :=
  (Nat.add_comm a b).trans (congrArg (· + a) h)
private theorem addSkip {b x r : Nat} (a : Nat) (h : b = x + r) : a + b = x + (a + r) :=
  (congrArg (a + ·) h).trans (Nat.add_left_comm a x r)
private theorem addMatch {s x y r : Nat} (take : s = x + r) (rest : r = y) : s = x + y :=
  take.trans (congrArg (x + ·) rest)

private theorem mulHead {a x : Nat} (b : Nat) (h : a = x) : a * b = x * b := congrArg (· * b) h
private theorem mulLast {b x : Nat} (a : Nat) (h : b = x) : a * b = x * a :=
  (Nat.mul_comm a b).trans (congrArg (· * a) h)
private theorem mulSkip {b x r : Nat} (a : Nat) (h : b = x * r) : a * b = x * (a * r) :=
  (congrArg (a * ·) h).trans (mul_turn a x r)
private theorem mulMatch {s x y r : Nat} (take : s = x * r) (rest : r = y) : s = x * y :=
  take.trans (congrArg (x * ·) rest)

scoped syntax "sampled_ac" : tactic
scoped syntax "sampled_factor" : tactic
scoped syntax "sampled_summand" : tactic
macro_rules
  | `(tactic| sampled_factor) => `(tactic| first
    | (apply mulHead; rfl)
    | (apply mulLast; rfl)
    | (apply mulSkip; sampled_factor))
  | `(tactic| sampled_summand) => `(tactic| first
    | (apply addHead; sampled_ac)
    | (apply addLast; sampled_ac)
    | (apply addSkip; sampled_summand))
  | `(tactic| sampled_ac) => `(tactic| first
    | rfl
    | (apply mulMatch
       next => sampled_factor
       next => sampled_ac)
    | (apply addMatch
       next => sampled_summand
       next => sampled_ac))

-- Match summands and factors after explicit distributivity and associativity rewrites.
scoped macro "sampled_arith" : tactic =>
  `(tactic| ((repeat' first
      | rw [Nat.pow_succ] | rw [Nat.pow_zero]
      | rw [Nat.left_distrib] | rw [add_mul_split]
      | rw [Nat.mul_one] | rw [Nat.one_mul] | rw [Nat.mul_zero] | rw [Nat.zero_mul]
      | rw [Nat.add_zero] | rw [Nat.zero_add])
    <;> (repeat' first | rw [Nat.add_assoc] | rw [mul_assoc_nat])
    <;> sampled_ac))

scoped macro "sampled_reorder" : tactic =>
  `(tactic| (repeat' first | rw [Nat.add_assoc] | rw [mul_assoc_nat]) <;> sampled_ac)

/-! ## The chain -/

/-- **Sampled generations with weights read from the count.** A population of `N`, `h` of the first
kind: the next generation is `N` draws, each of the first kind with weight `P h` and of the second
with `Q h`; every way of drawing from count `h` is counted `m h` times. `sampledBy N P Q m f k h`
totals a reading `f` of the final count over the histories of `k` generations from `h`. -/
def sampledBy (N : Nat) (P Q m : Nat → Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, h => f h
  | k + 1, h =>
    m h * total (Typicality.courses N) (fun w => weight (P h) (Q h) w * sampledBy N P Q m f k (ones w))

/-- Every count's ways of drawing, so counted, weigh `D` together. -/
def Whole (N D : Nat) (P Q m : Nat → Nat) : Prop :=
  ∀ c, c ≤ N → m c * (P c + Q c) ^ N = D

/-- A count with the first kind present. -/
def held (c : Nat) : Nat := if c = 0 then 0 else 1

/-- The whole weights of the counts `0 … n`, each raised to `N`, multiplied. -/
def common (S : Nat → Nat) (N : Nat) : Nat → Nat
  | 0 => S 0 ^ N
  | n + 1 => common S N n * S (n + 1) ^ N

/-- For a count `c ≤ n`, the whole weights of the other counts up to `n`, raised to `N`,
multiplied. -/
def scale (S : Nat → Nat) (N : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n + 1, c => if c = n + 1 then common S N n else scale S N n c * S (n + 1) ^ N

section Chain

variable {N D : Nat} {P Q m : Nat → Nat}

theorem sampledBy_succ (f : Nat → Nat) (k h : Nat) :
    sampledBy N P Q m f (k + 1) h =
      m h * total (Typicality.courses N) (fun w => weight (P h) (Q h) w * sampledBy N P Q m f k (ones w)) :=
  rfl

/-- A sampling of `N` draws has at most `N` of the first kind. -/
theorem ones_within {w : List Bool} (mw : w ∈ Typicality.courses N) : ones w ≤ N :=
  Nat.le_trans (Drift.ones_le w) (Nat.le_of_eq (mem_courses_iff.mp mw))

/-- Readings at most one another on the counts a population can have give totals at most one
another. -/
theorem sampledBy_le {f g : Nat → Nat} (le : ∀ c, c ≤ N → f c ≤ g c) :
    ∀ k h, h ≤ N → sampledBy N P Q m f k h ≤ sampledBy N P Q m g k h
  | 0, h, within => le h within
  | k + 1, h, _ => Nat.mul_le_mul_left (m h) (total_le_mem _ fun w mw =>
      Nat.mul_le_mul_left _ (sampledBy_le le k (ones w) (ones_within mw)))

/-- Readings agreeing on the counts a population can have give the same totals. -/
theorem sampledBy_congr {f g : Nat → Nat} (same : ∀ c, c ≤ N → f c = g c) (k h : Nat) (within : h ≤ N) :
    sampledBy N P Q m f k h = sampledBy N P Q m g k h :=
  Nat.le_antisymm (sampledBy_le (fun c hc => Nat.le_of_eq (same c hc)) k h within)
    (sampledBy_le (fun c hc => Nat.le_of_eq (same c hc).symm) k h within)

theorem sampledBy_add (f g : Nat → Nat) :
    ∀ k h, sampledBy N P Q m (fun c => f c + g c) k h =
      sampledBy N P Q m f k h + sampledBy N P Q m g k h
  | 0, _ => rfl
  | k + 1, h => by
    rw [sampledBy_succ, sampledBy_succ, sampledBy_succ,
      total_congr (fun w => (congrArg (weight (P h) (Q h) w * ·) (sampledBy_add f g k (ones w))).trans
        (Nat.left_distrib _ _ _)), total_add, Nat.left_distrib]

theorem sampledBy_mul (x : Nat) (f : Nat → Nat) :
    ∀ k h, sampledBy N P Q m (fun c => x * f c) k h = x * sampledBy N P Q m f k h
  | 0, _ => rfl
  | k + 1, h => by
    rw [sampledBy_succ, sampledBy_succ,
      total_congr (fun w => (congrArg (weight (P h) (Q h) w * ·) (sampledBy_mul x f k (ones w))).trans
        (mul_turn _ x _)), total_mul]
    exact mul_turn _ _ _

/-- Histories compose: `k` more generations after `n` read the total of the last `n` as the
reading. -/
theorem sampledBy_comp (f : Nat → Nat) (n : Nat) :
    ∀ k h, sampledBy N P Q m f (n + k) h = sampledBy N P Q m (sampledBy N P Q m f n) k h
  | 0, _ => rfl
  | k + 1, h =>
    show m h * total (Typicality.courses N) (fun w => weight (P h) (Q h) w * sampledBy N P Q m f (n + k) (ones w)) =
      m h * total (Typicality.courses N)
        (fun w => weight (P h) (Q h) w * sampledBy N P Q m (sampledBy N P Q m f n) k (ones w)) from
    congrArg (m h * ·) (total_congr (fun w =>
      congrArg (weight (P h) (Q h) w * ·) (sampledBy_comp f n k (ones w))) _)

/-- **The histories weigh `D ^ k` together**: a constant reading totals `D ^ k` times itself. -/
theorem sampledBy_const (whole : Whole N D P Q m) (x : Nat) :
    ∀ k h, h ≤ N → sampledBy N P Q m (fun _ => x) k h = D ^ k * x
  | 0, _, _ => (Nat.one_mul x).symm
  | k + 1, h, within => by
    rw [sampledBy_succ, total_congr_mem _ fun w mw =>
      congrArg (weight (P h) (Q h) w * ·) (sampledBy_const whole x k (ones w) (ones_within mw)),
      total_mul_right, total_weight, ← mul_assoc_nat, whole h within, Nat.pow_succ,
      Nat.mul_comm (D ^ k) D, mul_assoc_nat]

/-- **The end without the first kind absorbs** where nothing of the first kind is drawn from it. -/
theorem sampledBy_none (whole : Whole N D P Q m) (zero : P 0 = 0) (f : Nat → Nat) :
    ∀ k, sampledBy N P Q m f k 0 = D ^ k * f 0
  | 0 => (Nat.one_mul _).symm
  | k + 1 => by
    have w0 : m 0 * Q 0 ^ N = D := by
      have e := whole 0 (Nat.zero_le N)
      rw [zero, Nat.zero_add] at e
      exact e
    rw [sampledBy_succ, zero, Drift.from_none (Q 0) (sampledBy N P Q m f k) N,
      sampledBy_none whole zero f k, ← mul_assoc_nat, w0, Nat.pow_succ, Nat.mul_comm (D ^ k) D,
      mul_assoc_nat]

/-- **The end with every member of the first kind absorbs** where nothing of the second is drawn
from it. -/
theorem sampledBy_all (whole : Whole N D P Q m) (full : Q N = 0) (f : Nat → Nat) :
    ∀ k, sampledBy N P Q m f k N = D ^ k * f N
  | 0 => (Nat.one_mul _).symm
  | k + 1 => by
    have wN : m N * P N ^ N = D := by
      have e := whole N (Nat.le_refl N)
      rw [full, Nat.add_zero] at e
      exact e
    rw [sampledBy_succ, full, Drift.from_all (P N) N (sampledBy N P Q m f k),
      sampledBy_all whole full f k, ← mul_assoc_nat, wN, Nat.pow_succ, Nat.mul_comm (D ^ k) D,
      mul_assoc_nat]

/-! ## One transfer law -/

/-- **One generation's factor holds at every generation.** Where `β` times one generation's total
of `φ` is at most `γ` times `φ`, at every count, `β` times the total after `k + 1` generations is at
most `γ` times the total after `k`. -/
theorem sampledBy_step_le {β γ : Nat} {φ : Nat → Nat}
    (step : ∀ c, c ≤ N → β * sampledBy N P Q m φ 1 c ≤ γ * φ c) :
    ∀ k h, h ≤ N → β * sampledBy N P Q m φ (k + 1) h ≤ γ * sampledBy N P Q m φ k h := by
  intro k h within
  rw [Nat.add_comm k 1, sampledBy_comp φ 1 k h, ← sampledBy_mul β (sampledBy N P Q m φ 1) k h,
    ← sampledBy_mul γ φ k h]
  exact sampledBy_le step k h within

/-- And not lowered: the mirror of `sampledBy_step_le`. -/
theorem sampledBy_step_ge {β γ : Nat} {φ : Nat → Nat}
    (step : ∀ c, c ≤ N → γ * φ c ≤ β * sampledBy N P Q m φ 1 c) :
    ∀ k h, h ≤ N → γ * sampledBy N P Q m φ k h ≤ β * sampledBy N P Q m φ (k + 1) h := by
  intro k h within
  rw [Nat.add_comm k 1, sampledBy_comp φ 1 k h, ← sampledBy_mul β (sampledBy N P Q m φ 1) k h,
    ← sampledBy_mul γ φ k h]
  exact sampledBy_le step k h within

/-- **The transfer law.** Where `β` times one generation's total of `φ` is at most `γ` times `φ`,
at every count, `β ^ k` times the total after `k` generations is at most `γ ^ k` times `φ` at the
start. -/
theorem sampledBy_decays {β γ : Nat} {φ : Nat → Nat}
    (step : ∀ c, c ≤ N → β * sampledBy N P Q m φ 1 c ≤ γ * φ c) :
    ∀ k h, h ≤ N → β ^ k * sampledBy N P Q m φ k h ≤ γ ^ k * φ h
  | 0, h, _ => Nat.le_of_eq (show β ^ 0 * φ h = γ ^ 0 * φ h by rw [Nat.pow_zero, Nat.pow_zero])
  | k + 1, h, within =>
    calc β ^ (k + 1) * sampledBy N P Q m φ (k + 1) h
        = β ^ k * (β * sampledBy N P Q m φ (k + 1) h) := by rw [Nat.pow_succ, mul_assoc_nat]
      _ ≤ β ^ k * (γ * sampledBy N P Q m φ k h) :=
          Nat.mul_le_mul_left _ (sampledBy_step_le step k h within)
      _ = γ * (β ^ k * sampledBy N P Q m φ k h) := mul_turn _ _ _
      _ ≤ γ * (γ ^ k * φ h) := Nat.mul_le_mul_left _ (sampledBy_decays step k h within)
      _ = γ ^ (k + 1) * φ h := by rw [Nat.pow_succ, Nat.mul_comm (γ ^ k) γ, mul_assoc_nat]

/-- And not lowered: `γ ^ k` times `φ` at the start is at most `β ^ k` times the total after `k`
generations. -/
theorem sampledBy_grows {β γ : Nat} {φ : Nat → Nat}
    (step : ∀ c, c ≤ N → γ * φ c ≤ β * sampledBy N P Q m φ 1 c) :
    ∀ k h, h ≤ N → γ ^ k * φ h ≤ β ^ k * sampledBy N P Q m φ k h
  | 0, h, _ => Nat.le_of_eq (show γ ^ 0 * φ h = β ^ 0 * φ h by rw [Nat.pow_zero, Nat.pow_zero])
  | k + 1, h, within =>
    calc γ ^ (k + 1) * φ h = γ * (γ ^ k * φ h) := by
          rw [Nat.pow_succ, Nat.mul_comm (γ ^ k) γ, mul_assoc_nat]
      _ ≤ γ * (β ^ k * sampledBy N P Q m φ k h) := Nat.mul_le_mul_left _ (sampledBy_grows step k h within)
      _ = β ^ k * (γ * sampledBy N P Q m φ k h) := mul_turn _ _ _
      _ ≤ β ^ k * (β * sampledBy N P Q m φ (k + 1) h) :=
          Nat.mul_le_mul_left _ (sampledBy_step_ge step k h within)
      _ = β ^ (k + 1) * sampledBy N P Q m φ (k + 1) h := by rw [Nat.pow_succ, mul_assoc_nat]

/-- The transfer law at factor `D`: a reading that one generation does not raise on average is not
raised by any number. -/
theorem sampledBy_below {φ : Nat → Nat} (step : ∀ c, c ≤ N → sampledBy N P Q m φ 1 c ≤ D * φ c) :
    ∀ k h, h ≤ N → sampledBy N P Q m φ k h ≤ D ^ k * φ h := fun k h within =>
  Nat.le_trans (Nat.le_of_eq (by rw [Nat.one_pow, Nat.one_mul]))
    (sampledBy_decays (β := 1) (γ := D)
      (fun c le => Nat.le_trans (Nat.le_of_eq (Nat.one_mul _)) (step c le)) k h within)

/-- And a reading that one generation does not lower on average is not lowered by any number. -/
theorem sampledBy_above {φ : Nat → Nat} (step : ∀ c, c ≤ N → D * φ c ≤ sampledBy N P Q m φ 1 c) :
    ∀ k h, h ≤ N → D ^ k * φ h ≤ sampledBy N P Q m φ k h := fun k h within =>
  Nat.le_trans
    (sampledBy_grows (β := 1) (γ := D)
      (fun c le => Nat.le_trans (step c le) (Nat.le_of_eq (Nat.one_mul _).symm)) k h within)
    (Nat.le_of_eq (by rw [Nat.one_pow, Nat.one_mul]))

/-- A pointwise bound with a factor, totalled. -/
theorem sampledBy_scaled_le {x : Nat} {f φ : Nat → Nat} (le : ∀ c, c ≤ N → x * f c ≤ φ c)
    (k h : Nat) (within : h ≤ N) : x * sampledBy N P Q m f k h ≤ sampledBy N P Q m φ k h :=
  Nat.le_trans (Nat.le_of_eq (sampledBy_mul x f k h).symm) (sampledBy_le le k h within)

/-- A pointwise affine identity, totalled over the histories. -/
theorem sampledBy_affine_eq {N D x y z : Nat} {P Q m f g : Nat → Nat} (whole : Whole N D P Q m)
    (same : ∀ c, c ≤ N → x * f c + g c = y * f c + z) (k h : Nat) (within : h ≤ N) :
    x * sampledBy N P Q m f k h + sampledBy N P Q m g k h =
      y * sampledBy N P Q m f k h + z * D ^ k := by
  rw [← sampledBy_mul x f k h, ← sampledBy_add (fun c => x * f c) g k h,
    sampledBy_congr same k h within, sampledBy_add (fun c => y * f c) (fun _ => z) k h,
    sampledBy_mul y f k h, sampledBy_const whole z k h within, Nat.mul_comm (D ^ k) z]

/-- Two pointwise readings with factors, totalled. -/
theorem sampledBy_pair_le {x y : Nat} {f g φ : Nat → Nat}
    (le : ∀ c, c ≤ N → x * f c + y * g c ≤ φ c) (k h : Nat) (within : h ≤ N) :
    x * sampledBy N P Q m f k h + y * sampledBy N P Q m g k h ≤ sampledBy N P Q m φ k h :=
  Nat.le_trans
    (Nat.le_of_eq ((sampledBy_add (fun c => x * f c) (fun c => y * g c) k h).trans
      (Naturals.add_congr (sampledBy_mul x f k h) (sampledBy_mul y g k h))).symm)
    (sampledBy_le le k h within)

theorem sampledBy_le_pair {x y : Nat} {f g φ : Nat → Nat}
    (le : ∀ c, c ≤ N → φ c ≤ x * f c + y * g c) (k h : Nat) (within : h ≤ N) :
    sampledBy N P Q m φ k h ≤ x * sampledBy N P Q m f k h + y * sampledBy N P Q m g k h :=
  Nat.le_trans (sampledBy_le le k h within)
    (Nat.le_of_eq ((sampledBy_add (fun c => x * f c) (fun c => y * g c) k h).trans
      (Naturals.add_congr (sampledBy_mul x f k h) (sampledBy_mul y g k h))))

/-! ## The direction of the count -/

/-- One sampled generation is unbiased: `P c + Q c` times the total count is `D` times `N · P c`. -/
theorem count_one (whole : Whole N D P Q m) {c : Nat} (within : c ≤ N) :
    (P c + Q c) * sampledBy N P Q m (fun c => c) 1 c = D * (N * P c) := by
  show (P c + Q c) * (m c * total (Typicality.courses N) (fun w => weight (P c) (Q c) w * ones w)) = D * (N * P c)
  rw [mul_turn, Drift.expected_ones, Nat.mul_comm (N * P c), ← mul_assoc_nat, whole c within]

/-- Where a count's whole weight is nothing, the common whole is nothing at a positive count. -/
theorem whole_zero_mul {x S c : Nat} (within : c ≤ N) (w : x * S ^ N = D) (z : S = 0) :
    D * c = 0 :=
  match N, within, w with
  | 0, within, _ => by rw [Nat.eq_zero_of_le_zero within, Nat.mul_zero]
  | n + 1, _, w => by
    rw [← w, z]
    show x * (0 ^ n * 0) * c = 0
    rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_mul]

/-- **The mean count does not fall where the listed step lowers the share at no count.** With
`c · (P c + Q c) ≤ N · P c` at every count (the listed share after the step, `P c / (P c + Q c)`,
at least the share before, `c / N`), `D ^ k` times the start is at most the total count after `k`
sampled generations. -/
theorem count_rises (whole : Whole N D P Q m) (up : ∀ c, c ≤ N → c * (P c + Q c) ≤ N * P c) :
    ∀ k h, h ≤ N → D ^ k * h ≤ sampledBy N P Q m (fun c => c) k h :=
  sampledBy_above (φ := fun c => c) fun c within =>
    match Nat.eq_zero_or_pos (P c + Q c) with
    | .inl z => Nat.le_trans (Nat.le_of_eq (whole_zero_mul within (whole c within) z)) (Nat.zero_le _)
    | .inr pos => SelectionTerm.le_of_mul_le_mul pos (by
        rw [count_one whole within]
        calc (P c + Q c) * (D * c) = D * (c * (P c + Q c)) := by sampled_arith
          _ ≤ D * (N * P c) := Nat.mul_le_mul_left _ (up c within))

/-- **And does not rise where the listed step raises the share at no count.** -/
theorem count_falls (whole : Whole N D P Q m) (down : ∀ c, c ≤ N → N * P c ≤ c * (P c + Q c)) :
    ∀ k h, h ≤ N → sampledBy N P Q m (fun c => c) k h ≤ D ^ k * h :=
  sampledBy_below (φ := fun c => c) fun c within =>
    match Nat.eq_zero_or_pos (P c + Q c) with
    | .inl z => by
        have p0 : P c = 0 :=
          Nat.eq_zero_of_le_zero (Nat.le_trans (Nat.le_add_right (P c) (Q c)) (Nat.le_of_eq z))
        show m c * total (Typicality.courses N) (fun w => weight (P c) (Q c) w * ones w) ≤ D * c
        rw [p0, Drift.from_none (Q c) (fun c => c) N]
        exact Nat.le_trans (Nat.le_of_eq ((congrArg (m c * ·) (Nat.mul_zero _)).trans (Nat.mul_zero _)))
          (Nat.zero_le _)
    | .inr pos => SelectionTerm.le_of_mul_le_mul pos (by
        rw [count_one whole within]
        calc D * (N * P c) ≤ D * (c * (P c + Q c)) := Nat.mul_le_mul_left _ (down c within)
          _ = (P c + Q c) * (D * c) := by sampled_arith)

/-- A pointwise increasing listed share makes consecutive sampled means nondecreasing. -/
theorem count_rises_step (whole : Whole N D P Q m) (up : ∀ c, c ≤ N → c * (P c + Q c) ≤ N * P c)
    (k h : Nat) (within : h ≤ N) :
    D * sampledBy N P Q m (fun c => c) k h ≤ sampledBy N P Q m (fun c => c) (k + 1) h := by
  have step c (hc : c ≤ N) := count_rises whole up 1 c hc
  have bound := sampledBy_step_ge (β := 1) (γ := D) (φ := fun c => c)
    (P := P) (Q := Q) (m := m) (N := N) (fun c hc => by
      rw [Nat.one_mul]; exact ((Nat.one_mul D : D ^ 1 = D)) ▸ step c hc) k h within
  rw [Nat.one_mul] at bound
  exact bound

/-- The reversed pointwise inequality makes consecutive sampled means nonincreasing. -/
theorem count_falls_step (whole : Whole N D P Q m) (down : ∀ c, c ≤ N → N * P c ≤ c * (P c + Q c))
    (k h : Nat) (within : h ≤ N) :
    sampledBy N P Q m (fun c => c) (k + 1) h ≤ D * sampledBy N P Q m (fun c => c) k h := by
  have step c (hc : c ≤ N) := count_falls whole down 1 c hc
  have bound := sampledBy_step_le (β := 1) (γ := D) (φ := fun c => c)
    (P := P) (Q := Q) (m := m) (N := N) (fun c hc => by
      rw [Nat.one_mul]; exact ((Nat.one_mul D : D ^ 1 = D)) ▸ step c hc) k h within
  rw [Nat.one_mul] at bound
  exact bound

/-- A strict one-step bound by the whole stays strict at every positive horizon. -/
theorem below_whole_after_step {φ : Nat → Nat} (whole : Whole N D P Q m) (pos : 0 < D)
    (step : ∀ c, c ≤ N → sampledBy N P Q m φ 1 c < D) (k h : Nat) (within : h ≤ N) :
    sampledBy N P Q m φ (k + 1) h < D ^ (k + 1) := by
  obtain ⟨d, hd⟩ := le_dest pos
  have succ : D = d + 1 := hd.trans (Nat.add_comm 1 d)
  rw [Nat.add_comm k 1, sampledBy_comp φ 1 k h, Nat.add_comm 1 k, Nat.pow_succ]
  calc sampledBy N P Q m (sampledBy N P Q m φ 1) k h
      ≤ sampledBy N P Q m (fun _ => d) k h := sampledBy_le (fun c hc =>
          Nat.le_of_lt_succ (by have lt := step c hc; rw [succ] at lt; exact lt)) k h within
    _ = D ^ k * d := sampledBy_const whole d k h within
    _ < D ^ k * D := Nat.mul_lt_mul_of_pos_left (by rw [succ]; exact Nat.lt_succ_self d) (Nat.pow_pos pos)

end Chain

/-! ## The neutral chain and the scaling -/

/-- The neutral chain of `Drift.sampled` is the case of counts as weights, each way of drawing
counted once. -/
theorem sampledBy_neutral (N : Nat) (f : Nat → Nat) :
    ∀ k h, sampledBy N (fun c => c) (fun c => N - c) (fun _ => 1) f k h = Drift.sampled N f k h
  | 0, _ => rfl
  | k + 1, h =>
    show 1 * total (Typicality.courses N)
        (fun w => weight h (N - h) w * sampledBy N (fun c => c) (fun c => N - c) (fun _ => 1) f k (ones w)) =
      total (Typicality.courses N) (fun w => weight h (N - h) w * Drift.sampled N f k (ones w)) from
    (Nat.one_mul _).trans (total_congr (fun w =>
      congrArg (weight h (N - h) w * ·) (sampledBy_neutral N f k (ones w))) _)

theorem neutral_whole (N : Nat) : Whole N (N ^ N) (fun c => c) (fun c => N - c) (fun _ => 1) :=
  fun _ within => (Nat.one_mul _).trans (congrArg (· ^ N) (add_sub_of_le within))

/-- The scaling brings every count's whole weight to the common one. -/
theorem scale_whole (S : Nat → Nat) (N : Nat) :
    ∀ n c, c ≤ n → scale S N n c * S c ^ N = common S N n
  | 0, c, le => by
    have z : c = 0 := Nat.eq_zero_of_le_zero le
    subst z
    exact Nat.one_mul _
  | n + 1, c, le =>
    if eq : c = n + 1 then by
      subst eq
      show (if n + 1 = n + 1 then common S N n else scale S N n (n + 1) * S (n + 1) ^ N) *
          S (n + 1) ^ N = common S N n * S (n + 1) ^ N
      rw [if_pos rfl]
    else by
      have le' : c ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne le eq)
      show (if c = n + 1 then common S N n else scale S N n c * S (n + 1) ^ N) * S c ^ N =
        common S N n * S (n + 1) ^ N
      rw [if_neg eq, Naturals.mul_right_comm, scale_whole S N n c le']

/-- **A scaling exists for any weights**: the whole is positive if all draw totals are positive (`common_pos`). -/
theorem whole_scaled (N : Nat) (P Q : Nat → Nat) :
    Whole N (common (fun c => P c + Q c) N N) P Q (scale (fun c => P c + Q c) N N) :=
  fun c within => scale_whole (fun c => P c + Q c) N N c within

/-- The common whole is positive where every count's whole weight is. -/
theorem common_pos {S : Nat → Nat} {N : Nat} :
    ∀ n, (∀ c, c ≤ n → 0 < S c) → 0 < common S N n
  | 0, pos => Nat.pow_pos (pos 0 (Nat.le_refl 0))
  | n + 1, pos => Nat.mul_pos (common_pos n fun c le => pos c (Nat.le_succ_of_le le))
      (Nat.pow_pos (pos (n + 1) (Nat.le_refl _)))

/-! ## The varied samplings of one draw -/

theorem varied_at_zero (M : Nat) : Drift.Replacement.varied M 0 = 0 :=
  if_neg (fun mx : Drift.Replacement.Mixed M 0 => Nat.lt_irrefl 0 mx.1)

theorem varied_at_top (M : Nat) : Drift.Replacement.varied M (M + 1) = 0 :=
  if_neg (fun mx : Drift.Replacement.Mixed M (M + 1) => Nat.lt_irrefl _ mx.2)

theorem varied_le_one (M c : Nat) : Drift.Replacement.varied M c ≤ 1 :=
  if mx : Drift.Replacement.Mixed M c then
    Nat.le_of_eq (if_pos mx : Drift.Replacement.varied M c = 1)
  else Nat.le_trans (Nat.le_of_eq (if_neg mx : Drift.Replacement.varied M c = 0)) (Nat.zero_le 1)

theorem lost_at_zero : Drift.Replacement.lost 0 = 1 := if_pos rfl

theorem held_zero : held 0 = 0 := if_pos rfl

theorem fixed_at_top (M : Nat) : Drift.Replacement.fixed M (M + 1) = 1 := if_pos (Nat.le_refl _)

/-- The share at the absorbing fixed endpoint is nondecreasing. -/
theorem fixed_rises {M D : Nat} {P Q m : Nat → Nat} (whole : Whole (M + 1) D P Q m)
    (full : Q (M + 1) = 0) (k h : Nat) (within : h ≤ M + 1) :
    D * sampledBy (M + 1) P Q m (Drift.Replacement.fixed M) k h ≤ sampledBy (M + 1) P Q m (Drift.Replacement.fixed M) (k + 1) h := by
  have step (c : Nat) (hc : c ≤ M + 1) :
      D * (Drift.Replacement.fixed M) c ≤ 1 * sampledBy (M + 1) P Q m (Drift.Replacement.fixed M) 1 c := by
    rw [Nat.one_mul]
    if top : M + 1 ≤ c then
      rw [Nat.le_antisymm hc top, sampledBy_all whole full, show D ^ 1 = D from Nat.one_mul D]
      exact Nat.le_refl _
    else
      rw [show (Drift.Replacement.fixed M) c = 0 from if_neg top, Nat.mul_zero]
      exact Nat.zero_le _
  have bound := sampledBy_step_ge step k h within
  rw [Nat.one_mul] at bound
  exact bound

/-- The share at the absorbing lost endpoint is nondecreasing. -/
theorem lost_rises {M D : Nat} {P Q m : Nat → Nat} (whole : Whole (M + 1) D P Q m)
    (zero : P 0 = 0) (k h : Nat) (within : h ≤ M + 1) :
    D * sampledBy (M + 1) P Q m Drift.Replacement.lost k h ≤ sampledBy (M + 1) P Q m Drift.Replacement.lost (k + 1) h := by
  have step (c : Nat) (hc : c ≤ M + 1) :
      D * Drift.Replacement.lost c ≤ 1 * sampledBy (M + 1) P Q m Drift.Replacement.lost 1 c := by
    rw [Nat.one_mul]
    if top : c = 0 then
      rw [top, sampledBy_none whole zero, show D ^ 1 = D from Nat.one_mul D]
      exact Nat.le_refl _
    else
      rw [show Drift.Replacement.lost c = 0 from if_neg top, Nat.mul_zero]
      exact Nat.zero_le _
  have bound := sampledBy_step_ge step k h within
  rw [Nat.one_mul] at bound
  exact bound

/-- On valid counts the two core fixed indicators agree. -/
theorem fixed_agrees {M c : Nat} (hc : c ≤ M + 1) :
    Drift.fixed (M + 1) c = Drift.Replacement.fixed M c :=
  if eq : c = M + 1 then
    (if_pos eq).trans (if_pos (Nat.le_of_eq eq.symm)).symm
  else
    (if_neg eq).trans (if_neg (fun ge => eq (Nat.le_antisymm hc ge))).symm

theorem lost_as_indicator (p q : Nat) (w : List Bool) :
    Drift.lost p q w = weight p q w * Drift.Replacement.lost (ones w) := by
  unfold Drift.lost Drift.Replacement.lost
  if z : ones w = 0 then rw [if_pos z, if_pos z, Nat.mul_one]
  else rw [if_neg z, if_neg z, Nat.mul_zero]

theorem whole_as_indicator (p q : Nat) {w : List Bool} {N : Nat} (len : w.length = N) :
    Drift.whole p q w = weight p q w * Drift.fixed N (ones w) := by
  have sum := (ones_add_zeros w).trans len
  unfold Drift.whole Drift.fixed
  if z : zeros w = 0 then
    rw [z, Nat.add_zero] at sum
    rw [if_pos z, if_pos sum, Nat.mul_one]
  else
    have below : ones w ≠ N := fun eq => z
      (Naturals.add_left_cancel (sum.trans (eq.symm.trans (Nat.add_zero _).symm)))
    rw [if_neg z, if_neg below, Nat.mul_zero]

/-- The count partition, multiplied by the word weight. -/
theorem varied_point {M p q : Nat} {w : List Bool} (len : w.length = M + 1) :
    weight p q w * Drift.Replacement.varied M (ones w) + (Drift.lost p q w + Drift.whole p q w) =
      weight p q w := by
  rw [lost_as_indicator, whole_as_indicator _ _ len,
    fixed_agrees (Nat.le_trans (Drift.ones_le w) (Nat.le_of_eq len)),
    ← Nat.left_distrib, ← Nat.left_distrib, Nat.add_comm, Nat.add_comm (Drift.Replacement.lost _),
    Drift.Replacement.partition, Nat.mul_one]

/-- **The varied samplings of one draw are the whole less the two pure powers.** Near-definitional:
the three cases of a sampling, totalled. -/
theorem varied_weight (p q M : Nat) :
    total (Typicality.courses (M + 1)) (fun w => weight p q w * Drift.Replacement.varied M (ones w)) +
        (q ^ (M + 1) + p ^ (M + 1)) = (p + q) ^ (M + 1) := by
  rw [← Drift.lost_weight p q (M + 1), ← Drift.whole_weight p q (M + 1), ← total_add, ← total_add,
    ← total_weight p q (M + 1)]
  exact total_congr_mem _ fun w mw => varied_point (mem_courses_iff.mp mw)

/-- Each sampling holds the first kind or loses it. -/
theorem held_point (p q : Nat) (w : List Bool) :
    weight p q w * held (ones w) + Drift.lost p q w = weight p q w :=
  if z : ones w = 0 then by
    have e1 : Drift.lost p q w = weight p q w := if_pos z
    have e2 : held (ones w) = 0 := if_pos z
    rw [e1, e2, Nat.mul_zero, Nat.zero_add]
  else by
    have e1 : Drift.lost p q w = 0 := if_neg z
    have e2 : held (ones w) = 1 := if_neg z
    rw [e1, e2, Nat.mul_one, Nat.add_zero]

/-- The samplings holding the first kind are the whole less the samplings of the second alone.
Near-definitional. -/
theorem held_weight (p q n : Nat) :
    total (Typicality.courses n) (fun w => weight p q w * held (ones w)) + q ^ n = (p + q) ^ n := by
  rw [← Drift.lost_weight p q n, ← total_add, ← total_weight p q n]
  exact total_congr (fun w => held_point p q w) _

/-- One generation's varied histories, from any count: the whole less the two pure powers. -/
theorem varied_one {M D : Nat} {P Q m : Nat → Nat} (whole : Whole (M + 1) D P Q m) {c : Nat}
    (within : c ≤ M + 1) :
    sampledBy (M + 1) P Q m (Drift.Replacement.varied M) 1 c +
        m c * (Q c ^ (M + 1) + P c ^ (M + 1)) = D := by
  show m c * total (Typicality.courses (M + 1))
      (fun w => weight (P c) (Q c) w * Drift.Replacement.varied M (ones w)) +
    m c * (Q c ^ (M + 1) + P c ^ (M + 1)) = D
  rw [← Nat.left_distrib, varied_weight, whole c within]

/-- One generation's histories holding the first kind, from any count: the whole less the
samplings of the second kind alone. -/
theorem held_one {N D : Nat} {P Q m : Nat → Nat} (whole : Whole N D P Q m) {c : Nat}
    (within : c ≤ N) :
    sampledBy N P Q m held 1 c + m c * Q c ^ N = D := by
  show m c * total (Typicality.courses N) (fun w => weight (P c) (Q c) w * held (ones w)) + m c * Q c ^ N = D
  rw [← Nat.left_distrib, held_weight, whole c within]

/-! ## Variation ends where the ends absorb -/

/-- **The power mean of two counts**: `(p + q) ^ (M + 1) ≤ 2 ^ M · (p ^ (M + 1) + q ^ (M + 1))`. -/
theorem pow_add_le (p q : Nat) : ∀ M, (p + q) ^ (M + 1) ≤ 2 ^ M * (p ^ (M + 1) + q ^ (M + 1))
  | 0 => Nat.le_of_eq (show (p + q) ^ 0 * (p + q) = 2 ^ 0 * (p ^ 0 * p + q ^ 0 * q) by sampled_arith)
  | M + 1 =>
    calc (p + q) ^ (M + 1 + 1) = (p + q) ^ (M + 1) * (p + q) := Nat.pow_succ _ _
      _ ≤ 2 ^ M * (p ^ (M + 1) + q ^ (M + 1)) * (p + q) := Nat.mul_le_mul_right _ (pow_add_le p q M)
      _ = 2 ^ M * ((p ^ (M + 1) * p + q ^ (M + 1) * q) + (p ^ (M + 1) * q + p * q ^ (M + 1))) := by
          sampled_arith
      _ ≤ 2 ^ M * ((p ^ (M + 1) * p + q ^ (M + 1) * q) + (p ^ (M + 1) * p + q ^ (M + 1) * q)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left (FreeEnergyCounting.powers_rearrange p q (M + 1)) _)
      _ = 2 ^ (M + 1) * (p ^ (M + 1 + 1) + q ^ (M + 1 + 1)) := by
          rw [← Naturals.two_mul]
          sampled_arith

/-- An absorbing complement and a uniform one-step escape floor give geometric decay
for any zero-one reading. The floor is needed only where the reading is one. -/
theorem vanishes_of_escape {N D τ δ r : Nat} {P Q m φ X : Nat → Nat} (whole : Whole N D P Q m)
    (stuck : ∀ c, c ≤ N → φ c = 0 → sampledBy N P Q m φ 1 c = 0)
    (escape : ∀ c, c ≤ N → φ c = 1 → sampledBy N P Q m φ 1 c + m c * X c = D)
    (floor : ∀ c, c ≤ N → φ c = 1 → δ * (P c + Q c) ^ N ≤ τ * X c)
    (unit : ∀ c, φ c = 0 ∨ φ c = 1) (split : r + δ = τ) :
    ∀ k h, h ≤ N → τ ^ k * sampledBy N P Q m φ k h ≤ (r * D) ^ k * φ h :=
  sampledBy_decays fun c hc => by
    cases unit c with
    | inl z => rw [stuck c hc z, z, Nat.mul_zero, Nat.mul_zero]; exact Nat.le_refl _
    | inr one =>
      rw [one, Nat.mul_one]
      apply le_of_add_le_add_right (δ * D)
      calc τ * sampledBy N P Q m φ 1 c + δ * D
          = τ * sampledBy N P Q m φ 1 c + m c * (δ * (P c + Q c) ^ N) := by
              rw [← whole c hc, mul_turn δ]
        _ ≤ τ * sampledBy N P Q m φ 1 c + m c * (τ * X c) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ (floor c hc one)) _
        _ = τ * (sampledBy N P Q m φ 1 c + m c * X c) := by rw [mul_turn (m c) τ, Nat.left_distrib]
        _ = r * D + δ * D := by rw [escape c hc one, ← split, add_mul_split]

/-- **Flagship. Variation decays at least as fast as the size bound.** Among `M + 1`, under any weights
read from the count whose ends absorb (`P 0 = 0`, `Q (M + 1) = 0`), and `r + 1 = 2 ^ M`: the
histories still varied after `k` sampled generations weigh, times `(2 ^ M) ^ k`, at most
`(r · D) ^ k` times the start's variedness (one or nothing): a share at most
`((2 ^ M - 1) / 2 ^ M) ^ k` of the whole, whatever the weights. -/
theorem varied_vanishes {M D r : Nat} {P Q m : Nat → Nat} (whole : Whole (M + 1) D P Q m)
    (zero : P 0 = 0) (full : Q (M + 1) = 0) (half : r + 1 = 2 ^ M) :
    ∀ k h, h ≤ M + 1 →
      (2 ^ M) ^ k * sampledBy (M + 1) P Q m (Drift.Replacement.varied M) k h ≤
        (r * D) ^ k * Drift.Replacement.varied M h :=
  vanishes_of_escape (δ := 1) (X := fun c => Q c ^ (M + 1) + P c ^ (M + 1)) whole
    (fun c hc z => by
      if h0 : c = 0 then rw [h0, sampledBy_none whole zero, varied_at_zero, Nat.mul_zero]
      else if ht : c = M + 1 then rw [ht, sampledBy_all whole full, varied_at_top, Nat.mul_zero]
      else
        have one : Drift.Replacement.varied M c = 1 :=
          if_pos ⟨Nat.pos_of_ne_zero h0, Nat.lt_of_le_of_ne hc ht⟩
        exact absurd (z.symm.trans one) (by decide))
    (fun _ hc _ => varied_one whole hc)
    (fun c _ _ => by
      change 1 * _ ≤ 2 ^ M * (Q c ^ (M + 1) + P c ^ (M + 1))
      rw [Nat.one_mul, Nat.add_comm (Q c ^ (M + 1))]
      exact pow_add_le _ _ M)
    (fun c => if mx : Drift.Replacement.Mixed M c then .inr (if_pos mx) else .inl (if_neg mx)) half

/-! ## Variation has a positive floor with positive shares for both kinds and at least two members -/

/-- The square of a sum, raised further: `p ^ (n + 2) + q ^ (n + 2) + 2pq · (p + q) ^ n` is at most
`(p + q) ^ (n + 2)`. -/
theorem pow_add_ge (p q : Nat) :
    ∀ n, p ^ (n + 2) + q ^ (n + 2) + 2 * (p * q) * (p + q) ^ n ≤ (p + q) ^ (n + 2)
  | 0 => Nat.le_of_eq (show p ^ 0 * p * p + q ^ 0 * q * q + 2 * (p * q) * (p + q) ^ 0 =
      (p + q) ^ 0 * (p + q) * (p + q) by rw [Naturals.two_mul]; sampled_arith)
  | n + 1 =>
    calc p ^ (n + 1 + 2) + q ^ (n + 1 + 2) + 2 * (p * q) * (p + q) ^ (n + 1)
        ≤ p ^ (n + 1 + 2) + q ^ (n + 1 + 2) + 2 * (p * q) * (p + q) ^ (n + 1) +
            (p ^ (n + 2) * q + q ^ (n + 2) * p) := Nat.le_add_right _ _
      _ = (p ^ (n + 2) + q ^ (n + 2) + 2 * (p * q) * (p + q) ^ n) * (p + q) := by sampled_arith
      _ ≤ (p + q) ^ (n + 2) * (p + q) := Nat.mul_le_mul_right _ (pow_add_ge p q n)
      _ = (p + q) ^ (n + 1 + 2) := by sampled_arith

/-- **Flagship. Variation has a positive floor with positive shares for both kinds and at least two members.** Among `n + 2`,
where every draw, from every count, is of the first kind with share at least `v / T`
(`v · (P c + Q c) ≤ T · P c`) and of the second with share at least `u / T`, the histories varied
after `k + 1` generations weigh, times `T²`, at least `2uv · D ^ (k + 1)`: a share at least
`2uv / T²` of the whole, from every start, the populations of one kind included. -/
theorem varied_stays {n D T u v : Nat} {P Q m : Nat → Nat} (whole : Whole (n + 2) D P Q m)
    (first : ∀ c, c ≤ n + 2 → v * (P c + Q c) ≤ T * P c)
    (second : ∀ c, c ≤ n + 2 → u * (P c + Q c) ≤ T * Q c) :
    ∀ k h, h ≤ n + 2 →
      2 * (u * v) * D ^ (k + 1) ≤
        T * T * sampledBy (n + 2) P Q m (Drift.Replacement.varied (n + 1)) (k + 1) h := by
  have one_gen : ∀ c, c ≤ n + 2 → 2 * (u * v) * D ≤
      T * T * sampledBy (n + 2) P Q m (Drift.Replacement.varied (n + 1)) 1 c := by
    intro c within
    have one : sampledBy (n + 2) P Q m (Drift.Replacement.varied (n + 1)) 1 c +
        m c * (Q c ^ (n + 2) + P c ^ (n + 2)) = D := varied_one (M := n + 1) whole within
    have low : m c * (2 * (P c * Q c) * (P c + Q c) ^ n) ≤
        sampledBy (n + 2) P Q m (Drift.Replacement.varied (n + 1)) 1 c := by
      apply Naturals.le_of_add_le_add_left (k := m c * (Q c ^ (n + 2) + P c ^ (n + 2)))
      calc m c * (Q c ^ (n + 2) + P c ^ (n + 2)) + m c * (2 * (P c * Q c) * (P c + Q c) ^ n)
          = m c * (P c ^ (n + 2) + Q c ^ (n + 2) + 2 * (P c * Q c) * (P c + Q c) ^ n) := by
            sampled_arith
        _ ≤ m c * (P c + Q c) ^ (n + 2) := Nat.mul_le_mul_left _ (pow_add_ge _ _ n)
        _ = D := whole c within
        _ = m c * (Q c ^ (n + 2) + P c ^ (n + 2)) +
              sampledBy (n + 2) P Q m (Drift.Replacement.varied (n + 1)) 1 c := by
            rw [← one, Nat.add_comm]
    calc 2 * (u * v) * D = 2 * (u * v) * (m c * (P c + Q c) ^ (n + 2)) := by rw [whole c within]
      _ = 2 * (m c * (P c + Q c) ^ n) * ((v * (P c + Q c)) * (u * (P c + Q c))) := by sampled_arith
      _ ≤ 2 * (m c * (P c + Q c) ^ n) * ((T * P c) * (T * Q c)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (first c within) (second c within))
      _ = T * T * (m c * (2 * (P c * Q c) * (P c + Q c) ^ n)) := by sampled_arith
      _ ≤ T * T * sampledBy (n + 2) P Q m (Drift.Replacement.varied (n + 1)) 1 c :=
          Nat.mul_le_mul_left _ low
  intro k h within
  have c1 := sampledBy_comp (N := n + 2) (P := P) (Q := Q) (m := m)
    (Drift.Replacement.varied (n + 1)) 1 k h
  rw [Nat.add_comm 1 k] at c1
  rw [c1, ← sampledBy_mul (T * T)]
  calc 2 * (u * v) * D ^ (k + 1) = D ^ k * (2 * (u * v) * D) := by sampled_arith
    _ = sampledBy (n + 2) P Q m (fun _ => 2 * (u * v) * D) k h :=
        (sampledBy_const whole _ k h within).symm
    _ ≤ _ := sampledBy_le one_gen k h within

/-! ## Lower bounds on the two endpoints -/

private theorem indicator_read_le (x i j : Nat) (F : Nat → Nat) :
    x * (if i = j then 1 else 0) * F j ≤ x * F i := by
  if eq : i = j then
    rw [if_pos eq, Nat.mul_one, eq]
    exact Nat.le_refl _
  else
    rw [if_neg eq, Nat.mul_zero, Nat.zero_mul]
    exact Nat.zero_le _

theorem lost_point (p q : Nat) (F : Nat → Nat) (w : List Bool) :
    Drift.lost p q w * F 0 ≤ weight p q w * F (ones w) := by
  rw [lost_as_indicator]
  exact indicator_read_le _ _ 0 F

theorem whole_point (p q : Nat) (F : Nat → Nat) {w : List Bool} {N : Nat} (len : w.length = N) :
    Drift.whole p q w * F N ≤ weight p q w * F (ones w) := by
  rw [whole_as_indicator _ _ len]
  exact indicator_read_le _ _ N F

/-- **Both ends have positive weight if the starting weights, scaling and whole are positive.** Where the ends absorb, the first generation's samplings of one
kind alone are kept: after `k + 1` generations from any `h` the histories that have lost the first kind
weigh at least `m h · Q h ^ (M + 1) · D ^ k`, and those that have fixed it at least
`m h · P h ^ (M + 1) · D ^ k`. -/
theorem ends_ge {M D : Nat} {P Q m : Nat → Nat} (whole : Whole (M + 1) D P Q m)
    (zero : P 0 = 0) (full : Q (M + 1) = 0) (k h : Nat) :
    m h * Q h ^ (M + 1) * D ^ k ≤ sampledBy (M + 1) P Q m Drift.Replacement.lost (k + 1) h ∧
      m h * P h ^ (M + 1) * D ^ k ≤
        sampledBy (M + 1) P Q m (Drift.Replacement.fixed M) (k + 1) h := by
  constructor
  · have tot : total (Typicality.courses (M + 1)) (fun w => Drift.lost (P h) (Q h) w *
        sampledBy (M + 1) P Q m Drift.Replacement.lost k 0) = Q h ^ (M + 1) * D ^ k := by
      rw [total_mul_right, Drift.lost_weight, sampledBy_none whole zero, lost_at_zero, Nat.mul_one]
    calc m h * Q h ^ (M + 1) * D ^ k
        = m h * total (Typicality.courses (M + 1)) (fun w => Drift.lost (P h) (Q h) w *
            sampledBy (M + 1) P Q m Drift.Replacement.lost k 0) := by rw [tot, mul_assoc_nat]
      _ ≤ m h * total (Typicality.courses (M + 1)) (fun w => weight (P h) (Q h) w *
            sampledBy (M + 1) P Q m Drift.Replacement.lost k (ones w)) :=
          Nat.mul_le_mul_left _ (Typicality.total_le (fun w => lost_point _ _ _ w) _)
  · have tot : total (Typicality.courses (M + 1)) (fun w => Drift.whole (P h) (Q h) w *
        sampledBy (M + 1) P Q m (Drift.Replacement.fixed M) k (M + 1)) = P h ^ (M + 1) * D ^ k := by
      rw [total_mul_right, Drift.whole_weight, sampledBy_all whole full, fixed_at_top, Nat.mul_one]
    calc m h * P h ^ (M + 1) * D ^ k
        = m h * total (Typicality.courses (M + 1)) (fun w => Drift.whole (P h) (Q h) w *
            sampledBy (M + 1) P Q m (Drift.Replacement.fixed M) k (M + 1)) := by
          rw [tot, mul_assoc_nat]
      _ ≤ m h * total (Typicality.courses (M + 1)) (fun w => weight (P h) (Q h) w *
            sampledBy (M + 1) P Q m (Drift.Replacement.fixed M) k (ones w)) :=
          Nat.mul_le_mul_left _ (total_le_mem _ fun w mw => whole_point _ _ _ (mem_courses_iff.mp mw))

/-! ## Two members -/

/-- From one of each, group the four two-draw words by their final count. -/
theorem two_middle_step (P Q m f : Nat → Nat) (k : Nat) :
    sampledBy 2 P Q m f (k + 1) 1 =
      m 1 * P 1 ^ 2 * sampledBy 2 P Q m f k 2 +
      m 1 * Q 1 ^ 2 * sampledBy 2 P Q m f k 0 +
      m 1 * (2 * P 1 * Q 1) * sampledBy 2 P Q m f k 1 := by
  let R := sampledBy 2 P Q m f k
  change m 1 * (P 1 * (P 1 * 1) * R 2 + (Q 1 * (P 1 * 1) * R 1 +
    (P 1 * (Q 1 * 1) * R 1 + (Q 1 * (Q 1 * 1) * R 0 + 0)))) = _
  rw [Naturals.two_mul]
  sampled_arith

/-- With absorbing endpoints, size-two sampling and replacement give identical totals
for every reading, horizon and valid starting count. -/
theorem two_as_replacement {D : Nat} {P Q m : Nat → Nat} (whole : Whole 2 D P Q m)
    (bottom : P 0 = 0) (top : Q 2 = 0) (f : Nat → Nat) :
    ∀ k h, h ≤ 2 → sampledBy 2 P Q m f k h =
      Drift.Replacement.valueBy 1 D (fun _ => m 1 * P 1 ^ 2) (fun _ => m 1 * Q 1 ^ 2)
        (fun _ => m 1 * (2 * P 1 * Q 1)) f k h
  | 0, _, _ => rfl
  | k+1, 0, _ => (sampledBy_none whole bottom f (k+1)).trans
      (Drift.Replacement.valueBy_stays f (by decide : ¬ Drift.Replacement.Mixed 1 0) (k+1)).symm
  | k+1, 2, _ => (sampledBy_all whole top f (k+1)).trans
      (Drift.Replacement.valueBy_stays f (by decide : ¬ Drift.Replacement.Mixed 1 2) (k+1)).symm
  | k+1, 1, _ => by
    rw [two_middle_step, Drift.Replacement.valueBy_mixed f k (by decide : Drift.Replacement.Mixed 1 1),
      two_as_replacement whole bottom top f k 2 (by decide),
      two_as_replacement whole bottom top f k 0 (by decide),
      two_as_replacement whole bottom top f k 1 (by decide)]
  | _+1, n+3, hc => absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hc)) (Nat.not_succ_le_zero n)

/-- From the mixed pair, its weight at horizon k is the k-th power of its stay weight. -/
theorem two_mixed_weight {D : Nat} {P Q m : Nat → Nat} (whole : Whole 2 D P Q m)
    (bottom : P 0 = 0) (top : Q 2 = 0) :
    ∀ k, sampledBy 2 P Q m (Drift.Replacement.varied 1) k 1 = (m 1 * (2 * P 1 * Q 1)) ^ k
  | 0 => rfl
  | k+1 => by
    rw [two_middle_step, sampledBy_all whole top, sampledBy_none whole bottom,
      varied_at_zero, varied_at_top]
    repeat' rw [Nat.mul_zero]
    rw [Nat.zero_add, two_mixed_weight whole bottom top k, Nat.pow_succ, Nat.mul_comm]

/-! ## One absorbing end -/

/-- **Decay with a positive escape floor (`δ > 0`).** Where nothing of the first kind is
drawn from a population without it (`P 0 = 0`), and from every count the samplings of the second
kind alone weigh at least `δ / τ` of the whole (`δ · (P c + Q c) ^ N ≤ τ · Q c ^ N`), with
`r + δ = τ`: the histories still holding the first kind after `k` generations weigh, times `τ ^ k`,
at most `(r · D) ^ k` times the start's holding (one or nothing). -/
theorem held_vanishes {N D τ δ r : Nat} {P Q m : Nat → Nat} (whole : Whole N D P Q m)
    (zero : P 0 = 0) (floor : ∀ c, c ≤ N → δ * (P c + Q c) ^ N ≤ τ * Q c ^ N)
    (split : r + δ = τ) :
    ∀ k h, h ≤ N → τ ^ k * sampledBy N P Q m held k h ≤ (r * D) ^ k * held h :=
  vanishes_of_escape (X := fun c => Q c ^ N) whole
    (fun c _ z => by
      if h0 : c = 0 then rw [h0, sampledBy_none whole zero, held_zero, Nat.mul_zero]
      else exact absurd (z.symm.trans (if_neg h0 : held c = 1)) (by decide))
    (fun _ hc _ => held_one whole hc) (fun c hc _ => floor c hc)
    (fun c => if h0 : c = 0 then .inl (if_pos h0) else .inr (if_neg h0)) split

/-! ## An affine reading approaches its balance -/

/-- One generation of an affine reading, over generations: `T` times the total after `k + 1`
generations is `D` times `lam` times the total after `k`, with `D ^ k · κ`. -/
theorem affine_step {N D T lam κ : Nat} {P Q m f : Nat → Nat} (whole : Whole N D P Q m)
    (step : ∀ c, c ≤ N → T * sampledBy N P Q m f 1 c = D * (lam * f c + κ)) (k : Nat) {h : Nat}
    (within : h ≤ N) :
    T * sampledBy N P Q m f (k + 1) h = D * (lam * sampledBy N P Q m f k h + D ^ k * κ) := by
  rw [Nat.add_comm k 1, sampledBy_comp f 1 k h, ← sampledBy_mul T (sampledBy N P Q m f 1) k h,
    sampledBy_congr step k h within, sampledBy_mul D (fun c => lam * f c + κ) k h,
    sampledBy_add (fun c => lam * f c) (fun _ => κ) k h, sampledBy_mul lam f k h,
    sampledBy_const whole κ k h within]

/-- **Flagship. A reading whose one-generation mean is affine in itself approaches its balance
exactly geometrically, on average.** Where `T = lam + w` and, at every count, `T` times one
generation's total of `f` is `D · (lam · f c + κ)`: after `k` generations,
`T ^ k · w · F_k + lam ^ k · D ^ k · κ = T ^ k · D ^ k · κ + lam ^ k · D ^ k · w · f h`, with `F_k`
the total of `f`. Read with the mean `F_k / D ^ k`: `w · mean − κ = (lam / T) ^ k · (w · f h − κ)`,
on whichever side it starts. -/
theorem affine_mean {N D T lam w κ : Nat} {P Q m f : Nat → Nat} (whole : Whole N D P Q m)
    (split : T = lam + w)
    (step : ∀ c, c ≤ N → T * sampledBy N P Q m f 1 c = D * (lam * f c + κ)) :
    ∀ k h, h ≤ N →
      T ^ k * (w * sampledBy N P Q m f k h) + lam ^ k * D ^ k * κ =
        T ^ k * (D ^ k * κ) + lam ^ k * D ^ k * (w * f h)
  | 0, h, _ => by
    show T ^ 0 * (w * f h) + lam ^ 0 * D ^ 0 * κ = T ^ 0 * (D ^ 0 * κ) + lam ^ 0 * D ^ 0 * (w * f h)
    sampled_arith
  | k + 1, h, within => by
    have recur := affine_step whole step k within
    have ih := affine_mean whole split step k h within
    calc T ^ (k + 1) * (w * sampledBy N P Q m f (k + 1) h) + lam ^ (k + 1) * D ^ (k + 1) * κ
        = T ^ k * w * (T * sampledBy N P Q m f (k + 1) h) + lam ^ (k + 1) * D ^ (k + 1) * κ := by
          rw [Nat.pow_succ T]; sampled_reorder
      _ = T ^ k * w * (D * (lam * sampledBy N P Q m f k h + D ^ k * κ)) +
            lam ^ (k + 1) * D ^ (k + 1) * κ := by rw [recur]
      _ = D * lam * (T ^ k * (w * sampledBy N P Q m f k h) + lam ^ k * D ^ k * κ) +
            T ^ k * w * (D * (D ^ k * κ)) := by
          rw [Nat.pow_succ lam, Nat.pow_succ D, Nat.left_distrib D, Nat.left_distrib, Nat.left_distrib (D * lam)]
          sampled_reorder
      _ = D * lam * (T ^ k * (D ^ k * κ) + lam ^ k * D ^ k * (w * f h)) +
            T ^ k * w * (D * (D ^ k * κ)) := by rw [ih]
      _ = T ^ (k + 1) * (D ^ (k + 1) * κ) + lam ^ (k + 1) * D ^ (k + 1) * (w * f h) := by
          rw [Nat.pow_succ T, Nat.pow_succ D, Nat.pow_succ lam, split, Nat.left_distrib (D * lam),
            Nat.left_distrib ((lam + w) ^ k), add_mul_split]
          sampled_reorder

end SampledGenerations

end Becoming
