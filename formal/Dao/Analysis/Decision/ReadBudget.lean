import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spending a finite stock on erasure readings

**Main theorem.** `readAllOptimal`: under the replenished erasure-reading Bellman recursion, spending a read whenever stock and opportunities remain achieves the optimal horizon survival value.

At each round a correct guess has probability one half. Each paid read
independently reveals the answer with probability `p`, otherwise it reports
an erasure. An error ends the run. The stock is replenished by `r` after a
correct answer. The objective is to finish every round, with no terminal
value for unused stock.

The Bellman recursion specifies these assumptions. Its solution always
permits another read when both stock and opportunities remain. Ties matter,
since a unit saved now may be just as useful in a later round.
-/

namespace Dao.Analysis.Decision.ReadBudget

noncomputable section

/-- The continuation after success, including any replenishment, is `W`.
The arguments after `W` are remaining read opportunities and current stock. -/
def turn (p : ℝ) (W : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, b => W b / 2
  | _ + 1, 0 => W 0 / 2
  | m + 1, b + 1 => max (W (b + 1) / 2) (p * W b + (1 - p) * turn p W m b)

/-- An extra unit of stock improves the continuation by at most a factor `1 + p`. -/
def BoundedGrowth (p : ℝ) (W : ℕ → ℝ) : Prop :=
  (∀ b, 0 ≤ W b) ∧ ∀ b, W (b + 1) ≤ (1 + p) * W b

variable {p : ℝ} {W : ℕ → ℝ}

theorem guessLeTurn (p : ℝ) (W : ℕ → ℝ) (m b : ℕ) : W b / 2 ≤ turn p W m b := by
  cases m with
  | zero => rw [turn]
  | succ m =>
    cases b with
    | zero => rw [turn]
    | succ b => rw [turn]; exact le_max_left _ _

/-- The two contributions are the slack in the growth bound and the value
of further attempts after an erasure. -/
theorem readAdvantage (p : ℝ) (W : ℕ → ℝ) (m b : ℕ) :
    p * W b + (1 - p) * turn p W m b - W (b + 1) / 2 =
      ((1 + p) * W b - W (b + 1)) / 2 + (1 - p) * (turn p W m b - W b / 2) := by
  ring

theorem readGeGuess (hp : p ≤ 1) (h : BoundedGrowth p W) (m b : ℕ) :
    W (b + 1) / 2 ≤ p * W b + (1 - p) * turn p W m b := by
  rw [← sub_nonneg, readAdvantage]
  exact add_nonneg (div_nonneg (sub_nonneg.mpr (h.2 b)) (by norm_num))
    (mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr (guessLeTurn p W m b)))

theorem turnRead (hp : p ≤ 1) (h : BoundedGrowth p W) (m b : ℕ) :
    turn p W (m + 1) (b + 1) = p * W b + (1 - p) * turn p W m b := by
  rw [turn, max_eq_right (readGeGuess hp h m b)]

/-- The same growth bound holds at the beginning of the round. -/
theorem turnGrowth (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : BoundedGrowth p W) (m : ℕ) :
    BoundedGrowth p (turn p W m) := by
  refine ⟨fun b => (div_nonneg (h.1 b) (by norm_num : (0 : ℝ) ≤ 2)).trans
    (guessLeTurn p W m b), ?_⟩
  induction m with
  | zero =>
    intro b
    rw [turn, turn]
    linarith only [h.2 b]
  | succ m ih =>
    intro b
    rw [turnRead hp1 h]
    cases b with
    | zero =>
      have hz : turn p W m 0 = W 0 / 2 := by cases m <;> rw [turn]
      rw [hz, turn]
      exact le_of_eq (by ring)
    | succ b =>
      rw [turnRead hp1 h]
      have a := mul_le_mul_of_nonneg_left (h.2 b) hp0
      have c := mul_le_mul_of_nonneg_left (ih b) (sub_nonneg.mpr hp1)
      linarith only [a, c]

/-- Optimal probability of completing the listed rounds, in order.
Each entry limits the number of queries in its round. -/
def horizon (p : ℝ) (r : ℕ) : List ℕ → ℕ → ℝ
  | [] => fun _ => 1
  | m :: ms => turn p (fun b => horizon p r ms (b + r)) m

theorem BoundedGrowth.replenish (h : BoundedGrowth p W) (r : ℕ) :
    BoundedGrowth p (fun b => W (b + r)) :=
  ⟨fun b => h.1 (b + r), fun b => by simpa only [Nat.succ_add] using h.2 (b + r)⟩

theorem horizonGrowth (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) (ms : List ℕ) :
    BoundedGrowth p (horizon p r ms) := by
  induction ms with
  | nil =>
    rw [horizon]
    exact ⟨fun _ => zero_le_one, fun _ => by dsimp; linarith only [hp0]⟩
  | cons m ms ih =>
    rw [horizon]
    exact turnGrowth hp0 hp1 (ih.replenish r) m

theorem horizonRead (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r m b : ℕ) (ms : List ℕ) :
    horizon p r ((m + 1) :: ms) (b + 1) =
      p * horizon p r ms (b + r) + (1 - p) * horizon p r (m :: ms) b := by
  rw [horizon, horizon]
  exact turnRead hp1 ((horizonGrowth hp0 hp1 r ms).replenish r) m b

/-- Value of committing to read until a reveal, exhaustion or the deadline.
There is no maximization in this recursion. -/
def readAll (p : ℝ) (r : ℕ) : List ℕ → ℕ → ℝ
  | [], _ => 1
  | 0 :: ms, b => readAll p r ms (b + r) / 2
  | (_ + 1) :: ms, 0 => readAll p r ms r / 2
  | (m + 1) :: ms, b + 1 =>
    p * readAll p r ms (b + r) + (1 - p) * readAll p r (m :: ms) b
termination_by ms b => (ms.length, b)

theorem readAllOptimal (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) (ms : List ℕ) (b : ℕ) :
    readAll p r ms b = horizon p r ms b := by
  induction ms generalizing b with
  | nil => rw [readAll, horizon]
  | cons m ms ih =>
    induction m generalizing b with
    | zero => rw [readAll, ih, horizon, turn]
    | succ m im =>
      cases b with
      | zero => rw [readAll, ih, horizon, turn, Nat.zero_add]
      | succ b => rw [readAll, ih, im, horizonRead hp0 hp1]

end

end Dao.Analysis.Decision.ReadBudget
