import Succession

/-! What exactly was borrowed when we joined two columns from
    two otherwise valid studies? The state includes the rest of the
    experimental script. Policy inputs can be projections of this state. -/
set_option autoImplicit false
namespace Participation.Switch
variable {S A : Type}
variable (advance : S → A → S) (award : S → A → Int)
    (low : S → Bool) (first later : S → A)

def applyRule (s : S) := if low s then later s else first s

def tally (count : S → Bool) (policy : S → A) : Nat → S → Int
  | 0, _ => 0
  | n+1, s => (if count s then award s (policy s) else 0) +
      tally count policy n (advance s (policy s))

def high (s : S) := !(low s)

def claimed (n : Nat) (s : S) :=
  tally advance award (high low) first n s + tally advance award low later n s

def realized (n : Nat) (s : S) :=
  tally advance award (fun _ => true) (applyRule low first later) n s

theorem twoParts (policy : S → A) (n : Nat) (s : S) :
    tally advance award (fun _ => true) policy n s =
      tally advance award (high low) policy n s + tally advance award low policy n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases h : low s <;> simp [tally,ih,high,h] <;> omega

theorem noMore (absorb : ∀ s a, low s = true → low (advance s a) = true)
    (policy : S → A) (n : Nat) (s : S) (h : low s = true) :
    tally advance award (high low) policy n s = 0 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [tally,ih _ (absorb _ _ h)]
    simp [high,h]

theorem before (absorb : ∀ s a, low s = true → low (advance s a) = true)
    (n : Nat) (s : S) :
    tally advance award (high low) (applyRule low first later) n s =
    tally advance award (high low) first n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases h : low s with
    | true => rw [noMore _ _ _ absorb _ _ s h,noMore _ _ _ absorb _ _ s h]
    | false =>
      rw [tally,tally,ih]
      simp only [applyRule,h,Bool.false_eq_true,↓reduceIte]

/-- Valid even if the first and second policies cross the threshold at
    different times. Neither matching counts nor equal crossing dates suffice. -/
theorem error (absorb : ∀ s a, low s = true → low (advance s a) = true)
    (n : Nat) (s : S) :
    claimed advance award low first later n s - realized advance award low first later n s =
      tally advance award low later n s -
      tally advance award low (applyRule low first later) n s := by
  unfold claimed realized
  rw [twoParts _ _ low,before _ _ _ _ _ absorb]
  omega

/-- Commonly used comparison: a loss earlier in one study reverses a
    later ranking even with exactly the same set of late windows. -/
theorem reversal (early late : Int) (benefit : 0 < late) :
    (early + late < 0 ∧ late > 0) ↔ late < -early := by omega

theorem printed :
    (30069: Int) - 25877 = 4192 ∧
    (22272: Int) - 29056 = -6784 ∧
    (52341: Int) - 54933 = -2592 ∧
    (255140: Int) - 242628 = 12512 := by decide

/- What the recipient may still do is a *family* of context answers.
    If replacing one population of receipts by another changes the answer
    to some question, a word that merges them cannot be an exact report. -/
open Inquiry Dao.Core.Observation
variable {T U V W M Q : Type} [DecidableEq W] [DecidableEq M]
variable (menu : Q → Menu T U V W) (word : T → M) (limit : Nat)

def remaining (q : Q) (B : List T) : Prop := (menu q).transfer limit B word

theorem exactForLater {Z : Type} (describe : List T → Z) :
    ExactSummary (remaining menu word limit) describe ↔
    ∀ B C, describe B = describe C → ∀ q,
      ((menu q).transfer limit B word = true ↔ (menu q).transfer limit C word = true) :=
  exactSummaryIffFibers _ _

end Participation.Switch
