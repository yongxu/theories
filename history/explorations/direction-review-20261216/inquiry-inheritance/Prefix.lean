import Stake
import Mathlib.Data.Nat.Sqrt

/-!
# What the purchased prefix protects

The real job chooses the sign and magnitude of each forecast before the
corresponding return. During a batch only a running numerator is used.
The actual settlement is performed once. "Late" reserves the worst loss
of every past action until that same settlement.
-/
namespace Prefix
open Stake

def size (t w : ℕ) : ℕ :=
  min t (Nat.sqrt (1024*1024 + w/8) - 1024)

theorem largest (t w k : ℕ) :
    k ≤ size t w ↔ k ≤ t ∧ 8*(2048*k + k*k) ≤ w := by
  have big : 1024 ≤ Nat.sqrt (1024*1024 + w/8) := Nat.le_sqrt.mpr (by omega)
  have shift : k ≤ Nat.sqrt (1024*1024 + w/8) - 1024 ↔
      k+1024 ≤ Nat.sqrt (1024*1024 + w/8) := by omega
  rw [size, le_min_iff, shift, Nat.le_sqrt,
    show (k+1024)*(k+1024) = 1024*1024 + (2048*k+k*k) by ring]
  omega

def choose (t w : ℤ) : ℤ :=
  let a : ℤ := size t.natAbs w.toNat
  if t < 0 then -a else a

def loss (a : ℤ) := 2048*|a| + a^2
def pay (a : ℤ) (y : Bool) := 2048*a*(if y then 1 else -1) - a^2

theorem limited (t w : ℤ) (hw : 0 ≤ w) :
    8*loss (choose t w) ≤ w := by
  let a := size t.natAbs w.toNat
  have h : 8*(2048*a+a*a) ≤ w.toNat := ((largest _ _ _).mp (le_refl _)).2
  have hc : 8*(2048*(a:ℤ)+a*a) ≤ (w.toNat:ℤ) := by exact_mod_cast h
  rw [Int.toNat_of_nonneg hw] at hc
  have ha : |choose t w| = (a:ℤ) := by
    change |if t < 0 then -(a:ℤ) else a| = (a:ℤ)
    split <;> simp
  unfold loss
  rw [← sq_abs,ha,sq]
  exact hc

theorem lower (a : ℤ) (y : Bool) : -loss a ≤ pay a y := by
  have z : -|a| ≤ a*(if y then 1 else -1) := by
    cases y
    · rw [if_neg (by decide), mul_neg_one]
      exact neg_le_neg (le_abs_self _)
    · rw [if_pos rfl, mul_one]
      simpa using neg_le_neg (le_abs_self (-a))
  unfold loss pay
  linarith only [z]

def update (live : Bool) (a : ℤ) (y : Bool) : ℤ := if live then pay a y else -loss a

/-- In both protocols the returned amount is the actual numerator.
The state for setting the next magnitude can differ. -/
def run (live : Bool) : List (ℤ × Bool) → ℤ → ℤ
  | [], _ => 0
  | (t,y)::xs,w =>
    let a := choose t w
    pay a y + run live xs (w + update live a y)

theorem bounded (live : Bool) (xs : List (ℤ × Bool)) (w : ℤ) (hw : 0 ≤ w) :
    -w ≤ run live xs w := by
  induction xs generalizing w with
  | nil => rw [run]; omega
  | cons x xs ih =>
    obtain ⟨t,y⟩ := x
    let a := choose t w
    have cut : 8*loss a ≤ w := limited _ _ hw
    have low := lower a y
    have ok : 0 ≤ w + update live a y := by unfold update; split <;> omega
    have step := ih _ ok
    change -w ≤ pay a y + run live xs (w + update live a y)
    have visible : update live a y ≤ pay a y := by unfold update; split <;> omega
    omega

/-- Left and right are the balances *after* the opening and feedback
fee. Each account retains at least its own agreed reserve. -/
theorem retained (live : Bool) (xs : List (ℤ × Bool)) (l r a b : ℤ)
    (hl : a ≤ l) (hr : b ≤ r) :
    let z := run live xs (allowance 1024 (min (l-a) (r-b)))
    a ≤ l + income 1024 z ∧ b ≤ r + income 1024 z := by
  let u := min (l-a) (r-b)
  have ok : 0 ≤ allowance 1024 u := by unfold allowance u; norm_num; omega
  have h : -u ≤ income 1024 (run live xs (allowance 1024 u)) := by
    rw [rounded_iff 1024 (by decide)]
    have p := bounded live xs _ ok
    unfold allowance at p ⊢
    norm_num at p ⊢
    omega
  dsimp only
  unfold u at h
  omega

/-- A possible future that defeats the stronger requirement to protect
the whole original balance. Every chosen prediction gets the wrong sign.
This need not be a likely future. -/
def against (t : ℤ) : ℤ × Bool := (t,decide (t < 0))

theorem adverse (live : Bool) (ts : List ℤ) (w : ℤ) :
    run live (ts.map against) w ≤ 0 := by
  induction ts generalizing w with
  | nil => exact le_refl _
  | cons t ts ih =>
    have low : pay (choose t w) (decide (t < 0)) ≤ 0 := by
      by_cases neg : t < 0
      · simp only [pay, choose, if_pos neg, decide_eq_true neg, if_true, mul_one]
        linarith only [sq_nonneg (-(size t.natAbs w.toNat:ℤ)),
          Int.natCast_nonneg (size t.natAbs w.toNat)]
      · simp only [pay, choose, if_neg neg, decide_eq_false neg,
          Bool.false_eq_true, if_false, mul_neg_one]
        linarith only [sq_nonneg (size t.natAbs w.toNat:ℤ),
          Int.natCast_nonneg (size t.natAbs w.toNat)]
    rw [List.map_cons, against, run]
    exact add_nonpos low (ih _)

theorem noFreeOpening (live : Bool) (ts : List ℤ) (w fee : ℤ) (paid : 0 < fee) :
    income 1024 (run live (ts.map against) w) - fee < 0 := by
  have h := adverse live ts w
  by_contra! no
  have pos : 1 ≤ income 1024 (run live (ts.map against) w) := by omega
  rw [rounded_iff 1024 (by decide)] at pos
  norm_num at pos
  omega

#print axioms largest
#print axioms limited
#print axioms lower
#print axioms bounded
#print axioms retained
#print axioms adverse
#print axioms noFreeOpening
end Prefix
