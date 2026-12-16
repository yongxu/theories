import Repair

/-! One encounter that tests only delivery and one that tests both.
How do the two return connections have to differ? -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

def ruleOnly : Bits := (true,false)
def outletOnly : Bits := (false,true)
def both : Bits := (true,true)
def clear : Bits := (false,false)

/-- m is used on the first encounter, n on the second. -/
def sweep (probeFirst : Bool) (m n z : Bits) :=
  adjust (!probeFirst) n (adjust probeFirst m z)

def Universal (probeFirst : Bool) (m n : Bits) :=
  ∀ a b : Bool, sweep probeFirst m n (a,b) = clear

/-- Every choice of initial discrepancies and every pair of masks.
The masks are fixed before seeing the return, one for each encounter. -/
theorem classify (probeFirst : Bool) (m n : Bits) :
    Universal probeFirst m n ↔
      if probeFirst then m.1 ≠ m.2 ∧ n = both
      else m.2 = true ∧ n = ruleOnly := by
  obtain ⟨a,b⟩ := m
  obtain ⟨c,d⟩ := n
  revert probeFirst a b c d
  unfold Universal
  decide +kernel

theorem either_order (plain probe : Bits) :
    Universal false plain probe ∧ Universal true probe plain ↔
      plain = both ∧ probe = ruleOnly := by
  rw [classify,classify]
  obtain ⟨a,b⟩ := plain
  obtain ⟨c,d⟩ := probe
  revert a b c d
  decide

theorem min_returns (first : Bool) (m n : Bits)
    (all : Universal first m n) :
    (if first then 3 else 2) ≤ weight m + weight n := by
  rw [classify] at all
  cases first <;> rcases m with ⟨(_|_),(_|_)⟩ <;>
    simp [both,ruleOnly] at all <;> rw [all] <;> decide

theorem attainable :
    Universal false outletOnly ruleOnly ∧ weight outletOnly + weight ruleOnly = 2 ∧
    Universal true ruleOnly both ∧ weight ruleOnly + weight both = 3 := by
  rw [classify,classify]
  decide

theorem cannot_freeze (first : Bool) (m : Bits) : ¬ Universal first m m := by
  rw [classify]
  obtain ⟨a,b⟩ := m
  cases a <;> cases b <;> cases first <;> decide

/-- If the first encounter tests both causes and the second tests
only delivery, sending the latter's return to the outlet alone leaves
a wrong rule exactly when delivery was initially reversed. -/
theorem one_left (z : Bits) : sweep true ruleOnly outletOnly z = (z.2,false) := by
  obtain ⟨a,b⟩ := z
  cases a <;> cases b <;> rfl

theorem charges (first : Bool) (m n z : Bits) :
    let billed := (if loss first z then weight m else 0) +
      (if loss (!first) (adjust first m z) then weight n else 0)
    billed ≤ weight m + weight n := by
  dsimp only
  split <;> split <;> omega

/-- For a universal scheme the bound is exact as an event count.
There is always a starting state where both encounters need recovery. -/
theorem both_fire (first : Bool) (m n : Bits) (ok : Universal first m n) :
    ∃ a b : Bool, loss first (a,b) = true ∧ loss (!first) (adjust first m (a,b)) = true := by
  rw [classify] at ok
  obtain ⟨a,b⟩ := m
  obtain ⟨c,d⟩ := n
  revert first a b c d
  decide +kernel

/-- Two samples with no knowledge of the kind of encounter. The
investigator may reset both wires arbitrarily after the first answer
and compute an arbitrary final pair from the two answers. -/
def Unmarked (between : Bool → Bits) (final : Bool → Bool → Bits) :=
  ∀ (probeFirst : Bool) (a b : Bool),
    let z := (a,b)
    let y := loss probeFirst z
    let test := between y
    let z' := (via test.1 a,via test.2 b)
    final y (loss (!probeFirst) z') = z

/-- For any intervening adjustment choose two hidden contexts
with identical observations. Even the first positive or negative
choice of corrective action need not have been prescribed. -/
theorem need_order (between : Bool → Bits) (final : Bool → Bool → Bits) :
    ¬ Unmarked between final := by
  intro ok
  obtain ⟨r,o⟩ := between false
  have a := ok false (!((between false).1)) false
  have b := ok true true true
  cases g : between false with
  | mk u v =>
    simp only [loss,via,Bool.false_and,Bool.true_and,Bool.false_eq_true,Bool.not_true,
      Bool.not_false,if_false,if_true,g] at a b
    cases u <;> cases v <;> simp_all

end Organizing.Ports.Drafts.Feedback.Arrival.Repair
