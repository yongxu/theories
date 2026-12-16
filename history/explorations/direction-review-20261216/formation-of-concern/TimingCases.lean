import StillWhileWaiting
import TwoReceipts

/- Cross-check the physical schedules, including the previous two-receipt
    process and an actual queue with no clock. Keep the test model out of
    the proof of the general result. -/
set_option autoImplicit false
namespace OrbitAudit.Stock.Dates.Timing.Tests
open Inquiry Receipts.Item

abbrev Good := Receipts.Item
abbrev A := Plan Good

structure OffPath where
  early : Bool
  move : Bool
  drop : Bool
  last : Bool

def allow (yes : Bool) (item : Good) : List Good := if yes then [item] else []

def supplier (r : OffPath) : Test A Good where
  offer
    | [] | [none] => [x]
    | [some _] => allow r.early y
    | [none,some _] => [y]
    | [some _,none] => allow r.move y
    | [none,none] => allow r.last x ++ allow r.drop y
    | _ => []
  advance p a := p ++ [a]

theorem holds (r : OffPath) : Observation (supplier r) [] x y :=
  ⟨by rw [target,legal_cons,legal_cons,legal_cons]
      simp [supplier,free,available]
      exact trivial, List.mem_cons_self .., by simp [supplier],by simp [supplier]⟩

def allowedPlan : Sheet Good → A → Bool
  | [],[] => true
  | _::ls,none::p => allowedPlan ls p
  | l::ls,some z::p => decide (z ∈ l ∧ some z ∉ p) && allowedPlan ls p
  | _,_ => false

theorem allowed_iff (ls : Sheet Good) (p : A) :
    allowedPlan ls p = true ↔ feasible ls p := by
  induction ls generalizing p with
  | nil => cases p <;> simp [allowedPlan,feasible]
  | cons l ls ih =>
    cases p with
    | nil => simp [allowedPlan,feasible]
    | cons a p =>
      cases a <;> simp [allowedPlan,feasible,ih,and_assoc]

def canDo {W : Type} (t : Test W Good) (s : W) (p : A) :=
  allowedPlan (along t s [] p) p

def test {W : Type} (t : Test W Good) (s : W) (a b c : Nat) : Bool :=
  let E := canDo t s (bothEarly x y)
  let M := canDo t s (moved x y)
  let O := canDo t s (skipped y)
  !(M && O) && (!E || (!O && decide (b*b < a*c)))

theorem computed {W : Type} (t : Test W Good) (s : W) (h : Observation t s x y)
    (d : Nat → Nat) (early : earlierBetter d) :
    test t s (d 3) (d 2) (d 1) = true ↔ ∃ u, wins d u t s (target x y) := by
  rw [Timing.exact early h]
  unfold question boundary can legal
  simp only [test,canDo,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,allowed_iff,decide_eq_true_eq]
  grind

#print axioms computed
end OrbitAudit.Stock.Dates.Timing.Tests
