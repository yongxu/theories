import RetestPrice
import EncounterRenewal

/-!
Two outputs at the protected event act on two pairs of sites on the old
integer line. No record of those outputs goes to the next reader. The
readout is the same local test before and after a contact. At this
deadline one local addition can restore the record for another reader.
-/

namespace LivingRecord

open Dao.Core.LocalRegeneration EncounterTrace EncounterRenewal
open Retest (Input Mask left both)

theorem profiles (x : Input) : x = left ∨ x = Retest.right ∨ x = both := by
  by_cases a : false ∈ x.val <;> by_cases b : true ∈ x.val
  · right; right; apply Subtype.ext; ext i; cases i <;> simp [both, a, b]
  · left; apply Subtype.ext; ext i; cases i <;> simp [left, a, b]
  · right; left; apply Subtype.ext; ext i; cases i <;> simp [Retest.right, a, b]
  · obtain ⟨i, h⟩ := x.property
    cases i <;> contradiction

/-- The first output cuts the inner pair. The second keeps the outer
pair from being cut. Both act before a *single* local time step. -/
def imprint (phase : Bool) (m : Mask) : State :=
  let inner := if false ∈ m then remove [1,2] (fresh phase) else fresh phase
  step (if true ∈ m then inner else remove [3,4] inner)

def shape (x : Input) (p : Bool) : State :=
  if true ∈ x.val then base (decide (false ∈ x.val)) p else twice p

theorem written (x : Input) (p : Bool) : imprint p x.val = shape x (!p) := by
  apply funext
  rcases profiles x with rfl | rfl | rfl
  · cases p <;> exact checked rfl (fun _ => rfl)
  · exact (cycles p).1
  · exact (strikes p).1

theorem quiet (x : Input) (p : Bool) (n : Nat) :
    evolve (shape x p) n = shape x (advance p n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolve, ih, advance]
    apply funext
    rcases profiles x with rfl | rfl | rfl
    · exact (cycles _).2.2
    · exact (cycles _).1
    · exact (cycles _).2.1

theorem hidden (p : Bool) (n : Nat) :
    central (evolve (imprint p Retest.right.val) n) =
    central (evolve (imprint p both.val) n) := by
  rw [written, written, quiet, quiet]
  cases advance (!p) n <;> rfl

/-- A single visit. The two observations refer to the states before
and after the same strike. The outgoing message is not retained here. -/
def message (before after : Bool) : Mask :=
  if before then left.val else if after then both.val else Retest.right.val

def touch (s : State) (powered : Bool) : Mask × State :=
  let mark := register s
  let t := hit s
  (message mark (register t), if powered && !mark then renew t else t)

private theorem strike (m p : Bool) : Same (hit (base m p)) (used m (!p)) := by
  cases m
  · exact (strikes p).1
  · exact (strikes p).2.1

theorem restore (m p : Bool) :
    renew (hit (base m p)) = base m (!p) ∧
    ¬ Service m (!p) (hit (base m p)) ∧
    ∀ i, Service m (!p) (addAt (hit (base m p)) i) ↔ i = address (hit (base m p)) :=
  ⟨funext (((oneWrite (strike m p)).2.2 _).mpr rfl), serviceIff (strike m p)⟩

private theorem ordinary (m p : Bool) (power : Bool) :
    touch (base m p) power =
      (message false m, if power then base m (!p) else used m (!p)) := by
  have day : register (base m p) = false := by cases m <;> cases p <;> rfl
  have night := (oneWrite (strike m p)).1
  unfold touch
  simp only [day, night, Bool.not_false, Bool.and_true, (restore m p).1]
  rw [funext (strike m p)]

private theorem spent (p : Bool) (power : Bool) :
    touch (twice p) power = (left.val, twice (!p)) := by
  have night : register (twice p) = true := by cases p <;> rfl
  simp [touch, night, message, funext (strikes p).2.2]

theorem again (x : Input) (p : Bool) :
    touch (shape x p) true = (x.val, shape x (!p)) := by
  rcases profiles x with rfl | rfl | rfl
  · exact spent p true
  · exact ordinary false p true
  · exact ordinary true p true

/-- The last report is still correct if the return action fails.
It is the *next* reader who encounters a different line. -/
theorem last (x : Input) (p power : Bool) :
    (touch (shape x p) power).1 = x.val := by
  rcases profiles x with rfl | rfl | rfl
  · exact congrArg Prod.fst (spent p power)
  · exact congrArg Prod.fst (ordinary false p power)
  · exact congrArg Prod.fst (ordinary true p power)

theorem collapse (p : Bool) :
    (touch (shape left p) false).2 = (touch (shape both p) false).2 :=
  (congrArg Prod.snd (spent p false)).trans (congrArg Prod.snd (ordinary true p false)).symm

/-- Even with power, if the controller forgets the pre-contact bit,
the whole contacted line does not determine what to restore. -/
theorem beforeMatters (p : Bool) (restoreOnly : State → State) :
    ¬ ∀ x : Input, restoreOnly (hit (shape x p)) = shape x (!p) := by
  intro ok
  have same : hit (shape left p) = hit (shape both p) :=
    (funext (strikes p).2.2).trans (funext (strikes p).2.1).symm
  have bad := congrArg register ((ok left).symm.trans ((congrArg restoreOnly same).trans (ok both)))
  cases p <;> exact Bool.noConfusion bad

#print axioms written
#print axioms quiet
#print axioms hidden
#print axioms restore
#print axioms again
#print axioms last
#print axioms collapse
#print axioms beforeMatters

end LivingRecord
