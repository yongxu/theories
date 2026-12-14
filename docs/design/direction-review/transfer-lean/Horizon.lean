import Responsible

/-!
# Finite horizons and a single policy

Only the candidate actions at each range and request need finite
coverage. The horizon, the set of records and the number of physical
outcomes are unbounded. The tests at a horizon quantify over all
allowed outcomes. They are not observations sampled from a run.
-/

namespace Horizon

open Responsible Dao.Core.Handoff Dao.Core.Persistence

universe u
variable {S R A O : Type u} (L : Channel S R A O)
  (due : Range S → R → Prop) (goal : R → S → S → Prop)

def through : Nat → Range S → Prop
  | 0 => fun _ => True
  | n+1 => advance L due goal (through n)

theorem finite {X : Range S} (h : Ready L due goal X) (n : Nat) :
    through L due goal n X := by
  induction n generalizing X with
  | zero => trivial
  | succ n ih =>
    exact mono L due goal _ _ (fun _ live => ih live) X ((readyIff L due goal X).mp h)

private theorem shorter {m n : Nat} (le : m ≤ n) {X : Range S}
    (h : through L due goal n X) : through L due goal m X := by
  induction m generalizing n X with
  | zero => trivial
  | succ k ih =>
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ le).elim
    | succ n =>
      exact mono L due goal (through L due goal n) (through L due goal k)
        (fun _ t => ih (Nat.le_of_succ_le_succ le) t) X h

/-- An unbounded family of feasible depths has a single action
working at every depth if it has only finitely many candidates. -/
private theorem choose (p : A → Nat → Prop)
    (down : ∀ a m n, m ≤ n → p a n → p a m) (xs : List A)
    (all : ∀ n, ∃ a ∈ xs, p a n) : ∃ a, ∀ n, p a n := by
  induction xs with
  | nil => obtain ⟨_,m,_⟩ := all 0; nomatch m
  | cons x xs ih =>
    by_cases works : ∀ n, p x n
    · exact ⟨x,works⟩
    · have fail : ∃ n, ¬ p x n := Classical.byContradiction fun no =>
        works fun n => Classical.byContradiction fun e => no ⟨n,e⟩
      obtain ⟨k,bad⟩ := fail
      apply ih
      intro n
      obtain ⟨a,m,ok⟩ := all (k+n)
      cases m with
      | head => exact (bad (down x k _ (Nat.le_add_right _ _) ok)).elim
      | tail _ h => exact ⟨a,h,down _ _ _ (Nat.le_add_left _ _) ok⟩

def Menu := ∀ X d, due X d → ∃ xs : List A, ∀ a, Common L X d a → a ∈ xs

/-- All horizons suffice exactly when one can commit to a first
response with unbounded remaining depth at each such record. -/
theorem uniformIff :
    (∀ X, (∀ n, through L due goal n X) → Ready L due goal X) ↔
      ∀ X, (∀ n, through L due goal n X) → ∀ d, due X d →
        ∃ a, ∀ n, Accept L X d a (goal d) (through L due goal n) := by
  constructor
  · intro h X all d req
    obtain ⟨a,onA,safe,next⟩ := (readyIff L due goal X).mp (h X all) d req
    exact ⟨a,fun n => ⟨onA,safe,fun Y step => finite L due goal (next Y step) n⟩⟩
  · intro uniform
    apply gfpGreatest (K := fun X => ∀ n, through L due goal n X)
    intro X all d req
    obtain ⟨a,ok⟩ := uniform X all d req
    exact ⟨a,(ok 0).1,(ok 0).2.1,fun Y step n => (ok n).2.2 Y step⟩

theorem readyIffAll (menu : Menu L due) (X : Range S) :
    Ready L due goal X ↔ ∀ n, through L due goal n X := by
  refine ⟨fun h => finite L due goal h,?_⟩
  apply (uniformIff L due goal).mpr _ X
  intro Y all d req
  obtain ⟨xs,listed⟩ := menu Y d req
  apply choose (fun a n => Accept L Y d a (goal d) (through L due goal n)) _ xs
  · intro n
    obtain ⟨a,ok⟩ := (show advance L due goal (through L due goal n) Y from all (n+1)) d req
    exact ⟨a,listed a ok.1,ok⟩
  · intro a m n le ok
    exact ⟨ok.1,ok.2.1,fun Z step => shorter L due goal le (ok.2.2 Z step)⟩

#print axioms finite
#print axioms uniformIff
#print axioms readyIffAll

end Horizon
