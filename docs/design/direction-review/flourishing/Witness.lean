import Selection

/-! Frozen cohort 30, site 0 erased in the first round.
    verify.py compares the actual score rows below with the replayed ledger.
    After fixing these numbers, the argument covers *all* clock assignments. -/
set_option autoImplicit false
namespace Meeting.Example30

abbrev Person := Fin 4

def row {α : Type} (a b c d : α) (i : Person) : α :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

/-- Input in order 01 02 03 12 13 23. No decision compares a diagonal. -/
def table (a b c d e f : ℤ) : Person → Person → ℤ :=
  row (row 0 a b c) (row a 0 d e) (row b d 0 f) (row c e f 0)

def allNew := table 264688 253945 213747 384132 226690 270471
def revert12 := table 264688 253945 213747 1760 226690 270471
def prior := table 826647 514856 939430 692225 851591 1033674

def accept : Person → Person := row 1 2 1 2
def revert : Person → Person := row 1 0 3 2
def stale : Person → Person := row 3 3 3 2

theorem unique {score : Person → Person → ℤ} {f g : Person → Person}
    (hf : Top score f) (hg : Top score g) : f = g := by
  funext i
  by_contra ne
  exact (lt_asymm ((hf i).2 _ (hg i).1 (Ne.symm ne))) ((hg i).2 _ (hf i).1 ne)

theorem scores :
    Top allNew accept ∧ Top revert12 revert ∧ Top prior stale ∧
    Top (table 826647 514856 939430 384132 851591 1033674) stale ∧
    Top (table 826647 514856 939430 1760 851591 1033674) stale := by
  unfold Top
  decide

abbrev atLoss (f : Person → Person) (j : Person) := lose (visits f) j

theorem opened : Can (atLoss accept 3) 0 3 := by
  have r : Route (atLoss accept 3) 0 1 1 :=
    Route.here.forward (j := 1) ⟨Or.inr rfl,by decide⟩ ⟨Or.inl rfl,by decide⟩
  exact viaRoute (r.forward (j := 2) ⟨Or.inr rfl,by decide⟩ ⟨Or.inr rfl,by decide⟩)

theorem separated (f : Person → Person) (lost a b : Person) (c : Person → Bool)
    (ne : c a ≠ c b)
    (sep : ∀ i k j, (i = j ∨ f i = j) → (k = j ∨ f k = j) → j ≠ lost → c i = c k) :
    ¬ Can (atLoss f lost) a b := by
  apply split c ne
  rintro j ⟨i,k,⟨vi,nj⟩,⟨vk,_⟩,diff⟩
  exact diff (sep i k j vi vk nj)

theorem blocked : ¬ Can (atLoss revert 3) 0 3 :=
  separated _ _ _ _ (row false false true true) (by decide) (by decide)

theorem original : ¬ Can (atLoss stale 3) 0 3 :=
  separated _ _ _ _ (row false false true true) (by decide) (by decide)

theorem cost : Can (atLoss revert 1) 0 1 ∧ ¬ Can (atLoss accept 1) 0 1 :=
  ⟨viaRoute (Route.here.forward (j := 0) ⟨Or.inl rfl,by decide⟩ ⟨Or.inr rfl,by decide⟩),
   separated _ _ _ _ (row false true true true) (by decide) (by decide)⟩

theorem consequence {f g : Person → Person} (yes : Top allNew f) (no : Top revert12 g) :
    Can (atLoss f 3) 0 3 ∧ ¬ Can (atLoss g 3) 0 3 ∧
    Can (atLoss g 1) 0 1 ∧ ¬ Can (atLoss f 1) 0 1 := by
  rw [unique yes scores.1,unique no scores.2.1]
  exact ⟨opened,blocked,cost⟩

end Meeting.Example30

namespace Meeting.Example48
open Example30 Dao.Core.Observation

def fresh := table 342087 454745 284811 477987 328693 140006
def back := table 342087 454745 284811 167790 328693 140006
def adopt : Person → Person := row 2 2 1 1
def undo : Person → Person := row 2 0 0 1

theorem recorded : Top fresh adopt ∧ Top back undo := by unfold Top; decide

/-- true denotes loss of site 0, false loss of site 2.
    A single decision about accepting the score change for 12. -/
def serves (loss accept12 : Bool) :=
  Can (atLoss (if accept12 then adopt else undo) (if loss then 0 else 2)) 0 3

theorem opposite (loss accept12 : Bool) : serves loss accept12 ↔ accept12 = loss := by
  cases loss <;> cases accept12
  · have r : Route (atLoss undo 2) 0 1 1 :=
      Route.here.forward (j := 0) ⟨Or.inl rfl,by decide⟩ ⟨Or.inr rfl,by decide⟩
    exact iff_of_true (viaRoute (r.forward (j := 1)
      ⟨Or.inl rfl,by decide⟩ ⟨Or.inr rfl,by decide⟩)) rfl
  · exact iff_of_false (separated adopt 2 0 3 (row false true true true)
      (by decide) (by decide)) (by decide)
  · exact iff_of_false (separated undo 0 0 3 (row false true false true)
      (by decide) (by decide)) (by decide)
  · have r : Route (atLoss adopt 0) 0 1 1 :=
      Route.here.forward (j := 2) ⟨Or.inr rfl,by decide⟩ ⟨Or.inr rfl,by decide⟩
    exact iff_of_true (viaRoute (r.forward (j := 1)
      ⟨Or.inl rfl,by decide⟩ ⟨Or.inr rfl,by decide⟩)) rfl

/-- The right action exists in either world. Does the decision-maker have
    enough information in time? Other scheduling options are excluded here. -/
theorem knowledge {Q : Type} (signal : Bool → Q) :
    Response.Shared (fun _ => True) signal serves ↔ signal false ≠ signal true := by
  classical
  constructor
  · intro h same
    exact Response.conflict trivial trivial same (fun a x y =>
      Bool.false_ne_true (((opposite false a).mp x).symm.trans ((opposite true a).mp y))) h
  · intro ne
    refine ⟨fun q => decide (q = signal true), fun l _ => (opposite _ _).mpr ?_⟩
    cases l <;> simp [ne]

/-- A third option, selected before the erasure. No prediction needed. -/
def repair : Person → Person := row 2 3 1 0

theorem repairWorks : Robust (visits repair) := by
  apply orbitSuffices
  have span : ∀ a b, a = b ∨ repair a = b ∨ repair (repair a) = b ∨
      repair (repair (repair a)) = b := by decide
  intro a b
  rcases span a b with rfl|rfl|rfl|rfl
  · exact .start
  · exact .next .start
  · exact .next (.next .start)
  · exact .next (.next (.next .start))

theorem noForecast {Q : Type} (signal : Bool → Q) :
    Response.Shared (fun _ => True) signal
      (fun (loss : Bool) (f : Person → Person) =>
        (∀ i, f i ≠ i) ∧ Can (atLoss f (if loss then 0 else 2)) 0 3) :=
  ⟨fun _ => repair,fun _ _ => ⟨show ∀ i, repair i ≠ i by decide,repairWorks _ _ _⟩⟩

end Meeting.Example48
