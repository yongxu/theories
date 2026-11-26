import TwoRoundResponse

/-!
# Which delivered messages permit a common report after a first action?

AI-written. Each arm selects its move before the hidden cell is drawn. Every cell occurs.
The successor records the move and the cell. The two readers must give the same truthful
tagged report on all its histories, with the column reader receiving a specified message.
-/

namespace Becoming.TwoRoundGrid

open Generative TwoRoundResponse OverlappingReadings.Grid

inductive First where
  | retain | spend

/-- The current situation is public and unique. A first move sets the record status,
and places no restriction on which of the four cells is drawn. -/
def plant : Process (First × Cell) First where
  step _ a next := next.1 = a

def initial : Unit → First × Cell := fun _ => (.spend, (false, false))

def choose (arm a : First) (_ : Unit) : Prop := a = arm

abbrev Run (arm : First) := History plant initial (choose arm)

def reach (arm : First) (cell : Cell) : Run arm := ⟨(), arm, (arm, cell), rfl, rfl⟩

def sameRow {arm : First} (h k : Run arm) : Prop := row h.next.2 k.next.2

def sameColumn {D : Type u} {arm : First} (message : First × Cell → D) (h k : Run arm) : Prop :=
  column h.next.2 k.next.2 ∧ message h.next = message k.next

/-- The first action is executable under either present reading. The same second
response must work for both next readings on all histories of that arm. -/
def Works {D : Type u} (arm : First) (message : First × Cell → D) : Prop :=
  let now := «共应» (fun _ _ : Unit => True)
    (fun a i => guarded plant (fun _ => True) a (initial i)) (choose arm)
  (now ∧ now) ∧ ∃ K, «共应» sameRow (fun a (h : Run arm) => correct a h.next.2) K ∧
    «共应» (sameColumn message) (fun a (h : Run arm) => correct a h.next.2) K

/-- Each reader can give a truthful tagged report independently at every reachable
successor, even if the delivered message carries nothing useful. -/
theorem separately_feasible {D : Type u} (arm : First) (message : First × Cell → D) :
    (∃ K, «共应» sameRow (fun a (h : Run arm) => correct a h.next.2) K) ∧
    (∃ K, «共应» (sameColumn message) (fun a (h : Run arm) => correct a h.next.2) K) :=
  ⟨⟨_, «依读而应则共应» (fun h : Run arm => h.next.2.1)
      (fun a h => correct a h.next.2) Sum.inl (fun _ => rfl)⟩,
   ⟨_, «共应之细» (fun _ _ related => related.1)
     («依读而应则共应» (fun h : Run arm => h.next.2.2)
       (fun a h => correct a h.next.2) Sum.inr (fun _ => rfl))⟩⟩

/-- For arbitrary message values, a shared response relation exists exactly when at each fixed
column the delivered message distinguishes the two possible rows. No choice of a decoder
or decision procedure for equality of messages is required. -/
theorem shared_iff_separates {D : Type u} (arm : First) (message : First × Cell → D) :
    Works arm message ↔ ∀ c, message (arm, (false, c)) ≠ message (arm, (true, c)) := by
  constructor
  · intro works c collision
    have conditions := (fixed_response_iff_paths plant (fun _ => True) initial (choose arm)
      (fun _ _ => True) (fun _ _ => True) sameRow (sameColumn message)
      (fun a (h : Run arm) => correct a h.next.2)).mp works
    obtain ⟨report, safe⟩ := conditions.2.2.2 (reach arm (false, c))
    have start := safe 0 _ rfl
    cases report with
    | inl b =>
      have across := safe 1 (reach arm (true, c)) ⟨reach arm (true, c), Or.inr ⟨rfl, collision⟩, rfl⟩
      exact Bool.noConfusion (Eq.trans (Eq.symm (show b = false from start))
        (show b = true from across))
    | inr b =>
      have across := safe 1 (reach arm (false, !c)) ⟨reach arm (false, !c), Or.inl rfl, rfl⟩
      have impossible := Eq.trans (Eq.symm (show b = c from start)) (show b = !c from across)
      cases c <;> exact Bool.noConfusion impossible
  · intro separates
    have now : «共应» (fun _ _ : Unit => True)
        (fun a i => guarded plant (fun _ => True) a (initial i)) (choose arm) :=
      ⟨fun a _ _ => ⟨trivial, ⟨(a, (false, false)), rfl⟩, fun _ _ => trivial⟩,
        fun _ => ⟨arm, rfl⟩, fun _ _ _ allowed _ => allowed⟩
    have byRow := «依读而应则共应» (fun h : Run arm => h.next.2.1)
      (fun a h => correct a h.next.2) Sum.inl (fun _ => rfl)
    refine ⟨⟨now, now⟩, _, byRow, «共应之细» ?_ byRow⟩
    intro h k together
    have status (x : Run arm) : x.next.1 = arm := x.step.trans x.permitted
    have recode (x : Run arm) : message (arm, x.next.2) = message x.next :=
      congrArg (fun a => message (a, x.next.2)) (status x).symm
    have same := (recode h).trans (together.2.trans (recode k).symm)
    have distinguish (x y : Cell) (col : x.2 = y.2)
        (equal : message (arm, x) = message (arm, y)) : x.1 = y.1 := by
      obtain ⟨a, c⟩ := x
      obtain ⟨b, d⟩ := y
      change c = d at col
      cases col
      cases a <;> cases b
      · rfl
      · exact False.elim (separates c equal)
      · exact False.elim (separates c equal.symm)
      · rfl
    exact distinguish _ _ together.1 same

inductive Substitute where
  | none | duplicate | independent

/-- Retention delivers the equality bit at time one. With the comparison spent,
a duplicate of the column can arrive at one, or an independently stored row at two.
Before the relevant deadline has elapsed, the reader receives no message. -/
def delivered (sub : Substitute) (deadline : Nat) : First × Cell → Option Bool
  | (.retain, (r, c)) => if 1 ≤ deadline then some (r == c) else none
  | (.spend, (r, c)) => match sub with
    | .none => none
    | .duplicate => if 1 ≤ deadline then some c else none
    | .independent => if 2 ≤ deadline then some r else none

/-- The five predeclared interventions differ only in the move, message and deadline.
In the two successful arms both can report the row. -/
theorem intervention_verdicts :
    Works .retain (delivered .none 1) ∧
    ¬ Works .spend (delivered .none 1) ∧
    ¬ Works .spend (delivered .duplicate 1) ∧
    ¬ Works .spend (delivered .independent 1) ∧
    Works .spend (delivered .independent 2) := by
  have collision (m : First × Cell → Option Bool)
      (same : m (.spend, (false, false)) = m (.spend, (true, false))) : ¬ Works .spend m :=
    fun works => (shared_iff_separates .spend m).mp works false same
  exact ⟨(shared_iff_separates .retain _).mpr (fun c => by cases c <;> decide),
    collision _ rfl, collision _ rfl, collision _ rfl,
    (shared_iff_separates .spend _).mpr (fun c => by cases c <;> decide)⟩

end Becoming.TwoRoundGrid
