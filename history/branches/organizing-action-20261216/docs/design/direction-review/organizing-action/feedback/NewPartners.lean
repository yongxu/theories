import Relay

/-! Implement the response using the physical trace. The two remaining
participants work together after all earlier sites have departed. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback

def respond (m : H) : Option Bool → H
  | some true => inject m (single true)
  | some false => m
  | none => if port m = none then m else spend m

def carries (m : H) (b : Bool) :=
  wire m = b ∧ outside m = if b then -1 else 0

theorem switched {m : H} {b : Bool} (e : carries m b) :
    carries (inject m (single true)) (!b) := by
  have len : (inject m (single true)).length = m.length + 1 := rfl
  rw [carries,wire_append _ _ _ len,e.1,inject_outside,e.2]
  cases b <;> decide

theorem step_carries {m : H} {b : Bool} (e : carries m b) (o : Option Bool) :
    carries (respond m o) (relay b o) := by
  rcases o with _|(_|_)
  · rw [respond,read_outside,e.2]
    cases b
    · exact e
    · have p : port m = some false := by rw [read_outside,e.2]; rfl
      rw [if_neg (by decide),spend,p]
      exact switched e
  · exact e
  · exact switched e

theorem remembers (xs : List (Option Bool)) :
    carries (xs.foldl respond []) (xs.foldl relay false) := by
  suffices all : ∀ (m : H) (b : Bool), carries m b →
      carries (xs.foldl respond m) (xs.foldl relay b) from all [] false ⟨rfl,rfl⟩
  intro m b ok
  induction xs generalizing m b with
  | nil => exact ok
  | cons o xs ih => exact ih _ _ (step_carries ok o)

/-- Earlier work has finished. There is no requirement that the ear
has settled yet. The old sites are absent from this state. -/
structure Window (w : Work) where
  desk : Desk
  prev : size desk.pages.previous = size w.u
  next : size desk.pages.next = 0

variable {w : Work}

def Window.early (q : Window w) (i : Nat) := min i (size q.desk.ear)
def Window.begin (q : Window w) (i : Nat) : Desk :=
  {q.desk with ear := drain q.desk.ear (q.early i)}

theorem Window.same_cost (q : Window w) (i : Nat) (d : H) :
    q.early i + size (visit d (q.begin i)).ear = size q.desk.ear := by
  rw [visit_ear,size,twice_outside]
  change q.early i + size (drain q.desk.ear (q.early i)) = _
  rw [drain_size,early]; omega

/-- The proof also tests arbitrary replacements for the new partner.
They see just the signed ports before the two visits and any remaining
recovery beats. All computation on this record is allowed. -/
def Window.partners (q : Window w) (i : Nat) (d : H)
    (learn : List (Option Bool) → H) : Lab w Bool where
  desk := restDesk (visit d (q.begin i))
  ready := (visit_pages d (q.begin i) (size w.u) q.prev q.next (by have := w.odd; omega)).1
  site x := if x then d else learn (reports (q.begin i).ear d)

def Window.transfers (q : Window w) (i : Nat) (learn : List (Option Bool) → H) :=
  ∀ d, (q.partners i d learn).time (pair true false) = 0

theorem Window.transfer_eq (q : Window w) (i : Nat) (learn : List (Option Bool) → H) :
    q.transfers i learn ↔
      ∀ d, wire (learn (reports (q.begin i).ear d)) = wire d := by
  simp only [transfers,Lab.test,Lab.route,partners,Bool.false_eq_true,if_false,if_true]
  simp [eq_comm]

theorem Window.required (q : Window w) (i : Nat) (learn : List (Option Bool) → H)
    (ok : q.transfers i learn) : size q.desk.ear ≤ i+1 := by
  rw [transfer_eq] at ok
  by_cases low : size (q.begin i).ear ≤ 1
  · change size (drain q.desk.ear (q.early i)) ≤ 1 at low
    rw [drain_size,early] at low; omega
  have g := ok []
  rw [blind _ (by omega) [] [quiet],ok] at g
  exact False.elim ((by decide : wire [quiet] ≠ wire []) g)

def learnHere (xs : List (Option Bool)) := xs.foldl respond []

theorem Window.possible (q : Window w) (i : Nat) :
    q.transfers i learnHere ↔ size q.desk.ear ≤ i+1 := by
  refine ⟨q.required i _,fun bound => ?_⟩
  rw [transfer_eq]
  intro d
  have low : size (q.begin i).ear ≤ 1 := by
    change size (drain q.desk.ear (q.early i)) ≤ 1
    rw [drain_size,early]; omega
  exact (remembers _).1.trans (succeeds _ _ low)

theorem Window.optimal (q : Window w) (i : Nat) :
    (∃ learn, q.transfers i learn) ↔ q.transfers i learnHere :=
  ⟨fun ⟨learn,e⟩ => (q.possible i).mpr (q.required _ learn e),fun e => ⟨_,e⟩⟩

namespace Fork
open Place

def window (w : Work) (late : Bool) : Window w where
  desk := (after w late).finish (pair a c)
  prev := (again (after w late).ready w.short 0 ((after w late).route a) ((after w late).route c)).1
  next := (again (after w late).ready w.short 0 ((after w late).route a) ((after w late).route c)).2.1

theorem opportunity (w : Work) (late : Bool) (i : Nat) :
    (∃ learn, (window w late).transfers i learn) ↔ late = true ∨ 0 < i := by
  rw [Window.optimal,Window.possible]
  change size (ear w late) ≤ i+1 ↔ _
  rw [size,residue_at]
  cases late <;> simp <;> omega

end Fork
end Organizing.Ports.Drafts.Feedback
