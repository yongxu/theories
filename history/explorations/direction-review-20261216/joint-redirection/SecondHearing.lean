import Hearing
import Agreement

/-!
The same certified two-place loss is decided through the actual
post-handoff roster. No one is given its truth value. Every missing
request matters to every exact decentralized implementation.
-/
set_option autoImplicit false
namespace JointDecision.SecondHearing
open Hearing RosterRevoke JointPracticeContinuation
open OrganizationalRuleInheritance (voters)
open AdmissionReach

def slots := deliveries [1,3]
def finalGate (s : State) (k : Nat) (_ : Unit) := gate s k slots
def eligible (i : Nat) := i = 1 ∨ i = 3

theorem one (C : Team Nat) :
    finalGate late 1 () C ↔ ∃ i, eligible i ∧ C i := by
  rw [finalGate, live _ _ (show inbox slots = some [1,3] from rfl),
      show voters late.org [1,3] = [1,3] from by decide]
  have cases' : (∃ i, eligible i ∧ C i) ↔ C 1 ∨ C 3 := by
    constructor
    · rintro ⟨_, rfl | rfl, h⟩
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact ⟨1, .inl rfl, h⟩
      · exact ⟨3, .inr rfl, h⟩
  rw [cases', ← signsIff C 1, ← signsIff C 3]
  simp only [List.filter_cons, List.filter_nil]
  cases signs C 1 <;> cases signs C 3 <;> decide

theorem two (C : Team Nat) :
    finalGate late 2 () C ↔ ∀ i, eligible i → C i := by
  rw [finalGate, live _ _ (show inbox slots = some [1,3] from rfl),
      show voters late.org [1,3] = [1,3] from by decide]
  have cases' : (∀ i, eligible i → C i) ↔ C 1 ∧ C 3 := by
    refine ⟨fun h => ⟨h 1 (.inl rfl), h 3 (.inr rfl)⟩, ?_⟩
    rintro ⟨a,b⟩ i (rfl | rfl)
    · exact a
    · exact b
  rw [cases', ← signsIff C 1, ← signsIff C 3]
  simp only [List.filter_cons, List.filter_nil]
  cases signs C 1 <;> cases signs C 3 <;> decide

def seen (i : Nat) (e : Fin 2) := (i = 1 ∧ e = 0) ∨ (i = 3 ∧ e = 1)
def agenda := loss (JointLoss.sys 1) (others 1) (JointLoss.sys 1).root (JointLoss.first 1)
def possible (s : State) (k : Nat) (V : Nat → Fin 2 → Prop) :=
  ∃ vote, Exact (read V) (fun _ => finalGate s k) agenda vote

theorem agendaEq : agenda = full := funext fun r => propext ((anySize 1).lossIff r)

theorem key (V : Nat → Fin 2 → Prop) :
    (possible late 2 V ↔ ∀ e, V 1 e ∨ V 3 e) ∧
    (possible late 1 V ↔ (∀ e, V 1 e) ∨ (∀ e, V 3 e)) := by
  unfold possible
  rw [agendaEq, allSign (g := finalGate late 2) (fun _ => increases _ _ _) two, oneSign (g := finalGate late 1) (fun _ => increases _ _ _) one]
  constructor
  · constructor
    · intro all e
      obtain ⟨i, rfl | rfl, h⟩ := all e
      · exact .inl h
      · exact .inr h
    · intro all e
      rcases all e with h | h
      · exact ⟨1, .inl rfl, h⟩
      · exact ⟨3, .inr rfl, h⟩
  · constructor
    · rintro ⟨_, rfl | rfl, h⟩
      · exact .inl h
      · exact .inr h
    · rintro (h | h)
      · exact ⟨1, .inl rfl, h⟩
      · exact ⟨3, .inr rfl, h⟩

theorem split :
    possible late 2 seen ∧ ¬ possible late 1 seen ∧
      ¬∃ vote, Sound (read seen) agenda vote ∧
        Exact (read seen) (fun _ => finalGate late 2) agenda vote := by
  have a : ¬ seen 1 1 := by simp [seen]
  have b : ¬ seen 3 0 := by simp [seen]
  refine ⟨(key seen).1.mpr ?_, fun ok => ((key seen).2.mp ok).elim
    (fun h => a (h 1)) (fun h => b (h 0)), ?_⟩
  · intro e
    have cases' : e = 0 ∨ e = 1 := by omega
    rcases cases' with rfl | rfl
    · exact .inl (.inl ⟨rfl,rfl⟩)
    · exact .inr (.inr ⟨rfl,rfl⟩)
  · rw [agendaEq, personalIff (g := finalGate late 2) (fun _ => increases _ _ _)]
    exact fun h => a ((two _).mp (h.1 ()) 1 (.inl rfl) 1)

/-- No later message, timing or observation can repair the other order
of admission and departure under the unmodified institutional moves. -/
theorem noSecond (es : List Event) (s : State) (path : run narrowPracticed es = some s)
    (V : Nat → Fin 2 → Prop) : ¬ possible s 2 V := by
  rintro ⟨rule, ok⟩
  have no := (timing.2.2.2.2.2.2.2.2.2)
  rw [agendaEq] at ok
  exact no ⟨es, s, _, path, (ok _ ()).mpr (fun _ => trivial)⟩

end JointDecision.SecondHearing
