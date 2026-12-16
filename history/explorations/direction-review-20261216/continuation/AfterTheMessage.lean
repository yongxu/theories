import NecessaryReadings

/-! Change only the ordering assumption. After the last transmission,
insert one unobserved successful removal, with the same timing and size
in both cases. Even the complete input up to the decision now collides. -/
set_option autoImplicit false
namespace ContinuationChoice.Encounter.Field.Renew
open Composite
open JointDecision.Attempts.Futures.Handoff
open Four
set_option maxRecDepth 4096

def late (j : Change) := copies 0 ++ [j.call]
def delayed (j : Change) := (late j).foldl act initial

/-- Even the complete list of receptions at f, both role histories,
the time, current registers and the incoming bit at the next meeting
can be made available. There are no other inputs in this test. -/
def evidence (j : Change) :=
  let L := Shared.prior ++ late j
  let past := Roles.hear source (fun _ => []) L
  let s := delayed j
  (L.length,s.scene.stock.card,past c,past f,tape initial (late j),
   read s c,read s f,(read s c).out)

set_option maxHeartbeats 4000000 in
theorem swapped :
    (∀ j, Live initial.scene.stock (late j) ∧ quiet initial (late j) = true ∧
      enabled (delayed j).scene.stock c f) ∧
    evidence .first = evidence .second ∧
    v ∈ (delayed .first).scene.stock ∧ v ∉ (delayed .second).scene.stock := by
  refine ⟨?_,?_,by decide,by decide⟩
  · intro j
    cases j <;> simp only [late,copies,List.cons_append,List.nil_append,Change.call,Live] <;> decide
  · simp only [evidence,Prod.mk.injEq]
    repeat' first | apply And.intro | decide

theorem lateLimit (π : Nat × Nat × Roles.Word × Roles.Word × Tape × Mark × Mark × Bool → Bool) :
    ¬ ∀ j, both 1 (delayed j).scene.stock c f (π (evidence j)) := by
  intro ok
  have which (j : Change) :
      π (evidence j) = true ↔ v ∈ (delayed j).scene.stock := by
    rw [← products.2.1]
    exact (criterion (swapped.1 j).2.2 _).mp (ok j)
  have yes := (which .first).mpr swapped.2.2.1
  rw [swapped.2.1] at yes
  exact swapped.2.2.2 ((which .second).mp yes)

end ContinuationChoice.Encounter.Field.Renew
