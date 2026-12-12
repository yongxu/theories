import EncounterSuccession

/-! Two successive full visits. Only the earlier visit can have its short
branch padded. The observer has a fixed probe, not a clock or a visit log. -/

namespace VisitTiming

open Dao.Core.LocalRegeneration EncounterStart EncounterSuccession

def between (x : Pair) (pad a : Bool) : Pair :=
  let z := visit x (a,true)
  if pad then padded z else z.state

private theorem nextReady {r : Bool} {x : Pair} (ok : Named r false x)
    (pad a : Bool) : Named r false (between x pad a) := by
  cases pad
  · have h := (relay ok (a,true)).2
    have paid : owed r (a,true) = false := by cases a <;> cases r <;> rfl
    rw [paid] at h
    exact h
  · obtain ⟨p,l⟩ := ok.1
    obtain ⟨q,t⟩ := ok.2.1
    exact ⟨⟨p,((lastVisit ok a false).2).trans l⟩,
           ⟨q,((lastVisit ok a true).2).trans t⟩,ok.2.2⟩

private theorem toggle {p q u : Bool} (h : (q != p) = u) : q = (p ^^ u) := by
  subst u
  cases p <;> cases q <;> rfl

/-- The two equations used in the native Wen example. The two source
comparisons occur only in the specification of the physical process. -/
theorem phases {r : Bool} {x : Pair} (ok : Named r false x) (j pad a b : Bool) :
    let y := between x pad a
    let p := side x j 0
    let q := side y j 0
    q = (p ^^ (!pad && (a == r))) ∧
      side (hand y (b,true)) j 0 = (q ^^ (b == r)) := by
  refine ⟨?_,toggle (lastVisit (nextReady ok pad a) b j).1⟩
  cases pad
  · exact toggle (lastVisit ok a j).1
  · apply ((lastVisit ok a j).2 0).trans
    cases side x j 0 <;> rfl

/-- In the ordinary protocol even the intermediate sample is dispensable. -/
theorem endpoints {r : Bool} {x : Pair} (ok : Named r false x) (j a b : Bool) :
    (side (hand (between x false a) (b,true)) j 0 == side x j 0) = (a == b) := by
  obtain ⟨mid,fin⟩ := phases ok j false a b
  rw [fin,mid]
  cases side x j 0 <;> cases r <;> cases a <;> cases b <;> rfl

/-- Fix the current main contact b. Every possible previous main contact
gives the same two complete lines in between, and the same final sample. -/
theorem collision {r : Bool} {x : Pair} (ok : Named r false x) (j b a : Bool) :
    (∀ k, Same (side (between x true a) k) (side x k)) ∧
    side (hand (between x true a) (b,true)) j 0 = (side x j 0 ^^ (b == r)) := by
  refine ⟨fun k => (lastVisit ok a k).2, ?_⟩
  rw [(phases ok j true a b).2]
  exact congrArg (fun v => v ^^ (b == r)) ((lastVisit ok a j).2 0)

/-- Both values of the old phase are reachable after an actual founding visit. -/
theorem founded (p : Bool) :
    let x := hand (virgin p p) (false,true)
    Named false false x ∧ side x false 0 = p := by
  exact ⟨history p p (false,true) [], by cases p <;> rfl⟩

#print axioms phases
#print axioms endpoints
#print axioms collision
#print axioms founded

end VisitTiming
