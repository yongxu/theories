import SpentSignal
import TrialTimes

/-!
# Remove the prescribed first two readings

A stationary observer may read the ENTIRE current cue line. There
are no restrictions on the six values at reachable states. Success
for every initial phase pair forces exactly two tables, which are
inverses of one another. This statement concerns this particular
coupling and the restart rule, not life or learning in general.
-/

namespace AllReaders

open Dao.Core.LocalRegeneration EncounterTrace TwoPassages WornPaths Restart TrialTimes

structure Reader where
  output : State → Bool
  same : ∀ {s t}, Same s t → output s = output t

def tape (r : Reader) (p : Bool) : Cue := fun i => r.output (struck p i)

def Universal (r : Reader) :=
  ∀ (u : Device) (b p : Bool), Ready u b → Settles u (tape r p)

def Table (r : Reader) (k : Bool) :=
  ∀ p, r.output (fresh p) = (p ^^ k) ∧ r.output (once p) = (p ^^ k) ∧
    r.output (twice p) = !(p ^^ k)

theorem single (r : Reader) {u : Device} {b : Bool} (h : Ready u b) (p : Bool) :
    Settles u (tape r p) ↔
    Good b (r.output (fresh p)) (r.output (once (!p))) ∨
    Good b (r.output (twice p)) (r.output (twice (!p))) := by
  have e (n : Nat) : tape r p (n+2) = r.output (twice (advance p n)) :=
    r.same (SpentSignal.spent p n)
  have loop (n : Nat) : tape r p (n+4) = tape r p (n+2) := by
    rw [e (n+2),e n,advance,advance]
    cases advance p n <;> rfl
  have second : tape r p 1 = r.output (once (!p)) := r.same (strikes p).1
  apply (periodic h loop).trans
  rw [second,e 0,e 1]
  exact Iff.rfl

/-- The two possible work phases require two different pairs. -/
theorem cover (x y u v : Bool) :
    ((Good false x y ∨ Good false u v) ∧ (Good true x y ∨ Good true u v)) ↔
      y = !x ∧ u = !x ∧ v = x := by
  unfold Good
  cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem exact (r : Reader) : Universal r ↔ ∃ k, Table r k := by
  constructor
  · intro yes
    have e (p : Bool) := (cover (r.output (fresh p)) (r.output (once (!p)))
          (r.output (twice p)) (r.output (twice (!p)))).mp
        ⟨(single r (initial false false p p p p) p).mp
            (yes _ _ p (initial false false p p p p)),
          (single r (initial false true p p p p) p).mp
            (yes _ _ p (initial false true p p p p))⟩
    have a := e false
    have b := e true
    have k : r.output (fresh true) = !(r.output (fresh false)) := b.2.2.symm.trans a.2.1
    refine ⟨r.output (fresh false),?_⟩
    intro p
    cases p
    · have l : r.output (once false) = !(!(r.output (fresh false))) :=
        b.1.trans (congrArg Bool.not k)
      have v := a.2.1
      change _ ∧ r.output (once false) = _ ∧ _
      rw [l,v]
      cases r.output (fresh false) <;> exact ⟨rfl,rfl,rfl⟩
    · have v : r.output (once true) = !(r.output (fresh false)) := a.1
      have w : r.output (twice true) = r.output (fresh false) := a.2.2
      rw [k,v,w]
      cases r.output (fresh false) <;> exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨k,t⟩ u b p h
    apply (single r h p).mpr
    rw [(t p).1,(t (!p)).2.1,(t p).2.2,(t (!p)).2.2]
    unfold Good
    cases k <;> cases b <;> cases p <;> decide

/-- No loss of generality in using a reader that respects pointwise
equality. This one bridge invokes function extensionality. -/
def ofFunction (f : State → Bool) : Reader :=
  ⟨f,fun h => congrArg f (funext h)⟩

#print axioms single
#print axioms cover
#print axioms exact
#print axioms ofFunction

end AllReaders
