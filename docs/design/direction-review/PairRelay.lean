import SpentSignal
import TwoDrops
import TrialTimes

/-!
# The two lost lights can build the next signal

The first light removed at a cue contact waits in a two-position
buffer. Coincidence with a second arrival releases both, translated
by fixed offsets a and d, onto an initially empty second line after
the local step. A collision at the same address coalesces. There is
no independent phase source, clock, extra light or inverted readout.
The buffer, transport, two-line read and coincidence rule are supplied.
-/

namespace PairRelay

open Dao.Core.LocalRegeneration EncounterTrace WornPaths TwoPassages FixedContact
open Restart TrialTimes TwoDrops

structure Store where
  held : Port
  out : State

def vacant : Store := ⟨(false,false),dark⟩
def site (e : Port) : Int := if e.1 then 1 else 2
def address (p : Bool) : Int := if p then 1 else 2

def collect (a d : Int) (w : Store) (e : Port) : Store :=
  if any w.held && any e then
    ⟨(false,false),fun i => step w.out i ||
      TwoDrops.pair (site w.held + a) (site e + d) i⟩
  else ⟨(w.held.1 || e.1,w.held.2 || e.2),step w.out⟩

def cache (a d : Int) (p : Bool) : Nat → Store
  | 0 => vacant
  | n+1 => collect a d (cache a d p n) (mouth (struck p n))

def signal (a d z : Int) (p : Bool) : Cue :=
  fun t => struck p t 1 || (cache a d p t).out z

def load (a d : Int) (p : Bool) :=
  TwoDrops.pair (address p + a) (address (!p) + d)

/-- Exactly one of the two removed sites is lit on each of the
first two contacts. Every later contact has nothing to remove. -/
theorem removed (p : Bool) :
    mouth (struck p 0) = (p,!p) ∧ mouth (struck p 1) = (!p,p) ∧
    ∀ n, mouth (struck p (n+2)) = (false,false) := by
  refine ⟨by cases p <;> rfl,by cases p <;> rfl,fun n => ?_⟩
  unfold mouth
  rw [SpentSignal.spent p n 1,SpentSignal.spent p n 2]
  cases advance p n <;> rfl

theorem heldOnce (a d : Int) (p : Bool) :
    (cache a d p 1).held = (p,!p) ∧ Same (cache a d p 1).out dark := by
  cases p <;> exact ⟨rfl,fun _ => rfl⟩

theorem born (a d : Int) (p : Bool) (n : Nat) :
    (cache a d p (n+2)).held = (false,false) ∧
    Same (cache a d p (n+2)).out (evolve (load a d p) n) := by
  induction n with
  | zero => cases p <;> exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    change (collect _ _ _ (mouth (struck p (n+2)))).held = _ ∧
      Same (collect _ _ _ (mouth (struck p (n+2)))).out _
    unfold collect
    rw [ih.1,(removed p).2.2 n]
    exact ⟨rfl,ih.2.step⟩

theorem only (a d z : Int) (p : Bool) :
    signal a d z p 0 = p ∧ signal a d z p 1 = !p ∧
    ∀ n, signal a d z p (n+2) = evolve (load a d p) n z := by
  refine ⟨by cases p <;> rfl,by cases p <;> rfl,fun n => ?_⟩
  change (fromLine p (n+2) || (cache a d p (n+2)).out z) = _
  rw [(fades p).2.2 n,(born a d p n).2 z]
  rfl

theorem periodic (a d z : Int) (p : Bool) (n : Nat) :
    signal a d z p (n+6) = signal a d z p (n+4) := by
  have g := (only a d z p).2.2
  rw [g (n+4), g (n+2)]
  exact afterTwo _ _ n z

def Works (a d z : Int) := ∀ u b p, Ready u b → Settles u (signal a d z p)

def Crosses (a d z : Int) (p : Bool) :=
  Good p (evolve (load a d p) 2 z) (evolve (load a d p) 3 z)

theorem individual {u : Device} {b : Bool} (h : Ready u b) (a d z : Int) (p : Bool) :
    Settles u (signal a d z p) ↔ p ≠ b ∨ Crosses a d z p := by
  apply (afterFour h (periodic a d z p)).trans
  obtain ⟨i,j,g⟩ := only a d z p
  rw [i,j,g 2,g 3]
  by_cases k : p = b
  · subst p
    unfold Crosses Good
    cases b <;> exact ⟨Or.imp (fun h r => Bool.noConfusion h.1) id,
      Or.imp (fun h => False.elim (h rfl)) id⟩
  · have ok : Good b p (!p) := by
      unfold Good
      revert k
      cases p <;> cases b <;> decide
    exact ⟨fun _ => Or.inl k,fun _ => Or.inl ok⟩

theorem both (a d z : Int) :
    Works a d z ↔ Crosses a d z false ∧ Crosses a d z true := by
  constructor
  · intro w
    have e (p : Bool) : Crosses a d z p := by
      have h := initial false p p p p p
      exact ((individual h a d z p).mp (w _ p p h)).resolve_left (fun f => f rfl)
    exact ⟨e false,e true⟩
  · rintro ⟨l,r⟩ u b p h
    apply (individual h _ _ _ _).mpr
    right
    cases p
    · exact l
    · exact r

#print axioms removed
#print axioms heldOnce
#print axioms born
#print axioms only
#print axioms periodic
#print axioms individual
#print axioms both

end PairRelay
