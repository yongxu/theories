import PairRelay

/-!
# A passive two-station route with no release decision

Each light removed from the cue line visits the entry station now
and the second station one tick later. At each station it participates
in the ordinary neighbourhood vote. A site already occupied counts
once. Every tick the line advances and the previous light leaves.
No fullness test, simultaneous release, free lamp or clock is needed.
The coordinate origin is set by the entry station. Thus h is the
difference between the two arbitrary translations.
-/

namespace ThroughVote

open Dao.Core.LocalRegeneration EncounterTrace WornPaths FixedContact TwoPassages
open TwoDrops PairRelay WorkReserve

structure Track where
  previous : Port
  line : State

def castAt (p : Port) (h i : Int) :=
  (p.1 && decide (i = 1+h)) || (p.2 && decide (i = 2+h))

def votes (h : Int) (w : Track) (now : Port) : State :=
  fun i => w.line i || castAt w.previous h i || castAt now 0 i

def flow (h : Int) (w : Track) (now : Port) : Track :=
  ⟨now, step (votes h w now)⟩

def track (h : Int) (p : Bool) : Nat → Track
  | 0 => ⟨(false,false),dark⟩
  | n+1 => flow h (track h p n) (mouth (struck p n))

def cue (h z : Int) (p : Bool) : Cue :=
  fun n => struck p n 1 || (track h p n).line z

def second (h : Int) (p : Bool) :=
  step (TwoDrops.pair (address p + h) (address (!p)))
def third (h : Int) (p : Bool) :=
  step (fun i => second h p i || decide (i = address (!p) + h))

private theorem pass (p : Bool) (h i : Int) :
    castAt (p,!p) h i = decide (i = address p+h) := by
  cases p <;> simp [castAt,address]

/-- One passage through the first station alone cannot seed the field. -/
theorem first (h : Int) (p : Bool) :
    (track h p 1).previous = (p,!p) ∧ Same (track h p 1).line dark := by
  refine ⟨(removed p).1,?_⟩
  apply singleDies
  intro i j ei ej
  unfold votes at ei ej
  rw [(removed p).1,pass] at ei ej
  exact (of_decide_eq_true (show decide (i = address p+0) = true from ei)).trans
    (of_decide_eq_true (show decide (j = address p+0) = true from ej)).symm

theorem two (h : Int) (p : Bool) :
    (track h p 2).previous = (!p,p) ∧ Same (track h p 2).line (second h p) := by
  refine ⟨(removed p).2.1,?_⟩
  apply Same.step
  intro i
  unfold votes
  rw [(first h p).2 i,(first h p).1,(removed p).2.1,pass,
    show (!p,p) = (!p,!(!p)) by cases p <;> rfl,pass]
  unfold dark TwoDrops.pair
  rw [Int.add_zero]
  by_cases l : i = address p + h <;> by_cases r : i = address (!p) <;> simp [l,r]

theorem three (h : Int) (p : Bool) :
    Same (track h p 3).line (third h p) := by
  apply Same.step
  intro i
  unfold votes
  rw [(two h p).2 i,(two h p).1,(removed p).2.2 0,
    show (!p,p) = (!p,!(!p)) by cases p <;> rfl,pass]
  dsimp only
  cases second h p i <;> cases decide (i = address (!p) + h) <;> rfl

theorem free (h : Int) (p : Bool) (n : Nat) :
    Same (track h p (n+3)).line (evolve (third h p) n) := by
  induction n with
  | zero => exact three h p
  | succ n ih =>
    apply Same.step
    intro i
    have prev : (track h p (n+3)).previous = (false,false) := (removed p).2.2 n
    unfold votes
    rw [prev,(removed p).2.2 (n+1),ih i]
    cases evolve (third h p) n i <;> rfl

theorem firstTwo (h z : Int) (p : Bool) : cue h z p 0 = p ∧ cue h z p 1 = !p := by
  refine ⟨by cases p <;> rfl,?_⟩
  change (fromLine p 1 || (track h p 1).line z) = _
  rw [(first h p).2 z,(fades p).2.1]
  cases p <;> rfl

theorem after (h z : Int) (p : Bool) (n : Nat) :
    cue h z p (n+3) = evolve (third h p) n z := by
  change (fromLine p (n+3) || (track h p (n+3)).line z) = _
  rw [(fades p).2.2 (n+1),(free h p n) z]
  rfl

#print axioms first
#print axioms two
#print axioms three
#print axioms free
#print axioms firstTwo
#print axioms after

end ThroughVote
