import AtTheEdge

/-!
# Moving the point where the answer must be readable

Two ticks, one idle and one for actual requests. Give the first
request the nearer of the two interior sites, the second the other.
With no requests, follow the expanding edge instead. The old switch
is at its original absolute position throughout.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch.Walking

open Dao.Core.LocalRegeneration
open TripleGrowth (Solid stepSolid)

def localAt (s : State) (d : Int) : State := fun i => s (i+d)

theorem ballot (s : State) (d : Int) : localAt (step s) d = step (localAt s d) := by
  funext i
  unfold localAt step
  rw [show i+d-2 = i-2+d by omega,show i+d-1 = i-1+d by omega,
    show i+d+1 = i+1+d by omega,show i+d+2 = i+2+d by omega]

def pick (s : State) (d : Int) (a b : Bool) : State := fun i =>
  if i = 9+d then s i && !(a || b) else if i = 10+d then s i && !(a && b) else s i

def travel (d : Int) (a b : Bool) := if a || b then d else d+2

structure Holds (here : Bool) (s : State) (d : Int) : Prop where
  forward : 0 ≤ d
  lit : Solid s (-10) (9+d)
  stored : Stores here (localAt s d)

structure Ready (here : Bool) (s : State) (d : Int) : Prop where
  forward : 0 ≤ d
  lit : Solid s (-10) (10+d)
  offered : Offers here (localAt s d)

variable {here : Bool} {s : State} {d : Int}

theorem start (h : Bool) : Holds h (openAt h 0).field 0 := by
  have st := already h
  exact ⟨by decide,fun i l r => st.1 i l (by cases h <;> exact Int.le_trans r (by decide)),
    by rw [show localAt (openAt h 0).field 0 = (openAt h 0).field from
      by funext i; simp [localAt]]; exact st⟩

theorem Holds.read (q : Holds here s d) : register s (10+d) = here := by
  have e := q.stored.answer
  simpa only [localAt,register,show (10:Int)+1+d = 10+d+1 by omega] using e

theorem Holds.open (q : Holds here s d) : Ready here (idle s) d := by
  have f := q.forward
  have old := stationary (q.lit (-10) (by decide) (by omega)) (q.lit (-8) (by decide) (by omega))
  have far : 9 ≤ tip here := by cases here <;> decide
  have near := stationary (q.stored.1 (-10) (by decide) (by omega))
    (q.stored.1 (-8) (by decide) (by omega))
  rw [idle,old]
  refine ⟨f,fun i l r => stepSolid _ _ _ (by omega) q.lit i (by omega) (by omega),?_⟩
  have h := q.stored.offers
  rw [idle,near] at h
  rw [ballot]; exact h

theorem Ready.both (q : Ready here s d) : s (9+d) = true ∧ s (10+d) = true :=
  q.offered.both

theorem Ready.consume (q : Ready here s d) (a b : Bool) (on : (a || b) = true) :
    Holds here (idle (pick s d a b)) d := by
  have f := q.forward
  have cut : Solid (pick s d a b) (-10) (8+d) := by
    intro i l r
    rw [pick,if_neg (by omega),if_neg (by omega)]
    exact q.lit i l (by omega)
  have old := stationary (cut (-10) (by decide) (by omega)) (cut (-8) (by decide) (by omega))
  have rel : localAt (pick s d a b) d = drawAt (localAt s d) true (a && b) := by
    funext i
    simp only [localAt,pick,drawAt,on,show i+d = 9+d ↔ i = 9 by omega,
      show i+d = 10+d ↔ i = 10 by omega]
  rw [idle,old]
  refine ⟨f,fun i l r => stepSolid _ _ _ (by omega) cut i (by omega) (by omega),?_⟩
  rw [ballot,rel]
  have eq := renew q.offered (a && b)
  rwa [(normalVote q.offered true (a && b)).1] at eq

theorem Ready.follow (q : Ready here s d) : Holds here (idle s) (d+2) := by
  have f := q.forward
  have old := stationary (q.lit (-10) (by decide) (by omega)) (q.lit (-8) (by decide) (by omega))
  have far : 9 ≤ tip here := by cases here <;> decide
  have e : localAt (step s) (d+2) = fun i => step (localAt s d) (i+2) := by
    rw [← ballot]
    funext i
    rw [localAt,localAt,show i+(d+2) = i+2+d by omega]
  rw [idle,old]
  refine ⟨by omega,fun i l r => stepSolid _ _ _ (by omega) q.lit i (by omega) (by omega),?_⟩
  rw [e]
  exact ⟨fun i l r => stepSolid _ _ _ (by omega) q.offered.1 (i+2) (by omega) (by omega),
    fun h i l => rising (q.offered.2 h) (i+2) (by omega)⟩

theorem Ready.handoff (q : Ready here s d) (a b : Bool) :
    Holds here (idle (pick s d a b)) (travel d a b) := by
  unfold travel
  split
  · exact q.consume a b ‹_›
  · have m : pick s d a b = s := by
      cases a <;> cases b <;> first | contradiction | funext i; simp [pick]
    rw [m]
    exact q.follow

#print axioms ballot
#print axioms start
#print axioms Holds.read
#print axioms Holds.open
#print axioms Ready.both
#print axioms Ready.handoff

end ReturnFuel.Rebuild.Fault.Front.Touch.Walking
