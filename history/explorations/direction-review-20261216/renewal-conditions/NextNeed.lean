import Third

/-!
# Where to go before the next request

At a handoff the two existing bypass decisions already say who
will need a reactivation on the next tick. No width stream, worn
material, later landing, field bit or old answer enters the test.
This is a property of reachable paths with these pulse phases.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch.Walking

open Crew
open Relay (Stage)
open ReturnPass (Piece)
open ReturnMeeting (see)

/-- The old common stream applies to the first rotating user.
The other now has its own lifetime stream too. -/
structure Flows extends Input where
  other : Stream

def Flows.source (p : Flows) (b : Bool) := if b then p.widths else p.other

def tag (p : Flows) (b : Bool) := if b then p.first else p.second

def slot (b : Bool) (t : Nat) :=
  decide (t%2 = 1) && (clock true (t/2) == b)

def unit (p : Flows) (b : Bool) :=
  Relay.automatic (tag p b) (slot b) (p.source b)

theorem slots (b : Bool) (n : Nat) :
    slot b (2*n) = false ∧ slot b (2*n+1) = (clock true n == b) := by
  simp [slot,show (2*n+1)/2 = n by omega,show (2*n+1)%2 = 1 by omega]

theorem turns (b : Bool) : Recurrent (slot b) := by
  intro k
  by_cases e : clock true k = b
  · exact ⟨2*k+1,by omega,by dsimp only; rw [(slots _ _).2,e]; simp⟩
  have t : clock true (k+1) = b := by rw [clock]; cases b <;> simp_all
  exact ⟨2*(k+1)+1,by omega,by dsimp only; rw [(slots _ _).2,t]; simp⟩

theorem pause (p : Flows) (b : Bool) (n : Nat) :
    unit p b (2*n+1) = attend (unit p b (2*n)) false (p.source b (2*n)) := by
  rw [unit,Relay.automatic,(slots _ _).1]
  rfl

theorem rotate (p : Flows) (b : Bool) (n : Nat) :
    unit p b (2*(n+1)) =
      attend (unit p b (2*n+1)) (clock true n == b) (p.source b (2*n+1)) := by
  rw [show 2*(n+1) = 2*n+1+1 by omega,unit,Relay.automatic,(slots _ _).2]
  rfl

private theorem onLeft (p : Flows) (b : Bool) (n : Nat) :
    ∃ s : Stage, view (unit p b (2*n)) = s.frame ∧ s.frame.right = false := by
  induction n with
  | zero => exact ⟨.rest,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨s,h,d⟩ := ih
    rw [rotate,pause]
    have t := (Stage.agrees h false true (p.source b (2*n))).2.2
    have u := (Stage.agrees t (clock true n == b) true (p.source b (2*n+1))).2.2
    refine ⟨_,u,?_⟩
    cases s <;> first | contradiction | cases (clock true n == b) <;> cases p.source b (2*n+1) <;> rfl

def want (z : Device) := !(Relay.route true z)
def askClient (z : Bool × Device) := !(remember z.1 (see z.2.live)).2

theorem duePredicts (p : Flows) (b : Bool) (n : Nat) :
    used (unit p b (2*n+1)) true = want (unit p b (2*n)) := by
  obtain ⟨s,h,d⟩ := onLeft p b n
  have r (z : Device) :
      Relay.route true z = ((view z).right || decide (2 ≤ (view z).r) ||
        (decide (2 ≤ (view z).q) && true)) := by
    rcases z with ⟨⟨q,a,l,x⟩,g⟩
    cases a <;> cases x <;> rfl
  have t := (Stage.agrees h false true (p.source b (2*n))).2.2
  rw [pause,want,r,h]
  exact (Stage.agrees t true true true).2.1.trans (by cases s <;> first | rfl | contradiction)

private theorem pairOfSteps {x : Marked} (h : Reach x) (d : x.2.right = false)
    (a b : Bool) :
    (mark (mark x false a) true b).2.right = false ∧
    (mark x false a).2.spend true = !(divert x.1 x.2.right x.2.q) := by
  cases h with
  | here c | miss c => cases c <;> exact ⟨rfl,rfl⟩
  | _ => first | contradiction | exact ⟨rfl,rfl⟩

def hereNow (p : Flows) (t : Nat) :=
  ReturnFuel.path p.third (clock false) p.clientWidth t

theorem phase (p : Flows) (n : Nat) : (hereNow p (2*n)).2.right = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hereNow,show 2*(n+1) = 2*n+1+1 by omega,march,march,(odds n).1,(odds n).2]
    exact (pairOfSteps (reachable _ _ _ _) ih _ _).1

theorem clientPredicts (p : Flows) (n : Nat) :
    draws true (model p.toInput (2*n+1)).2 = askClient (model p.toInput (2*n)) := by
  rw [← spends]
  change (hereNow p (2*n+1)).2.spend true =
    !(divert (hereNow p (2*n)).1 (hereNow p (2*n)).2.right (hereNow p (2*n)).2.q)
  rw [hereNow,march,(odds n).1]
  exact (pairOfSteps (reachable _ _ _ _) (phase p n) _ false).2

#print axioms turns
#print axioms pause
#print axioms rotate
#print axioms duePredicts
#print axioms phase
#print axioms clientPredicts

end ReturnFuel.Rebuild.Fault.Front.Touch.Walking
