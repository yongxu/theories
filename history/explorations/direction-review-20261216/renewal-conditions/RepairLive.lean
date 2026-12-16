import RepairRun

/-!
# Both draw, the line is rebuilt, neither trial is postponed

Use the old identical, automatic pressure-controlled devices and the
same two outlets. The added swap is controlled by the two raw left
contact sites, before withdrawals. There is no external timing input.
-/
namespace ReturnFuel.Rebuild

open Common (World take)
open Dao.Core.LocalRegeneration (Same)
open ReturnPass (Piece)
open Relay (trial route engage free)
open Trials

def supply (s : Device) (on : Bool) := on && engage s
def used (s : Device) (on : Bool) := draws (supply s on) s

def left (z : World) := used z.a (z.line (-7))
def right (z : World) := used z.b (z.line (-4))

def turn (x y : Bool) (z : World) : World :=
  ⟨advance (supply z.a (z.line (-7))) x (route true z.a) z.a,
   advance (supply z.b (z.line (-4))) y (route true z.b) z.b,
   service z.line (left z) (right z)⟩

def run (d e : Piece) (x y : Stream) : Nat → World
  | 0 => World.handoff d e
  | n+1 => turn (x n) (y n) (run d e x y n)

def single (d : Piece) := trial d (clock true) free
def request (d : Piece) (x : Stream) := take (single d) x

variable (d e : Piece) (x y : Stream)

theorem spacing : Spaced (request d x) (request e y) := by
  constructor
  · intro n h
    rcases h with h|h
    · exact drawNeedsPulse (w:=x) (i:=n) (Relay.access d (clock true) free) h
    · exact drawNeedsPulse (w:=y) (i:=n) (Relay.access e (clock true) free) h
  · intro i a b
    have ha := (Bool.and_eq_true _ _ |>.mp (Common.letsThrough d free x i a)).2
    have hb := (Bool.and_eq_true _ _ |>.mp (Common.letsThrough e free y i b)).2
    exact ⟨by simpa [request,single] using ha,by simpa [request,single] using hb⟩

def expected (n : Nat) : World :=
  ⟨(single d).go x n,(single e).go y n,line (request d x) (request e y) n⟩

/-- At the intermediate phase only −7 is lit. Both queues are
already supplied so the missing −4 light cannot change a draw. -/
theorem paidAsAlone (n : Nat) :
    left (expected d e x y n) = request d x n ∧
    right (expected d e x y n) = request e y n := by
  let u := request d x
  let v := request e y
  have sp : Spaced u v := spacing d e x y
  have mon (s : Device) (l b : Bool) (no : l = true → b = true)
      (yes : used s b = true → l = true) : used s l = used s b := by
    cases l <;> cases b <;> first | rfl | contradiction | skip
    exact (Bool.eq_false_iff.mpr (fun h => Bool.noConfusion (yes h))).symm
  have day := phase u v n
  have ha : line u v n (-7) = true → clock true n = true := by
    rw [actual sp n _,← day]
    cases scene u v n <;> decide
  have hb : line u v n (-4) = true → clock true n = true := by
    rw [actual sp n _,← day]
    cases scene u v n <;> decide
  constructor
  · apply mon _ _ (clock true n) ha
    intro h
    rw [actual sp n _,whenNeeded sp n (.inl h)]
    rfl
  · apply mon _ _ (clock true n) hb
    intro h
    rw [actual sp n _,whenNeeded sp n (.inr h)]
    rfl

private theorem response (d : Piece) (w : Stream) (n : Nat) (lit : Bool)
    (h : used ((single d).go w n) lit = request d w n) :
    let s := (single d).go w n
    advance (supply s lit) (w n) (route true s) s = (single d).go w (n+1) := by
  intro s
  change advance _ _ _ _ = advance (supply s (clock true n)) (w n) (route true s) s
  change draws (supply s lit) s = draws (supply s (clock true n)) s at h
  unfold advance
  rw [h]

theorem replay (n : Nat) : run d e x y n = expected d e x y n := by
  induction n with
  | zero =>
    rw [run,World.handoff,reached,reached]
    rfl
  | succ i ih =>
    obtain ⟨a,b⟩ := paidAsAlone d e x y i
    rw [run,ih,turn,a,b]
    have l := response d x i (line (request d x) (request e y) i (-7)) a
    have r := response e y i (line (request d x) (request e y) i (-4)) b
    dsimp only [expected] at l r ⊢
    rw [l,r,line]

def Both (d e : Piece) (x y : Stream) :=
  Succeeds (fun i => view (run d e x y i).a) ∧
  Succeeds (fun i => view (run d e x y i).b)

theorem works (a : Lasting x) (b : Lasting y) : Both d e x y := by
  unfold Both
  rw [funext (replay d e x y)]
  exact ⟨Relay.easy d _ (pulses true) x a,Relay.easy e _ (pulses true) y b⟩

theorem everyDouble (i : Nat) (a : left (run d e x y i) = true) (b : right (run d e x y i) = true) :
    Same (run d e x y (i+1)).line (FixedContact.small true false) ∧
    Same (run d e x y (i+2)).line middle ∧
    Same (run d e x y (i+3)).line poised ∧
    Same (run d e x y (i+4)).line (FixedContact.small false true) := by
  rw [funext (replay d e x y)] at a b ⊢
  obtain ⟨l,r⟩ := paidAsAlone d e x y i
  exact restored (spacing d e x y) (l.symm.trans a) (r.symm.trans b)

theorem usedTogether :
    left (run d e x y 0) = true ∧ right (run d e x y 0) = true := by
  rw [run,World.handoff,reached,reached]
  exact ⟨rfl,rfl⟩

#print axioms spacing
#print axioms paidAsAlone
#print axioms replay
#print axioms works
#print axioms everyDouble
#print axioms usedTogether

end ReturnFuel.Rebuild
