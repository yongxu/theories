import RepairLive

/-!
# A single suppressed switch, with real subsequent withdrawals

Keep the automatic carrier rule. Two stage labels and the unbounded
line suffice to predict paid actions, the reading of either contact
and success. The labels are projections, not additional signals.
-/
namespace ReturnFuel.Rebuild.Fault

open Dao.Core.LocalRegeneration (State Same)
open Common (World)
open ReturnPass (Piece)
open Relay (Stage engage route)
open FixedContact (small)

abbrev Gate := State → Bool
abbrev Switch := Nat → Gate

/-- k is the draw, k+3 is the only omitted switch. -/
def missOnce (g : Gate) (k : Nat) : Switch := fun n s => if n = k+3 then false else g s

def update (g : Gate) (s : State) (u v : Bool) := Common.cut (if g s then swing s else s) u v

def fullTick (g : Gate) (x y : Bool) (z : World) : World :=
  ⟨advance (supply z.a (z.line (-7))) x (route true z.a) z.a,
   advance (supply z.b (z.line (-4))) y (route true z.b) z.b,
   update g z.line (left z) (right z)⟩

def world (m : Switch) (x y : Stream) (d e : Piece) : Nat → World
  | 0 => World.handoff d e
  | i+1 => fullTick (m i) (x i) (y i) (world m x y d e i)

structure Row where
  field : State
  a : Stage
  b : Stage

def Row.first (r : Row) := r.field (-7) && r.a.charge
def Row.second (r : Row) := r.field (-4) && r.b.charge
def Row.go (r : Row) (g : Gate) (x y : Bool) : Row :=
  ⟨update g r.field r.first r.second, r.a.next (r.field (-7)) true x,
    r.b.next (r.field (-4)) true y⟩

def history (m : Switch) (x y : Stream) : Nat → Row
  | 0 => ⟨small false true,.rest,.rest⟩
  | i+1 => (history m x y i).go (m i) (x i) (y i)

def Fits (z : World) (r : Row) : Prop :=
  z.line = r.field ∧ view z.a = r.a.frame ∧ view z.b = r.b.frame

theorem Fits.paid {z : World} {r : Row} (h : Fits z r) :
    left z = r.first ∧ right z = r.second := by
  obtain ⟨f,a,b⟩ := h
  unfold left right
  rw [f]
  exact ⟨(Stage.agrees a _ true true).2.1,(Stage.agrees b _ true true).2.1⟩

variable (m : Switch) (x y : Stream) (d e : Piece)

theorem tracks (n : Nat) : Fits (world m x y d e n) (history m x y n) := by
  induction n with
  | zero => rw [world,World.handoff,reached,reached]; exact ⟨rfl,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨l,r⟩ := ih.paid
    obtain ⟨f,a,b⟩ := ih
    rw [world,history,fullTick,l,r,f]
    exact ⟨rfl,(Stage.agrees a _ _ _).2.2,(Stage.agrees b _ _ _).2.2⟩

def Works := Succeeds (fun n => (history m x y n).a.frame) ∧
  Succeeds (fun n => (history m x y n).b.frame)

theorem onMachines :
    (Succeeds (fun n => view (world m x y d e n).a) ∧
      Succeeds (fun n => view (world m x y d e n).b)) ↔ Works m x y := by
  rw [funext (fun i => (tracks m x y d e i).2.1),funext (fun i => (tracks m x y d e i).2.2)]
  rfl

def offers (i : Int) : Stream := fun n => (history m x y n).field i

private theorem serve (p w : Stream) (s : Nat → Stage) (start : s 0 = .rest)
    (moves : ∀ i, s (i+1) = (s i).next (p i) true (w i))
    (fair : Recurrent p) (long : Lasting w) : Succeeds (fun i => (s i).frame) := by
  have projects (n : Nat) : s n = (Relay.point p Relay.free w n).atStage := by
    induction n with
    | zero => exact start
    | succ i ih => rw [moves,ih]; rfl
  have same : (fun i => (s i).frame) = (Relay.trial .a p Relay.free).state w :=
    funext fun i => (congrArg Stage.frame (projects i)).trans
      (Relay.represents .a p Relay.free w i).2.symm
  rw [same]
  exact Relay.easy _ _ fair w long

theorem serveA (p : Recurrent (offers m x y (-7))) (long : Lasting x) :
    Succeeds (fun n => (history m x y n).a.frame) :=
  serve _ x _ rfl (fun _ => rfl) p long

theorem serveB (p : Recurrent (offers m x y (-4))) (long : Lasting y) :
    Succeeds (fun n => (history m x y n).b.frame) :=
  serve _ y _ rfl (fun _ => rfl) p long

private theorem baseline {g : Gate} (h : Timely g) (p : Place) :
    g p.look = sense p.look := by
  obtain ⟨a,b,c,d,e⟩ := (marksIff _).mp h
  cases p <;> first | exact a | exact b | exact c | exact d | exact e

/-- In the absence of a missed action, any calibrated gate produces
the very same complete world for every pair of input histories. -/
theorem noFault {g : Gate} (h : Timely g) (n : Nat) :
    world (fun _ => g) x y d e n = run d e x y n := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [world,ih,run]
    have f : g (run d e x y i).line = sense (run d e x y i).line := by
      rw [replay]
      dsimp only [expected]
      rw [funext (actual (spacing d e x y) i)]
      exact baseline h _
    unfold fullTick turn service update
    rw [f]

theorem prior {g : Gate} (h : Timely g) (k n : Nat) (early : n ≤ k+3) :
    world (missOnce g k) x y d e n = run d e x y n := by
  rw [← noFault x y d e h]
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [world,world,ih (by omega)]
    have e : missOnce g k i = g := by funext s; simp [missOnce,show i ≠ k+3 by omega]
    rw [e]

#print axioms tracks
#print axioms onMachines
#print axioms serveA
#print axioms serveB
#print axioms noFault
#print axioms prior

end ReturnFuel.Rebuild.Fault
