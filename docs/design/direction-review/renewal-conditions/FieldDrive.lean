import PreviousSide
import CarrierLedger
import LeastSupply

/-!
# One fixed outlet on the original integer line

A returning left carrier can draw at -7. Every draw actually removes
that light before the neighbours vote. All updates of the line are
the old local update. Coupling it to the junction is an extra rule.
-/
namespace ReturnFuel

open ReturnPass (Piece)
open ReturnMeeting (see)
open Dao.Core.LocalRegeneration (State Same step remove)
open FixedContact (small)

def source (bright : Bool) := small (!bright) true
def tap (field : State) := field (-7)

def takeStep (draw : Bool) (field : State) :=
  step (if draw then remove [-7] field else field)

/-- The available phase survives *any* withdrawals through this one
outlet. Removing the site does change the input to the local update. -/
theorem regrows {bright : Bool} {field : State} (hs : Same field (source bright))
    (draw : Bool) (paid : draw = true → tap field = true) :
    tap field = bright ∧ Same (takeStep draw field) (source (!bright)) ∧
    (draw = true → field (-7) ≠ remove [-7] field (-7)) := by
  have read : tap field = bright := (hs (-7)).trans (by cases bright <;> rfl)
  refine ⟨read, ?_, ?_⟩
  · cases draw with
    | false => exact hs.step.trans (LeastSupply.enough.idle (!bright))
    | true =>
      have lit : bright = true := read.symm.trans (paid rfl)
      rw [lit] at hs ⊢
      exact (hs.remove [-7]).step.trans (LeastSupply.enough.giveL false)
  · intro on
    have e := paid on
    unfold tap at e
    unfold remove
    rw [e]
    exact fun h => Bool.noConfusion h

variable {M : Type}

structure Coupled (M : Type) where
  memory : M
  device : Device
  field : State

def liveStep (rule : Control M) (wide : Bool) (s : Coupled M) : Coupled M :=
  let pulse := tap s.field
  let cmd := rule s.memory (see s.device.live)
  ⟨cmd.1,advance pulse wide cmd.2 s.device,takeStep (draws pulse s.device) s.field⟩

def fieldRun (rule : Control M) (seed : M) (d : Piece) (first : Bool) (w : Stream) :
    Nat → Coupled M
  | 0 => ⟨seed,warm d 5,source first⟩
  | n+1 => liveStep rule (w n) (fieldRun rule seed d first w n)

theorem coupled (rule : Control M) (seed : M) (d : Piece) (first : Bool) (w : Stream) (n : Nat) :
    let z := fieldRun rule seed d first w n
    (z.memory,z.device) = play rule seed d (clock first) w n ∧
    Same z.field (source (clock first n)) := by
  induction n with
  | zero => rw [fieldRun,reached]; exact ⟨rfl,fun _ => rfl⟩
  | succ n ih =>
    let z := fieldRun rule seed d first w n
    have ready : draws (tap z.field) z.device = true → tap z.field = true := by
      cases h : tap z.field
      · intro hit; exact Bool.noConfusion hit
      · exact fun _ => rfl
    obtain ⟨phase,next,_⟩ := regrows ih.2 _ ready
    rw [fieldRun,play,← ih.1]
    exact ⟨by simp only [liveStep,phase],next⟩

def WorksOnLine (rule : Control M) (seed : M) (d : Piece) (first : Bool) :=
  ∀ w, Lasting w → Succeeds (fun n => view (fieldRun rule seed d first w n).device)

theorem onLineIff (rule : Control M) (seed : M) (d : Piece) (first : Bool) :
    WorksOnLine rule seed d first ↔ Finds rule seed d (clock first) := by
  have same (w : Stream) :
      (fun n => view (fieldRun rule seed d first w n).device) =
      (fun n => view (play rule seed d (clock first) w n).2) :=
    funext (fun n => congrArg (fun z => view z.2) (coupled rule seed d first w n).1)
  simp only [WorksOnLine,Finds,same]

theorem connected (d : Piece) (first : Bool) : WorksOnLine remember false d first :=
  (onLineIff ..).mpr (enough d (pulses first))

/-- Cutting the access path permanently, at any date, rules out a
uniform guarantee. A finite initial stock of pulses cannot replace it. -/
theorem cut (d : Piece) (first : Bool) (k : Nat) :
    ¬ ∃ (M : Type) (rule : Control M) (seed : M),
      Finds rule seed d (fun n => if n < k then clock first n else false) := by
  intro ok
  obtain ⟨n,kn,on⟩ := (possibleIff _ _).mp ok k
  dsimp only at on
  rw [if_neg (Nat.not_lt_of_le kn)] at on
  exact Bool.noConfusion on

theorem singleReadIff (d : Piece) (first : Bool) :
    (∃ a : Table, WorksOnLine (fixed a) () d first) ↔ first = true := by
  simp only [onLineIff]
  exact phaseIff d first

/-- In the dark phase, one extra reading suffices without installing
a separate register. An old left carrier has already waited once. Look
only at the displaced carrier, and only on an actual left return. -/
def oldReturn (s : ReturnPass.State) :=
  !s.right && contact s && (life s.leftCell == 1)

def byAge (s : ReturnPass.State) :=
  divert (oldReturn s) s.right s.stock.length

theorem carried {s : Device} {prev : Bool} (h : Reach (prev,view s)) :
    oldReturn s.live = prev := by
  have read {x : Marked} (u : Reach x) :
      (!x.2.right && x.2.returns && (x.2.l == 1)) = x.1 := by
    cases u with
    | here b | there b | miss b => cases b <;> rfl
    | _ => rfl
  have eq := read h
  dsimp only at eq
  rw [reads] at eq
  exact eq

/-- No memory field. The only state is the four carriers, their
locations and condition, the vane, and the line. -/
def fromAge (d : Piece) (first : Bool) (w : Stream) : Nat → Device × State
  | 0 => (warm d 5,source first)
  | n+1 =>
    let (s,field) := fromAge d first w n
    (advance (tap field) (w n) (byAge s.live) s,
     takeStep (draws (tap field) s) field)

theorem sameByAge (d : Piece) (first : Bool) (w : Stream) (n : Nat) :
    let z := fieldRun remember false d first w n
    fromAge d first w n = (z.device,z.field) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let z := fieldRun remember false d first w n
    have built : Reach (z.memory,view z.device) := by
      have eq : (z.memory,z.device) = play remember false d (clock first) w n :=
        (coupled remember false d first w n).1
      have h := reachable d (clock first) w n
      unfold path at h
      rw [← eq] at h
      exact h
    have age := carried built
    rw [fromAge,ih,fieldRun]
    unfold byAge
    dsimp only
    rw [age]
    rfl

/-- One run, including the state exposed by the return, the regenerated
line and the original resource ledger. The ledger counts moves since
the handoff. It is a projection, not a model of a physical reaction. -/
theorem combined (d : Piece) (first : Bool) (w : Stream) :
    let go := fromAge d first w
    (∀ n, viable (view (go n).1)) ∧
    (Lasting w → Succeeds (fun n => view (go n).1)) ∧
    ∀ n, Same (go n).2 (source (clock first n)) ∧
      RenewalLedger.Trace (fun _ => True) (Book.level 2 2)
        (Book.history remember false d (clock first) w n) (Book.book (view (go n).1)) ∧
      (view (go n).1).active + (go n).1.worn.length = 4 := by
  intro go
  have device (n : Nat) : (go n).1 = (play remember false d (clock first) w n).2 := by
    unfold go
    rw [sameByAge]
    exact congrArg Prod.snd (coupled remember false d first w n).1
  have same : (fun n => view (go n).1) =
      (fun n => view (play remember false d (clock first) w n).2) :=
    funext fun n => congrArg view (device n)
  refine ⟨fun n => ?_, fun h => ?_, fun n => ⟨?_,?_⟩⟩
  · rw [device]; exact safe _ _ _ _
  · rw [same]; exact enough d (pulses first) w h
  · unfold go
    rw [sameByAge]
    exact (coupled remember false d first w n).2
  · rw [device]
    exact ⟨Book.executed ..,(Book.balance ..).1⟩

#print axioms regrows
#print axioms coupled
#print axioms connected
#print axioms cut
#print axioms singleReadIff
#print axioms carried
#print axioms sameByAge
#print axioms combined

end ReturnFuel
