import MovingCue
import CueSource

/-!
# What is read on the page?

The exported samples use the proved orbit and the public events for a
right start, after the first four ticks. The decision dates need not be
chosen ahead of time. Once an intervention is chosen, its recovery is
computed against that same history.
-/

namespace ProbeDesk

open EncounterTrace (advance)
open LocalPeriod (History)
open WornPaths TwoPassages Restart TrialTimes SharedCue AfterProbe ProbeChoice
open ProbeLimit (Simple extend reference)
open MovingCue (bank code)

def lamp (x : History) (t k : Nat) :=
  bank (fun i => advance (code x i) t) (.ofNat (8*t+3+k))

theorem exactLamp (x : History) (t k : Nat) :
    lamp x t k = MovingCue.raw x t (.ofNat (8*t+3+k)) :=
  (MovingCue.orbit x t _).symm

def readyNow (x : History) (t : Nat) :=
  look .twice (some (advance true t)) (!lamp x (t-1) 69) (!lamp x t 69)

variable {u : Device} {x : History}

theorem eighth (x : History) (t : Nat) : lamp x t 61 = x (t+8) 0 := by
  have atNext : 8*t+3+61 = 8*(t+8) := (Nat.mul_add 8 t 8).symm
  rw [exactLamp,atNext]
  have same : MovingCue.raw x t (.ofNat (8*(t+8))) =
      MovingCue.raw x (t+8) (.ofNat (8*(t+8))) := by
    rw [MovingCue.orbit,MovingCue.orbit]
    have e (b : Bool) : advance b (t+8) = advance b t := (plus _ _ _).trans (advanceEven _ 4)
    have z := MovingCue.ends (fun i => advance (code x i) t) (t+8)
    have w := MovingCue.ends (fun i => advance (code x i) (t+8)) (t+8)
    exact z.trans ((e _).symm.trans w.symm)
  exact same.trans (MovingCue.output x (t+8)).1

theorem selection (h : Ready u true) (g : Simple x) (s j : Nat) :
    candidate u x s (j+4) = if s ≤ j+4 then readyNow x (j+4) else none := by
  let c := signal x 0
  have a : SetBoth (run u c (j+2)) (advance true j) := by
    rw [Nat.add_comm]
    exact (SwitchCost.delayed (c := signal x 0) (u := u) (t := 0) h g.1 j).1
  obtain ⟨m,o⟩ := (visible h c (j+2) _).mpr a
  have z : advance true (j+4) = advance true j := (plus _ _ _).trans (advanceEven _ 2)
  rw [MovingCue.now u x s (j+2)]
  unfold readyNow
  unfold c at m o
  rw [m,o,z,exactLamp,exactLamp]
  rfl

/-- The silent interval has length seven. At t+8, the same phase
works again; the following attempts are exactly those of TrialTimes. -/
theorem restart (h : Ready u true) (g : Simple x) (j : Nat) :
    let t := j+4
    let c := signal x 0
    let p := advance true t
    let v := run u c t
    let y := RouteMemory.exchanged v p (c t)
    let w := signal x (t+1)
    y ≠ GateRepair.tick v (c t) ∧ (∀ i, i < 7 → onAt y w i = false) ∧
      Ready (run y w 7) p := by
  let c := signal x 0
  have a : SetBoth (run u c (j+2)) (advance true j) := by
    rw [Nat.add_comm]
    exact (SwitchCost.delayed (c := signal x 0) (u := u) (t := 0) h g.1 j).1
  obtain ⟨f,z⟩ := SwitchCost.mature a
  have e : advance true (j+4) = advance true j := (plus _ _ _).trans (advanceEven _ 2)
  let p := advance true j
  have w := SwitchCost.cost f (c (j+4)) (signal x (j+5))
  dsimp only at w ⊢
  rw [z,show advance (advance true j) (7+1) = advance true j from advanceEven _ 4] at w
  rw [e]
  exact ⟨(SwitchCost.effect h c (j+4) p _).mpr f,w.2.1,w.1⟩

/-- In the reference the initial four ticks and four cyclic states
fit the stated bound. The alternative agrees past the date of choice
but violates that same bound. -/
theorem small : CueSource.Source reference 8 := by
  apply CueSource.autonomous (r := 4) (p := true)
  intro n
  unfold reference
  rw [if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),Dao.Core.Arithmetic.addSubCancelLeft]

theorem exceeds (d : Nat) (date : d = 18 ∨ d = 22 ∨ d = 26) :
    ¬ CueSource.Source (extend reference (d+8) true) 8 := by
  intro h
  have l : 8+8 ≤ d+8+1 := by rcases date with rfl|rfl|rfl <;> decide
  have e := CueSource.determined small h l (ProbeLimit.common _ _ _) (d+9)
  have diff : reference (d+9) 0 ≠ extend reference (d+8) true (d+9) 0 := by
    rcases date with rfl|rfl|rfl <;> decide
  exact diff e

private def bits (n : Nat) (f : Nat → Bool) :=
  String.ofList ((List.range n).map fun i => if f i then '1' else '0')

-- Stop at success. A displayed finite prefix of failures is not a
-- proof of permanent failure. ProbeLimit.fails supplies that argument.
private def attempts (x : History) (t : Nat) : List String :=
  let c := signal x (t+8)
  let p := advance true t
  let rec collect (i : Nat) : Nat → List String
    | 0 => []
    | k+1 =>
      let n := trial p c i
      toString (t+8+n) :: (if Matches p c n then [] else collect (i+1) k)
  collect 0 5

def row (d : Nat) (alt : Bool) : String :=
  let x := if alt then extend reference (d+8) true else reference
  let sample (t : Nat) := bits 11 fun k => lamp x t (60+k)
  let addr (k : Nat) := CueSource.index x 8 d k
  let action := CueSource.pick 8 d d x .twice (some (advance true d))
  String.intercalate " " [
    toString d,if alt then "B" else "A",bits (d+28) (signal x 0),
    sample (d-1),sample d,bits 5 fun k => (readyNow x (d+k)).isSome,
    String.intercalate "," (attempts x d),String.intercalate "," (attempts x (d+4)),
    toString (CueSource.findLag x 8 8),toString (addr 8),toString (addr 9),
    if action.isSome then "act" else "hold"]

#print axioms eighth
#print axioms exactLamp
#print axioms selection
#print axioms restart
#print axioms small
#print axioms exceeds

end ProbeDesk

def main : IO Unit := do
  for d in [18,22,26] do
    for alt in [false,true] do
      IO.println (ProbeDesk.row d alt)
