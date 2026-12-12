import Dao.Core.LocalRegeneration

/-!
A local rehearsal for the research plan. Two possible seeds, two placements, either
single loss in the first addition. All actions are supplied by the experimenter.
The repair target is equality with the *same placement's* undamaged next state.
-/
namespace ReturnSupport

open Dao.Core.LocalRegeneration Dao.Core.Arithmetic

def cut (s : State) (k : Int) : State := fun j => if j = k then false else s j

private theorem atOffset (i d k : Int) (h : i + d = k) : i = k + (-d) := by
  rw [← h, intAddAssoc, intAddRightNeg, intAddComm, intZeroAdd]

/-- Only the four neighbours of a deleted site can change on the next tick. -/
private theorem checkFour (s : State) (k : Int)
    (h : let r := step (cut s k)
         let t := step s
         r (k+2) = t (k+2) ∧ r (k+1) = t (k+1) ∧
         r (k-1) = t (k-1) ∧ r (k-2) = t (k-2)) :
    Same (step (cut s k)) (step s) := by
  have keep (j : Int) (hj : j ≠ k) : cut s k j = s j := by
    exact if_neg hj
  intro i
  by_cases a : i - 2 = k
  · rw [atOffset i (-2) k a]; exact h.1
  by_cases b : i - 1 = k
  · rw [atOffset i (-1) k b]; exact h.2.1
  by_cases c : i + 1 = k
  · rw [atOffset i 1 k c]; exact h.2.2.1
  by_cases d : i + 2 = k
  · rw [atOffset i 2 k d]; exact h.2.2.2
  unfold step
  rw [keep _ a, keep _ b, keep _ c, keep _ d]

def seed (outer : Bool) : State :=
  if outer then sites [-1,2,7,8] else sites [0,1,6,9]

def light (s : State) (xs : List Int) : State := fun i => s i || xs.contains i

/-- The first actor probes, waits one tick, then completes the first addition. -/
def first (b : Bool) : State :=
  let u := step (light (seed b) [-5])
  light u (if u (-3) then [-4] else [-5,-2])

/-- A fresh actor waits a tick, reads only −3 and lights two sites. -/
def placeAt (b : Bool) (c : Int) : State :=
  let u := step (first b)
  light u (if u (-3) then [c,c+1] else [c-1,c+2])

def placed (b close : Bool) : State := placeAt b (if close then -8 else -12)

/-- Cut either actual bright point of the first addition. -/
def lost (s : State) (right : Bool) : Int :=
  if s (-3) then (if right then -3 else -4) else (if right then -2 else -5)

def damaged (b close right : Bool) : State :=
  let s := placed b close
  step (cut s (lost s right))

theorem realCut (b close right : Bool) :
    placed b close (lost (placed b close) right) = true := by
  cases b <;> cases close <;> cases right <;> rfl

theorem nearRepairs (b right : Bool) :
    Same (damaged b true right) (step (placed b true)) := by
  apply checkFour
  cases b <;> cases right <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem sameReading (b right : Bool) :
    placed b true (-3) = placed b false (-3) ∧
    damaged b true right (-3) = damaged b false right (-3) := by
  cases b <;> cases right <;> exact ⟨rfl,rfl⟩

theorem farMisses (b right : Bool) :
    ¬ Same (damaged b false right) (step (placed b false)) := by
  let x : Int := if b then -4 else -5
  have miss : damaged b false right x = false ∧ step (placed b false) x = true := by
    cases b <;> cases right <;> exact ⟨rfl, rfl⟩
  intro h
  exact Bool.noConfusion (miss.1.symm.trans ((h x).trans miss.2))

/-- A third actor has no record of placement or loss. It pays for one write
even when the site is already lit. In the far case this can create a new pair. -/
def target (s : State) : Int := if s (-3) then -7 else -6

theorem alreadyLit (b close right : Bool) :
    let s := damaged b close right
    s (target s) = close := by
  cases b <;> cases close <;> cases right <;> rfl

/-- Even retaining both port readings cannot certify actual recovery. -/
def readings (b close right : Bool) :=
  (placed b close (-3), damaged b close right (-3))

theorem cannotTell (b right : Bool) :
    ¬ ∃ judge : Bool × Bool → Prop, ∀ close,
      judge (readings b close right) ↔ Same (damaged b close right) (step (placed b close)) := by
  rintro ⟨judge, correct⟩
  have h := (correct true).mpr (nearRepairs b right)
  have e : readings b true right = readings b false right := by
    unfold readings
    rw [(sameReading b right).1, (sameReading b right).2]
  exact farMisses b right ((correct false).mp (e ▸ h : judge (readings b false right)))

/-- The target itself, if observable in time, answers precisely this question. -/
theorem oneMore (b close right : Bool) :
    let s := damaged b close right
    s (target s) = true ↔ Same s (step (placed b close)) := by
  dsimp only
  rw [alreadyLit]
  cases close with
  | true => exact ⟨fun _ => nearRepairs b right, fun _ => rfl⟩
  | false => exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (farMisses b right h)⟩

#print axioms realCut
#print axioms nearRepairs
#print axioms farMisses
#print axioms sameReading
#print axioms alreadyLit
#print axioms cannotTell
#print axioms oneMore

/-! A second loss: executable checks only, outside the theorems above.
The four-neighbour comparison is the finite test in checkFour. Both
counterfactuals wait two ticks before deleting the same surviving right site. -/
private def ready (s : State) (again : Bool) : Bool :=
  let k := lost s again
  let r := step (cut s k)
  let t := step s
  s k && [k+2,k+1,k-1,k-2].all fun j => r j == t j

private def retry (s : State) (help : Bool) : State :=
  step (step (if help then light s [target s] else s))

private def both (p : Bool → Bool) : Bool := p false && p true

#guard both fun b => both fun right => both fun close =>
  let s := damaged b close right
  both fun again => ready (retry s true) again

#guard both fun b => both fun right =>
  let s := retry (damaged b false right) false
  s (lost s true) && !(ready s true)

-- Spend the same writes but put the distant pair four cells farther away.
#guard both fun b => both fun right =>
  let u := placeAt b (-16)
  let v := step (cut u (lost u right))
  let s := retry v true
  (target v == target (damaged b false right)) && s (lost s true) && !(ready s true)

end ReturnSupport
