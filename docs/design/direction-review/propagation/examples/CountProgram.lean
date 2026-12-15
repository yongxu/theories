import EchoMachine
import ScheduleTurns

/-! The receiver keeps its running charged count and a list
starting at zero. Every neutral reception appends one number.
A simultaneous reception includes the charged pulse first.
All operations are on finite data. -/
namespace Radar.Radiation.Signal.Memory

structure Logbook where
  redCount : ℕ
  totals : List ℕ
deriving Repr

def increment (a : Logbook) : Logbook := {a with redCount := a.redCount + 1}

def saveTotal (a : Logbook) : Logbook := {a with totals := a.totals ++ [a.redCount]}

def totalAt (l : List ℕ) (j : ℕ) := l[j]?.getD 0

def enoughData (l : List ℕ) (j : ℕ) : Bool :=
  decide (0 < j ∧ 2*j < l.length ∧ 64*(totalAt l (2*j)-totalAt l j) < totalAt l j)

def selected (l : List ℕ) := (List.range l.length).find? (enoughData l)

def answer (l : List ℕ) : Option Bool := do
  let j ← selected l
  if 3*j < l.length then
    let a := totalAt l j
    let b := totalAt l (2*j) - a
    let c := totalAt l (3*j) - totalAt l (2*j)
    some (decide (a*c < b^2))
  else none

def recorder : Device Logbook where
  init := ⟨0,[0]⟩
  red := increment
  blue := saveTotal
  both := saveTotal ∘ increment
  result := fun a => answer a.totals

theorem from_tie (l : Logbook) : recorder.both l = recorder.blue (recorder.red l) := rfl

theorem red_count (l : Logbook) (n : ℕ) :
    recorder.red^[n] l = ⟨l.redCount + n,l.totals⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    rfl

theorem stored (a : ℕ → ℕ) (n : ℕ) :
    let z := readThrough recorder a n
    z.redCount = cumulative a n ∧ z.totals.length = n+1 ∧
      ∀ j ≤ n, z.totals[j]? = some (cumulative a j) := by
  induction n with
  | zero =>
    refine ⟨rfl,rfl,fun j i => ?_⟩
    rw [show j = 0 by omega]
    rfl
  | succ n ih =>
    obtain ⟨u,v,w⟩ := ih
    rw [readThrough,red_count,u]
    rw [show recorder.blue = saveTotal from rfl]
    dsimp only [saveTotal]
    refine ⟨rfl,?_,fun j i => ?_⟩
    · rw [List.length_append,v]
      rfl
    rcases i.eq_or_lt with rfl|l
    · rw [List.getElem?_append_right (by omega),v,Nat.sub_self]
      rfl
    rw [List.getElem?_append_left (by omega)]
    exact w j (Nat.le_of_lt_succ l)

end Radar.Radiation.Signal.Memory
