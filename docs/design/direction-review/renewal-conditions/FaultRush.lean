import FaultWindow

/-!
# If both had to draw again, could a better switch prevent expansion?

Assume they must take as soon as they can. Following a missed return
and a real second double draw, the next two ticks are occupied by the
recharged carriers. Even arbitrary switch actions on all three ticks
force a growing right interval.
-/
namespace ReturnFuel.Rebuild.Fault

open Dao.Core.LocalRegeneration
open Relay (Stage)

def shiftCut (s : State) (a u v : Bool) := Common.cut (if a then swing s else s) u v

private def three (a b c : Bool) :=
  let first := shiftCut broken a true true
  let next := shiftCut first b false false
  shiftCut next c false false

private theorem forced (a b c : Bool) : East (three a b c) := by
  have h : ∀ i j k, three i j k (-4) = true ∧ three i j k (-3) = true ∧
      three i j k (-2) = true ∧ three i j k (-1) = true := by decide +kernel
  intro i l r
  rcases (show i = -4 ∨ i = -3 ∨ i = -2 ∨ i = -1 by omega) with rfl|rfl|rfl|rfl
  · exact (h a b c).1
  · exact (h a b c).2.1
  · exact (h a b c).2.2.1
  · exact (h a b c).2.2.2

variable {m : Switch} {x y : Stream} {n : Nat}

theorem rush (h : history m x y n = entry false false) :
    Double m x y n ∧ East (history m x y (n+3)).field := by
  constructor
  · rw [Double,h]
    exact ⟨rfl,rfl⟩
  let a := m n broken
  let s := shiftCut broken a true true
  let b := m (n+1) s
  let t := shiftCut s b false false
  have one : history m x y (n+1) = ⟨s,.ready,.ready⟩ := by rw [history,h]; rfl
  have two : history m x y (n+2) = ⟨t,.launch,.launch⟩ := by
    rw [history,one]
    dsimp only [Row.go,Row.first,Row.second,Stage.charge]
    rw [Bool.and_false,Bool.and_false]
    rfl
  rw [history,two]
  dsimp only [Row.go,Row.first,Row.second,Stage.charge]
  rw [Bool.and_false,Bool.and_false]
  exact forced a b (m (n+2) t)

theorem neverCompact (h : East (history m x y n).field) {i : Nat} (late : n ≤ i) :
    ¬ Returns (history m x y i).field := by
  intro same
  have lit := eastPersists h late (-2) (by decide) (by decide)
  exact Bool.noConfusion (lit.symm.trans (same (-2)))

theorem unavoidable {g : Gate} (h : Timely g) (draw : Double (missOnce g n) x y n)
    (a : x (n+2) = false) (b : y (n+2) = false) :
    let s := missOnce g n
    Double s x y (n+4) ∧ East (history s x y (n+7)).field ∧
    (∀ j, n+7 ≤ j → ¬ Returns (history s x y j).field) ∧
    (Lasting x → Lasting y → Works s x y) := by
  have e := enters h draw
  rw [a,b] at e
  obtain ⟨p,q⟩ := rush e
  exact ⟨p,q,fun _ l => neverCompact q l,eastWorks q⟩

#print axioms rush
#print axioms neverCompact
#print axioms unavoidable

end ReturnFuel.Rebuild.Fault
