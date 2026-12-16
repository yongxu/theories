import WhatTheThreeCanDo

/-! Every slot specifies ordinary local offers only. The two places on the right cannot report an absence. A person on the left can unconditionally try an absent partner, with neither a hit nor any invitation left there. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

structure Slot where
  offerD : Tag → Bool := fun _ => false
  offerU : Tag → Bool := fun _ => false
  byD : Tag → Bool := fun _ => false
  byU : Tag → Bool := fun _ => false

def Slot.first (r : Slot) (l : Trio) := r.offerD l.left || l.near.any r.byD
def Slot.other (r : Slot) (l : Trio) := r.offerU l.left || l.far.any r.byU

def pick (dFirst : Bool) (r : Slot) (l : Trio) : Move :=
  if r.first l && (dFirst || !r.other l) then .first
  else if r.other l then .other else .idle

def chosen (A : Effects) (l : Trio) : List (Bool × Slot) → List Move
  | [] => []
  | (b,r)::more =>
    let c := pick b r l
    c :: chosen A (act A l c) more

def finalView (A : Effects) (l : Trio) (times : List (Bool × Slot)) :=
  play A l (chosen A l times)

theorem progress (A : Effects) (l : Trio) (times : List (Bool × Slot)) (b : Bool) (r : Slot) :
    finalView A l ((b,r)::times) = finalView A (act A l (pick b r l)) times := rfl

def start : Trio := ⟨fresh,some ⟨false,3⟩,some fresh⟩
def first : Slot := {offerD := fun _ => true}
def other : Slot := {offerU := fun _ => true}
def last : Slot := {byD := fun t => decide (t.level = 3)}
def either : Slot :=
  {last with byU := fun t => decide (t.level = 1)}

def four : List (Bool × Slot) := [(true,first),(true,other),(true,other),(true,last)]
def three (dFirst : Bool) : List (Bool × Slot) := [(true,first),(true,other),(dFirst,either)]

/-- On these three sites no new issuer can speak, the original stock
is back and u has the answer. Only the changed history of u is read. -/
def check (l : Trio) (requested : Bool) : Bool :=
  decide (l.left = ⟨true,0⟩) && l.near.any (fun i => !live i) &&
  l.far.any (fun i => !live i && decide (i.level ≠ 0) == requested)

theorem byD (p q reset : Bool) :
    let A := Effects.mk p q reset reset
    let m := chosen A start four
    check (play A start m) p ∧
    (m = [.first,.other,.other,.first] ∨ m = [.first,.other,.other,.idle]) := by
  cases p <;> cases q <;> cases reset <;> decide

theorem byEither (p q reset dFirst : Bool) :
    let A := Effects.mk p q reset reset
    check (finalView A start (three dFirst)) p := by
  cases p <;> cases q <;> cases reset <;> cases dFirst <;> decide

theorem twoAtOnce :
    let l := play ⟨true,true,false,false⟩ start [.first,.other]
    either.first l = true ∧ either.other l = true ∧
    pick true either l = .first ∧ pick false either l = .other := by decide

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
