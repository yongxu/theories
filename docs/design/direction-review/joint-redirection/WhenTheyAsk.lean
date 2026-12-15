import NoSpecialTiming
import WaitingForTheAlarm
import WhoIsAsking

/-! No clock or named recipient is given. Only the transition between two consecutive local reports can elicit a request. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

namespace FromOneDeparture

open Repair

theorem soundHere : Sound arrived := reach.2.1 ▸ live_path (empty_links _) prelude

theorem soundAt (c : Bool) : Sound (nowHere c) := by
  rw [← (eitherWay c).2.2]
  exact live_path soundHere _

theorem firstCall :
    checkEnds arrived (T,J) = {T,L} ∧
    atEnd arrived cross T = {(T,J),(L,T)} ∧
    atEnd arrived cross L = {(L,T)} ∧
    (L,T) ≠ (T,J) := by decide

theorem onTheirOwn :
    voluntary arrived cross = {(L,T)} ∧
    Ties.Local arrived [(T,J),(L,T)] ∧ X ∈ (Ties.act cross (L,T)).here ∧
    Ties.act cross (L,T) ≠ Ties.act cross (T,L) := by
  refine ⟨?_,by simp only [Ties.Local];decide,by decide,?_⟩
  · rw [cross,actualOffers soundHere,firstCall.1]
    decide
  · intro eq
    have a : X ∈ (Ties.act cross (L,T)).here := by decide
    rw [eq] at a
    exact (by decide : X ∉ (Ties.act cross (T,L)).here) a

theorem nobodyTwice (c : Bool) :
    noneYet cross (sequenceOf c) = true := by cases c <;> decide

theorem thenJustOne (c b : Bool) :
    let s := nowHere c
    let t := afterLossOf c b
    atEnd s t T = {event b} ∧
    atEnd s t B = (if b then ∅ else {event b}) ∧
    atEnd s t J = ∅ ∧
    voluntary s t = {event b} ∧
    voluntary s s = ∅ := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · cases c <;> cases b <;> decide
  · cases c <;> cases b <;> decide
  · cases c <;> cases b <;> decide
  · rw [afterLossOf,actualOffers (soundAt c)]
    cases c <;> cases b <;> decide
  · ext f
    simp [voluntary,mem_biUnion,Repair.offer,atEnd,noChange]

theorem overshoot :
    (T,J) ∈ atEnd arrived cross T ∧
    (L,T) ∈ atEnd arrived cross L ∧
    let t := Ties.act cross (L,T)
    X ∈ t.here ∧ Withdrawal t (T,J) ∧ Ready t (T,J) ∧ X ∉ (Ties.act t (T,J)).here := by decide

end FromOneDeparture

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
