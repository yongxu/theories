import WhatTheOrderCosts

/-! Even the order in which D can see X does not let K distinguish a loss of W from a completely quiet interval. Enacting the restorative step too early causes the very loss it was meant to repair. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

namespace FromOneDeparture

def byK (s : Site) := (Ties.view s {K},Ties.view s (Ties.near s {K}))

theorem oneMissing (c : Bool) :
    lookTwice (afterLossOf c false) = lookTwice (nowHere c) ∧
    byK (afterLossOf c false) = byK (nowHere c) ∧
    both (nowHere c) := by
  cases c <;> simp only [byK,lookTwice,Prod.mk.injEq,scene_eq,both] <;> decide

theorem kAlone (c : Bool) :
    canSaveAtK c (fun b => byK (afterLossOf c b)) ↔ c = false := by
  have a := iffSeparated c (fun b => byK (afterLossOf c b))
  rw [a.2,a.1]
  cases c <;> simp only [byK,ne_eq,Prod.mk.injEq,scene_eq] <;> decide

theorem tooEarly {c b : Bool} {a : Option (Call G)}
    (success : both (also (afterLossOf c b) a)) :
    need b ∉ (also (nowHere c) a).here := by
  have present : need b ∈ (nowHere c).here := by cases b <;> cases c <;> decide
  have again : need b ∈ (also (afterLossOf c b) a).here := by
    cases b
    · exact success.2
    exact success.1
  obtain ⟨f,rfl,k⟩ := hasToMake (missing c b).1 again
  have h : enabled (afterLossOf c b).here f.1 f.2 := by
    by_contra no
    rw [also,matter,Composite.step,if_neg no] at again
    exact (missing c b).1 again
  have sub : (afterLossOf c b).here ⊆ (nowHere c).here := by cases c <;> cases b <;> decide
  exact (goneJustNow (f := f) present ⟨sub h.1,sub h.2.1,h.2.2⟩).mpr k

theorem noEventPossible (c : Bool) :
    ¬∃ rule : Site × Site → Option (Call G),
      let works := fun t => both (also t (rule (lookTwice t)))
      works (nowHere c) ∧ ∀ b, works (afterLossOf c b) := by
  rintro ⟨rule,ok,all⟩
  have later := all false
  dsimp only at later
  rw [(oneMissing c).1] at later
  exact tooEarly later ok.2

theorem atSource (c b : Bool) :
    let t := afterLossOf c b
    let f := event b
    let same := replyTo t f
    (X ∉ Ties.near t {T} ↔ b = true) ∧
    Ready t f ∧ Visible t f ∧ same.here = (nowHere c).here ∧
    f ∉ same.calls ∧ choice b ∈ same.calls ∧
    f ∈ (Ties.act t (choice b)).calls ∧
    choice b ∉ (Ties.act t (choice b)).calls := by
  intro t f same
  have r := (atTheMoment c b).1
  have live := (atTheMoment c b).2.1.2.1
  obtain ⟨carry,can,eq,spent,_⟩ := replyEffect r
  rw [insert_eq_of_mem live] at eq
  refine ⟨?_,(can (carry.mpr live)).1,(can (carry.mpr live)).2,eq,spent,?_⟩
  · change X ∉ Ties.near (afterLossOf c b) {T} ↔ b = true
    cases c <;> cases b <;> decide
  dsimp only [same,t,f]
  cases c <;> cases b <;> decide

end FromOneDeparture

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
