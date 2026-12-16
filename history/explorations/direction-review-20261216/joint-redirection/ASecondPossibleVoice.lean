import TakingPart

/-! Even perfect local choices about what *could* be done separately may agree on silence. The alternative volunteer needed to justify silence differs at the two places. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

variable {t P : State M} {x y : M}

theorem nameOne (sub : P ⊆ t) (on : enabled t a h) (ok : x ∈ eligible P t v) :
    care P t (fun i => decide (i = x)) := by
  have only : sentBy t (fun i => decide (i = x)) = {x} := by
    ext j
    simp [sentBy]
    rintro rfl
    exact (mem_filter.mp ok).1
  exact (byOne sub on only).mpr (.inr ok)

/-- Each site can be silent, with the rest chosen to suit *that site*. -/
theorem couldWait (sub : P ⊆ t) (on : enabled t a h)
    (one : x ∈ eligible P t v) (two : y ∈ eligible P t v) (diff : x ≠ y)
    (i : M) : ∃ joint, care P t joint ∧ joint i = false := by
  by_cases e : i = x
  · exact ⟨_,nameOne sub on two,decide_eq_false (e.symm ▸ diff : i ≠ y)⟩
  exact ⟨_,nameOne sub on one,decide_eq_false e⟩

/-- With the target present, independent assembly of *any* marginally
permitted collection of responses works exactly when there is at most
one safe caller. Assume at least one, to exclude vacuity. -/
theorem composeIff (sub : P ⊆ t) (on : enabled t a h) (now : v ∈ t)
    (ok : x ∈ eligible P t v) :
    (∀ vote, (∀ i, ∃ joint, care P t joint ∧ joint i = vote i) → care P t vote) ↔
    eligible P t v = {x} := by
  constructor
  · intro combine
    ext i
    rw [mem_singleton]
    refine ⟨fun yes => ?_,fun e => e.symm ▸ ok⟩
    by_contra ne
    have bad := combine (fun _ => false) (couldWait sub on yes ok ne)
    obtain ⟨j,_,eq⟩ := (exactlyOne sub on now).mp bad
    have claim : j ∈ sentBy t (fun _ => false) := by rw [eq];exact mem_singleton_self j
    exact Bool.false_ne_true (mem_filter.mp claim).2
  intro one vote all
  rw [onlyOne sub on now one]
  ext i
  obtain ⟨joint,works,same⟩ := all i
  rw [← (onlyOne sub on now one).mp works,sentBy,sentBy,mem_filter,mem_filter,same]

/-- Both actual candidates have exactly the same local history.
No constant observation is substituted. -/
theorem togetherHere :
    eligible (turned.erase a) turned v = {key 0,h} ∧
    turnedLog (key 0) = turnedLog h ∧
    (∀ i, ∃ joint, care (turned.erase a) turned joint ∧ joint i = false) ∧
    ¬∃ rule : Word → Bool, care (turned.erase a) turned (fun i => rule (turnedLog i)) := by
  have ok : eligible (turned.erase a) turned v = {key 0,h} := by decide
  have same : turnedLog (key 0) = turnedLog h := by decide
  have sub := erase_subset a turned
  have on : enabled turned a h := by decide
  have first : key 0 ∈ eligible (turned.erase a) turned v := by rw [ok];exact mem_insert_self ..
  have snd : h ∈ eligible (turned.erase a) turned v := by rw [ok];simp
  refine ⟨ok,same,couldWait sub on first snd (by decide),?_⟩
  rintro ⟨rule,win⟩
  obtain ⟨i,allowed,one⟩ := (exactlyOne sub on (by decide)).mp win
  have test := aloneAt (mem_filter.mp first).1 i one
  have other := aloneAt (mem_filter.mp snd).1 i one
  rw [same,other] at test
  rw [ok,mem_insert,mem_singleton] at allowed
  rcases allowed with rfl|rfl
  · exact (by decide : ¬decide (h = key 0) = decide (key 0 = key 0)) test
  exact (by decide : ¬decide (h = h) = decide (key 0 = h)) test

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
