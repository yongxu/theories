import InvitationTests
import WhatMayStillBegin

/-! The same three immediate recoveries, with the same membership questions.
The next two invitations distinguish outcomes that no externally supplied
sequence of pairings distinguishes. -/
set_option autoImplicit false

namespace Composite.Possibility.Four.Echo.Linked.Crossing.Second.FromOneDeparture
open Composite.Ties Finset Dao.Core.Continuation
set_option maxRecDepth 4096

theorem two_attempts :
    present z (nextTwo.foldl Ties.attempt byKNow) := by
  obtain ⟨_, _, _, _, ok, _, eq⟩ := keepWaiting
  unfold present
  rw [attempt_local _ _ ok, eq]
  exact mem_insert_self _ _

/-- Even allowing arbitrarily many failed attempts cannot restore z on
either of the other routes. -/
theorem stays_missing (f : Call G) (hf : f ∈ ({(L,T),(T,J)} : Finset (Call G)))
    (l : Script G) : ¬ present z (l.foldl Ties.attempt (Ties.act cross f)) := by
  obtain ⟨_, _, _, _, _, closed, out⟩ := twoBlocks f hf
  obtain ⟨r, ok, eq⟩ := erase_refusals (Ties.act cross f) l
  intro h
  exact noMore _ closed out ⟨r, ok, eq.symm ▸ h⟩

theorem same_outside_split_inside (f : Call G)
    (hf : f ∈ ({(L,T),(T,J)} : Finset (Call G))) :
    Same Ties.act present byKNow (Ties.act cross f) ∧
    ¬ Same Ties.attempt present byKNow (Ties.act cross f) := by
  obtain ⟨_, _, same, _⟩ := twoBlocks f hf
  refine ⟨external_iff.mpr (keepWaiting.2.2.1.trans same.symm), ?_⟩
  intro h
  exact stays_missing f hf nextTwo ((h (nextTwo, z)).mp two_attempts)

/-- In the language of the organizing-action study, adding this response
strictly refines the old tests. The history reaching this fork includes externally supplied pairs. -/
theorem invitations_refine :
    ¬ Organizing.Preserves (Ties.act (H := G)) present ifInvited := by
  obtain ⟨same, diff⟩ := same_outside_split_inside (L,T) (mem_insert_self _ _)
  intro h
  exact diff (only_attempts ((h _ _).mpr same))

end Composite.Possibility.Four.Echo.Linked.Crossing.Second.FromOneDeparture
