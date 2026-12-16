import SignalRestriction
import WhatMayStillBegin
import NoSpecialTiming

/-! Further activation is a genuine assumption. Under the old signal protocol the inventory-preserving repair is marked but the other return is out of reach even with unlimited time. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

namespace FromOneDeparture

theorem onlyOld :
    Restricted.Closed arrived leftOver ∧
    Restricted.Closed cross leftOver ∧
    respond arrived leftOver (T,J) = leftOver ∧
    Lit cross leftOver (U,K) ∧ ¬Lit cross leftOver (L,T) ∧
    Ready byKNow (T,L) ∧ ¬Lit byKNow (respond cross leftOver (U,K)) (T,L) := by
  simp only [Restricted.Closed,Lit]
  decide

theorem markLimit {s : Site} (a : Restricted.Closed s leftOver)
    (out : z ∉ s.here ∪ leftOver.image child)
    {l : Script G} (r : Responding s leftOver l) : z ∉ (sceneAfter s l).here := by
  have p := a.2.1.bound ((Restricted.samePaths a).mp r)
  rw [← Restricted.sameResult a r] at p
  exact fun b => out (p.2.2 b)

theorem beforeOrAfter (l : Script G) :
    (Responding arrived (kinAfter root ∅ prelude) l → z ∉ (sceneAfter arrived l).here) ∧
    (Responding cross (respond arrived (kinAfter root ∅ prelude) (T,J)) l →
      z ∉ (sceneAfter cross l).here) := by
  rw [noFreshMarks.1,onlyOld.2.2.1]
  exact ⟨markLimit onlyOld.1 (by decide),markLimit onlyOld.2.1 (by decide)⟩

theorem firstLossSeen :
    (T,J) ∉ arrived.cuts ∧
    X ∉ two arrived (U,K) ∧
    (T,J) ∈ (lookTwice cross).2.cuts ∧
    byChange X (lookTwice arrived).2 (lookTwice cross).2 = true ∧
    (T,J) ∉ (Ties.view cross {K}).cuts ∧
    (T,J) ∉ (Ties.view cross (Ties.near cross {K})).cuts ∧
    (T,J) ∈ (Ties.view cross {J}).cuts := by decide

end FromOneDeparture

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
