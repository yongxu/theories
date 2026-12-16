import EitherSideCanAsk

/-! Switching the order of the two exits changes a vacancy into an overlap. The comparison with parallel below holds the successive sizes fixed, not the identities of the removed items. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

def afterC := intact.erase c
def parallel : Script M := [(u,g),(a,key 3)]
def cFirst : Script M := [(key 3,b),(a,d)]
def afterED := (intact.erase e).erase d

theorem otherOrders :
    Live intact parallel ∧ Live intact cFirst ∧
    run intact parallel = afterED ∧ step intact (key 3) b = afterC ∧
    run intact cFirst = afterBoth ∧ step intact u g = intact.erase e ∧
    intact.card = 11 ∧ afterC.card = 10 ∧ (intact.erase e).card = 10 ∧
    afterED.card = 9 ∧ afterBoth.card = 9 := by
  simp only [Live,parallel,cFirst]
  decide

def optionsAt (t : State M) := availableOn (t.erase v) v

theorem wider :
    optionsAt intact = {key 3} ∧ optionsAt afterK = ∅ ∧
    optionsAt afterC = {key 3,f,h} ∧ optionsAt afterBoth = {f,h} := by decide

theorem narrower : optionsAt afterED = {key 3} := by decide

theorem meansThis (t : State M) (on : enabled (t.erase v) a h) (x : M) :
    x ∈ optionsAt t ↔ initiates (t.erase v) v x :=
  (bothDirections (notMem_erase _ _) on (by decide)).symm

theorem realGap : ¬possibleWhile (afterK.erase v) (afterK.erase v) v 2 := by
  apply noSecondTest (Subset.refl _) (notMem_erase _ _)
  unfold blockedBy
  decide

/-- Every member here is judged by an actual two-attempt plan.
Nobody is told whether v is still present. -/
theorem alternatives (t : State M) (on : enabled (t.erase v) a h) :
    (∃ i, initiates (t.erase v) v i) ↔ (optionsAt t).Nonempty :=
  exists_congr fun i => (meansThis t on i).symm

/-- Permit more than one voice and an external selection between
them, provided every offer works and at least one is made. -/
def correctOffers (t : State M) (send : M → Bool) :=
  (sentBy t send).Nonempty ∧ ∀ i ∈ sentBy t send, initiates (t.erase v) v i

theorem noTransfer {one two : M → Bool}
    (agreeF : one f = two f) (agreeH : one h = two h)
    (before : correctOffers afterED one) : ¬correctOffers afterBoth two := by
  rintro ⟨⟨i,offer⟩,valid⟩
  have inLast := (meansThis _ (by decide : enabled (afterBoth.erase v) a h) i).mpr (valid i offer)
  rw [wider.2.2.2,mem_insert,mem_singleton] at inLast
  have inFirst : i ∈ afterED ∧ one i = two i := by
    rcases inLast with rfl | rfl
    · exact ⟨by decide,agreeF⟩
    exact ⟨by decide,agreeH⟩
  have old : i ∈ sentBy afterED one :=
    mem_filter.mpr ⟨inFirst.1,inFirst.2.symm ▸ (mem_filter.mp offer).2⟩
  have eq := (meansThis _ (by decide : enabled (afterED.erase v) a h) i).mpr (before.2 i old)
  rw [narrower,mem_singleton] at eq
  subst i
  exact (by decide : ¬ (key 3 = f ∨ key 3 = h)) inLast

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
