import AfterAllTheOffers
import WhatWasRemembered

/-! Two laws defeat every plan confined to these two pairs when D gets priority between simultaneous offers. Even the entire final field can agree. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

namespace Neighbors

def twoLaws (b : Bool) : Rule M :=
  fun _ p => decide (p.1*p.1 = 1) && (b || decide (p.2*p.2 = 1))

def byPartner (p : Call M) := !(decide (p.2*p.2 = 1))

theorem partnerNeutral (r x y : M) : byPartner (x,y) = byPartner (r*x*r⁻¹,r*y*r⁻¹) := by
  simp only [byPartner,square]

theorem accepted (b : Bool) : plausible (twoLaws b) := by
  constructor
  · intro s t r x y
    simp only [twoLaws,square]
  intro l
  cases b <;> cases l <;> decide

theorem allowSize {R : Rule M} (ok : plausible R) : admitted R :=
  ⟨fun s t _ => ok.1 s t,ok.2⟩

theorem historyKept {R : Rule M} (ok : admitted R) (reset : Call M → Bool) (l : Bool) :
    fromHere R reset ⟨source,fun _ => fresh⟩ (Inquiry.history l) = origin l := by
  rw [exactPast reset (ok.2 l)]
  unfold origin
  dsimp only
  rw [(actual l).1]
  rfl

theorem firstLaw : real (twoLaws false) byPartner bothPresent e d u = eraseU := by decide
theorem secondLaw : real (twoLaws true) byPartner bothPresent e d u = renewU := by decide

def reached (l : Bool) (program : List Slot) (R : Rule M) :=
  session R byPartner e d u (origin l) (withFirst program)

theorem noFinalWitness (l : Bool) (program : List Slot)
    (back : (reached l program (twoLaws false)).stock = bothPresent) :
    reached l program (twoLaws false) = reached l program (twoLaws true) := by
  obtain ⟨on,read,_⟩ := setup l
  obtain ⟨kept,v₁⟩ := completeRun on (withFirst program) (twoLaws false) byPartner
  obtain ⟨same,v₂⟩ := completeRun on (withFirst program) (twoLaws true) byPartner
  have originStock : (origin l).stock = bothPresent := rfl
  rw [read,originStock,firstLaw] at v₁
  rw [read,originStock,secondLaw] at v₂
  have dIn : d ∈ (reached l program (twoLaws false)).stock := by rw [back];decide
  have uIn : u ∈ (reached l program (twoLaws false)).stock := by rw [back];decide
  apply viewSuffices kept same dIn uIn
  rw [v₁,v₂]
  apply atReturn
  rw [← v₁]
  apply present_iff.mpr
  exact uIn

theorem impossible (l : Bool) (program : List Slot) (judge : Lot M → Bool) :
    ¬∀ R : Rule M, plausible R → (reached l program R).stock = bothPresent ∧
      (judge (reached l program R) = true ↔ v ∈ applyRule R bothPresent (a,h)) := by
  intro all
  obtain ⟨back,test⟩ := all _ (accepted false)
  rw [noFinalWitness l program back,(all _ (accepted true)).2] at test
  exact (by decide : v ∉ applyRule (twoLaws false) bothPresent (a,h))
    (test.mp (by decide))

end Neighbors

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
