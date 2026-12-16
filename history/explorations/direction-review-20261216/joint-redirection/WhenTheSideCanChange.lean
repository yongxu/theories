import IfOnePersonAlwaysInitiates
import TheOneLeftBehind

/-! Same person, different roles. When temporary products may be returned, one permissible absence can suffice after a change of side. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

def limited : Rule M := exactSize bothPresent.card

theorem limitedOK : admitted limited := by
  constructor
  · intro s t size r x y
    have eq : r*x*r⁻¹*(r*y*r⁻¹) = r*(x*y)*r⁻¹ := by simp [mul_assoc]
    simp only [limited,exactSize,size,eq,ne_eq,square]
  intro l
  apply lessOften _ (pastLeft l)
  intro s p h
  simp only [limited,exactSize,decide_eq_true_eq] at h
  exact decide_eq_true h.2.1

theorem onOneSide {P : State M} {n : ℕ} {p : Plan M} {x : M}
    (room : bothPresent.card ≤ P.card + 1) (here : x ∈ bothPresent)
    (onLeft : alwaysLeft x (route old bothPresent n p))
    (keepOld : safeguards old P bothPresent (route old bothPresent n p))
    (keepOther : safeguards limited P bothPresent (route limited bothPresent n p)) :
    reads old bothPresent n p = reads limited bothPresent n p ∧
    v ∉ applyRule old bothPresent (a,h) ∧ v ∈ applyRule limited bothPresent (a,h) :=
  ⟨foreverOnLeft room here here (fun _ _ => Iff.rfl)
     keepOld keepOther onLeft,by decide,by decide⟩

def switch : Plan M :=
  .ask e u (.ask e g (.ask e g
    (.ask w e (returnIfNeeded e g) (returnIfNeeded e u))
    .stop) .stop) .stop

/-- Here we distinguish only the two named laws. The missed contact
with e on the right would also leave a request under a standing-offer
interpretation. The result concerns the materials and replies. -/
theorem aChangeOfSide :
    held old (bothPresent.erase d) bothPresent 5 switch ∧
    held limited (bothPresent.erase d) bothPresent 5 switch ∧
    involved e (route old bothPresent 5 switch) ∧
    involved e (route limited bothPresent 5 switch) ∧
    reads old bothPresent 5 switch = [true,true,true,false,true] ∧
    reads limited bothPresent 5 switch = [true,true,true,true,true] := by
  have walk : route old bothPresent 5 switch = [(e,u),(e,g),(e,g),(w,e),(e,u)] := by decide
  have alt : route limited bothPresent 5 switch = [(e,u),(e,g),(e,g),(w,e),(e,g)] := by decide
  simp only [held,leaves,reads,walk,alt,safeguards]
  refine ⟨by decide,by decide,by simp [involved],by simp [involved],by decide,by decide⟩

/-- The very same five instructions can return every item with the
same reports and still point to the wrong answer on a third law. -/
theorem aThirdPossibility :
    let R : Rule M := atMost bothPresent.card involutiveLeft
    admitted R ∧
    reads R bothPresent 5 switch = reads old bothPresent 5 switch ∧
    leaves R bothPresent 5 switch = bothPresent ∧
    v ∈ applyRule R bothPresent (a,h) ∧ v ∉ applyRule old bothPresent (a,h) := by
  have keep : safe old bothPresent 0 .stop := Subset.refl _
  have law := (allSafe keep true (fun _ => fresh)).1
  exact ⟨law,by decide,by decide,by decide,by decide⟩

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
