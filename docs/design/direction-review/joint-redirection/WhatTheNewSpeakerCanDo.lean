import AfterTheSameTwoContacts

/-! After both ways of settling, try the next two queries. An encounter can succeed, be undone and still have suspended a bystander. A missed probe is followed by a real withdrawal. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Standing

open Pending

theorem firstVoice (i : Bool) :
    let t := early b (key 4)
    serves t.stock (propose t) i := by
  intro t
  have sole : sentBy t.stock (propose t) = {key 4} := changeOfSpeaker.1
  have same := (equalWork _ (bothHappen enabledHere.1).1).1
  apply (oneCommand _ sole).mpr
  change withCare t.stock t.stock (goal i) (pairOf i).1 (pairOf i).2 (some (key 4))
  change t.stock = bothPresent at same
  rw [same]
  apply (withCare_iff (Subset.refl _) (by cases i <;> decide) (by cases i <;> decide)).mpr
  cases i <;> decide

theorem otherVoice (i : Bool) :
    let t := late b (key 4)
    ¬ serves t.stock (propose t) i := by
  intro t
  have sole : sentBy t.stock (propose t) = {g} := changeOfSpeaker.2
  have same : t.stock = bothPresent := (equalWork _ (bothHappen enabledHere.1).2).1
  rw [serves,oneCommand _ sole,same]
  change ¬ withCare bothPresent bothPresent (goal i) (pairOf i).1 (pairOf i).2 (some g)
  rw [withCare_iff (Subset.refl _) (by cases i <;> decide) (by cases i <;> decide)]
  cases i <;> decide

theorem thisBystander :
    path bothPresent 2 (talk false g) = [(g,u),(g,u)] ∧
    step bothPresent g u = bothPresent.erase b ∧ b ∈ bothPresent ∧
    withCare (bothPresent.erase b) bothPresent u b g (some g) := by
  refine ⟨by decide,by decide,by decide,?_⟩
  rw [withCare_iff (erase_subset _ _) (by decide) (by decide)]
  decide

theorem fallback :
    path bothPresent 2 (talk true g) = [(g,v),(a,h)] ∧
    g*v = v*g ∧ v ∈ bothPresent ∧
    finish bothPresent 2 (talk true g) = bothPresent.erase v := by decide

/-- Even with invitations active during the reply, there is no
opportunity to correct the withdrawal. The missed probe leaves
an offer on v which disappears with v. -/
theorem duringReply (μ : Field M) :
    let t : Place M := ⟨bothPresent,μ,∅,path bothPresent 2 (talk true g)⟩
    ensures t (fun w => w.stock = bothPresent.erase v ∧ w.records = ∅) := by
  dsimp only
  rw [fallback.1,sole rfl (by simp)]
  have note : update bothPresent ∅ g v = {(g,v)} := by decide
  have fixed : step bothPresent g v = bothPresent := by decide
  have no : ∀ p ∈ ({(g,v)} : Notes M), ¬enabled bothPresent p.1 p.2 := by
    intro p hp
    obtain rfl := mem_singleton.mp hp
    decide
  rw [use,note,fixed,sole rfl no,use,show update bothPresent {(g,v)} a h = ∅ by decide,
    finalStop (by rw [stopped]; simp)]
  exact ⟨show step bothPresent a h = bothPresent.erase v by decide,rfl⟩

end Standing

end JointDecision.Attempts.Futures.Handoff.Shared
