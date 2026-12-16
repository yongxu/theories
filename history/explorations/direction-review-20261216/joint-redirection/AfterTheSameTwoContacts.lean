import FromTheInvitationToTheNextDecision
import TheFirstPersonToHear

/-! The same contacts from the beginning can leave the same materials and no outstanding invitations, while changing who can issue the next command. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Standing

open Pending

open AfterChoice

def bothPresent := insert (b * key 4) complete
def propose (t : Place M) (x : M) := live (t.marks x)
def hearFrom (t : Place M) := sentBy t.stock (propose t)

theorem enabledHere :
    enabled (now true) b (key 4) ∧ coexist b g b (key 4) ∧
    (marks true b).sent = false ∧ live (takeIn true (marks true g)) = true ∧
    live (takeIn true (marks true (key 4))) = true := by decide

theorem knowsWhich :
    let t := extra b (key 4)
    finalAt (process t) materialAndOffers t ∧ ¬finalAt (process t) flagAt t := by
  obtain ⟨on,ok,off,can,_⟩ := enabledHere
  have no := whenRolesAgree stillAvailable on ok (marks true)
  simp [atTheFork stillAvailable on,off,can] at no
  have same := (sameMaterial stillAvailable on (marks true)).mpr ok
  obtain ⟨a0,b0⟩ := nothingLeft stillAvailable on ok (marks true)
  dsimp only
  rw [atBothEnds on,atBothEnds on]
  exact ⟨Prod.ext same (a0.trans b0.symm),no⟩

theorem equalWork :
    ensures (extra b (key 4)) (fun w =>
      w.stock = bothPresent ∧ w.records = ∅ ∧ w.agenda = []) := by
  obtain ⟨on,ok,_⟩ := enabledHere
  have same : (early b (key 4)).stock = (late b (key 4)).stock :=
    (sameMaterial stillAvailable on (marks true)).mpr ok
  obtain ⟨a0,b0⟩ := nothingLeft stillAvailable on ok (marks true)
  have st : (early b (key 4)).stock = bothPresent := by decide
  exact (trailing on _).mpr ⟨⟨st,a0,rfl⟩,same.symm.trans st,b0,by decide⟩

set_option maxHeartbeats 1000000 in
theorem changeOfSpeaker :
    hearFrom (early b (key 4)) = {key 4} ∧
    hearFrom (late b (key 4)) = {g} := by decide

theorem anotherAbsence :
    let p := early f (key 4)
    let q := late f (key 4)
    finishes (extra f (key 4)) p ∧ finishes (extra f (key 4)) q ∧
    b ∉ p.stock ∧ b ∉ q.stock ∧ u ∈ p.stock ∧ u ∉ q.stock ∧
    p.records = ∅ ∧ q.records = {(b,g)} := by
  have on : enabled (now true) f (key 4) := by decide
  exact ⟨(bothHappen on).1,(bothHappen on).2,by decide⟩

end Standing

end JointDecision.Attempts.Futures.Handoff.Shared
