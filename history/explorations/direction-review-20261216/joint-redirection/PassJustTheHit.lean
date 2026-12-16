import TheDifferenceAtTheReceiver
import WhoActuallyLacksAPartner

/-! Actual plans, with no reconstruction of the earlier history.
Pass just the first real reply. The other reader can act in one
attempt, without the signed reading, any re-encoding or a reset. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Four
open Composite Finset Several
set_option maxRecDepth 4096

def makeIt (i : Bool) : Plan M :=
  if i then .ask a h .stop .stop else .ask b g .stop .stop

def helper (i : Bool) := if i then b else a

def firstPlan (i : Bool) (value : ℤ) : Plan M :=
  if value = (if i then -1 else 1) then makeIt i
  else .ask (helper i) (goal (!i)) (.ask (helper i) (goal (!i)) .stop .stop)
    (if value = 0 then makeIt i else .stop)

def secondPlan (i : Bool) (heardHit : Bool) : Plan M :=
  if heardHit then .stop else makeIt i

def relay (i : Bool) (t : State M) (p : Plan M) :=
  secondPlan (!i) (firstRead t p)

set_option maxHeartbeats 900000 in
theorem eachReply :
    ∀ k : History, ∀ i : Bool,
      let t := delivered stock goal k
      let p := firstPlan i (result true k)
      let r := firstRead t p
      let mid := finish t 2 p
      (heard t 2 p).head? = some r ∧ r = bit k (!i) ∧
      own stock goal i ⊆ finish t 1 p ∧ mid = insert (goal i) t ∧
      finish mid 1 (relay i t p) = insert (goal (!i)) (insert (goal i) t) := by decide

theorem concrete (ij : Timing) (field : History → Background) (i : Bool) :
    let t := actual ij
    let p := firstPlan i (arrives true field (bits ij))
    let mid := finish t 2 p
    let q := relay i t p
    (heard t 2 p).head? = some (firstRead t p) ∧
    fulfills (own stock goal i) t (goal i) 2 p ∧ mid = insert (goal i) t ∧
    fulfills stock mid (goal (!i)) 1 q ∧
    finish mid 1 q = insert (goal (!i)) (insert (goal i) t) := by
  rw [liveHistories,generated]
  obtain ⟨ans,_,first,middle,last⟩ := eachReply (bits ij) i
  have sub := (inRange stock goal (bits ij)).1
  have big := sub.trans (subset_insert (goal i) _)
  refine ⟨ans,⟨?_,throughDeadline ?_⟩,middle,⟨?_,throughDeadline ?_⟩,last⟩
  · rw [middle];exact mem_insert_self ..
  · intro k bound
    have steps : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases steps with rfl|rfl|rfl
    · exact (ownSub ..).trans sub
    · exact first
    rw [middle];exact (ownSub ..).trans big
  · rw [last];exact mem_insert_self ..
  intro k bound
  rcases (show k = 0 ∨ k = 1 from by omega) with rfl|rfl
  · rw [middle];exact big
  rw [last];exact big.trans (subset_insert ..)

end JointDecision.Attempts.Futures.Handoff.Four
