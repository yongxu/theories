import WhenLearningChangesWhoMayAct

/-! Both of the reached situations meet the hypotheses. The starting statuses, the restriction on earlier speakers, and the contacts used for discovery are computed on the actual stocks. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Inquiry

open Concern.Arrangements Standing

def respondsHere (r : M) (t : Place M) :=
  t.stock = bothPresent ∧ hearFrom t = {r} ∧ r ∈ bothPresent ∧ r*r ≠ 1 ∧
    priorSpeakers bothPresent bothPresent t.marks r

theorem starts (r : M) (t : Place M) (h : respondsHere r t) :
    live (t.marks r) = true :=
  (mem_filter.mp (show r ∈ hearFrom t by rw [h.2.1]; exact mem_singleton_self r)).2

set_option maxHeartbeats 1500000 in
theorem leads :
    respondsHere (key 4) (Standing.early b (key 4)) ∧ respondsHere g (Standing.late b (key 4)) := by
  obtain ⟨l,r⟩ := bothHappen enabledHere.1
  refine ⟨⟨(equalWork _ l).1,changeOfSpeaker.1,by decide,by decide,?_⟩,
    ⟨(equalWork _ r).1,changeOfSpeaker.2,by decide,by decide,?_⟩⟩
  all_goals unfold priorSpeakers; decide

theorem ableToTest {r : M} (one : r = g ∨ r = key 4) :
    let p := tryTwo e r (e*r) r (returnIfNeeded r (e*r*r))
    safe old bothPresent 4 p ∧ safe involutiveLeft bothPresent 4 p ∧
    reads old bothPresent 4 p ≠ reads involutiveLeft bothPresent 4 p ∧
    leaves old bothPresent 4 p = bothPresent ∧ leaves involutiveLeft bothPresent 4 p = bothPresent ∧
    involved r (route old bothPresent 4 p) ∧ involved r (route involutiveLeft bothPresent 4 p) := by
  have bounds : enabled bothPresent e r ∧ e*r ∉ bothPresent ∧ e*r*r ∈ bothPresent ∧
      e*e = 1 ∧ e*r*(e*r) = 1 ∧ r*r ≠ 1 := by rcases one with rfl | rfl <;> decide
  obtain ⟨on,out,back,init,turn,other⟩ := bounds
  exact atEveryStep (changingSide on out back init turn other).1
    (changingSide on out back init turn other).2

theorem notStillTheOne {r : M} {t : Place M} {k : ℕ} {p : Plan M}
    (start : respondsHere r t) (keep : safe old t.stock k p)
    (join : involved r (route old t.stock k p))
    (different : reads old t.stock k p ≠ reads involutiveLeft t.stock k p) :
    live (written t.stock t.marks (route old t.stock k p) r) = false := by
  apply Bool.eq_false_iff.mpr
  intro liveNow
  rw [start.1] at keep join different liveNow
  exact different (ifStillSpeaking start.2.2.2.2 start.2.2.1 start.2.2.2.1 keep join liveNow)

end Inquiry

end JointDecision.Attempts.Futures.Handoff.Shared
