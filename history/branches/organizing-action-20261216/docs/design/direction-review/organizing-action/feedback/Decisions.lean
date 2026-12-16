import Choices

/-! From the viewpoint of current delivery there are four good
choices. The comparison requires no probability on the failures. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse.Choice

def matching (p : Choice) (a c : Bool) :=
  via p.outlet p.skipMark = via a c

def splitAt (a c : Bool) : Choice := ⟨a,c,a⟩
def compensate (failed : Bool) : Choice := ⟨false,failed,false⟩

theorem four (a c r skip o : Bool) :
    matching ⟨r,o,skip⟩ a c ↔ o = via skip (via a c) := by
  unfold matching
  cases a <;> cases c <;> cases r <;> cases skip <;> cases o <;> decide

theorem good (a c : Bool) :
    (splitAt a c).matching a c ∧ (compensate (via a c)).matching a c := by
  unfold matching
  cases a <;> cases c <;> decide

theorem match_iff (p : Choice) (b e c : Bool) :
    p.deliveredSign b c = !e ↔ p.matching (decide (b=e)) c := by
  unfold matching deliveredSign
  obtain ⟨r,o,g⟩ := p
  dsimp only
  cases b <;> cases e <;> cases c <;> cases o <;> cases g <;> decide

theorem now_iff (p : Choice) (s : InUse) (e b fault : Bool)
    (unit : outside s.ear = unitAt e) (live : port s.scene.work = some b)
    (time : 3 ≤ size s.scene.work) (odd : size s.scene.work%2 = 1)
    (prev : size s.scene.pages.previous = size s.scene.work) :
    size (p.after s fault (size s.scene.work-2)) = 0 ↔
      p.matching (decide (b=e)) (via (wire s.wires.2) fault) := by
  rw [result p s fault e b unit live time odd prev,← match_iff]
  split <;> simp_all

/-- The physical signal available after only the first beat. -/
def quick (s : InUse) (fault : Bool) : Choice :=
  let b := (port s.scene.work).getD false
  compensate (port (hit s.ear (via (via (wire s.wires.2) fault) b))).isSome

theorem rival (s : InUse) (e b fault : Bool)
    (unit : outside s.ear = unitAt e) (live : port s.scene.work = some b) :
    quick s fault = compensate (via (decide (b=e)) (via (wire s.wires.2) fault)) := by
  rw [quick,live,Option.getD_some,first_readout _ _ _ _ unit]
  cases via (decide (b=e)) (via (wire s.wires.2) fault) <;> rfl

/-- All four successful choices give the very same recorded
receiver events after every further beat. -/
theorem identical (p q : Choice) (s : InUse) (e b fault : Bool)
    (live : port s.scene.work = some b)
    (time : 3 ≤ size s.scene.work) (prev : size s.scene.pages.previous = size s.scene.work)
    (x : p.matching (decide (b=e)) (via (wire s.wires.2) fault))
    (y : q.matching (decide (b=e)) (via (wire s.wires.2) fault))
    (k : Nat) (le : k ≤ size s.scene.work - 2) :
    p.after s fault k = q.after s fault k := by
  rw [history p s fault b live time prev k le,history q s fault b live time prev k le,
    (match_iff ..).mpr x,(match_iff ..).mpr y]

/-- Count changes on the two wires separately from the quiet
events on the work itself. -/
theorem bill (p : Choice) (s : InUse) (fault b : Bool)
    (live : port s.scene.work = some b)
    (time : 3 ≤ size s.scene.work) (prev : size s.scene.pages.previous = size s.scene.work) :
    let t := p.apply s fault
    charge t.wires = charge s.wires + p.rule.toNat + p.outlet.toNat ∧
    t.scene.work.length + p.skipMark.toNat = s.scene.work.length + 4 := by
  refine ⟨?_,(choose _ b p.skipMark live time prev).2.2.2.1⟩
  simp only [charge,apply,(turning ..).2]; omega

end Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse.Choice
