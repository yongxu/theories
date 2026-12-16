import Shared
import Practice

/-! Recover without a supplied encounter label. The two learned
responses are a different pair of coordinates on the physical wires. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

variable {w : Work}

def route (probe : Bool) := if probe then ruleOnly else both

/-- Only the apparatus performing the work has the input routes.
The writer gets a single stream of port readings. -/
def makeDraft (x : Encounter w) (s : Wires) :=
  let f := Shared.tick (fun b => via (wire s.1) (!b))
  start f w (wire x.e) (liveRun f x.q.desk (x.q.early x.i) x.d (Shared.blank w))

theorem writing (x : Encounter w) (s : Wires) :
    makeDraft x s = (first 0 (wire x.e) w.u w.v (x.q.resume x.i x.d),
      ⟨(Author.run (Author.testing (wire s.1)) w (stream x.q x.i x.d x.e)).pen,
        Witness.connect x⟩) := by
  let seed := fun b => firstChoice b (wire s.1)
  have sameSeed : (fun b => via (wire s.1) (!b)) = seed := funext fun b => (routed_seed s.1 b).symm
  have same := Shared.same seed w (stream x.q x.i x.d x.e)
  rw [Shared.run,stream,List.foldl_append] at same
  dsimp only [makeDraft]
  rw [sameSeed,runs_online,start_eq,same,Witness.connected,stream]
  rfl

/-- During recovery the signs already left by the writer set
the two connections. -/
def cycle (x : Encounter w) (fault : Bool) (s : Wires) :=
  let t := makeDraft x s
  let u := episode 0 (via (wire s.2) fault) t.2.pen.text t.1
  let p := feed t.2.signs.mask u.ear s (size u.ear)
  ({u with ear := p.1},p.2)

theorem physical (x : Encounter w) (fault : Bool) (s : Wires) :
    cycle x fault s = resume x fault s (Witness.connect x).mask := by
  rw [cycle,writing]
  rfl

theorem derived (x : Encounter w) (fault : Bool) (s : Wires) (wide : 2 ≤ count w) :
    cycle x fault s = resume x fault s (route x.probes) := by
  rw [physical,Witness.chooses _ wide]; rfl

/-- Analysis coordinates. An outside observer could read the first
by trying the outlet and the second by passing through both wires. -/
def key (b phase fault : Bool) := via fault (b && phase)
def code (s : Wires) (b : Bool) := key b (wire s.1) (wire s.2)

theorem decoded (s : Wires) (b phase fault : Bool) :
    loss b (mismatch s phase fault) = via (code s b) (key b phase fault) := by
  unfold code mismatch
  cases wire s.1 <;> cases wire s.2 <;> cases phase <;> cases fault <;> cases b <;> rfl

theorem local_change (p b : Bool) (z : Bits) :
    loss b (adjust p (route p) z) = if b = p then false else loss b z := by
  obtain ⟨a,c⟩ := z
  cases a <;> cases c <;> cases p <;> cases b <;> rfl

theorem update (x : Encounter w) (fault : Bool) (s : Wires) (b : Bool)
    (wide : 2 ≤ count w) :
    code (cycle x fault s).2 b =
      if b = x.probes then key b x.initial fault else code s b := by
  rw [derived _ _ _ wide]
  let t := (resume x fault s (route x.probes)).2
  have u := (learns x fault s (route x.probes) wide).1
  have e : via (code t b) (key b x.initial fault) =
      if b = x.probes then false else via (code s b) (key b x.initial fault) := by
    rw [← decoded,← decoded,show mismatch t x.initial fault = _ from u,local_change]
  change code t b = _
  split at e <;> rename_i same
  · rw [if_pos same]
    cases a : code t b <;> cases k : key b x.initial fault <;> simp_all [via]
  · rw [if_neg same]
    cases a : code t b <;> cases c : code s b <;> cases k : key b x.initial fault <;>
      first | rfl | simp [a,c,k,via] at e

theorem pays (x : Encounter w) (fault : Bool) (s : Wires) (wide : 2 ≤ count w) :
    let failed := via (code s x.probes) (key x.probes x.initial fault)
    size (deliver x fault s).ear = 2*failed.toNat ∧
    charge (cycle x fault s).2 = charge s + weight (route x.probes)*failed.toNat := by
  dsimp only
  rw [derived _ _ _ wide,bill _ _ _ wide,(learns _ _ _ _ wide).2,decoded]
  cases via (code s x.probes) (key x.probes x.initial fault) <;> simp

end Organizing.Ports.Drafts.Feedback.Arrival.Repair
