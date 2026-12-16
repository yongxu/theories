import Replay

/-! Which information had already reached the writer? What enters
only through the receiver's response to the first pulse? -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse

variable {w : Work}

/-- An alternative that inspects the work at handoff and consults
only the activity of the receiver after the first outgoing pulse. -/
def diagnose (bad reply : Bool) : Choice :=
  ⟨bad,via bad reply,bad⟩

def notice (s : InUse) := decide (port s.scene.work = port s.ear)

def reply (s : InUse) (fault : Bool) :=
  let b := (port s.scene.work).getD false
  port (hit s.ear (via (via (wire s.wires.2) fault) b))

theorem sources (x : Encounter w) (fault : Bool) (s : Wires) (wide : 2 ≤ count w) :
    let t := startWith x s
    notice t = exposed x s ∧
    reply t fault =
      if via (exposed x s) (via (wire s.2) fault) then some (!wire x.e) else none := by
  obtain ⟨ear,live,_,_,_⟩ := initial_ports x s
  have portNow : port (startWith x s).ear = some (wire x.e) := by
    rw [read_outside,ear]; cases wire x.e <;> rfl
  dsimp only
  rw [notice,live,portNow,reply,live,Option.getD_some,first_readout _ _ _ _ ear,
    wrong x s wide]
  simp only [Option.some.injEq,wrong x s wide]
  exact ⟨trivial,rfl⟩

theorem timing (x : Encounter w) (fault : Bool) (s : Wires) (wide : 2 ≤ count w) :
    let t := startWith x s
    let p := diagnose (notice t) (reply t fault).isSome
    p = Choice.splitAt (exposed x s) (via (wire s.2) fault) ∧
    p.apply t fault = run (heldSign x s) fault t 2 := by
  have d (a c : Bool) : diagnose a
      (if via a c then some (!wire x.e) else none).isSome = Choice.splitAt a c := by
    cases a <;> cases c <;> rfl
  obtain ⟨ear,live,len,pages,_⟩ := initial_ports x s
  dsimp only
  rw [(sources x fault s wide).1,(sources x fault s wide).2,d,available _ _ wide,
    pair_choice _ _ _ fault ear live (by rw [len]; exact enough_time wide) pages,wrong x s wide]
  exact ⟨rfl,rfl⟩

/-- Remove the first response. Nothing available before transmission
can choose one response that works under both unseen reversals. -/
theorem no_response (x : Encounter w) (s : Wires) (p : Choice) (wide : 2 ≤ count w) :
    ¬ ∀ fault, size (p.complete x fault s).ear = 0 := by
  intro ok
  have a := (p.works_iff x false s wide).mp (ok false)
  have b := (p.works_iff x true s wide).mp (ok true)
  have eq := a.symm.trans b
  cases e : exposed x s <;> cases c : wire s.2 <;> rw [e,c] at eq <;> contradiction

def stateWith (x : Encounter w) (fault a c : Bool) : Wires :=
  (site (via a x.initial),site (via c fault))

theorem realize (x : Encounter w) (fault a c : Bool) (test : x.probes = true) :
    let s := stateWith x fault a c
    exposed x s = a ∧ via (wire s.2) fault = c := by
  simp only [stateWith,exposed,site_wire,test,Bool.true_and]
  cases x.initial <;> cases a <;> cases c <;> cases fault <;> exact ⟨rfl,rfl⟩

/-- Use the same encounter but suppress all access to the private
work and the choices of both wires. Even the exact responding port
after the first pulse cannot pick the changes needed for transfer. -/
theorem response_alone (x : Encounter w) (fault : Bool) (wide : 2 ≤ count w)
    (test : x.probes = true) (f : Option Bool → Choice) :
    ¬ ∀ s : Wires, f (reply (startWith x s) fault) =
      Choice.splitAt (exposed x s) (via (wire s.2) fault) := by
  intro ok
  have clean (a : Bool) : f none = Choice.splitAt a a := by
    have t := ok (stateWith x fault a a)
    obtain ⟨b,c⟩ := realize x fault a a test
    rw [(sources _ _ _ wide).2,b,c] at t
    cases a <;> exact t
  have no := congrArg Choice.rule ((clean true).symm.trans (clean false))
  contradiction

end Organizing.Ports.Drafts.Feedback.Arrival.Repair.InUse
