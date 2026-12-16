import Revealing

/-! In addition to the first proposal, allow a constant unknown
crossing on delivery. Both affect the same recovery signal. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

structure Encounter (w : Work) where
  q : Window w
  i : Nat
  d : H
  e : H

variable {w : Work}

theorem routed_seed (r : H) (b : Bool) : firstChoice b (wire r) = via (wire r) (!b) := by
  cases wire r <;> cases b <;> rfl

namespace Encounter

variable (x : Encounter w)

/-- The next two facts are for the analyst. The circuit itself
observes neither. -/
def initial := phase x.q
def probes : Bool :=
  decide (size x.q.desk.ear ≤ x.i+1 ∧ lastOld x.q.desk.ear = some (wire x.d) ∧
    wire x.d ≠ wire x.e)

theorem tests : x.probes = true ↔ exposes x.q x.i x.d x.e := by
  simp [probes,exposes]

def draft (r : H) :=
  (Author.run (Author.testing (wire r)) w (stream x.q x.i x.d x.e)).pen.text

def writes (r : H) := offer (wire r) (signs x.q x.i x.d x.e)

def finish (r : H) (cross : Bool) :=
  episode 0 cross (x.draft r) (first 0 (wire x.e) w.u w.v (x.q.resume x.i x.d))

theorem ordinary (r : H) :
    x.finish r false = Author.deliver (Author.testing (wire r)) x.q x.i x.d x.e := by
  rw [Author.deliver,play_eq]
  rfl

theorem delivery (r : H) (cross : Bool) :
    size (x.finish r cross).ear =
      if via cross (x.writes r) = wire x.e then 0 else 2 := by
  have ready := (x.q.resumed x.i x.d).1
  have ok := Author.acts_on_offer x.q x.i x.d x.e (wire r)
  have amount : size (x.draft r) = size w.u := ok.1
  have sign : port (x.draft r) = some (!(x.writes r)) := ok.2.1
  rw [finish,directed w _ ready _ _ _ amount,sign]
  cases wire x.e <;> cases x.writes r <;> cases cross <;> rfl

theorem pages (r : H) (cross : Bool) :
    let t := x.finish r cross
    size t.pages.previous = size w.u ∧ size t.pages.next = 0 ∧ t.extra = x.q.desk.extra := by
  have t := (action x.q x.i x.d x.e r).2
  rw [← x.ordinary] at t
  exact t

theorem local_error (r : H) (enough : 2 ≤ count w) :
    via (x.writes r) (wire x.e) = (x.probes && via (wire r) x.initial) := by
  have wrong : x.writes r ≠ wire x.e ↔ wire r ≠ x.initial ∧ x.probes = true := by
    rw [tests]
    exact error_iff _ _ _ _ _ enough
  cases a : x.writes r <;> cases b : wire x.e <;> cases c : wire r <;>
    cases z : x.initial <;> cases p : x.probes <;> first | rfl | simp [a,b,c,z,p] at wrong

/-- A changed proposal rule affects just a probing encounter.
A crossed output affects every encounter. Either can leave the same
two corrections. When both are wrong they can conceal each other. -/
theorem cost (r : H) (cross : Bool) (enough : 2 ≤ count w) :
    size (x.finish r cross).ear =
      if via cross (x.probes && via (wire r) x.initial) then 2 else 0 := by
  rw [delivery,← local_error x r enough]
  cases x.writes r <;> cases wire x.e <;> cases cross <;> rfl

theorem closed (r : H) (cross : Bool) :
    Ready (restDesk (x.finish r cross)) (size w.u) := by
  have p := x.pages r cross
  refine ⟨p.1,p.2.1,?_⟩
  rw [← sign_none,← read_outside,silent]
  change size (drain _ (size _)) = 0
  rw [drain_size,Nat.sub_self]

end Encounter
end Organizing.Ports.Drafts.Feedback.Arrival
