import Yoked

/-! A rival needs only the duration of recovery, not the signs on
that path. It can reproduce even the events left on each wire. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

def once (m : Bits) (s : Wires) :=
  (receive s.1 (packet m.1 true true),receive s.2 (packet m.2 false false))

theorem duration (m : Bits) (h : H) (s : Wires) (short : size h = 0 ∨ size h = 2) :
    (feed m h s (size h)).2 = if size h = 0 then s else once m s := by
  rcases short with a|a
  · rw [a]; rfl
  obtain ⟨b,e⟩ := start_sign h
  rw [a,feed,e (by omega)]
  dsimp only
  rw [feed,spend_port h (by omega),e (by omega)]
  cases b <;> cases m with
  | mk x y => cases x <;> cases y <;> rfl

def timed (xs : Log) (delay : Nat) (s : Wires) :=
  if delay = 0 then s else once (route (bothRepeated (xs.filterMap id))) s

variable {w : Work}

theorem clock_rival (x : Encounter w) (fault : Bool) (s : Wires) (wide : 2 ≤ count w) :
    (cycle x fault s).2 = timed (logOf x) (size (deliver x fault s).ear) s := by
  have short : size (deliver x fault s).ear = 0 ∨ size (deliver x fault s).ear = 2 := by
    rw [bill x fault s wide]; split <;> simp
  have a : bothRepeated ((logOf x).filterMap id) = x.probes := detected x wide
  rw [derived _ _ _ wide,timed,a]
  exact duration _ _ _ short

/-- Replace the outlet together with its crossing. Carry over the
existing selector. This is different from changing the fault while
the old delivery wire stays installed. -/
def replaceLine (s : Field w) : Field w := {s with wires := (s.wires.1,[])}

theorem compensation (w : Work) (wide : 2 ≤ count w) :
    let s := Twin.trained w true
    s.due false true true = 0 ∧
    s.due false true false = 2 ∧
    ((s.lesson false false).draft s.wires.1).length = size w.u+1 ∧
    (replaceLine s).due false false true = 2 := by
  let s := Twin.trained w true
  have selector : wire s.wires.1 = true := (Twin.first _ true wide).2.2.2
  have fresh : (replaceLine s).state false false = (true,false) := by
    simp only [Field.state,replaceLine,mismatch,selector]; rfl
  refine ⟨(Twin.repeats w true false wide).1,(Twin.next w true false false true wide).2,?_,?_⟩
  · rw [Field.draft_cost _ _ _ _ wide,selector]; rfl
  · rw [((replaceLine s).after _ _ _ clear wide).2.2,fresh]; rfl

end Organizing.Ports.Drafts.Feedback.Arrival.Repair
