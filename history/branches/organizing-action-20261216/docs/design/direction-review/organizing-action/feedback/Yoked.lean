import PrivateCost

/-! Let the receiver encounter a private crossing after the writer
has completed the draft. Compare the true return with the very
same two sets of events sent to the opposite copies. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.Repair

variable {w : Work}

def logOf (x : Encounter w) := stream x.q x.i x.d x.e

theorem same_inputs (s u : Field w) (late change : Bool) :
    logOf (s.lesson late change) = logOf (u.lesson late change) := by
  have eq : outside (s.beforeWriter late).desk.ear = outside (u.beforeWriter late).desk.ear :=
    (s.prior_balance late).trans (u.prior_balance late).symm
  rw [logOf,logOf,as_wave,as_wave]
  simp only [Field.lesson,Window.heard,Window.early,size,eq,
    same_signals (d:=Field.visitor) (e:=Field.visitor) eq rfl]

namespace Twin

def trained (w : Work) (fault : Bool) :=
  (initial w).act ⟨false,fault,true⟩

def carry (w : Work) (fault swap : Bool) : Field w :=
  {trained w fault with wires := (trained w (via swap fault)).wires}

/-- Both copies have the same draft and input. The receiver bill and
the number of packets reaching the starting rule differ. -/
theorem first (w : Work) (fault : Bool) (wide : 2 ≤ count w) :
    (initial w).due false fault true = 2*fault.toNat ∧
    charge (trained w fault).wires = fault.toNat ∧
    wire (trained w fault).wires.2 = false ∧ wire (trained w fault).wires.1 = fault := by
  let s := initial w
  let t : Trial := ⟨false,fault,true⟩
  obtain ⟨time,cost⟩ := s.expense_now t wide
  have seen : code (trained w fault).wires true = key true false fault := s.effect t true wide
  have other : wire (trained w fault).wires.2 = false := by
    have e := s.effect t false wide
    change key false _ (wire (trained w fault).wires.2) = false at e
    cases a : wire (trained w fault).wires.2 <;> rw [a] at e <;> first | rfl | contradiction
  have err : via (code s.wires t.change) t.need = fault := by cases fault <;> rfl
  rw [err] at time cost
  refine ⟨time,?_,other,?_⟩
  · change charge (trained w fault).wires = 0 + 1*fault.toNat at cost
    simpa using cost
  · simp only [code,key,other] at seen
    generalize wire (trained w fault).wires.1 = u at seen ⊢
    cases u <;> cases fault <;> first | rfl | simp [via] at seen

theorem same_total (w : Work) (swap : Bool) (wide : 2 ≤ count w) :
    charge (carry w false swap).wires + charge (carry w true swap).wires = 1 := by
  simp only [carry,(first _ _ wide).2.1]
  cases swap <;> rfl

/-- The follow-up keeps the visited route change. The private
crossing and the phase of attachment can independently change. -/
theorem next (w : Work) (fault swap late nextFault : Bool) (wide : 2 ≤ count w) :
    let s := carry w fault swap
    s.due late nextFault true = 2*(via (via swap fault) (via late nextFault)).toNat ∧
    s.due late nextFault false = 2*nextFault.toNat := by
  let s := carry w fault swap
  have outlet : wire s.wires.2 = false := (first _ _ wide).2.2.1
  have rule : wire s.wires.1 = via swap fault := (first _ _ wide).2.2.2
  have a := (s.expense_now ⟨late,nextFault,true⟩ wide).1
  have b := (s.expense_now ⟨late,nextFault,false⟩ wide).1
  dsimp only [Trial.need,code] at a b
  rw [outlet,rule] at a b
  refine ⟨a.trans ?_,b.trans ?_⟩ <;>
    cases via swap fault <;> cases late <;> cases nextFault <;> rfl

theorem repeats (w : Work) (fault swap : Bool) (wide : 2 ≤ count w) :
    let s := carry w fault swap
    s.due false fault true = 2*swap.toNat ∧
    ((s.lesson false true).draft s.wires.1).length = size w.u+1 ∧
    (Witness.connect (s.lesson false true)).spent = 5 := by
  have e := (next w fault swap false fault wide).1
  refine ⟨e.trans ?_,Field.draft_cost _ _ _ _ wide,Field.listener _ _ _ wide⟩
  cases fault <;> cases swap <;> rfl

/-- Allow arbitrary computation on both timed input histories and
a new choice of any full work and outlet. No access to absolute
elapsed recovery time, post-delivery ports, or the returned wires. -/
def blind (w : Work) (f : Log → Log → H × Bool) :=
  ∀ fault : Bool,
    let x := (trained w fault).lesson false true
    let a := f (logOf ((initial w).lesson false true)) (logOf x)
    size a.1 = size w.u ∧
    size (episode 0 (via a.2 fault) a.1
      (Feedback.first 0 (wire x.e) w.u w.v (x.q.resume x.i x.d))).ear = 0

theorem missing (w : Work) (f : Log → Log → H × Bool) : ¬ blind w f := by
  intro win
  let xs := logOf ((initial w).lesson false true)
  have forced (fault : Bool) : port (f xs xs).1 = some (via (via (f xs xs).2 fault) true) := by
    let x := (trained w fault).lesson false true
    have h := win fault
    dsimp only at h
    rw [same_inputs (trained w fault) (initial w)] at h
    obtain ⟨amount,success⟩ := h
    rw [directed w _ (x.q.resumed x.i x.d).1 _ _ _ amount,
      Field.direction] at success
    split at success
    · assumption
    · contradiction
  have impossible := (forced false).symm.trans (forced true)
  cases a : (f xs xs).2 <;> rw [a] at impossible <;> contradiction

end Twin
end Organizing.Ports.Drafts.Feedback.Arrival.Repair
