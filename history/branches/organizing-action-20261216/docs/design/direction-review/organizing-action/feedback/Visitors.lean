import FixedPolicy
import Intervene

/-! Run every sign as a unit job through the visitor's own fixed
connection. Keep both pages and the receiver through the handoff. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord

def mark (b : Bool) : H := [single (!b)]

theorem mark_sign (b : Bool) : port (mark b) = some b := by cases b <;> rfl
theorem mark_size (b : Bool) : size (mark b) = 1 := by cases b <;> rfl

def once (c b : Bool) (s : Desk) := episode 0 c (mark (via c b)) s

theorem receives (c b : Bool) (s : Desk) : (once c b s).ear = hit s.ear b := by
  change listenVia c _ (mark (via c b)) s.ear (size (mark (via c b))) = _
  rw [mark_size,listenVia,listenVia]
  change contact s.ear ((port (mark (via c b))).map (via c)) = _
  rw [mark_sign]
  cases c <;> cases b <;> rfl

def visits (c : Bool) (s : Desk) : List Bool → Desk
  | [] => s
  | b::xs => visits c (once c b s) xs

def samplePorts (c : Bool) (s : Desk) : List Bool → Log
  | [] => [port s.ear]
  | b::xs => port s.ear :: samplePorts c (once c b s) xs

theorem actual (c : Bool) (s : Desk) (xs : List Bool) :
    (visits c s xs).ear = walk s.ear xs ∧ samplePorts c s xs = path s.ear xs := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons b xs ih =>
    obtain ⟨a,r⟩ := ih (once c b s)
    rw [visits,samplePorts,a,r,receives,walk_cons,path_cons]
    exact ⟨rfl,rfl⟩

theorem pages (c : Bool) (s : Desk) (l : Nat)
    (old : size s.pages.previous = l) (new : size s.pages.next = 0) (pos : 0 < l) :
    ∀ xs : List Bool, xs.length%2 = 0 →
    size (visits c s xs).pages.previous = l ∧ size (visits c s xs).pages.next = 0 ∧
      (visits c s xs).extra = s.extra
  | [],_ => ⟨old,new,rfl⟩
  | [_],e => by contradiction
  | a::b::xs,e => by
    have pair : size (once c b (once c a s)).pages.previous = l ∧
        size (once c b (once c a s)).pages.next = 0 ∧
        (once c b (once c a s)).extra = s.extra := by
      simp only [once,episode,(fields ..).1,(fields ..).2,mark_size,payment,old,new,
        Nat.zero_min,Nat.add_zero,and_true]; omega
    rw [List.length_cons,List.length_cons] at e
    obtain ⟨u,v,cost⟩ := pages c _ l pair.1 pair.2.1 pos xs (by omega)
    exact ⟨u,v,cost.trans pair.2.2⟩

theorem handoff {w : Work} (window : Window w) (c : Bool) (xs : List Bool)
    (returns : outside (walk window.desk.ear xs) = outside window.desk.ear) :
    let t := visits c window.desk xs
    Ready (restDesk t) (size w.u) ∧ t.extra = window.desk.extra ∧
      size t.ear = size window.desk.ear := by
  have mag : size (walk window.desk.ear xs) = size window.desk.ear := by rw [size,returns]; rfl
  have even := (OneLook.range window.desk.ear false xs).2
  change size (walk window.desk.ear xs) % 2 = _ at even
  have pos := w.odd
  obtain ⟨a,b,due⟩ := pages c window.desk _ window.prev window.next (by omega) xs (by omega)
  refine ⟨⟨a,b,?_⟩,due,by rw [(actual ..).1,mag]⟩
  simp only [restDesk,← sign_none,← read_outside,silent,drain_size,Nat.sub_self]

end Organizing.Ports.Drafts.Feedback.Arrival.ReturnWord
