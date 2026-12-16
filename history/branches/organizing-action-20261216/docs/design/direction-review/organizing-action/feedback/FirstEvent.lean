import StartTime

/-! When every event must add a unit to the work, the oldest
physical mark already fixes its direction. Histories are newest first. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

theorem net_range (h : H) : -(h.length : Int) ≤ net h ∧ net h ≤ h.length := by
  induction h with
  | nil => exact ⟨by decide,by decide⟩
  | cons e h ih =>
    have bound : -1 ≤ value e ∧ value e ≤ 1 := by
      obtain ⟨x,y⟩ := e; cases x <;> cases y <;> decide
    rw [List.length_cons,show net (e::h) = _ from add_net h e]; omega

theorem oldest (h : H) (e : Event) : net (h ++ [e]) = net h + value e := by
  induction h with
  | nil => exact add_net [] e
  | cons a h ih =>
    rw [List.cons_append,show net (a::(h ++ [e])) = _ from add_net (h++[e]) a,
      show net (a::h) = _ from add_net h a,ih]
    omega

theorem force_first (w : Work) (h : H) (e : Event) (b : Bool)
    (amount : size (h++[e]) = size w.u) (cheap : (h++[e]).length ≤ size w.u)
    (target : port (h++[e]) = some (!b)) :
    (h++[e]).length = size w.u ∧ e = single b := by
  have lo := net_range (h++[e])
  have len : (h++[e]).length = size w.u := by
    rw [size,outside] at amount; split at amount <;> omega
  have turns : wire (h++[e]) = true := by simp [wire,len,w.odd]
  refine ⟨len,?_⟩
  rw [size,outside,if_pos turns,oldest] at amount
  rw [read_outside,outside,if_pos turns,oldest] at target
  have span := net_range h
  rw [List.length_append,List.length_cons,List.length_nil] at len
  obtain ⟨x,y⟩ := e
  cases x <;> cases y <;> cases b <;> first | rfl |
    (simp only [sign,Bool.not_true,Bool.not_false,
      show value (true,true) = 1 by rfl,show value (true,false) = -1 by rfl,
      show value (false,false) = 0 by rfl,show value (false,true) = 0 by rfl] at amount target
     repeat' first | contradiction | omega | split at target)

/-- Only the first event's second bit must be determined by live input.
It stays a fact of the history. Everything after that first event can
use arbitrary knowledge, including the actual route. The final job
is a single trace. No substituting a second completed draft. -/
def Minimal (w : Work) :=
  ∃ f : Reader, Irrevocable f ∧ ∀ (q : Window w) (i : Nat) (d : H),
    ∃ (front rest : Log) (e : Event) (h : H),
      path q i d = front ++ rest ∧ f (front.filterMap id) = some e.2 ∧
      h.length ≤ rest.length ∧ (h++[e]).length ≤ size w.u ∧ size (h++[e]) = size w.u ∧
      size (together w (q.resume i d) d (h++[e])).ear = 0

theorem necessary (w : Work) (ok : Minimal w) : 2 ≤ size w.v := by
  obtain ⟨f,fixed,works⟩ := ok
  apply (start_iff w).mp
  refine ⟨f,fixed,?_⟩
  intro q i d
  obtain ⟨front,rest,e,h,eq,seen,time,cheap,amount,success⟩ := works q i d
  rw [first_use _ _ (q.resumed i d).1 _ _ amount] at success
  split at success
  next target =>
    obtain ⟨len,same⟩ := force_first w h e (wire d) amount cheap target
    rw [same] at seen
    rw [List.length_append,List.length_cons,List.length_nil] at len
    exact ⟨front,rest,eq,by omega,seen⟩
  next => contradiction

end Organizing.Ports.Drafts.Feedback.Arrival
