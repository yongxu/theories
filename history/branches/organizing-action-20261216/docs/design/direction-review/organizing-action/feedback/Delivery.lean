import Patient

/-! No extra event is allowed at the handoff. Distinguish the route
of the visit from the route actually doing the three opening jobs. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

variable {w : Work}

def stream (q : Window w) (i : Nat) (d e : H) :=
  q.heard i d ++ evidence w (wire e) (q.resume i d)

theorem as_wave (q : Window w) (i : Nat) (d e : H) :
    stream q i d e = q.heard i d ++ wave (wire e) (beats w) := by
  rw [stream,timeline _ _ (q.resumed i d).1]

/-- Start the writer before any service, leave it connected throughout
and spend the text on hand without reading the receiver at handoff. -/
def play {S : Type} (f : S → Option Bool → S) (initial : S) (text : S → H)
    (q : Window w) (i : Nat) (d e : H) : Desk :=
  let t := start f w (wire e) (liveRun f q.desk (q.early i) d initial)
  episode 0 false (text t.2) t.1

theorem play_eq {S : Type} (f : S → Option Bool → S) (initial : S) (text : S → H)
    (q : Window w) (i : Nat) (d e : H) :
    play f initial text q i d e =
      together w (q.resume i d) e (text ((stream q i d e).foldl f initial)) := by
  dsimp only [play]
  rw [runs_online,start_eq,stream,List.foldl_append]
  rfl

theorem effect (q : Window w) (i : Nat) (d e m : H) (b : Bool)
    (amount : size m = size w.u) (orientation : port m = some (!b)) :
    let t := together w (q.resume i d) e m
    size t.ear = (if b = wire e then 0 else 2) ∧
    size t.pages.previous = size w.u ∧ size t.pages.next = 0 ∧ t.extra = q.desk.extra := by
  have ready := q.resumed i d
  have r := before ready.1 w.short 0 (wire e)
  constructor
  · rw [first_use w _ ready.1 e m amount,orientation]; simp
  · simp only [together,episode,(fields ..).1,(fields ..).2,payment,r.1,r.2.1,r.2.2,ready.2,
      amount,Nat.zero_min,Nat.sub_zero,Nat.sub_self,Nat.zero_add,Nat.add_zero,and_self]

theorem first_answer (xs : List Bool) (last : Option Bool) (a : Bool)
    (k : Nat) (long : 2 ≤ k) :
    listen last (xs ++ List.replicate k a) = some ((listen last xs).getD a) := by
  induction xs generalizing last with
  | nil =>
    rw [List.nil_append,show k = (k-2)+1+1 by omega,List.replicate_succ,List.replicate_succ,
      doubled]
    rfl
  | cons b xs ih =>
    rw [List.cons_append,listen,listen]
    split
    · rfl
    · exact ih _

def adopted (q : Window w) (i : Nat) (d e : H) :=
  (listen none (live q.desk.ear (q.early i) d)).getD (wire e)

namespace Author

def deliver (r : Mode) (q : Window w) (i : Nat) (d e : H) :=
  play (step r) (begin w) (fun s => s.pen.text) q i d e

theorem delivered (r : Mode) (q : Window w) (i : Nat) (d e : H) (b : Bool)
    (ok : Done r.early w (run r w (stream q i d e)) b) :
    let t := deliver r q i d e
    size t.ear = (if b = wire e then 0 else 2) ∧
    size t.pages.previous = size w.u ∧ size t.pages.next = 0 ∧ t.extra = q.desk.extra := by
  rw [deliver,play_eq]
  exact effect _ _ _ _ _ _ ok.1 ok.2.1

theorem different (seed : Bool → Bool) (q : Window w) (i : Nat) (d e : H) (width : 2 ≤ count w) :
    Done true w (run (simple true seed) w (stream q i d e)) (adopted q i d e) := by
  have real : listen none ((stream q i d e).filterMap id) = some (adopted q i d e) := by
    rw [stream,List.filterMap_append,echoes _ _ (q.resumed i d).1,first_answer _ _ _ _ width]
    rfl
  rw [as_wave] at real ⊢
  exact provisional seed _ _ _ _ (received _ _ _) real

theorem risk (seed : Bool → Bool) (q : Window w) (i : Nat) (d e : H) (wide : 2 ≤ count w) :
    size (deliver (simple true seed) q i d e).ear = if adopted q i d e = wire e then 0 else 2 :=
  (delivered (simple true seed) q i d e _ (different seed q i d e wide)).1

theorem steady (seed : Bool → Bool) (q : Window w) (i : Nat) (d : H) (wide : 2 ≤ count w) :
    size (deliver (simple true seed) q i d d).ear = 0 := by
  rw [(delivered (simple true seed) q i d d (wire d) (on_time seed q i d wide)).1,if_pos rfl]

theorem without_revision (q : Window w) (i : Nat) (d : H) (le : 2 ≤ size w.v) :
    size (deliver waitFor q i d d).ear = 0 := by
  have ok := patient _ _ _ (time_to_wait q i d le)
  rw [(delivered waitFor q i d d (wire d) ok).1,if_pos rfl]

/-- A single ordinary quiet event on the visitor changes its wire.
Holding the work and the change fixed, earlier service can now hurt. -/
theorem reversed (seed : Bool → Bool) (w : Work) (wide : 2 ≤ count w) (d : H) (crossed : wire d = true) :
    let q := backlog w 1
    let e := inject d quiet
    size (deliver (simple true seed) q 0 d d).ear = 0 ∧ size (deliver (simple true seed) q 1 d d).ear = 0 ∧
    size (deliver (simple true seed) q 0 d e).ear = 0 ∧ size (deliver (simple true seed) q 1 d e).ear = 2 := by
  have x : wire (inject d quiet) = false := by
    rw [wire_append (inject d quiet) d 1 rfl,crossed]; rfl
  let h : H := [single false,single false]
  have z : outside (backlog w 1).desk.ear = outside h := by rw [owed]; decide
  have same := same_signals (d := d) (e := [quiet]) z crossed
  have len : size (backlog w 1).desk.ear = 2 := by rw [size,owed]; decide
  dsimp only
  rw [steady seed _ _ _ wide,steady seed _ _ _ wide,risk seed _ _ _ _ wide,risk seed _ _ _ _ wide]
  simp only [adopted,live,same,Window.early,len,x]
  decide

end Author
end Organizing.Ports.Drafts.Feedback.Arrival
