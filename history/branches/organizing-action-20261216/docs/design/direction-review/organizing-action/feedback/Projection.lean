import Offer

/-! The live work chooses which confirmations to ignore. Route
the visible work port back through its own current wire. This
retains the original proposal under growth and a final turn. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

def projection (h : H) := (port h).map (via (wire h))

theorem projected_turn (h : H) :
    projection (inject h quiet) = projection h := by
  rw [projection,projection,turn_port,wire_append (inject _ _) h 1 rfl]
  cases wire h <;> rcases port h with _|(_|_) <;> rfl

theorem projected_growth (p : Pen) (o : Option Bool) (b : Bool)
    (e : projection p.text = some b) :
    projection (p.grow o).text = some b := by
  rw [← e,projection,projection,(Pen.grows ..).2,
    show wire (p.grow o).text = !(wire p.text) from wire_append _ p.text 1 rfl]
  have active : port p.text ≠ none := by intro f; simp [projection,f] at e
  obtain ⟨x,a⟩ := Option.ne_none_iff_exists'.mp active
  rw [a]
  cases wire p.text <;> cases x <;> rfl

theorem projected (p : Pen) (o target : Option Bool) (b : Bool)
    (e : projection p.text = some b) :
    projection (p.tick o target).text = some b := by
  rw [Pen.tick]
  split
  · exact projected_growth _ _ _ e
  split
  · rw [Pen.fix]
    split
    · exact (projected_turn _).trans e
    · exact e
  · exact e

namespace Author

/-- Accept a repeat exactly when it would change the first proposal.
The only access from the second trace to the gate is through its
physical port and wiring. -/
def compareWith (seed : Bool → Bool) : Mode :=
  ⟨true,seed,fun h b => decide (projection h ≠ some b)⟩

theorem unchanged (r : Mode) (s : Author) (xs : Log) (b : Bool)
    (e : result s.marks = some b) :
    result (xs.foldl (step r) s).marks = some b := by
  induction xs generalizing s with
  | nil => exact e
  | cons o xs ih =>
    rw [List.foldl_cons]
    exact ih _ (read_fixed s.marks (o.bind (gate r s)) b e)

theorem constant (r : Mode) (s : Author) (xs : Log) (b : Bool)
    (e : projection s.pen.text = some b) :
    projection (xs.foldl (step r) s).pen.text = some b := by
  induction xs generalizing s with
  | nil => exact e
  | cons o xs ih =>
    rw [List.foldl_cons]
    exact ih _ (projected _ _ _ _ e)

theorem recorded (seed : Bool → Bool) (w : Work) (b : Bool) :
    let t := step (compareWith seed) (begin w) (some b)
    projection t.pen.text = some (seed b) ∧ port t.marks.1 = some b ∧ port t.marks.2 = none := by
  have stock : port w.u ≠ none := by rw [w.positive]; simp
  have h : Pen.adding (Pen.blank w) (some (seed b)) := ⟨stock,.inr (by simp)⟩
  have n : port (inject [] (single (!b))) = some b := by cases b <;> rfl
  refine ⟨?_,n,rfl⟩
  change projection ((Pen.blank w).tick (some (seed b)) _).text = _
  rw [Pen.tick,if_pos h]
  change projection (inject [] (single (seed b))) = some (seed b)
  cases seed b <;> rfl

theorem no_tick (r : Mode) (w : Work) (go : r.early = true) :
    step r (begin w) none = begin w := by
  have stock : port w.u ≠ none := by rw [w.positive]; simp
  simp [step,begin,Pen.blank,Pen.tick,Pen.adding,receiveSign,readPulse,PulsesOnly.listen,
    go,stock,show port [] = none by rfl]

end Author
end Organizing.Ports.Drafts.Feedback.Arrival
