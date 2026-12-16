import OldRepeat
import Disagreement

/-! Which experience can correct a wrong starting rule? The condition
is derived from the encounters. No signal carries a success label. -/
set_option autoImplicit false
namespace Organizing.Ports.Drafts.Feedback.Arrival

variable {w : Work}

def phase (q : Window w) := decide (size q.desk.ear%2 = 1)

theorem phase_eq (q : Window w) : size q.desk.ear%2 = (phase q).toNat := by
  unfold phase
  by_cases h : size q.desk.ear%2 = 1
  · simp [h]
  · simp [h]; omega

theorem contrary_seen (c : Bool) (last : Option Bool) (xs : List Bool)
    (b : Bool) (ne : c ≠ b) (heard : listen last xs = some b) :
    contrary c last xs = some b := by
  induction xs generalizing last with
  | nil => contradiction
  | cons x xs ih =>
    rw [listen] at heard
    split at heard
    next eq =>
      cases heard
      rw [contrary,if_pos ⟨Ne.symm ne,eq⟩]
    next different =>
      rw [contrary,if_neg (fun e => different e.2),ih _ heard]

theorem distinct (guess actual : Bool) (ne : guess ≠ actual) (xs : List Bool) :
    proposal guess xs ≠ proposal actual xs := by
  unfold proposal
  cases guess <;> cases actual <;> cases (xs.head?.getD false) <;> first | contradiction | decide

/-- A mistaken proposal rule matters exactly when the old context
could produce a convincing repeat and the new work reverses it. -/
theorem error_iff (q : Window w) (i : Nat) (d e : H) (guess : Bool)
    (enough : 2 ≤ count w) :
    offer guess (signs q i d e) ≠ wire e ↔ guess ≠ phase q ∧ exposes q i d e := by
  by_cases good : guess = phase q
  · subst guess
    have correct := (handles w (phase q) enough _ _ ⟨q,i,d,e,phase_eq q,rfl,rfl⟩).1
    simp [correct]
  rw [visible_change,and_iff_right good]
  let xs := live q.desk.ear (q.early i) d
  have heard : xs ≠ [] := Author.received _ _ _
  let c := proposal guess xs
  have initial := earlier q.desk.ear (q.early i) d (phase q) (Nat.min_le_right ..) (phase_eq q)
  rw [offer,supply]
  rw [begins _ _ _ heard]
  change (contrary c none (xs++List.replicate (count w) (wire e))).getD c ≠ wire e ↔
    listen none xs = some (!wire e)
  cases visible : listen none xs with
  | none =>
    rw [check_later _ _ _ (no_repeat c _ _ visible) _ _ enough]
    split
    next eq => simp [eq]
    next => simp
  | some b =>
    have last : proposal (phase q) xs = b := same_first _ _ _ initial _ visible
    have ne : c ≠ b := by rw [← last]; exact distinct guess _ good xs
    rw [maintains _ _ _ _ _ (contrary_seen _ _ _ _ ne visible)]
    cases wire e <;> cases b <;> simp

theorem action (q : Window w) (i : Nat) (d e : H) (r : H) :
    let t := Author.deliver (Author.testing (wire r)) q i d e
    size t.ear = (if offer (wire r) (signs q i d e) = wire e then 0 else 2) ∧
    size t.pages.previous = size w.u ∧ size t.pages.next = 0 ∧ t.extra = q.desk.extra :=
  Author.delivered _ _ _ _ _ _ (Author.acts_on_offer _ _ _ _ _)

theorem error_cost (q : Window w) (i : Nat) (d e r : H) (wide : 2 ≤ count w) :
    size (Author.deliver (Author.testing (wire r)) q i d e).ear = 2 ↔
      wire r ≠ phase q ∧ exposes q i d e := by
  rw [(action ..).1,← error_iff _ _ _ _ _ wide]
  split <;> simp_all

end Organizing.Ports.Drafts.Feedback.Arrival
