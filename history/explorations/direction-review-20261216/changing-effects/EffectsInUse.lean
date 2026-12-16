import ChangingEffects
import Admission

namespace EffectsInUse
open TwoReadings ChangingEffects

section Ballots
open Admission JointPracticeContinuation
local notation "E" => asRecord play succeeds (some initial)

/-- Apply the abstract bound to the earlier admission. On this orbit
the second application fails and the third cannot restart (i=2,k=0).
Only comparisons between consecutive powers remain as candidates. -/
theorem atAdmission :
    ∃ r < 2, lost play succeeds (some initial) earlier
      (before earlier r []) (before earlier (r+1) []) := by
  have gain : ¬ E (earlier ++ train 1 [0]) (earlier ++ train 1 [0,2]) := by
    intro h
    have e := h ([], ())
    change (false = true ↔ true = true) at e
    exact Bool.false_ne_true (e.mpr rfl)
  have hit : E (before earlier 2 []) (before earlier (2+(0+1)) []) := by
    change Dao.Core.Continuation.Same play succeeds none none
    exact fun _ => Iff.rfl
  rcases exchange sameHere.2.2.1 gain hit with h | ⟨r,lt,_⟩
  · exact h
  · exact False.elim (Nat.not_lt_zero r lt)

/-- A more meaningful pair than the abstract bound promises. The same
successful practice precedes all three ballots. After 2 joins, 0 alone
and nobody both fail, while 0 with 2 succeeds. -/
theorem ballotShift :
    E (train 1 [0]) (train 1 [0,2]) ∧
    ¬ E (earlier ++ train 1 [0]) (earlier ++ train 1 [0,2]) ∧
    lost play succeeds (some initial) earlier (train 1 []) (train 1 [0]) := by
  refine ⟨sameHere.2.2.1, ?_, ?_, ?_⟩
  · intro h
    exact Bool.false_ne_true ((h ([], ())).mpr rfl)
  · intro h
    exact Bool.false_ne_true ((h ([], ())).mpr rfl)
  · change Dao.Core.Continuation.Same play succeeds none none
    exact fun _ => Iff.rfl
end Ballots

section InfiniteOrbit

/-- An initially empty binary register ignores leading zeroes.
It stores subsequent bits in reverse order. Equality tests read the register. -/
def put (s : List Bool) (b : Bool) :=
  if s.isEmpty && !b then [] else b :: s
def reads (q s : List Bool) : Prop := s = q

private theorem store (w s : List Bool) (h : s ≠ []) :
    w.foldl put s = w.reverse ++ s := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih =>
    have step : put s b = b :: s := by
      cases s with
      | nil => contradiction
      | cons => rfl
    rw [List.foldl_cons, step, ih _ (List.cons_ne_nil _ _), List.reverse_cons,
        List.append_assoc, List.singleton_append]

/-- After a 1, all later words are separated, including the newly
distinguishable empty word and the single zero. Thus nothing is lost. -/
theorem pureGain :
    asRecord put reads [] [] [false] ∧
    ¬ asRecord put reads [] [true] [true,false] ∧
    (∀ u v, asRecord put reads [] (true :: u) (true :: v) → u = v) ∧
    ¬ ∃ a b, lost put reads [] [true] a b := by
  have inj : ∀ u v, asRecord put reads [] (true :: u) (true :: v) → u = v := by
    intro u v same
    have e := (same ([], u.foldl put [true])).mp rfl
    change v.foldl put [true] = u.foldl put [true] at e
    rw [store v _ (by decide), store u _ (by decide)] at e
    exact List.reverse_inj.mp (List.append_cancel_right e.symm)
  refine ⟨fun _ => Iff.rfl, ?_, inj, ?_⟩
  · exact fun e => List.cons_ne_nil false [] (inj [] [false] e).symm
  · rintro ⟨a,b,d,e⟩
    obtain rfl := inj a b e
    exact d fun _ => Iff.rfl
end InfiniteOrbit

#print axioms atAdmission
#print axioms ballotShift
#print axioms pureGain
end EffectsInUse
