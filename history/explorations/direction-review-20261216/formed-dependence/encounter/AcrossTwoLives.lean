import WhoParticipated
import ThreeActualBeginnings

/-! The constraints used in the new comparison hold in the same
six-point family. T is the very product that was new in the old case. -/
namespace Composite.Ties.Return.Six
open Finset Trial Generative
def T := V*R*R
def mixed (d : Bool) := {world d with qs := insert T allThree}

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem mixed_valid (d : Bool) : (mixed d).Valid := by
  cases d <;> constructor <;> decide

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem linked (d : Bool) : (mixed d).Pairing R := by
  cases d <;> constructor
  all_goals try unfold viable
  all_goals decide

theorem from_the_same_start (d recent : Bool) :
    let w := mixed d
    let word := w.before R recent [K,Q,R]
    let last := net (w.onDeck R recent)
    prepareNet (w.initial,∅) word last ∧
    enabled last.1 w.last.1 w.last.2 ∧
    (∀ l t, Trace nearProcess (react last w.last) l t ↔
      (l = [] ∧ t = react last w.last) ∨
      (l = [(V*R,R)] ∧ t = (net (w.apart R),w.gift R recent)) ∨
      (recent = true ∧ l = [(V*R,R),(X,X*T)] ∧ t = (net (w.restored R),∅))) ∧
    T ∉ (w.apart R).here ∧ T ∈ (w.restored R).here := by
  have h := mixed_valid d
  have k := linked d
  have a := h.local_preparation k recent (qs := [K,Q,R]) (by change (T::[K,Q,R]).Nodup;decide)
    (by change (T::[K,Q,R]).toFinset = insert T allThree; simp [allThree])
  exact ⟨a.1,(h.earlier_break k recent).1,h.local_exact k recent,(h.takes_or_stops k false).2.2⟩

theorem two_possible_contacts (d : Bool) :
    let w := mixed d
    let s := net (w.edge R true)
    react s (V*R,R) = (net (w.apart R),{(X,X*T)}) ∧
    react s (X,X*T) = (net (w.apart R),{(T*R,R)}) ∧
    (X,X*T) ≠ (T*R,R) :=
  ⟨(mixed_valid d).local_difference (linked d) true,
    (mixed_valid d).crossed (linked d),by decide⟩

end Composite.Ties.Return.Six
