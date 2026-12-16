import TwoTruePossibilities
import EveryResponse

/-! Three actual beginnings among the same participants. Two return
the entire inventory. One makes a further product without losing x.
All three start from one history with no pending response. -/
namespace Composite.Ties.Return.Six
open Equiv Finset Trial Generative
def R : G := A * swap 3 4 * swap 4 5
def allThree : State G := {K,Q,R}
def world (d : Bool) := {model false d with qs := allThree}

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem valid (d : Bool) : (world d).Valid := by
  cases d <;> constructor <;> decide

theorem ks : K ∈ allThree ∧ Q ∈ allThree ∧ R ∈ allThree := by decide

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem all_viable (d : Bool) : ∀ q ∈ allThree, (world d).viable q := by
  unfold viable
  cases d <;> decide

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
theorem new_one (d : Bool) :
    V*R*R ∉ ((world d).left allThree).here ∧
    K*(X*K) ∉ ((world d).left allThree).here ∧
    V*R*R ≠ X := by
  cases d <;> decide

theorem double : V*K*K = X ∧ V*Q*Q = X := by decide

theorem classifiable (d : Bool) : (world d).freshOrX allThree := by
  intro q h
  simp only [allThree,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl
  · exact .inl double.1
  · exact .inl double.2
  · exact .inr (new_one d).1

theorem real_prefix (d : Bool) (r : Rule) :
    let w := world d
    let word := w.order [K,Q,R] [K,Q,R]
    Planted (Ties.start w.initial) word (w.many allThree) ∧
    EmptyDuring r (Ties.start w.initial) word := by
  have n : [K,Q,R].Nodup := by decide
  have t : [K,Q,R].toFinset = allThree := by simp [allThree]
  have k := (valid d).many_contacts n t n t (all_viable d)
  exact ⟨k,k.1.quiet_all rfl rfl r⟩

theorem no_single_answer (d i : Bool) :
    let w := world d
    let p := allThree
    w.finishes p i (w.retell K).round (w.remade p K,∅) ∧
    w.finishes p i (w.retell Q).round (w.remade p Q,∅) ∧
    w.finishes p i [(w.retell R).reply] (born (w.left p) (w.retell R).reply,∅) ∧
    (w.remade p K).here = (w.remade p Q).here ∧
    (w.remade p K).here ≠ (born (w.left p) (w.retell R).reply).here ∧
    (∀ l t, w.finishes p i l t → X ∈ t.1.here) := by
  have h := valid d
  have v := all_viable d
  have u := h.begins_another v ks.2.2 i (new_one d).1
  refine ⟨⟨h.also_returns v ks.1 i double.1,rfl⟩,⟨h.also_returns v ks.2.1 i double.2,rfl⟩,
    ⟨?_,rfl⟩,rfl,Ne.symm u.2.1,?_⟩
  · rw [h.at_once v]
    exact .cons (h.has_step v ks.2.2 i) (by rw [u.1]; exact .nil _)
  · intro l t a
    rcases (h.every_end v (classifiable d) i _ _).mp a with ⟨e,_⟩|⟨q,b,_,rfl⟩
    · exact (notMem_empty K (e ▸ ks.1)).elim
    · exact (h.return_test v (classifiable d) b).2.2.2

theorem later_difference (d i : Bool) :
    let w := world d
    let t := fun r => go (full i) (w.touched allThree K r) (w.retell K).answer
    (t K).1.here = (t Q).1.here ∧
    Enabled (process (full i)) (t K) (X,K) ∧
    ¬ Enabled (process (full i)) (t Q) (X,K) ∧
    enabled (t Q).1.here X K := by
  have a (r : G) := (valid d).test_changes_action (r := r) (all_viable d) ks.1 double.1 (new_one d).2.1
  have b := (a Q ks.2.1 i).2.2
  exact ⟨b.1.symm,(a K ks.1 i).2.2.2.2.mpr rfl,fun z => tie.1 (b.2.2.mp z),b.2.1⟩

end Composite.Ties.Return.Six
