import HowAnotherReturns

/-! Recovery of a candidate consumes the relation that would have
protected it. The new link now has the opposite parent and child. -/
namespace Composite.Ties.Return.Trial
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H] (w : Trial H)

def flipped (p : Finset H) (q : H) :=
  born (w.firstOutcome p q) (w.bounce (w.strike q))

variable {w} (h : Valid w) {p : Finset H} {q : H} (a : w.viable q)
  (b : q ∈ p) (i : Bool)
include h a b

theorem Valid.around_x (n : w.strike q ≠ w.x) :
    go (full i) (w.left p) (w.retell q).reply =
      (w.firstOutcome p q,if w.strike q ∈ w.qs then {w.bounce (w.strike q)} else ∅) := by
  have z : options (act (w.left p) (w.retell q).reply) = ∅ := by
    simp [options,show (act (w.left p) (w.retell q).reply).calls = ∅ from (h.after_first n p).1]
  have t : departing i (w.left p) (w.retell q).reply =
      if w.strike q ∈ w.qs then {w.bounce (w.strike q)} else ∅ := by
    ext f
    rw [h.only_at_candidate a b i n]
    split <;> simp_all only [mem_singleton,notMem_empty,false_and,true_and]
  simp [go,full,wake,no_signal (s := w.left p) _ rfl,t,z,firstOutcome]

theorem Valid.another_turn (k : w.strike q ∈ w.qs) :
    go (full i) (w.firstOutcome p q) (w.bounce (w.strike q)) = (w.flipped p q,∅) ∧
    (w.flipped p q).here = (w.left p).here ∧
    (w.x,w.strike q) ∉ (w.flipped p q).parents ∧
    w.bounce (w.strike q) ∈ (w.flipped p q).parents := by
  obtain ⟨c,g,n⟩ := h.reversed a b k
  have y := (h.twin k).1
  have r : child (w.bounce (w.strike q)) ∉ (w.firstOutcome p q).here := by rw [y]; exact n
  obtain ⟨x,t⟩ := h.after_first (h.lies_apart k).1 p
  have m : enabled (w.left p).here (w.retell q).reply.1 (w.retell q).reply.2 :=
    h.can_enter a b
  have z : w.x*w.strike q ≠ w.strike q := fun e => (h.off k).2.2.2.2 (e.symm ▸ k)
  have v : child (w.retell q).reply = w.strike q := rfl
  refine ⟨?_,?_,?_,mem_insert_self ..⟩
  · rw [go,new_birth _ _ _ r,act,if_pos g,if_neg r]
    simp [flipped,options,born,x,t]
  · rw [flipped,firstOutcome,act,if_pos m,if_pos c]
    change insert _ ((w.left p).here.erase (child (w.retell q).reply)) = _
    rw [y,v,insert_erase (h.candidate_left p k).1]
  · rw [flipped,firstOutcome,act,if_pos m,if_pos c]
    intro t
    rcases mem_insert.mp t with u|u
    · exact z (congrArg Prod.snd u.symm)
    · exact (mem_filter.mp u).2.1 (.inr rfl)

theorem Valid.peers_only (k : w.strike q ∈ w.qs) :
    Forced (full i) (go (full i) (w.left p) (w.retell q).reply)
      [w.bounce (w.strike q)] (w.flipped p q,∅) := by
  refine Forced.build (f := w.bounce (w.strike q)) ?_ ?_
  · have v := h.around_x a b i (h.lies_apart k).1
    rw [if_pos k] at v
    exact congrArg Prod.snd v
  · change Forced _ (go _ (w.firstOutcome p q) _) _ _
    rw [(h.another_turn a b i k).1]; exact .quiet rfl

theorem Valid.gain_or_loss (n : w.strike q ≠ w.x) (k : w.strike q ∉ w.qs) :
    Forced (full i) (go (full i) (w.left p) (w.retell q).reply)
      [] (w.firstOutcome p q,∅) ∧
    (w.firstOutcome p q).here = flip (w.strike q) (w.left p).here ∧
    (w.firstOutcome p q).here ≠ (w.left p).here := by
  have m : enabled (w.left p).here (w.retell q).reply.1 (w.retell q).reply.2 :=
    h.can_enter a b
  rw [h.around_x a b i n,if_neg k,firstOutcome,matter]
  exact ⟨.quiet rfl,by rw [step,if_pos m]; rfl,((forced m).mp rfl).1⟩

end Composite.Ties.Return.Trial
