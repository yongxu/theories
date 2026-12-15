import HowTheTwoAppear

/-! An exact description of all histories of the proposed revision
in this state. The two actual orders have identical effects on the
live triples as well as on the inventory. -/
namespace Composite.Ties.Return.Interval
open Finset Generative
variable {H : Type*} [Group H] [DecidableEq H]
  {b t : Net H} {i : Bool} {f : Call H}

theorem first_proposal (l : Script H) :
    Trace (growOn i) b (f::l) t ↔
      f ∈ proposals i b ∧ Trace (growOn i) (change b f) l t := by
  rw [trace_cons_iff]
  exact ⟨fun ⟨_,⟨x,rfl⟩,w⟩ => ⟨x,w⟩,fun ⟨x,w⟩ => ⟨_,⟨x,rfl⟩,w⟩⟩

theorem no_new_pair (h : proposals i b = ∅) (l : Script H) :
    Trace (growOn i) b l t ↔ l = [] ∧ t = b := by
  cases l with
  | nil => simp [trace_nil_iff,eq_comm]
  | cons e l => simp [first_proposal,h]

theorem last_pair (h : proposals i b = {f})
    (d : proposals i (change b f) = ∅) (l : Script H) :
    Trace (growOn i) b l t ↔
      (l = [] ∧ t = b) ∨ (l = [f] ∧ t = change b f) := by
  cases l with
  | nil => simp [trace_nil_iff,eq_comm]
  | cons e l =>
    rw [first_proposal,h,mem_singleton]
    by_cases z : e = f
    · subst e; simp [no_new_pair d]
    · simp [z]

end Composite.Ties.Return.Interval

namespace Composite.Ties.Return.Gap
open Finset Generative Composite.Possibility.Four Interval

theorem either_order (l : Script G) (t : Net G) :
    Trace (growOn true) (net met) l t ↔
      (l = [] ∧ t = net met) ∨
      (l = [attach] ∧ t = net withP) ∨
      (l = [makeQ] ∧ t = net middle) ∨
      ((l = [attach,makeQ] ∨ l = [makeQ,attach]) ∧ t = net watching) := by
  obtain ⟨u,v,w,z⟩ := making_both
  have d : proposals true (change (net withP) makeQ) = ∅ := v.symm ▸ with_both.1
  have h : proposals true (change (net middle) attach) = ∅ := z.symm ▸ with_both.1
  have y : attach ≠ makeQ := by decide
  cases l with
  | nil =>
    rw [trace_nil_iff]
    constructor
    · exact fun x => .inl ⟨rfl,x.symm⟩
    · rintro (⟨_,rfl⟩|⟨y,_⟩|⟨y,_⟩|⟨y|y,_⟩) <;> first | rfl | cases y
  | cons e l =>
    rw [first_proposal,starts_at_T,mem_insert,mem_singleton]
    by_cases a : e = attach
    · subst e; simp [u,last_pair after_P.2 d,v,y]
    by_cases b : e = makeQ
    · subst e; simp [w,last_pair after_Q.2 h,z,a]
    · simp [a,b]

theorem finishes_together (l : Script G) (t : Net G) :
    Trace (growOn true) (net met) l t ∧ proposals true t = ∅ ↔
    (l = [attach,makeQ] ∨ l = [makeQ,attach]) ∧ t = net watching := by
  rw [either_order]
  constructor
  · rintro ⟨m,d⟩
    rcases m with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|v
    · rw [starts_at_T] at d;simp at d
    · rw [after_P.2] at d;simp at d
    · rw [after_Q.2] at d;simp at d
    · exact v
  · rintro ⟨c,rfl⟩;exact ⟨.inr (.inr (.inr ⟨c,rfl⟩)),with_both.1⟩

end Composite.Ties.Return.Gap
