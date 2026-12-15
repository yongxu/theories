import CanChangeOnesMind

/-! The local signal chooses one real speaker, including after a withdrawal. Each attempt then changes the same signals again. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

variable {μ : Field M} {t : State M} {n : Fin 8} {k z : M}

def active (t : State M) (μ : Field M) (x : M) := x ∈ t ∧ live (μ x)

theorem chosen (h : stays n t μ) :
    ∃! x, active t μ x := by
  refine ⟨key n,⟨h.1.2.2,(solo h).1⟩,fun x hx => ?_⟩
  by_contra ne
  exact Bool.false_ne_true (((solo h).2 x hx.1 ne).symm.trans hx.2)

theorem actualName (h : stays n t μ) (who : active t μ k) : k = key n := by
  by_contra ne
  exact Bool.false_ne_true (((solo h).2 k who.1 ne).symm.trans who.2)

theorem oneHalf (h : stays n t μ) (hz : z ∈ options goal) :
    stays n t (exchange μ (key n) z) := by
  have act := (goodKey n).2 _ ((by decide : options goal ⊆ costlyGoals) hz)
  have no := notOneOf h.1
  have safe := turnsOutward (paired.origins.closes _ hz) no.1 act
  have eq (x : M) (old : x ∈ stock) : exchange μ (key n) z x = μ x :=
    untouched _ _ (fun e => no.1 (e ▸ old)) (fun e => apartGoals hz (e ▸ old))
      (fun e => safe (e ▸ old))
  refine ⟨h.1,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x m
    rw [eq _ m]
    exact h.2.1.1 x m
  · intro i
    rw [eq _ (oldPair i).1.1,eq _ (oldPair i).1.2.1]
    exact h.2.1.2.1 i
  · intro x m
    have diff : x ≠ key n := fun e => no.2 (e ▸ m)
    rw [exchange,if_neg diff]
    split
    · exact h.2.1.2.2 z hz
    split
    · rfl
    exact h.2.1.2.2 x m
  · rw [sendSide,h.2.2.1]
    rfl
  have old : (startPair n).2 ∈ stock := (by decide : ∀ j, (startPair j).2 ∈ stock) n
  rw [eq _ old]
  exact h.2.2.2

theorem stays.answer (h : stays n t μ) (who : active t μ k) (i : Bool) :
    (firstRead t (talk i k) = true ↔ goal i ∈ t) ∧
    endsAt t t (insert (goal i) t) 2 (talk i k) ∧
    stays n (finish t 2 (talk i k)) (written t μ (path t 2 (talk i k))) := by
  have e := actualName h who
  subst k
  obtain ⟨answer,called,done⟩ := receives h.1 i
  refine ⟨answer,done,?_⟩
  rw [finish,called]
  by_cases m : goal i ∈ t
  · have on : enabled t (key n) (goal i) := ⟨h.1.2.2,m,(goodKey n).2 _
      ((by decide : options goal ⊆ costlyGoals) (member _ i))⟩
    rw [if_pos m,run,run,run,Composite.undo,written,written,written,tick,tick,
      if_pos (Composite.stay on),if_pos on]
    exact oneHalf (oneHalf h (member _ _)) (member _ _)
  have no : ¬enabled t (key n) (goal i) := fun e => m e.2.1
  rw [if_neg m,run,written,tick,if_neg no,show step t (key n) (goal i) = t from if_neg no]
  exact h.change i

end JointDecision.Attempts.Futures.Handoff.Shared
