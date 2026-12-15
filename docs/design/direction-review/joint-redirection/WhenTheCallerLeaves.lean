import WhenTheQuestionReturns

/-! Withdraw the helper by the same contact that created it. No other site is then qualified to answer. The material and local records are retained for the next formation. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

variable {μ : Field M} {t : State M} {n : Fin 8} {x y z : M}

def free (t : State M) (μ : Field M) :=
  between stock (options goal) t ∧ quiet μ

theorem facts (n : Fin 8) :
    enabled stock (startPair n).1 (startPair n).2 ∧
    (∀ i : Bool, (pairOf i).1 ≠ (startPair n).1 ∧ (pairOf i).1 ≠ (startPair n).2) ∧
    (∀ i : Bool, (pairOf i).2 ≠ resultOf (lCall n) ∧
                 (pairOf i).2 ≠ resultOf (rCall n)) := by
  revert n
  decide

theorem noAnswer (h : free t μ) : ¬∃ x, active t μ x := by
  rintro ⟨x,hx,hq⟩
  rcases mem_union.mp (h.1.2 hx) with old|z
  · simp [live,h.2.1 _ old] at hq
  simp [live,h.2.2.2 _ z] at hq

theorem unmade (h : stays n t μ) :
    run t [startPair n] = t.erase (key n) ∧
    free (run t [startPair n]) (written t μ [startPair n]) := by
  have on := enabledMore (oldWithin h.1) (facts n).1
  have eq : run t [startPair n] = t.erase (key n) := by
    rw [run,run,step,if_pos on,← show key n = (startPair n).1*(startPair n).2 from rfl,Composite.flip,if_pos h.1.2.2]
  refine ⟨eq,?_⟩
  rw [eq,executed _ on]
  refine ⟨h.1.2.1,?_,?_,?_⟩
  · intro x old
    have ne : x ≠ (startPair n).1*(startPair n).2 := fun e =>
      (notOneOf h.1).1 ((show x = key n from e) ▸ old)
    rw [exchange,if_neg ne]
    split
    · exact h.2.1.1 _ (facts n).1.1
    split
    · rw [shut _ h.2.2.2,h.2.2.2]
      decide
    exact h.2.1.1 x old
  · intro i
    have dif := (facts n).2.1 i
    have outsider : (pairOf i).1 ≠ (startPair n).1*(startPair n).2 :=
      fun e => (notOneOf h.1).1 ((show (pairOf i).1 = key n from e) ▸ (oldPair i).1.1)
    rw [untouched _ _ dif.1 dif.2 outsider]
    rcases h.2.1.2.1 i with no|no
    · exact .inl no
    right
    have ne : (pairOf i).2 ≠ (startPair n).1*(startPair n).2 :=
      fun e => (notOneOf h.1).1 ((show (pairOf i).2 = key n from e) ▸ (oldPair i).1.2.1)
    rw [exchange,if_neg ne]
    split
    next e =>
      rw [send]
      exact e ▸ no
    split
    · rw [shut _ h.2.2.2]
      exact h.2.2.2
    exact no
  intro z hz
  have off := apartGoals hz
  rw [untouched (x := (startPair n).1) (y := (startPair n).2) μ z (fun e => off (e.symm ▸ (facts n).1.1))
    (fun e => off (e.symm ▸ (facts n).1.2.1))
    (fun e => (notOneOf h.1).2 ((show z = key n from e) ▸ hz))]
  exact h.2.1.2.2 z hz

end JointDecision.Attempts.Futures.Handoff.Shared
