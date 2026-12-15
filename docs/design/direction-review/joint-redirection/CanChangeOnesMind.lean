import SixPossibleOrders

/-! One actual change by either original pair. It may restore or withdraw the goal. Already established contacts and their ability to respond survive either way. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

variable {μ : Field M} {t : State M} {n : Fin 8} {x y k : M}

theorem apartGoals {x : M} (z : x ∈ options goal) : x ∉ stock :=
  fun h => disjoint_left.mp paired.origins.apart h z

theorem solo (hold : stays n t μ) :
    live (μ (key n)) = true ∧ ∀ x ∈ t, x ≠ key n → live (μ x) = false := by
  refine ⟨by rw [hold.2.2.1];rfl,fun x hx ne => ?_⟩
  rcases mem_union.mp (hold.1.2.1.2 (mem_erase.mpr ⟨ne,hx⟩)) with old|z
  · simp [live,hold.2.1.1 _ old]
  simp [live,hold.2.1.2.2 _ z]

theorem survives (hold : quiet μ) (i : Bool) :
    (exchange μ (pairOf i).1 (pairOf i).2 (pairOf i).2).level = 3 := by
  rw [getSide μ (oldPair i).1.2.2]
  rcases hold.2.1 i with off|off
  · rw [takeIn,off];rfl
  rw [shut _ off]
  exact off

theorem fromOtherPair (x : M) (old : x ∈ stock) (i : Bool)
    (left : x ≠ (pairOf i).1) (right : x ≠ (pairOf i).2) (μ : Field M) :
    exchange μ (pairOf i).1 (pairOf i).2 x = μ x :=
  untouched μ x left right (by rw [(oldPair i).2];exact noCommon old)

theorem quiet.change (h : quiet μ) (i : Bool) :
    quiet (exchange μ (pairOf i).1 (pairOf i).2) := by
  refine ⟨?_,?_,?_⟩
  · intro x m
    by_cases l : x = (pairOf i).1
    · rw [l,sendSide]
      exact h.1 _ (oldPair i).1.1
    by_cases r : x = (pairOf i).2
    · rw [r,survives h i]
      decide
    rw [fromOtherPair _ m i l r]
    exact h.1 _ m
  · intro j
    by_cases e : j = i
    · exact .inr (e.symm ▸ survives h i)
    have no : ∀ a b : Bool, a ≠ b →
        (pairOf a).1 ≠ (pairOf b).1 ∧ (pairOf a).1 ≠ (pairOf b).2 ∧
        (pairOf a).2 ≠ (pairOf b).1 ∧ (pairOf a).2 ≠ (pairOf b).2 := by decide
    obtain ⟨l,r,x,y⟩ := no _ _ e
    rw [fromOtherPair _ (oldPair j).1.1 i l r,fromOtherPair _ (oldPair j).1.2.1 i x y]
    exact h.2.1 j
  intro z hz
  have out := apartGoals hz
  have l : z ≠ (pairOf i).1 := fun e => out (e.symm ▸ (oldPair i).1.1)
  have r : z ≠ (pairOf i).2 := fun e => out (e.symm ▸ (oldPair i).1.2.1)
  rw [exchange,if_neg l,if_neg r]
  split
  · rfl
  exact h.2.2 _ hz

theorem fits.change (h : fits k t) (i : Bool) :
    fits k (step t (pairOf i).1 (pairOf i).2) := by
  have ne : k ≠ (pairOf i).1*(pairOf i).2 := by
    rw [(oldPair i).2]
    exact fun e => (notOneOf h).2 (e.symm ▸ member _ _)
  refine ⟨h.1,⟨?_,?_⟩,(notChanged t ne).mpr h.2.2⟩
  · intro x m
    obtain ⟨neq,here⟩ := mem_erase.mp (h.2.1.1 m)
    exact mem_erase.mpr ⟨neq,(notChanged t (by rw [(oldPair i).2];exact noCommon m)).mpr here⟩
  intro x m
  obtain ⟨neq,here⟩ := mem_erase.mp m
  by_cases e : x = (pairOf i).1*(pairOf i).2
  · rw [e,(oldPair i).2]
    exact mem_union_right _ (member _ _)
  exact h.2.1.2 (mem_erase.mpr ⟨neq,(notChanged _ e).mp here⟩)

theorem stays.change (h : stays n t μ) (i : Bool) :
    stays n (step t (pairOf i).1 (pairOf i).2) (tick t μ (pairOf i).1 (pairOf i).2) := by
  rw [tick,if_pos (enabledMore (oldWithin h.1) (oldPair i).1)]
  refine ⟨fits.change h.1 i,h.2.1.change i,?_,?_⟩
  · have outside := notOneOf h.1
    rw [untouched (x := (pairOf i).1) (y := (pairOf i).2) μ (key n)
      (fun e => outside.1 (e.symm ▸ (oldPair i).1.1))
      (fun e => outside.1 (e.symm ▸ (oldPair i).1.2.1))
      (by rw [(oldPair i).2];exact fun e => outside.2 (e.symm ▸ member _ _))]
    exact h.2.2.1
  have old : (startPair n).2 ∈ stock := (by decide : ∀ j, (startPair j).2 ∈ stock) n
  by_cases e : (startPair n).2 = (pairOf i).2
  · rw [e,survives h.2.1]
  have l : (startPair n).2 ≠ (pairOf i).1 :=
    (by decide : ∀ m j, (startPair m).2 ≠ (pairOf j).1) n i
  rw [fromOtherPair _ old i l e]
  exact h.2.2.2

end JointDecision.Attempts.Futures.Handoff.Shared
