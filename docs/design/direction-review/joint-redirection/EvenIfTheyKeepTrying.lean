import WhoCallsWhom

/-! The ability to try at arbitrary times still does not give the sender a history of its attempts. When the two products have different memory conventions, all three records can be identical every time the stock is back. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

/-- In the first case asking D toggles U; in the second it always
keeps U but resets U's memory. When present, both cases keep D with
its own memory on a call to U. -/
def eraseU : Effects := ⟨false,true,true,false⟩
def renewU : Effects := ⟨true,true,true,false⟩

/-- The left side and D always agree. A different record at U
can survive only for as long as the first world has no U at all. -/
inductive Linked : Trio → Trio → Prop where
  | same (x y z : Tag) : Linked ⟨x,some y,some z⟩ ⟨x,some y,some z⟩
  | missing (n : Fin 4) (y z : Tag) :
      Linked ⟨⟨true,n⟩,some y,none⟩ ⟨⟨true,n⟩,some y,some z⟩

theorem togetherAgain {l r : Trio} (h : Linked l r) (here : l.far.isSome) : l = r := by
  cases h with
  | same => rfl
  | missing => contradiction

theorem comparison {l r : Trio} (h : Linked l r) (s : Slot) :
    Linked (act eraseU l (pick true s l)) (act renewU r (pick true s r)) := by
  have priority (t : Trio) :
      pick true s t = if s.first t then .first else if s.other t then .other else .idle := by
    simp [pick]
  rw [priority,priority]
  cases h with
  | same x y z =>
    split
    · exact .missing _ _ _
    split
    · exact .same _ _ _
    exact .same _ _ _
  | missing n y z =>
    change Linked (act _ _ (if s.offerD ⟨true,n⟩ || (some y).any s.byD then .first
        else if _ then .other else .idle))
      (act _ _ (if s.offerD ⟨true,n⟩ || (some y).any s.byD then .first
        else if _ then .other else .idle))
    split
    · exact .same _ _ _
    split <;> split <;> exact .missing _ _ _

/-- Give the first pair priority in case of simultaneous offers.
A guarantee for all orders must also hold on this order. -/
def withFirst (program : List Slot) := program.map (fun r => (true,r))

theorem locallySame {l r : Trio} (h : Linked l r) (program : List Slot) :
    Linked (finalView eraseU l (withFirst program))
      (finalView renewU r (withFirst program)) := by
  induction program generalizing l r with
  | nil => exact h
  | cons s rest ih => exact ih (comparison h s)

theorem atReturn (program : List Slot)
    (here : (finalView eraseU start (withFirst program)).far.isSome) :
    finalView eraseU start (withFirst program) = finalView renewU start (withFirst program) :=
  togetherAgain (locallySame (.same ..) program) here

/-- Any decoder of the complete final view fails on one law. -/
theorem cannotRead (program : List Slot) (judge : Trio → Bool) :
    ¬∀ A : Effects, (finalView A start (withFirst program)).far.isSome ∧
      judge (finalView A start (withFirst program)) = A.first := by
  intro all
  have no := (all eraseU).2
  rw [atReturn program (all eraseU).1] at no
  exact Bool.noConfusion (no.symm.trans (all renewU).2)

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
