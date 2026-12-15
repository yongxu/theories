import OneMemberInCommon

/-! Remove the artificial pause before admitting one additional contact. A live, independent past can be crossed by the standing invitation even when the last step is not independent. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

variable {μ : Field G} {a b : G}

theorem oneAtTheEnd (on : enabled s x y) (sep : freeOf x y L) (all : Live s L)
    (ready : enabled (run s L) a b) (P : Place G → Prop) :
    ensures ⟨s,μ,{(x,y)},L ++ [(a,b)]⟩ P ↔
      ensures (lastTwo (run s L) (written s μ L) x y a b) P := by
  induction L generalizing s μ with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨i,j⟩ := p
    have dis : Disjoint (sites x y) (sites i j) := sep (i,j) (List.mem_cons_self ..)
    have rest : freeOf x y L := fun q h => sep q (List.mem_cons_of_mem _ h)
    have both := offered (μ := μ) on (((i,j)::L) ++ [(a,b)]) P
    dsimp only at both
    rw [both]
    constructor
    · intro okay
      have later := okay.2 _ _ _ rfl
      simp only [use,leaveOffer dis all.1] at later
      exact (ih (remains dis on) rest all.2 ready).mp later
    intro ok
    refine ⟨?_,?_⟩
    · simp only [use,consumed on]
      have viable := independent sep on all
      rw [scheduled (ofLive viable.1)]
      obtain ⟨state,mem⟩ := movePast on sep all μ
      rw [state,mem]
      have combine := (bothOrders viable.2 ready _).mp ok
      have execute := (initiated (μ := written s μ ((i,j)::L)) (a := a) (b := b)
        viable.2 P).mpr combine.1
      simp only [use,lastTwo,consumed viable.2] at execute
      exact execute
    · intro r t K eq
      cases eq
      simp only [use,leaveOffer dis all.1]
      exact (ih (remains dis on) rest all.2 ready).mpr ok

/-- Ordinary schedule, one miss on the right, then recovery of
the missing left operand. Nothing checks whether the invitation has
expired before attempting (c,d). -/
theorem untilTheLast {c d : G} (right : y ∈ s) (missing : x ∉ s)
    (makes : a*b = x) (contact : enabled s a b) (active : x*y ≠ y*x)
    (sep : freeOf x y L) (all : Live (step s a b) L)
    (ready : enabled (run (step s a b) L) c d)
    (P : Place G → Prop) :
    let past := (x,y)::(a,b)::L
    ensures ⟨s,μ,∅,past ++ [(c,d)]⟩ P ↔
      ensures (lastTwo (run s past) (written s μ past) x y c d) P := by
  have off : ¬enabled s x y := fun e => missing e.1
  have was : step s x y = s := if_neg off
  have freshPair : update s ∅ x y = {(x,y)} := by simp [update,off,right]
  have there : step s a b = insert x s := by rw [step,if_pos contact,makes,Composite.flip,if_neg missing]
  have on : enabled (step s a b) x y := by
    rw [there]
    exact ⟨mem_insert_self ..,mem_insert_of_mem right,active⟩
  have keep : update s {(x,y)} a b = {(x,y)} := by
    have ne : (a,b) ≠ (x,y) := fun eq => missing ((Prod.mk.inj eq).1 ▸ contact.1)
    have diff : y ≠ x := fun eq => missing (eq ▸ right)
    simp [update,contact,ne,makes,diff]
  dsimp only
  rw [List.cons_append,List.cons_append,sole rfl (by simp),use,run,written]
  simp only [was,freshPair,show tick s μ x y = μ from if_neg off]
  rw [sole rfl (by simp [off]),use,keep]
  exact oneAtTheEnd on sep all ready _

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
