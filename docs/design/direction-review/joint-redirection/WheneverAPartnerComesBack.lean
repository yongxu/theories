import TwoMeetingsApart

/-! An outstanding contact can happen anywhere in a separated suffix, without a global start signal, and has to happen before a maximal run can stop. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

variable {μ : Field G}

theorem consumed (on : enabled s x y) :
    update s {(x,y)} x y = ∅ := by simp [update,on]

/-- A ready offer may precede or follow each of the remaining
calls. The result includes the complete old memory, not only the stock. -/
theorem atAnyTime (on : enabled s x y) (sep : freeOf x y L) (all : Live s L)
    (P : Place G → Prop) :
    ensures ⟨s,μ,{(x,y)},L⟩ P ↔
    P ⟨run (step s x y) L,written (step s x y) (tick s μ x y) L,∅,[]⟩ := by
  have first {s : State G} {μ : Field G} {L : Script G} (on : enabled s x y)
      (sep : freeOf x y L) (all : Live s L) :
      ensures (use ⟨s,μ,{(x,y)},L⟩ x y L) P ↔
      P ⟨run (step s x y) L,written (step s x y) (tick s μ x y) L,∅,[]⟩ := by
    simp only [use,consumed on]
    exact noOthers (ofLive (independent sep on all).1) _
  induction L generalizing s μ with
  | nil =>
    have both := offered (μ := μ) on [] P
    dsimp only at both
    rw [both,first on sep all]
    simp
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    have d : Disjoint (sites x y) (sites a b) := sep (a,b) (List.mem_cons_self ..)
    have tail : freeOf x y L := fun i m => sep i (List.mem_cons_of_mem _ m)
    have both := offered (μ := μ) on ((a,b)::L) P
    dsimp only at both
    rw [both,first on sep all]
    refine ⟨And.left,fun e => ⟨e,?_⟩⟩
    rintro _ _ _ eq
    cases eq
    simp only [use,leaveOffer d all.1]
    apply (ih (remains d on) tail all.2).mpr
    obtain ⟨material,marks⟩ := commute μ d on all.1
    rw [run,written,material,marks] at e
    exact e

/-- The missed left side must actually return. The right witness
survives that transition. From then on, the agenda can be arbitrarily
long. The two attempts before the suffix are a miss and a restoration. -/
theorem onReturn {a b : G} (right : y ∈ s) (missing : x ∉ s)
    (makes : a*b = x) (contact : enabled s a b) (active : x*y ≠ y*x)
    (sep : freeOf x y L) (all : Live (step s a b) L)
    (P : Place G → Prop) :
    let t := step s a b
    let mark := tick s μ a b
    ensures ⟨s,μ,∅,(x,y)::(a,b)::L⟩ P ↔
    P ⟨run (step t x y) L,written (step t x y) (tick t mark x y) L,∅,[]⟩ := by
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
  rw [sole rfl (by simp),use,was,freshPair,show tick s μ x y = μ from if_neg off]
  rw [sole rfl (by simp [off]),use,keep]
  exact atAnyTime on sep all _

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
