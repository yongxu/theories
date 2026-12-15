import WheneverAPartnerComesBack

/-! The settlement is the same as if the old partners met at the end. There is no need to be told when that is. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

variable {μ : Field G}

theorem movePast (on : enabled s x y) (sep : freeOf x y L) (all : Live s L) (μ : Field G) :
    run (step s x y) L = step (run s L) x y ∧
    written (step s x y) (tick s μ x y) L = tick (run s L) (written s μ L) x y := by
  induction L generalizing s μ with
  | nil => exact ⟨rfl,rfl⟩
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    have d : Disjoint (sites x y) (sites a b) := sep (a,b) (List.mem_cons_self ..)
    have tail : freeOf x y L := fun i m => sep i (List.mem_cons_of_mem _ m)
    obtain ⟨stock,fields⟩ := commute μ d on all.1
    rw [run,run,written,written,stock,fields]
    exact ih (remains d on) tail all.2 _

theorem sameAsLast {a b : G} (right : y ∈ s) (missing : x ∉ s)
    (makes : a*b = x) (contact : enabled s a b) (active : x*y ≠ y*x)
    (sep : freeOf x y L) (all : Live (step s a b) L)
    (P : Place G → Prop) :
    ensures ⟨s,μ,∅,(x,y)::(a,b)::L⟩ P ↔
    P ⟨run s ((a,b)::(L ++ [(x,y)])),written s μ ((a,b)::(L ++ [(x,y)])),∅,[]⟩ := by
  have there : step s a b = insert x s := by rw [step,if_pos contact,makes,Composite.flip,if_neg missing]
  have on : enabled (step s a b) x y := by
    rw [there]
    exact ⟨mem_insert_self ..,mem_insert_of_mem right,active⟩
  obtain ⟨material,marks⟩ := movePast on sep all (tick s μ a b)
  have done := onReturn (μ := μ) right missing makes contact active sep all P
  dsimp only at done
  rw [done,material,marks,run,written,Composite.append,sequence]
  rfl

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
