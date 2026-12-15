import AtTheMomentOfTheCall

/-! A possible local response can be identified without already assigning anyone the role. A protected intermediate and a material to be restored need not be the same. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Roles

def eligible (P t : State G) (z : G) :=
  t.filter fun x => x*z ≠ z*x ∧ x*z ∉ P

def withCare (P t : State G) (z a b : G) (cmd : Option G) :=
  endsAt P t (insert z t) 2 (attempt z a b cmd)

variable {a b : G} {cmd : Option G}

/-- A missed probe on an absent target always leads to creation.
A hit on a present target must have a product outside the protected set. -/
theorem withCare_iff (sub : P ⊆ t) (on : enabled t a b) (prod : a*b = z) :
    withCare P t z a b cmd ↔ z ∉ t ∨ cmd.getD z ∈ eligible P t z := by
  let k := cmd.getD z
  change endsAt P t (insert z t) 2 (probeThenMake k z a b) ↔ z ∉ t ∨ k ∈ _
  by_cases here : z ∈ t
  · rw [or_iff_right (not_not.mpr here),insert_eq_of_mem here]
    constructor
    · intro win
      have done : z ∈ finish t 2 (probeThenMake k z a b) := win.2.symm ▸ here
      have hit : enabled t k z := by
        by_contra miss
        rw [finish,probeThenMake,path,if_neg miss,run,show step t k z = t from if_neg miss] at done
        change z ∈ step t a b at done
        rw [step,if_pos on,prod,target] at done
        exact done here
      refine mem_filter.mpr ⟨hit.1,hit.2.2,fun risk => ?_⟩
      have safe := keptAt win.1 (by decide : 1 ≤ 2) risk
      change k*z ∈ step t k z at safe
      rw [step,if_pos hit,target] at safe
      exact safe (sub risk)
    intro e
    obtain ⟨old,ne,ok⟩ := mem_filter.mp e
    have hit : enabled t k z := ⟨old,here,ne⟩
    rw [endsAt,finish,probeThenMake,path,if_pos hit,path,path,keptDuring,keptDuring,
      keptDuring,run,run,run,Composite.undo]
    exact ⟨⟨sub,fun _ h => (notChanged _ (fun eq => ok (eq ▸ h))).mpr (sub h),sub⟩,rfl⟩
  have off : ¬enabled t k z := fun h => here h.2.1
  have left : step t a b = insert z t := (exchanges here on prod).1
  refine ⟨fun _ => .inl here,fun _ => ?_⟩
  rw [endsAt,finish,probeThenMake,path,if_neg off,path,path,keptDuring,keptDuring,
    keptDuring,run,run,run,show step t k z = t from if_neg off,left]
  exact ⟨⟨sub,sub,sub.trans (subset_insert ..)⟩,rfl⟩

theorem noSilence (sub : P ⊆ t) (on : enabled t a b) (prod : a*b = z) (here : z ∈ t) :
    ¬withCare P t z a b none := by
  intro yes
  have good := ((withCare_iff sub on prod).mp yes).resolve_left (not_not.mpr here)
  exact (mem_filter.mp good).2.1 rfl

end Handoff.Roles

end JointDecision.Attempts.Futures
