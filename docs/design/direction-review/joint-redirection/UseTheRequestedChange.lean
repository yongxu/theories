import BringBackTheFormerPartner

/-! If only the common stock must be kept, an opportunity to make the target can reveal which stock one has. It swaps the two target branches on its own side. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.TwoWorlds
open Several Roles
variable {a b c d : G} {r u v : Plan G} {T : State G → Prop}

def protectBase (s : State G) (z : G) (n : ℕ) (p : Plan G) :=
  endsAt s s (insert z s) n p ∧ endsAt s (insert z s) (insert z s) n p

theorem keepBase (ok : exactBoth s z n p) : protectBase s z n p :=
  ⟨ok.1,relax (subset_insert ..) ok.2⟩

theorem useMaker (out : z ∉ s) (left : makes s z a b) (notRight : ¬makes t z a b)
    (l : protectBase s z n p) (h : protectBase t z n q) :
    protectBase s z (n+1) (.ask a b p q) ∧ protectBase t z (n+1) (.ask a b p q) := by
  obtain ⟨on,prod⟩ := left
  have high := enabledMore (subset_insert z s) on
  obtain ⟨there,back⟩ := exchanges out on prod
  have off : ¬enabled t a b := fun e => notRight ⟨e,prod⟩
  have miss : ¬enabled (insert z t) a b := fun e => productApart off e prod
  refine ⟨⟨prefixEnd (Subset.refl _) ?_,prefixEnd (subset_insert ..) ?_⟩,
    takingAnother off h.1,prefixEnd (subset_insert ..) ?_⟩
  · rw [if_pos on,there];exact l.2
  · rw [if_pos high,back];exact l.1
  rw [if_neg miss,show step (insert z t) a b = insert z t from if_neg miss]
  exact h.2

/-- When there are two different sets of producers, a difference in
either direction suffices. -/
theorem oneMore (out : z ∉ s) (out' : z ∉ t) (diff : makers s z ≠ makers t z)
    (l : exactBoth s z n p) (h : exactBoth t z n q) :
    ∃ r, protectBase s z (n+1) r ∧ protectBase t z (n+1) r := by
  by_cases left : makers s z ⊆ makers t z
  · have no : ¬makers t z ⊆ makers s z := fun sub => diff (Subset.antisymm left sub)
    obtain ⟨⟨i,j⟩,yes,bad⟩ := not_subset.mp no
    exact ⟨_,(useMaker out' (creates.mp yes) (fun m => bad (creates.mpr m))
      (keepBase h) (keepBase l)).symm⟩
  obtain ⟨⟨i,j⟩,yes,bad⟩ := not_subset.mp left
  exact ⟨_,useMaker out (creates.mp yes) (fun m => bad (creates.mpr m))
    (keepBase l) (keepBase h)⟩

end Handoff.TwoWorlds


namespace Handoff.Shared.Absence
open Handoff.TwoWorlds Handoff.Four
set_option maxRecDepth 4096

theorem canInterruptOnlyV :
    protectBase whenC v 3 (.ask a h askC askA) ∧
    protectBase whenA v 3 (.ask a h askC askA) :=
  useMaker (notMem_erase _ _) (by unfold makes;decide) (by unfold makes;decide)
    (keepBase eachInTwo.1) (keepBase eachInTwo.2)

end Handoff.Shared.Absence

end JointDecision.Attempts.Futures
