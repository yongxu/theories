import AskingAboutThePartner
import WhoComesFirst

/-! One extra attempt to let K return. Making it leave again takes an additional attempt if the final stock must be exact. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures.Handoff.Shared
open Composite Finset Several Four Four.Local Roles
set_option maxRecDepth 4096

namespace Absence

open TwoWorlds

def askC := probeThenMake f v a h
def askA := probeThenMake v f c f
def consultFirstSite := consult a d askC askA
def keepK : Plan M := .ask a d (probeThenMake (key 3) v a h) askA

theorem shortage :
    ¬∃ p, fulfills whenC whenC v 2 p ∧ fulfills whenC (insert v whenC) v 2 p ∧
        fulfills whenA whenA v 2 p ∧ fulfills whenA (insert v whenA) v 2 p := by
  rintro ⟨p,l,r,l',r'⟩
  exact (needsAnotherPair (notMem_erase _ _) (notMem_erase _ _) l r l' r') disjointMakers

theorem fourthSuffices :
    exactBoth whenC v 4 consultFirstSite ∧ exactBoth whenA v 4 consultFirstSite := by
  obtain ⟨⟨l,r⟩,l',r'⟩ := eachInTwo
  refine ⟨⟨consultFirst (by decide) ?_,consultFirst (by decide) ?_⟩,
          ⟨consultFirst (by decide) ?_,consultFirst (by decide) ?_⟩⟩
  · rw [if_pos (by decide : enabled whenC a d)]
    exact l
  · rw [if_pos (by decide : enabled (insert v whenC) a d)]
    exact r
  · rw [if_neg (by decide : ¬enabled whenA a d)]
    exact l'
  rw [if_neg (by decide : ¬enabled (insert v whenA) a d)]
  exact r'

theorem justOneExtra :
    endsAt whenC whenC (insert v (insert (key 3) whenC)) 3 keepK ∧
    endsAt (insert v whenC) (insert v whenC) (insert v (insert (key 3) whenC)) 3 keepK ∧
    exactBoth whenA v 3 keepK := by
  have priorHere : exactBoth (insert (key 3) whenC) v 2 (probeThenMake (key 3) v a h) :=
    meetsBoth (by decide) (by unfold commonTest;decide) (by decide) (by decide)
  refine ⟨prefixEnd (Subset.refl _) ?_,prefixEnd (Subset.refl _) ?_,
    takingAnother (by decide) eachInTwo.2.1,takingAnother (by decide) eachInTwo.2.2⟩
  · rw [if_pos (by decide : enabled whenC a d),
      show step whenC a d = insert (key 3) whenC by decide]
    exact relax (subset_insert ..) priorHere.1
  rw [if_pos (by decide : enabled (insert v whenC) a d),
      show step (insert v whenC) a d = insert v (insert (key 3) whenC) by decide]
  exact relax (insert_subset_insert v (subset_insert ..)) priorHere.2

end Absence

end JointDecision.Attempts.Futures.Handoff.Shared
