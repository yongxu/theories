import FailureCover
import GoalOrder

/-!
# When can disjunctions of experiments be abolished?

All uses here concern well-founded open-input diagrams. Success sets
are upward closed under substitution. The question is when every
nonempty upward set is the success set of one diagram.
-/
set_option autoImplicit false
namespace CommonUse

open FailureCover EvidenceClosure CommonTest ChoiceTests FiniteEvidence
open Intrinsic.Formation ContinuationChoice GoalOrder
universe u v
variable {S : Type u} {P : S → Type u} {V : Type u} {H : Type v}
  {R : Law P V} {X : H → V → Prop}

def Principal (R : Law P V) (X : H → V → Prop) :=
  ∀ U : H → Prop, (∃ a, U a) → ∀ y, Covers (fails (usable R X)) U y →
    ∃ a, U a ∧ TransferOn R X a y

theorem compact (h : Principal R X) : FiniteCovers (fails (usable R X)) := by
  intro U y cov
  by_cases m : ∃ a, U a
  · obtain ⟨a,p,s⟩ := h U m y cov
    exact ⟨[a],fun b bmem => (List.mem_singleton.mp bmem).symm ▸ p,
      fun D no => ⟨a,.head _,fun ok => no (s _ _ D.wf ok)⟩⟩
  · refine ⟨[],(fun _ e => nomatch e),fun t miss => ?_⟩
    obtain ⟨a,m',_⟩ := cov _ miss
    exact (m ⟨a,m'⟩).elim

theorem principal (one : ∀ K, Accounts (usable R X) K → Raw (usable R X) K) :
    Principal R X := by
  rintro U ⟨x,m⟩ y cov
  apply Classical.byContradiction
  intro none
  let g := fun D => ¬ usable R X y D
  have pos (a : H) (u : U a) : Hits (usable R X) a g := by
    apply Classical.byContradiction
    intro absent
    exact none ⟨a,u,fun N d w p => Classical.byContradiction fun n =>
      absent ⟨⟨N,d,w⟩,p,n⟩⟩
  have neg : ¬ Hits (usable R X) y g := fun ⟨_,p,q⟩ => q p
  obtain ⟨t,e⟩ := unionIff.mp one g ⟨x,pos x m⟩ ⟨y,neg⟩
  exact neg ((e _).mp ((meaning _ _).mp cov t (fun a u => (e _).mpr (pos a u))))

theorem realizes (top : Greatest R X) (h : Principal R X) {p : H → Prop}
    (some : ∃ x, p x) (up : Up (TransferOn R X) p) :
    ∃ D, ∀ a, usable R X a D ↔ p a := by
  let all := fun D => ∀ a, p a → usable R X a D
  refine ⟨meet R all,fun a => ?_⟩
  rw [identified top]
  constructor
  · intro every
    obtain ⟨x,m,s⟩ := h p some a ((meaning _ _).mpr every)
    exact up _ _ s m
  · exact fun m _ g => g a m

theorem exact (top : Greatest R X) :
    (∀ K, Accounts (usable R X) K → Raw (usable R X) K) ↔ Principal R X := by
  refine ⟨principal,fun h => unionIff.mpr ?_⟩
  rintro g some _
  refine realizes top h some ?_
  rintro a b sub ⟨D,p,m⟩
  exact ⟨D,sub _ _ D.wf p,m⟩

#print axioms compact
#print axioms principal
#print axioms realizes
#print axioms exact

end CommonUse
