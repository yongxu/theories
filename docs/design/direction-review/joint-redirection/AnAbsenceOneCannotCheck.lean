import WhenLearningChangesWhoMayAct

/-! A protected stock can conceal one absence indefinitely. With the old law, a place taking part in every attempt can distinguish it safely exactly when one of the two direct contacts is safe. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

variable {r : G}

/-- Even if only one of the two initial stocks is protected,
these conditions prevent a first different answer. -/
def sealedAt (P : State G) (r z : G) :=
  r*z ≠ z*r → r*z ∈ P ∧ z*r ∈ P

theorem oneStep (diff : r ≠ z) (closed : sealedAt P r z) (saved : z ∈ P)
    (here : P ⊆ s) (later : P ⊆ step s x y) (who : x = r ∨ y = r) :
    (enabled s x y ↔ enabled (s.erase z) x y) ∧
      step (s.erase z) x y = (step s x y).erase z := by
  have common : enabled s x y ↔ enabled (s.erase z) x y := by
    refine ⟨fun h => ?_, enabledMore (erase_subset ..)⟩
    have fresh := notTheProduct h later here
    refine ⟨mem_erase.mpr ⟨?_,h.1⟩,mem_erase.mpr ⟨?_,h.2.1⟩,h.2.2⟩
    · rintro rfl
      rcases who with rfl | rfl
      · exact diff rfl
      exact fresh (closed (Ne.symm h.2.2)).2
    rintro rfl
    rcases who with rfl | rfl
    · exact fresh (closed h.2.2).1
    exact diff rfl
  refine ⟨common,?_⟩
  by_cases on : enabled s x y
  · have out : x*y ≠ z := fun e => notTheProduct on later here (e.symm ▸ saved)
    rw [step,if_pos (common.mp on),step,if_pos on]
    ext w
    by_cases hit : w = x*y
    · subst w; simp [out]
    rw [other _ hit,mem_erase,mem_erase,other _ hit]
  simp only [step,← common,if_neg on]

theorem sameSearch (diff : r ≠ z) (closed : sealedAt P r z) (saved : z ∈ P)
    (keep : safeguards old P s (route old s n p))
    (join : involved r (route old s n p)) :
    route old s n p = route old (s.erase z) n p ∧
    reads old s n p = reads old (s.erase z) n p ∧
    leaves old (s.erase z) n p = (leaves old s n p).erase z := by
  induction n generalizing s p with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih =>
    cases p with
    | stop => exact ⟨rfl,rfl,rfl⟩
    | ask x y yes no =>
      rw [route] at join keep
      rw [alwaysOld] at join
      rw [safeguards,alwaysOld] at keep
      obtain ⟨same,stepEq⟩ := oneStep diff closed saved keep.1 (atStart keep.2)
        (join _ (List.mem_cons_self ..))
      have tail := ih keep.2 (fun a h => join a (List.mem_cons_of_mem _ h))
      simp only [route,alone,leaves,Concern.Arrangements.follow,alwaysOld,stepEq,← same]
      exact ⟨congrArg (List.cons _) tail.1,congrArg (List.cons _) tail.2.1,tail.2.2⟩

def canSee (s : State G) (r z : G) :=
  ∃ n p, safe old s n p ∧ safe old (s.erase z) n p ∧
    involved r (route old s n p) ∧ involved r (route old (s.erase z) n p) ∧
    reads old s n p ≠ reads old (s.erase z) n p

theorem directCheck (on : enabled s x y) (out : x*y ∉ s) (act : x = r ∨ y = r)
    (targetHere : x = z ∨ y = z) : canSee s r z := by
  have off : ¬enabled (s.erase z) x y := by
    rintro ⟨l,w,_⟩
    rcases targetHere with rfl | rfl
    · exact (mem_erase.mp l).1 rfl
    exact (mem_erase.mp w).1 rfl
  refine ⟨1,.ask x y .stop .stop,?_,?_,?_,?_,?_⟩
  · simp [safe,route,safeguards,alwaysOld,step,on,Composite.flip,out]
  · simp [safe,route,safeguards,alwaysOld,step,off]
  · simpa [involved,route]
  · simpa [involved,route]
  simp [reads,route,hits,on,off]

theorem canSee_iff (distinct : r ≠ z) (here : r ∈ s) (present : z ∈ s) :
    canSee s r z ↔ r*z ≠ z*r ∧ (r*z ∉ s ∨ z*r ∉ s) := by
  constructor
  · rintro ⟨n,p,keep,_,join,_,diff⟩
    by_contra h
    have sealed : sealedAt s r z := by
      intro ne
      by_contra bad
      exact h ⟨ne,by simpa only [not_and_or] using bad⟩
    exact diff (sameSearch distinct sealed present keep join).2.1
  rintro ⟨ne,l | r0⟩
  · exact directCheck ⟨here,present,ne⟩ l (.inl rfl) (.inr rfl)
  exact directCheck ⟨present,here,Ne.symm ne⟩ r0 (.inr rfl) (.inl rfl)

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
