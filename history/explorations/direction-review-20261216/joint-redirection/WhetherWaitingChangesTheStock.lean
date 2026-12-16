import WhenOneInvitationEnablesAnother

/-! An exact order test even when the new attempt initially fails. It can pre-empt a viable invitation or recruit the participant made by that same invitation. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open AfterChoice

variable {μ : Field G} {a b : G}

theorem delayed (off : ¬enabled s a b) (μ : Field G) :
    (awakened s μ x y a b).stock =
      if b = y then s else if b ∈ s ∧ enabled (step s x y) a b
        then step (step s x y) a b else step s x y := by
  simp only [awakened,planFirst,lastTwo,use,show step s a b = s from if_neg off]
  split <;> first | rfl | split <;> rfl

theorem onAMiss (on : enabled s x y) (off : ¬enabled s a b) (μ : Field G) :
    (firstInvite s μ x y a b).stock = (awakened s μ x y a b).stock ↔
      b ≠ y ∧ (enabled (step s x y) a b → b ∈ s) := by
  have first : (firstInvite s μ x y a b).stock = step (step s x y) a b := rfl
  rw [first,delayed off]
  by_cases same : b = y
  · rw [if_pos same]
    refine ⟨fun h => ?_,fun h => (h.1 same).elim⟩
    have eq := congrArg (fun t => step t a b) h
    dsimp only at eq
    rw [Composite.undo,show step s a b = s from if_neg off] at eq
    exact (((forced on).mp rfl).1 eq).elim
  rw [if_neg same,and_iff_right same]
  by_cases later : enabled (step s x y) a b
  · by_cases here : b ∈ s
    · simp [later,here]
    simp only [if_neg (show ¬(b ∈ s ∧ enabled (step s x y) a b) from fun p => here p.1)]
    exact ⟨fun eq => (((forced later).mp rfl).1 eq).elim,fun h => (here (h later)).elim⟩
  simp [later,show step (step s x y) a b = step s x y from if_neg later]

def orderFree (s : State G) (x y a b : G) :=
  if enabled s a b then coexist x y a b
  else b ≠ y ∧ (enabled (step s x y) a b → b ∈ s)

instance (s : State G) (x y a b : G) : Decidable (orderFree s x y a b) := by
  unfold orderFree
  split <;> infer_instance

/-- Quantify over *all* interleavings, allowing any extra prefix
whose terminal predicates reduce to this last choice. -/
theorem arbitraryLast {t : Place G} (on : enabled s x y)
    (reduce : ∀ P, ensures t P ↔ ensures (lastTwo s μ x y a b) P) :
    finalAt (process t) Place.stock t ↔ orderFree s x y a b := by
  unfold orderFree
  split
  next live =>
    exact (pairOfEnds (fun P => (reduce P).trans (bothOrders on live P)) _).trans
      (sameMaterial on live _)
  next off =>
    exact (pairOfEnds (fun P => (reduce P).trans (missOrders on off P)) _).trans
      (onAMiss on off _)


/-- After the initial failure, the two actual meetings occur in
the same order. Even the entire fields and outstanding notes agree. -/
theorem togetherLater (on : enabled s x y) (off : ¬enabled s a b)
    (diff : b ≠ y) (here : b ∈ s) (after : enabled (step s x y) a b)
    (μ : Field G) :
    awakened s μ x y a b = firstInvite s μ x y a b ∧
    (firstInvite s μ x y a b).records = ∅ := by
  have fresh : b ≠ x*y := by
    intro eq
    have later := after.2.1
    rw [step,if_pos on,eq,target] at later
    exact later (eq ▸ here)
  have pending : update s {(x,y)} a b = insert (a,b) {(x,y)} := by
    ext p
    by_cases eq : p = (x,y)
    · subst p
      simp [update,off,here,Ne.symm diff]
    simp [update,off,here,eq]
  have next : update s (insert (a,b) {(x,y)}) x y = {(a,b)} := by
    have ne : (a,b) ≠ (x,y) := fun e => diff (Prod.mk.inj e).2
    ext p
    by_cases eq : p = (a,b)
    · subst p
      simp [update,on,ne,fresh]
    simp [update,on,eq]
  have no : update (step s x y) ∅ a b = ∅ := emptyAgain fun _ => after
  simp only [awakened,planFirst,lastTwo,firstInvite,one,use,if_neg diff,
    if_pos (And.intro here after),show step s a b = s from if_neg off,
    show tick s μ a b = μ from if_neg off,pending,next,consumed after,no,and_self]

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
