import AnInvitationAndAnotherDecision

/-! Replay all scheduled attempts in their actual order, delaying other offers. A witness path, not a priority assumption. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Standing

open Intrinsic AfterChoice

def requests (s : State G) (notes : Notes G) : Script G → Notes G
  | [] => notes
  | (a,b)::tail => requests (step s a b) (update s notes a b) tail

theorem replay (r : Place G) (L K : Script G) (s : State G) (μ : Field G) (B : Notes G) :
    (process r).Reach ⟨s,μ,B,L ++ K⟩ ⟨run s L,written s μ L,requests s B L,K⟩ := by
  induction L generalizing s μ B with
  | nil => exact .refl _
  | cons p L ih =>
    obtain ⟨a,b⟩ := p
    have next : Next ⟨s,μ,B,((a,b)::L) ++ K⟩
        ⟨step s a b,tick s μ a b,update s B a b,L ++ K⟩ := .planned rfl
    exact (System.Reach.ofStep (D := process r) next).trans (ih _ _ _)

theorem atOneContact (base : Place G) (s : State G) (μ : Field G) (on : enabled s x y) :
    splitAt (process base) Place.stock (crossing s μ x y) := by
  have stop : closed (one s μ x y) := by rw [stopped];simp [one]
  let again : Place G := {one s μ x y with agenda := [(x,y)]}
  let here := one s μ x y
  let there := two s μ x y
  have left : ensures here (fun a => a = here) := (finalStop stop).mpr rfl
  have right : ensures again (fun a => a = there) := (oneMore on _).mpr rfl
  have constant (t v : Place G) (e : ensures t (fun a => a = v)) :
      ends (process base) t v ∧ finalAt (process base) Place.stock t := by
    obtain ⟨w,path⟩ := inevitable (D := process base) termination t
    have eq : ∀ z, ends (process base) t z → z = v :=
      fun z h => e z ((switch base t).mp h)
    refine ⟨(eq w path) ▸ path,?_⟩
    intro a b ea eb
    rw [eq a ea,eq b eb]
  obtain ⟨first,oneAnswer⟩ := constant here here left
  obtain ⟨second,another⟩ := constant again there right
  obtain ⟨l,r⟩ := samePresent on μ
  refine ⟨here,again,here,there,l,r,first,second,((forced on).mp rfl).1,?_⟩
  intro p choice
  change Next (crossing s μ x y) p at choice
  cases choice with
  | @planned i j L top =>
    change [(x,y)] = (i,j)::L at top
    cases top
    simp only [use,crossing,consumed on]
    exact oneAnswer
  | @returnOf i j pending can =>
    have eq : (i,j) = (x,y) := mem_singleton.mp pending
    cases eq
    simp only [use,crossing,consumed on]
    exact another

/-- Consequence of an agreement of all maximal readings at a
reachable state. Its contrapositive transfers the fork to the root. -/
theorem anyEarlier {t v : Place G} {A : Type*} {r : Place G → A}
    (path : (process t).Reach t v) (agree : finalAt (process t) r t) :
    finalAt (process v) r v := by
  intro a b l k
  exact agree _ _ (fromBefore path ((switch v t).mp l)) (fromBefore path ((switch v t).mp k))

end Handoff.Shared.Standing

end JointDecision.Attempts.Futures
