import IndependentChanges

/-! Commutation on the field is useful only when the actual contacts stay enabled. This proof follows the very same order in the underlying material. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared
variable {k : G}

def toggles (s : State G) : Script G → State G
  | [] => s
  | (x,y)::l => toggles (Composite.flip (x*y) s) l

theorem forEither {l : Script G} (left : x ≠ k*y) (right : y ≠ x*k)
    (a : enabled s k y) (b : enabled s x k)
    (all : ∀ c ∈ l, c = (k,y) ∨ c = (x,k)) :
    Live s l ∧ run s l = toggles s l := by
  induction l generalizing s with
  | nil => exact ⟨trivial,rfl⟩
  | cons c l ih =>
    have tail := fun p h => all p (List.mem_cons_of_mem _ h)
    rcases all c (List.mem_cons_self ..) with rfl|rfl
    · have both : enabled (step s k y) x k :=
        ⟨(notChanged _ left).mpr b.1,(Composite.stay a).1,b.2.2⟩
      obtain ⟨live,eq⟩ := ih (Composite.stay a) both tail
      refine ⟨⟨a,live⟩,?_⟩
      rw [run,eq,toggles,show step s k y = _ from if_pos a]
    have both : enabled (step s x k) k y :=
      ⟨(Composite.stay b).2.1,(notChanged _ right).mpr a.2.1,a.2.2⟩
    obtain ⟨live,eq⟩ := ih both (Composite.stay b) tail
    refine ⟨⟨b,live⟩,?_⟩
    rw [run,eq,toggles,show step s x k = _ from if_pos b]

theorem allSix (left : x ≠ k*y) (right : y ≠ x*k)
    (a : enabled s k y) (b : enabled s x k) (o : Fin 6) :
    Live s (permute (k,y) (x,k) o) ∧ run s (permute (k,y) (x,k) o) = s := by
  have every : ∀ c ∈ permute (k,y) (x,k) o, c = (k,y) ∨ c = (x,k) := by
    fin_cases o <;> simp [permute]
  obtain ⟨hit,eq⟩ := forEither left right a b every
  refine ⟨hit,eq.trans ?_⟩
  fin_cases o <;> simp [permute,toggles,Composite.interchange]

theorem firstTwo (a : enabled s x y) (out : x*y ∉ s)
    (left : x ≠ x*y*y) (right : y ≠ x*(x*y)) (o : Fin 6) :
    let k := x*y
    let l := (x,y)::permute (k,y) (x,k) o
    Live s l ∧ run s l = insert k s := by
  have good := new_partners a.2.2
  have old := Composite.stay a
  have k : x*y ∈ step s x y := by rw [inserted a out];exact mem_insert_self ..
  obtain ⟨all,eq⟩ := allSix left right ⟨k,old.2.1,good.2⟩ ⟨old.1,k,good.1⟩ o
  exact ⟨⟨a,all⟩,eq.trans (inserted a out)⟩

end Handoff.Shared

end JointDecision.Attempts.Futures
