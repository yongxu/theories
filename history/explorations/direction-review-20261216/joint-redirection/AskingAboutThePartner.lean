import SharedProbeOrMaker

/-! A reversible way to consult something in the environment before choosing the direction of the next contact. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.TwoWorlds
open Several Roles
variable {a b c d : G} {r u v : Plan G} {T : State G → Prop}

theorem prefixEnd (sub : P ⊆ s)
    (tail : endsAt P (step s x y) t n (if enabled s x y then p else q)) :
    endsAt P s t (n+1) (.ask x y p q) := by
  rw [endsAt,finish,path,keptDuring,run]
  exact ⟨⟨sub,tail.1⟩,tail.2⟩

theorem relax (sub : P ⊆ s) (ok : endsAt s s t n p) : endsAt P s t n p :=
  ⟨throughDeadline fun _ time => sub.trans (keptAt ok.1 time),ok.2⟩

def consult (x y : G) (yes no : Plan G) : Plan G :=
  .ask x y (.ask x y yes yes) (.ask x y no no)

theorem continueAfter (x y : G) (p : Plan G) (sub : s ⊆ step s x y)
    (ok : endsAt s s t n p) :
    endsAt s (step s x y) t (n+1) (.ask x y p p) := by
  apply prefixEnd sub
  rw [Composite.undo,ite_self]
  exact ok

theorem consultFirst (sub : s ⊆ step s x y)
    (ok : endsAt s s t n (if enabled s x y then p else q)) :
    endsAt s s t (n+2) (consult x y p q) := by
  apply prefixEnd (Subset.refl s)
  by_cases hit : enabled s x y
  · rw [if_pos hit] at ok ⊢
    exact continueAfter _ _ _ sub ok
  rw [if_neg hit] at ok ⊢
  exact continueAfter _ _ _ sub ok

/-- A lower bound for two trials even when no cleanup is required. -/
theorem needsAnotherPair (missS : z ∉ s) (missT : z ∉ t)
    (l : fulfills s s z 2 p) (r : fulfills s (insert z s) z 2 p)
    (l' : fulfills t t z 2 p) (r' : fulfills t (insert z t) z 2 p) :
    ¬Disjoint (makers s z) (makers t z) := by
  obtain ⟨_,_,i,j,all⟩ := (commonCalls (T := fun w => w = s ∨ w = t) (z := z)
    (by rintro _ (rfl|rfl);exact missS;exact missT)).mp
    ⟨p,by rintro _ (rfl|rfl);exact ⟨l,r⟩;exact ⟨l',r'⟩⟩
  exact fun h => disjoint_left.mp h (creates.mpr (all s (.inl rfl)).2)
    (creates.mpr (all t (.inr rfl)).2)

end Handoff.TwoWorlds

end JointDecision.Attempts.Futures
