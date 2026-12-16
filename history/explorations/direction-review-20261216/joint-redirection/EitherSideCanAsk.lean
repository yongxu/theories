import TakingPart

/-! Let a participant initiate from either side. Even with an arbitrary contingency plan afterwards, the same set of initial contacts is forced. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Roles
variable {a b i : G}

def availableOn (s : State G) (z : G) :=
  s.filter fun u => u*z ≠ z*u ∧ (u*z ∉ s ∨ z*u ∉ s)

/-- One common first action in the situations with and without z.
Either operand other than z may issue the action. -/
def initiates (s : State G) (z i : G) :=
  i ∈ s ∧ ∃ x y p q, (i = x ∨ i = y) ∧
    fulfills s s z 2 (.ask x y p q) ∧ fulfills s (insert z s) z 2 (.ask x y p q)

theorem mustInclude (out : z ∉ s) (l : fulfills s s z 2 (.ask x y p q))
    (r : fulfills s (insert z s) z 2 (.ask x y p q)) :
    (x ∈ availableOn s z ∧ y = z) ∨ (x = z ∧ y ∈ availableOn s z) := by
  obtain ⟨off,on⟩ := firstIsAProbe out l.1 r.1
  have safe : x*y ∉ s := by
    intro old
    have keep := (continueHere r).1 old
    rw [step,if_pos on,target] at keep
    exact keep (mem_insert_of_mem old)
  obtain ⟨mx,my,act⟩ := on
  rcases mem_insert.mp mx with e | xx
  · subst x
    have yy := (mem_insert.mp my).resolve_left (fun eq => act (by rw [eq]))
    exact .inr ⟨rfl,mem_filter.mpr ⟨yy,Ne.symm act,.inr safe⟩⟩
  obtain rfl := (mem_insert.mp my).resolve_right (fun yy => off ⟨xx,yy,act⟩)
  exact .inl ⟨mem_filter.mpr ⟨xx,act,.inl safe⟩,rfl⟩

theorem bothDirections (out : z ∉ s) (on : enabled s a b) (prod : a*b = z) :
    initiates s z i ↔ i ∈ availableOn s z := by
  constructor
  · rintro ⟨old,x,y,p,q,eq,l,r⟩
    rcases mustInclude out l r with ⟨u,rfl⟩|⟨rfl,u⟩
    · exact (eq.resolve_right (fun e => out (e ▸ old))).symm ▸ u
    exact (eq.resolve_left (fun e => out (e ▸ old))).symm ▸ u
  intro ok
  obtain ⟨old,ne,choice⟩ := mem_filter.mp ok
  have make (x y : G) (atSide : i = x ∨ i = y) (works : commonTest s z x y) :
      initiates s z i := by
    obtain ⟨l,r⟩ := meetsBoth out works on prod
    exact ⟨old,x,y,.ask x y .stop .stop,.ask a b .stop .stop,atSide,
      ⟨l.2.symm ▸ mem_insert_self ..,l.1⟩,⟨r.2.symm ▸ mem_insert_self ..,throughDeadline fun _ time =>
        (subset_insert ..).trans (keptAt r.1 time)⟩⟩
  rcases choice with left | right
  · exact make i z (.inl rfl)
      ⟨fun h => out h.2.1,⟨mem_insert_of_mem old,mem_insert_self ..,ne⟩,left⟩
  exact make z i (.inr rfl)
    ⟨fun h => out h.1,⟨mem_insert_self ..,mem_insert_of_mem old,Ne.symm ne⟩,right⟩

end Handoff.Roles

end JointDecision.Attempts.Futures
