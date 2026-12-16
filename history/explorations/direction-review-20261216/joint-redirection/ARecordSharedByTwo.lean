import VisibleAfterTheirOwnCalls

/-! The effect of a missing item can be invisible to both participants in the call that would restore it. -/
set_option autoImplicit false
namespace JointDecision.Attempts.Futures
open Composite Finset
universe u
variable {G : Type u} [Group G] [DecidableEq G] {s t P u0 : State G}
    {x y z : G} {p q : Plan G} {n m : ℕ} {L K : Script G}

namespace Handoff.Shared.Inquiry

open Concern.Arrangements
variable {R F : Rule G}

namespace Neighbors

namespace Necessity

def toggleU : Effects := ⟨false,true,false,false⟩
def hold : Effects := ⟨true,true,false,false⟩
def toggleD : Effects := ⟨true,false,false,false⟩

/-- x and y always agree, z may have disappeared or heard different
things. Before x has ever spoken there is no such asymmetry. -/
inductive Face : Trio → Trio → Prop where
  | same (x y z : Tag) : Face ⟨x,some y,some z⟩ ⟨x,some y,some z⟩
  | sent (n : Fin 4) (y : Tag) (z : Option Tag) (w : Tag) :
      Face ⟨⟨true,n⟩,some y,z⟩ ⟨⟨true,n⟩,some y,some w⟩

variable {l r : Trio}

theorem sameOffer (h : Face l r) (s : Slot) : s.first l = s.first r := by
  cases h <;> rfl

def choose (s : Slot) (l : Trio) := pick true s l

theorem select (s : Slot) (l : Trio) :
    choose s l = if s.first l then .first else if s.other l then .other else .idle := by
  simp [choose,pick]

theorem firstPair (h : Face l r) (s : Slot) :
    Face (act toggleU l (choose s l)) (act hold r (choose s r)) ∧
    (act toggleU l (choose s l)).far.isSome =
      (if choose s r = .first then !l.far.isSome else l.far.isSome) := by
  rw [select,select,sameOffer h]
  cases h with
  | same x y z =>
    split
    · exact ⟨.sent ..,rfl⟩
    split <;> exact ⟨.same ..,rfl⟩
  | sent n y z w =>
    split
    · cases z <;> exact ⟨.sent ..,rfl⟩
    split <;> split <;> cases z <;> exact ⟨.sent ..,rfl⟩

def flip (s : Slot) : Slot :=
  { offerD := s.offerU, offerU := s.offerD, byD := s.byU, byU := s.byD }

def withOther (p : List Slot) := p.map (fun r => (false,r))

theorem reversed (s : Slot) (l : Trio) :
    choose (flip s) l.other =
      if s.other l then .first else if s.first l then .other else .idle := by
  rw [select];rfl

theorem priority (s : Slot) (l : Trio) :
    pick false s l =
      if s.other l then .other else if s.first l then .first else .idle := by
  unfold pick
  cases s.first l <;> cases s.other l <;> rfl

theorem reversedLeft (l : Trio) (s : Slot) :
    act toggleU l.other (choose (flip s) l.other) =
      (act toggleD l (pick false s l)).other := by
  rw [reversed,priority]
  split
  · rfl
  split <;> rfl

theorem reversedRight (l : Trio) (s : Slot) :
    act hold l.other (choose (flip s) l.other) =
      (act hold l (pick false s l)).other := by
  rw [reversed,priority]
  split
  · rfl
  split <;> rfl

theorem otherPair (h : Face l.other r.other) (s : Slot) :
    Face (act toggleD l (pick false s l)).other (act hold r (pick false s r)).other ∧
    (act toggleD l (pick false s l)).near.isSome =
      (if pick false s r = .other then !l.near.isSome else l.near.isSome) := by
  have f := firstPair h (flip s)
  rw [reversedLeft,reversedRight,reversed] at f
  rw [priority s r] at f ⊢
  cases ho : s.other r <;> cases hf : s.first r <;>
    simp only [ho,hf,Bool.false_eq_true,↓reduceIte] at f ⊢ <;> exact f

end Necessity

end Neighbors

end Handoff.Shared.Inquiry

end JointDecision.Attempts.Futures
