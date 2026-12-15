import TwoActualWithdrawals
import AnImmediateReply

/-! One remaining move. The lower bound holds even for an issuer able to request any extra contact. A positive answer uses only the two offers at K. -/
set_option autoImplicit false
namespace Composite.Possibility.Four.Echo.Linked.Crossing
open Composite.Ties Finset Composite.Ties.Returns
set_option maxRecDepth 4096

namespace Second

namespace FromOneDeparture

def both (s : Site) := X ∈ s.here ∧ W ∈ s.here
def also (s : Site) : Option (Call G) → Site
  | none => s
  | some f => Ties.act s f

theorem missing (c b : Bool) :
    need b ∉ (afterLossOf c b).here ∧ X ≠ W := by cases c <;> cases b <;> decide

theorem hasToMake {s : Site} {x : G} {a : Option (Call G)}
    (gone : x ∉ s.here) (back : x ∈ (also s a).here) :
    ∃ f, a = some f ∧ child f = x := by
  match a with
  | none => exact (gone back).elim
  | some f =>
    refine ⟨f,rfl,?_⟩
    rw [also,matter,Composite.step] at back
    split at back
    · by_contra bad
      exact gone ((other _ (Ne.symm bad)).mp back)
    exact (gone back).elim

theorem anyProposal (c : Bool) (a : Option (Call G)) :
    ¬∀ b, both (also (afterLossOf c b) a) := by
  intro h
  obtain ⟨i,hi,u⟩ := hasToMake ((missing c true).1) (h true).1
  obtain ⟨j,hj,v⟩ := hasToMake ((missing c false).1) (h false).2
  obtain rfl := Option.some.inj (hi.symm.trans hj)
  exact (missing c true).2 (u.symm.trans v)

theorem atK (c b : Bool) :
    let s := afterLossOf c b
    let f := choice b
    Ready s f ∧ Visible s f ∧ both (Ties.act s f) ∧ child f = need b := by
  cases c <;> cases b <;> simp only [both] <;> decide

def canSave {Y : Type*} (c : Bool) (read : Bool → Y) :=
  ∃ rule : Y → Option (Call G), ∀ b, both (also (afterLossOf c b) (rule (read b)))

def canSaveAtK {Y : Type*} (c : Bool) (read : Bool → Y) :=
  ∃ rule : Y → Bool, ∀ b,
    let s := afterLossOf c b
    let f := choice (rule (read b))
    Ready s f ∧ Visible s f ∧ both (Ties.act s f)

theorem iffSeparated {Y : Type*} (c : Bool) (read : Bool → Y) :
    (canSave c read ↔ read true ≠ read false) ∧ (canSaveAtK c read ↔ canSave c read) := by
  have needInfo : canSave c read → read true ≠ read false := by
    rintro ⟨f,good⟩ eq
    apply anyProposal c (f (read true))
    intro b
    cases b
    · rw [eq];exact good false
    exact good true
  have enough : read true ≠ read false → canSaveAtK c read := by
    classical
    intro distinct
    refine ⟨fun r => decide (read true = r),fun b => ?_⟩
    have one : decide (read true = read b) = b := by cases b <;> simp [distinct]
    dsimp only
    rw [one]
    exact ⟨(atK c b).1,(atK c b).2.1,(atK c b).2.2.1⟩
  have useK : canSaveAtK c read → canSave c read := by
    rintro ⟨f,good⟩
    exact ⟨fun r => some (choice (f r)),fun b => (good b).2.2⟩
  exact ⟨⟨needInfo,useK ∘ enough⟩,⟨useK,enough ∘ needInfo⟩⟩

theorem directionMatters (c : Bool) :
    (canSave c (fun b => lookTwice (afterLossOf c b)) ↔ c = false) ∧
    ¬canSave c (fun b => localUK (afterLossOf c b)) := by
  rw [(iffSeparated _ _).1,(iffSeparated _ _).1]
  refine ⟨?_,not_not.mpr ((firstLayer c true).trans (firstLayer c false).symm)⟩
  cases c
  · exact iff_of_true (by simp only [ne_eq,lookTwice,Prod.mk.injEq,scene_eq];decide) rfl
  exact iff_of_false (fun k => k ((sameTwo true).trans (sameTwo false).symm)) (by decide)

end FromOneDeparture

end Second

end Composite.Possibility.Four.Echo.Linked.Crossing
