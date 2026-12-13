import AtTheEdge
import TouchErase

/-!
# Keep the old answer at its original site every two updates

A single common itinerary, independent of the answer. Both lights
really exist when the contact takes them. It is also the only common
two-step itinerary that works starting from the last passive reading.
-/
namespace ReturnFuel.Rebuild.Fault.Front.Touch

open Dao.Core.LocalRegeneration
open ReturnPass (Piece)

def back : Action := ⟨false,⟨-1,by decide⟩⟩

def rounds : Nat → List Action
  | 0 => []
  | n+1 => rounds n ++ [back,reach]

theorem leftStep (s : State) : go ⟨s,10⟩ back = ⟨idle s,9⟩ := rfl

theorem rightStep (s : State) : go ⟨s,9⟩ reach = ⟨retire s true true,10⟩ := by
  have eq : contact s 9 reach = drawAt s true true := by
    funext i
    by_cases a : i = 9
    · subst i; simp [contact,reach,remove,drawAt]
    by_cases b : i = 10
    · subst i; simp [contact,reach,remove,drawAt]
    simp [contact,reach,remove,drawAt,a,b]
  rw [go,eq]
  rfl

theorem visits (here : Bool) (n : Nat) :
    let p := (rounds n).foldl go (openAt here 0)
    p.pos = 10 ∧ Stores here p.field ∧ read p = here ∧
      (go p back).field 9 = true ∧ (go p back).field 10 = true := by
  have filled (s : State) (yes : Stores here s) :
      let p := Plot.mk s 10
      p.pos = 10 ∧ Stores here p.field ∧ read p = here ∧
        (go p back).field 9 = true ∧ (go p back).field 10 = true :=
    ⟨rfl,yes,yes.answer,yes.offers.both⟩
  induction n with
  | zero => exact filled _ (already here)
  | succ n ih =>
    have w : (rounds n).foldl go (openAt here 0) =
        ⟨((rounds n).foldl go (openAt here 0)).field,10⟩ := by
      exact congrArg (Plot.mk _) ih.1
    have next : Stores here (retire (idle ((rounds n).foldl go (openAt here 0)).field) true true) :=
      renew ih.2.1.offers true
    rw [rounds,List.foldl_append,w]
    simp only [List.foldl_cons,List.foldl_nil,leftStep,rightStep]
    exact ⟨True.intro,(filled _ next).2⟩

theorem reader (u z : Piece) (here : Bool) (n : Nat) :
    let r := (rounds n).foldl actual (arrive u z false here 15 10)
    r.place = 10 ∧ register r.scene.line 10 = here ∧
    (actual r back).scene.line 9 = true ∧ (actual r back).scene.line 10 = true := by
  have endAt := all u z here 0 (rounds n)
  have before := all u z here 0 (rounds n ++ [back])
  rw [List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_cons,List.foldl_nil,
    List.foldl_nil] at before
  intro r
  obtain ⟨x,m,_,a,b⟩ := visits here n
  dsimp only [r]
  rw [before,endAt]
  exact ⟨x,m.answer,a,b⟩

def renews (a b : Action) :=
  a.byOne.val+b.byOne.val = 0 ∧
    ∀ here, read (go (go (openAt here 0) a) b) = here

private theorem options (j : Move 1) :
    j = ⟨-1,by decide⟩ ∨ j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ := by
  obtain ⟨i,l,r⟩ := j
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

private theorem only (a b : Action) (h : renews a b) : a = back ∧ b = reach := by
  obtain ⟨x,i⟩ := a
  obtain ⟨y,j⟩ := b
  obtain ⟨home,ok⟩ := h
  simp only [fromFlat] at ok
  rcases options i with rfl|rfl|rfl <;> rcases options j with rfl|rfl|rfl <;>
    (dsimp only at home <;> try omega)
  all_goals
    revert ok
    cases x <;> cases y <;> first | exact fun _ => ⟨rfl,rfl⟩ | intro bad; exfalso; revert bad; decide +kernel

theorem uniqueRound (a b : Action) : renews a b ↔ a = back ∧ b = reach := by
  refine ⟨only _ _,?_⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,fun here => (visits here 1).2.2.1⟩

#print axioms visits
#print axioms reader
#print axioms uniqueRound

end ReturnFuel.Rebuild.Fault.Front.Touch
