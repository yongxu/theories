import LastSlot

/-!
# Build the observer's menu from actual permitted trips
-/
set_option autoImplicit false
namespace FindRoutes

open Concern.Reaction Concern.Reaction.OldUse Concern.Reaction.Window
open FlightUse AssaySize MovingAssay
open ReadAssay (sign signs)
universe u
variable {S : Type u} [DecidableEq S] {edge : S → S → Prop}
  {o x y : S} {life w N lag j b : Nat} {h : Memory S} {s : State S}
  {r t q : Round edge x y} {f g : Split x y} {R : Round edge x y → Prop}

open AssayScale ThinReply MarkReply ShortScript SpareFlight AssayMarks

def supplied (R : Round edge x y → Prop) (o : S) (life : Nat) :=
  (∃ r, R r ∧ FirstOnly o life r) ∧ (∃ t, R t ∧ SecondOnly o life t) ∧
  (∃ q, R q ∧ timely o life q.first ∧ timely o life q.second)

omit [DecidableEq S] in
theorem existsMenu :
    (∃ p : Menu R, Valid o life p) ↔ supplied R o life := by
  constructor
  · rintro ⟨p,m⟩
    exact ⟨⟨_,p.i.property,m.hi⟩,⟨_,p.l.property,m.lo⟩,⟨_,p.c.property,m.both⟩⟩
  · rintro ⟨⟨r,a,hi⟩,⟨t,b,lo⟩,⟨q,c,both⟩⟩
    by_cases h : spare R o life
    · obtain ⟨f,v,no⟩ := h
      exact ⟨⟨⟨r,a⟩,⟨t,b⟩,⟨q,c⟩,some ⟨f,v⟩⟩,hi,lo,both,no⟩
    · exact ⟨⟨⟨r,a⟩,⟨t,b⟩,⟨q,c⟩,none⟩,hi,lo,both,h⟩

variable {qs : List (Round edge x y)}

def pick (qs : List (Round edge x y)) (P : Round edge x y → Prop) [DecidablePred P] :=
  qs.attach.find? fun r => decide (P r.val)

omit [DecidableEq S] in
theorem found {P : Round edge x y → Prop} [DecidablePred P] {a : Leg (· ∈ qs)}
    (yes : pick qs P = some a) : P a.val := by
  have v := List.find?_some yes
  exact of_decide_eq_true v

omit [DecidableEq S] in
theorem missing {P : Round edge x y → Prop} [DecidablePred P] :
    pick qs P = none ↔ ¬ ∃ t, t ∈ qs ∧ P t := by
  rw [pick,List.find?_eq_none]
  constructor
  · rintro h ⟨t,a,p⟩
    exact h ⟨t,a⟩ (List.mem_attach _ _) (decide_eq_true p)
  · intro n t _
    exact fun yes => n ⟨_,t.property,of_decide_eq_true yes⟩

local instance decideHi (o : S) (life : Nat) : DecidablePred (FirstOnly (edge := edge)
    (x := x) (y := y) o life) := fun r => by unfold FirstOnly; infer_instance

local instance decideLo (o : S) (life : Nat) : DecidablePred (SecondOnly (edge := edge)
    (x := x) (y := y) o life) := fun r => by unfold SecondOnly; infer_instance

local instance decideMiss (o : S) (life : Nat) : DecidablePred
    (fun q : Round edge x y => ¬ touch o life q) := fun r => by unfold touch; infer_instance

def select (qs : List (Round edge x y)) (o : S) (life : Nat) :
    Option (Menu (· ∈ qs)) :=
  match pick qs (FirstOnly o life),pick qs (SecondOnly o life),
      pick qs (fun t => timely o life t.first ∧ timely o life t.second) with
  | some i,some l,some c => some ⟨i,l,c,pick qs (fun q => ¬ touch o life q)⟩
  | _,_,_ => none

theorem valid {p : Menu (· ∈ qs)} (yes : select qs o life = some p) :
    Valid o life p := by
  unfold select at yes
  split at yes
  · rename_i i l c hi lo both
    cases yes
    refine ⟨found hi,found lo,found both,?_⟩
    dsimp only
    cases k : pick qs (fun q => ¬ touch o life q) with
    | none => exact missing.mp k
    | some a => exact found k
  · contradiction

theorem exact : (∃ p, select qs o life = some p) ↔ supplied (· ∈ qs) o life := by
  constructor
  · rintro ⟨p,yes⟩
    exact existsMenu.mp ⟨p,valid yes⟩
  · rintro ⟨hi,lo,both⟩
    unfold select
    cases e : pick qs (FirstOnly o life) with
    | none => exact (missing.mp e hi).elim
    | some i =>
      cases g : pick qs (SecondOnly o life) with
      | none => exact (missing.mp g lo).elim
      | some l =>
        cases z : pick qs (fun t => timely o life t.first ∧ timely o life t.second) with
        | none => exact (missing.mp z both).elim
        | some q => exact ⟨_,rfl⟩

#print axioms existsMenu
#print axioms found
#print axioms missing
#print axioms valid
#print axioms exact

end FindRoutes
