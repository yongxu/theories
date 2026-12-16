import SharedPreparation
import Mathlib.GroupTheory.Perm.Basic

/-! Two histories of four internal encounters each, same bystander throughout.
Two different final options for a loss whose side is unknown. -/
namespace Composite.Possibility.Four
open Equiv Finset

abbrev G := Perm (Fin 4)

scoped instance : DecidableEq G := fun f g =>
  if h : ∀ i, f i = g i then isTrue (Equiv.ext h)
  else isFalse (fun e => h (by rw [e]; exact fun _ => rfl))

def X : G := swap 0 1
def Y : G := swap 1 2
def W : G := swap 0 2
def C : G := swap 0 3
def R : G := X*Y

def old : State G := {X,Y,C}
def changed : State G := {X,W,C}

def keep : Script G := [(X,Y),(X,R),(X,R),(X,Y)]
def changeOne : Script G := [(X,Y),(X,R),(R,X),(W,X)]

def stillAt (i : Fin 4) (f : G) := f i = i

private theorem uniqueAt {a b c : G} {i : Fin 4} {s : State G}
    (m : a ∈ s) (k : ∀ x ∈ s, x = a ∨ x = b ∨ x = c)
    (p : ¬stillAt i a) (q : stillAt i b) (r : stillAt i c) : Sole s a (stillAt i) := by
  refine ⟨m,p,?_,?_⟩
  · intro z n d
    rcases k z n with e|rfl|rfl
    · exact absurd e d
    · exact q
    · exact r
  · intro u v h g
    unfold stillAt at *
    rw [Perm.mul_apply,g,h]

theorem fork : Live old keep ∧ run old keep = old ∧
    Live old changeOne ∧ run old changeOne = changed := by
  simp only [keep,changeOne,Live,run]
  decide

theorem oldInside : Sole old Y (stillAt 2) := by
  refine uniqueAt (b := X) (c := C) (by decide) ?_ (by unfold stillAt; decide) rfl rfl
  simp only [old,mem_insert,mem_singleton]
  intro z h; tauto

theorem newInside : Sole changed W (stillAt 2) := by
  refine uniqueAt (b := X) (c := C) (by decide) ?_ (by unfold stillAt; decide) rfl rfl
  simp only [changed,mem_insert,mem_singleton]
  intro z h; tauto

theorem oldOutside : Sole old C (stillAt 3) := by
  refine uniqueAt (b := X) (c := Y) (by decide) ?_ (by unfold stillAt; decide) rfl rfl
  simp only [old,mem_insert,mem_singleton]
  intro z h; tauto

theorem newOutside : Sole changed C (stillAt 3) := by
  refine uniqueAt (b := X) (c := W) (by decide) ?_ (by unfold stillAt; decide) rfl rfl
  simp only [changed,mem_insert,mem_singleton]
  intro z h; tauto

theorem newly_available :
    ¬enabled old Y C ∧ ¬enabled old W C ∧ enabled changed W C := by decide

theorem difference :
    ¬Together old Y C (stillAt 2) (stillAt 3) ∧
    Together changed W C (stillAt 2) (stillAt 3) := by
  rw [involutions oldInside oldOutside (by decide) (by decide) (by decide),
    involutions newInside newOutside (by decide) (by decide) (by decide)]
  decide

/-- Each internal pair can produce the very same R and then recover either
participant. Having this option does not settle joint protection with C. -/
theorem internal :
    X*Y = R ∧ W*X = R ∧
    (Repairs (step old X Y) X ∧ Repairs (step old X Y) Y) ∧
    (Repairs (step changed W X) W ∧ Repairs (step changed W X) X) := by
  have u := shared (by decide : enabled old X Y) (by decide) (by decide) (by decide)
  have v := shared (by decide : enabled changed W X) (by decide) (by decide) (by decide)
  exact ⟨rfl,by decide,⟨u.1,u.2.1⟩,v.1,v.2.1⟩

/-- If we knew which loss to expect, either could already be covered. -/
theorem separately : Repairs (step old X Y) Y ∧ Repairs (step old X C) C :=
  ⟨internal.2.2.1.2,
    (shared (by decide : enabled old X C) (by decide) (by decide) (by decide)).2.1⟩

theorem one_suffices :
    Repairs (step changed W C) W ∧ Repairs (step changed W C) C :=
  let h := shared newly_available.2.2 (by decide) (by decide) (by decide)
  ⟨h.1,h.2.1⟩

theorem two_suffice :
    Live old [(X,Y),(X,C)] ∧
    Repairs (run old [(X,Y),(X,C)]) Y ∧ Repairs (run old [(X,Y),(X,C)]) C := by
  have e : enabled (step old X Y) X C := by decide
  refine ⟨⟨by decide,e,trivial⟩,?_,(shared e (by decide) (by decide) (by decide)).2.1⟩
  simp only [run]
  exact from_product (by decide) (x := X) (y := R) (by decide) (by decide)

def Z : G := W*C
def ready := step changed W C

/-- The same next interaction works after either departure. It introduces
a different operation acting on both marks without restoring the absentee. -/
def further (t : State G) (absent : G) :=
  enabled t X Z ∧ X*Z ∉ t ∧ X*Z ∈ step t X Z ∧ absent ∉ step t X Z ∧
    ¬stillAt 2 (X*Z) ∧ ¬stillAt 3 (X*Z)

theorem without_return :
    enabled ready Z C ∧ step ready Z C = ready.erase W ∧
    enabled ready W Z ∧ step ready W Z = ready.erase C ∧
    X*Z ∉ ready ∧ further (ready.erase W) W ∧ further (ready.erase C) C := by
  unfold further stillAt
  decide

end Composite.Possibility.Four
