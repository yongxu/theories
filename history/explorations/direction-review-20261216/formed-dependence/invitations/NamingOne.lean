import PrivateRecords

/-! A participant can consult every direct record since birth, including
the operands that formed it. Requiring relabeling invariance forbids a
privileged index, external catalogue or hidden compass. -/
namespace Composite.Invitation
open Generative FormationSymmetry
variable {H : Type*} [Group H]

def rename (g x : H) := g * x * g⁻¹

def relabel (g : H) (l : Book H) : Book H :=
  l.map fun ((x,y),b) => ((rename g x,rename g y),b)

abbrev Nominate (H : Type*) := H → Book H → H → Prop

/-- Overestimate: either author can choose any orientation. -/
def Neutral (p : Nominate H) := ∀ g i l j, p i l j →
    p (rename g i) (relabel g l) (rename g j)

def Single (p : Nominate H) := ∀ i l j k, p i l j → p i l k → j = k

/-- This also covers an arbitrary private calculation between receipt
and nomination. Its private instruction word must be unchanged by the
symmetry, and its final state unique for that word. -/
theorem private_calculation {S A : Type*} {P : Process S A}
    {move : S → S} {read : S → H} {g : H} {s t : S} {l : List A}
    (m : PreservesSteps P move) (start : move s = s) (path : Trace P s l t)
    (u : UniqueAfter P s l) (natural : ∀ r, read (move r) = rename g (read r)) :
    rename g (read t) = read t := by
  rw [← natural,fixed_start_unique_end m start path u]

/-- Every fixed input that names a moved address must name another.
A nondeterministic procedure may instead choose a member of the orbit. -/
theorem alternative {p : Nominate H} (m : Neutral p) {i j g : H} {l : Book H}
    (a : rename g i = i) (b : relabel g l = l) (h : p i l j) : p i l (rename g j) := by
  have q := m g i l j h
  rwa [a,b] at q

end Composite.Invitation

namespace Composite.Possibility.Four.Echo
open Composite.Invitation Finset

def mirrorZ : G := X * Equiv.swap 2 3

theorem unseen (d : Bool) :
    rename mirrorZ (traceItem d) = traceItem d ∧
    relabel mirrorZ (lifeZ d) = lifeZ d ∧
    rename mirrorZ J = U ∧ J ≠ U := by
  cases d <;> decide

/-- A nomination from the trace alone cannot single out J even
with complete access to its incident operands since birth. -/
theorem cannot_name {p : Nominate G} (m : Neutral p) (u : Single p) (e d : Bool) :
    ¬p (traceItem d) (notebook e d (traceItem d)) J := by
  rw [(full_records e d).2.1]
  obtain ⟨a,b,c,n⟩ := unseen d
  intro h
  have k := alternative m a b h
  rw [c] at k
  exact n (u _ _ _ _ h k)

/-- Necessity only concerns the first contact, executed by a pair
which actually includes the author. -/
def CanName (p : Nominate G) (e d : Bool) :=
  ∃ x y, enabled (startAt d true).here x y ∧ x*y = U ∧
    (p x (notebook e d x) y ∨ p y (notebook e d y) x)

theorem unique_repair (d : Bool) :
    let s := (startAt d true).here
    ∀ x ∈ s, ∀ y ∈ s, x*y = U → (x,y) = firstPair d := by
  rw [exactly]
  cases d <;> decide

private theorem reduce_pair (p : Nominate G) (r : G → Book G) (x y : G) (d : Bool)
    (f : (x,y) = firstPair d) (c : p x (r x) y ∨ p y (r y) x)
    (no : ¬p (traceItem d) (r (traceItem d)) J)
    (j : r J = [((X,K),true)]) : p J [((X,K),true)] (traceItem d) := by
  cases d
  · change (x,y) = (traceItem false,J) at f
    obtain ⟨l,k⟩ := Prod.mk.inj f
    rw [l,k,j] at c
    exact c.resolve_left no
  · change (x,y) = (J,traceItem true) at f
    obtain ⟨l,k⟩ := Prod.mk.inj f
    rw [l,k,j] at c
    exact c.resolve_right no

theorem must_come_from_J {p : Nominate G} (m : Neutral p) (u : Single p) (e d : Bool)
    (h : CanName p e d) : p J [((X,K),true)] (traceItem d) := by
  obtain ⟨x,y,a,b,c⟩ := h
  have k := unique_repair d
  rw [exactly] at a k
  obtain ⟨l,r,_⟩ := a
  have f := k x l y r b
  exact reduce_pair p (notebook e d) x y d f c (cannot_name m u e d) (full_records e d).1

theorem one_is_too_few {p : Nominate G} (m : Neutral p) (u : Single p) (e : Bool) :
    ¬ (CanName p e true ∧ CanName p e false) := by
  rintro ⟨a,b⟩
  exact (by decide : M ≠ N) (u _ _ _ _
    (must_come_from_J m u e true a) (must_come_from_J m u e false b))

end Composite.Possibility.Four.Echo
