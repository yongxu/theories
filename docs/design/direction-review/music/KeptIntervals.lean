import Variation
import Mathlib.Algebra.Group.Basic

/-! Exact directed differences at aligned positions. For log frequencies
these are directed intervals, for raw Hz they are signed differences.
No claim about which alignments or changes a listener perceives. -/
set_option autoImplicit false
namespace Music.Intervals
open Dao.Core.Continuation Music.Variation Relation

variable {V G S A : Type*} [AddCommGroup G]
variable (edge : V → V → Prop) (p : V → G)

def Keeps (q : V → G) : Prop :=
  ∀ i j, edge i j → q i - q j = p i - p j

theorem intervalIff (q : V → G) (i j : V) :
    q i - q j = p i - p j ↔ q i - p i = q j - p j := by
  rw [sub_eq_sub_iff_add_eq_add, sub_eq_sub_iff_add_eq_add, add_comm (p i) (q j)]

theorem onComponents (q : V → G) :
    Keeps edge p q ↔ ∀ i j, EqvGen edge i j → q i - p i = q j - p j := by
  constructor
  · intro h i j path
    induction path with
    | rel i j r => exact (intervalIff p q i j).mp (h i j r)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  · exact fun h i j r => (intervalIff p q i j).mpr (h i j (.rel i j r))

/-- In the unrestricted pitch space only connectivity forces a pair.
This does not grant the performer the ability to move a component. -/
theorem forcedIff [Nontrivial G] (i j : V) :
    (∀ q, Keeps edge p q → q i - q j = p i - p j) ↔ EqvGen edge i j := by
  classical
  constructor
  · intro h
    by_contra separate
    obtain ⟨d,hd⟩ := exists_ne (0 : G)
    let q (v : V) := (if EqvGen edge i v then d else 0) + p v
    have good : Keeps edge p q := by
      rw [onComponents]
      intro a b path
      have same : EqvGen edge i a ↔ EqvGen edge i b :=
        ⟨fun g => .trans i a b g path,fun g => .trans i b a g (.symm a b path)⟩
      simp [q,same]
    have eq := (intervalIff p q i j).mp (h q good)
    exact hd (by simpa [q,EqvGen.refl,separate] using eq)
  · intro path q keep
    exact (intervalIff p q i j).mpr ((onComponents edge p q).mp keep i j path)

variable (step : S → A → S) (pitch : S → V → G) (s : S)

-- Mark two positions, run identical edits, compare their displacements.
def mark (z : S × V) (a : A) : S × V := (step z.1 a,z.2)

def moved (d : G) (z : S × V) : Prop := pitch z.1 z.2 - pitch s z.2 = d

private theorem runMark (w : List A) (i : V) :
    w.foldl (mark step) (s,i) = (w.foldl step s,i) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (step s a)

def FixedAt (w : List A) (i j : V) : Prop :=
  pitch (w.foldl step s) i - pitch (w.foldl step s) j = pitch s i - pitch s j

private theorem atWord (w : List A) (i j : V) :
    Dao.Core.Observation.ContextEq (moved pitch s)
      (w.foldl (mark step) (s,i)) (w.foldl (mark step) (s,j)) ↔ FixedAt step pitch s w i j := by
  rw [runMark,runMark]
  unfold FixedAt
  rw [intervalIff]
  simp only [Dao.Core.Observation.ContextEq,moved]
  exact ⟨fun h => ((h _).mp rfl).symm, fun eq _ => by rw [eq]⟩

theorem sameIffFixed (i j : V) :
    Same (mark step) (moved pitch s) (s,i) (s,j) ↔ ∀ w, FixedAt step pitch s w i j := by
  constructor
  · exact fun h w => (atWord step pitch s w i j).mp (fun q => h (w,q))
  · rintro h ⟨w,q⟩
    exact (atWord step pitch s w i j).mpr (h w) q

/-- At every stop we retain exact answers. The graph is recovered up to
connectivity, not up to the choice of its edges. -/
def Shows (w : List A) : Prop :=
  ∀ i j, (∀ a b, w = a ++ b → FixedAt step pitch s a i j) ↔ EqvGen edge i j

theorem performanceIff [Fintype V]
    (legal : ∀ w : List A, Keeps edge (pitch s) (pitch (w.foldl step s))) :
    (∀ u, ∃ v, Shows edge step pitch s (u ++ v)) ↔
      ((∀ i j, (∀ w, FixedAt step pitch s w i j) → EqvGen edge i j) ∧
       NoLoss (mark step) (moved pitch s) (fun i => (s,i))) := by
  have along (w : List A) (i j : V) :
      Along (mark step) (moved pitch s) w (s,i) (s,j) ↔
        ∀ a b, w = a ++ b → FixedAt step pitch s a i j :=
    ⟨fun h a b eq => (atWord step pitch s a i j).mp (h a b eq),
     fun h a b eq => (atWord step pitch s a i j).mpr (h a b eq)⟩
  have forced (i j : V) (path : EqvGen edge i j) : ∀ w, FixedAt step pitch s w i j := by
    intro w
    exact (intervalIff _ _ i j).mpr ((onComponents _ _ _).mp (legal w) i j path)
  rw [← extendEveryPrefixIff]
  constructor
  · intro finish
    constructor
    · obtain ⟨v,h⟩ := finish []
      exact fun i j never => (h i j).mp fun a _ _ => never a
    · intro u
      obtain ⟨v,h⟩ := finish u
      refine ⟨v,fun i j => ⟨fun g => ?_,fun g => sameAlong _ _ g _⟩⟩
      exact (sameIffFixed step pitch s i j).mpr
        (forced i j ((h i j).mp ((along _ i j).mp g)))
  · rintro ⟨enough,finish⟩ u
    obtain ⟨v,h⟩ := finish u
    refine ⟨v,fun i j => ⟨fun g => ?_,fun path a _ _ => forced i j path a⟩⟩
    exact enough i j ((sameIffFixed step pitch s i j).mp ((h i j).mp ((along _ i j).mpr g)))

end Music.Intervals
