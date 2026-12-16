import PortDelivery
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-! Different encodings at both ends. Statements using budgets remain
meaningful even when a destination is unreachable. -/
namespace Relay
noncomputable section
open scoped Classical
universe u v w p q
variable {W : Type u} {I : Type v} {O : Type w} {X : Type p} {T : Type q}
  {S : Survey W I O} {A B C : Port S} {L : Lab W}

def Accessible (L : Lab W) (A B : Port S) := ∃ n, Delivers L n A B

def duration (h : Accessible L A B) : Nat := Nat.find h

theorem fastest (h : Accessible L A B) : Delivers L (duration h) A B :=
  Nat.find_spec h

theorem duration_le (h : Accessible L A B) {n : Nat} : duration h ≤ n ↔ Delivers L n A B :=
  ⟨(fastest h).mono,fun a => Nat.find_min' h a⟩

theorem duration_triangle (ab : Accessible L A B) (bc : Accessible L B C)
    (ac : Accessible L A C) : duration ac ≤ duration ab + duration bc :=
  (duration_le ac).mpr ((fastest ab).serial (fastest bc))

/-- A symmetry must transport complete implementations and local codes. -/
structure Rename (L : Lab W) where
  move : W ≃ W
  allowed : ∀ f, L f → L (move ∘ f ∘ move.symm)

namespace Rename
variable (R : Rename L)

def matchesPort (A B : Port S) := ∀ b x, A.atState b x ↔ B.atState b (R.move x)

theorem lift_run {n : Nat} {f : W → W} (p : Run L n f) :
    Run L n (R.move ∘ f ∘ R.move.symm) := by
  induction p with
  | empty =>
    have eq : (R.move ∘ id ∘ R.move.symm) = id := by funext x; simp
    rw [eq]
    exact .empty
  | rest _ ih => exact .rest ih
  | @next n f g _ a ih =>
    have eq : R.move ∘ (g ∘ f) ∘ R.move.symm =
        (R.move ∘ g ∘ R.move.symm) ∘ (R.move ∘ f ∘ R.move.symm) := by funext x; simp
    rw [eq]
    exact .next ih (R.allowed g a)

theorem transport {n : Nat} {A' B' : Port S} (a : R.matchesPort A A')
    (b : R.matchesPort B B') (r : Delivers L n A B) : Delivers L n A' B' := by
  obtain ⟨f,p,t⟩ := r
  refine ⟨_,R.lift_run p,?_⟩
  intro bit x h
  have k := (a bit (R.move.symm x)).mpr (by simpa)
  exact (b _ _).mp (t _ _ k)

end Rename

/-- Each location has a choice of encodings. The conversion is allowed
to use other locations too. It is the cost, not the support, that is
bounded. -/
def Uniform (L : Lab W) (P : X → T → Port S) :=
  ∃ c, ∀ x a b, Delivers L c (P x a) (P x b)

/-- The cross terms and zero separations are intentional. -/
def Comparable (L : Lab W) (P : X → T → Port S) :=
  ∃ c, ∀ x y a b a' b' n, Delivers L n (P x a) (P y b) →
    Delivers L (n+c) (P x a') (P y b')

variable {P : X → T → Port S}

theorem uniform_iff : Uniform L P ↔ Comparable L P := by
  constructor
  · rintro ⟨c,p⟩
    refine ⟨c+c,?_⟩
    intro x y a b a' b' n f
    exact (((p x a' a).serial f).serial (p y b b')).mono (by omega)
  · rintro ⟨c,p⟩
    refine ⟨c,fun x a b => ?_⟩
    simpa using p x x a a a b 0 (Delivers.stay L _)

theorem finite_converters [Fintype T] (x : X)
    (there : ∀ y, ∃ R : Rename L, ∀ a, R.matchesPort (P x a) (P y a))
    (localRoutes : ∀ a b, Accessible L (P x a) (P x b)) : Uniform L P := by
  let d := fun a b => duration (localRoutes a b)
  refine ⟨Finset.univ.sup (fun a => Finset.univ.sup (d a)),?_⟩
  intro y a b
  obtain ⟨R,h⟩ := there y
  have u := R.transport (h a) (h b) (fastest (localRoutes a b))
  exact u.mono ((Finset.le_sup (f := d a) (Finset.mem_univ b)).trans
    (Finset.le_sup (f := fun e => Finset.univ.sup (d e)) (Finset.mem_univ a)))

end
end Relay
