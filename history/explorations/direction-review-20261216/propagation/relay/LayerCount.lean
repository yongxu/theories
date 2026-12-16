import CausalDepth
import Mathlib.Data.Nat.Find

/-! A minimal integer clock, intrinsic to the permitted batches.
Different event descriptions yield the same chain bounds. -/
namespace Intrinsic.System
noncomputable section
open scoped Classical
universe u v z
variable {S : Type u} {E : Type v} {F : Type z} {D : System S} {x y : S}

theorem Schedule.pad {n m : ℕ} (s : D.Schedule n x y) (le : n ≤ m) :
    D.Schedule m x y := by
  induction le with
  | refl => exact s
  | step _ ih => exact .extend ih (.idle _ _)

def depth (p : D.Reach x y) := Nat.find p.schedule

theorem depth_le (p : D.Reach x y) (n : ℕ) : depth p ≤ n ↔ D.Schedule n x y :=
  ⟨fun h => (Nat.find_spec p.schedule).pad h, Nat.find_min' p.schedule⟩

theorem Presentation.longer (P : D.Presentation E) (p : D.Reach x y) (n : ℕ) :
    n < depth p ↔ ∃ e, P.seen y e ∧ P.Deep x n e := by
  rw [← not_le,depth_le,P.depth_iff,and_iff_right p]
  push Not
  rfl

theorem Presentation.same_length (P : D.Presentation E) (Q : D.Presentation F)
    (p : D.Reach x y) (n : ℕ) :
    (∃ e, P.seen y e ∧ P.Deep x n e) ↔ (∃ f, Q.seen y f ∧ Q.Deep x n f) :=
  (P.longer p n).symm.trans (Q.longer p n)

end
end Intrinsic.System
