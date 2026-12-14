import Output
import Contact
import Mathlib.GroupTheory.Perm.Basic

/-! Orientations are only a way to write transpositions. The observable
is their moved set. A meeting is exactly the old Contact operation. -/
namespace Release
open Equiv Matrix Finset
noncomputable section
variable {I V : Type*} [DecidableEq V]

abbrev Net (I V : Type*) := I → V × V

def op (s : Net I V) (i : I) : Perm V := swap (s i).1 (s i).2
def table (s : Net I V) : Matrix I V ℝ :=
  .of fun i x => if x = (s i).1 then 1 else if x = (s i).2 then 1 else 0

def Valid (s : Net I V) := ∀ i, (s i).1 ≠ (s i).2

theorem moved (s : Net I V) (ok : Valid s) (i : I) (x : V) :
    table s i x = if op s i x = x then 0 else 1 := by
  have ne := ok i
  simp only [table,of_apply,op,swap_apply_def]
  split_ifs <;> simp_all

variable [Fintype V]

theorem read (s : Net I V) (ok : Valid s) (u : V → ℝ) (i : I) :
    (table s *ᵥ u) i = u (s i).1 + u (s i).2 := by
  have row : ∀ x, table s i x * u x =
      (if x = (s i).1 then u x else 0) + (if x = (s i).2 then u x else 0) := by
    intro x
    by_cases a : x = (s i).1
    · simp [a,table,ok i]
    · by_cases b : x = (s i).2
      · simp [b,table,(ok i).symm]
      · simp [a,b,table]
  simp [mulVec,dotProduct,row,sum_add_distrib]

theorem pair_response (s : Net I V) (ok : Valid s) (i k : I) :
    Return.response (table s) i k =
      (table s k (s i).1 + table s k (s i).2) / 2 := by
  rw [Return.entry]
  exact congrArg (· / 2) (read s ok (table s k) i)

variable [DecidableEq I]

section
omit [Fintype V]

def meet (s : Net I V) (i j : I) : Net I V :=
  Function.update s i (op s j (s i).1, op s j (s i).2)

@[simp] theorem here (s : Net I V) (i j : I) :
    meet s i j i = (op s j (s i).1, op s j (s i).2) := Function.update_self ..

theorem away (s : Net I V) {k i : I} (h : k ≠ i) (j : I) :
    meet s i j k = s k := Function.update_of_ne h _ _

theorem Valid.meet_valid {s : Net I V} (v : Valid s) (i j : I) : Valid (meet s i j) := by
  intro k
  by_cases h : k = i
  · subst k; rw [here]; exact (op s j).injective.ne (v i)
  · rw [away s h]; exact v k

end

theorem only (s : Net I V) (i j : I) : SameElse (table s) (table (meet s i j)) i := by
  intro u k ne
  simp only [mulVec,dotProduct,table,of_apply,away s ne]

section
omit [Fintype V]

theorem contact (s : Net I V) (i j : I) :
    op (meet s i j) = Contact.update (op s) i (op s j) := by
  funext k
  by_cases e : k = i
  · subst k
    rw [Contact.update,Function.update_self,op,here]
    exact (swap_apply_apply (op s j) (s i).1 (s i).2)
  · rw [Contact.update,Function.update_of_ne e,op,away s e]; rfl

inductive Run (s : Net I V) : Nat → Net I V → Prop
  | start : Run s 0 s
  | step {n t} : Run s n t → (i j : I) → Run s (n+1) (meet t i j)

variable {s t : Net I V} {n : Nat}

theorem Run.valid (r : Run s n t) (ok : Valid s) : Valid t := by
  induction r with
  | start => exact ok
  | step _ i j ih => exact ih.meet_valid i j

theorem Run.reachable (r : Run s n t) : Contact.Reach (op s) (op t) := by
  induction r with
  | start => exact .start
  | step _ i j ih =>
    rw [contact]
    exact Contact.Reach.step ih i j (.inl rfl)

/-- A partition respected by all endpoints stays respected without being
mentioned in the encounter rule. This holds also for arbitrary labels. -/
def Respects {X : Type*} (s : Net I V) (f : V → X) :=
  ∀ i, f (s i).1 = f (s i).2

omit [DecidableEq I] in
theorem preserves {X : Type*} {f : V → X} (p : Respects s f) (j : I) (x : V) :
    f (op s j x) = f x := by
  simp only [op,swap_apply_def]
  split
  · next h => rw [h,p j]
  · split
    · next h => rw [h,p j]
    · rfl

theorem Run.respects {X : Type*} {f : V → X} (r : Run s n t) (p : Respects s f) :
    Respects t f := by
  induction r with
  | start => exact p
  | step _ i j ih =>
    intro k
    by_cases h : k = i
    · subst k; rw [here]; exact (preserves ih j _).trans ((ih i).trans (preserves ih j _).symm)
    · rw [away _ h]; exact ih k

end
end
end Release
