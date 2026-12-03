import Becoming.FieldElimination
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! Straight-line arithmetic with shared registers, and elementary cancellation identities. -/
namespace AlgebraicCancellation

/-- The register index counts backwards from the most recently emitted gate. -/
inductive Gate (R V : Type*) (k : ℕ)
  | const (r : R)
  | var (x : V)
  | add (i j : Fin k)
  | mul (i j : Fin k)

inductive Program (R V : Type*) : ℕ → Type _
  | nil : Program R V 0
  | snoc {k} (p : Program R V k) (g : Gate R V k) : Program R V (k + 1)

def Gate.eval {R V A : Type*} [Add A] [Mul A] {k} (c : R → A) (x : V → A)
    (v : Fin k → A) : Gate R V k → A
  | .const r => c r
  | .var i => x i
  | .add i j => v i + v j
  | .mul i j => v i * v j

def Program.values {R V A : Type*} [Add A] [Mul A] (c : R → A) (x : V → A) :
    {k : ℕ} → Program R V k → Fin k → A
  | _, .nil => Fin.elim0
  | _, .snoc p g =>
    let v := p.values c x
    Fin.cons (g.eval c x v) v

/-- A nonempty program outputs its last register. Earlier registers admit unlimited fan-out. -/
structure ArithDAG (R V : Type*) where
  {previous : ℕ}
  code : Program R V (previous + 1)

def ArithDAG.size {R V : Type*} (C : ArithDAG R V) : ℕ := C.previous + 1

def ArithDAG.evalWith {R V A : Type*} [Add A] [Mul A] (C : ArithDAG R V)
    (c : R → A) (x : V → A) : A := C.code.values c x 0

def ArithDAG.eval {R V : Type*} [Add R] [Mul R] (C : ArithDAG R V) (x : V → R) : R :=
  C.evalWith id x

abbrev MonotoneArithDAG (n : ℕ) := ArithDAG ℕ (Fin n × Fin n)

section Matrices
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_row_add_invariant (M : Matrix ι ι R) {i j : ι} (h : i ≠ j) (c : R) :
    (M.updateRow j (M j + c • M i)).det = M.det :=
  M.det_updateRow_add_smul_self h.symm c

theorem det_zero_of_two_rows_eq (M : Matrix ι ι R) {i j : ι}
    (h : i ≠ j) (e : M i = M j) : M.det = 0 := M.det_zero_of_row_eq h e

end Matrices

def allOnes {R : Type*} [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R := fun _ _ => 1

theorem perm_allOnes_eq_factorial {R : Type*} [CommSemiring R] (n : ℕ) :
    (allOnes (R := R) n).permanent = n.factorial := by
  simp [Matrix.permanent, allOnes, Fintype.card_perm]

theorem perm_allOnes_pos (n : ℕ) : 0 < (allOnes (R := ℕ) n).permanent :=
  (perm_allOnes_eq_factorial (R := ℕ) n).symm ▸ n.factorial_pos

section Matrices
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_allOnes_eq_zero (n : ℕ) (h : 2 ≤ n) : (allOnes (R := R) n).det = 0 :=
  det_zero_of_two_rows_eq _ (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (fun e => Nat.zero_ne_one (congrArg Fin.val e)) rfl

theorem permanent_eq_det_of_charTwo [CharP R 2] (M : Matrix ι ι R) : M.permanent = M.det := by
  unfold Matrix.permanent
  rw [Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, CharTwo.neg_eq]

theorem permanent_fin_two (X : Matrix (Fin 2) (Fin 2) R) :
    X.permanent = X 0 0 * X 1 1 + X 1 0 * X 0 1 := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  simp [Matrix.permanent, hu, Fin.prod_univ_two, hne]

/-- Off the two selected indices only the diagonal is available. -/
def twinRows (a b : ι) : Matrix ι ι R :=
  fun i j => if i = j ∨ (i = a ∧ j = b) ∨ (i = b ∧ j = a) then 1 else 0

theorem twinRows_permanent {a b : ι} (h : a ≠ b) : (twinRows (R := R) a b).permanent = 2 := by
  classical
  have hs : (1 : Equiv.Perm ι) ≠ Equiv.swap a b := by
    intro e
    exact h (by simpa using DFunLike.congr_fun e a)
  have characterize (σ : Equiv.Perm ι) :
      (∀ j, σ j = j ∨ σ j = a ∧ j = b ∨ σ j = b ∧ j = a) ↔
        σ = 1 ∨ σ = Equiv.swap a b := by
    constructor
    · intro hall
      have ha := hall a
      have hb := hall b
      by_cases e : σ a = a
      · left
        ext j
        have hj := hall j
        have inj := σ.injective
        simp only [Equiv.Perm.one_apply]
        grind
      · right
        ext j
        have hj := hall j
        have inj := σ.injective
        simp only [Equiv.swap_apply_def]
        grind
    · rintro (rfl | rfl) j
      · exact Or.inl rfl
      · simp only [Equiv.swap_apply_def]
        grind
  unfold Matrix.permanent
  calc
    _ = ∑ σ : Equiv.Perm ι, ((if σ = 1 then 1 else 0 : R) +
          (if σ = Equiv.swap a b then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro σ _
      by_cases good : σ = 1 ∨ σ = Equiv.swap a b
      · have hp : ∏ j, twinRows (R := R) a b (σ j) j = 1 :=
          Finset.prod_eq_one fun j _ => if_pos ((characterize σ).mpr good j)
        rw [hp]
        rcases good with rfl | rfl <;> simp [hs, Ne.symm hs]
      · obtain ⟨j, hj⟩ := not_forall.mp (fun P => good ((characterize σ).mp P))
        rw [Finset.prod_eq_zero (f := fun k => twinRows a b (σ k) k) (Finset.mem_univ j) (show twinRows (R := R) a b (σ j) j = 0 from if_neg hj)]
        rw [if_neg (show σ ≠ 1 from fun e => good (Or.inl e)), if_neg (show σ ≠ Equiv.swap a b from fun e => good (Or.inr e)), add_zero]
    _ = 2 := by simp [Finset.sum_add_distrib, one_add_one_eq_two]

theorem perm_not_row_add_invariant (n : ℕ) (hn : 2 ≤ n) (hR : (2 : R) ≠ 0) :
    let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    ∃ M : Matrix (Fin n) (Fin n) R, (M.updateRow b (M b + M a)).permanent ≠ M.permanent := by
  dsimp only
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by intro e; exact Nat.zero_ne_one (congrArg Fin.val e)
  let M := twinRows (R := R) a b
  have rows : M a = M b := by
    funext j
    simp only [M, twinRows]
    grind
  refine ⟨M, ?_⟩
  change (M.updateRow b (M b + M a)).permanent ≠ M.permanent
  rw [rows, ← two_smul R, Matrix.permanent_updateRow_smul, Matrix.updateRow_eq_self,
    twinRows_permanent hab, two_mul]
  exact fun e => hR (add_right_cancel (e.trans (zero_add _).symm))

end Matrices

open Becoming

theorem field_elimination_row_cancellation_bridge {F C : Type} (D : DiscreteField F)
    (xs : List C) (p r : DiscreteField.Row C F) (s : F) (v : C → F)
    (hp : D.value xs p v = p.rhs) :
    D.value xs (D.comb r p s) v = (D.comb r p s).rhs ↔ D.value xs r v = r.rhs := by
  rw [D.value_comb, hp]
  exact ⟨DiscreteField.add_cancel, fun h => congrArg (D.add · (D.mul s p.rhs)) h⟩

section Examples
variable {R : Type*} [CommRing R]

/-- Registers 0..3 hold the entries before the two diagonal products are formed. -/
def products2 : Program R (Fin 2 × Fin 2) 6 :=
  Program.nil |>.snoc (.var (0, 0)) |>.snoc (.var (1, 1)) |>.snoc (.var (1, 0))
    |>.snoc (.var (0, 1)) |>.snoc (.mul 3 2) |>.snoc (.mul 2 1)

def perm2_slp : ArithDAG R (Fin 2 × Fin 2) := ⟨products2.snoc (.add 1 0)⟩

def det2_slp : ArithDAG R (Fin 2 × Fin 2) :=
  ⟨products2 |>.snoc (.const (-1)) |>.snoc (.mul 0 1) |>.snoc (.add 3 0)⟩

theorem perm2_slp_eval (X : Matrix (Fin 2) (Fin 2) R) :
    perm2_slp.eval (Function.uncurry X) = X.permanent := by
  rw [permanent_fin_two]
  rfl

theorem det2_slp_eval (X : Matrix (Fin 2) (Fin 2) R) :
    det2_slp.eval (Function.uncurry X) = X.det := by
  rw [Matrix.det_fin_two]
  change X 0 0 * X 1 1 + -1 * (X 1 0 * X 0 1) = _
  ring

/-- First-row cofactor expansion, sharing the nine inputs and the sign register. -/
def det3_slp : ArithDAG R (Fin 3 × Fin 3) :=
  ⟨Program.nil
    |>.snoc (.var (0, 0)) |>.snoc (.var (0, 1)) |>.snoc (.var (0, 2))
    |>.snoc (.var (1, 0)) |>.snoc (.var (1, 1)) |>.snoc (.var (1, 2))
    |>.snoc (.var (2, 0)) |>.snoc (.var (2, 1)) |>.snoc (.var (2, 2))
    |>.snoc (.const (-1)) |>.snoc (.mul 5 1) |>.snoc (.mul 5 3)
    |>.snoc (.mul 2 0) |>.snoc (.add 2 0) |>.snoc (.mul 13 0)
    |>.snoc (.mul 9 8) |>.snoc (.mul 12 7) |>.snoc (.mul 7 0)
    |>.snoc (.add 2 0) |>.snoc (.mul 17 0) |>.snoc (.mul 16 12)
    |>.snoc (.mul 16 14) |>.snoc (.mul 12 0) |>.snoc (.add 2 0)
    |>.snoc (.mul 21 0) |>.snoc (.add 10 5) |>.snoc (.add 0 1)
  ⟩

theorem det3_slp_eval (X : Matrix (Fin 3) (Fin 3) R) :
    det3_slp.eval (Function.uncurry X) = X.det := by
  rw [Matrix.det_fin_three]
  change X 0 0 * (X 1 1 * X 2 2 + -1 * (X 1 2 * X 2 1)) +
    X 0 1 * (X 1 2 * X 2 0 + -1 * (X 1 0 * X 2 2)) +
    X 0 2 * (X 1 0 * X 2 1 + -1 * (X 1 1 * X 2 0)) = _
  ring

end Examples
end AlgebraicCancellation
