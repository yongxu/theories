import AlgebraicCancellation.ArithmeticCircuits
import Mathlib.Tactic.LinearCombination
import Becoming.Kernel.FiniteCounting
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.GroupTheory.Perm.Sign

/-! Entrywise scaling, linear determinantal representations and restricted arithmetic models. -/
namespace AlgebraicCancellation
open Matrix
open scoped BigOperators Matrix

section Scaling
variable {R : Type*} [CommRing R]

theorem polya_sign_flip_works_n2 (X : Matrix (Fin 2) (Fin 2) R) :
    X.permanent = (hadamard !![1, -1; 1, 1] X).det := by
  rw [permanent_fin_two, det_fin_two]
  simp [hadamard_apply, mul_comm]

theorem polya_charTwo_escape [CharP R 2] {n : ℕ} (X : Matrix (Fin n) (Fin n) R) :
    X.permanent = (hadamard (allOnes n) X).det := by
  convert permanent_eq_det_of_charTwo X using 2
  ext i j
  simp [hadamard_apply, allOnes]

/-- Expand the unsigned sum by the row chosen in its first column. -/
theorem permanent_first_column {n : ℕ} (X : Matrix (Fin (n+1)) (Fin (n+1)) R) :
    X.permanent = ∑ i, X i 0 *
      (X.submatrix (fun j : Fin n => Equiv.swap 0 i j.succ) Fin.succ).permanent := by
  conv_lhs => rw [permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product,
    permanent, Finset.mul_sum, Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, submatrix_apply]

theorem permanent_fin_three (X : Matrix (Fin 3) (Fin 3) R) :
    X.permanent =
      X 0 0 * (X 1 1 * X 2 2 + X 2 1 * X 1 2) +
      X 1 0 * (X 0 1 * X 2 2 + X 2 1 * X 0 2) +
      X 2 0 * (X 1 1 * X 0 2 + X 0 1 * X 1 2) := by
  rw [permanent_first_column, Fin.sum_univ_three]
  simp only [permanent_fin_two, submatrix_apply]
  rfl

/-- A common scalar accounts for every frozen diagonal entry outside the three coordinates. -/
theorem polya_three_with_scalar (hR : (2 : R) ≠ 0) (s : R) (S : Matrix (Fin 3) (Fin 3) R) :
    ¬ ∀ X, X.permanent = s * (hadamard S X).det := by
  intro h
  have e0 : s * (S 0 0 * S 1 1 * S 2 2) = 1 := by
    have e := h (!![1, 0, 0; 0, 1, 0; 0, 0, 1])
    simp [permanent_fin_three, det_fin_three, hadamard_apply] at e
    linear_combination  -e
  have e1 : s * (S 0 0 * S 1 2 * S 2 1) = -1 := by
    have e := h (!![1, 0, 0; 0, 0, 1; 0, 1, 0])
    simp [permanent_fin_three, det_fin_three, hadamard_apply] at e
    linear_combination e
  have e2 : s * (S 0 1 * S 1 0 * S 2 2) = -1 := by
    have e := h (!![0, 1, 0; 1, 0, 0; 0, 0, 1])
    simp [permanent_fin_three, det_fin_three, hadamard_apply] at e
    linear_combination e
  have e3 : s * (S 0 1 * S 1 2 * S 2 0) = 1 := by
    have e := h (!![0, 1, 0; 0, 0, 1; 1, 0, 0])
    simp [permanent_fin_three, det_fin_three, hadamard_apply] at e
    linear_combination  -e
  have e4 : s * (S 0 2 * S 1 0 * S 2 1) = 1 := by
    have e := h (!![0, 0, 1; 1, 0, 0; 0, 1, 0])
    simp [permanent_fin_three, det_fin_three, hadamard_apply] at e
    linear_combination  -e
  have e5 : s * (S 0 2 * S 1 1 * S 2 0) = -1 := by
    have e := h (!![0, 0, 1; 0, 1, 0; 1, 0, 0])
    simp [permanent_fin_three, det_fin_three, hadamard_apply] at e
    linear_combination e
  apply hR
  have even := congrArg₂ (· * ·) (congrArg₂ (· * ·) e0 e3) e4
  have odd := congrArg₂ (· * ·) (congrArg₂ (· * ·) e1 e2) e5
  linear_combination odd - even

theorem polya_impossibility_n3 (hR : (2 : R) ≠ 0) :
    ¬ ∃ S : Matrix (Fin 3) (Fin 3) R, ∀ X, X.permanent = (hadamard S X).det := by
  rintro ⟨S, h⟩
  exact polya_three_with_scalar hR 1 S (by simpa using h)

/-- Adjoin a single isolated diagonal entry. -/
def border {n : ℕ} (d : R) (X : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n+1)) (Fin (n+1)) R :=
  Fin.cons (Fin.cons d 0) (fun i => Fin.cons 0 (X i))

theorem permanent_border {n : ℕ} (d : R) (X : Matrix (Fin n) (Fin n) R) :
    (border d X).permanent = d * X.permanent := by
  rw [permanent_first_column, Fin.sum_univ_succ]
  simp [border, Matrix.submatrix]
  rfl

theorem det_border {n : ℕ} (d : R) (X : Matrix (Fin n) (Fin n) R) :
    (border d X).det = d * X.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  simp [border, Matrix.submatrix]
  rfl

theorem hadamard_border {n : ℕ} (S : Matrix (Fin (n+1)) (Fin (n+1)) R)
    (X : Matrix (Fin n) (Fin n) R) :
    hadamard S (border 1 X) =
      border (S 0 0) (hadamard (S.submatrix Fin.succ Fin.succ) X) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [border, hadamard_apply]

theorem polya_impossibility_ge_three {n : ℕ} (hn : 3 ≤ n) (hR : (2 : R) ≠ 0) :
    ¬ ∃ S : Matrix (Fin n) (Fin n) R, ∀ X, X.permanent = (hadamard S X).det := by
  have obstruction (m : ℕ) (hm : 3 ≤ m) (s : R) (S : Matrix (Fin m) (Fin m) R) :
      ¬ ∀ X, X.permanent = s * (hadamard S X).det := by
    induction m, hm using Nat.le_induction generalizing s with
    | base => exact polya_three_with_scalar hR s S
    | succ m hm ih =>
      intro h
      apply ih (s * S 0 0) (S.submatrix Fin.succ Fin.succ)
      intro X
      simpa only [permanent_border, one_mul, hadamard_border, det_border, mul_assoc]
        using h (border 1 X)
  rintro ⟨S, h⟩
  exact obstruction n hn 1 S (by simpa using h)

def grenetMiddle (X : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, X 1 2, X 1 1; X 1 2, 0, X 1 0; X 1 1, X 1 0, 0]

def grenetIndex : (Fin 3 ⊕ (Fin 3 ⊕ Fin 1)) ≃ Fin 7 :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

/-- The two triples index the first chosen column and the last remaining column. -/
def grenetMatrix3 (X : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 7) (Fin 7) R :=
  let a : Matrix (Fin 1) (Fin 3) R := fun _ j => X 0 j
  let b : Matrix (Fin 3) (Fin 1) R := fun i _ => X 2 i
  (fromBlocks 1 (fromCols (grenetMiddle X) 0) (fromRows 0 a)
    (fromBlocks 1 b 0 (0 : Matrix (Fin 1) (Fin 1) R))).submatrix grenetIndex.symm grenetIndex.symm

def IsAffineMatrixMap {m n : ℕ} (L : Matrix (Fin n) (Fin n) R → Matrix (Fin m) (Fin m) R) : Prop :=
  ∀ a b, ∃ (c : R) (w : Fin n × Fin n → R), ∀ X, L X a b = c + ∑ p, w p * X p.1 p.2

theorem grenetMatrix3_isAffine : IsAffineMatrixMap (grenetMatrix3 (R := R)) := by
  classical
  intro a b
  have coord (p : Fin 3 × Fin 3) : ∃ (c : R) (w : Fin 3 × Fin 3 → R),
      ∀ X : Matrix (Fin 3) (Fin 3) R, X p.1 p.2 = c + ∑ q, w q * X q.1 q.2 := by
    refine ⟨0, fun q => if p = q then 1 else 0, ?_⟩
    intro X
    simp [ite_mul]
  have fixed (v : R) : ∃ (c : R) (w : Fin 3 × Fin 3 → R),
      ∀ X : Matrix (Fin 3) (Fin 3) R, v = c + ∑ q, w q * X q.1 q.2 :=
    ⟨v, fun _ => 0, by simp⟩
  obtain ⟨a, rfl⟩ := grenetIndex.surjective a
  obtain ⟨b, rfl⟩ := grenetIndex.surjective b
  rcases a with i | i | i <;> rcases b with j | j | j <;>
    simp only [grenetMatrix3, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂] <;>
    first | exact fixed _ | exact coord (0, j) | exact coord (2, i)
          | fin_cases i <;> fin_cases j <;> first | exact fixed _ | exact coord (1, 0)
                                                  | exact coord (1, 1) | exact coord (1, 2)

theorem grenet_det7_computes_perm3 (X : Matrix (Fin 3) (Fin 3) R) :
    (grenetMatrix3 X).det = X.permanent := by
  let a : Matrix (Fin 1) (Fin 3) R := fun _ j => X 0 j
  let b : Matrix (Fin 3) (Fin 1) R := fun i _ => X 2 i
  let L := grenetMiddle X
  have reduce : fromBlocks 1 b 0 (0 : Matrix (Fin 1) (Fin 1) R) -
      fromRows 0 a * fromCols L 0 = fromBlocks 1 b (-(a * L)) 0 := by
    rw [fromRows_mul_fromCols]
    ext i j
    cases i <;> cases j <;> simp
  unfold grenetMatrix3
  rw [det_submatrix_equiv_self, det_fromBlocks_one₁₁, reduce, det_fromBlocks_one₁₁]
  simp only [Matrix.neg_mul, zero_sub, neg_neg, det_unique]
  rw [permanent_fin_three]
  simp [Matrix.mul_apply, Fin.sum_univ_three, a, b, L, grenetMiddle]
  ring

end Scaling

/-! ## Monotone straight-line programs -/

noncomputable section
open MvPolynomial
open scoped BigOperators Pointwise

abbrev Exponent (n : ℕ) := (Fin n × Fin n) →₀ ℕ
abbrev Poly (n : ℕ) := MvPolynomial (Fin n × Fin n) ℕ

def permMonomial {n : ℕ} (σ : Equiv.Perm (Fin n)) : Exponent n :=
  Finsupp.equivFunOnFinite.symm (fun p => if σ p.1 = p.2 then 1 else 0)

def permPoly (n : ℕ) : Poly n := ∑ σ : Equiv.Perm (Fin n), monomial (permMonomial σ) 1

theorem permPoly_eq_matrix_permanent (n : ℕ) :
    (Matrix.of fun (i j : Fin n) => (MvPolynomial.X (i, j) : Poly n)).permanent = permPoly n := by
  classical
  unfold Matrix.permanent permPoly
  conv_rhs => rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))]
  apply Finset.sum_congr rfl
  intro σ _
  have exponent : permMonomial σ⁻¹ = ∑ j, Finsupp.single (σ j, j) 1 := by
    ext ⟨a, b⟩
    change (if σ.symm a = b then 1 else 0) = _
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single b]
    · simp only [Equiv.symm_apply_eq, Prod.ext_iff, and_true, show σ b = a ↔ a = σ b from eq_comm]
    · intro j _ hj
      simp [Prod.ext_iff, hj]
    · simp
  change _ = monomial (permMonomial σ⁻¹) 1
  rw [exponent, monomial_sum_one]
  rfl

variable {n : ℕ}

theorem perm_support (d : Exponent n) :
    d ∈ (permPoly n).support ↔ ∃ σ, permMonomial σ = d := by
  simp [permPoly, mem_support_iff, coeff_sum, not_forall]

def rowDegree (d : Exponent n) (i : Fin n) : ℕ := ∑ j, d (i,j)
def colDegree (d : Exponent n) (j : Fin n) : ℕ := ∑ i, d (i,j)
def monomialDegree (d : Exponent n) : ℕ := ∑ i, rowDegree d i

theorem rowDegree_add (a b : Exponent n) (i : Fin n) :
    rowDegree (a+b) i = rowDegree a i + rowDegree b i := by
  simp [rowDegree, Finset.sum_add_distrib]

theorem colDegree_add (a b : Exponent n) (i : Fin n) :
    colDegree (a+b) i = colDegree a i + colDegree b i := by
  simp [colDegree, Finset.sum_add_distrib]

theorem monomialDegree_add (a b : Exponent n) :
    monomialDegree (a+b) = monomialDegree a + monomialDegree b := by
  simp [monomialDegree, rowDegree_add, Finset.sum_add_distrib]

theorem rowDegree_perm (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    rowDegree (permMonomial σ) i = 1 := by simp [rowDegree, permMonomial]

theorem colDegree_perm (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    colDegree (permMonomial σ) j = 1 := by
  simp [colDegree, permMonomial, ← Equiv.eq_symm_apply]

theorem monomialDegree_var (p : Fin n × Fin n) : monomialDegree (Finsupp.single p 1) = 1 := by
  rcases p with ⟨r,c⟩
  simp [monomialDegree, rowDegree, Finsupp.single_apply, Prod.mk.injEq, ite_and]

/-- A context records the monomial contributed by the rest of one parse. All alternatives
at this register must survive when multiplied by that same context. -/
def Completes (P : Poly n) (t : Exponent n) : Prop :=
  ∀ d ∈ P.support, ∃ σ, d + t = permMonomial σ

def BalancedWitness (P : Poly n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ d ∈ P.support, ∃ t, Completes P t ∧ d + t = permMonomial σ ∧
    n/3 ≤ monomialDegree d ∧ monomialDegree d ≤ (2*n)/3

theorem supported_add {P Q : Poly n} {d : Exponent n} :
    d ∈ (P+Q).support ↔ d ∈ P.support ∨ d ∈ Q.support := by
  simp [mem_support_iff]
  tauto

theorem supported_product {P Q : Poly n} {a b : Exponent n}
    (ha : a ∈ P.support) (hb : b ∈ Q.support) : a+b ∈ (P*Q).support := by
  rw [mem_support_iff, coeff_mul]
  intro h
  have term := (Finset.sum_eq_zero_iff.mp h) (a,b) (Finset.mem_antidiagonal.mpr rfl)
  exact (Nat.mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb)) term

abbrev registers {k : ℕ} (p : Program ℕ (Fin n × Fin n) k) : Fin k → Poly n :=
  p.values MvPolynomial.C MvPolynomial.X

/-- A register has an outgoing edge to an actual multiplication instruction. -/
inductive FeedsProduct {R V : Type*} : {k : ℕ} → Program R V k → Fin k → Prop
  | left {k} (p : Program R V k) (i j : Fin k) : FeedsProduct (p.snoc (.mul i j)) i.succ
  | right {k} (p : Program R V k) (i j : Fin k) : FeedsProduct (p.snoc (.mul i j)) j.succ
  | carry {k} {p : Program R V k} {i : Fin k} (g : Gate R V k) (h : FeedsProduct p i) :
      FeedsProduct (p.snoc g) i.succ

theorem balanced_register (hn : 3 ≤ n) {k : ℕ} (p : Program ℕ (Fin n × Fin n) k)
    (i : Fin k) (σ : Equiv.Perm (Fin n)) (d t : Exponent n) (hd : d ∈ (registers p i).support)
    (ctx : Completes (registers p i) t) (whole : d+t = permMonomial σ)
    (large : (2*n)/3 < monomialDegree d) :
    ∃ j, FeedsProduct p j ∧ BalancedWitness (registers p j) σ := by
  induction p generalizing d t with
  | nil => exact i.elim0
  | @snoc k p g ih =>
    have liftOld {j : Fin k} (a t' : Exponent n) (ha : a ∈ (registers p j).support)
        (hc : Completes (registers p j) t') (he : a + t' = permMonomial σ)
        (hl : (2*n)/3 < monomialDegree a) :
        ∃ z, FeedsProduct (p.snoc g) z ∧ BalancedWitness (registers (p.snoc g) z) σ := by
      obtain ⟨z, edge, hz⟩ := ih j a t' ha hc he hl
      exact ⟨z.succ, .carry g edge, hz⟩
    have descend {j : Fin k} (edge : FeedsProduct (p.snoc g) j.succ)
        (a t' : Exponent n) (ha : a ∈ (registers p j).support)
        (hc : Completes (registers p j) t') (he : a + t' = permMonomial σ)
        (hl : n/3 ≤ monomialDegree a) :
        ∃ z, FeedsProduct (p.snoc g) z ∧ BalancedWitness (registers (p.snoc g) z) σ := by
      by_cases small : monomialDegree a ≤ (2*n)/3
      · exact ⟨j.succ, edge, a, ha, t', hc, he, hl, small⟩
      · exact liftOld a t' ha hc he (by omega)
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨j,h⟩
    · subst i
      cases g with
      | const c =>
        change d ∈ (MvPolynomial.C c : Poly n).support at hd
        rw [support_C] at hd
        split at hd
        · simp at hd
        · obtain rfl := Finset.mem_singleton.mp hd
          simp [monomialDegree, rowDegree] at large
      | var x =>
        change d ∈ (MvPolynomial.X x : Poly n).support at hd
        rw [support_X, Finset.mem_singleton] at hd
        rw [hd, monomialDegree_var] at large
        omega
      | add j l =>
        rcases supported_add.mp hd with hj | hl
        · exact liftOld d t hj (fun a ha => ctx a (supported_add.mpr (Or.inl ha))) whole large
        · exact liftOld d t hl (fun a ha => ctx a (supported_add.mpr (Or.inr ha))) whole large
      | mul j l =>
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp
          (MvPolynomial.support_mul (registers p j) (registers p l) hd)
        subst d
        rw [monomialDegree_add] at large
        by_cases bigA : n/3 ≤ monomialDegree a
        · apply descend (.left p j l) a (b+t) ha _ (by simpa [add_assoc] using whole) bigA
          intro x hx
          simpa [add_assoc] using ctx (x+b) (supported_product hx hb)
        · apply descend (.right p j l) b (a+t) hb _
            (by simpa [add_left_comm, add_assoc] using whole) (by omega)
          intro x hx
          simpa [add_left_comm, add_assoc] using ctx (a+x) (supported_product ha hx)
    · subst i
      exact liftOld d t hd ctx whole large

def rowSet (d : Exponent n) : Finset (Fin n) := Finset.univ.filter (fun i => rowDegree d i ≠ 0)
def colSet (d : Exponent n) : Finset (Fin n) := Finset.univ.filter (fun j => colDegree d j ≠ 0)

theorem mask_for_parse {d t : Exponent n} {σ : Equiv.Perm (Fin n)} (h : d+t = permMonomial σ) :
    (rowSet d).card = monomialDegree d ∧ ∀ i, i ∈ rowSet d ↔ σ i ∈ colSet d := by
  have entries (i j : Fin n) (hne : σ i ≠ j) : d (i,j) = 0 := by
    have eqn := DFunLike.congr_fun h (i,j)
    simpa [permMonomial, hne] using (Nat.le_trans (Nat.le_add_right (d (i,j)) (t (i,j))) eqn.le)
  have rd (i : Fin n) : rowDegree d i = d (i, σ i) :=
    Finset.sum_eq_single _ (fun j _ hj => entries i j hj.symm) (by simp)
  have cd (i : Fin n) : colDegree d (σ i) = d (i, σ i) :=
    Finset.sum_eq_single _ (fun j _ hj => entries j _ (fun e => hj (σ.injective e))) (by simp)
  constructor
  · rw [rowSet, Finset.card_filter, monomialDegree]
    apply Finset.sum_congr rfl
    intro i _
    have eqn := congrArg (fun z => rowDegree z i) h
    simp only [rowDegree_add, rowDegree_perm] at eqn
    split <;> omega
  · intro i
    simp [rowSet, colSet, rd, cd]

/-- A register that contributes in a fixed context is homogeneous in each row and column. -/
theorem active_register_degrees {P : Poly n} {t d e : Exponent n} (ctx : Completes P t)
    (hd : d ∈ P.support) (he : e ∈ P.support) (i : Fin n) :
    rowDegree d i = rowDegree e i ∧ colDegree d i = colDegree e i := by
  obtain ⟨σ,hs⟩ := ctx d hd
  obtain ⟨τ,ht⟩ := ctx e he
  constructor
  · have a := congrArg (rowDegree · i) hs
    have b := congrArg (rowDegree · i) ht
    simp only [rowDegree_add, rowDegree_perm] at a b
    omega
  · have a := congrArg (colDegree · i) hs
    have b := congrArg (colDegree · i) ht
    simp only [colDegree_add, colDegree_perm] at a b
    omega

theorem same_masks {P : Poly n} {t : Exponent n} (ctx : Completes P t) {d e : Exponent n}
    (hd : d ∈ P.support) (he : e ∈ P.support) : rowSet d = rowSet e ∧ colSet d = colSet e := by
  constructor
  · ext i
    simp [rowSet, (active_register_degrees ctx hd he i).1]
  · ext j
    simp [colSet, (active_register_degrees ctx hd he j).2]

/-- Count a finite injection by applying the kernel's bounded pigeonhole theorem to its ranks. -/
theorem finite_injection_bound {A B : Type*} [Fintype A] [Fintype B] (f : A → B)
    (inj : Function.Injective f) : Fintype.card A ≤ Fintype.card B := by
  by_contra! short
  let g (i : Fin (Fintype.card A)) := Fintype.equivFin B (f ((Fintype.equivFin A).symm i))
  let rank (i : ℕ) := if h : i < Fintype.card A then (g ⟨i,h⟩).val else 0
  obtain ⟨i,j,lt,le,eqn⟩ := Becoming.Kernel.FiniteCounting.nat_pigeonhole_bounded
    (Fintype.card B) rank (fun i hi => by
      simp [rank, show i < Fintype.card A by omega])
  have hi : i < Fintype.card A := by omega
  have hj : j < Fintype.card A := by omega
  have eqv : g ⟨i,hi⟩ = g ⟨j,hj⟩ := Fin.ext (by simpa [rank, hi, hj] using eqn)
  have := (Fintype.equivFin A).symm.injective (inj ((Fintype.equivFin B).injective eqv))
  exact lt.ne (congrArg Fin.val this)

theorem rectangle_card (A B : Finset (Fin n)) (s : Finset (Equiv.Perm (Fin n)))
    (nonempty : s.Nonempty) (matchSet : ∀ σ ∈ s, ∀ i, i ∈ A ↔ σ i ∈ B) :
    s.card ≤ A.card.factorial * (n - A.card).factorial := by
  classical
  let left (σ : s) : A ≃ B := σ.val.subtypeEquiv (matchSet σ.val σ.property)
  let right (σ : s) : (Aᶜ : Finset (Fin n)) ≃ (Bᶜ : Finset (Fin n)) :=
    σ.val.subtypeEquiv (fun i => by simpa using not_congr (matchSet σ.val σ.property i))
  have inj : Function.Injective (fun σ : s => (left σ, right σ)) := by
    intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ A
    · exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst h) ⟨i,hi⟩)
    · exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.snd h) ⟨i,Finset.mem_compl.mpr hi⟩)
  obtain ⟨σ,hσ⟩ := nonempty
  have bound := finite_injection_bound _ inj
  rw [Fintype.card_prod, Fintype.card_equiv (left ⟨σ,hσ⟩), Fintype.card_equiv (right ⟨σ,hσ⟩)] at bound
  simpa using bound

theorem balanced_choose {a k : ℕ} (lo : a ≤ k) (hi : k ≤ n - a) :
    n.choose a ≤ n.choose k := by
  have increasing {b : ℕ} (hab : a ≤ b) (hb : b ≤ n/2) : n.choose a ≤ n.choose b := by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  by_cases h : k ≤ n/2
  · exact increasing lo h
  · rw [← Nat.choose_symm (show k ≤ n by omega)]
    exact increasing (by omega) (by omega)

open Classical in
theorem balanced_register_capacity (P : Poly n) :
    let s := Finset.univ.filter (fun σ => BalancedWitness P σ)
    n.choose (n/3) * s.card ≤ n.factorial := by
  classical
  intro s
  by_cases h : s.Nonempty
  · obtain ⟨τ, hτ⟩ := h
    have inhabited : s.Nonempty := ⟨τ,hτ⟩
    obtain ⟨d, hd, t, _, whole, lo, hi⟩ := (Finset.mem_filter.mp hτ).2
    have card := (mask_for_parse whole).1
    have rect := rectangle_card (rowSet d) (colSet d) s inhabited (by
      intro σ hσ i
      obtain ⟨e, he, t', ctx, whole', _, _⟩ := (Finset.mem_filter.mp hσ).2
      obtain ⟨r,c⟩ := same_masks ctx hd he
      rw [r,c]
      exact (mask_for_parse whole').2 i)
    rw [card] at rect
    calc
      _ ≤ n.choose (monomialDegree d) * ((monomialDegree d).factorial * (n - monomialDegree d).factorial) :=
        Nat.mul_le_mul (balanced_choose lo (by omega)) rect
      _ = _ := by rw [← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem two_pow_le_choose {k : ℕ} (h : 2*k ≤ n) : 2^k ≤ n.choose k := by
  have central (m : ℕ) : 2^m ≤ (2*m).choose m := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ, show 2*(m+1) = (2*m+1)+1 by omega, Nat.choose_succ_succ]
      have a := Nat.choose_le_succ (2*m) m
      have b : (2*m+1).choose (m+1) = (2*m+1).choose m := Nat.choose_symm_of_eq_add (by omega)
      rw [b, Nat.mul_two]
      exact Nat.add_le_add (ih.trans a) (ih.trans a)
  exact (central k).trans (Nat.choose_le_choose k h)

/-- Every permutation must pass through a balanced register. One such register can rearrange
its chosen rows only within a fixed set of columns, even when other paths reuse it. -/
theorem jerrum_snir (hn : 3 ≤ n) (C : MonotoneArithDAG n)
    (h : C.evalWith MvPolynomial.C MvPolynomial.X = permPoly n) :
    n.choose (n/3) ≤ C.size ∧ 2^(n/3) ≤ C.size := by
  classical
  let s (j : Fin C.size) := Finset.univ.filter (BalancedWitness (registers C.code j))
  have allPerms : Finset.univ ⊆ Finset.univ.biUnion s := by
    intro σ _
    have root : registers C.code 0 = permPoly n := h
    obtain ⟨j,_,hj⟩ := balanced_register hn C.code 0 σ (permMonomial σ) 0
      (root ▸ (perm_support _).mpr ⟨σ,rfl⟩)
      (by intro d hd; rw [root] at hd; obtain ⟨τ,rfl⟩ := (perm_support _).mp hd; exact ⟨τ,add_zero _⟩)
      (add_zero _) (by simp [monomialDegree, rowDegree_perm]; omega)
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have count : n.factorial ≤ ∑ j, (s j).card := by
    simpa [Fintype.card_perm] using (Finset.card_le_card allPerms).trans (Finset.card_biUnion_le)
  have bound : n.choose (n/3) * n.factorial ≤ C.size * n.factorial := calc
    _ ≤ n.choose (n/3) * (∑ j, (s j).card) := Nat.mul_le_mul_left _ count
    _ = ∑ j, n.choose (n/3) * (s j).card := Finset.mul_sum ..
    _ ≤ ∑ _j : Fin C.size, n.factorial := Finset.sum_le_sum fun j _ => balanced_register_capacity _
    _ = _ := by simp
  have chooseBound := Nat.le_of_mul_le_mul_right bound n.factorial_pos
  exact ⟨chooseBound,(two_pow_le_choose (by omega : 2*(n/3) ≤ n)).trans chooseBound⟩

end

/-! ## Layered noncommutative branching programs -/

abbrev Letter (n : ℕ) := Fin n × Fin n
abbrev OrderedWord (n : ℕ) := Fin n → Letter n

structure NonCommABP (K : Type*) (n : ℕ) where
  width : Fin (n + 1) → ℕ
  source : width 0 = 1
  sink : width (Fin.last n) = 1
  edge (i : Fin n) : Letter n → Matrix (Fin (width i.castSucc)) (Fin (width i.succ)) K

namespace NonCommABP
variable {K : Type*} [Field K] {n : ℕ} (B : NonCommABP K n)

def forward (w : OrderedWord n) (k : Fin (n+1)) : Fin (B.width k) → K :=
  Fin.induction (motive := fun j => Fin (B.width j) → K) (fun _ => 1)
    (fun i prev q => ∑ p, prev p * B.edge i (w i) p q) k

def backward (w : OrderedWord n) (k : Fin (n+1)) : Fin (B.width k) → K :=
  Fin.reverseInduction (motive := fun j => Fin (B.width j) → K) (fun _ => 1)
    (fun i rest p => ∑ q, B.edge i (w i) p q * rest q) k

def coeff (w : OrderedWord n) : K := ∑ p, B.forward w (Fin.last n) p

theorem contract (w : OrderedWord n) (k : Fin (n+1)) :
    B.coeff w = ∑ p, B.forward w k p * B.backward w k p := by
  induction k using Fin.reverseInduction with
  | last => simp [coeff, backward]
  | cast i ih =>
    rw [ih]
    simp only [forward, Fin.induction_succ, backward, Fin.reverseInduction_castSucc,
      Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

theorem forward_congr {u v : OrderedWord n} (k : Fin (n+1))
    (h : ∀ i : Fin n, i.val < k.val → u i = v i) : B.forward u k = B.forward v k := by
  induction k using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have e := ih (fun r hr => h r (by simpa using Nat.lt_trans hr (Nat.lt_succ_self i.val)))
    have hi := h i (Nat.lt_succ_self _)
    change (fun q => ∑ p, B.forward u i.castSucc p * B.edge i (u i) p q) = _
    rw [e, hi]
    rfl

theorem backward_congr {u v : OrderedWord n} (k : Fin (n+1))
    (h : ∀ i : Fin n, k.val ≤ i.val → u i = v i) : B.backward u k = B.backward v k := by
  induction k using Fin.reverseInduction with
  | last => simp [backward]
  | cast i ih =>
    have e := ih (fun r hr => h r (Nat.le_trans (Nat.le_succ _) hr))
    have hi := h i (le_refl _)
    unfold backward at e ⊢
    simp only [Fin.reverseInduction_castSucc]
    rw [hi, e]

end NonCommABP

def splice {n : ℕ} (k : Fin (n+1)) (u v : OrderedWord n) (i : Fin n) : Letter n :=
  if i.val < k.val then u i else v i

/-- Each argument supplies a word. Only its prefix, respectively suffix, enters the matrix. -/
def hankel {K : Type*} {n : ℕ} {I J : Type*} (f : OrderedWord n → K)
    (k : Fin (n+1)) (u : I → OrderedWord n) (v : J → OrderedWord n) : Matrix I J K :=
  fun i j => f (splice k (u i) (v j))

theorem ncABP_hankel_factorizes {K : Type*} [Field K] {n : ℕ} (B : NonCommABP K n)
    (k : Fin (n+1)) {I J : Type*} (u : I → OrderedWord n) (v : J → OrderedWord n) :
    hankel B.coeff k u v = (Matrix.of (fun (i : I) (p : Fin (B.width k)) => B.forward (u i) k p)) *
      (Matrix.of (fun (p : Fin (B.width k)) (j : J) => B.backward (v j) k p)) := by
  ext i j
  rw [hankel, B.contract _ k]
  have hl := B.forward_congr (u := splice k (u i) (v j)) (v := u i) k
    (fun r hr => if_pos hr)
  have hr := B.backward_congr (u := splice k (u i) (v j)) (v := v j) k
    (fun r hr => if_neg (Nat.not_lt.mpr hr))
  rw [hl, hr]
  rfl

theorem ncABP_hankel_rank_le_width {K : Type*} [Field K] {n : ℕ} (B : NonCommABP K n)
    (k : Fin (n+1)) {I J : Type*} [Fintype I] [Fintype J]
    (u : I → OrderedWord n) (v : J → OrderedWord n) :
    (hankel B.coeff k u v).rank ≤ B.width k := by
  rw [ncABP_hankel_factorizes]
  apply (rank_mul_le_left _ _).trans
  simpa using rank_le_card_width
    (Matrix.of (fun (i : I) (p : Fin (B.width k)) => B.forward (u i) k p))

/-- The full degree cut has one row per length-`k` word and one column per
length-`n-k` word. The diagonal filler lies outside the part read by the splice. -/
def wordHankel {K : Type*} {n : ℕ} (f : OrderedWord n → K) (k : Fin (n+1)) :
    Matrix (Fin k.val → Letter n) (Fin (n-k.val) → Letter n) K :=
  hankel f k
    (fun u i => if h : i.val < k.val then u ⟨i.val,h⟩ else (i,i))
    (fun v i => if h : k.val ≤ i.val then v ⟨i.val-k.val,by omega⟩ else (i,i))

theorem full_word_hankel_rank_le_width {K : Type*} [Field K] {n : ℕ} (B : NonCommABP K n)
    (k : Fin (n+1)) : (wordHankel B.coeff k).rank ≤ B.width k :=
  ncABP_hankel_rank_le_width B k _ _

noncomputable section
variable {K : Type*} [Field K] {n : ℕ}

open Classical in
def orderedCoeff (χ : Equiv.Perm (Fin n) →* ℤˣ) (w : OrderedWord n) : K :=
  if h : (∀ i, (w i).1 = i) ∧ Function.Bijective (fun i => (w i).2) then
    ((χ (Equiv.ofBijective _ h.2) : ℤ) : K)
  else 0

def ncPerm (n : ℕ) : OrderedWord n → K := orderedCoeff 1
def ncDet (n : ℕ) : OrderedWord n → K := orderedCoeff Equiv.Perm.sign

abbrev Slice (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

def initialRows (k : Fin (n+1)) : Finset (Fin n) :=
  Finset.univ.map (Fin.castLEEmb (show k.val ≤ n by omega))

theorem mem_initialRows (k : Fin (n+1)) (i : Fin n) : i ∈ initialRows k ↔ i.val < k.val := by
  constructor
  · rintro h
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp h
    exact r.isLt
  · intro h
    exact Finset.mem_map.mpr ⟨⟨_, h⟩, Finset.mem_univ _, Fin.ext rfl⟩

def slicePerm (k : Fin (n+1)) (S : Slice n k.val) : Equiv.Perm (Fin n) :=
  (Equiv.Perm.exists_map_finset_eq (initialRows k) S.val (by simp [initialRows, S.property])).choose

theorem slicePerm_mem (k : Fin (n+1)) (S : Slice n k.val) (i : Fin n) :
    slicePerm k S i ∈ S.val ↔ i.val < k.val := by
  have e : (initialRows k).map (slicePerm k S).toEmbedding = S.val :=
    (Equiv.Perm.exists_map_finset_eq (initialRows k) S.val (by simp [initialRows, S.property])).choose_spec
  rw [← e, Finset.mem_map_equiv, Equiv.symm_apply_apply, mem_initialRows]

def sliceWord (k : Fin (n+1)) (S : Slice n k.val) : OrderedWord n :=
  fun i => (i, slicePerm k S i)

theorem splice_surjective_forces_eq (k : Fin (n+1)) (S T : Slice n k.val)
    (surj : Function.Surjective (fun i => (splice k (sliceWord k S) (sliceWord k T) i).2)) :
    S = T := by
  apply Subtype.ext
  symm
  apply Finset.eq_of_subset_of_card_le _ (S.property.trans T.property.symm).le
  intro y hy
  obtain ⟨i, rfl⟩ := surj y
  by_cases h : i.val < k.val
  · simpa [splice, sliceWord, h] using (slicePerm_mem k S i).mpr h
  · have := (slicePerm_mem k T i).mp (by simpa [splice, sliceWord, h] using hy)
    contradiction

theorem nisan_layer_width {χ : Equiv.Perm (Fin n) →* ℤˣ} (B : NonCommABP K n)
    (computes : B.coeff = orderedCoeff χ) (k : Fin (n+1)) : n.choose k.val ≤ B.width k := by
  classical
  let w := sliceWord k
  let d (S : Slice n k.val) : K := ((χ (slicePerm k S) : ℤ) : K)
  have hd (S) : d S ≠ 0 := by
    rcases Int.units_eq_one_or (χ (slicePerm k S)) with h | h <;> simp [d, h]
  have diag : hankel (orderedCoeff (K := K) χ) k w w = diagonal d := by
    ext S T
    by_cases e : S = T
    · subst T
      rw [diagonal_apply_eq]
      have same : splice k (w S) (w S) = w S := by ext i <;> simp [splice]
      simp only [hankel, same]
      rw [orderedCoeff, dif_pos ⟨fun _ => rfl, (slicePerm k S).bijective⟩]
      have e : Equiv.ofBijective (fun i => (w S i).2) (slicePerm k S).bijective = slicePerm k S := Equiv.ext (fun _ => rfl)
      rw [e]
    · rw [diagonal_apply_ne _ e]
      apply dif_neg
      intro h
      exact e (splice_surjective_forces_eq k S T h.2.2)
  have bound := ncABP_hankel_rank_le_width B k w w
  rw [computes, diag, rank_diagonal] at bound
  simpa [hd, Slice, Fintype.card_finset_len] using bound

theorem nisan_ncPerm_layer_width (B : NonCommABP K n) (h : B.coeff = ncPerm n)
    (k : Fin (n+1)) : n.choose k.val ≤ B.width k := nisan_layer_width B h k

theorem nisan_ncDet_layer_width (B : NonCommABP K n) (h : B.coeff = ncDet n)
    (k : Fin (n+1)) : n.choose k.val ≤ B.width k := nisan_layer_width B h k

theorem sum_width_ge {width : Fin (n+1) → ℕ} (h : ∀ k : Fin (n+1), n.choose k.val ≤ width k) :
    2 ^ n ≤ ∑ k, width k := by
  calc
    2 ^ n = ∑ k : Fin (n+1), n.choose k.val := by
      rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_choose]
    _ ≤ _ := Finset.sum_le_sum fun k _ => h k

theorem nisan_ncPerm_total_size (B : NonCommABP K n) (h : B.coeff = ncPerm n) :
    2 ^ n ≤ ∑ k, B.width k := sum_width_ge (nisan_ncPerm_layer_width B h)

theorem nisan_ncDet_total_size (B : NonCommABP K n) (h : B.coeff = ncDet n) :
    2 ^ n ≤ ∑ k, B.width k := sum_width_ge (nisan_ncDet_layer_width B h)

end

end AlgebraicCancellation
