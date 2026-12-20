import Dao.Core.Kernel.Observation
import Dao.Core.Meta
import Dao.Analysis.Geometry.BaseNorm
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Probability.RationalStochastic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

/-!
# Exact `ℚ(√2, i)` Quantum Slice, Measurement Back-Action & Commutant Isolation (`Dao.Analysis.QuantumExactSlice`)

Rank-1 Mathlib exact-algebraic quantum substrate (`0 sorryAx`, standard axioms `[propext,
Classical.choice, Quot.sound]` only, domain-free) formalizing Wave 2 (`F6`) with zero floating-point
approximation:

1. **Exact Quadratic-Complex Field `QRoot2I` (`ℚ(√2, i)`) & Exact Matrices `QMat n`:**
   - Explicit 4-tuple `(a, b, c, d : ℚ)` representing `a + b * √2 + c * i + d * √2 * i`, together
     with exact conjugation, matrix multiplication, commutator `qMatCommutator`, partial trace
     `partialTraceEnvQ`, and injective embedding `toComplexInjective` into `ℂ` (via `irrational_sqrt_two`).
2. **Non-Commuting Observables & Measurement Back-Action (`对易 / 扰测`):**
   - `pauliXZNonCommuting` (`@[pillar P1 obstruction]`): `[X, Z] ≠ 0`.
   - `nonCommutingLudersDisturbs` (`@[pillar P1 obstruction]`): Lüders projection along `Z`
     destroys off-diagonal coherence on `plusState`, whereas `commutingLudersPreservesDiag`
     keeps diagonal commuting states unchanged.
3. **Type I Subalgebra Commutant Boundary (`换位`) & Local-Blind Drain:**
   - `commutantKrausPreservesLocalPartialTrace` (`@[pillar P1 construction]`): any 2-Kraus
     channel supported purely on the commutant `I_A ⊗ K_k` leaves `partialTraceEnvQ` invariant.
   - `commutantDrainBlindToLocalWitness` (`@[pillar P1 obstruction]`): a reset channel on the
     commutant drains the environment observable from `1` to `0` while keeping the local reduced
     state completely invariant.
4. **Bell CHSH `2√2` Holonomy, Sequential-Product Fixed Face (`序守`), & Petz Guardrail (`溯复`):**
   - `bellChshExactTwoRootTwo` (`@[pillar P3 obstruction]`): exact CHSH value `2√2` in both
     `QRoot2I` and `ℂ`, exceeding every classical local bound `2`.
   - `seqProdFixedFaceWitness` & `petzDephase2Witness`: exact sequential-product invariance on
     the surviving projector face and non-commuting Z-dephasing non-recovery witness.

Boundary note: this module covers finite-dimensional exact `ℚ(√2, i)` channels; infinite-dimensional
von Neumann Type III₁ factors and continuous relativistic quantum field nets remain outside this slice.
-/

namespace Dao.Analysis.Geometry.QuantumExactSlice

open scoped BigOperators
open Dao.Analysis.Geometry.BaseNorm
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Probability.RationalStochastic

/-! ## 1. Exact Field `QRoot2I` (`ℚ(√2, i)`) & Exact Matrices `QMat n` -/

/-- Exact element `a + b * √2 + c * i + d * √2 * i` in `ℚ(√2, i)` (zero floating point). -/
@[ext]
structure QRoot2I where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  deriving DecidableEq

namespace QRoot2I

def zero : QRoot2I := ⟨0, 0, 0, 0⟩
def one : QRoot2I := ⟨1, 0, 0, 0⟩
def ofRat (q : ℚ) : QRoot2I := ⟨q, 0, 0, 0⟩
def half : QRoot2I := ⟨1 / 2, 0, 0, 0⟩
def invSqrt2 : QRoot2I := ⟨0, 1 / 2, 0, 0⟩
def imagUnit : QRoot2I := ⟨0, 0, 1, 0⟩

def add (x y : QRoot2I) : QRoot2I :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

def neg (x : QRoot2I) : QRoot2I :=
  ⟨-x.a, -x.b, -x.c, -x.d⟩

def sub (x y : QRoot2I) : QRoot2I :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

def conj (x : QRoot2I) : QRoot2I :=
  ⟨x.a, x.b, -x.c, -x.d⟩

def mul (x y : QRoot2I) : QRoot2I :=
  ⟨x.a * y.a + 2 * (x.b * y.b) - x.c * y.c - 2 * (x.d * y.d),
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + x.c * y.a + 2 * (x.b * y.d) + 2 * (x.d * y.b),
   x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩

/-- Canonical embedding of `QRoot2I` into `ℂ`. -/
noncomputable def toComplex (x : QRoot2I) : ℂ :=
  ⟨(x.a : ℝ) + (x.b : ℝ) * √2, (x.c : ℝ) + (x.d : ℝ) * √2⟩

@[simp]
theorem toComplexZero : zero.toComplex = 0 := by
  apply Complex.ext <;> simp [toComplex, zero]

@[simp]
theorem toComplexOne : one.toComplex = 1 := by
  apply Complex.ext <;> simp [toComplex, one]

theorem toComplexAdd (x y : QRoot2I) :
    (add x y).toComplex = x.toComplex + y.toComplex := by
  apply Complex.ext <;> simp only [toComplex, add, Complex.add_re, Complex.add_im] <;> push_cast <;> ring

theorem toComplexNeg (x : QRoot2I) :
    (neg x).toComplex = -x.toComplex := by
  apply Complex.ext <;> simp only [toComplex, neg, Complex.neg_re, Complex.neg_im] <;> push_cast <;> ring

theorem toComplexSub (x y : QRoot2I) :
    (sub x y).toComplex = x.toComplex - y.toComplex := by
  apply Complex.ext <;> simp only [toComplex, sub, Complex.sub_re, Complex.sub_im] <;> push_cast <;> ring

theorem toComplexConj (x : QRoot2I) :
    (conj x).toComplex = starRingEnd ℂ x.toComplex := by
  apply Complex.ext
  · simp only [toComplex, conj, Complex.conj_re]
  · simp only [toComplex, conj, Complex.conj_im]; push_cast; ring

theorem toComplexMul (x y : QRoot2I) :
    (mul x y).toComplex = x.toComplex * y.toComplex := by
  have hSq : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [toComplex, mul, Complex.mul_re]
    push_cast
    ring_nf
    rw [hSq]
  · simp only [toComplex, mul, Complex.mul_im]
    push_cast
    ring_nf
    rw [hSq]

private theorem qLinearEqZero {p q : ℚ} (h : (p : ℝ) + (q : ℝ) * √2 = 0) :
    p = 0 ∧ q = 0 := by
  by_cases hq : q = 0
  · subst hq
    simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exfalso
    have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq
    have hSqrt : √2 = ((-p / q : ℚ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_neg]
      field_simp [hqR]
      linarith
    exact absurd hSqrt (irrational_sqrt_two.ne_rat (-p / q))

/-- `toComplex` is injective: equality in `ℂ` implies exact 4-tuple equality in `QRoot2I`. -/
theorem toComplexInjective {x y : QRoot2I} (h : x.toComplex = y.toComplex) : x = y := by
  have hRe := congrArg Complex.re h
  have hIm := congrArg Complex.im h
  simp only [toComplex] at hRe hIm
  have hSubRe : ((x.a - y.a : ℚ) : ℝ) + ((x.b - y.b : ℚ) : ℝ) * √2 = 0 := by
    push_cast
    linarith
  have hSubIm : ((x.c - y.c : ℚ) : ℝ) + ((x.d - y.d : ℚ) : ℝ) * √2 = 0 := by
    push_cast
    linarith
  obtain ⟨ha, hb⟩ := qLinearEqZero hSubRe
  obtain ⟨hc, hd⟩ := qLinearEqZero hSubIm
  ext
  · exact sub_eq_zero.mp ha
  · exact sub_eq_zero.mp hb
  · exact sub_eq_zero.mp hc
  · exact sub_eq_zero.mp hd

theorem addAssoc (x y z : QRoot2I) : add (add x y) z = add x (add y z) := by
  ext <;> simp only [add] <;> ring

theorem addComm (x y : QRoot2I) : add x y = add y x := by
  ext <;> simp only [add] <;> ring

theorem zeroAdd (x : QRoot2I) : add zero x = x := by
  ext <;> simp only [add, zero, zero_add]

theorem addZero (x : QRoot2I) : add x zero = x := by
  ext <;> simp only [add, zero, add_zero]

instance : Zero QRoot2I := ⟨zero⟩
instance : Add QRoot2I := ⟨add⟩

instance : AddCommMonoid QRoot2I where
  add := add
  add_assoc := addAssoc
  zero := zero
  zero_add := zeroAdd
  add_zero := addZero
  add_comm := addComm
  nsmul := nsmulRec

@[simp] theorem haddEqAdd (x y : QRoot2I) : x + y = add x y := rfl
@[simp] theorem zeroEqZero : (0 : QRoot2I) = zero := rfl
@[simp] theorem zeroMul (x : QRoot2I) : mul zero x = zero := by
  ext <;> simp only [mul, zero] <;> ring
@[simp] theorem mulZero (x : QRoot2I) : mul x zero = zero := by
  ext <;> simp only [mul, zero] <;> ring
@[simp] theorem oneMul (x : QRoot2I) : mul one x = x := by
  ext <;> simp only [mul, one] <;> ring
@[simp] theorem mulOne (x : QRoot2I) : mul x one = x := by
  ext <;> simp only [mul, one] <;> ring
@[simp] theorem conjZero : conj zero = zero := by ext <;> simp [conj, zero]
@[simp] theorem conjOne : conj one = one := by ext <;> simp [conj, one]

end QRoot2I

/-- Exact `n × n` matrix over `QRoot2I`. -/
abbrev QMat (n : ℕ) := Fin n → Fin n → QRoot2I

def qMatZero (n : ℕ) : QMat n := fun _ _ => QRoot2I.zero

def qMatId (n : ℕ) : QMat n := fun i j => if i = j then QRoot2I.one else QRoot2I.zero

def qMatAdd {n : ℕ} (A B : QMat n) : QMat n := fun i j => QRoot2I.add (A i j) (B i j)

def qMatSub {n : ℕ} (A B : QMat n) : QMat n := fun i j => QRoot2I.sub (A i j) (B i j)

def qMatScale {n : ℕ} (c : QRoot2I) (A : QMat n) : QMat n := fun i j => QRoot2I.mul c (A i j)

def qMatDagger {n : ℕ} (A : QMat n) : QMat n := fun i j => QRoot2I.conj (A j i)

def qMatSum {n : ℕ} (f : Fin n → QRoot2I) : QRoot2I :=
  ∑ k : Fin n, f k

private theorem toComplexSumFinset {n : ℕ} (s : Finset (Fin n)) (f : Fin n → QRoot2I) :
    (∑ k ∈ s, f k).toComplex = ∑ k ∈ s, (f k).toComplex := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact QRoot2I.toComplexZero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    exact QRoot2I.toComplexAdd (f a) (∑ k ∈ s, f k)

def qMatMul {n : ℕ} (A B : QMat n) : QMat n :=
  fun i j => qMatSum fun k => QRoot2I.mul (A i k) (B k j)

def qMatTrace {n : ℕ} (A : QMat n) : QRoot2I :=
  qMatSum fun i => A i i

def qMatCommutator {n : ℕ} (A B : QMat n) : QMat n :=
  qMatSub (qMatMul A B) (qMatMul B A)

noncomputable def toComplexMat {n : ℕ} (A : QMat n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (A i j).toComplex

theorem toComplexMatMul {n : ℕ} (A B : QMat n) :
    toComplexMat (qMatMul A B) = toComplexMat A * toComplexMat B := by
  ext i j
  simp only [toComplexMat, qMatMul, qMatSum, Matrix.mul_apply]
  rw [toComplexSumFinset]
  refine Finset.sum_congr rfl fun k _ => QRoot2I.toComplexMul (A i k) (B k j)

theorem toComplexMatTrace {n : ℕ} (A : QMat n) :
    (qMatTrace A).toComplex = Matrix.trace (toComplexMat A) := by
  simp only [qMatTrace, qMatSum, Matrix.trace, Matrix.diag, toComplexMat]
  exact toComplexSumFinset Finset.univ fun i => A i i

theorem toComplexMatCommutator {n : ℕ} (A B : QMat n) :
    toComplexMat (qMatCommutator A B) =
      toComplexMat A * toComplexMat B - toComplexMat B * toComplexMat A := by
  ext i j
  simp only [toComplexMat, qMatCommutator, qMatSub, Matrix.sub_apply, QRoot2I.toComplexSub,
    ← toComplexMatMul]

/-! ## 2. Non-Commuting Observables & Measurement Back-Action (`对易 / 扰测`) -/

def pauliX : QMat 2
  | 0, 1 => QRoot2I.one
  | 1, 0 => QRoot2I.one
  | _, _ => QRoot2I.zero

def pauliY : QMat 2
  | 0, 1 => QRoot2I.neg QRoot2I.imagUnit
  | 1, 0 => QRoot2I.imagUnit
  | _, _ => QRoot2I.zero

def pauliZ : QMat 2
  | 0, 0 => QRoot2I.one
  | 1, 1 => QRoot2I.neg QRoot2I.one
  | _, _ => QRoot2I.zero

def hadamardQ : QMat 2
  | 0, 0 => QRoot2I.invSqrt2
  | 0, 1 => QRoot2I.invSqrt2
  | 1, 0 => QRoot2I.invSqrt2
  | 1, 1 => QRoot2I.neg QRoot2I.invSqrt2

def projZ0 : QMat 2
  | 0, 0 => QRoot2I.one
  | _, _ => QRoot2I.zero

def projZ1 : QMat 2
  | 1, 1 => QRoot2I.one
  | _, _ => QRoot2I.zero

def plusState : QMat 2
  | _, _ => QRoot2I.half

def diagStateQ (p q : ℚ) : QMat 2
  | 0, 0 => QRoot2I.ofRat p
  | 1, 1 => QRoot2I.ofRat q
  | _, _ => QRoot2I.zero

/-- **`P1` Obstruction (`pauliXZNonCommuting`):**
Pauli `X` and `Z` do not commute in `QMat 2` (exact witness at `(0, 1)`). -/
@[pillar P1 obstruction]
theorem pauliXZNonCommuting : qMatCommutator pauliX pauliZ ≠ qMatZero 2 := by
  intro h
  have h01 := congrArg QRoot2I.a (congrFun (congrFun h 0) 1)
  simp only [qMatCommutator, qMatSub, qMatMul, qMatSum, qMatZero, Fin.sum_univ_two,
    pauliX, pauliZ, QRoot2I.haddEqAdd, QRoot2I.sub, QRoot2I.mul, QRoot2I.add, QRoot2I.neg,
    QRoot2I.one, QRoot2I.zero] at h01
  norm_num at h01

/-- Two-outcome Lüders projective measurement step `P₀ ρ P₀ + P₁ ρ P₁`. -/
def ludersStep2 (P₀ P₁ ρ : QMat 2) : QMat 2 :=
  qMatAdd (qMatMul (qMatMul P₀ ρ) P₀) (qMatMul (qMatMul P₁ ρ) P₁)

/-- **`P1` Obstruction (`nonCommutingLudersDisturbs`):**
measuring `Z` on the coherent `+` eigenstate strictly disturbs the state (measurement back-action
erases off-diagonal coherence, forcing a non-empty `WriteFootprint`). -/
@[pillar P1 obstruction]
theorem nonCommutingLudersDisturbs :
    ludersStep2 projZ0 projZ1 plusState ≠ plusState := by
  intro h
  have h01 := congrArg QRoot2I.a (congrFun (congrFun h 0) 1)
  simp only [ludersStep2, projZ0, projZ1, plusState, qMatAdd, qMatMul, qMatSum,
    Fin.sum_univ_two, QRoot2I.haddEqAdd, QRoot2I.add, QRoot2I.mul, QRoot2I.one, QRoot2I.half,
    QRoot2I.zero] at h01
  norm_num at h01

/-- Measuring `Z` on an already diagonal classical state induces zero disturbance (`WriteFootprint = ∅`). -/
theorem commutingLudersPreservesDiag (p q : ℚ) :
    ludersStep2 projZ0 projZ1 (diagStateQ p q) = diagStateQ p q := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [ludersStep2, projZ0, projZ1, diagStateQ, qMatAdd, qMatMul, qMatSum,
      Fin.sum_univ_two, QRoot2I.haddEqAdd, QRoot2I.ofRat, QRoot2I.one, QRoot2I.zero,
      QRoot2I.add, QRoot2I.mul]
     ext <;> norm_num)

/-! ## 3. Type I Subalgebra Commutant Boundary (`换位`) & Local-Blind Drain -/

/-- Embed local system-`A` matrix into `M₂(ℚ(√2, i)) ⊗ I_B` on `Fin 4`. -/
def embedLocalA (A : QMat 2) : QMat 4
  | 0, 0 => A 0 0 | 0, 2 => A 0 1
  | 1, 1 => A 0 0 | 1, 3 => A 0 1
  | 2, 0 => A 1 0 | 2, 2 => A 1 1
  | 3, 1 => A 1 0 | 3, 3 => A 1 1
  | _, _ => QRoot2I.zero

/-- Embed commutant environment-`B` matrix into `I_A ⊗ M₂(ℚ(√2, i))` on `Fin 4`. -/
def embedCommutantB (B : QMat 2) : QMat 4
  | 0, 0 => B 0 0 | 0, 1 => B 0 1
  | 1, 0 => B 1 0 | 1, 1 => B 1 1
  | 2, 2 => B 0 0 | 2, 3 => B 0 1
  | 3, 2 => B 1 0 | 3, 3 => B 1 1
  | _, _ => QRoot2I.zero

/-- Partial trace over environment subsystem `B` returning the `2 × 2` local state on `A`. -/
def partialTraceEnvQ (ρ : QMat 4) : QMat 2
  | 0, 0 => QRoot2I.add (ρ 0 0) (ρ 1 1)
  | 0, 1 => QRoot2I.add (ρ 0 2) (ρ 1 3)
  | 1, 0 => QRoot2I.add (ρ 2 0) (ρ 3 1)
  | 1, 1 => QRoot2I.add (ρ 2 2) (ρ 3 3)

/-- Apply a Kraus channel `∑_k K_k ρ K_k†` on `QMat 4`. -/
def applyKraus4 (ks : List (QMat 4)) (ρ : QMat 4) : QMat 4 :=
  ks.foldl (fun acc K => qMatAdd acc (qMatMul (qMatMul K ρ) (qMatDagger K))) (qMatZero 4)

/-- **`P1` Construction (`commutantKrausPreservesLocalPartialTrace`):**
every trace-preserving 2-Kraus channel supported purely in the commutant `I_A ⊗ K_k` preserves the
local reduced state `partialTraceEnvQ ρ` identically. -/
@[pillar P1 construction]
theorem commutantKrausPreservesLocalPartialTrace
    (K₀ K₁ : QMat 2)
    (hTP : qMatAdd (qMatMul (qMatDagger K₀) K₀) (qMatMul (qMatDagger K₁) K₁) = qMatId 2)
    (ρ : QMat 4) :
    partialTraceEnvQ (applyKraus4 [embedCommutantB K₀, embedCommutantB K₁] ρ) =
      partialTraceEnvQ ρ := by
  have h00 : (QRoot2I.add
      (qMatMul (qMatDagger K₀) K₀ 0 0)
      (qMatMul (qMatDagger K₁) K₁ 0 0)).toComplex = 1 := by
    have h := congrArg QRoot2I.toComplex (congrFun (congrFun hTP 0) 0)
    simpa [qMatAdd, qMatId] using h
  have h11 : (QRoot2I.add
      (qMatMul (qMatDagger K₀) K₀ 1 1)
      (qMatMul (qMatDagger K₁) K₁ 1 1)).toComplex = 1 := by
    have h := congrArg QRoot2I.toComplex (congrFun (congrFun hTP 1) 1)
    simpa [qMatAdd, qMatId] using h
  have h01 : (QRoot2I.add
      (qMatMul (qMatDagger K₀) K₀ 0 1)
      (qMatMul (qMatDagger K₁) K₁ 0 1)).toComplex = 0 := by
    have h := congrArg QRoot2I.toComplex (congrFun (congrFun hTP 0) 1)
    simpa [qMatAdd, qMatId] using h
  have h10 : (QRoot2I.add
      (qMatMul (qMatDagger K₀) K₀ 1 0)
      (qMatMul (qMatDagger K₁) K₁ 1 0)).toComplex = 0 := by
    have h := congrArg QRoot2I.toComplex (congrFun (congrFun hTP 1) 0)
    simpa [qMatAdd, qMatId] using h
  have h00' :
      (K₀ 0 0).toComplex * (starRingEnd ℂ (K₀ 0 0).toComplex) +
      (K₀ 1 0).toComplex * (starRingEnd ℂ (K₀ 1 0).toComplex) +
      (K₁ 0 0).toComplex * (starRingEnd ℂ (K₁ 0 0).toComplex) +
      (K₁ 1 0).toComplex * (starRingEnd ℂ (K₁ 1 0).toComplex) = 1 := by
    simp only [qMatMul, qMatDagger, qMatSum, Fin.sum_univ_two, QRoot2I.haddEqAdd,
      QRoot2I.toComplexAdd, QRoot2I.toComplexMul, QRoot2I.toComplexConj] at h00
    linear_combination h00
  have h11' :
      (K₀ 0 1).toComplex * (starRingEnd ℂ (K₀ 0 1).toComplex) +
      (K₀ 1 1).toComplex * (starRingEnd ℂ (K₀ 1 1).toComplex) +
      (K₁ 0 1).toComplex * (starRingEnd ℂ (K₁ 0 1).toComplex) +
      (K₁ 1 1).toComplex * (starRingEnd ℂ (K₁ 1 1).toComplex) = 1 := by
    simp only [qMatMul, qMatDagger, qMatSum, Fin.sum_univ_two, QRoot2I.haddEqAdd,
      QRoot2I.toComplexAdd, QRoot2I.toComplexMul, QRoot2I.toComplexConj] at h11
    linear_combination h11
  have h01' :
      (K₀ 0 1).toComplex * (starRingEnd ℂ (K₀ 0 0).toComplex) +
      (K₀ 1 1).toComplex * (starRingEnd ℂ (K₀ 1 0).toComplex) +
      (K₁ 0 1).toComplex * (starRingEnd ℂ (K₁ 0 0).toComplex) +
      (K₁ 1 1).toComplex * (starRingEnd ℂ (K₁ 1 0).toComplex) = 0 := by
    simp only [qMatMul, qMatDagger, qMatSum, Fin.sum_univ_two, QRoot2I.haddEqAdd,
      QRoot2I.toComplexAdd, QRoot2I.toComplexMul, QRoot2I.toComplexConj] at h01
    linear_combination h01
  have h10' :
      (K₀ 0 0).toComplex * (starRingEnd ℂ (K₀ 0 1).toComplex) +
      (K₀ 1 0).toComplex * (starRingEnd ℂ (K₀ 1 1).toComplex) +
      (K₁ 0 0).toComplex * (starRingEnd ℂ (K₁ 0 1).toComplex) +
      (K₁ 1 0).toComplex * (starRingEnd ℂ (K₁ 1 1).toComplex) = 0 := by
    simp only [qMatMul, qMatDagger, qMatSum, Fin.sum_univ_two, QRoot2I.haddEqAdd,
      QRoot2I.toComplexAdd, QRoot2I.toComplexMul, QRoot2I.toComplexConj] at h10
    linear_combination h10
  funext i j
  apply QRoot2I.toComplexInjective
  fin_cases i <;> fin_cases j <;>
    simp only [partialTraceEnvQ, applyKraus4, List.foldl, embedCommutantB,
      qMatZero, qMatAdd, qMatMul, qMatDagger, qMatSum, QRoot2I.haddEqAdd,
      QRoot2I.zeroMul, QRoot2I.mulZero, QRoot2I.zeroAdd, QRoot2I.addZero,
      QRoot2I.conjZero, QRoot2I.toComplexAdd,
      QRoot2I.toComplexMul, QRoot2I.toComplexConj, Fin.sum_univ_four]
  · linear_combination
      (ρ 0 0).toComplex * h00' + (ρ 0 1).toComplex * h10' +
      (ρ 1 0).toComplex * h01' + (ρ 1 1).toComplex * h11'
  · linear_combination
      (ρ 0 2).toComplex * h00' + (ρ 0 3).toComplex * h10' +
      (ρ 1 2).toComplex * h01' + (ρ 1 3).toComplex * h11'
  · linear_combination
      (ρ 2 0).toComplex * h00' + (ρ 2 1).toComplex * h10' +
      (ρ 3 0).toComplex * h01' + (ρ 3 1).toComplex * h11'
  · linear_combination
      (ρ 2 2).toComplex * h00' + (ρ 2 3).toComplex * h10' +
      (ρ 3 2).toComplex * h01' + (ρ 3 3).toComplex * h11'

/-- Environment reset Kraus operator `|0⟩⟨0|`. -/
def resetK0 : QMat 2 := projZ0

/-- Environment reset Kraus operator `|0⟩⟨1|`. -/
def resetK1 : QMat 2
  | 0, 1 => QRoot2I.one
  | _, _ => QRoot2I.zero

/-- Bipartite state `((1/2) I_A) ⊗ |1⟩⟨1|_B` in `QMat 4`. -/
def mixedAWithEnv1 : QMat 4
  | 1, 1 => QRoot2I.half
  | 3, 3 => QRoot2I.half
  | _, _ => QRoot2I.zero

/-- **`P1` Obstruction (`commutantDrainBlindToLocalWitness`):**
a commutant-only environment reset channel preserves the local reduced state `(1/2) I_A`
identically while draining the non-central environment witness observable `|1⟩⟨1|_B` from `1` to `0`. -/
@[pillar P1 obstruction]
theorem commutantDrainBlindToLocalWitness :
    let ch := applyKraus4 [embedCommutantB resetK0, embedCommutantB resetK1] mixedAWithEnv1
    partialTraceEnvQ ch = partialTraceEnvQ mixedAWithEnv1 ∧
    qMatTrace (qMatMul mixedAWithEnv1 (embedCommutantB projZ1)) = QRoot2I.one ∧
    qMatTrace (qMatMul ch (embedCommutantB projZ1)) = QRoot2I.zero := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [partialTraceEnvQ, applyKraus4, List.foldl,
        embedCommutantB, resetK0, resetK1, projZ0, mixedAWithEnv1, qMatZero, qMatAdd, qMatMul,
        qMatDagger, qMatSum, Fin.sum_univ_four, QRoot2I.haddEqAdd,
        QRoot2I.zeroMul, QRoot2I.mulZero, QRoot2I.zeroAdd, QRoot2I.addZero]
       ext <;> simp only [QRoot2I.mul, QRoot2I.conj, QRoot2I.one, QRoot2I.half, QRoot2I.zero] <;> norm_num)
  · simp only [qMatTrace, qMatSum, qMatMul, mixedAWithEnv1, embedCommutantB, projZ1,
      Fin.sum_univ_four, QRoot2I.haddEqAdd,
      QRoot2I.zeroMul, QRoot2I.zeroAdd, QRoot2I.addZero]
    ext <;> simp only [QRoot2I.add, QRoot2I.mul, QRoot2I.one, QRoot2I.half] <;> norm_num
  · simp only [qMatTrace, qMatSum, applyKraus4, List.foldl, embedCommutantB, resetK0, resetK1,
      projZ0, projZ1, mixedAWithEnv1, qMatZero, qMatAdd, qMatMul, qMatDagger,
      Fin.sum_univ_four, QRoot2I.haddEqAdd,
      QRoot2I.zeroMul, QRoot2I.mulZero, QRoot2I.conjZero, QRoot2I.zeroAdd, QRoot2I.addZero]

/-! ## 4. Bell CHSH `2√2` Holonomy, Sequential-Product Fixed Face (`序守`), & Petz Guardrail (`溯复`) -/

/-- Exact Bell singlet/maximally entangled state `|Φ⁺⟩⟨Φ⁺|` in `QMat 4`. -/
def bellPhiPlusQ : QMat 4
  | 0, 0 => QRoot2I.half
  | 0, 3 => QRoot2I.half
  | 3, 0 => QRoot2I.half
  | 3, 3 => QRoot2I.half
  | _, _ => QRoot2I.zero

private def tensor2 (A B : QMat 2) : QMat 4 := fun i j =>
  QRoot2I.mul
    (A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩)
    (B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩)

private def bObs0 : QMat 2 :=
  qMatScale QRoot2I.invSqrt2 (qMatAdd pauliZ pauliX)

private def bObs1 : QMat 2 :=
  qMatScale QRoot2I.invSqrt2 (qMatSub pauliZ pauliX)

/-- Exact CHSH Bell operator `Z⊗(Z+X)/√2 + Z⊗(Z-X)/√2 + X⊗(Z+X)/√2 - X⊗(Z-X)/√2` in `QMat 4`. -/
def chshOpQ : QMat 4 :=
  qMatAdd
    (qMatAdd (tensor2 pauliZ bObs0) (tensor2 pauliZ bObs1))
    (qMatSub (tensor2 pauliX bObs0) (tensor2 pauliX bObs1))

/-- **`P3` Obstruction (`bellChshExactTwoRootTwo`):**
`⟨Φ⁺, chshOpQ⟩ = 2√2` holds identically in exact `QRoot2I` and embeds to `2 * √2` in `ℂ`,
strictly violating every classical local-hidden-variable bound `≤ 2`. -/
@[pillar P3 obstruction]
theorem bellChshExactTwoRootTwo :
    qMatTrace (qMatMul bellPhiPlusQ chshOpQ) = ⟨0, 2, 0, 0⟩ ∧
    (qMatTrace (qMatMul bellPhiPlusQ chshOpQ)).toComplex = ((2 * √2 : ℝ) : ℂ) ∧
    (2 : ℝ) < 2 * √2 := by
  have hExact : qMatTrace (qMatMul bellPhiPlusQ chshOpQ) = ⟨0, 2, 0, 0⟩ := by
    simp only [qMatTrace, qMatSum, qMatMul, bellPhiPlusQ, chshOpQ, bObs0, bObs1, tensor2,
      qMatAdd, qMatSub, qMatScale, pauliZ, pauliX, Fin.sum_univ_four, QRoot2I.haddEqAdd,
      QRoot2I.add, QRoot2I.sub, QRoot2I.mul, QRoot2I.neg,
      QRoot2I.one, QRoot2I.half, QRoot2I.invSqrt2, QRoot2I.zero]
    ext <;> norm_num
  refine ⟨hExact, ?_, ?_⟩
  · rw [hExact]
    apply Complex.ext
    · simp [QRoot2I.toComplex]
    · simp [QRoot2I.toComplex]
  · have hSq : (2 : ℝ) < 2 * √2 := by
      have h1 : (1 : ℝ) < √2 := by
        rw [Real.lt_sqrt (by norm_num)]
        norm_num
      linarith
    exact hSq

/-- Heisenberg sequential-product iteration `√G Φ*(E) √G` on `QMat 2` (`序守`). -/
def seqProdStep2 (gSqrt phiDualE : QMat 2) : QMat 2 :=
  qMatMul (qMatMul gSqrt phiDualE) gSqrt

/-- Exact sequential-product fixed face witness on `projZ0`: `Tr(ρ₀ E) = 1` persists across `序守`. -/
theorem seqProdFixedFaceWitness :
    let G := projZ0
    let E0 := G
    let E1 := seqProdStep2 G (ludersStep2 projZ0 projZ1 E0)
    E1 = E0 ∧
    qMatTrace (qMatMul projZ0 E1) = QRoot2I.one := by
  refine ⟨?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;>
      simp only [seqProdStep2, ludersStep2, projZ0, projZ1, qMatAdd, qMatMul, qMatSum,
        Fin.sum_univ_two, QRoot2I.haddEqAdd,
        QRoot2I.zeroMul, QRoot2I.mulZero, QRoot2I.oneMul, QRoot2I.mulOne, QRoot2I.addZero]
  · simp only [qMatTrace, qMatSum, seqProdStep2, ludersStep2, projZ0, projZ1, qMatAdd, qMatMul,
      Fin.sum_univ_two, QRoot2I.haddEqAdd,
      QRoot2I.zeroMul, QRoot2I.mulZero, QRoot2I.oneMul, QRoot2I.mulOne, QRoot2I.addZero]

/-- Reference-dependent classical/diagonal Petz recovery on the Z-basis dephasing channel:
for maximally mixed reference `σ = (1/2) I`, `petzRecoverZ_I(τ) = Φ†(τ) = Φ(τ)`. -/
def petzRecoverZMaxMix (τ : QMat 2) : QMat 2 :=
  ludersStep2 projZ0 projZ1 τ

/-- Exact non-commuting Z-dephasing witness (`溯复` guardrail):
even after Petz recovery at maximally mixed reference, `plusState` loses off-diagonal coherence
`1/2` (`(0, 1)` residual ≠ `0`), justifying the engine guardrail blocking classical Pinsker–KL
transfer to non-commuting `CPTP`. -/
theorem petzDephase2Witness :
    let Φρ := ludersStep2 projZ0 projZ1 plusState
    let recovered := petzRecoverZMaxMix Φρ
    recovered = diagStateQ (1 / 2) (1 / 2) ∧
    qMatSub recovered plusState ≠ qMatZero 2 := by
  refine ⟨?_, ?_⟩
  · funext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [petzRecoverZMaxMix, ludersStep2, projZ0, projZ1, plusState, diagStateQ,
        qMatAdd, qMatMul, qMatSum, Fin.sum_univ_two, QRoot2I.haddEqAdd,
        QRoot2I.zeroMul, QRoot2I.mulZero, QRoot2I.oneMul, QRoot2I.mulOne,
        QRoot2I.zeroAdd, QRoot2I.addZero]
       try simp only [QRoot2I.half, QRoot2I.ofRat])
  · intro h
    have h01 := congrArg QRoot2I.a (congrFun (congrFun h 0) 1)
    simp only [petzRecoverZMaxMix, ludersStep2, projZ0, projZ1, plusState, qMatSub,
      qMatAdd, qMatMul, qMatSum, qMatZero, Fin.sum_univ_two, QRoot2I.haddEqAdd,
      QRoot2I.zeroMul, QRoot2I.mulZero, QRoot2I.oneMul,
      QRoot2I.zeroAdd, QRoot2I.addZero] at h01
    simp only [QRoot2I.sub, QRoot2I.half, QRoot2I.zero] at h01
    norm_num at h01

/-! ## 5. Environment Reset as a Local Partial-Trace Fiber Split (Merged `CommutantDrain`) -/

section FiberSplitBridge
open Dao.Core.Kernel.Observation

/-- 环境投影 `|1⟩⟨1|` 在联合态上的期望值为一。 -/
def envWitnessOne (ρ : QMat 4) : Prop :=
  qMatTrace (qMatMul ρ (embedCommutantB projZ1)) = QRoot2I.one

/-- 重置前后的联合态有相同的局部偏迹，只有重置前的态满足 `envWitnessOne`。 -/
theorem commutantDrainFiberSplit : FiberSplit partialTraceEnvQ envWitnessOne := by
  obtain ⟨hLocal, hBefore, hAfter⟩ := commutantDrainBlindToLocalWitness
  refine ⟨mixedAWithEnv1, _, hLocal.symm, hBefore, ?_⟩
  rw [envWitnessOne, hAfter]
  decide

/-- 任何只依赖局部偏迹的证书，都无法同时可靠且完备地判定环境投影的期望值为一。 -/
theorem commutantDrainNoLocalCert (cert : QMat 4 → Prop)
    (hLocal : Closed (fun ρ σ => partialTraceEnvQ ρ = partialTraceEnvQ σ) cert) :
    ¬ ((∀ ρ, envWitnessOne ρ → cert ρ) ∧ (∀ ρ, cert ρ → envWitnessOne ρ)) :=
  fiberSplitRefutesClosedCert commutantDrainFiberSplit cert hLocal

end FiberSplitBridge

end Dao.Analysis.Geometry.QuantumExactSlice
