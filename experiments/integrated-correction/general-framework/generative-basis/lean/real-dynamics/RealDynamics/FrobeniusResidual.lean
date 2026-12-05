import RealDynamics.OperationalDichotomy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Explicit Euclidean Geometry & Matrix Frobenius Residual Dynamics (`RealDynamics.FrobeniusResidual`)

Consolidated Layer-2 Euclidean/Frobenius geometry from `NonStationarySGDTracking` Part 1 and
`PassThrough.ContinualWeightFlow` §1:
- `eucDot`, `eucSqNorm`, `eucNorm`, Cauchy–Schwarz (`abs_eucDot_le_mul_eucNorm`), and triangle
  inequalities (`eucNorm_add_le`, `eucNorm_sub_le`).
- Matrix Frobenius norms (`frobNorm`), flattened parameter stacks (`unflattenStack`,
  `flattenStack`), `Real.sqrt L` Cauchy–Schwarz bound (`sum_frobNorm_le_sqrt_mul_eucNorm`),
  and nonlinear `1`-Lipschitz residual stack floor (`nonlinStack_passthrough_uniform_floor`).

What is not proved here (Rule 2): moving-target SGD weight-flow trajectories and stochastic
tracking certificates live in `ConstructiveSynthesis.NonStationarySGDTracking` and
`ConstructiveSynthesis.ContinualWeightFlowBridge`.
-/

namespace PassThrough

open scoped BigOperators
open Classical

/-! ## Part 1: Explicit Euclidean Inner Product & Norm on `Fin d → ℝ` -/

/-- Explicit Euclidean inner product on `Fin d → ℝ`. -/
def eucDot {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, x i * y i

/-- Squared Euclidean norm `∑ i, (x i)^2` on `Fin d → ℝ`. -/
def eucSqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  eucDot x x

/-- Explicit Euclidean `ℓ₂` norm `√(∑ i, (x i)^2)` on `Fin d → ℝ`. -/
noncomputable def eucNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  Real.sqrt (eucSqNorm x)

theorem eucDot_comm {d : ℕ} (x y : Fin d → ℝ) :
    eucDot x y = eucDot y x := by
  unfold eucDot
  exact Finset.sum_congr rfl fun i _ => mul_comm (x i) (y i)

theorem eucDot_zero_left {d : ℕ} (y : Fin d → ℝ) :
    eucDot 0 y = 0 := by
  simp [eucDot]

theorem eucDot_zero_right {d : ℕ} (x : Fin d → ℝ) :
    eucDot x 0 = 0 := by
  simp [eucDot]

theorem eucDot_add_left {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot (x + y) z = eucDot x z + eucDot y z := by
  unfold eucDot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [add_mul]

theorem eucDot_add_right {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot x (y + z) = eucDot x y + eucDot x z := by
  rw [eucDot_comm, eucDot_add_left, eucDot_comm y x, eucDot_comm z x]

theorem eucDot_sub_left {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot (x - y) z = eucDot x z - eucDot y z := by
  unfold eucDot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sub_mul]

theorem eucDot_sub_right {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot x (y - z) = eucDot x y - eucDot x z := by
  rw [eucDot_comm, eucDot_sub_left, eucDot_comm y x, eucDot_comm z x]

theorem eucDot_neg_left {d : ℕ} (x y : Fin d → ℝ) :
    eucDot (-x) y = -eucDot x y := by
  unfold eucDot
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem eucDot_neg_right {d : ℕ} (x y : Fin d → ℝ) :
    eucDot x (-y) = -eucDot x y := by
  rw [eucDot_comm, eucDot_neg_left, eucDot_comm]

theorem eucDot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    eucDot (c • x) y = c * eucDot x y := by
  unfold eucDot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_assoc]

theorem eucDot_smul_right {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    eucDot x (c • y) = c * eucDot x y := by
  rw [eucDot_comm, eucDot_smul_left, eucDot_comm]

theorem eucSqNorm_nonneg {d : ℕ} (x : Fin d → ℝ) :
    0 ≤ eucSqNorm x := by
  unfold eucSqNorm eucDot
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem eucSqNorm_zero {d : ℕ} :
    eucSqNorm (0 : Fin d → ℝ) = 0 := by
  simp [eucSqNorm, eucDot]

theorem eucSqNorm_neg {d : ℕ} (x : Fin d → ℝ) :
    eucSqNorm (-x) = eucSqNorm x := by
  unfold eucSqNorm
  rw [eucDot_neg_left, eucDot_neg_right, neg_neg]

theorem eucSqNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    eucSqNorm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    unfold eucSqNorm eucDot at h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x i)).mp h
    funext i
    exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))
  · rintro rfl
    exact eucSqNorm_zero

theorem eucSqNorm_add {d : ℕ} (x y : Fin d → ℝ) :
    eucSqNorm (x + y) = eucSqNorm x + 2 * eucDot x y + eucSqNorm y := by
  unfold eucSqNorm
  rw [eucDot_add_left, eucDot_add_right, eucDot_add_right, eucDot_comm y x]
  ring

theorem eucSqNorm_sub {d : ℕ} (x y : Fin d → ℝ) :
    eucSqNorm (x - y) = eucSqNorm x - 2 * eucDot x y + eucSqNorm y := by
  unfold eucSqNorm
  rw [eucDot_sub_left, eucDot_sub_right, eucDot_sub_right, eucDot_comm y x]
  ring

theorem eucSqNorm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    eucSqNorm (c • x) = c ^ 2 * eucSqNorm x := by
  unfold eucSqNorm
  rw [eucDot_smul_left, eucDot_smul_right]
  ring

theorem eucNorm_nonneg {d : ℕ} (x : Fin d → ℝ) :
    0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

theorem eucNorm_sq {d : ℕ} (x : Fin d → ℝ) :
    (eucNorm x) ^ 2 = eucSqNorm x :=
  Real.sq_sqrt (eucSqNorm_nonneg x)

theorem eucNorm_zero {d : ℕ} :
    eucNorm (0 : Fin d → ℝ) = 0 := by
  simp [eucNorm, eucSqNorm_zero]

theorem eucNorm_neg {d : ℕ} (x : Fin d → ℝ) :
    eucNorm (-x) = eucNorm x := by
  simp [eucNorm, eucSqNorm_neg]

theorem eucNorm_sub_comm {d : ℕ} (x y : Fin d → ℝ) :
    eucNorm (x - y) = eucNorm (y - x) := by
  have h : x - y = -(y - x) := by
    funext i
    simp only [Pi.sub_apply, Pi.neg_apply]
    ring
  rw [h, eucNorm_neg]

theorem eucNorm_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    eucNorm (c • x) = |c| * eucNorm x := by
  unfold eucNorm
  rw [eucSqNorm_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem eucNorm_eq_zero_iff {d : ℕ} (x : Fin d → ℝ) :
    eucNorm x = 0 ↔ x = 0 := by
  unfold eucNorm
  rw [Real.sqrt_eq_zero (eucSqNorm_nonneg x)]
  exact eucSqNorm_eq_zero_iff x

theorem eucNorm_pos_of_ne_zero {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < eucNorm x :=
  lt_of_le_of_ne (eucNorm_nonneg x) fun h => hx ((eucNorm_eq_zero_iff x).mp h.symm)

theorem eucNorm_fin1 (x : Fin 1 → ℝ) :
    eucNorm x = |x 0| := by
  unfold eucNorm eucSqNorm eucDot
  simp [← sq, Real.sqrt_sq_eq_abs]

/-- Quadratic-discriminant form of Cauchy–Schwarz: `(eucDot x y)^2 ≤ eucSqNorm x * eucSqNorm y`. -/
theorem eucDot_sq_le_mul_eucSqNorm {d : ℕ} (x y : Fin d → ℝ) :
    (eucDot x y) ^ 2 ≤ eucSqNorm x * eucSqNorm y := by
  rcases eq_or_lt_of_le (eucSqNorm_nonneg y) with hy0 | hypos
  · have hy : y = 0 := (eucSqNorm_eq_zero_iff y).mp hy0.symm
    rw [hy, eucDot_zero_right, eucSqNorm_zero]
    norm_num
  · let t : ℝ := -(eucDot x y) / eucSqNorm y
    have hnn : 0 ≤ eucSqNorm (x + t • y) := eucSqNorm_nonneg (x + t • y)
    rw [eucSqNorm_add, eucDot_smul_right, eucSqNorm_smul] at hnn
    have hmul : 0 ≤ eucSqNorm y *
        (eucSqNorm x + 2 * (t * eucDot x y) + t ^ 2 * eucSqNorm y) :=
      mul_nonneg hypos.le hnn
    have halg : eucSqNorm y *
        (eucSqNorm x + 2 * (t * eucDot x y) + t ^ 2 * eucSqNorm y) =
        eucSqNorm x * eucSqNorm y - (eucDot x y) ^ 2 := by
      simp only [t]
      field_simp [hypos.ne']
      ring
    linarith

/-- **Euclidean Cauchy–Schwarz inequality:** `|eucDot x y| ≤ eucNorm x * eucNorm y`. -/
theorem abs_eucDot_le_mul_eucNorm {d : ℕ} (x y : Fin d → ℝ) :
    |eucDot x y| ≤ eucNorm x * eucNorm y := by
  have hsq := eucDot_sq_le_mul_eucSqNorm x y
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (eucSqNorm_nonneg x)] at hsqrt
  exact hsqrt

theorem eucDot_le_mul_eucNorm {d : ℕ} (x y : Fin d → ℝ) :
    eucDot x y ≤ eucNorm x * eucNorm y :=
  le_trans (le_abs_self (eucDot x y)) (abs_eucDot_le_mul_eucNorm x y)

/-- **Euclidean triangle inequality:** `eucNorm (x + y) ≤ eucNorm x + eucNorm y`. -/
theorem eucNorm_add_le {d : ℕ} (x y : Fin d → ℝ) :
    eucNorm (x + y) ≤ eucNorm x + eucNorm y := by
  have hsum_nn : 0 ≤ eucNorm x + eucNorm y := add_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y)
  have hsq : eucSqNorm (x + y) ≤ (eucNorm x + eucNorm y) ^ 2 := by
    rw [eucSqNorm_add]
    have hcs := eucDot_le_mul_eucNorm x y
    have hx := eucNorm_sq x
    have hy := eucNorm_sq y
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hsum_nn] at hsqrt
  exact hsqrt

/-- Subtraction form of the Euclidean triangle inequality. -/
theorem eucNorm_sub_le {d : ℕ} (x y : Fin d → ℝ) :
    eucNorm (x - y) ≤ eucNorm x + eucNorm y := by
  have h : x - y = x + (-y) := sub_eq_add_neg x y
  rw [h, ← eucNorm_neg y]
  exact eucNorm_add_le x (-y)


/-! ## Section 1: Matrix Frobenius Geometry, Flattened Stacks, & Nonlinear Residual Bridge -/

/-- Row `i` of a matrix `W : Fin d → Fin d → ℝ`. -/
def matRow {d : ℕ} (W : Fin d → Fin d → ℝ) (i : Fin d) : Fin d → ℝ :=
  fun j => W i j

/-- Squared Frobenius norm `∑ i, ∑ j, (W i j)^2`. -/
def frobSqNorm {d : ℕ} (W : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, eucSqNorm (matRow W i)

/-- Frobenius norm `√(∑ i, ∑ j, (W i j)^2)`. -/
noncomputable def frobNorm {d : ℕ} (W : Fin d → Fin d → ℝ) : ℝ :=
  Real.sqrt (frobSqNorm W)

/-- Matrix-vector product `(W *ᵥ x) i = eucDot (W i) x`. -/
def matVec {d : ℕ} (W : Fin d → Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i => eucDot (matRow W i) x

/-- Pointwise `1`-Lipschitz activation condition on `ℝ`. -/
def IsUnitLip (σ : ℝ → ℝ) : Prop :=
  ∀ u v : ℝ, |σ u - σ v| ≤ |u - v|

/-- Nonlinear residual branch `x ↦ fun i => σ ((matVec W x) i + b i)`. -/
def nonlinBranch {d : ℕ} (σ : ℝ → ℝ) (W : Fin d → Fin d → ℝ) (b x : Fin d → ℝ) :
    Fin d → ℝ :=
  fun i => σ (matVec W x i + b i)

/-- Nonlinear residual depth-`L` layer evaluator applied sequentially to vector parameters `w`. -/
def unflattenEquiv (L d : ℕ) : (Fin L × (Fin d × Fin d)) ≃ Fin (L * (d * d)) :=
  (Equiv.prodCongrRight fun _ => finProdFinEquiv).trans finProdFinEquiv

/-- Unflatten a parameter vector `w : Fin (L * (d * d)) → ℝ` into `L` matrices of size `d × d`. -/
def unflattenStack {L d : ℕ} (w : Fin (L * (d * d)) → ℝ) (k : Fin L) : Fin d → Fin d → ℝ :=
  fun i j => w (unflattenEquiv L d (k, (i, j)))

/-- Flatten `L` matrices of size `d × d` back into `Fin (L * (d * d)) → ℝ`. -/
def flattenStack {L d : ℕ} (W : Fin L → Fin d → Fin d → ℝ) : Fin (L * (d * d)) → ℝ :=
  fun idx =>
    let p := (unflattenEquiv L d).symm idx
    W p.1 p.2.1 p.2.2

theorem unflatten_flattenStack {L d : ℕ} (W : Fin L → Fin d → Fin d → ℝ) (k : Fin L) :
    unflattenStack (flattenStack W) k = W k := by
  funext i j
  simp [unflattenStack, flattenStack]

theorem flatten_unflattenStack {L d : ℕ} (w : Fin (L * (d * d)) → ℝ) :
    flattenStack (unflattenStack w) = w := by
  funext idx
  simp [flattenStack, unflattenStack]

theorem unflattenStack_add {L d : ℕ} (u v : Fin (L * (d * d)) → ℝ) (k : Fin L) :
    unflattenStack (u + v) k = fun i j => unflattenStack u k i j + unflattenStack v k i j :=
  rfl

theorem unflattenStack_sub {L d : ℕ} (u v : Fin (L * (d * d)) → ℝ) (k : Fin L) :
    unflattenStack (u - v) k = fun i j => unflattenStack u k i j - unflattenStack v k i j :=
  rfl

theorem frobSqNorm_nonneg {d : ℕ} (W : Fin d → Fin d → ℝ) :
    0 ≤ frobSqNorm W :=
  Finset.sum_nonneg fun i _ => eucSqNorm_nonneg (matRow W i)

theorem frobNorm_nonneg {d : ℕ} (W : Fin d → Fin d → ℝ) :
    0 ≤ frobNorm W :=
  Real.sqrt_nonneg _

theorem frobNorm_sq {d : ℕ} (W : Fin d → Fin d → ℝ) :
    (frobNorm W) ^ 2 = frobSqNorm W :=
  Real.sq_sqrt (frobSqNorm_nonneg W)

theorem frobNorm_zero {d : ℕ} :
    frobNorm (fun _ _ : Fin d => (0 : ℝ)) = 0 := by
  unfold frobNorm frobSqNorm matRow eucSqNorm eucDot
  simp

theorem frobNorm_eq_zero_iff {d : ℕ} (W : Fin d → Fin d → ℝ) :
    frobNorm W = 0 ↔ W = fun _ _ => 0 := by
  unfold frobNorm frobSqNorm
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg fun i _ => eucSqNorm_nonneg (matRow W i)),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => eucSqNorm_nonneg (matRow W i))]
  constructor
  · intro h
    funext i j
    have hi : matRow W i = 0 := (eucSqNorm_eq_zero_iff (matRow W i)).mp (h i (Finset.mem_univ i))
    exact congrFun hi j
  · rintro rfl i _
    exact eucSqNorm_zero

/-- Flatten a matrix into `Fin (d * d) → ℝ` so matrix Frobenius norms and projections reuse `Fin (d * d) → ℝ`. -/
def matToVec {d : ℕ} (M : Fin d → Fin d → ℝ) : Fin (d * d) → ℝ :=
  fun idx => M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

theorem eucNorm_matToVec_eq_frobNorm {d : ℕ} (M : Fin d → Fin d → ℝ) :
    eucNorm (matToVec M) = frobNorm M := by
  unfold eucNorm frobNorm frobSqNorm eucSqNorm eucDot matRow matToVec
  congr 1
  have hSum :
      ∑ i : Fin d, ∑ j : Fin d, M i j * M i j =
        ∑ p : Fin d × Fin d, M p.1 p.2 * M p.1 p.2 :=
    (Fintype.sum_prod_type fun p : Fin d × Fin d => M p.1 p.2 * M p.1 p.2).symm
  symm
  rw [hSum]
  exact Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin d × Fin d => M p.1 p.2 * M p.1 p.2)
    (fun idx : Fin (d * d) =>
      M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 *
        M (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)
    fun p => by simp

theorem frobNorm_add_le {d : ℕ} (A B : Fin d → Fin d → ℝ) :
    frobNorm (fun i j => A i j + B i j) ≤ frobNorm A + frobNorm B := by
  have hsum : matToVec (fun i j => A i j + B i j) = matToVec A + matToVec B := rfl
  rw [← eucNorm_matToVec_eq_frobNorm (fun i j => A i j + B i j),
    ← eucNorm_matToVec_eq_frobNorm A, ← eucNorm_matToVec_eq_frobNorm B, hsum]
  exact eucNorm_add_le (matToVec A) (matToVec B)

theorem frobNorm_sub_le {d : ℕ} (A B : Fin d → Fin d → ℝ) :
    frobNorm (fun i j => A i j - B i j) ≤ frobNorm A + frobNorm B := by
  have hneg : frobNorm (fun i j => -B i j) = frobNorm B := by
    unfold frobNorm frobSqNorm matRow eucSqNorm eucDot
    simp [mul_neg, neg_mul, neg_neg]
  have h := frobNorm_add_le A (fun i j => -B i j)
  rw [hneg] at h
  simpa [sub_eq_add_neg] using h

theorem matVec_sub {d : ℕ} (W : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) :
    matVec W x - matVec W y = matVec W (x - y) := by
  funext i
  simp [matVec, eucDot_sub_right]

theorem matVec_eucNorm_le_frobNorm_mul {d : ℕ} (W : Fin d → Fin d → ℝ) (x : Fin d → ℝ) :
    eucNorm (matVec W x) ≤ frobNorm W * eucNorm x := by
  have hsq : eucSqNorm (matVec W x) ≤ frobSqNorm W * eucSqNorm x := by
    unfold eucSqNorm eucDot matVec frobSqNorm
    calc
      ∑ i : Fin d, eucDot (matRow W i) x * eucDot (matRow W i) x
          = ∑ i : Fin d, (eucDot (matRow W i) x) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_; ring
      _ ≤ ∑ i : Fin d, eucSqNorm (matRow W i) * eucSqNorm x := by
            refine Finset.sum_le_sum fun i _ => eucDot_sq_le_mul_eucSqNorm (matRow W i) x
      _ = (∑ i : Fin d, eucSqNorm (matRow W i)) * eucSqNorm x := (Finset.sum_mul _ _ _).symm
  have hmul_nn : 0 ≤ frobNorm W * eucNorm x := mul_nonneg (frobNorm_nonneg W) (eucNorm_nonneg x)
  have hsq_le : (eucNorm (matVec W x)) ^ 2 ≤ (frobNorm W * eucNorm x) ^ 2 := by
    rw [eucNorm_sq, mul_pow, frobNorm_sq, eucNorm_sq]
    exact hsq
  have habs : |eucNorm (matVec W x)| ≤ |frobNorm W * eucNorm x| := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (eucNorm_nonneg _), abs_of_nonneg hmul_nn] at habs

theorem nonlinBranch_eucLip {d : ℕ} {σ : ℝ → ℝ} (hσ : IsUnitLip σ)
    (W : Fin d → Fin d → ℝ) (b x y : Fin d → ℝ) :
    eucNorm (nonlinBranch σ W b x - nonlinBranch σ W b y) ≤ frobNorm W * eucNorm (x - y) := by
  have hcomp : ∀ i : Fin d,
      ((nonlinBranch σ W b x - nonlinBranch σ W b y) i) ^ 2 ≤ (matVec W (x - y) i) ^ 2 := by
    intro i
    simp only [Pi.sub_apply, nonlinBranch]
    have hL : |σ (matVec W x i + b i) - σ (matVec W y i + b i)| ≤
        |(matVec W x i + b i) - (matVec W y i + b i)| := hσ _ _
    have hdiff : (matVec W x i + b i) - (matVec W y i + b i) = matVec W (x - y) i := by
      have hm := congrFun (matVec_sub W x y) i
      simp only [Pi.sub_apply] at hm
      linarith
    rw [hdiff] at hL
    exact sq_le_sq.mpr hL
  have hsq : eucSqNorm (nonlinBranch σ W b x - nonlinBranch σ W b y) ≤ eucSqNorm (matVec W (x - y)) := by
    unfold eucSqNorm eucDot
    refine Finset.sum_le_sum fun i _ => ?_
    simpa [← sq] using hcomp i
  have hnorm : eucNorm (nonlinBranch σ W b x - nonlinBranch σ W b y) ≤ eucNorm (matVec W (x - y)) :=
    Real.sqrt_le_sqrt hsq
  exact le_trans hnorm (matVec_eucNorm_le_frobNorm_mul W (x - y))

theorem eucSqNorm_eq_sum_frobSqNorm {L d : ℕ} (w : Fin (L * (d * d)) → ℝ) :
    eucSqNorm w = ∑ k : Fin L, frobSqNorm (unflattenStack w k) := by
  unfold eucSqNorm eucDot
  have hEq :
      ∑ idx : Fin (L * (d * d)), w idx * w idx =
        ∑ p : Fin L × (Fin d × Fin d),
          w (unflattenEquiv L d p) * w (unflattenEquiv L d p) :=
    (Fintype.sum_equiv (unflattenEquiv L d)
      (fun p => w (unflattenEquiv L d p) * w (unflattenEquiv L d p))
      (fun idx => w idx * w idx)
      fun _ => rfl).symm
  rw [hEq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- Cauchy–Schwarz depth bound: `∑ k, frobNorm (W_k) ≤ √L * eucNorm w`. -/
theorem sum_frobNorm_le_sqrt_mul_eucNorm {L d : ℕ} (w : Fin (L * (d * d)) → ℝ) :
    (∑ k : Fin L, frobNorm (unflattenStack w k)) ≤ Real.sqrt L * eucNorm w := by
  let norms : Fin L → ℝ := fun k => frobNorm (unflattenStack w k)
  let ones : Fin L → ℝ := fun _ => 1
  have hCS : eucDot ones norms ≤ eucNorm ones * eucNorm norms := eucDot_le_mul_eucNorm ones norms
  have hdot : eucDot ones norms = ∑ k : Fin L, frobNorm (unflattenStack w k) := by
    unfold eucDot ones norms
    simp
  have hones : eucNorm ones = Real.sqrt L := by
    unfold eucNorm eucSqNorm eucDot ones
    simp
  have hnorms : eucNorm norms = eucNorm w := by
    unfold eucNorm
    congr 1
    rw [eucSqNorm_eq_sum_frobSqNorm w]
    unfold eucSqNorm eucDot norms
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sq, frobNorm_sq (unflattenStack w k)]
  rw [hdot, hones, hnorms] at hCS
  exact hCS

/-- Tracking-radius perturbation bound on flattened depth-`L` stacks:
`∑ k, frobNorm (W_k) ≤ ∑ k, frobNorm (WStar_k) + √L * eucNorm (w - wStar)`. -/
theorem sum_frobNorm_le_add_sqrt_mul_eucNorm {L d : ℕ} (w wStar : Fin (L * (d * d)) → ℝ) :
    (∑ k : Fin L, frobNorm (unflattenStack w k)) ≤
      (∑ k : Fin L, frobNorm (unflattenStack wStar k)) + Real.sqrt L * eucNorm (w - wStar) := by
  have h1 : ∀ k : Fin L,
      frobNorm (unflattenStack w k) ≤
        frobNorm (unflattenStack wStar k) + frobNorm (unflattenStack (w - wStar) k) := by
    intro k
    have heq : unflattenStack w k =
        fun i j => unflattenStack wStar k i j + unflattenStack (w - wStar) k i j := by
      funext i j
      simp [unflattenStack, Pi.sub_apply]
    have htri := frobNorm_add_le (unflattenStack wStar k) (unflattenStack (w - wStar) k)
    simpa [← heq] using htri
  have hsum :
      (∑ k : Fin L, frobNorm (unflattenStack w k)) ≤
        (∑ k : Fin L, frobNorm (unflattenStack wStar k)) +
          (∑ k : Fin L, frobNorm (unflattenStack (w - wStar) k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => h1 k
  exact le_trans hsum (add_le_add (le_refl _) (sum_frobNorm_le_sqrt_mul_eucNorm (w - wStar)))

/-- Isometry between `(Fin d → ℝ)` with `eucNorm` and Mathlib `EuclideanSpace ℝ (Fin d)`. -/
theorem eucSpace_norm_eq_eucNorm {d : ℕ} (x : Fin d → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ = eucNorm x := by
  have hsq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ ^ 2 = eucSqNorm x := by
    rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin d => ℝ) (WithLp.toLp 2 x)]
    unfold eucSqNorm eucDot
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, sq]
  rw [← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))), hsq]
  rfl

/-- Construct a `PassThrough.ResidualVecLayer` on `EuclideanSpace ℝ (Fin d)` for one residual block. -/
noncomputable def nonlinResidualLayer {d : ℕ} {σ : ℝ → ℝ} (hσ : IsUnitLip σ)
    (W : Fin d → Fin d → ℝ) (hW : frobNorm W ≤ 1) (b : Fin d → ℝ) :
    ResidualVecLayer (EuclideanSpace ℝ (Fin d)) where
  branch := fun v => WithLp.toLp 2 (nonlinBranch σ W b (WithLp.ofLp v))
  beta := frobNorm W
  beta_nonneg := frobNorm_nonneg W
  beta_le_one := hW
  lip := fun u v => by
    have heq : (WithLp.toLp 2 (nonlinBranch σ W b (WithLp.ofLp u)) : EuclideanSpace ℝ (Fin d)) -
        WithLp.toLp 2 (nonlinBranch σ W b (WithLp.ofLp v)) =
        WithLp.toLp 2 (nonlinBranch σ W b (WithLp.ofLp u) - nonlinBranch σ W b (WithLp.ofLp v)) := rfl
    have hdiff : (WithLp.toLp 2 (WithLp.ofLp u - WithLp.ofLp v) : EuclideanSpace ℝ (Fin d)) = u - v := rfl
    rw [heq, eucSpace_norm_eq_eucNorm, ← hdiff, eucSpace_norm_eq_eucNorm (WithLp.ofLp u - WithLp.ofLp v)]
    exact nonlinBranch_eucLip hσ W b (WithLp.ofLp u) (WithLp.ofLp v)

/-- Sequential `Fin L` nonlinear residual evaluation: `h_{k+1} = h_k + σ(W_k h_k + b_k)`. -/
def applyNonlinStackAux {L d : ℕ} (σ : ℝ → ℝ) (w : Fin (L * (d * d)) → ℝ)
    (b : Fin L → Fin d → ℝ) : ℕ → (Fin d → ℝ) → (Fin d → ℝ)
  | 0, x => x
  | k + 1, x =>
      if hk : k < L then
        let h := applyNonlinStackAux σ w b k x
        fun i => h i + nonlinBranch σ (unflattenStack w ⟨k, hk⟩) (b ⟨k, hk⟩) h i
      else
        applyNonlinStackAux σ w b k x

/-- Output of the `L`-layer nonlinear residual stack `h_L(x)` for flattened weights `w`. -/
def applyNonlinStack {L d : ℕ} (σ : ℝ → ℝ) (w : Fin (L * (d * d)) → ℝ)
    (b : Fin L → Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  applyNonlinStackAux σ w b L x

/-- Exact helper equating `applyNonlinStackAux` with `PassThrough.applyVecStack` over a `Fin L` slice. -/
noncomputable def nonlinLayersFrom {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsUnitLip σ)
    (w : Fin (L * (d * d)) → ℝ) (hW : ∀ k : Fin L, frobNorm (unflattenStack w k) ≤ 1)
    (b : Fin L → Fin d → ℝ) :
    (m : ℕ) → m ≤ L → List (ResidualVecLayer (EuclideanSpace ℝ (Fin d)))
  | 0, _ => []
  | m + 1, hm =>
      nonlinLayersFrom hσ w hW b m (Nat.le_of_lt hm) ++
        [nonlinResidualLayer hσ (unflattenStack w ⟨m, hm⟩) (hW ⟨m, hm⟩) (b ⟨m, hm⟩)]

theorem applyVecStack_append {E : Type*} [SeminormedAddCommGroup E] :
    ∀ (l1 l2 : List (ResidualVecLayer E)) (x : E),
      applyVecStack (l1 ++ l2) x = applyVecStack l2 (applyVecStack l1 x)
  | [], _, _ => rfl
  | l :: rest, l2, x => applyVecStack_append rest l2 (residualVecMap l.branch x)

theorem nonlinLayersFrom_beta_sum {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsUnitLip σ)
    (w : Fin (L * (d * d)) → ℝ) (hW : ∀ k : Fin L, frobNorm (unflattenStack w k) ≤ 1)
    (b : Fin L → Fin d → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ L),
      ((nonlinLayersFrom hσ w hW b m hm).map (fun l => l.beta)).sum =
        ∑ k : Fin m, frobNorm (unflattenStack w ⟨k.1, lt_of_lt_of_le k.2 hm⟩)
  | 0, _ => by simp [nonlinLayersFrom]
  | m + 1, hm => by
      simp only [nonlinLayersFrom, List.map_append, List.sum_append, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, nonlinResidualLayer]
      rw [nonlinLayersFrom_beta_sum hσ w hW b m (Nat.le_of_lt hm), Fin.sum_univ_castSucc]
      simp

theorem applyVecStack_nonlinLayersFrom {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsUnitLip σ)
    (w : Fin (L * (d * d)) → ℝ) (hW : ∀ k : Fin L, frobNorm (unflattenStack w k) ≤ 1)
    (b : Fin L → Fin d → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ L) (x : Fin d → ℝ),
      applyVecStack (nonlinLayersFrom hσ w hW b m hm) (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) =
        (WithLp.toLp 2 (applyNonlinStackAux σ w b m x) : EuclideanSpace ℝ (Fin d))
  | 0, _, _ => rfl
  | m + 1, hm, x => by
      rw [nonlinLayersFrom, applyVecStack_append,
        applyVecStack_nonlinLayersFrom hσ w hW b m (Nat.le_of_lt hm) x]
      simp only [applyVecStack, residualVecMap, nonlinResidualLayer, applyNonlinStackAux]
      have hmLt : m < L := hm
      rw [dif_pos hmLt]
      rfl

/-- **Nonlinear Residual Stack Depth-Uniform Floor (`nonlinStack_passthrough_uniform_floor`, Rule-9 Join):**
Directly derives `(1 - B) * eucNorm (x - y) ≤ eucNorm (applyNonlinStack σ w b x - applyNonlinStack σ w b y)`
from `PassThrough.residualVecStack_uniform_floor` whenever `∑ k, frobNorm (unflattenStack w k) ≤ B ≤ 1`. -/
theorem nonlinStack_passthrough_uniform_floor {L d : ℕ} {σ : ℝ → ℝ} (hσ : IsUnitLip σ)
    (w : Fin (L * (d * d)) → ℝ) (b : Fin L → Fin d → ℝ) {B : ℝ}
    (hB1 : B ≤ 1)
    (hSum : (∑ k : Fin L, frobNorm (unflattenStack w k)) ≤ B) (x y : Fin d → ℝ) :
    (1 - B) * eucNorm (x - y) ≤
      eucNorm (applyNonlinStack σ w b x - applyNonlinStack σ w b y) := by
  have hEach : ∀ k : Fin L, frobNorm (unflattenStack w k) ≤ 1 := fun k =>
    le_trans
      (Finset.single_le_sum (fun j _ => frobNorm_nonneg (unflattenStack w j)) (Finset.mem_univ k))
      (le_trans hSum hB1)
  let layers := nonlinLayersFrom hσ w hEach b L (le_refl L)
  have hSumLayers : (layers.map (fun l => l.beta)).sum ≤ B := by
    have heq := nonlinLayersFrom_beta_sum hσ w hEach b L (le_refl L)
    have hfin :
        (∑ k : Fin L, frobNorm (unflattenStack w ⟨k.1, lt_of_lt_of_le k.2 (le_refl L)⟩)) =
          ∑ k : Fin L, frobNorm (unflattenStack w k) :=
      Finset.sum_congr rfl fun _ _ => rfl
    linarith
  have hFloor := residualVecStack_uniform_floor layers hSumLayers
    (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))
  have hDiffIn : (WithLp.toLp 2 (x - y) : EuclideanSpace ℝ (Fin d)) =
      (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) - (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d)) := rfl
  have hDiffOut :
      (WithLp.toLp 2 (applyNonlinStack σ w b x - applyNonlinStack σ w b y) : EuclideanSpace ℝ (Fin d)) =
        applyVecStack layers (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) -
          applyVecStack layers (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d)) := by
    change (WithLp.toLp 2 (applyNonlinStackAux σ w b L x - applyNonlinStackAux σ w b L y) :
        EuclideanSpace ℝ (Fin d)) =
        applyVecStack layers (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d)) -
          applyVecStack layers (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin d))
    rw [applyVecStack_nonlinLayersFrom hσ w hEach b L (le_refl L) x,
      applyVecStack_nonlinLayersFrom hσ w hEach b L (le_refl L) y]
    rfl
  rw [← hDiffIn, ← hDiffOut, eucSpace_norm_eq_eucNorm, eucSpace_norm_eq_eucNorm] at hFloor
  exact hFloor


end PassThrough
