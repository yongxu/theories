import PassThrough.OperationalDichotomy
import ConstructiveSynthesis.NonStationarySGDTracking
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Continual-Learning Weight Flows & Cross-Scale Pass-Through (`PassThrough.ContinualWeightFlow`)

PT3, 2 December 2026. Joins `PassThrough.OperationalDichotomy` (`ResidualVecLayer`,
`applyVecStack`, `residualVecStack_uniform_floor`) directly to
`ConstructiveSynthesis.SGDTracking` (`eucDot`, `eucNorm`, `IsMuLCocoercive`, `contractRate`,
`noisyGradStep`, `moving_target_sgd_certifies_kernel`, `stochastic_rms_ball_invariant`,
`sgd_overshoot_diverges_wall`, `drift_exceeds_tracking_ball_wall`) and `Becoming.Viability`:

1. **Matrix Frobenius Geometry, Flattened Depth-`L` Stacks, & Nonlinear Residual Bridge:**
   Lifts flattened parameter vectors `w : Fin (L * (d * d)) → ℝ` to `L` weight matrices `W_k`,
   proves `∑ k, frobNorm (W_k) ≤ Real.sqrt L * eucNorm w`, builds `ResidualVecLayer` over
   `EuclideanSpace ℝ (Fin d)` for nonlinear residual blocks `x ↦ x + σ(W_k x + b_k)`, and derives
   the depth-uniform floor `nonlinStack_passthrough_uniform_floor` via `residualVecStack_uniform_floor`.
2. **Unconstrained Moving-Target SGD Weight Flow & Eternal `Becoming.Viability.Kernel`:**
   Whenever `contractRate μ L_sm η * R + (η * b_noise + δ_drift) ≤ R` and the reference path
   keeps `∑ k, frobNorm (unflattenStack wStar_t k) ≤ BStar` with `BStar + Real.sqrt L * R ≤ B < 1`,
   `unconstrained_sgd_weight_flow_preserves_passthrough` certifies `Becoming.Viability.Kernel` and
   proves eternal `(1 - B)` pass-through across all times `t : ℕ` and all `1`-Lipschitz activations `σ`.
3. **Layerwise Frobenius Projection `projBall` / `projLayerStack` & Unconditional Viability:**
   Proves non-expansiveness of Euclidean ball projection (`projBall_nonexpansive`) and layerwise
   stack projection (`projLayerStack_nonexpansive`), unconditional `(1 - B)` pass-through under
   arbitrary adversarial weight updates (`proj_weight_flow_unconditional_passthrough`), and kernel
   viability of layerwise-projected moving-target SGD (`proj_moving_target_sgd_certifies_kernel`).
4. **Coupled Backbone + Linear Alarm Head Co-Evolution:**
   Joins backbone pass-through viability with evolving linear alarm head tracking in
   `coupled_continual_passthrough_preserves_alarm`.
5. **Stochastic RMS Mean-Square Pass-Through Margin:**
   Uses `stochastic_rms_ball_invariant` to prove expected post-step Frobenius sum `≤ B < 1` and
   expected residual sensitivity `≥ (1 - B) * eucNorm (x - y)` under finite-support zero-mean noise.
6. **Sharp Depth-`√L`, Overshoot, Drift-Ceiling, & Proxy-Cancellation Walls:**
   Proves exact sharpness of `Real.sqrt L` scaling (`depth_sqrt_frob_sum_sharp`), unconstrained
   overshoot escape (`η > 2 / L_sm`), drift-ceiling exit, and a 1-step adversarial proxy-gradient
   witness where unconstrained SGD hits `-I` and cancels sensitivity to `0` while projected SGD
   strictly preserves `(1 - B)`.

Every declaration is named and non-private, uses no `lemma`, `class`, `opaque`, `sorry`, `admit`,
`axiom`, `unsafe`, `native_decide`, or unnamed `instance`, imports neither `QuantumOperatorLayer`
nor `UniversalKernel`, contains zero disallowed market words, and depends only on Lean's three
standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace PassThrough

open scoped BigOperators
open ConstructiveSynthesis.SGDTracking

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

/-! ## Section 2: Unconstrained Moving-Target SGD Weight Flow & Eternal `Becoming.Viability.Kernel` -/

/-- **Unconstrained Moving-Target SGD Preserves Pass-Through (`unconstrained_sgd_weight_flow_preserves_passthrough`):**
Joins `ConstructiveSynthesis.SGDTracking.moving_target_sgd_certifies_kernel` with
`nonlinStack_passthrough_uniform_floor`. Whenever the tracking ball `R` is viable
(`contractRate μ L_sm η * R + (η * b_noise + δ_drift) ≤ R`), every reference `wStar` along
the trajectory stays within Frobenius budget `BStar`, and `BStar + √L * R ≤ B < 1`:
1. `trackingGuard R` certifies `Becoming.Viability.Certificate` and eternal `Becoming.Viability.Kernel`.
2. At every time `t : ℕ`, every admissible disturbance, every `1`-Lipschitz `σ`, bias `b`, and `x, y`:
   `0 < 1 - B` and `(1 - B) * eucNorm (x - y) ≤ eucNorm (applyNonlinStack σ w_t b x - applyNonlinStack σ w_t b y)`. -/
theorem unconstrained_sgd_weight_flow_preserves_passthrough {L d : ℕ}
    {μ L_sm η b_noise δ_drift R BStar B : ℝ}
    (hμL : μ ≤ L_sm) (hη : 0 ≤ η)
    (gradAt : (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ))
    (hcoco : ∀ wStar, IsMuLCocoercive μ L_sm (gradAt wStar) wStar)
    (hball : contractRate μ L_sm η * R + (η * b_noise + δ_drift) ≤ R)
    (hHeadroom : BStar + Real.sqrt L * R ≤ B) (hBlt : B < 1) :
    Becoming.Viability.Certificate
        (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) (trackingGuard R) ∧
    (∀ s, trackingGuard R s →
      Becoming.Viability.Kernel
        (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) s) ∧
    (∀ s₀, trackingGuard R s₀ →
      ∀ dist : ℕ → (Fin (L * (d * d)) → ℝ) × (Fin (L * (d * d)) → ℝ),
        (∀ t, admissibleDisturbance b_noise δ_drift (dist t)) →
        ∀ t : ℕ,
          let st := Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t
          (∑ k : Fin L, frobNorm (unflattenStack st.2 k)) ≤ BStar →
          (∑ k : Fin L, frobNorm (unflattenStack st.1 k)) ≤ B ∧
          ∀ (σ : ℝ → ℝ), IsUnitLip σ → ∀ (b : Fin L → Fin d → ℝ) (x y : Fin d → ℝ),
            0 < 1 - B ∧
            (1 - B) * eucNorm (x - y) ≤
              eucNorm (applyNonlinStack σ st.1 b x - applyNonlinStack σ st.1 b y)) := by
  have hSGD := moving_target_sgd_certifies_kernel hμL hη gradAt hcoco hball
  refine ⟨hSGD.1, hSGD.2.1, fun s₀ hs₀ dist hadm t => ?_⟩
  dsimp only
  intro hStar
  have hTrack : eucNorm
      ((Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).1 -
       (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).2) ≤ R :=
    hSGD.2.2 s₀ hs₀ dist hadm t
  have hSum :
      (∑ k : Fin L,
        frobNorm (unflattenStack (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).1 k)) ≤ B := by
    have hpert := sum_frobNorm_le_add_sqrt_mul_eucNorm
      (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).1
      (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).2
    have hmul : Real.sqrt L *
        eucNorm ((Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).1 -
          (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).2) ≤
        Real.sqrt L * R :=
      mul_le_mul_of_nonneg_left hTrack (Real.sqrt_nonneg _)
    linarith
  refine ⟨hSum, fun σ hσ b x y => ⟨by linarith, ?_⟩⟩
  exact nonlinStack_passthrough_uniform_floor hσ
    (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).1 b hBlt.le hSum x y

/-- Steady-state closed-form radius version for any `0 < η < 2 / L_sm` whenever
`(η * b_noise + δ_drift) / (1 - contractRate μ L_sm η) ≤ R`. -/
theorem unconstrained_sgd_asymptotic_passthrough_floor {L d : ℕ}
    {μ L_sm η b_noise δ_drift R BStar B : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L_sm) (hη0 : 0 < η) (hηL : η < 2 / L_sm)
    (gradAt : (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ))
    (hcoco : ∀ wStar, IsMuLCocoercive μ L_sm (gradAt wStar) wStar)
    (hR : (η * b_noise + δ_drift) / (1 - contractRate μ L_sm η) ≤ R)
    (hHeadroom : BStar + Real.sqrt L * R ≤ B) (hBlt : B < 1)
    (s₀ : (Fin (L * (d * d)) → ℝ) × (Fin (L * (d * d)) → ℝ)) (hs₀ : trackingGuard R s₀)
    (dist : ℕ → (Fin (L * (d * d)) → ℝ) × (Fin (L * (d * d)) → ℝ))
    (hadm : ∀ t, admissibleDisturbance b_noise δ_drift (dist t))
    (hStarAll : ∀ t : ℕ,
      (∑ k : Fin L, frobNorm (unflattenStack (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).2 k)) ≤ BStar)
    (t : ℕ) (σ : ℝ → ℝ) (hσ : IsUnitLip σ) (b : Fin L → Fin d → ℝ) (x y : Fin d → ℝ) :
    0 < 1 - B ∧
    (1 - B) * eucNorm (x - y) ≤
      eucNorm (applyNonlinStack σ (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).1 b x -
        applyNonlinStack σ (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).1 b y) := by
  have hq := contractRate_lt_one hμ hμL hη0 hηL
  have hgap : 0 < 1 - contractRate μ L_sm η := by linarith
  have hball : contractRate μ L_sm η * R + (η * b_noise + δ_drift) ≤ R := by
    have hmul := (div_le_iff₀ hgap).mp hR
    linarith
  have hMain := unconstrained_sgd_weight_flow_preserves_passthrough
    hμL hη0.le gradAt hcoco hball hHeadroom hBlt
  exact (hMain.2.2 s₀ hs₀ dist hadm t (hStarAll t)).2 σ hσ b x y

/-! ## Section 3: Euclidean Ball Projection & Unconditional Projected Weight-Flow Viability -/

/-- Closed Euclidean ball projection `projBall r v` in `Fin m → ℝ` for radius `r ≥ 0`. -/
noncomputable def projBall {m : ℕ} (r : ℝ) (v : Fin m → ℝ) : Fin m → ℝ :=
  if eucNorm v ≤ r then v else (r / eucNorm v) • v

theorem projBall_norm_le {m : ℕ} {r : ℝ} (hr : 0 ≤ r) (v : Fin m → ℝ) :
    eucNorm (projBall r v) ≤ r := by
  unfold projBall
  split_ifs with h
  · exact h
  · have hpos : 0 < eucNorm v := lt_of_le_of_lt hr (lt_of_not_ge h)
    rw [eucNorm_smul, abs_of_nonneg (div_nonneg hr hpos.le), div_mul_cancel₀ r hpos.ne']

theorem projBall_eq_self {m : ℕ} {r : ℝ} {v : Fin m → ℝ} (hv : eucNorm v ≤ r) :
    projBall r v = v := by
  simp [projBall, hv]

/-- **Pythagorean / Firm Non-Expansiveness Helper:**
For `0 ≤ r` and any `u, y` with `eucNorm y ≤ r`, `eucDot (u - projBall r u) (projBall r u - y) ≥ 0`. -/
theorem eucDot_projBall_sub_nonneg {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (u y : Fin m → ℝ) (hy : eucNorm y ≤ r) :
    0 ≤ eucDot (u - projBall r u) (projBall r u - y) := by
  unfold projBall
  split_ifs with h
  · simp [eucDot_zero_left]
  · have hpos : 0 < eucNorm u := lt_of_le_of_lt hr (lt_of_not_ge h)
    let t : ℝ := r / eucNorm u
    have ht0 : 0 ≤ t := div_nonneg hr hpos.le
    have ht1 : t < 1 := (div_lt_one hpos).mpr (lt_of_not_ge h)
    have hcoeff : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have heq1 : u - t • u = (1 - t) • u := by
      funext i
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change 0 ≤ eucDot (u - t • u) (t • u - y)
    rw [heq1, eucDot_smul_left, eucDot_sub_right, eucDot_smul_right]
    have hdot_le : eucDot u y ≤ r * eucNorm u := by
      have hcs := abs_eucDot_le_mul_eucNorm u y
      have h1 : eucDot u y ≤ eucNorm u * eucNorm y := le_trans (le_abs_self _) hcs
      have h2 : eucNorm u * eucNorm y ≤ eucNorm u * r := mul_le_mul_of_nonneg_left hy hpos.le
      linarith
    have hru : t * eucDot u u = r * eucNorm u := by
      dsimp only [t]
      change t * eucSqNorm u = r * eucNorm u
      dsimp only [t]
      rw [← eucNorm_sq u]
      field_simp [hpos.ne']
    rw [hru]
    exact mul_nonneg hcoeff (sub_nonneg.mpr hdot_le)

/-- **Non-Expansiveness of Euclidean Ball Projection (`projBall_nonexpansive`):**
For `0 ≤ r`, `eucNorm (projBall r u - projBall r v) ≤ eucNorm (u - v)`. -/
theorem projBall_nonexpansive {m : ℕ} {r : ℝ} (hr : 0 ≤ r) (u v : Fin m → ℝ) :
    eucNorm (projBall r u - projBall r v) ≤ eucNorm (u - v) := by
  set pu := projBall r u
  set pv := projBall r v
  have h1 : 0 ≤ eucDot (u - pu) (pu - pv) :=
    eucDot_projBall_sub_nonneg hr u pv (projBall_norm_le hr v)
  have h2 : 0 ≤ eucDot (v - pv) (pv - pu) :=
    eucDot_projBall_sub_nonneg hr v pu (projBall_norm_le hr u)
  have h2' : 0 ≤ eucDot (pv - v) (pu - pv) := by
    have heq1 : pv - v = -(v - pv) := by funext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
    have heq2 : pu - pv = -(pv - pu) := by funext i; simp only [Pi.sub_apply, Pi.neg_apply]; ring
    rw [heq1, heq2, eucDot_neg_left, eucDot_neg_right, neg_neg]
    exact h2
  have hsum : 0 ≤ eucDot ((u - v) - (pu - pv)) (pu - pv) := by
    have heq : (u - v) - (pu - pv) = (u - pu) + (pv - v) := by
      funext i; simp only [Pi.sub_apply, Pi.add_apply]; ring
    rw [heq, eucDot_add_left]
    exact add_nonneg h1 h2'
  have hdot : eucSqNorm (pu - pv) ≤ eucDot (u - v) (pu - pv) := by
    rw [eucDot_sub_left] at hsum
    change 0 ≤ eucDot (u - v) (pu - pv) - eucSqNorm (pu - pv) at hsum
    linarith
  have hcs : eucDot (u - v) (pu - pv) ≤ eucNorm (u - v) * eucNorm (pu - pv) :=
    eucDot_le_mul_eucNorm (u - v) (pu - pv)
  rw [← eucNorm_sq (pu - pv)] at hdot
  have hle : eucNorm (pu - pv) * eucNorm (pu - pv) ≤ eucNorm (u - v) * eucNorm (pu - pv) := by
    linarith [show eucNorm (pu - pv) ^ 2 = eucNorm (pu - pv) * eucNorm (pu - pv) by ring]
  by_cases h0 : eucNorm (pu - pv) = 0
  · rw [h0]
    exact eucNorm_nonneg _
  · have hpos : 0 < eucNorm (pu - pv) :=
      lt_of_le_of_ne (eucNorm_nonneg _) (Ne.symm h0)
    exact (mul_le_mul_iff_left₀ hpos).mp hle

/-- Per-layer Frobenius ball projection `projLayerStack r` with radius `r` on each layer `k : Fin L`. -/
noncomputable def projLayerStack {L d : ℕ} (r : ℝ) (w : Fin (L * (d * d)) → ℝ) :
    Fin (L * (d * d)) → ℝ :=
  flattenStack fun k i j =>
    let v := projBall r (matToVec (unflattenStack w k))
    v (finProdFinEquiv (i, j))

theorem unflatten_projLayerStack {L d : ℕ} (r : ℝ) (w : Fin (L * (d * d)) → ℝ) (k : Fin L) :
    matToVec (unflattenStack (projLayerStack r w) k) = projBall r (matToVec (unflattenStack w k)) := by
  funext idx
  simp only [matToVec, unflattenStack, projLayerStack, flattenStack, Equiv.symm_apply_apply]
  change projBall r (matToVec (unflattenStack w k)) (finProdFinEquiv (finProdFinEquiv.symm idx)) = _
  rw [Equiv.apply_symm_apply]

theorem projLayerStack_frob_le {L d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (w : Fin (L * (d * d)) → ℝ) (k : Fin L) :
    frobNorm (unflattenStack (projLayerStack r w) k) ≤ r := by
  rw [← eucNorm_matToVec_eq_frobNorm, unflatten_projLayerStack]
  exact projBall_norm_le hr (matToVec (unflattenStack w k))

theorem projLayerStack_sum_frob_le {L d : ℕ} (hL : 0 < L) {B : ℝ} (hB : 0 ≤ B)
    (w : Fin (L * (d * d)) → ℝ) :
    (∑ k : Fin L, frobNorm (unflattenStack (projLayerStack (B / L) w) k)) ≤ B := by
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hr : 0 ≤ B / L := div_nonneg hB hLpos.le
  calc
    (∑ k : Fin L, frobNorm (unflattenStack (projLayerStack (B / L) w) k))
        ≤ ∑ _k : Fin L, (B / (L : ℝ)) :=
          Finset.sum_le_sum fun k _ => projLayerStack_frob_le hr w k
    _ = (L : ℝ) * (B / (L : ℝ)) := by simp
    _ = B := mul_div_cancel₀ B hLpos.ne'

theorem projLayerStack_eq_self_of_layer_le {L d : ℕ} {r : ℝ}
    {w : Fin (L * (d * d)) → ℝ} (hw : ∀ k : Fin L, frobNorm (unflattenStack w k) ≤ r) :
    projLayerStack r w = w := by
  funext idx
  rcases Equiv.surjective (unflattenEquiv L d) idx with ⟨⟨k, ⟨i, j⟩⟩, rfl⟩
  have he : eucNorm (matToVec (unflattenStack w k)) ≤ r := by
    rw [eucNorm_matToVec_eq_frobNorm]
    exact hw k
  simp [projLayerStack, flattenStack, projBall_eq_self he, matToVec, unflattenStack]

/-- Layerwise Frobenius projection is `eucNorm`-nonexpansive. -/
theorem projLayerStack_nonexpansive {L d : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (u v : Fin (L * (d * d)) → ℝ) :
    eucNorm (projLayerStack r u - projLayerStack r v) ≤ eucNorm (u - v) := by
  have hsq : eucSqNorm (projLayerStack r u - projLayerStack r v) ≤ eucSqNorm (u - v) := by
    rw [eucSqNorm_eq_sum_frobSqNorm, eucSqNorm_eq_sum_frobSqNorm]
    refine Finset.sum_le_sum fun k _ => ?_
    have hlayer : frobSqNorm (unflattenStack (projLayerStack r u - projLayerStack r v) k) =
        eucSqNorm (projBall r (matToVec (unflattenStack u k)) -
          projBall r (matToVec (unflattenStack v k))) := by
      rw [← frobNorm_sq, ← eucNorm_matToVec_eq_frobNorm, eucNorm_sq]
      congr 1
      funext idx
      have hl : matToVec (unflattenStack (projLayerStack r u - projLayerStack r v) k) idx =
          matToVec (unflattenStack (projLayerStack r u) k) idx -
            matToVec (unflattenStack (projLayerStack r v) k) idx := rfl
      rw [hl, unflatten_projLayerStack, unflatten_projLayerStack]
      rfl
    have horig : frobSqNorm (unflattenStack (u - v) k) =
        eucSqNorm (matToVec (unflattenStack u k) - matToVec (unflattenStack v k)) := by
      rw [← frobNorm_sq, ← eucNorm_matToVec_eq_frobNorm, eucNorm_sq]
      rfl
    rw [hlayer, horig, ← eucNorm_sq, ← eucNorm_sq]
    have hn := projBall_nonexpansive hr (matToVec (unflattenStack u k)) (matToVec (unflattenStack v k))
    have hsq2 : (eucNorm (projBall r (matToVec (unflattenStack u k)) -
        projBall r (matToVec (unflattenStack v k)))) ^ 2 ≤
        (eucNorm (matToVec (unflattenStack u k) - matToVec (unflattenStack v k))) ^ 2 := by
      exact pow_le_pow_left₀ (eucNorm_nonneg _) hn 2
    exact hsq2
  exact Real.sqrt_le_sqrt hsq

/-- **Unconditional Projected Weight-Flow Viability (`proj_weight_flow_unconditional_passthrough`):**
Any arbitrary or adversarial sequence of weight updates `upd` wrapped with layerwise Frobenius
projection `projLayerStack (B / L)` (`L ≥ 1`, `0 ≤ B < 1`) preserves `(1 - B)` pass-through across
every depth `L` and every time step `t ≥ 1` (and for `t = 0` when starting inside the cap). -/
theorem proj_weight_flow_unconditional_passthrough {L d : ℕ} (hL : 0 < L) {B : ℝ}
    (hB0 : 0 ≤ B) (hBlt : B < 1)
    (upd : ℕ → (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ))
    (w₀ : Fin (L * (d * d)) → ℝ) :
    let traj : ℕ → (Fin (L * (d * d)) → ℝ) :=
      Nat.rec w₀ (fun t w => projLayerStack (B / L) (upd t w))
    ∀ (t : ℕ), 0 < t →
      (∑ k : Fin L, frobNorm (unflattenStack (traj t) k)) ≤ B ∧
      ∀ (σ : ℝ → ℝ), IsUnitLip σ → ∀ (b : Fin L → Fin d → ℝ) (x y : Fin d → ℝ),
        0 < 1 - B ∧
        (1 - B) * eucNorm (x - y) ≤
          eucNorm (applyNonlinStack σ (traj t) b x - applyNonlinStack σ (traj t) b y) := by
  intro traj t ht
  cases t with
  | zero => exact False.elim (Nat.lt_irrefl 0 ht)
  | succ t' =>
      have hSum : (∑ k : Fin L, frobNorm (unflattenStack (traj (t' + 1)) k)) ≤ B :=
        projLayerStack_sum_frob_le hL hB0 (upd t' (traj t'))
      refine ⟨hSum, fun σ hσ b x y => ⟨by linarith, ?_⟩⟩
      exact nonlinStack_passthrough_uniform_floor hσ (traj (t' + 1)) b hBlt.le hSum x y

/-- Projected moving-target noisy SGD transition on `(w, wStar)`. -/
noncomputable def projMovingTargetLaw {L d : ℕ} (r : ℝ)
    (gradAt : (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ))
    (η : ℝ) (s u : (Fin (L * (d * d)) → ℝ) × (Fin (L * (d * d)) → ℝ)) :
    (Fin (L * (d * d)) → ℝ) × (Fin (L * (d * d)) → ℝ) :=
  (projLayerStack r (noisyGradStep (gradAt s.2) η s.1 u.1), s.2 + u.2)

/-- Per-layer Frobenius norm cap `∀ k : Fin L, frobNorm (unflattenStack w k) ≤ r`. -/
def layerCap {L d : ℕ} (r : ℝ) (w : Fin (L * (d * d)) → ℝ) : Prop :=
  ∀ k : Fin L, frobNorm (unflattenStack w k) ≤ r

/-- Projected moving-target SGD process restricting admissible disturbances so the next
target `s.2 + u.2` stays inside the per-layer Frobenius cap `r`. -/
noncomputable def projMovingTargetProcess {L d : ℕ} (r : ℝ)
    (gradAt : (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ))
    (η b_noise δ_drift : ℝ) :
    Generative.Process ((Fin (L * (d * d)) → ℝ) × (Fin (L * (d * d)) → ℝ))
      ((Fin (L * (d * d)) → ℝ) × (Fin (L * (d * d)) → ℝ)) :=
  ⟨fun s u t =>
    admissibleDisturbance b_noise δ_drift u ∧
    layerCap r (s.2 + u.2) ∧
    t = projMovingTargetLaw r gradAt η s u⟩

/-- **Projected Moving-Target SGD Viability (`proj_moving_target_sgd_certifies_kernel`):**
Under layerwise projection onto `r = B / L` (`0 < L`, `0 ≤ B < 1`), along the admissible process
`projMovingTargetProcess (B / L) gradAt η b_noise δ_drift` where each target step `s.2 + u.2`
remains inside `layerCap (B / L)`, the system keeps BOTH exact `contractRate μ L_sm η`
`Becoming.Viability.Kernel` tracking ball `trackingGuard R` AND unconditional projected
`(1 - B)` pass-through along every `projMovingTargetLaw` history step `t > 0`. -/
theorem proj_moving_target_sgd_certifies_kernel {L d : ℕ} (hL : 0 < L)
    {μ L_sm η b_noise δ_drift R B : ℝ}
    (hμL : μ ≤ L_sm) (hη : 0 ≤ η) (hB0 : 0 ≤ B) (hBlt : B < 1)
    (gradAt : (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ))
    (hcoco : ∀ wStar, IsMuLCocoercive μ L_sm (gradAt wStar) wStar)
    (hball : contractRate μ L_sm η * R + (η * b_noise + δ_drift) ≤ R) :
    let proc := projMovingTargetProcess (B / L) gradAt η b_noise δ_drift
    Becoming.Viability.Certificate proc (trackingGuard R) (trackingGuard R) ∧
    (∀ s, trackingGuard R s → Becoming.Viability.Kernel proc (trackingGuard R) s) ∧
    (∀ s₀ dist (t : ℕ), 0 < t →
      let st := Becoming.Viability.history (projMovingTargetLaw (B / L) gradAt η) s₀ dist t
      ∀ (σ : ℝ → ℝ), IsUnitLip σ → ∀ (b : Fin L → Fin d → ℝ) (x y : Fin d → ℝ),
        (1 - B) * eucNorm (x - y) ≤
          eucNorm (applyNonlinStack σ st.1 b x - applyNonlinStack σ st.1 b y)) := by
  intro proc
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hr : 0 ≤ B / L := div_nonneg hB0 hLpos.le
  have hcert : Becoming.Viability.Certificate proc (trackingGuard R) (trackingGuard R) := by
    refine ⟨fun _ hs => hs, ?_⟩
    intro s u t hstep hs
    rcases hstep with ⟨hadm, hcap, rfl⟩
    unfold trackingGuard projMovingTargetLaw
    have hdrift : eucNorm ((s.2 + u.2) - s.2) ≤ δ_drift := by
      simpa [add_sub_cancel_left] using hadm.2
    have hstepTrack := moving_target_one_step_tracking (w := s.1) hμL hη (hcoco s.2) hadm.1 hdrift
    have hprojSelf : projLayerStack (B / L) (s.2 + u.2) = s.2 + u.2 :=
      projLayerStack_eq_self_of_layer_le hcap
    have hNonexp :
        eucNorm (projLayerStack (B / L) (noisyGradStep (gradAt s.2) η s.1 u.1) - (s.2 + u.2)) ≤
          eucNorm (noisyGradStep (gradAt s.2) η s.1 u.1 - (s.2 + u.2)) := by
      nth_rw 1 [← hprojSelf]
      exact projLayerStack_nonexpansive hr _ _
    have hmul : contractRate μ L_sm η * eucNorm (s.1 - s.2) ≤ contractRate μ L_sm η * R :=
      mul_le_mul_of_nonneg_left hs (contractRate_nonneg μ L_sm η)
    linarith
  refine ⟨hcert, fun _ hs => hcert.kernel hs, fun s₀ dist t ht σ hσ b x y => ?_⟩
  cases t with
  | zero => exact False.elim (Nat.lt_irrefl 0 ht)
  | succ t' =>
      have hSum : (∑ k : Fin L, frobNorm (unflattenStack
          (Becoming.Viability.history (projMovingTargetLaw (B / L) gradAt η) s₀ dist (t' + 1)).1 k)) ≤ B :=
        projLayerStack_sum_frob_le hL hB0 _
      exact nonlinStack_passthrough_uniform_floor hσ _ b hBlt.le hSum x y

/-! ## Section 4: Coupled Backbone + Linear Alarm Head Co-Evolution -/

/-- **Coupled Backbone + Alarm Head Co-Evolution (`coupled_continual_passthrough_preserves_alarm`):**
Joins backbone continual pass-through (`unconstrained_sgd_weight_flow_preserves_passthrough` or
projected pass-through) with evolving linear alarm head tracking (`moving_target_sgd_certifies_kernel`).
When the backbone keeps `(1 - B) * eucNorm (x_pos - x_neg) ≤ eucNorm (z_diff)` (`B < 1`) and
the tracking alarm head `h_t` tracks `hStar_t` within radius `R_head < α` where `hStar_t` maintains
normalized margin `α * eucNorm (z_diff) ≤ eucDot hStar_t z_diff`, the online system preserves
strict alarm score separation `(α - R_head) * (1 - B) * eucNorm (x_pos - x_neg) ≤ eucDot h_t z_diff`. -/
theorem coupled_continual_passthrough_preserves_alarm {L d : ℕ}
    {μ_h L_h η_h b_h δ_h R_head α : ℝ}
    (hμL_h : μ_h ≤ L_h) (hη_h : 0 ≤ η_h)
    (gradHead : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hcocoHead : ∀ hStar, IsMuLCocoercive μ_h L_h (gradHead hStar) hStar)
    (hballHead : contractRate μ_h L_h η_h * R_head + (η_h * b_h + δ_h) ≤ R_head)
    (hAlpha : R_head < α)
    (h₀ : (Fin d → ℝ) × (Fin d → ℝ)) (hh₀ : trackingGuard R_head h₀)
    (distHead : ℕ → (Fin d → ℝ) × (Fin d → ℝ))
    (hadmHead : ∀ t, admissibleDisturbance b_h δ_h (distHead t))
    (σ : ℝ → ℝ) (hσ : IsUnitLip σ) (b : Fin L → Fin d → ℝ)
    {B : ℝ} (hBlt : B < 1)
    (wTraj : ℕ → (Fin (L * (d * d)) → ℝ))
    (hwSum : ∀ t : ℕ, (∑ k : Fin L, frobNorm (unflattenStack (wTraj t) k)) ≤ B)
    (x_pos x_neg : Fin d → ℝ)
    (hMargin : ∀ t : ℕ,
      let z_diff := applyNonlinStack σ (wTraj t) b x_pos - applyNonlinStack σ (wTraj t) b x_neg
      α * eucNorm z_diff ≤
        eucDot (Becoming.Viability.history (movingTargetLaw gradHead η_h) h₀ distHead t).2 z_diff) :
    ∀ t : ℕ,
      let h_t := (Becoming.Viability.history (movingTargetLaw gradHead η_h) h₀ distHead t).1
      let z_diff := applyNonlinStack σ (wTraj t) b x_pos - applyNonlinStack σ (wTraj t) b x_neg
      0 ≤ (α - R_head) * (1 - B) ∧
      (x_pos ≠ x_neg → 0 < (α - R_head) * (1 - B) * eucNorm (x_pos - x_neg)) ∧
      (α - R_head) * (1 - B) * eucNorm (x_pos - x_neg) ≤ eucDot h_t z_diff := by
  have hHead := (moving_target_sgd_certifies_kernel hμL_h hη_h gradHead hcocoHead hballHead).2.2
    h₀ hh₀ distHead hadmHead
  intro t h_t z_diff
  have hErr : eucNorm (h_t - (Becoming.Viability.history (movingTargetLaw gradHead η_h) h₀ distHead t).2) ≤
      R_head := hHead t
  have hCS : |eucDot (h_t - (Becoming.Viability.history (movingTargetLaw gradHead η_h) h₀ distHead t).2) z_diff| ≤
      eucNorm (h_t - (Becoming.Viability.history (movingTargetLaw gradHead η_h) h₀ distHead t).2) * eucNorm z_diff :=
    abs_eucDot_le_mul_eucNorm _ z_diff
  have hLower : -(R_head * eucNorm z_diff) ≤
      eucDot h_t z_diff -
        eucDot (Becoming.Viability.history (movingTargetLaw gradHead η_h) h₀ distHead t).2 z_diff := by
    have hDiff : eucDot h_t z_diff -
        eucDot (Becoming.Viability.history (movingTargetLaw gradHead η_h) h₀ distHead t).2 z_diff =
        eucDot (h_t - (Becoming.Viability.history (movingTargetLaw gradHead η_h) h₀ distHead t).2) z_diff :=
      (eucDot_sub_left _ _ z_diff).symm
    have hmul : eucNorm (h_t - (Becoming.Viability.history (movingTargetLaw gradHead η_h) h₀ distHead t).2) *
        eucNorm z_diff ≤ R_head * eucNorm z_diff :=
      mul_le_mul_of_nonneg_right hErr (eucNorm_nonneg z_diff)
    have hneg := (abs_le.mp hCS).1
    linarith
  have hZ : (α - R_head) * eucNorm z_diff ≤ eucDot h_t z_diff := by
    have hM := hMargin t
    linarith
  have hPass : (1 - B) * eucNorm (x_pos - x_neg) ≤ eucNorm z_diff :=
    nonlinStack_passthrough_uniform_floor hσ (wTraj t) b hBlt.le (hwSum t) x_pos x_neg
  have hGapPos : 0 < α - R_head := by linarith
  have hOneSubPos : 0 < 1 - B := by linarith
  have hMult := mul_le_mul_of_nonneg_left hPass hGapPos.le
  refine ⟨mul_nonneg hGapPos.le hOneSubPos.le, fun hne => ?_, ?_⟩
  · have hnp : 0 < eucNorm (x_pos - x_neg) := eucNorm_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact mul_pos (mul_pos hGapPos hOneSubPos) hnp
  · linarith [show (α - R_head) * ((1 - B) * eucNorm (x_pos - x_neg)) =
      (α - R_head) * (1 - B) * eucNorm (x_pos - x_neg) by ring]

/-! ## Section 5: Stochastic RMS Expected Pass-Through Margin -/

/-- Discrete Cauchy–Schwarz over finite probability weights `ν : ObservationalFidelity.FinDist Ξ`:
`(∑ ξ, ν.w ξ * f ξ) ≤ √(∑ ξ, ν.w ξ * (f ξ)^2)` for any `f : Ξ → ℝ`. -/
theorem finDist_expect_le_sqrt_expect_sq {Ξ : Type} [Fintype Ξ]
    (ν : ObservationalFidelity.FinDist Ξ) (f : Ξ → ℝ) :
    (∑ ξ : Ξ, ν.w ξ * f ξ) ≤ Real.sqrt (∑ ξ : Ξ, ν.w ξ * (f ξ) ^ 2) := by
  let equiv := Fintype.equivFin Ξ
  let a : Fin (Fintype.card Ξ) → ℝ := fun i => Real.sqrt (ν.w (equiv.symm i))
  let b : Fin (Fintype.card Ξ) → ℝ := fun i => Real.sqrt (ν.w (equiv.symm i)) * f (equiv.symm i)
  have hCS := eucDot_le_mul_eucNorm a b
  have hdot : eucDot a b = ∑ ξ : Ξ, ν.w ξ * f ξ := by
    unfold eucDot a b
    have h1 :
        ∑ i : Fin (Fintype.card Ξ),
          Real.sqrt (ν.w (equiv.symm i)) * (Real.sqrt (ν.w (equiv.symm i)) * f (equiv.symm i)) =
          ∑ i : Fin (Fintype.card Ξ), ν.w (equiv.symm i) * f (equiv.symm i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (ν.nonneg _)]
    rw [h1]
    exact Fintype.sum_equiv equiv.symm (fun i => ν.w (equiv.symm i) * f (equiv.symm i))
      (fun ξ => ν.w ξ * f ξ) fun i => rfl
  have ha : eucNorm a = 1 := by
    unfold eucNorm eucSqNorm eucDot a
    have h1 :
        ∑ i : Fin (Fintype.card Ξ), Real.sqrt (ν.w (equiv.symm i)) * Real.sqrt (ν.w (equiv.symm i)) =
          ∑ i : Fin (Fintype.card Ξ), ν.w (equiv.symm i) := by
      refine Finset.sum_congr rfl fun i _ => Real.mul_self_sqrt (ν.nonneg _)
    rw [h1]
    have h2 : ∑ i : Fin (Fintype.card Ξ), ν.w (equiv.symm i) = ∑ ξ : Ξ, ν.w ξ :=
      Fintype.sum_equiv equiv.symm (fun i => ν.w (equiv.symm i)) (fun ξ => ν.w ξ) fun _ => rfl
    rw [h2, ν.sum_eq_one, Real.sqrt_one]
  have hb : eucNorm b = Real.sqrt (∑ ξ : Ξ, ν.w ξ * (f ξ) ^ 2) := by
    unfold eucNorm eucSqNorm eucDot b
    congr 1
    have h1 :
        ∑ i : Fin (Fintype.card Ξ),
          (Real.sqrt (ν.w (equiv.symm i)) * f (equiv.symm i)) *
            (Real.sqrt (ν.w (equiv.symm i)) * f (equiv.symm i)) =
          ∑ i : Fin (Fintype.card Ξ), ν.w (equiv.symm i) * (f (equiv.symm i)) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : Real.sqrt (ν.w (equiv.symm i)) * Real.sqrt (ν.w (equiv.symm i)) = ν.w (equiv.symm i) :=
        Real.mul_self_sqrt (ν.nonneg _)
      calc
        (Real.sqrt (ν.w (equiv.symm i)) * f (equiv.symm i)) *
            (Real.sqrt (ν.w (equiv.symm i)) * f (equiv.symm i))
            = (Real.sqrt (ν.w (equiv.symm i)) * Real.sqrt (ν.w (equiv.symm i))) *
                (f (equiv.symm i)) ^ 2 := by ring
        _ = ν.w (equiv.symm i) * (f (equiv.symm i)) ^ 2 := by rw [hsq]
    rw [h1]
    exact Fintype.sum_equiv equiv.symm (fun i => ν.w (equiv.symm i) * (f (equiv.symm i)) ^ 2)
      (fun ξ => ν.w ξ * (f ξ) ^ 2) fun _ => rfl
  rw [hdot, ha, one_mul, hb] at hCS
  exact hCS

/-- **Stochastic RMS Expected Pass-Through Margin (`stochastic_rms_expected_passthrough_floor`):**
Under zero-mean finite-support noise with second-moment bound `σVar ^ 2` (`0 ≤ σVar`) and RMS ball
invariance `contractRate μ L_sm η * R + η * σVar + δ_drift ≤ R`, if `BStar + √L * R ≤ B < 1`:
1. Expected post-step Frobenius sum stays `≤ B < 1`.
2. Expected nonlinear sensitivity `∑ ξ, ν.w ξ * eucNorm (applyNonlinStack act (nextW ξ) b x - applyNonlinStack act (nextW ξ) b y)`
   stays at least `(1 - B) * eucNorm (x - y)` (whereas deterministic per-sample pass-through when
   wrapping updates with `projLayerStack (B / L)` for `0 < L` is proved separately in
   `proj_weight_flow_unconditional_passthrough`). -/
theorem stochastic_rms_expected_passthrough_floor {L d : ℕ} {Ξ : Type} [Fintype Ξ]
    (ν : ObservationalFidelity.FinDist Ξ)
    (grad : (Fin (L * (d * d)) → ℝ) → (Fin (L * (d * d)) → ℝ))
    (noise : Ξ → (Fin (L * (d * d)) → ℝ))
    {μ L_sm η σVar δ_drift R BStar B : ℝ}
    (hμL : μ ≤ L_sm) (hη : 0 ≤ η) (hσ0 : 0 ≤ σVar) (hδ0 : 0 ≤ δ_drift)
    (w wStar wStarNext : Fin (L * (d * d)) → ℝ)
    (hcoco : IsMuLCocoercive μ L_sm grad wStar)
    (hmean : ∑ ξ : Ξ, ν.w ξ • noise ξ = 0)
    (hvar : ∑ ξ : Ξ, ν.w ξ * eucSqNorm (noise ξ) ≤ σVar ^ 2)
    (hdrift : eucNorm (wStarNext - wStar) ≤ δ_drift)
    (hw : eucNorm (w - wStar) ≤ R)
    (hrms : contractRate μ L_sm η * R + η * σVar + δ_drift ≤ R)
    (hStarNext : (∑ k : Fin L, frobNorm (unflattenStack wStarNext k)) ≤ BStar)
    (hHeadroom : BStar + Real.sqrt L * R ≤ B) (hBlt : B < 1) :
    let nextW : Ξ → (Fin (L * (d * d)) → ℝ) := fun ξ => noisyGradStep grad η w (noise ξ)
    (∑ ξ : Ξ, ν.w ξ * eucNorm (nextW ξ - wStarNext)) ≤ R ∧
    (∑ ξ : Ξ, ν.w ξ * ∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k)) ≤ B ∧
    ∀ (act : ℝ → ℝ), IsUnitLip act → ∀ (b : Fin L → Fin d → ℝ) (x y : Fin d → ℝ),
      0 < 1 - B ∧
      (1 - B) * eucNorm (x - y) ≤
        ∑ ξ : Ξ, ν.w ξ * eucNorm (applyNonlinStack act (nextW ξ) b x - applyNonlinStack act (nextW ξ) b y) := by
  intro nextW
  have hRMS := stochastic_rms_ball_invariant hμL hη hσ0 hδ0 hcoco ν noise hmean hvar hdrift hw hrms
  have hExpectErr : (∑ ξ : Ξ, ν.w ξ * eucNorm (nextW ξ - wStarNext)) ≤ R := by
    have hCS := finDist_expect_le_sqrt_expect_sq ν (fun ξ => eucNorm (nextW ξ - wStarNext))
    have hsq : ∑ ξ : Ξ, ν.w ξ * (eucNorm (nextW ξ - wStarNext)) ^ 2 =
        ∑ ξ : Ξ, ν.w ξ * eucSqNorm (nextW ξ - wStarNext) := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [eucNorm_sq]
    rw [hsq] at hCS
    exact le_trans hCS hRMS
  have hExpectSum : (∑ ξ : Ξ, ν.w ξ * ∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k)) ≤ B := by
    have hPoint : ∀ ξ : Ξ,
        ν.w ξ * (∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k)) ≤
          ν.w ξ * (BStar + Real.sqrt L * eucNorm (nextW ξ - wStarNext)) := fun ξ =>
      mul_le_mul_of_nonneg_left
        (le_trans (sum_frobNorm_le_add_sqrt_mul_eucNorm (nextW ξ) wStarNext)
          (add_le_add hStarNext (le_refl _)))
        (ν.nonneg ξ)
    calc
      (∑ ξ : Ξ, ν.w ξ * ∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k))
          ≤ ∑ ξ : Ξ, ν.w ξ * (BStar + Real.sqrt L * eucNorm (nextW ξ - wStarNext)) :=
            Finset.sum_le_sum fun ξ _ => hPoint ξ
      _ = (∑ ξ : Ξ, ν.w ξ) * BStar +
            Real.sqrt L * (∑ ξ : Ξ, ν.w ξ * eucNorm (nextW ξ - wStarNext)) := by
            simp only [mul_add]
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun ξ _ => ?_
            ring
      _ ≤ 1 * BStar + Real.sqrt L * R := by
            rw [ν.sum_eq_one]
            exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hExpectErr (Real.sqrt_nonneg _))
      _ ≤ B := by linarith
  refine ⟨hExpectErr, hExpectSum, fun act hact b x y => ⟨by linarith, ?_⟩⟩
  have hPt : ∀ ξ : Ξ,
      ν.w ξ * ((1 - (∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k))) * eucNorm (x - y)) ≤
        ν.w ξ * eucNorm (applyNonlinStack act (nextW ξ) b x - applyNonlinStack act (nextW ξ) b y) := by
    intro ξ
    have h1 : (1 - (∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k))) * eucNorm (x - y) ≤
        eucNorm (applyNonlinStack act (nextW ξ) b x - applyNonlinStack act (nextW ξ) b y) := by
      by_cases hle : (∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k)) ≤ 1
      · exact nonlinStack_passthrough_uniform_floor hact (nextW ξ) b hle (le_refl _) x y
      · have hneg : (1 - (∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k))) * eucNorm (x - y) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (eucNorm_nonneg (x - y))
        exact le_trans hneg (eucNorm_nonneg _)
    exact mul_le_mul_of_nonneg_left h1 (ν.nonneg ξ)
  calc
    (1 - B) * eucNorm (x - y)
        = (1 - B) * eucNorm (x - y) * 1 := (mul_one _).symm
    _ ≤ (∑ ξ : Ξ, ν.w ξ * (1 - ∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k))) *
          eucNorm (x - y) := by
          have hWsum : ∑ ξ : Ξ, ν.w ξ * (1 - ∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k)) =
              (∑ ξ : Ξ, ν.w ξ) - (∑ ξ : Ξ, ν.w ξ * ∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k)) := by
            simp only [mul_sub, mul_one]
            rw [Finset.sum_sub_distrib]
          rw [hWsum, ν.sum_eq_one]
          have hcoeff : 1 - B ≤ 1 - ∑ ξ : Ξ, ν.w ξ * ∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k) := by
            linarith
          have hm := mul_le_mul_of_nonneg_right hcoeff (eucNorm_nonneg (x - y))
          linarith
    _ = ∑ ξ : Ξ, ν.w ξ * ((1 - ∑ k : Fin L, frobNorm (unflattenStack (nextW ξ) k)) * eucNorm (x - y)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ξ _ => ?_
          ring
    _ ≤ ∑ ξ : Ξ, ν.w ξ * eucNorm (applyNonlinStack act (nextW ξ) b x - applyNonlinStack act (nextW ξ) b y) :=
          Finset.sum_le_sum fun ξ _ => hPt ξ

/-! ## Section 6: Four Sharp Depth, Overshoot, Drift, & Proxy-Cancellation Walls -/

/-- Uniform scalar-diagonal matrix vector `(L ≥ 1, d ≥ 1, c ≥ 0)` attaining `∑ k, frobNorm = √L * eucNorm`. -/
def diagUniformStack {L d : ℕ} (c : ℝ) : Fin (L * (d * d)) → ℝ :=
  flattenStack fun _ i j => if i.1 = 0 ∧ j.1 = 0 then c else 0

/-- **Sharp `√L` Depth-Scaling Witness (`depth_sqrt_frob_sum_sharp`):**
For every depth `L : ℕ` (nontrivial for `L ≥ 1`), width `d ≥ 1`, and `c ≥ 0`, `diagUniformStack c`
attains exact equality `∑ k : Fin L, frobNorm (unflattenStack w k) = Real.sqrt L * eucNorm w`. -/
theorem depth_sqrt_frob_sum_sharp {L d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 0 ≤ c) :
    (∑ k : Fin L, frobNorm (unflattenStack (@diagUniformStack L d c) k)) =
      Real.sqrt L * eucNorm (@diagUniformStack L d c) := by
  have hLayerSq : ∀ k : Fin L, frobSqNorm (unflattenStack (@diagUniformStack L d c) k) = c ^ 2 := by
    intro k
    have helem : ∀ i j : Fin d,
        unflattenStack (@diagUniformStack L d c) k i j =
          if i = ⟨0, hd⟩ ∧ j = ⟨0, hd⟩ then c else 0 := by
      intro i j
      simp only [unflattenStack, diagUniformStack, flattenStack, Equiv.symm_apply_apply]
      by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
      · have hi0 : i = ⟨0, hd⟩ := Fin.ext hi
        have hj0 : j = ⟨0, hd⟩ := Fin.ext hj
        simp [hi0, hj0]
      · have hj0 : j ≠ ⟨0, hd⟩ := fun h => hj (by rw [h])
        simp [hj, hj0]
      · have hi0 : i ≠ ⟨0, hd⟩ := fun h => hi (by rw [h])
        simp [hi, hi0]
      · have hi0 : i ≠ ⟨0, hd⟩ := fun h => hi (by rw [h])
        simp [hi, hi0]
    unfold frobSqNorm matRow eucSqNorm eucDot
    have hsumj : ∀ i : Fin d,
        (∑ j : Fin d,
          unflattenStack (@diagUniformStack L d c) k i j *
            unflattenStack (@diagUniformStack L d c) k i j) =
          if i = ⟨0, hd⟩ then c ^ 2 else 0 := by
      intro i
      by_cases hi : i = ⟨0, hd⟩
      · have hsing : ∀ j : Fin d,
            unflattenStack (@diagUniformStack L d c) k i j *
              unflattenStack (@diagUniformStack L d c) k i j =
              if j = ⟨0, hd⟩ then c ^ 2 else 0 := by
          intro j
          rw [helem i j]
          by_cases hj : j = ⟨0, hd⟩
          · simp [hi, hj, sq]
          · simp [hj]
        rw [Finset.sum_congr rfl fun j _ => hsing j]
        simp [hi]
      · have hzero : ∀ j : Fin d,
            unflattenStack (@diagUniformStack L d c) k i j *
              unflattenStack (@diagUniformStack L d c) k i j = 0 := by
          intro j
          rw [helem i j]
          simp [hi]
        rw [Finset.sum_congr rfl fun j _ => hzero j]
        simp [hi]
    rw [Finset.sum_congr rfl fun i _ => hsumj i]
    simp
  have hLayerNorm : ∀ k : Fin L, frobNorm (unflattenStack (@diagUniformStack L d c) k) = c := by
    intro k
    unfold frobNorm
    rw [hLayerSq k, Real.sqrt_sq hc]
  have hLHS : (∑ k : Fin L, frobNorm (unflattenStack (@diagUniformStack L d c) k)) = (L : ℝ) * c := by
    rw [Finset.sum_congr rfl fun k _ => hLayerNorm k]
    simp
  have hRHS : Real.sqrt L * eucNorm (@diagUniformStack L d c) = (L : ℝ) * c := by
    unfold eucNorm
    rw [eucSqNorm_eq_sum_frobSqNorm, Finset.sum_congr rfl fun k _ => hLayerSq k]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg L), Real.sqrt_sq hc]
    calc
      Real.sqrt L * (Real.sqrt L * c) = (Real.sqrt L * Real.sqrt L) * c := by ring
      _ = (L : ℝ) * c := by rw [Real.mul_self_sqrt (Nat.cast_nonneg L)]
  rw [hLHS, hRHS]

/-- **Unconstrained SGD Step-Size Overshoot Wall (`overshoot_breaks_unconstrained_passthrough_wall`):**
Directly applies `ConstructiveSynthesis.SGDTracking.sgd_overshoot_diverges_wall`: for `L = 1, d = 1`,
any `η > 2 / L_sm` and any `w₀ ≠ wStar` drive the `L_sm`-quadratic gradient trajectory strictly past
the `1`-pass-through cap (`1 < frobNorm (unflattenStack (iterGradStep ... t) 0)`) in finite time. -/
theorem overshoot_breaks_unconstrained_passthrough_wall {L_sm η : ℝ}
    (hL : 0 < L_sm) (hη : 2 / L_sm < η) (w₀ wStar : Fin (1 * (1 * 1)) → ℝ) (hne : w₀ ≠ wStar) :
    ∃ t : ℕ, 1 < frobNorm (unflattenStack (iterGradStep (quad1DGrad L_sm wStar) η w₀ t) 0) := by
  let R : ℝ := 1 + eucNorm wStar
  obtain ⟨t, ht⟩ := (sgd_overshoot_diverges_wall hL hη hne).2.2.2 R
  refine ⟨t, ?_⟩
  have htri : eucNorm (iterGradStep (quad1DGrad L_sm wStar) η w₀ t - wStar) ≤
      eucNorm (iterGradStep (quad1DGrad L_sm wStar) η w₀ t) + eucNorm wStar :=
    eucNorm_sub_le (iterGradStep (quad1DGrad L_sm wStar) η w₀ t) wStar
  have hwGt : 1 < eucNorm (iterGradStep (quad1DGrad L_sm wStar) η w₀ t) := by
    dsimp only [R] at ht
    linarith
  have hEq : frobNorm (unflattenStack (iterGradStep (quad1DGrad L_sm wStar) η w₀ t) 0) =
      eucNorm (iterGradStep (quad1DGrad L_sm wStar) η w₀ t) := by
    unfold frobNorm eucNorm
    congr 1
    rw [@eucSqNorm_eq_sum_frobSqNorm 1 1 (iterGradStep (quad1DGrad L_sm wStar) η w₀ t)]
    simp
  linarith

/-- **One-Step Adversarial-Drift Pass-Through & Viability Ceiling Exit (`drift_breaks_passthrough_cap_one_step`):**
Whenever `R < contractRate μ L_sm η * R + η * b_noise + δ_drift` and `B ≤ BStar + R` (`0 ≤ BStar`),
an explicit `IsMuLCocoercive μ L_sm` `1`-layer quadratic witness starting at `(w₀, wStar₀)` inside
`trackingGuard R` with `frobNorm (unflattenStack wStar₀ 0) = 0 ≤ BStar` fails `Becoming.Viability.Kernel`
under an admissible `(noise, drift)` step AND breaches `B < BStar + √1 * frobNorm (unflattenStack (w₁ - (wStar₀ + drift)) 0)` in `1` step. -/
theorem drift_breaks_passthrough_cap_one_step {μ L_sm η R b_noise δ_drift BStar B : ℝ}
    (hμL : μ ≤ L_sm) (hη : 0 ≤ η) (hR : 0 ≤ R) (hb : 0 ≤ b_noise) (hδ : 0 ≤ δ_drift)
    (hBStar : 0 ≤ BStar) (hTight : B ≤ BStar + R)
    (hex : R < contractRate μ L_sm η * R + η * b_noise + δ_drift) :
    ∃ (gradAt : (Fin (1 * (1 * 1)) → ℝ) → (Fin (1 * (1 * 1)) → ℝ) → (Fin (1 * (1 * 1)) → ℝ))
      (w₀ wStar₀ noise drift : Fin (1 * (1 * 1)) → ℝ),
      (∀ wStar, IsMuLCocoercive μ L_sm (gradAt wStar) wStar) ∧
      frobNorm (unflattenStack wStar₀ 0) ≤ BStar ∧
      trackingGuard R (w₀, wStar₀) ∧
      admissibleDisturbance b_noise δ_drift (noise, drift) ∧
      ¬ Becoming.Viability.Kernel
          (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) (w₀, wStar₀) ∧
      B < BStar + Real.sqrt (1 : ℕ) *
            frobNorm (unflattenStack
              (noisyGradStep (gradAt wStar₀) η w₀ noise - (wStar₀ + drift)) 0) := by
  let κ : ℝ := if |1 - η * L_sm| ≤ |1 - η * μ| then μ else L_sm
  have hκ_bounds : μ ≤ κ ∧ κ ≤ L_sm := by
    dsimp only [κ]
    split_ifs
    · exact ⟨le_rfl, hμL⟩
    · exact ⟨hμL, le_rfl⟩
  have hκ_rate : |1 - η * κ| = contractRate μ L_sm η := by
    dsimp only [κ, contractRate]
    split_ifs with h
    · exact (max_eq_left h).symm
    · exact (max_eq_right (le_of_not_ge h)).symm
  let sgn : ℝ := if 0 ≤ 1 - η * κ then 1 else -1
  have hsgn_abs : |sgn| = 1 := by
    dsimp only [sgn]
    split_ifs <;> norm_num
  have hsgn_mul : 1 - η * κ = sgn * |1 - η * κ| := by
    dsimp only [sgn]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]
      ring
  let gradAt : (Fin (1 * (1 * 1)) → ℝ) → (Fin (1 * (1 * 1)) → ℝ) → (Fin (1 * (1 * 1)) → ℝ) :=
    quad1DGrad κ
  let w₀ : Fin (1 * (1 * 1)) → ℝ := fun _ => R
  let wStar₀ : Fin (1 * (1 * 1)) → ℝ := fun _ => 0
  let noise : Fin (1 * (1 * 1)) → ℝ := fun _ => (-sgn) * b_noise
  let drift : Fin (1 * (1 * 1)) → ℝ := fun _ => (-sgn) * δ_drift
  have hStarZero : frobNorm (unflattenStack wStar₀ 0) = 0 := by
    change frobNorm (fun _ _ : Fin 1 => (0 : ℝ)) = 0
    exact frobNorm_zero
  have hw0Norm : eucNorm (w₀ - wStar₀) = R := by
    rw [eucNorm_fin1]
    simp [w₀, wStar₀, abs_of_nonneg hR]
  have hnNorm : eucNorm noise = b_noise := by
    rw [eucNorm_fin1]
    simp [noise, abs_mul, abs_neg, hsgn_abs, abs_of_nonneg hb]
  have hdNorm : eucNorm drift = δ_drift := by
    rw [eucNorm_fin1]
    simp [drift, abs_mul, abs_neg, hsgn_abs, abs_of_nonneg hδ]
  have hNextEq :
      eucNorm (noisyGradStep (gradAt wStar₀) η w₀ noise - (wStar₀ + drift)) =
        contractRate μ L_sm η * R + η * b_noise + δ_drift := by
    rw [eucNorm_fin1]
    have hval : (noisyGradStep (gradAt wStar₀) η w₀ noise - (wStar₀ + drift)) 0 =
        sgn * (contractRate μ L_sm η * R + η * b_noise + δ_drift) := by
      simp only [noisyGradStep, gradAt, quad1DGrad, w₀, wStar₀, noise, drift,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hκ_rate]
      linear_combination R * hsgn_mul
    rw [hval, abs_mul, hsgn_abs, one_mul]
    have hnn : 0 ≤ contractRate μ L_sm η * R + η * b_noise + δ_drift :=
      add_nonneg (add_nonneg (mul_nonneg (contractRate_nonneg μ L_sm η) hR) (mul_nonneg hη hb)) hδ
    exact abs_of_nonneg hnn
  have hNotKern :
      ¬ Becoming.Viability.Kernel
          (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) (w₀, wStar₀) := by
    intro hkern
    have hadm : admissibleDisturbance b_noise δ_drift (noise, drift) :=
      ⟨le_of_eq hnNorm, le_of_eq hdNorm⟩
    have hstep :
        (movingTargetProcess gradAt η b_noise δ_drift).step
          (w₀, wStar₀) (noise, drift)
          (movingTargetLaw gradAt η (w₀, wStar₀) (noise, drift)) :=
      ⟨hadm, rfl⟩
    have hreach :
        Becoming.Reach (movingTargetProcess gradAt η b_noise δ_drift)
          (w₀, wStar₀) (movingTargetLaw gradAt η (w₀, wStar₀) (noise, drift)) :=
      Becoming.Reach.of_step hstep
    have hguard := hkern _ hreach
    unfold trackingGuard movingTargetLaw at hguard
    linarith
  have hFrobEq :
      frobNorm (unflattenStack (noisyGradStep (gradAt wStar₀) η w₀ noise - (wStar₀ + drift)) 0) =
        eucNorm (noisyGradStep (gradAt wStar₀) η w₀ noise - (wStar₀ + drift)) := by
    unfold frobNorm eucNorm
    congr 1
    rw [@eucSqNorm_eq_sum_frobSqNorm 1 1 (noisyGradStep (gradAt wStar₀) η w₀ noise - (wStar₀ + drift))]
    simp
  refine ⟨gradAt, w₀, wStar₀, noise, drift,
    fun wStar => quad1DGrad_cocoercive hκ_bounds.1 hκ_bounds.2 wStar,
    by linarith, le_of_eq hw0Norm, ⟨le_of_eq hnNorm, le_of_eq hdNorm⟩, hNotKern, ?_⟩
  rw [hFrobEq, hNextEq]
  simp only [Nat.cast_one, Real.sqrt_one, one_mul]
  linarith

/-- Identity matrix stack on `Fin (1 * (d * d)) → ℝ` (`L = 1`). -/
def eyeStack1 {d : ℕ} : Fin (1 * (d * d)) → ℝ :=
  flattenStack fun _ i j => if i = j then 1 else 0

theorem applyNonlinStack_one_id {d : ℕ} (w : Fin (1 * (d * d)) → ℝ) (x : Fin d → ℝ) :
    applyNonlinStack id w (fun _ _ => 0) x =
      fun i => x i + matVec (unflattenStack w 0) x i := by
  funext i
  simp [applyNonlinStack, applyNonlinStackAux, nonlinBranch]

/-- **Adversarial Proxy-Cancellation vs. Projected Pass-Through Wall (`proxy_cancellation_unconstrained_vs_projected_wall`):**
From identical starting weights `w₀ = 0`, identical learning rate `η > 0`, and the identical proxy
gradient `g_proxy := (1 / η) • eyeStack1`:
1. Unconstrained 1-step SGD updates to `wUnconstrained = -eyeStack1`, cancelling linear residual
   sensitivity to identically `0`
   (`∀ x y, eucNorm (applyNonlinStack id wUnconstrained (fun _ _ => 0) x - applyNonlinStack id wUnconstrained (fun _ _ => 0) y) = 0`).
2. Layerwise Frobenius projection (`projLayerStack B wUnconstrained`, `0 ≤ B < 1`) on the exact same
   update keeps strict `(1 - B)` lower sensitivity bound
   `(1 - B) * eucNorm (x - y) ≤ eucNorm (applyNonlinStack id wProjected (fun _ _ => 0) x - applyNonlinStack id wProjected (fun _ _ => 0) y)`. -/
theorem proxy_cancellation_unconstrained_vs_projected_wall {d : ℕ} {η B : ℝ}
    (hη : 0 < η) (hB0 : 0 ≤ B) (hBlt : B < 1) :
    let w₀ : Fin (1 * (d * d)) → ℝ := 0
    let gradProxy : (Fin (1 * (d * d)) → ℝ) → (Fin (1 * (d * d)) → ℝ) :=
      fun _ => (1 / η) • @eyeStack1 d
    let wUnconstrained := noisyGradStep gradProxy η w₀ 0
    let wProjected := projLayerStack B wUnconstrained
    (∀ x y : Fin d → ℝ,
      eucNorm (applyNonlinStack id wUnconstrained (fun _ _ => 0) x -
        applyNonlinStack id wUnconstrained (fun _ _ => 0) y) = 0) ∧
    (0 < 1 - B ∧ ∀ x y : Fin d → ℝ,
      (1 - B) * eucNorm (x - y) ≤
        eucNorm (applyNonlinStack id wProjected (fun _ _ => 0) x -
          applyNonlinStack id wProjected (fun _ _ => 0) y)) := by
  intro w₀ gradProxy wUnconstrained wProjected
  have hwUncon : wUnconstrained = -@eyeStack1 d := by
    funext idx
    change (0 : Fin (1 * (d * d)) → ℝ) idx - η * ((1 / η) * @eyeStack1 d idx + 0) = -@eyeStack1 d idx
    rw [add_zero, one_div, mul_inv_cancel_left₀ hη.ne', Pi.zero_apply, zero_sub]
  have hZero : ∀ x : Fin d → ℝ, applyNonlinStack id wUnconstrained (fun _ _ => 0) x = 0 := by
    intro x
    rw [applyNonlinStack_one_id]
    funext i
    have hmv : matVec (unflattenStack wUnconstrained 0) x i = -x i := by
      rw [hwUncon]
      unfold matVec matRow eucDot unflattenStack eyeStack1 flattenStack
      simp only [Pi.neg_apply, Equiv.symm_apply_apply, neg_mul, Finset.sum_neg_distrib]
      have hsing : ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * x j = x i := by
        have h1 : ∀ j : Fin d, (if i = j then (1 : ℝ) else 0) * x j = if j = i then x i else 0 := by
          intro j
          by_cases h : j = i
          · subst h; simp
          · have hne : i ≠ j := fun e => h e.symm
            simp [hne, h]
        rw [Finset.sum_congr rfl fun j _ => h1 j]
        simp
      rw [hsing]
    simp [hmv]
  refine ⟨fun x y => by simp [hZero x, hZero y, eucNorm_zero], ⟨by linarith, fun x y => ?_⟩⟩
  have hid : IsUnitLip id := fun u v => le_refl |u - v|
  have hSum : (∑ k : Fin 1, frobNorm (unflattenStack wProjected k)) ≤ B := by
    have hp := projLayerStack_sum_frob_le (L := 1) (d := d) Nat.zero_lt_one hB0 wUnconstrained
    simpa using hp
  exact nonlinStack_passthrough_uniform_floor hid wProjected (fun _ _ => 0) hBlt.le hSum x y

end PassThrough
