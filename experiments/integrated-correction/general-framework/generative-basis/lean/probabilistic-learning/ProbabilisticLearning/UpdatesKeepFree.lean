import ConstructiveSynthesis.NonStationarySGDTracking

/-!
# What linear-predictor updates preserve
AI-written (row PL, 29 November 2026).

* In `featureRun` each increment is a linear combination of the current batch's features, so it
  lies in the data span. Under this premise `trajectory_keeps_orthogonal` preserves each orthogonal
  score by `ConstructiveSynthesis.SGDTracking.eucDot_finset_sum_zero`. For coefficients computed
  from state, lookahead or history, fix a realized run and use its coefficients at each step as
  constants `c t _ i`. This covers Nesterov-type steps whose total displacement has that form.
* `scalarSlope_keeps_orthogonal` holds for any step sizes. Singleton batches give SGD and
  `batch := fun _ => Finset.univ` gives full-batch updates. `heavyBall_keeps_orthogonal` tracks
  velocity and position when the initial velocity lies in the data span. `dot_zero_on_span` writes
  a span member as a finite combination and applies the same finite-sum theorem.
* The two-run theorems concern momentum-free updates. `predictionRun` reads the head through
  its training predictions. `training_predictions_eq` turns an orthogonal difference into equal
  predictions. With shared batches and the same prediction-based coefficients, `coupled_difference`,
  `coupled_predictions` and `coupled_query_gap` propagate the initial difference, agreement on
  the data and the initial gap at each query.
* Split a query into a part in the data span and an orthogonal residual. For initial orthogonal
  differences of norm at most `B ≥ 0`, `query_gap_upper` bounds the absolute score gap by
  `B * eucNorm residual` via Cauchy–Schwarz. `query_gap_attained` chooses one initial difference
  that reaches this bound at every step. Together these give the largest persistent gap.
  The proofs call `ConstructiveSynthesis.SGDTracking.linearHead_ood_freedom_upper` and
  `ConstructiveSynthesis.SGDTracking.linearHead_ood_freedom_attained`, respectively.
* `diagonal_preconditioner_moves_orthogonal` scales a feature combination out of the span.
  `state_coefficient_separates_predictions` separates two runs by reading an orthogonal
  coordinate. `different_batches_separate_predictions` changes only the sampled batch.
  `initial_velocity_moves_orthogonal` lets an off-span velocity reach the position.

Told beside

* `Becoming.EndogenousOrder.OrderUpdater.posAt_eq_init_of_never` keeps an item's position at its
  initial value when feedback never reaches it. Here the data never read an orthogonal direction.
* The third conjunct of `ConstructiveSynthesis.SGDTracking.contrastive_step_margin_gain` is the one-step case of `trajectory_keeps_orthogonal` with feature `x_pos - x_neg`.
* At positive radius, `query_gap_attained` and the upper bound admit a positive gap exactly when
  the residual is nonzero. For a nonzero query in the full linear-head class, allowing arbitrary
  radii gives the linear-head reading of `Becoming.Learning.Free` at that query. This is the
  linear analogue of `Becoming.FreeMass.free_all_wrong`. The connections to these two core declarations are readings here.
-/

namespace ProbabilisticLearning.UpdatesKeepFree

open ConstructiveSynthesis.SGDTracking

variable {n d : ℕ} (x : Fin n → Fin d → ℝ) (batch : ℕ → Finset (Fin n))
variable (c : ℕ → (Fin d → ℝ) → Fin n → ℝ) (a : ℕ → (Fin n → ℝ) → Fin n → ℝ)

/-- Each step subtracts the chosen linear combination of the current batch's features. -/
noncomputable def featureRun (start : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => start
  | t + 1 =>
    let w := featureRun start t
    w - ∑ i ∈ batch t, c t w i • x i

/-- Every realized sequence of feature-combination steps preserves each orthogonal score. -/
theorem trajectory_keeps_orthogonal (w : ℕ → Fin d → ℝ)
    (step : ∀ t, w (t + 1) = w t - ∑ i ∈ batch t, c t (w t) i • x i) (k : Fin d → ℝ)
    (hk : IsOrthogonalTo (Set.range x) k) (t : ℕ) :
    eucDot k (w t) = eucDot k (w 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [step, eucDot_sub_right, eucDot_finset_sum_zero _ (Set.range x) x _
      (fun i _ => Set.mem_range_self i) hk, sub_zero, ih]

/-- A shared coefficient schedule reads a head through the vector of training predictions. -/
noncomputable def predictionRun (start : Fin d → ℝ) : ℕ → Fin d → ℝ :=
  featureRun x batch (fun t w => a t (fun i => eucDot (x i) w)) start

/-- The scalar slope can be a squared or logistic loss derivative or any selected hinge-loss subgradient. -/
theorem scalarSlope_keeps_orthogonal (η : ℕ → ℝ) (start k : Fin d → ℝ)
    (hk : IsOrthogonalTo (Set.range x) k) (t : ℕ) (slope : ℕ → Fin n → ℝ → ℝ) :
    eucDot k (predictionRun x batch (fun s p i => η s * slope s i (p i)) start t) =
      eucDot k start :=
  trajectory_keeps_orthogonal x batch (fun s w i => η s * slope s i (eucDot (x i) w))
    (predictionRun x batch (fun s p i => η s * slope s i (p i)) start) (fun _ => rfl) k hk t

/-- A probe orthogonal to every training feature vanishes on their span. -/
theorem dot_zero_on_span {k u : Fin d → ℝ} (hk : IsOrthogonalTo (Set.range x) k)
    (hu : u ∈ Submodule.span ℝ (Set.range x)) : eucDot k u = 0 := by
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  exact eucDot_finset_sum_zero Finset.univ (Set.range x) x b (fun i _ => Set.mem_range_self i) hk

/-- With initial velocity in the data span, heavy-ball momentum preserves each orthogonal position score. -/
theorem heavyBall_keeps_orthogonal (w v : ℕ → Fin d → ℝ) (β : ℕ → ℝ)
    (v₀ : v 0 ∈ Submodule.span ℝ (Set.range x))
    (velocity : ∀ t, v (t + 1) = β t • v t + ∑ i ∈ batch t, c t (w t) i • x i)
    (position : ∀ t, w (t + 1) = w t - v (t + 1))
    (k : Fin d → ℝ) (hk : IsOrthogonalTo (Set.range x) k) (t : ℕ) :
    eucDot k (v t) = 0 ∧ eucDot k (w t) = eucDot k (w 0) := by
  induction t with
  | zero => exact ⟨dot_zero_on_span x hk v₀, rfl⟩
  | succ t ih =>
    have hv : eucDot k (v (t + 1)) = 0 := by
      rw [velocity, eucDot_add_right, eucDot_smul_right, ih.1, mul_zero,
        eucDot_finset_sum_zero _ (Set.range x) x _ (fun i _ => Set.mem_range_self i) hk, zero_add]
    exact ⟨hv, by rw [position, eucDot_sub_right, hv, sub_zero, ih.2]⟩

/-- Heads with an orthogonal difference agree on every training prediction. -/
theorem training_predictions_eq {u v : Fin d → ℝ}
    (h₀ : IsOrthogonalTo (Set.range x) (u - v)) (i : Fin n) :
    eucDot (x i) u = eucDot (x i) v := by
  apply sub_eq_zero.mp
  rw [← eucDot_sub_right, eucDot_comm]
  exact h₀ (x i) (Set.mem_range_self i)

section Coupled

variable {u v : Fin d → ℝ} (h₀ : IsOrthogonalTo (Set.range x) (u - v))
include h₀

/-- The initial orthogonal difference persists under the same batches and prediction-based schedule. -/
theorem coupled_difference (t : ℕ) :
    predictionRun x batch a u t - predictionRun x batch a v t = u - v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have orth : IsOrthogonalTo (Set.range x)
        (predictionRun x batch a u t - predictionRun x batch a v t) := ih.symm ▸ h₀
    have same := funext (training_predictions_eq x orth)
    change (predictionRun x batch a u t - ∑ i ∈ batch t,
      a t (fun j => eucDot (x j) (predictionRun x batch a u t)) i • x i) -
      (predictionRun x batch a v t - ∑ i ∈ batch t,
      a t (fun j => eucDot (x j) (predictionRun x batch a v t)) i • x i) = u - v
    rw [same, sub_sub_sub_cancel_right, ih]

/-- Coupled momentum-free runs with an orthogonal initial difference agree on all training features. -/
theorem coupled_predictions (t : ℕ) (i : Fin n) :
    eucDot (x i) (predictionRun x batch a u t) = eucDot (x i) (predictionRun x batch a v t) :=
  training_predictions_eq x (by rwa [coupled_difference x batch a h₀ t]) i

/-- At any query the score difference equals the initial difference evaluated on the query. -/
theorem coupled_query_gap (h : Fin d → ℝ) (t : ℕ) :
    eucDot (predictionRun x batch a u t) h - eucDot (predictionRun x batch a v t) h =
      eucDot (u - v) h := by
  rw [← eucDot_sub_left, coupled_difference x batch a h₀ t]

/-- A norm bound on the initial difference bounds the query gap at every time. -/
theorem query_gap_upper (h par residual : Fin d → ℝ) (split : h = par + residual)
    (hp : par ∈ Submodule.span ℝ (Set.range x)) {B : ℝ} (bound : eucNorm (u - v) ≤ B) (t : ℕ) :
    |eucDot (predictionRun x batch a u t) h - eucDot (predictionRun x batch a v t) h| ≤
      B * eucNorm residual := by
  rw [coupled_query_gap x batch a h₀]
  exact linearHead_ood_freedom_upper (Set.range x) h par residual split
    (fun _ orth => dot_zero_on_span x orth hp) (u - v) bound h₀

end Coupled

/-- From every base head, one initial difference attains the residual bound simultaneously at all times. -/
theorem query_gap_attained (base h par residual : Fin d → ℝ) (split : h = par + residual)
    (hp : par ∈ Submodule.span ℝ (Set.range x)) (hr : IsOrthogonalTo (Set.range x) residual)
    {B : ℝ} (hB : 0 ≤ B) :
    ∃ u, eucNorm (u - base) ≤ B ∧ IsOrthogonalTo (Set.range x) (u - base) ∧
      ∀ t, eucDot (predictionRun x batch a u t) h - eucDot (predictionRun x batch a base t) h =
        B * eucNorm residual := by
  obtain ⟨δ, bound, orth, attains, _⟩ := linearHead_ood_freedom_attained (Set.range x)
    h par residual split (fun _ hk => dot_zero_on_span x hk hp) hr hB
  have diff : δ + base - base = δ := add_sub_cancel_right δ base
  refine ⟨δ + base, diff.symm ▸ bound, diff.symm ▸ orth, fun t => ?_⟩
  rw [coupled_query_gap x batch a (diff.symm ▸ orth), diff, attains]

/-- Diagonal scaling takes a singleton feature increment out of its span and changes an orthogonal score. -/
theorem diagonal_preconditioner_moves_orthogonal :
    let x : Fin 1 → Fin 2 → ℝ := fun _ => ![1, 1]
    let k : Fin 2 → ℝ := ![1, -1]
    let scale : Fin 2 → ℝ := ![1, 2]
    let c : Fin 1 → ℝ := fun _ => 1
    let w₀ : Fin 2 → ℝ := 0
    let w₁ := w₀ - scale * ∑ i, c i • x i
    IsOrthogonalTo (Set.range x) k ∧
      w₀ - w₁ ∉ Submodule.span ℝ (Set.range x) ∧ eucDot k w₁ ≠ eucDot k w₀ := by
  intro x k scale c w₀ w₁
  have hk : IsOrthogonalTo (Set.range x) k := by
    rintro _ ⟨i, rfl⟩
    norm_num [x, k, eucDot, Fin.sum_univ_two]
  have moved : eucDot k w₁ ≠ eucDot k w₀ := by
    norm_num [w₁, w₀, scale, c, x, k, eucDot, Fin.sum_univ_one, Fin.sum_univ_two]
  refine ⟨hk, fun hs => moved ?_, moved⟩
  exact (sub_eq_zero.mp ((eucDot_sub_right k w₀ w₁).symm.trans (dot_zero_on_span x hk hs))).symm

/-- Reading the second coordinate in the coefficient separates initially equal predictions on the first. -/
theorem state_coefficient_separates_predictions :
    let x : Fin 1 → Fin 2 → ℝ := fun _ => ![1, 0]
    let u : Fin 2 → ℝ := 0
    let v : Fin 2 → ℝ := ![0, 1]
    let run := featureRun x (fun _ => Finset.univ) (fun _ w _ => w 1)
    IsOrthogonalTo (Set.range x) (u - v) ∧ eucDot (x 0) u = eucDot (x 0) v ∧
      eucDot (x 0) (run u 1) = 0 ∧ eucDot (x 0) (run v 1) = -1 := by
  dsimp only
  constructor
  · rintro _ ⟨i, rfl⟩
    norm_num [eucDot, Fin.sum_univ_two]
  · norm_num [featureRun, eucDot, Fin.sum_univ_two, Fin.sum_univ_one]

/-- Two singleton batches give different training predictions from the same head and coefficient schedule. -/
theorem different_batches_separate_predictions :
    let x : Fin 2 → Fin 1 → ℝ := ![1, 2]
    let run := fun i : Fin 2 => predictionRun x (fun _ => {i}) (fun _ _ _ => 1) 0
    eucDot (x 0) (run 0 1) ≠ eucDot (x 0) (run 1 1) := by
  norm_num [predictionRun, featureRun, eucDot, Fin.sum_univ_one]

/-- Unit momentum carries an initial orthogonal velocity into the position even with zero coefficients. -/
theorem initial_velocity_moves_orthogonal :
    let x : Fin 1 → Fin 2 → ℝ := fun _ => ![1, 0]
    let k : Fin 2 → ℝ := ![0, 1]
    let v₀ := k
    let v₁ := (1 : ℝ) • v₀ + ∑ i, (0 : ℝ) • x i
    let w₀ : Fin 2 → ℝ := 0
    IsOrthogonalTo (Set.range x) k ∧
      v₀ ∉ Submodule.span ℝ (Set.range x) ∧ eucDot k (w₀ - v₁) ≠ eucDot k w₀ := by
  norm_num [IsOrthogonalTo, Set.forall_mem_range, Submodule.mem_span_singleton,
    funext_iff, Fin.forall_fin_succ, eucDot, Fin.sum_univ_one, Fin.sum_univ_two]

end ProbabilisticLearning.UpdatesKeepFree

open ProbabilisticLearning.UpdatesKeepFree

