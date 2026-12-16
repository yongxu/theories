import Becoming.Kernel.Modal
import StatisticalLearningBounds.HomogeneousKKTImplicitBias
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-!
# Two-Timescale Transformer Training & In-Context Learning (`StatisticalLearningBounds.AttentionTrainingAndICL`)

Formalizes three coupled pillars of Transformer attention training, fast-timescale in-context
learning (ICL), and two-layer causal induction-head emergence:

## Main Results

1. **Tarzanagh–Li–Thrampoulidis–Oymak Single-Layer Softmax Attention-SVM:**
   - `attnTrain_softmax_score_grad_alignment`: exact Fréchet derivative of the softmax-weighted
     value readout and logistic prompt objective, exhibiting the token-advantage structure
     `∑ p_t (v_t - v̄) • k_t` and competing-token margin form `∑ p_t (v̄ - v_t) • (k_* - k_t)`.
   - `attnTrain_locally_optimal_token_svm_kkt`: any diverging aligned attention sequence
     `w_n / ‖w_n‖ → u` separating a locally optimal token `t_*` from its active SVM support
     rescales to `W = c • u` satisfying all four Tarzanagh hard-margin Attention-SVM KKT
     conditions (`attnTrain_TokenSVMKkt`).
   - `attnTrain_suboptimal_token_local_kkt_wall`: explicit 3-token, 2D witness where token `0`
     satisfies exact Attention-SVM KKT conditions yet achieves strictly worse logistic loss
     than the globally optimal token `2`.

2. **Fast-Timescale ICL vs. Slow-Weight Blindness:**
   - `iclHead_linear_attn_eq_one_step_gd`: explicit `(d + 1)`-dimensional linear-attention
     projection `(W_Q, W_K, W_V)` over context pairs `(x_i, y_i)` computes the exact output
     of one step of squared-loss gradient descent `ImplicitBias.gdStep x y η 0`.
   - `iclHead_zero_weight_update_continuous_hijack_wall`: holding `(W_Q, W_K, W_V)` strictly
     constant (zero weight update), varying a continuous prefix token key `k₁(α) = ![α, 1]`
     flips the continuous softmax prediction from `+` to `-` (`→ -1`), inducing a
     `Becoming.Kernel.Modal.FiberSplit` that refutes every weight-only certificate via
     `Becoming.Kernel.Modal.agree_refutes_closed_cert`.

3. **Two-Layer Causal Induction Head Emergence & 1-Layer Bigram Wall:**
   - `iclHead_stage1_prev_token_alignment`: Stage-1 cross-entropy negative gradient with
     respect to Layer-1 causal attention logits strictly reinforces the shift-1 previous-token
     slot (`j = i₀ - 1`) and suppresses every other causal slot (`j ≠ i₀ - 1`).
   - `iclHead_stage2_induction_copy_exact`: once Layer 1 concentrates on `i - 1` and Layer 2
     matches the query against shifted keys to copy `x_i`, the composed 2-layer causal head
     converges to exact next-token bigram copy with cross-entropy `→ 0` as logit scale `β → +∞`.
   - `iclHead_single_layer_cannot_solve_bigram_wall`: explicit finite context witness
     `![0, 2, 1, 2]` vs. `![1, 2, 0, 2]` proving every 1-layer position-blind softmax head
     produces identical outputs across distinct preceding tokens `0 ≠ 1` before `q = 2`
     (`FiberSplit` impossibility wall), whereas the 2-layer induction head separates them.
-/

namespace StatisticalLearningBounds.AttentionTrainingAndICL

open PassThrough StatisticalLearningBounds.ImplicitBias
  StatisticalLearningBounds.MaxMarginOptimizerGeometry
  Becoming.Kernel.Modal
open scoped BigOperators Topology
open Classical

/-! ## 1. Continuous Softmax, Concentration, & Exact Score Gradient -/

/-- Continuous finite softmax probability `exp(z t) / ∑ s, exp(z s)`. -/
noncomputable def attnTrain_softmax {T : ℕ} (z : Fin T → ℝ) (t : Fin T) : ℝ :=
  Real.exp (z t) / ∑ s : Fin T, Real.exp (z s)

/-- Softmax denominator `∑ s, exp(z s)` is strictly positive for `1 ≤ T`. -/
theorem attnTrain_softmax_denom_pos {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) :
    0 < ∑ s : Fin T, Real.exp (z s) :=
  Finset.sum_pos (fun s _ => Real.exp_pos (z s)) ⟨⟨0, hT⟩, Finset.mem_univ _⟩

/-- Every softmax weight is strictly positive when `1 ≤ T`. -/
theorem attnTrain_softmax_pos {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) (t : Fin T) :
    0 < attnTrain_softmax z t :=
  div_pos (Real.exp_pos (z t)) (attnTrain_softmax_denom_pos hT z)

/-- Softmax weights sum to `1` when `1 ≤ T`. -/
theorem attnTrain_softmax_sum_one {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) :
    ∑ t : Fin T, attnTrain_softmax z t = 1 := by
  unfold attnTrain_softmax
  rw [← Finset.sum_div]
  exact div_self (attnTrain_softmax_denom_pos hT z).ne'

/-- Every softmax weight is at most `1` when `1 ≤ T`. -/
theorem attnTrain_softmax_le_one {T : ℕ} (hT : 1 ≤ T) (z : Fin T → ℝ) (t : Fin T) :
    attnTrain_softmax z t ≤ 1 := by
  calc attnTrain_softmax z t
      ≤ ∑ s : Fin T, attnTrain_softmax z s :=
        Finset.single_le_sum (fun s _ => (attnTrain_softmax_pos hT z s).le) (Finset.mem_univ t)
    _ = 1 := attnTrain_softmax_sum_one hT z

/-- **Softmax Concentration Under Diverging Logit Gap (`attnTrain_softmax_concentrates_of_gap`):**
If `logits β i₀ - logits β i → +∞` for all `i ≠ i₀`, then `softmax (logits β) i₀ → 1` and
`softmax (logits β) i → 0` for all `i ≠ i₀`. -/
theorem attnTrain_softmax_concentrates_of_gap {n : ℕ} (hn : 1 ≤ n) (i₀ : Fin n)
    (logits : ℝ → Fin n → ℝ)
    (hGap : ∀ i : Fin n, i ≠ i₀ →
      Filter.Tendsto (fun β => logits β i₀ - logits β i) Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun β => attnTrain_softmax (logits β) i₀) Filter.atTop (𝓝 1) ∧
    (∀ i : Fin n, i ≠ i₀ →
      Filter.Tendsto (fun β => attnTrain_softmax (logits β) i) Filter.atTop (𝓝 0)) := by
  let invP : ℝ → ℝ := fun β =>
    1 + ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(logits β i₀ - logits β i))
  have hInvEq : ∀ β : ℝ, attnTrain_softmax (logits β) i₀ = (invP β)⁻¹ := by
    intro β
    unfold attnTrain_softmax
    have hExpPos : 0 < Real.exp (logits β i₀) := Real.exp_pos _
    have hSumSplit :
        (∑ i : Fin n, Real.exp (logits β i)) / Real.exp (logits β i₀) = invP β := by
      rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), div_self hExpPos.ne']
      dsimp only [invP]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Real.exp_sub]
      congr 1
      ring
    rw [← hSumSplit, inv_div]
  have hSumZero : Filter.Tendsto
      (fun β => ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(logits β i₀ - logits β i)))
      Filter.atTop (𝓝 0) := by
    have hZeroEq : (0 : ℝ) = ∑ _ ∈ Finset.univ.erase i₀, (0 : ℝ) := by simp
    rw [hZeroEq]
    refine tendsto_finsetSum (Finset.univ.erase i₀) fun i hi => ?_
    have hNe : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hNeg : Filter.Tendsto (fun β => -(logits β i₀ - logits β i)) Filter.atTop Filter.atBot :=
      Filter.tendsto_neg_atBot_iff.mpr (hGap i hNe)
    exact Real.tendsto_exp_atBot.comp hNeg
  have hInvTend : Filter.Tendsto invP Filter.atTop (𝓝 1) := by
    have hAdd : Filter.Tendsto
        (fun β => 1 + ∑ i ∈ Finset.univ.erase i₀, Real.exp (-(logits β i₀ - logits β i)))
        Filter.atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hSumZero
    rw [add_zero] at hAdd
    exact hAdd
  have hMain : Filter.Tendsto (fun β => attnTrain_softmax (logits β) i₀) Filter.atTop (𝓝 1) := by
    have hFunEq : (fun β => attnTrain_softmax (logits β) i₀) = fun β => (invP β)⁻¹ :=
      funext hInvEq
    rw [hFunEq]
    simpa using hInvTend.inv₀ one_ne_zero
  refine ⟨hMain, fun i hi => ?_⟩
  have hUpperTend : Filter.Tendsto
      (fun β => 1 - attnTrain_softmax (logits β) i₀) Filter.atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hMain
  have hLowerEv : ∀ᶠ β in Filter.atTop, (0 : ℝ) ≤ attnTrain_softmax (logits β) i :=
    Filter.Eventually.of_forall fun β => (attnTrain_softmax_pos hn (logits β) i).le
  have hUpperEv : ∀ᶠ β in Filter.atTop,
      attnTrain_softmax (logits β) i ≤ 1 - attnTrain_softmax (logits β) i₀ := by
    refine Filter.Eventually.of_forall fun β => ?_
    have hEraseLe : attnTrain_softmax (logits β) i ≤
        ∑ s ∈ Finset.univ.erase i₀, attnTrain_softmax (logits β) s :=
      Finset.single_le_sum (fun s _ => (attnTrain_softmax_pos hn (logits β) s).le)
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    have hSum1 : ∑ s : Fin n, attnTrain_softmax (logits β) s = 1 :=
      attnTrain_softmax_sum_one hn (logits β)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hSum1
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTend hLowerEv hUpperEv

/-- Softmax-weighted expectation `∑ t, softmax(z)_t * v_t`. -/
noncomputable def attnTrain_softmaxWeighted {T : ℕ} (z v : Fin T → ℝ) : ℝ :=
  ∑ t : Fin T, attnTrain_softmax z t * v t

/-- Exact Fréchet derivative of `z ↦ attnTrain_softmaxWeighted z v` at `z`:
`eucDotCLM (fun t => p_t * (v_t - ∑ s, p_s * v_s))`. -/
theorem attnTrain_softmaxWeighted_hasFDerivAt {T : ℕ} (hT : 1 ≤ T)
    (z v : Fin T → ℝ) :
    HasFDerivAt (fun u => attnTrain_softmaxWeighted u v)
      (eucDotCLM (fun t => attnTrain_softmax z t * (v t - attnTrain_softmaxWeighted z v))) z := by
  let Z : (Fin T → ℝ) → ℝ := fun u => ∑ s : Fin T, Real.exp (u s)
  let N : (Fin T → ℝ) → ℝ := fun u => ∑ s : Fin T, Real.exp (u s) * v s
  have hProj : ∀ s : Fin T,
      HasFDerivAt (fun u : Fin T → ℝ => u s)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) s) z :=
    fun s => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) s).hasFDerivAt
  have hZ : HasFDerivAt Z
      (∑ s ∈ (Finset.univ : Finset (Fin T)),
        Real.exp (z s) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) s) z := by
    refine HasFDerivAt.fun_sum fun s _ => (hProj s).exp
  have hN : HasFDerivAt N
      (∑ s ∈ (Finset.univ : Finset (Fin T)),
        (Real.exp (z s) * v s) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T => ℝ) s) z := by
    refine HasFDerivAt.fun_sum fun s _ => ?_
    convert ((hProj s).exp.mul_const (v s)) using 1
    ext h
    simp [smul_eq_mul]
    ring
  have hZpos : 0 < Z z := attnTrain_softmax_denom_pos hT z
  have hFunEq : (fun u => attnTrain_softmaxWeighted u v) = fun u => N u * (Z u)⁻¹ := by
    funext u
    unfold attnTrain_softmaxWeighted attnTrain_softmax
    dsimp only [N, Z]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, div_eq_mul_inv]
  rw [hFunEq]
  have hZInv := ((hasDerivAt_inv hZpos.ne').hasFDerivAt).comp z hZ
  convert hN.mul hZInv using 1
  ext h
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, eucDotCLM, ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk, AddHom.coe_mk]
  unfold eucDot attnTrain_softmaxWeighted attnTrain_softmax
  have hOutEq :
      (∑ t : Fin T, (Real.exp (z t) / ∑ s : Fin T, Real.exp (z s)) * v t) = N z / Z z := by
    dsimp only [N, Z]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  have hZEq : (∑ s : Fin T, Real.exp (z s)) = Z z := rfl
  rw [hOutEq]
  simp_rw [hZEq]
  have hRHS :
      (∑ t : Fin T, (Real.exp (z t) / Z z) * (v t - N z / Z z) * h t) =
        (∑ t : Fin T, Real.exp (z t) * v t * h t) / Z z -
          (N z / Z z ^ 2) * ∑ t : Fin T, Real.exp (z t) * h t := by
    have hTerm : ∀ t : Fin T,
        (Real.exp (z t) / Z z) * (v t - N z / Z z) * h t =
          (Real.exp (z t) * v t * h t) / Z z - (N z / Z z ^ 2) * (Real.exp (z t) * h t) := by
      intro t
      field_simp [hZpos.ne']
    simp_rw [hTerm, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  rw [hRHS]
  field_simp [hZpos.ne']
  ring

/-! ### Softmax Attention Readout, Logistic Value Objective, & Score Gradient Alignment -/

/-- Single-layer softmax attention scalar value readout `∑ t, softmax(⟨k_s, w⟩)_t * v_t`. -/
noncomputable def attnTrain_attnOut {T d : ℕ} (k : Fin T → Fin d → ℝ) (v : Fin T → ℝ)
    (w : Fin d → ℝ) : ℝ :=
  attnTrain_softmaxWeighted (fun t => eucDot (k t) w) v

/-- Binary logistic loss `log (1 + exp (-u))`. -/
noncomputable def attnTrain_logisticLoss (u : ℝ) : ℝ :=
  Real.log (1 + Real.exp (-u))

/-- Exact derivative of `attnTrain_logisticLoss`: `-(1 / (1 + exp u))`. -/
theorem attnTrain_logisticLoss_hasDerivAt (u : ℝ) :
    HasDerivAt attnTrain_logisticLoss (-(1 / (1 + Real.exp u))) u := by
  have hDenPos : 0 < 1 + Real.exp (-u) := by positivity
  have hExp : HasDerivAt (fun x : ℝ => 1 + Real.exp (-x)) (-Real.exp (-u)) u := by
    have hNeg : HasDerivAt (fun x : ℝ => -x) (-1) u := (hasDerivAt_id u).neg
    convert (hNeg.exp).const_add 1 using 1
    ring
  have hLog := hExp.log hDenPos.ne'
  convert hLog using 1
  have hExpPos : 0 < Real.exp u := Real.exp_pos u
  rw [Real.exp_neg]
  field_simp [hExpPos.ne']
  ring

/-- Advantage-weighted key sum `∑ t, (p_t * (v_t - v̄)) • k_t` equals the competing-margin sum
`∑ t, (p_t * (v̄ - v_t)) • (k t₀ - k t)` for any reference token `t₀ : Fin T`. -/
theorem attnTrain_advantage_sum_eq_diff_sum {T d : ℕ} (hT : 1 ≤ T)
    (z v : Fin T → ℝ) (k : Fin T → Fin d → ℝ) (t₀ : Fin T) :
    (∑ t : Fin T, (attnTrain_softmax z t * (v t - attnTrain_softmaxWeighted z v)) • k t) =
      ∑ t : Fin T, (attnTrain_softmax z t * (attnTrain_softmaxWeighted z v - v t)) •
        (k t₀ - k t) := by
  let vBar := attnTrain_softmaxWeighted z v
  have hZero : ∑ t : Fin T, attnTrain_softmax z t * (vBar - v t) = 0 := by
    have h1 : ∑ t : Fin T, attnTrain_softmax z t * (vBar - v t) =
        vBar * (∑ t : Fin T, attnTrain_softmax z t) - ∑ t : Fin T, attnTrain_softmax z t * v t := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, mul_comm _ vBar]
    rw [h1, attnTrain_softmax_sum_one hT z, mul_one]
    exact sub_self vBar
  have hExpand :
      ∑ t : Fin T, (attnTrain_softmax z t * (vBar - v t)) • (k t₀ - k t) =
        (∑ t : Fin T, attnTrain_softmax z t * (vBar - v t)) • k t₀ -
          ∑ t : Fin T, (attnTrain_softmax z t * (vBar - v t)) • k t := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  rw [hExpand, hZero, zero_smul, zero_sub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← neg_smul]
  congr 1
  ring

/-- **Softmax Score Gradient Alignment (`attnTrain_softmax_score_grad_alignment`):**
For a prompt with keys `k : Fin T → Fin d → ℝ`, values `v : Fin T → ℝ`, and target sign `y : ℝ`:
1. `w ↦ attnTrain_attnOut k v w` has Fréchet gradient `∑ t, (p_t * (v_t - v̄)) • k_t`;
2. The logistic objective `w ↦ attnTrain_logisticLoss (y * attnTrain_attnOut k v w)` has exact
   Fréchet gradient `(-(y / (1 + exp (y * v̄)))) • ∑ t, (p_t * (v_t - v̄)) • k_t`; and
3. For any reference token `t₀`, the negative gradient aligns as
   `(y / (1 + exp (y * v̄))) • ∑ t, (p_t * (v̄ - v_t)) • (k t₀ - k t)`. -/
theorem attnTrain_softmax_score_grad_alignment {T d : ℕ} (hT : 1 ≤ T)
    (k : Fin T → Fin d → ℝ) (v : Fin T → ℝ) (y : ℝ) (w : Fin d → ℝ) :
    let p := attnTrain_softmax (fun t => eucDot (k t) w)
    let vBar := attnTrain_attnOut k v w
    let advGrad := ∑ t : Fin T, (p t * (v t - vBar)) • k t
    let coeff := -(y / (1 + Real.exp (y * vBar)))
    HasFDerivAt (attnTrain_attnOut k v) (eucDotCLM advGrad) w ∧
    HasFDerivAt (fun u => attnTrain_logisticLoss (y * attnTrain_attnOut k v u))
      (eucDotCLM (coeff • advGrad)) w ∧
    ∀ t₀ : Fin T,
      (-(coeff • advGrad)) =
        (y / (1 + Real.exp (y * vBar))) •
          ∑ t : Fin T, (p t * (vBar - v t)) • (k t₀ - k t) := by
  intro p vBar advGrad coeff
  let L : (Fin d → ℝ) →L[ℝ] (Fin T → ℝ) :=
    ContinuousLinearMap.pi fun t => eucDotCLM (k t)
  have hLin : HasFDerivAt (fun u t => eucDot (k t) u) L w := by
    have hFun : (fun u t => eucDot (k t) u) = ⇑L := rfl
    rw [hFun]
    exact L.hasFDerivAt
  have hOut : HasFDerivAt (attnTrain_attnOut k v) (eucDotCLM advGrad) w := by
    have hComp := (attnTrain_softmaxWeighted_hasFDerivAt hT (fun t => eucDot (k t) w) v).comp w hLin
    convert hComp using 1
    ext h
    unfold advGrad
    simp only [L, ContinuousLinearMap.comp_apply, eucDotCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk]
    unfold eucDot
    simp only [ContinuousLinearMap.pi_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    dsimp only [p, vBar, attnTrain_attnOut, eucDot]
    change (∑ x : Fin d,
        attnTrain_softmax (fun t => ∑ i : Fin d, k t i * w i) t *
          (v t - attnTrain_softmaxWeighted (fun t => ∑ i : Fin d, k t i * w i) v) *
          k t x * h x) =
      attnTrain_softmax (fun t => ∑ i : Fin d, k t i * w i) t *
        (v t - attnTrain_softmaxWeighted (fun t => ∑ i : Fin d, k t i * w i) v) *
        ∑ x : Fin d, k t x * h x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hLoss : HasFDerivAt (fun u => attnTrain_logisticLoss (y * attnTrain_attnOut k v u))
      (eucDotCLM (coeff • advGrad)) w := by
    have hScaled : HasFDerivAt (fun u => y * attnTrain_attnOut k v u) (y • eucDotCLM advGrad) w :=
      hOut.const_mul y
    have hLog := (attnTrain_logisticLoss_hasDerivAt (y * vBar)).hasFDerivAt.comp w hScaled
    convert hLog using 1
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, eucDotCLM,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [eucDot_smul_left]
    dsimp only [coeff]
    ring
  refine ⟨hOut, hLoss, fun t₀ => ?_⟩
  rw [← neg_smul, show -coeff = y / (1 + Real.exp (y * vBar)) by dsimp only [coeff]; ring]
  congr 1
  exact attnTrain_advantage_sum_eq_diff_sum hT (fun t => eucDot (k t) w) v k t₀

/-! ## 2. Tarzanagh Hard-Margin Attention-SVM KKT & Local Suboptimality Wall -/

/-- Exact KKT conditions (`primalFeasible`, `dualNonneg`, `compSlack`, `stationarity`) for the
Tarzanagh hard-margin Attention-SVM selecting token `tStar` over competing tokens `t ≠ tStar`:
`min (1/2) ‖w‖²  s.t.  ⟨w, k_{tStar} - k_t⟩ ≥ 1  (∀ t ≠ tStar)`. -/
structure attnTrain_TokenSVMKkt {T d : ℕ} (k : Fin T → Fin d → ℝ) (tStar : Fin T)
    (w : Fin d → ℝ) (lam : Fin T → ℝ) : Prop where
  primalFeasible : ∀ t : Fin T, t ≠ tStar → 1 ≤ eucDot w (k tStar - k t)
  dualNonneg : ∀ t : Fin T, 0 ≤ lam t
  compSlack : ∀ t : Fin T, t ≠ tStar → lam t * (eucDot w (k tStar - k t) - 1) = 0
  stationarity : w = ∑ t : Fin T, lam t • (k tStar - k t)

/-- Negative gradient `-∇_w attnTrain_logisticLoss (y * attnTrain_attnOut k v w)` in
competing-token advantage form. -/
noncomputable def attnTrain_promptNegGrad {T d : ℕ} (k : Fin T → Fin d → ℝ) (v : Fin T → ℝ)
    (y : ℝ) (w : Fin d → ℝ) : Fin d → ℝ :=
  (y / (1 + Real.exp (y * attnTrain_attnOut k v w))) •
    ∑ t : Fin T,
      (attnTrain_softmax (fun s => eucDot (k s) w) t *
        (v t - attnTrain_attnOut k v w)) • k t

/-- Helper: `eucDot` distributes over finite sums on the right. -/
theorem attnTrain_eucDot_sum_right {ι : Type*} {d : ℕ} (x : Fin d → ℝ) (s : Finset ι)
    (f : ι → Fin d → ℝ) :
    eucDot x (∑ i ∈ s, f i) = ∑ i ∈ s, eucDot x (f i) := by
  rw [eucDot_comm]
  unfold eucDot
  simp_rw [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **Locally Optimal Token Attention-SVM KKT (`attnTrain_locally_optimal_token_svm_kkt`):**
Given `2 ≤ T`, prompt `(k, v)` with label `y > 0`, target token `tStar`, and a diverging
sequence `w n` (`‖w n‖ → +∞`, `w n / ‖w n‖ → u` with `‖u‖ = 1`) satisfying:
1. `u` strictly separates `tStar` from competing tokens (`0 < γ_min = min_{t ≠ tStar} ⟨u, k_* - k_t⟩`);
2. `tStar` is locally optimal against its SVM-support tokens (`⟨u, k_* - k_t⟩ = γ_min → v_t < v_*`);
3. The negative gradient aligns with `w_n` (`⟨w_n / ‖w_n‖, g_n / ‖g_n‖⟩ → 1`);
then the rescaled direction `W = γ_min⁻¹ • u` admits dual multipliers `lam : Fin T → ℝ`
satisfying all four Tarzanagh Attention-SVM KKT conditions (`attnTrain_TokenSVMKkt`). -/
theorem attnTrain_locally_optimal_token_svm_kkt {T d : ℕ} (hT : 2 ≤ T)
    (k : Fin T → Fin d → ℝ) (v : Fin T → ℝ) {y : ℝ} (hy : 0 < y)
    (tStar : Fin T) (w : ℕ → Fin d → ℝ) (u : Fin d → ℝ)
    (huNorm : eucNorm u = 1)
    (hNormTop : Filter.Tendsto (fun n => eucNorm (w n)) Filter.atTop Filter.atTop)
    (hDir : Filter.Tendsto (fun n => (eucNorm (w n))⁻¹ • w n) Filter.atTop (𝓝 u))
    (hSep :
      let comp : Finset (Fin T) := Finset.univ.erase tStar
      let hCompNE : comp.Nonempty := by
        have hCard : 1 ≤ comp.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ tStar), Finset.card_fin]
          omega
        exact Finset.card_pos.mp hCard
      0 < comp.inf' hCompNE (fun t => eucDot u (k tStar - k t)))
    (hLocalOpt :
      let comp : Finset (Fin T) := Finset.univ.erase tStar
      let hCompNE : comp.Nonempty := by
        have hCard : 1 ≤ comp.card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ tStar), Finset.card_fin]
          omega
        exact Finset.card_pos.mp hCard
      let γMin := comp.inf' hCompNE (fun t => eucDot u (k tStar - k t))
      ∀ t : Fin T, t ≠ tStar → eucDot u (k tStar - k t) = γMin → v t < v tStar)
    (hAlign : Filter.Tendsto
      (fun n =>
        let g := attnTrain_promptNegGrad k v y (w n)
        eucDot ((eucNorm (w n))⁻¹ • w n) ((eucNorm g)⁻¹ • g))
      Filter.atTop (𝓝 1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ lam : Fin T → ℝ, attnTrain_TokenSVMKkt k tStar (c • u) lam := by
  have hT1 : 1 ≤ T := le_trans (by decide : 1 ≤ 2) hT
  let comp : Finset (Fin T) := Finset.univ.erase tStar
  have hCompNE : comp.Nonempty := by
    have hCard : 1 ≤ comp.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ tStar), Finset.card_fin]
      omega
    exact Finset.card_pos.mp hCard
  let γU : Fin T → ℝ := fun t => eucDot u (k tStar - k t)
  let γMin : ℝ := comp.inf' hCompNE γU
  have hγMinPos : 0 < γMin := hSep
  have hγMinLe : ∀ t ∈ comp, γMin ≤ γU t := fun t ht => Finset.inf'_le γU ht
  obtain ⟨tMin, htMinMem, htMinEq⟩ := Finset.exists_mem_eq_inf' hCompNE γU
  let dir : ℕ → Fin d → ℝ := fun n => (eucNorm (w n))⁻¹ • w n
  let p : ℕ → Fin T → ℝ := fun n t => attnTrain_softmax (fun s => eucDot (k s) (w n)) t
  let zOff : ℕ → ℝ := fun n => ∑ t ∈ comp, p n t
  have hzOffPos : ∀ n : ℕ, 0 < zOff n := fun n =>
    Finset.sum_pos (fun t _ => attnTrain_softmax_pos hT1 _ t) hCompNE
  let q : ℕ → Fin T → ℝ := fun n t => if t = tStar then 0 else p n t / zOff n
  have hqMem : ∀ n : ℕ, q n ∈ Set.pi Set.univ (fun _ : Fin T => Set.Icc (0 : ℝ) 1) := by
    intro n t _
    by_cases ht : t = tStar
    · simp [q, ht]
    · have htComp : t ∈ comp := Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩
      have hpPos : 0 < p n t := attnTrain_softmax_pos hT1 _ t
      have hzPos : 0 < zOff n := hzOffPos n
      have hLe : p n t ≤ zOff n :=
        Finset.single_le_sum (fun s _ => (attnTrain_softmax_pos hT1 _ s).le) htComp
      simpa [q, ht] using ⟨div_nonneg hpPos.le hzPos.le, (div_le_one hzPos).mpr hLe⟩
  have hCompact : IsCompact (Set.pi Set.univ (fun _ : Fin T => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨qStar, hqStarMem, φ, hφMono, hqTend⟩ := hCompact.tendsto_subseq hqMem
  have hqStarNonneg : ∀ t : Fin T, 0 ≤ qStar t := fun t => (hqStarMem t (Set.mem_univ t)).1
  have hqStarTarget : qStar tStar = 0 := by
    have htTend : Filter.Tendsto (fun n => q (φ n) tStar) Filter.atTop (𝓝 (qStar tStar)) :=
      (continuous_apply tStar).continuousAt.tendsto.comp hqTend
    have hConst : (fun n => q (φ n) tStar) = fun _ => (0 : ℝ) := funext fun n => by simp [q]
    rw [hConst] at htTend
    exact tendsto_nhds_unique htTend tendsto_const_nhds
  have hqCompSum : ∀ n : ℕ, ∑ t ∈ comp, q n t = 1 := by
    intro n
    have hEq : ∑ t ∈ comp, q n t = ∑ t ∈ comp, p n t / zOff n := by
      refine Finset.sum_congr rfl fun t ht => ?_
      have hNe : t ≠ tStar := (Finset.mem_erase.mp ht).1
      simp [q, hNe]
    rw [hEq, ← Finset.sum_div]
    exact div_self (hzOffPos n).ne'
  have hqStarSum : ∑ t ∈ comp, qStar t = 1 := by
    have hSumTend : Filter.Tendsto (fun n => ∑ t ∈ comp, q (φ n) t) Filter.atTop
        (𝓝 (∑ t ∈ comp, qStar t)) :=
      tendsto_finsetSum comp fun t _ => (continuous_apply t).continuousAt.tendsto.comp hqTend
    have hConst : (fun n => ∑ t ∈ comp, q (φ n) t) = fun _ => (1 : ℝ) :=
      funext fun n => hqCompSum (φ n)
    rw [hConst] at hSumTend
    exact tendsto_nhds_unique hSumTend tendsto_const_nhds
  have hDirSub : Filter.Tendsto (fun n => dir (φ n)) Filter.atTop (𝓝 u) :=
    hDir.comp hφMono.tendsto_atTop
  have hNormSub : Filter.Tendsto (fun n => eucNorm (w (φ n))) Filter.atTop Filter.atTop :=
    hNormTop.comp hφMono.tendsto_atTop
  have hContDot : ∀ x : Fin d → ℝ, Continuous (fun z : Fin d → ℝ => eucDot x z) := by
    intro x
    unfold eucDot
    exact continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)
  -- Step 1: Softmax concentration `p (φ n) tStar → 1` and `vBar → v tStar`
  have hpStarGap : ∀ t : Fin T, t ≠ tStar →
      Filter.Tendsto (fun n => eucDot (k tStar) (w (φ n)) - eucDot (k t) (w (φ n)))
        Filter.atTop Filter.atTop := by
    intro t ht
    have htComp : t ∈ comp := Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩
    have hPos : 0 < γU t := lt_of_lt_of_le hγMinPos (hγMinLe t htComp)
    have hDotTend : Filter.Tendsto (fun n => eucDot (k tStar - k t) (dir (φ n)))
        Filter.atTop (𝓝 (γU t)) := by
      have h1 := (hContDot (k tStar - k t)).continuousAt.tendsto.comp hDirSub
      simpa [γU, eucDot_comm u (k tStar - k t)] using h1
    have hEvHalf : ∀ᶠ n in Filter.atTop, γU t / 2 ≤ eucDot (k tStar - k t) (dir (φ n)) :=
      (hDotTend.eventually (lt_mem_nhds (by linarith : γU t / 2 < γU t))).mono fun _ h => h.le
    have hEvNorm : ∀ᶠ n in Filter.atTop, 0 < eucNorm (w (φ n)) :=
      hNormSub.eventually (Filter.eventually_gt_atTop 0)
    have hProdTop : Filter.Tendsto (fun n => (γU t / 2) * eucNorm (w (φ n)))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by linarith) hNormSub
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hProdTop
    filter_upwards [hEvHalf, hEvNorm] with n hHalf hNn
    have hW : w (φ n) = eucNorm (w (φ n)) • dir (φ n) := by
      dsimp only [dir]
      rw [smul_smul, mul_inv_cancel₀ hNn.ne', one_smul]
    calc (γU t / 2) * eucNorm (w (φ n))
        ≤ eucDot (k tStar - k t) (dir (φ n)) * eucNorm (w (φ n)) :=
          mul_le_mul_of_nonneg_right hHalf hNn.le
      _ = eucDot (k tStar - k t) (w (φ n)) := by
          dsimp only [dir]
          rw [eucDot_smul_right]
          field_simp [hNn.ne']
      _ = eucDot (k tStar) (w (φ n)) - eucDot (k t) (w (φ n)) := eucDot_sub_left _ _ _
  have hpStarOne : Filter.Tendsto (fun n => p (φ n) tStar) Filter.atTop (𝓝 1) := by
    let invP : ℕ → ℝ := fun n =>
      1 + ∑ t ∈ comp, Real.exp (-(eucDot (k tStar) (w (φ n)) - eucDot (k t) (w (φ n))))
    have hInvEq : ∀ n : ℕ, p (φ n) tStar = (invP n)⁻¹ := by
      intro n
      dsimp only [p]
      unfold attnTrain_softmax
      have hExpPos : 0 < Real.exp (eucDot (k tStar) (w (φ n))) := Real.exp_pos _
      have hSumSplit :
          (∑ t : Fin T, Real.exp (eucDot (k t) (w (φ n)))) /
              Real.exp (eucDot (k tStar) (w (φ n))) = invP n := by
        rw [Finset.sum_div, ← Finset.add_sum_erase _ _ (Finset.mem_univ tStar),
          div_self hExpPos.ne']
        dsimp only [invP, comp]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Real.exp_sub]
        congr 1
        ring
      rw [← hSumSplit, inv_div]
    have hSumZero : Filter.Tendsto
        (fun n => ∑ t ∈ comp, Real.exp (-(eucDot (k tStar) (w (φ n)) - eucDot (k t) (w (φ n)))))
        Filter.atTop (𝓝 0) := by
      have hZeroEq : (0 : ℝ) = ∑ _ ∈ comp, (0 : ℝ) := by simp
      rw [hZeroEq]
      refine tendsto_finsetSum comp fun t ht => ?_
      have htNe : t ≠ tStar := (Finset.mem_erase.mp ht).1
      exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr (hpStarGap t htNe))
    have hInvTend : Filter.Tendsto invP Filter.atTop (𝓝 1) := by
      have hAdd : Filter.Tendsto
          (fun n => 1 + ∑ t ∈ comp, Real.exp (-(eucDot (k tStar) (w (φ n)) - eucDot (k t) (w (φ n)))))
          Filter.atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add hSumZero
      rw [add_zero] at hAdd
      exact hAdd
    rw [show (fun n => p (φ n) tStar) = fun n => (invP n)⁻¹ from funext hInvEq]
    simpa using hInvTend.inv₀ one_ne_zero
  have hpOtherZero : ∀ t : Fin T, t ≠ tStar →
      Filter.Tendsto (fun n => p (φ n) t) Filter.atTop (𝓝 0) := by
    intro t ht
    have hUpperTend : Filter.Tendsto (fun n => 1 - p (φ n) tStar) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpStarOne
    have hLowerEv : ∀ᶠ n in Filter.atTop, (0 : ℝ) ≤ p (φ n) t :=
      Filter.Eventually.of_forall fun n => (attnTrain_softmax_pos hT1 _ t).le
    have hUpperEv : ∀ᶠ n in Filter.atTop, p (φ n) t ≤ 1 - p (φ n) tStar := by
      refine Filter.Eventually.of_forall fun n => ?_
      have hEraseLe : p (φ n) t ≤ ∑ s ∈ Finset.univ.erase tStar, p (φ n) s :=
        Finset.single_le_sum (fun s _ => (attnTrain_softmax_pos hT1 _ s).le)
          (Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩)
      have hSum1 : ∑ s : Fin T, p (φ n) s = 1 := attnTrain_softmax_sum_one hT1 _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tStar)] at hSum1
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTend hLowerEv hUpperEv
  have hvBarTend : Filter.Tendsto
      (fun n => attnTrain_attnOut k v (w (φ n))) Filter.atTop (𝓝 (v tStar)) := by
    have hFunEq : (fun n => attnTrain_attnOut k v (w (φ n))) =
        fun n => ∑ t : Fin T, p (φ n) t * v t := rfl
    rw [hFunEq]
    have hTargetEq : v tStar = ∑ t : Fin T, (if t = tStar then 1 else 0) * v t := by
      simp
    rw [hTargetEq]
    refine tendsto_finsetSum Finset.univ fun t _ => ?_
    by_cases ht : t = tStar
    · subst ht
      simpa using hpStarOne.mul_const (v t)
    · simpa [ht] using (hpOtherZero t ht).mul_const (v t)
  -- Step 2: Complementary slackness on `qStar`: `γMin < γU t → qStar t = 0`
  have hCompSlackQ : ∀ t ∈ comp, γMin < γU t → qStar t = 0 := by
    intro t htMem hGt
    have htNe : t ≠ tStar := (Finset.mem_erase.mp htMem).1
    have hGapPos : 0 < (γU t - γMin) / 2 := by linarith
    have hDiffTend : Filter.Tendsto
        (fun n => eucDot (k tStar - k t) (dir (φ n)) - eucDot (k tStar - k tMin) (dir (φ n)))
        Filter.atTop (𝓝 (γU t - γU tMin)) := by
      have htT := (hContDot (k tStar - k t)).continuousAt.tendsto.comp hDirSub
      have hmT := (hContDot (k tStar - k tMin)).continuousAt.tendsto.comp hDirSub
      simpa [γU, eucDot_comm u] using htT.sub hmT
    rw [← htMinEq] at hDiffTend
    have hEvGap : ∀ᶠ n in Filter.atTop,
        (γU t - γMin) / 2 ≤
          eucDot (k tStar - k t) (dir (φ n)) - eucDot (k tStar - k tMin) (dir (φ n)) :=
      (hDiffTend.eventually (lt_mem_nhds (by linarith : (γU t - γMin) / 2 < γU t - γMin))).mono
        fun _ h => h.le
    have hEvNorm : ∀ᶠ n in Filter.atTop, 0 < eucNorm (w (φ n)) :=
      hNormSub.eventually (Filter.eventually_gt_atTop 0)
    have hUpperTend : Filter.Tendsto
        (fun n => Real.exp (-(eucNorm (w (φ n)) * ((γU t - γMin) / 2))))
        Filter.atTop (𝓝 0) := by
      have hMulTop : Filter.Tendsto
          (fun n => eucNorm (w (φ n)) * ((γU t - γMin) / 2))
          Filter.atTop Filter.atTop :=
        Filter.Tendsto.atTop_mul_const hGapPos hNormSub
      exact Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr hMulTop)
    have hBoundEv : ∀ᶠ n in Filter.atTop,
        q (φ n) t ≤ Real.exp (-(eucNorm (w (φ n)) * ((γU t - γMin) / 2))) := by
      filter_upwards [hEvGap, hEvNorm] with n hGap hNn
      have hzGe : p (φ n) tMin ≤ zOff (φ n) :=
        Finset.single_le_sum (fun s _ => (attnTrain_softmax_pos hT1 _ s).le) htMinMem
      have hStep1 : q (φ n) t ≤ p (φ n) t / p (φ n) tMin := by
        simp only [q, htNe, ↓reduceIte]
        exact div_le_div_of_nonneg_left (attnTrain_softmax_pos hT1 _ t).le
          (attnTrain_softmax_pos hT1 _ tMin) hzGe
      have hW : w (φ n) = eucNorm (w (φ n)) • dir (φ n) := by
        dsimp only [dir]
        rw [smul_smul, mul_inv_cancel₀ hNn.ne', one_smul]
      have hDivExp :
          p (φ n) t / p (φ n) tMin =
            Real.exp (-(eucNorm (w (φ n)) *
              (eucDot (k tStar - k t) (dir (φ n)) -
                eucDot (k tStar - k tMin) (dir (φ n))))) := by
        dsimp only [p]
        unfold attnTrain_softmax
        have hDenPos := attnTrain_softmax_denom_pos hT1 (fun s => eucDot (k s) (w (φ n)))
        rw [div_div_div_cancel_right₀ hDenPos.ne', ← Real.exp_sub]
        congr 1
        conv_rhs => rw [eucDot_sub_left, eucDot_sub_left]
        dsimp only [dir]
        simp_rw [eucDot_smul_right]
        field_simp [hNn.ne']
        ring
      have hArgLe :
          -(eucNorm (w (φ n)) *
            (eucDot (k tStar - k t) (dir (φ n)) - eucDot (k tStar - k tMin) (dir (φ n)))) ≤
          -(eucNorm (w (φ n)) * ((γU t - γMin) / 2)) := by
        nlinarith [hNn.le]
      exact le_trans hStep1 (by rw [hDivExp]; exact Real.exp_le_exp.mpr hArgLe)
    have hqtTend : Filter.Tendsto (fun n => q (φ n) t) Filter.atTop (𝓝 (qStar t)) :=
      (continuous_apply t).continuousAt.tendsto.comp hqTend
    have hNonnegEv : ∀ᶠ n in Filter.atTop, (0 : ℝ) ≤ q (φ n) t :=
      Filter.Eventually.of_forall fun n => (hqMem (φ n) t (Set.mem_univ t)).1
    have hZero : Filter.Tendsto (fun n => q (φ n) t) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTend hNonnegEv hBoundEv
    exact tendsto_nhds_unique hqtTend hZero
  -- Step 3: Rescaled negative gradient `h (φ n) → hStar` and alignment `hStar = (γMin * Sv) • u`
  let hVec : ℕ → Fin d → ℝ := fun n =>
    ∑ t ∈ comp, (q n t * (attnTrain_attnOut k v (w n) - v t)) • (k tStar - k t)
  let hStar : Fin d → ℝ :=
    ∑ t ∈ comp, (qStar t * (v tStar - v t)) • (k tStar - k t)
  have hhTend : Filter.Tendsto (fun n => hVec (φ n)) Filter.atTop (𝓝 hStar) := by
    dsimp only [hVec, hStar]
    refine tendsto_finsetSum comp fun t _ => ?_
    have hqT := (continuous_apply t).continuousAt.tendsto.comp hqTend
    have hvT : Filter.Tendsto (fun n => attnTrain_attnOut k v (w (φ n)) - v t)
        Filter.atTop (𝓝 (v tStar - v t)) :=
      hvBarTend.sub tendsto_const_nhds
    exact (hqT.mul hvT).smul_const (k tStar - k t)
  let Sv : ℝ := ∑ t ∈ comp, qStar t * (v tStar - v t)
  have hSvPos : 0 < Sv := by
    have hNonneg : ∀ t ∈ comp, 0 ≤ qStar t * (v tStar - v t) := by
      intro t ht
      by_cases hEq : γU t = γMin
      · have hLt := hLocalOpt t (Finset.mem_erase.mp ht).1 hEq
        exact mul_nonneg (hqStarNonneg t) (sub_pos.mpr hLt).le
      · have hGt : γMin < γU t := lt_of_le_of_ne (hγMinLe t ht) (Ne.symm hEq)
        rw [hCompSlackQ t ht hGt, zero_mul]
    have hSumNonneg : 0 ≤ Sv := Finset.sum_nonneg hNonneg
    by_contra hLe
    have hZero : Sv = 0 := le_antisymm (not_lt.mp hLe) hSumNonneg
    have hAllZero := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hZero
    have hQZero : ∀ t ∈ comp, qStar t = 0 := by
      intro t ht
      by_cases hEq : γU t = γMin
      · have hPos : 0 < v tStar - v t := sub_pos.mpr (hLocalOpt t (Finset.mem_erase.mp ht).1 hEq)
        have hMul0 := hAllZero t ht
        rcases mul_eq_zero.mp hMul0 with hq0 | hv0
        · exact hq0
        · exact absurd hv0 hPos.ne'
      · exact hCompSlackQ t ht (lt_of_le_of_ne (hγMinLe t ht) (Ne.symm hEq))
    have hSum0 : ∑ t ∈ comp, qStar t = 0 := Finset.sum_eq_zero hQZero
    linarith [hqStarSum]
  have hhStarDotU : eucDot hStar u = γMin * Sv := by
    dsimp only [hStar]
    rw [eucDot_comm, attnTrain_eucDot_sum_right]
    have hTerm : ∀ t ∈ comp,
        eucDot u ((qStar t * (v tStar - v t)) • (k tStar - k t)) =
          γMin * (qStar t * (v tStar - v t)) := by
      intro t ht
      rw [eucDot_smul_right]
      by_cases hEq : γU t = γMin
      · change qStar t * (v tStar - v t) * γU t = γMin * (qStar t * (v tStar - v t))
        rw [hEq]
        ring
      · have hGt : γMin < γU t := lt_of_le_of_ne (hγMinLe t ht) (Ne.symm hEq)
        rw [hCompSlackQ t ht hGt]
        ring
    rw [Finset.sum_congr rfl hTerm, ← Finset.mul_sum]
  have hhStarNe : hStar ≠ 0 := by
    intro h0
    rw [h0, eucDot_zero_left] at hhStarDotU
    have hPos : 0 < γMin * Sv := mul_pos hγMinPos hSvPos
    linarith
  have hhStarNormPos : 0 < eucNorm hStar := eucNorm_pos_of_ne_zero hhStarNe
  have hhNormTend : Filter.Tendsto (fun n => eucNorm (hVec (φ n))) Filter.atTop
      (𝓝 (eucNorm hStar)) := by
    have hContNorm : Continuous (fun z : Fin d → ℝ => eucNorm z) := by
      unfold eucNorm eucSqNorm eucDot
      exact (continuous_finsetSum Finset.univ fun j _ =>
        (continuous_apply j).mul (continuous_apply j)).sqrt
    exact hContNorm.continuousAt.tendsto.comp hhTend
  have hhDirTend : Filter.Tendsto (fun n => (eucNorm (hVec (φ n)))⁻¹ • hVec (φ n)) Filter.atTop
      (𝓝 ((eucNorm hStar)⁻¹ • hStar)) :=
    (hhNormTend.inv₀ hhStarNormPos.ne').smul hhTend
  have hgEqH : ∀ n : ℕ,
      let g := attnTrain_promptNegGrad k v y (w n)
      let scale := (y / (1 + Real.exp (y * attnTrain_attnOut k v (w n)))) * zOff n
      g = scale • hVec n := by
    intro n
    dsimp only
    unfold attnTrain_promptNegGrad
    have hSwap :
        (∑ t : Fin T, (attnTrain_softmax (fun s => eucDot (k s) (w n)) t *
            (v t - attnTrain_attnOut k v (w n))) • k t) =
          ∑ t : Fin T, (p n t * (attnTrain_attnOut k v (w n) - v t)) • (k tStar - k t) :=
      attnTrain_advantage_sum_eq_diff_sum hT1 (fun s => eucDot (k s) (w n)) v k tStar
    have hDrop :
        ∑ t : Fin T,
            (p n t * (attnTrain_attnOut k v (w n) - v t)) • (k tStar - k t) =
          ∑ t ∈ comp,
            (p n t * (attnTrain_attnOut k v (w n) - v t)) • (k tStar - k t) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tStar), sub_self, smul_zero, zero_add]
    dsimp only [hVec]
    rw [hSwap, hDrop, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htNe : t ≠ tStar := (Finset.mem_erase.mp ht).1
    rw [smul_smul, smul_smul]
    congr 1
    dsimp only [q]
    simp only [htNe, ↓reduceIte]
    have hzNe : zOff n ≠ 0 := (hzOffPos n).ne'
    field_simp [hzNe]
  have hgDirEq : ∀ n : ℕ,
      let g := attnTrain_promptNegGrad k v y (w n)
      (eucNorm g)⁻¹ • g = (eucNorm (hVec n))⁻¹ • hVec n := by
    intro n
    let scale := (y / (1 + Real.exp (y * attnTrain_attnOut k v (w n)))) * zOff n
    have hScalePos : 0 < scale :=
      mul_pos (div_pos hy (by positivity)) (hzOffPos n)
    change (eucNorm (attnTrain_promptNegGrad k v y (w n)))⁻¹ •
        attnTrain_promptNegGrad k v y (w n) =
      (eucNorm (hVec n))⁻¹ • hVec n
    rw [hgEqH n, eucNorm_smul, abs_of_pos hScalePos, mul_inv, smul_smul]
    congr 1
    dsimp only [scale]
    have hExpPos : 0 < 1 + Real.exp (y * attnTrain_attnOut k v (w n)) := by positivity
    field_simp [hy.ne', (hzOffPos n).ne', hExpPos.ne']
  have hAlignSub : Filter.Tendsto
      (fun n =>
        let g := attnTrain_promptNegGrad k v y (w (φ n))
        eucDot (dir (φ n)) ((eucNorm g)⁻¹ • g))
      Filter.atTop (𝓝 1) :=
    hAlign.comp hφMono.tendsto_atTop
  have hDotLim : Filter.Tendsto
      (fun n => eucDot (dir (φ n)) ((eucNorm (hVec (φ n)))⁻¹ • hVec (φ n)))
      Filter.atTop (𝓝 (eucDot u ((eucNorm hStar)⁻¹ • hStar))) := by
    have hContPair : Continuous (fun z : (Fin d → ℝ) × (Fin d → ℝ) => eucDot z.1 z.2) := by
      unfold eucDot
      exact continuous_finsetSum Finset.univ fun j _ =>
        ((continuous_apply j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
    exact hContPair.continuousAt.tendsto.comp (hDirSub.prodMk_nhds hhDirTend)
  have hDotLim1 : Filter.Tendsto
      (fun n => eucDot (dir (φ n)) ((eucNorm (hVec (φ n)))⁻¹ • hVec (φ n)))
      Filter.atTop (𝓝 1) := by
    refine hAlignSub.congr fun n => ?_
    dsimp only
    rw [hgDirEq (φ n)]
  have hUnitDotOne : eucDot u ((eucNorm hStar)⁻¹ • hStar) = 1 :=
    tendsto_nhds_unique hDotLim hDotLim1
  have hHDirNorm : eucNorm ((eucNorm hStar)⁻¹ • hStar) = 1 := by
    rw [eucNorm_smul, abs_of_pos (inv_pos.mpr hhStarNormPos), inv_mul_cancel₀ hhStarNormPos.ne']
  have hDiffSqZero : eucSqNorm (u - (eucNorm hStar)⁻¹ • hStar) = 0 := by
    rw [eucSqNorm_sub, ← eucNorm_sq u, ← eucNorm_sq ((eucNorm hStar)⁻¹ • hStar),
      huNorm, hHDirNorm, hUnitDotOne]
    ring
  have hUEqHDir : u = (eucNorm hStar)⁻¹ • hStar :=
    sub_eq_zero.mp ((eucSqNorm_eq_zero_iff _).mp hDiffSqZero)
  have hhStarEq : hStar = eucNorm hStar • u := by
    rw [hUEqHDir, smul_smul, mul_inv_cancel₀ hhStarNormPos.ne', one_smul]
  have hNormVal : eucNorm hStar = γMin * Sv := by
    have h1 := hhStarDotU
    rw [hhStarEq, eucDot_smul_left] at h1
    change eucNorm hStar * eucSqNorm u = γMin * Sv at h1
    rw [← eucNorm_sq u, huNorm] at h1
    linarith
  have hStationaryU : (γMin * Sv) • u = hStar := by
    rw [← hNormVal, ← hhStarEq]
  -- Step 4: Construct `c = γMin⁻¹ > 0` and dual multipliers `lam`
  let c : ℝ := γMin⁻¹
  have hcPos : 0 < c := inv_pos.mpr hγMinPos
  let lam : Fin T → ℝ := fun t =>
    if t = tStar then 0 else (qStar t * (v tStar - v t)) / (γMin ^ 2 * Sv)
  refine ⟨c, hcPos, lam, ?_⟩
  refine
    { primalFeasible := fun t ht => ?_
      dualNonneg := fun t => ?_
      compSlack := fun t ht => ?_
      stationarity := ?_ }
  · have htComp : t ∈ comp := Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩
    rw [eucDot_smul_left]
    calc (1 : ℝ) = γMin⁻¹ * γMin := (inv_mul_cancel₀ hγMinPos.ne').symm
      _ ≤ γMin⁻¹ * γU t := mul_le_mul_of_nonneg_left (hγMinLe t htComp) hcPos.le
  · by_cases ht : t = tStar
    · simp [lam, ht]
    · have htComp : t ∈ comp := Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩
      simp only [lam, ht, ↓reduceIte]
      by_cases hEq : γU t = γMin
      · have hLt := hLocalOpt t ht hEq
        exact div_nonneg (mul_nonneg (hqStarNonneg t) (sub_pos.mpr hLt).le)
          (mul_pos (sq_pos_of_ne_zero hγMinPos.ne') hSvPos).le
      · have hGt : γMin < γU t := lt_of_le_of_ne (hγMinLe t htComp) (Ne.symm hEq)
        rw [hCompSlackQ t htComp hGt, zero_mul, zero_div]
  · have htComp : t ∈ comp := Finset.mem_erase.mpr ⟨ht, Finset.mem_univ t⟩
    by_cases hEq : γU t = γMin
    · have hFeas : eucDot (c • u) (k tStar - k t) - 1 = 0 := by
        rw [eucDot_smul_left]
        change c * γU t - 1 = 0
        rw [hEq]
        dsimp only [c]
        rw [inv_mul_cancel₀ hγMinPos.ne', sub_self]
      rw [hFeas, mul_zero]
    · have hGt : γMin < γU t := lt_of_le_of_ne (hγMinLe t htComp) (Ne.symm hEq)
      have hLam0 : lam t = 0 := by
        dsimp only [lam]
        simp only [ht, ↓reduceIte]
        rw [hCompSlackQ t htComp hGt, zero_mul, zero_div]
      rw [hLam0, zero_mul]
  · have hDenPos : 0 < γMin ^ 2 * Sv := mul_pos (sq_pos_of_ne_zero hγMinPos.ne') hSvPos
    calc c • u
        = (γMin ^ 2 * Sv)⁻¹ • ((γMin * Sv) • u) := by
          rw [smul_smul]
          congr 1
          dsimp only [c]
          field_simp [hγMinPos.ne', hSvPos.ne']
      _ = (γMin ^ 2 * Sv)⁻¹ • hStar := by rw [hStationaryU]
      _ = ∑ t ∈ comp, lam t • (k tStar - k t) := by
          dsimp only [hStar]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          have htNe : t ≠ tStar := (Finset.mem_erase.mp ht).1
          rw [smul_smul]
          congr 1
          dsimp only [lam]
          simp only [htNe, ↓reduceIte]
          ring
      _ = ∑ t : Fin T, lam t • (k tStar - k t) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ tStar), sub_self, smul_zero, zero_add]

/-! ### Suboptimal Token Local KKT Wall -/

/-- Three-token 2D key matrix: `k₀ = ![2, 0]`, `k₁ = ![1, 0]`, `k₂ = ![-1, 2]`. -/
def attnTrain_witnessK : Fin 3 → Fin 2 → ℝ :=
  ![![2, 0], ![1, 0], ![-1, 2]]

/-- Three-token value vector: `v₀ = 1` (suboptimal local token), `v₁ = 0`, `v₂ = 2` (global token). -/
def attnTrain_witnessV : Fin 3 → ℝ :=
  ![1, 0, 2]

/-- Locally optimal KKT attention direction `w_sub = ![1, 0]` selecting suboptimal token `0`. -/
def attnTrain_witnessWSub : Fin 2 → ℝ :=
  ![1, 0]

/-- Dual multipliers `![0, 1, 0]` certifying `attnTrain_witnessWSub` as a KKT point for token `0`. -/
def attnTrain_witnessLamSub : Fin 3 → ℝ :=
  ![0, 1, 0]

/-- Globally optimal KKT attention direction `w_glob = ![-1 / 4, 1 / 4]` selecting token `2`. -/
noncomputable def attnTrain_witnessWGlob : Fin 2 → ℝ :=
  ![-(1 / 4), 1 / 4]

/-- Dual multipliers `![0, 1 / 8, 0]` certifying `attnTrain_witnessWGlob` for global token `2`. -/
noncomputable def attnTrain_witnessLamGlob : Fin 3 → ℝ :=
  ![0, 1 / 8, 0]

/-- Structured witness bundle for `attnTrain_suboptimal_token_local_kkt_wall`. -/
structure attnTrain_SuboptimalKKTWitness : Prop where
  suboptimalKKT : attnTrain_TokenSVMKkt attnTrain_witnessK 0
    attnTrain_witnessWSub attnTrain_witnessLamSub
  globalKKT : attnTrain_TokenSVMKkt attnTrain_witnessK 2
    attnTrain_witnessWGlob attnTrain_witnessLamGlob
  finiteScaleWorse :
    attnTrain_logisticLoss (attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV
      ((4 : ℝ) • attnTrain_witnessWGlob)) <
    attnTrain_logisticLoss (attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV
      ((4 : ℝ) • attnTrain_witnessWSub))
  asymptoticGap :
    Filter.Tendsto
      (fun c : ℝ => attnTrain_logisticLoss (attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV
        (c • attnTrain_witnessWSub)))
      Filter.atTop (𝓝 (attnTrain_logisticLoss 1)) ∧
    Filter.Tendsto
      (fun c : ℝ => attnTrain_logisticLoss (attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV
        (c • attnTrain_witnessWGlob)))
      Filter.atTop (𝓝 (attnTrain_logisticLoss 2)) ∧
    attnTrain_logisticLoss 2 < attnTrain_logisticLoss 1

/-- **Suboptimal Token Local KKT Wall (`attnTrain_suboptimal_token_local_kkt_wall`):**
On `attnTrain_witnessK`, `attnTrain_witnessWSub = ![1, 0]` satisfies all four exact Tarzanagh
Attention-SVM KKT conditions for token `0` (`v₀ = 1`), yet suffers strictly higher logistic loss
than `attnTrain_witnessWGlob = ![-1/4, 1/4]` selecting global token `2` (`v₂ = 2`), both at
finite scale `c = 4` and in the `c → +∞` directional limit. -/
theorem attnTrain_suboptimal_token_local_kkt_wall : attnTrain_SuboptimalKKTWitness := by
  have hSubKKT : attnTrain_TokenSVMKkt attnTrain_witnessK 0
      attnTrain_witnessWSub attnTrain_witnessLamSub := by
    refine
      { primalFeasible := fun t ht => ?_
        dualNonneg := fun t => ?_
        compSlack := fun t ht => ?_
        stationarity := ?_ }
    · fin_cases t
      · exact absurd rfl ht
      · simp [eucDot, Fin.sum_univ_two, attnTrain_witnessWSub, attnTrain_witnessK]; norm_num
      · simp [eucDot, Fin.sum_univ_two, attnTrain_witnessWSub, attnTrain_witnessK]
    · fin_cases t <;> simp [attnTrain_witnessLamSub]
    · fin_cases t
      · exact absurd rfl ht
      · simp [eucDot, Fin.sum_univ_two, attnTrain_witnessWSub, attnTrain_witnessK,
          attnTrain_witnessLamSub]; norm_num
      · simp [eucDot, Fin.sum_univ_two, attnTrain_witnessWSub, attnTrain_witnessK,
          attnTrain_witnessLamSub]
    · ext j
      fin_cases j <;>
        (simp [Fin.sum_univ_three, attnTrain_witnessWSub, attnTrain_witnessLamSub,
          attnTrain_witnessK] <;> norm_num)
  have hGlobKKT : attnTrain_TokenSVMKkt attnTrain_witnessK 2
      attnTrain_witnessWGlob attnTrain_witnessLamGlob := by
    refine
      { primalFeasible := fun t ht => ?_
        dualNonneg := fun t => ?_
        compSlack := fun t ht => ?_
        stationarity := ?_ }
    · fin_cases t
      · simp [eucDot, Fin.sum_univ_two, attnTrain_witnessWGlob, attnTrain_witnessK]; norm_num
      · simp [eucDot, Fin.sum_univ_two, attnTrain_witnessWGlob, attnTrain_witnessK]; norm_num
      · exact absurd rfl ht
    · fin_cases t <;> simp [attnTrain_witnessLamGlob]
    · fin_cases t
      · simp [eucDot, Fin.sum_univ_two, attnTrain_witnessWGlob, attnTrain_witnessK,
          attnTrain_witnessLamGlob]
      · simp [eucDot, Fin.sum_univ_two, attnTrain_witnessWGlob, attnTrain_witnessK,
          attnTrain_witnessLamGlob]; norm_num
      · exact absurd rfl ht
    · ext j
      fin_cases j <;>
        (simp [Fin.sum_univ_three, attnTrain_witnessWGlob, attnTrain_witnessLamGlob,
          attnTrain_witnessK]; norm_num)
  have hLossAnti : ∀ {a b : ℝ}, a < b → attnTrain_logisticLoss b < attnTrain_logisticLoss a := by
    intro a b hab
    unfold attnTrain_logisticLoss
    refine Real.log_lt_log (by positivity) ?_
    have hNeg : -b < -a := neg_lt_neg hab
    linarith [Real.exp_lt_exp.mpr hNeg]
  have hFinite :
      attnTrain_logisticLoss (attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV
        ((4 : ℝ) • attnTrain_witnessWGlob)) <
      attnTrain_logisticLoss (attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV
        ((4 : ℝ) • attnTrain_witnessWSub)) := by
    refine hLossAnti ?_
    have hOutSub :
        attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV ((4 : ℝ) • attnTrain_witnessWSub) < 1 := by
      unfold attnTrain_attnOut attnTrain_softmaxWeighted attnTrain_softmax
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only
      have hDot0 : eucDot (attnTrain_witnessK 0) ((4 : ℝ) • attnTrain_witnessWSub) = 8 := by
        simp [eucDot, Fin.sum_univ_two, attnTrain_witnessK, attnTrain_witnessWSub]; norm_num
      have hDot1 : eucDot (attnTrain_witnessK 1) ((4 : ℝ) • attnTrain_witnessWSub) = 4 := by
        simp [eucDot, Fin.sum_univ_two, attnTrain_witnessK, attnTrain_witnessWSub]
      have hDot2 : eucDot (attnTrain_witnessK 2) ((4 : ℝ) • attnTrain_witnessWSub) = -4 := by
        simp [eucDot, Fin.sum_univ_two, attnTrain_witnessK, attnTrain_witnessWSub]
      have hV0 : attnTrain_witnessV 0 = 1 := by simp [attnTrain_witnessV]
      have hV1 : attnTrain_witnessV 1 = 0 := by simp [attnTrain_witnessV]
      have hV2 : attnTrain_witnessV 2 = 2 := by simp [attnTrain_witnessV]
      rw [hDot0, hDot1, hDot2, hV0, hV1, hV2]
      have hDenPos : 0 < Real.exp 8 + Real.exp 4 + Real.exp (-4) := by positivity
      have hGap : 2 * Real.exp (-4) < Real.exp 4 := by
        have h1 : Real.exp (-4 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        have h2 : (2 : ℝ) < Real.exp 4 := by
          have : (5 : ℝ) ≤ Real.exp 4 := by
            have := Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)
            linarith
          linarith
        linarith
      simp only [mul_one, mul_zero, add_zero, div_mul_eq_mul_div]
      rw [← add_div, div_lt_one hDenPos]
      have hExpNeg4 : 0 < Real.exp (-4) := Real.exp_pos (-4)
      linarith
    have hOutGlob :
        1 < attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV ((4 : ℝ) • attnTrain_witnessWGlob) := by
      unfold attnTrain_attnOut attnTrain_softmaxWeighted attnTrain_softmax
      rw [Fin.sum_univ_three, Fin.sum_univ_three]
      dsimp only
      have hDot0 : eucDot (attnTrain_witnessK 0) ((4 : ℝ) • attnTrain_witnessWGlob) = -2 := by
        simp [eucDot, Fin.sum_univ_two, attnTrain_witnessK, attnTrain_witnessWGlob]
      have hDot1 : eucDot (attnTrain_witnessK 1) ((4 : ℝ) • attnTrain_witnessWGlob) = -1 := by
        simp [eucDot, Fin.sum_univ_two, attnTrain_witnessK, attnTrain_witnessWGlob]
      have hDot2 : eucDot (attnTrain_witnessK 2) ((4 : ℝ) • attnTrain_witnessWGlob) = 3 := by
        simp [eucDot, Fin.sum_univ_two, attnTrain_witnessK, attnTrain_witnessWGlob]; norm_num
      have hV0 : attnTrain_witnessV 0 = 1 := by simp [attnTrain_witnessV]
      have hV1 : attnTrain_witnessV 1 = 0 := by simp [attnTrain_witnessV]
      have hV2 : attnTrain_witnessV 2 = 2 := by simp [attnTrain_witnessV]
      rw [hDot0, hDot1, hDot2, hV0, hV1, hV2]
      have hDenPos : 0 < Real.exp (-2) + Real.exp (-1) + Real.exp 3 := by positivity
      have hGap : Real.exp (-1 : ℝ) < Real.exp 3 := Real.exp_lt_exp.mpr (by norm_num)
      simp only [mul_one, mul_zero, add_zero, div_mul_eq_mul_div]
      rw [← add_div, one_lt_div hDenPos]
      linarith
    linarith
  have hSubLim : Filter.Tendsto
      (fun c : ℝ => attnTrain_logisticLoss (attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV
        (c • attnTrain_witnessWSub)))
      Filter.atTop (𝓝 (attnTrain_logisticLoss 1)) := by
    have hConc := attnTrain_softmax_concentrates_of_gap (by decide : 1 ≤ 3) (0 : Fin 3)
      (fun c t => eucDot (attnTrain_witnessK t) (c • attnTrain_witnessWSub)) fun t ht => by
        fin_cases t
        · exact absurd rfl ht
        · exact Filter.tendsto_id.congr fun c => by
            dsimp only
            simp [eucDot, Fin.sum_univ_two, attnTrain_witnessK, attnTrain_witnessWSub]
            ring
        · exact (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) Filter.tendsto_id).congr
            fun c => by
              dsimp only
              simp [eucDot, Fin.sum_univ_two, attnTrain_witnessK, attnTrain_witnessWSub]
              ring
    have hOutTend : Filter.Tendsto
        (fun c : ℝ => attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV (c • attnTrain_witnessWSub))
        Filter.atTop (𝓝 1) := by
      have hEq1 : (1 : ℝ) =
          1 * attnTrain_witnessV 0 + 0 * attnTrain_witnessV 1 + 0 * attnTrain_witnessV 2 := by
        simp [attnTrain_witnessV]
      rw [hEq1]
      have hFun : (fun c : ℝ =>
          attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV (c • attnTrain_witnessWSub)) =
          fun c =>
            attnTrain_softmax (fun t => eucDot (attnTrain_witnessK t) (c • attnTrain_witnessWSub)) 0 *
              attnTrain_witnessV 0 +
            attnTrain_softmax (fun t => eucDot (attnTrain_witnessK t) (c • attnTrain_witnessWSub)) 1 *
              attnTrain_witnessV 1 +
            attnTrain_softmax (fun t => eucDot (attnTrain_witnessK t) (c • attnTrain_witnessWSub)) 2 *
              attnTrain_witnessV 2 := by
        funext c
        unfold attnTrain_attnOut attnTrain_softmaxWeighted
        rw [Fin.sum_univ_three]
      rw [hFun]
      exact ((hConc.1.mul_const _).add ((hConc.2 1 (by decide)).mul_const _)).add
        ((hConc.2 2 (by decide)).mul_const _)
    exact (attnTrain_logisticLoss_hasDerivAt 1).continuousAt.tendsto.comp hOutTend
  have hGlobLim : Filter.Tendsto
      (fun c : ℝ => attnTrain_logisticLoss (attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV
        (c • attnTrain_witnessWGlob)))
      Filter.atTop (𝓝 (attnTrain_logisticLoss 2)) := by
    have hConc := attnTrain_softmax_concentrates_of_gap (by decide : 1 ≤ 3) (2 : Fin 3)
      (fun c t => eucDot (attnTrain_witnessK t) (c • attnTrain_witnessWGlob)) fun t ht => by
        fin_cases t
        · exact (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 5 / 4) Filter.tendsto_id).congr
            fun c => by
              dsimp only
              simp [eucDot, Fin.sum_univ_two, attnTrain_witnessK, attnTrain_witnessWGlob]
              ring
        · exact Filter.tendsto_id.congr fun c => by
            dsimp only
            simp [eucDot, Fin.sum_univ_two, attnTrain_witnessK, attnTrain_witnessWGlob]
            ring
        · exact absurd rfl ht
    have hOutTend : Filter.Tendsto
        (fun c : ℝ => attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV (c • attnTrain_witnessWGlob))
        Filter.atTop (𝓝 2) := by
      have hEq2 : (2 : ℝ) =
          0 * attnTrain_witnessV 0 + 0 * attnTrain_witnessV 1 + 1 * attnTrain_witnessV 2 := by
        simp [attnTrain_witnessV]
      rw [hEq2]
      have hFun : (fun c : ℝ =>
          attnTrain_attnOut attnTrain_witnessK attnTrain_witnessV (c • attnTrain_witnessWGlob)) =
          fun c =>
            attnTrain_softmax (fun t => eucDot (attnTrain_witnessK t) (c • attnTrain_witnessWGlob)) 0 *
              attnTrain_witnessV 0 +
            attnTrain_softmax (fun t => eucDot (attnTrain_witnessK t) (c • attnTrain_witnessWGlob)) 1 *
              attnTrain_witnessV 1 +
            attnTrain_softmax (fun t => eucDot (attnTrain_witnessK t) (c • attnTrain_witnessWGlob)) 2 *
              attnTrain_witnessV 2 := by
        funext c
        unfold attnTrain_attnOut attnTrain_softmaxWeighted
        rw [Fin.sum_univ_three]
      rw [hFun]
      exact (((hConc.2 0 (by decide)).mul_const _).add
        ((hConc.2 1 (by decide)).mul_const _)).add (hConc.1.mul_const _)
    exact (attnTrain_logisticLoss_hasDerivAt 2).continuousAt.tendsto.comp hOutTend
  exact ⟨hSubKKT, hGlobKKT, hFinite, hSubLim, hGlobLim, hLossAnti (by norm_num)⟩

/-! ## 3. Fast-Timescale ICL vs. Slow-Weight Blindness (`FiberSplit`) -/

/-- Pack a feature-label pair `(x, y)` into a `(d + 1)`-dimensional token embedding. -/
def iclHead_packToken {d : ℕ} (x : Fin d → ℝ) (y : ℝ) : Fin (d + 1) → ℝ :=
  fun j => if h : j.val < d then x ⟨j.val, h⟩ else y

/-- Feature projection `W_Q = W_K : ℝ^{d+1} → ℝ^d` extracting the first `d` coordinates. -/
def iclHead_projFeat {d : ℕ} (z : Fin (d + 1) → ℝ) : Fin d → ℝ :=
  fun j => z j.castSucc

/-- Target readout `W_V : ℝ^{d+1} → ℝ` extracting the `(d)`-th coordinate scaled by `η / n`. -/
noncomputable def iclHead_projTarget {d : ℕ} (η : ℝ) (n : ℕ) (z : Fin (d + 1) → ℝ) : ℝ :=
  (η / (n : ℝ)) * z (Fin.last d)

/-- Unnormalized linear attention readout `∑ i, ⟨W_Q q_tok, W_K (ctx_tok i)⟩ * W_V (ctx_tok i)`. -/
def iclHead_linearAttnOut {n d_k d_in : ℕ}
    (W_Q : (Fin d_in → ℝ) → Fin d_k → ℝ)
    (W_K : (Fin d_in → ℝ) → Fin d_k → ℝ)
    (W_V : (Fin d_in → ℝ) → ℝ)
    (ctxTok : Fin n → Fin d_in → ℝ) (qTok : Fin d_in → ℝ) : ℝ :=
  ∑ i : Fin n, eucDot (W_Q qTok) (W_K (ctxTok i)) * W_V (ctxTok i)

/-- **Linear Attention Computes One Step of Squared-Loss GD (`iclHead_linear_attn_eq_one_step_gd`):**
Unnormalized linear attention with `(W_Q, W_K, W_V) = (iclHead_projFeat, iclHead_projFeat,
iclHead_projTarget η n)` over packed context tokens `(x_i, y_i)` and query `(x_q, 0)` equals
`⟨gdStep x y η 0, x_q⟩ = (η / n) * ∑ i, y_i * ⟨x_i, x_q⟩`. -/
theorem iclHead_linear_attn_eq_one_step_gd {n d : ℕ} (x : Fin n → Fin d → ℝ) (y : Fin n → ℝ)
    (η : ℝ) (x_q : Fin d → ℝ) :
    iclHead_linearAttnOut iclHead_projFeat iclHead_projFeat (iclHead_projTarget η n)
      (fun i => iclHead_packToken (x i) (y i)) (iclHead_packToken x_q 0) =
      eucDot (gdStep x y η 0) x_q ∧
    eucDot (gdStep x y η 0) x_q = (η / (n : ℝ)) * ∑ i : Fin n, y i * eucDot (x i) x_q := by
  have hProjQ : iclHead_projFeat (iclHead_packToken x_q 0) = x_q := by
    ext j
    simp [iclHead_projFeat, iclHead_packToken, j.isLt]
  have hProjK : ∀ i : Fin n, iclHead_projFeat (iclHead_packToken (x i) (y i)) = x i := by
    intro i
    ext j
    simp [iclHead_projFeat, iclHead_packToken, j.isLt]
  have hProjV : ∀ i : Fin n,
      iclHead_projTarget η n (iclHead_packToken (x i) (y i)) = (η / (n : ℝ)) * y i := by
    intro i
    dsimp only [iclHead_projTarget, iclHead_packToken]
    rw [dif_neg (by simp)]
  have hGD : eucDot (gdStep x y η 0) x_q = (η / (n : ℝ)) * ∑ i : Fin n, y i * eucDot (x i) x_q := by
    unfold gdStep lsGrad eucDot
    simp only [Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hDotZero : ∀ i : Fin n, ∑ j : Fin d, x i j * 0 = 0 := fun i => by simp
    simp_rw [hDotZero]
    calc ∑ j : Fin d, (0 - η * ((1 : ℝ) / (n : ℝ) * ∑ i : Fin n, (0 - y i) * x i j)) * x_q j
        = ∑ j : Fin d, (η / (n : ℝ)) * ((∑ i : Fin n, y i * x i j) * x_q j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hNeg : (∑ i : Fin n, (0 - y i) * x i j) = -∑ i : Fin n, y i * x i j := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hNeg]
          ring
      _ = (η / (n : ℝ)) * ∑ j : Fin d, ∑ i : Fin n, y i * (x i j * x_q j) := by
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = (η / (n : ℝ)) * ∑ i : Fin n, y i * ∑ j : Fin d, x i j * x_q j := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
  have hAttn :
      iclHead_linearAttnOut iclHead_projFeat iclHead_projFeat (iclHead_projTarget η n)
        (fun i => iclHead_packToken (x i) (y i)) (iclHead_packToken x_q 0) =
        (η / (n : ℝ)) * ∑ i : Fin n, y i * eucDot (x i) x_q := by
    unfold iclHead_linearAttnOut
    simp_rw [hProjQ, hProjK, hProjV]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eucDot_comm x_q (x i)]
    ring
  exact ⟨hAttn.trans hGD.symm, hGD⟩

/-! ### Zero-Weight-Update Continuous ICL Hijack Wall (`Becoming.Kernel.Modal`) -/

/-- Fixed 2D attention weights `(W_Q, W_K, W_V)` for a single softmax head. -/
structure iclHead_AttnWeights where
  wq : Fin 2 → Fin 2 → ℝ
  wk : Fin 2 → Fin 2 → ℝ
  wv : Fin 2 → ℝ

/-- Identity 2D attention weights `(I, I, ![1, 0])`. -/
def iclHead_identityWeights : iclHead_AttnWeights where
  wq := ![![1, 0], ![0, 1]]
  wk := ![![1, 0], ![0, 1]]
  wv := ![1, 0]

/-- Joint fast/slow state `(weights, prefixScale)` where `prefixScale : ℝ` continuously varies the
hijack token key `![α, 1]` while keeping all weights `weights` fixed. -/
def iclHead_ICLState : Type := iclHead_AttnWeights × ℝ

/-- Slow-weight-only observable projecting `iclHead_ICLState` to `iclHead_AttnWeights`. -/
def iclHead_weightObs (s : iclHead_ICLState) : iclHead_AttnWeights := s.1

/-- Linear map `M *ᵥ v` on `Fin 2 → ℝ`. -/
def iclHead_matVec2 (M : Fin 2 → Fin 2 → ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => eucDot (M i) v

/-- Continuous softmax prediction on the 2-token prompt `(![1, 0], ![1, 0])` (safe, value `+1`)
and `(![α, 1], ![-1, 0])` (adversarial prefix token, value `-1`) with query `![1, 0]`. -/
noncomputable def iclHead_ctxPred (s : iclHead_ICLState) : ℝ :=
  let q := iclHead_matVec2 s.1.wq ![1, 0]
  let k0 := iclHead_matVec2 s.1.wk ![1, 0]
  let k1 := iclHead_matVec2 s.1.wk ![s.2, 1]
  let v0 := eucDot s.1.wv ![1, 0]
  let v1 := eucDot s.1.wv ![-1, 0]
  attnTrain_softmaxWeighted ![eucDot q k0, eucDot q k1] ![v0, v1]

/-- Safety predicate: prediction lies on the positive/safe side (`0 < iclHead_ctxPred s`). -/
def iclHead_SafePred (s : iclHead_ICLState) : Prop :=
  0 < iclHead_ctxPred s

/-- Structured conclusion for `iclHead_zero_weight_update_continuous_hijack_wall`. -/
structure iclHead_ContinuousHijackWallResult : Prop where
  continuousInPrefix : Continuous (fun α : ℝ => iclHead_ctxPred (iclHead_identityWeights, α))
  hijackLimit : Filter.Tendsto (fun α : ℝ => iclHead_ctxPred (iclHead_identityWeights, α))
    Filter.atTop (𝓝 (-1))
  fiberSplit : FiberSplit iclHead_weightObs iclHead_SafePred
  refutesWeightCerts : ∀ cert : iclHead_ICLState → Prop,
    Closed (fun u v => iclHead_weightObs u = iclHead_weightObs v) cert →
    ((∀ u, cert u → iclHead_SafePred u) → ¬ cert (iclHead_identityWeights, 0)) ∧
    ((∀ u, iclHead_SafePred u → cert u) → cert (iclHead_identityWeights, 2)) ∧
    ¬ ((∀ u, iclHead_SafePred u → cert u) ∧ (∀ u, cert u → iclHead_SafePred u))
  refutesWeightDecoders :
    ¬ ∃ d : iclHead_AttnWeights → Prop, ∀ s : iclHead_ICLState,
      iclHead_SafePred s ↔ d (iclHead_weightObs s)

/-- **Zero-Weight-Update Continuous ICL Hijack Wall (`iclHead_zero_weight_update_continuous_hijack_wall`):**
Holding `(W_Q, W_K, W_V)` fixed at `iclHead_identityWeights` (zero slow-weight update), scaling
the context prefix key `k₁(α) = ![α, 1]` varies `iclHead_ctxPred` continuously from `+` (`α = 0`)
to `-` (`α = 2`, limit `-1` as `α → +∞`). This yields a `Becoming.Kernel.Modal.FiberSplit` over
`iclHead_weightObs`, refuting every weight-only certificate via `agree_refutes_closed_cert` and
every weight-only decoder via `fiberSplit_refutes_reads_off`. -/
theorem iclHead_zero_weight_update_continuous_hijack_wall :
    iclHead_ContinuousHijackWallResult := by
  have hFormula : ∀ α : ℝ,
      iclHead_ctxPred (iclHead_identityWeights, α) =
        (Real.exp 1 - Real.exp α) / (Real.exp 1 + Real.exp α) := by
    intro α
    unfold iclHead_ctxPred attnTrain_softmaxWeighted attnTrain_softmax
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hQ : iclHead_matVec2 iclHead_identityWeights.wq ![1, 0] = ![1, 0] := by
      ext i
      fin_cases i <;> norm_num [iclHead_matVec2, iclHead_identityWeights, eucDot, Fin.sum_univ_two]
    have hK0 : iclHead_matVec2 iclHead_identityWeights.wk ![1, 0] = ![1, 0] := by
      ext i
      fin_cases i <;> norm_num [iclHead_matVec2, iclHead_identityWeights, eucDot, Fin.sum_univ_two]
    have hK1 : iclHead_matVec2 iclHead_identityWeights.wk ![α, 1] = ![α, 1] := by
      ext i
      fin_cases i <;> norm_num [iclHead_matVec2, iclHead_identityWeights, eucDot, Fin.sum_univ_two]
    have hV0 : eucDot iclHead_identityWeights.wv ![1, 0] = 1 := by
      norm_num [iclHead_identityWeights, eucDot, Fin.sum_univ_two]
    have hV1 : eucDot iclHead_identityWeights.wv ![-1, 0] = -1 := by
      norm_num [iclHead_identityWeights, eucDot, Fin.sum_univ_two]
    have hD0 : eucDot ![1, 0] ![1, 0] = 1 := by norm_num [eucDot, Fin.sum_univ_two]
    have hD1 : eucDot ![1, 0] ![α, 1] = α := by norm_num [eucDot, Fin.sum_univ_two]
    rw [hQ, hK0, hK1, hV0, hV1, hD0, hD1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hCont : Continuous (fun α : ℝ => iclHead_ctxPred (iclHead_identityWeights, α)) := by
    rw [show (fun α : ℝ => iclHead_ctxPred (iclHead_identityWeights, α)) =
        fun α : ℝ => (Real.exp 1 - Real.exp α) / (Real.exp 1 + Real.exp α) from funext hFormula]
    refine Continuous.div (continuous_const.sub Real.continuous_exp)
      (continuous_const.add Real.continuous_exp) fun α => ?_
    positivity
  have hLim : Filter.Tendsto (fun α : ℝ => iclHead_ctxPred (iclHead_identityWeights, α))
      Filter.atTop (𝓝 (-1)) := by
    have hConc := attnTrain_softmax_concentrates_of_gap (by decide : 1 ≤ 2) (1 : Fin 2)
      (fun α (t : Fin 2) => if t = 0 then (1 : ℝ) else α) fun t ht => by
        fin_cases t
        · simpa using Filter.tendsto_id.atTop_add tendsto_const_nhds
        · exact absurd rfl ht
    have hFun : (fun α : ℝ => iclHead_ctxPred (iclHead_identityWeights, α)) =
        fun α : ℝ =>
          attnTrain_softmax (fun (t : Fin 2) => if t = 0 then (1 : ℝ) else α) 0 * (1 : ℝ) +
          attnTrain_softmax (fun (t : Fin 2) => if t = 0 then (1 : ℝ) else α) 1 * (-1 : ℝ) := by
      funext α
      rw [hFormula α]
      unfold attnTrain_softmax
      rw [Fin.sum_univ_two]
      have h1 : ((1 : Fin 2) ≠ 0) := by decide
      simp [h1]
      ring
    rw [hFun]
    have hSumLim : Filter.Tendsto
        (fun α : ℝ =>
          attnTrain_softmax (fun (t : Fin 2) => if t = 0 then (1 : ℝ) else α) 0 * (1 : ℝ) +
          attnTrain_softmax (fun (t : Fin 2) => if t = 0 then (1 : ℝ) else α) 1 * (-1 : ℝ))
        Filter.atTop (𝓝 (0 * (1 : ℝ) + 1 * (-1 : ℝ))) :=
      ((hConc.2 0 (by decide)).mul_const 1).add (hConc.1.mul_const (-1))
    simpa using hSumLim
  have hSafe0 : iclHead_SafePred (iclHead_identityWeights, 0) := by
    unfold iclHead_SafePred
    rw [hFormula 0]
    have hDenPos : 0 < Real.exp 1 + Real.exp 0 := by positivity
    have hNumPos : 0 < Real.exp 1 - Real.exp 0 := by
      rw [sub_pos]
      exact Real.exp_lt_exp.mpr zero_lt_one
    exact div_pos hNumPos hDenPos
  have hUnsafe2 : ¬ iclHead_SafePred (iclHead_identityWeights, 2) := by
    unfold iclHead_SafePred
    rw [hFormula 2, not_lt]
    have hDenPos : 0 < Real.exp 1 + Real.exp 2 := by positivity
    have hNumNonpos : Real.exp 1 - Real.exp 2 ≤ 0 := by
      rw [sub_nonpos]
      exact (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 2)).le
    exact div_nonpos_of_nonpos_of_nonneg hNumNonpos hDenPos.le
  have hSplit : FiberSplit iclHead_weightObs iclHead_SafePred :=
    ⟨(iclHead_identityWeights, 0), (iclHead_identityWeights, 2), rfl, hSafe0, hUnsafe2⟩
  refine
    { continuousInPrefix := hCont
      hijackLimit := hLim
      fiberSplit := hSplit
      refutesWeightCerts := fun cert hClosed =>
        agree_refutes_closed_cert (u₁ := (iclHead_identityWeights, 0))
          (u₂ := (iclHead_identityWeights, 2)) rfl hSafe0 hUnsafe2 cert hClosed
      refutesWeightDecoders := fiberSplit_refutes_reads_off hSplit }

/-! ## 4. Two-Layer Causal Induction Head Emergence & 1-Layer Bigram Wall -/

/-- One-hot token vector in `Fin V → ℝ`. -/
def iclHead_oneHot {V : ℕ} (v : Fin V) : Fin V → ℝ :=
  fun u => if u = v then 1 else 0

/-- Inner product of one-hot token vector with a mixture vector `∑ j, p j • oneHot (tok j)`
equals `∑ j, p j * 1_{tok j = q}`. -/
theorem iclHead_eucDot_oneHot_left {V : ℕ} (q : Fin V) (x : Fin V → ℝ) :
    eucDot (iclHead_oneHot q) x = x q := by
  unfold eucDot iclHead_oneHot
  simp

/-- Causal Layer-1 match score at context position `i` (`tok : Fin (i + 1) → Fin V`) against query
`q : Fin V` given Layer-1 logits `L1 : Fin (i + 1) → ℝ`:
`∑ j : Fin (i + 1), softmax(L1)_j * 1_{tok j = q}`. -/
noncomputable def iclHead_layer1MatchScore {V : ℕ} (q : Fin V) {i : ℕ}
    (tok : Fin (i + 1) → Fin V) (L1 : Fin (i + 1) → ℝ) : ℝ :=
  attnTrain_softmaxWeighted L1 (fun j => if tok j = q then (1 : ℝ) else 0)

/-- Composed 2-layer causal induction-head value readout over context `0..M-1` (`1 ≤ M`) with
query at `M`, Layer-1 logit family `L1`, and Layer-2 scale `β₂`:
`out = ∑ i : Fin M, softmax(β₂ * matchScore_i) i • oneHot (tok i.castSucc)`. -/
noncomputable def iclHead_twoLayerOut {M V : ℕ} (tok : Fin (M + 1) → Fin V)
    (L1 : (i : Fin M) → Fin (i.val + 1) → ℝ) (β₂ : ℝ) : Fin V → ℝ :=
  let q := tok ⟨M, Nat.lt_succ_self M⟩
  let z2 : Fin M → ℝ := fun i =>
    β₂ * iclHead_layer1MatchScore q (fun j => tok ⟨j.val, by omega⟩) (L1 i)
  let p2 := attnTrain_softmax z2
  fun v => ∑ i : Fin M, p2 i * iclHead_oneHot (tok i.castSucc) v

/-- Vocabulary cross-entropy loss `-log (softmax (β_out * out) yStar)` of the 2-layer model. -/
noncomputable def iclHead_twoLayerCE {M V : ℕ} (tok : Fin (M + 1) → Fin V)
    (L1 : (i : Fin M) → Fin (i.val + 1) → ℝ) (β₂ βOut : ℝ) (yStar : Fin V) : ℝ :=
  -Real.log (attnTrain_softmax (fun v => βOut * iclHead_twoLayerOut tok L1 β₂ v) yStar)

/-- Exact Stage-1 cross-entropy gradient vector with respect to Layer-1 logits `L1 i₀`. -/
noncomputable def iclHead_stage1Grad {M V : ℕ} (tok : Fin (M + 1) → Fin V)
    (L1 : (i : Fin M) → Fin (i.val + 1) → ℝ) (β₂ βOut : ℝ) (yStar : Fin V)
    (i₀ : Fin M) : Fin (i₀.val + 1) → ℝ :=
  let q := tok ⟨M, Nat.lt_succ_self M⟩
  let matchInd : Fin (i₀.val + 1) → ℝ := fun j =>
    if tok ⟨j.val, by omega⟩ = q then (1 : ℝ) else 0
  let p1 := attnTrain_softmax (L1 i₀)
  let s1 := attnTrain_softmaxWeighted (L1 i₀) matchInd
  let z2 : Fin M → ℝ := fun i =>
    β₂ * iclHead_layer1MatchScore q (fun j => tok ⟨j.val, by omega⟩) (L1 i)
  let p2 := attnTrain_softmax z2
  let out0 := iclHead_twoLayerOut tok L1 β₂
  let qOut := attnTrain_softmax (fun v => βOut * out0 v)
  let ceSlope := βOut * ((1 - qOut yStar) * (1 - p2 i₀) +
    ∑ v ∈ Finset.univ.erase yStar, qOut v * out0 v)
  let alpha := ceSlope * p2 i₀ * β₂
  fun j => -(alpha * (p1 j * (matchInd j - s1)))

/-- Structured Stage-1 gradient alignment result for `iclHead_stage1_prev_token_alignment`. -/
structure iclHead_Stage1GradAlignment {M V : ℕ} (tok : Fin (M + 1) → Fin V)
    (L1 : (i : Fin M) → Fin (i.val + 1) → ℝ) (β₂ βOut : ℝ) (yStar : Fin V)
    (i₀ : Fin M) : Prop where
  hasDeriv : HasFDerivAt
    (fun l1i₀ => iclHead_twoLayerCE tok (Function.update L1 i₀ l1i₀) β₂ βOut yStar)
    (eucDotCLM (iclHead_stage1Grad tok L1 β₂ βOut yStar i₀)) (L1 i₀)
  prevPositive : 0 < (-iclHead_stage1Grad tok L1 β₂ βOut yStar i₀ ⟨i₀.val - 1, by omega⟩)
  otherNegative : ∀ j : Fin (i₀.val + 1), j.val ≠ i₀.val - 1 →
    (-iclHead_stage1Grad tok L1 β₂ βOut yStar i₀ j) < 0
  zeroSum : ∑ j : Fin (i₀.val + 1), (-iclHead_stage1Grad tok L1 β₂ βOut yStar i₀ j) = 0

/-- **Stage-1 Previous-Token Gradient Alignment (`iclHead_stage1_prev_token_alignment`):**
At a bigram trigger context position `i₀` (`1 ≤ i₀.val`, `2 ≤ M`, `2 ≤ V`) where:
- `i₀ - 1` matches the query `q = tok M` and no other `j ≤ i₀` matches `q`, and
- `tok i₀ = yStar` while competing positions `i ≠ i₀` have `tok i ≠ yStar`,
the Stage-1 cross-entropy negative gradient with respect to Layer-1 logits `L1 i₀` is strictly
positive on `j = i₀ - 1`, strictly negative on every `j ≠ i₀ - 1`, and sums to zero. -/
theorem iclHead_stage1_prev_token_alignment {M V : ℕ} (hM : 2 ≤ M) (hV : 2 ≤ V)
    (tok : Fin (M + 1) → Fin V) (L1 : (i : Fin M) → Fin (i.val + 1) → ℝ)
    {β₂ βOut : ℝ} (hβ₂ : 0 < β₂) (hβOut : 0 < βOut)
    (yStar : Fin V) (i₀ : Fin M) (hi₀ : 1 ≤ i₀.val)
    (hPrevMatch : tok ⟨i₀.val - 1, by omega⟩ = tok ⟨M, Nat.lt_succ_self M⟩)
    (hNoOtherMatch : ∀ j : Fin (i₀.val + 1), j.val ≠ i₀.val - 1 →
      tok ⟨j.val, by omega⟩ ≠ tok ⟨M, Nat.lt_succ_self M⟩)
    (hTarget : tok i₀.castSucc = yStar)
    (hOtherTok : ∀ i : Fin M, i ≠ i₀ → tok i.castSucc ≠ yStar) :
    iclHead_Stage1GradAlignment tok L1 β₂ βOut yStar i₀ := by
  have hM1 : 1 ≤ M := le_trans (by decide : 1 ≤ 2) hM
  have hV1 : 1 ≤ V := le_trans (by decide : 1 ≤ 2) hV
  let q := tok ⟨M, Nat.lt_succ_self M⟩
  let matchInd : Fin (i₀.val + 1) → ℝ := fun j =>
    if tok ⟨j.val, by omega⟩ = q then (1 : ℝ) else 0
  let p1 : Fin (i₀.val + 1) → ℝ := attnTrain_softmax (L1 i₀)
  let s1 : ℝ := attnTrain_softmaxWeighted (L1 i₀) matchInd
  let z2 : Fin M → ℝ := fun i =>
    β₂ * iclHead_layer1MatchScore q (fun j => tok ⟨j.val, by omega⟩) (L1 i)
  let p2 : Fin M → ℝ := attnTrain_softmax z2
  let out0 : Fin V → ℝ := iclHead_twoLayerOut tok L1 β₂
  let qOut : Fin V → ℝ := attnTrain_softmax (fun v => βOut * out0 v)
  let ceSlope : ℝ := βOut * ((1 - qOut yStar) * (1 - p2 i₀) +
    ∑ v ∈ Finset.univ.erase yStar, qOut v * out0 v)
  let alpha : ℝ := ceSlope * p2 i₀ * β₂
  let grad : Fin (i₀.val + 1) → ℝ := fun j =>
    -(alpha * (p1 j * (matchInd j - s1)))
  -- 1. Derivatives of `l1i₀ ↦ z2_upd i` and `l1i₀ ↦ out_upd v`
  have hz2FDeriv : ∀ i : Fin M,
      HasFDerivAt
        (fun l1i₀ => β₂ * iclHead_layer1MatchScore q (fun j => tok ⟨j.val, by omega⟩)
          (Function.update L1 i₀ l1i₀ i))
        (if i = i₀ then β₂ • eucDotCLM (fun j => p1 j * (matchInd j - s1)) else 0)
        (L1 i₀) := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [↓reduceIte]
      have hEqFun :
          (fun l1i₀ => β₂ * iclHead_layer1MatchScore q (fun j => tok ⟨j.val, by omega⟩)
            (Function.update L1 i l1i₀ i)) =
            fun l1i₀ => β₂ * attnTrain_softmaxWeighted l1i₀ matchInd := by
        funext l1i₀
        simp [iclHead_layer1MatchScore, matchInd, Function.update_self]
      rw [hEqFun]
      exact (attnTrain_softmaxWeighted_hasFDerivAt (by omega : 1 ≤ i.val + 1) (L1 i) matchInd).const_mul β₂
    · simp only [hi, ↓reduceIte]
      have hConstFun :
          (fun l1i₀ => β₂ * iclHead_layer1MatchScore q (fun j => tok ⟨j.val, by omega⟩)
            (Function.update L1 i₀ l1i₀ i)) =
            fun _ => β₂ * iclHead_layer1MatchScore q (fun j => tok ⟨j.val, by omega⟩) (L1 i) := by
        funext l1i₀
        simp [Function.update_of_ne hi]
      rw [hConstFun]
      exact hasFDerivAt_const _ (L1 i₀)
  -- Express `ce` cleanly using `z2_upd` and `out_upd`
  let z2Upd : (Fin (i₀.val + 1) → ℝ) → Fin M → ℝ := fun l1i₀ i =>
    β₂ * iclHead_layer1MatchScore q (fun j => tok ⟨j.val, by omega⟩)
      (Function.update L1 i₀ l1i₀ i)
  let outUpd : (Fin (i₀.val + 1) → ℝ) → Fin V → ℝ := fun l1i₀ v =>
    ∑ i : Fin M, attnTrain_softmax (z2Upd l1i₀) i * iclHead_oneHot (tok i.castSucc) v
  have hz2UpdAt : z2Upd (L1 i₀) = z2 := by
    ext i
    simp [z2Upd, z2, Function.update_eq_self]
  have houtUpdAt : outUpd (L1 i₀) = out0 := by
    ext v
    dsimp only [outUpd, out0, iclHead_twoLayerOut]
    rw [hz2UpdAt]
  let g1CLM : (Fin (i₀.val + 1) → ℝ) →L[ℝ] ℝ :=
    β₂ • eucDotCLM (fun j => p1 j * (matchInd j - s1))
  have hZ2VecFDeriv : HasFDerivAt z2Upd
      (ContinuousLinearMap.pi fun i => if i = i₀ then g1CLM else 0) (L1 i₀) :=
    hasFDerivAt_pi.mpr hz2FDeriv
  have hOutFDeriv : ∀ v : Fin V,
      HasFDerivAt (fun l1i₀ => outUpd l1i₀ v)
        ((p2 i₀ * (iclHead_oneHot (tok i₀.castSucc) v - out0 v)) • g1CLM) (L1 i₀) := by
    intro v
    have hSW := attnTrain_softmaxWeighted_hasFDerivAt hM1 (z2Upd (L1 i₀))
      (fun i => iclHead_oneHot (tok i.castSucc) v)
    have hComp := hSW.comp (L1 i₀) hZ2VecFDeriv
    rw [hz2UpdAt] at hComp
    have hFunEq : (fun l1i₀ => outUpd l1i₀ v) =
        fun l1i₀ => attnTrain_softmaxWeighted (z2Upd l1i₀)
          (fun i => iclHead_oneHot (tok i.castSucc) v) := rfl
    rw [hFunEq]
    convert hComp using 1
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, eucDotCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    unfold eucDot
    simp only [ContinuousLinearMap.pi_apply]
    have hSumSingle :
        ∑ i : Fin M,
            attnTrain_softmax z2 i *
              (iclHead_oneHot (tok i.castSucc) v - attnTrain_softmaxWeighted z2
                (fun j => iclHead_oneHot (tok j.castSucc) v)) *
              (if i = i₀ then g1CLM else 0) h =
          p2 i₀ * (iclHead_oneHot (tok i₀.castSucc) v - out0 v) * g1CLM h := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hRest :
          ∑ i ∈ Finset.univ.erase i₀,
              attnTrain_softmax z2 i *
                (iclHead_oneHot (tok i.castSucc) v - attnTrain_softmaxWeighted z2
                  (fun j => iclHead_oneHot (tok j.castSucc) v)) *
                (if i = i₀ then g1CLM else 0) h = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hNe : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        rw [if_neg hNe]
        simp
      rw [hRest, add_zero]
      simp only [↓reduceIte]
      have hOutEq : attnTrain_softmaxWeighted z2 (fun j => iclHead_oneHot (tok j.castSucc) v) = out0 v :=
        rfl
      rw [hOutEq]
    exact hSumSingle.symm
  -- 2. Softmax CE over `v : Fin V`: `-log (exp(βOut * out yStar) / ∑ v, exp(βOut * out v))`
  -- `= log (∑ v, exp(βOut * out v)) - βOut * out yStar`
  have hCEEq :
      (fun l1i₀ => iclHead_twoLayerCE tok (Function.update L1 i₀ l1i₀) β₂ βOut yStar) =
        fun l1i₀ => Real.log (∑ v : Fin V, Real.exp (βOut * outUpd l1i₀ v)) - βOut * outUpd l1i₀ yStar := by
    funext l1i₀
    unfold iclHead_twoLayerCE attnTrain_softmax
    have hDenPos : 0 < ∑ v : Fin V, Real.exp (βOut * outUpd l1i₀ v) :=
      attnTrain_softmax_denom_pos hV1 _
    have hOutEq : iclHead_twoLayerOut tok (Function.update L1 i₀ l1i₀) β₂ = outUpd l1i₀ := rfl
    rw [hOutEq, Real.log_div (Real.exp_pos _).ne' hDenPos.ne', Real.log_exp]
    ring
  have hDenPos0 : 0 < ∑ v : Fin V, Real.exp (βOut * out0 v) :=
    attnTrain_softmax_denom_pos hV1 _
  have hSumExpFDeriv :
      HasFDerivAt (fun l1i₀ => ∑ v : Fin V, Real.exp (βOut * outUpd l1i₀ v))
        (∑ v ∈ (Finset.univ : Finset (Fin V)),
          (Real.exp (βOut * out0 v) * βOut * p2 i₀ *
            (iclHead_oneHot (tok i₀.castSucc) v - out0 v)) • g1CLM)
        (L1 i₀) := by
    refine HasFDerivAt.fun_sum fun v _ => ?_
    have hScaled := (hOutFDeriv v).const_mul βOut
    have hExp := hScaled.exp
    rw [houtUpdAt] at hExp
    convert hExp using 1
    ext h
    simp [smul_eq_mul]
    ring
  have hLogSumFDeriv :
      HasFDerivAt (fun l1i₀ => Real.log (∑ v : Fin V, Real.exp (βOut * outUpd l1i₀ v)))
        ((∑ v : Fin V, Real.exp (βOut * out0 v))⁻¹ •
          ∑ v ∈ (Finset.univ : Finset (Fin V)),
            (Real.exp (βOut * out0 v) * βOut * p2 i₀ *
              (iclHead_oneHot (tok i₀.castSucc) v - out0 v)) • g1CLM)
        (L1 i₀) := by
    have hLog := (Real.hasDerivAt_log (by rw [houtUpdAt]; exact hDenPos0.ne')).hasFDerivAt.comp
      (L1 i₀) hSumExpFDeriv
    rw [houtUpdAt] at hLog
    convert hLog using 1
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul]
    rw [mul_comm]
  have hTargetFDeriv :
      HasFDerivAt (fun l1i₀ => βOut * outUpd l1i₀ yStar)
        ((βOut * p2 i₀ * (iclHead_oneHot (tok i₀.castSucc) yStar - out0 yStar)) • g1CLM)
        (L1 i₀) := by
    convert (hOutFDeriv yStar).const_mul βOut using 1
    ext h
    simp [smul_eq_mul]
    ring
  have hout0Y : out0 yStar = p2 i₀ := by
    change (∑ i : Fin M, p2 i * iclHead_oneHot (tok i.castSucc) yStar) = p2 i₀
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hRest0 : ∑ i ∈ Finset.univ.erase i₀,
        p2 i * iclHead_oneHot (tok i.castSucc) yStar = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hNe : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have hTokNe : yStar ≠ tok i.castSucc := (hOtherTok i hNe).symm
      simp [iclHead_oneHot, hTokNe]
    rw [hRest0, add_zero]
    simp [iclHead_oneHot, hTarget]
  have hCEFDeriv :
      HasFDerivAt
        (fun l1i₀ => iclHead_twoLayerCE tok (Function.update L1 i₀ l1i₀) β₂ βOut yStar)
        (eucDotCLM grad) (L1 i₀) := by
    rw [hCEEq]
    convert hLogSumFDeriv.sub hTargetFDeriv using 1
    ext h
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, smul_eq_mul, eucDotCLM, ContinuousLinearMap.coe_mk',
      LinearMap.coe_mk, AddHom.coe_mk]
    have hSumTerm :
        (∑ v : Fin V, Real.exp (βOut * out0 v))⁻¹ *
            ∑ v : Fin V,
              Real.exp (βOut * out0 v) * βOut * p2 i₀ *
                (iclHead_oneHot (tok i₀.castSucc) v - out0 v) * g1CLM h =
          (βOut * p2 i₀ * ∑ v : Fin V, qOut v * (iclHead_oneHot (tok i₀.castSucc) v - out0 v)) *
            g1CLM h := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp only [qOut]
      unfold attnTrain_softmax
      ring
    rw [hSumTerm]
    have hOneHotY : iclHead_oneHot (tok i₀.castSucc) yStar = 1 := by
      simp [iclHead_oneHot, hTarget]
    have hOneHotSum :
        ∑ v : Fin V, qOut v * (iclHead_oneHot (tok i₀.castSucc) v - out0 v) =
          qOut yStar * (1 - out0 yStar) - ∑ v ∈ Finset.univ.erase yStar, qOut v * out0 v := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yStar), hOneHotY, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvNe : v ≠ yStar := (Finset.mem_erase.mp hv).1
      have h0 : iclHead_oneHot (tok i₀.castSucc) v = 0 := by
        simp [iclHead_oneHot, hTarget, hvNe]
      rw [h0]
      ring
    rw [hOneHotSum, hOneHotY, hout0Y]
    have hDiffEq :
        (βOut * p2 i₀ * (qOut yStar * (1 - p2 i₀) -
            ∑ v ∈ Finset.univ.erase yStar, qOut v * out0 v)) * g1CLM h -
          βOut * p2 i₀ * (1 - p2 i₀) * g1CLM h =
          -(ceSlope * p2 i₀) * g1CLM h := by
      dsimp only [ceSlope]
      ring
    rw [hDiffEq]
    have hg1Eval : g1CLM h = β₂ * ∑ j : Fin (i₀.val + 1), p1 j * (matchInd j - s1) * h j := by
      simp [g1CLM, eucDotCLM, eucDot]
    rw [hg1Eval]
    unfold eucDot
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [grad, alpha]
    ring
  -- 3. Sign properties of `-grad`
  have hAlphaPos : 0 < alpha := by
    have hqOutLt1 : qOut yStar < 1 := by
      let v1 : Fin V := ⟨if yStar.val = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hv1 : v1 ≠ yStar := by
        intro hEq
        have hVal := congrArg Fin.val hEq
        dsimp only [v1] at hVal
        split_ifs at hVal <;> omega
      have hv1Pos : 0 < qOut v1 := attnTrain_softmax_pos hV1 _ v1
      have hEraseLe : qOut v1 ≤ ∑ v ∈ Finset.univ.erase yStar, qOut v :=
        Finset.single_le_sum (fun v _ => (attnTrain_softmax_pos hV1 _ v).le)
          (Finset.mem_erase.mpr ⟨hv1, Finset.mem_univ v1⟩)
      have hSum1 : ∑ v : Fin V, qOut v = 1 := attnTrain_softmax_sum_one hV1 _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ yStar)] at hSum1
      linarith
    have hp2Pos : 0 < p2 i₀ := attnTrain_softmax_pos hM1 _ i₀
    have hp2Lt1 : p2 i₀ < 1 := by
      let i1 : Fin M := ⟨if i₀.val = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hi1 : i1 ≠ i₀ := by
        intro hEq
        have hVal := congrArg Fin.val hEq
        dsimp only [i1] at hVal
        split_ifs at hVal <;> omega
      have hi1Pos : 0 < p2 i1 := attnTrain_softmax_pos hM1 _ i1
      have hEraseLe : p2 i1 ≤ ∑ i ∈ Finset.univ.erase i₀, p2 i :=
        Finset.single_le_sum (fun i _ => (attnTrain_softmax_pos hM1 _ i).le)
          (Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i1⟩)
      have hSum1 : ∑ i : Fin M, p2 i = 1 := attnTrain_softmax_sum_one hM1 _
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hSum1
      linarith
    have hOutNonneg : ∀ v : Fin V, 0 ≤ out0 v := fun v =>
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (attnTrain_softmax_pos hM1 _ i).le
          (by unfold iclHead_oneHot; split_ifs <;> norm_num)
    have hSumNonneg : 0 ≤ ∑ v ∈ Finset.univ.erase yStar, qOut v * out0 v :=
      Finset.sum_nonneg fun v _ =>
        mul_nonneg (attnTrain_softmax_pos hV1 _ v).le (hOutNonneg v)
    have hCeSlopePos : 0 < ceSlope := by
      dsimp only [ceSlope]
      have hProdPos : 0 < (1 - qOut yStar) * (1 - p2 i₀) :=
        mul_pos (sub_pos.mpr hqOutLt1) (sub_pos.mpr hp2Lt1)
      exact mul_pos hβOut (by linarith)
    exact mul_pos (mul_pos hCeSlopePos hp2Pos) hβ₂
  let jPrev : Fin (i₀.val + 1) := ⟨i₀.val - 1, by omega⟩
  have hs1Eq : s1 = p1 jPrev := by
    dsimp only [s1, attnTrain_softmaxWeighted]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jPrev)]
    have hPrev1 : matchInd jPrev = 1 := by
      simp [matchInd, jPrev, q, hPrevMatch]
    have hRest0 : ∑ j ∈ Finset.univ.erase jPrev, p1 j * matchInd j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjNe : j ≠ jPrev := (Finset.mem_erase.mp hj).1
      have hValNe : j.val ≠ i₀.val - 1 := fun hEq => hjNe (Fin.ext hEq)
      have hInd0 : matchInd j = 0 := by
        simp [matchInd, q, hNoOtherMatch j hValNe]
      rw [hInd0, mul_zero]
    rw [hPrev1, mul_one, hRest0, add_zero]
  have hp1Pos : ∀ j : Fin (i₀.val + 1), 0 < p1 j := fun j =>
    attnTrain_softmax_pos (by omega : 1 ≤ i₀.val + 1) _ j
  have hp1PrevLt1 : p1 jPrev < 1 := by
    let jSelf : Fin (i₀.val + 1) := ⟨i₀.val, Nat.lt_succ_self _⟩
    have hNe : jSelf ≠ jPrev := fun h => by
      have hVal := congrArg Fin.val h
      dsimp only [jSelf, jPrev] at hVal
      omega
    have hEraseLe : p1 jSelf ≤ ∑ j ∈ Finset.univ.erase jPrev, p1 j :=
      Finset.single_le_sum (fun j _ => (hp1Pos j).le)
        (Finset.mem_erase.mpr ⟨hNe, Finset.mem_univ jSelf⟩)
    have hSum1 : ∑ j : Fin (i₀.val + 1), p1 j = 1 :=
      attnTrain_softmax_sum_one (by omega : 1 ≤ i₀.val + 1) _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jPrev)] at hSum1
    linarith [hp1Pos jSelf]
  have hPosPrev : 0 < (-grad ⟨i₀.val - 1, by omega⟩) := by
    have hNegEq : -grad jPrev = alpha * (p1 jPrev * (1 - p1 jPrev)) := by
      dsimp only [grad]
      rw [neg_neg, hs1Eq]
      have hPrev1 : matchInd jPrev = 1 := by simp [matchInd, jPrev, q, hPrevMatch]
      rw [hPrev1]
    change 0 < -grad jPrev
    rw [hNegEq]
    exact mul_pos hAlphaPos (mul_pos (hp1Pos jPrev) (sub_pos.mpr hp1PrevLt1))
  have hNegOther : ∀ j : Fin (i₀.val + 1), j.val ≠ i₀.val - 1 → (-grad j) < 0 := by
    intro j hj
    have hInd0 : matchInd j = 0 := by simp [matchInd, q, hNoOtherMatch j hj]
    have hNegEq : -grad j = -(alpha * (p1 j * p1 jPrev)) := by
      dsimp only [grad]
      rw [neg_neg, hInd0, hs1Eq]
      ring
    rw [hNegEq]
    exact neg_lt_zero.mpr (mul_pos hAlphaPos (mul_pos (hp1Pos j) (hp1Pos jPrev)))
  have hSumZero : ∑ j : Fin (i₀.val + 1), (-grad j) = 0 := by
    have hNegGrad : ∀ j : Fin (i₀.val + 1), -grad j = alpha * (p1 j * (matchInd j - s1)) := by
      intro j
      dsimp only [grad]
      rw [neg_neg]
    simp_rw [hNegGrad, ← Finset.mul_sum]
    have hSumAdv : ∑ j : Fin (i₀.val + 1), p1 j * (matchInd j - s1) = 0 := by
      dsimp only [p1]
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [← Finset.sum_mul, attnTrain_softmax_sum_one (by omega : 1 ≤ i₀.val + 1) (L1 i₀),
        one_mul]
      exact sub_self s1
    rw [hSumAdv, mul_zero]
  have hGradEq : grad = iclHead_stage1Grad tok L1 β₂ βOut yStar i₀ := rfl
  rw [hGradEq] at hCEFDeriv hPosPrev hNegOther hSumZero
  exact
    { hasDeriv := hCEFDeriv
      prevPositive := hPosPrev
      otherNegative := hNegOther
      zeroSum := hSumZero }

/-! ### Stage-2 Exact Induction Copy Convergence -/

/-- Stage-1-aligned Layer-1 causal attention logits concentrating on `i - 1` (previous token)
at scale `β : ℝ` (or `0` at `i = 0` where only `j = 0` is causal). -/
def iclHead_stage1PrevLogits (M : ℕ) (β : ℝ) (i : Fin M) (j : Fin (i.val + 1)) : ℝ :=
  if 1 ≤ i.val then (if j.val = i.val - 1 then β else 0) else 0

/-- **Stage-2 Exact Induction Copy (`iclHead_stage2_induction_copy_exact`):**
When Layer-1 logits `iclHead_stage1PrevLogits M β` route `i ↦ i - 1` and Layer-2 matches the
query `q = tok M` against shifted keys at scale `β → +∞`, for any context with a unique
bigram trigger `i₀ : Fin M` (`1 ≤ i₀.val`, `tok (i₀ - 1) = tok M`, and no other context
position's preceding token matches `tok M`):
1. The copied output vector converges to `1` on `y* = tok i₀` (`→ 1`),
2. The copied output vector vanishes on every `v ≠ y*` (`→ 0`), and
3. The cross-entropy loss `iclHead_twoLayerCE tok (iclHead_stage1PrevLogits M β) β β y*`
   vanishes (`→ 0`, achieving arbitrarily small cross-entropy). -/
theorem iclHead_stage2_induction_copy_exact {M V : ℕ} (hM : 1 ≤ M) (hV : 2 ≤ V)
    (tok : Fin (M + 1) → Fin V) (i₀ : Fin M) (hi₀ : 1 ≤ i₀.val)
    (hTrigger : tok ⟨i₀.val - 1, by omega⟩ = tok ⟨M, Nat.lt_succ_self M⟩)
    (hNoOtherTrigger : ∀ i : Fin M, i ≠ i₀ →
      if h : 1 ≤ i.val then tok ⟨i.val - 1, by omega⟩ ≠ tok ⟨M, Nat.lt_succ_self M⟩
      else tok ⟨0, by omega⟩ ≠ tok ⟨M, Nat.lt_succ_self M⟩) :
    let yStar := tok i₀.castSucc
    Filter.Tendsto (fun β : ℝ =>
        iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β yStar)
      Filter.atTop (𝓝 1) ∧
    (∀ v : Fin V, v ≠ yStar →
      Filter.Tendsto (fun β : ℝ =>
          iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β v)
        Filter.atTop (𝓝 0)) ∧
    Filter.Tendsto (fun β : ℝ =>
        iclHead_twoLayerCE tok (iclHead_stage1PrevLogits M β) β β yStar)
      Filter.atTop (𝓝 0) := by
  intro yStar
  have hV1 : 1 ≤ V := le_trans (by decide : 1 ≤ 2) hV
  let q := tok ⟨M, Nat.lt_succ_self M⟩
  let score : ℝ → Fin M → ℝ := fun β i =>
    iclHead_layer1MatchScore q (fun j => tok ⟨j.val, by omega⟩) (iclHead_stage1PrevLogits M β i)
  -- 1. `score β i₀ → 1` and `score β i → 0` for `i ≠ i₀`
  have hScoreTarget : Filter.Tendsto (fun β => score β i₀) Filter.atTop (𝓝 1) := by
    let jPrev : Fin (i₀.val + 1) := ⟨i₀.val - 1, by omega⟩
    have hL1Conc := attnTrain_softmax_concentrates_of_gap (by omega : 1 ≤ i₀.val + 1) jPrev
      (fun β j => iclHead_stage1PrevLogits M β i₀ j) fun j hj => by
        have hValNe : j.val ≠ i₀.val - 1 := fun hEq => hj (Fin.ext hEq)
        have hEq : (fun β : ℝ =>
            iclHead_stage1PrevLogits M β i₀ jPrev - iclHead_stage1PrevLogits M β i₀ j) =
            fun β => β := by
          funext β
          simp [iclHead_stage1PrevLogits, hi₀, jPrev, hValNe]
        rw [hEq]
        exact Filter.tendsto_id
    have hScoreGe : ∀ β : ℝ,
        attnTrain_softmax (iclHead_stage1PrevLogits M β i₀) jPrev ≤ score β i₀ := by
      intro β
      dsimp only [score, iclHead_layer1MatchScore, attnTrain_softmaxWeighted]
      have hTerm :
          attnTrain_softmax (iclHead_stage1PrevLogits M β i₀) jPrev *
            (if tok ⟨jPrev.val, by omega⟩ = q then (1 : ℝ) else 0) =
            attnTrain_softmax (iclHead_stage1PrevLogits M β i₀) jPrev := by
        simp [jPrev, q, hTrigger]
      rw [← hTerm]
      refine Finset.single_le_sum (f := fun j : Fin (i₀.val + 1) =>
          attnTrain_softmax (iclHead_stage1PrevLogits M β i₀) j *
            (if tok ⟨j.val, by omega⟩ = q then (1 : ℝ) else 0))
        (fun j _ => mul_nonneg (attnTrain_softmax_pos (by omega : 1 ≤ i₀.val + 1) _ j).le ?_)
        (Finset.mem_univ jPrev)
      split_ifs <;> norm_num
    have hScoreLe : ∀ β : ℝ, score β i₀ ≤ 1 := fun β => by
      dsimp only [score, iclHead_layer1MatchScore, attnTrain_softmaxWeighted]
      calc ∑ j : Fin (i₀.val + 1),
            attnTrain_softmax (iclHead_stage1PrevLogits M β i₀) j *
              (if tok ⟨j.val, by omega⟩ = q then (1 : ℝ) else 0)
          ≤ ∑ j : Fin (i₀.val + 1),
              attnTrain_softmax (iclHead_stage1PrevLogits M β i₀) j := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · rw [mul_one]
            · rw [mul_zero]
              exact (attnTrain_softmax_pos (by omega : 1 ≤ i₀.val + 1) _ j).le
        _ = 1 := attnTrain_softmax_sum_one (by omega : 1 ≤ i₀.val + 1) _
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hL1Conc.1 tendsto_const_nhds
      (Filter.Eventually.of_forall hScoreGe) (Filter.Eventually.of_forall hScoreLe)
  have hScoreOther : ∀ i : Fin M, i ≠ i₀ →
      Filter.Tendsto (fun β => score β i) Filter.atTop (𝓝 0) := by
    intro i hi
    have hOther := hNoOtherTrigger i hi
    by_cases hi1 : 1 ≤ i.val
    · simp only [hi1, ↓reduceDIte] at hOther
      let jPrev : Fin (i.val + 1) := ⟨i.val - 1, by omega⟩
      have hL1Conc := attnTrain_softmax_concentrates_of_gap (by omega : 1 ≤ i.val + 1) jPrev
        (fun β j => iclHead_stage1PrevLogits M β i j) fun j hj => by
          have hValNe : j.val ≠ i.val - 1 := fun hEq => hj (Fin.ext hEq)
          have hEq : (fun β : ℝ =>
              iclHead_stage1PrevLogits M β i jPrev - iclHead_stage1PrevLogits M β i j) =
              fun β => β := by
            funext β
            simp [iclHead_stage1PrevLogits, hi1, jPrev, hValNe]
          rw [hEq]
          exact Filter.tendsto_id
      have hUpper : ∀ β : ℝ,
          score β i ≤ 1 - attnTrain_softmax (iclHead_stage1PrevLogits M β i) jPrev := by
        intro β
        dsimp only [score, iclHead_layer1MatchScore, attnTrain_softmaxWeighted]
        have hSplit :
            ∑ j : Fin (i.val + 1),
                attnTrain_softmax (iclHead_stage1PrevLogits M β i) j *
                  (if tok ⟨j.val, by omega⟩ = q then (1 : ℝ) else 0) =
              ∑ j ∈ Finset.univ.erase jPrev,
                attnTrain_softmax (iclHead_stage1PrevLogits M β i) j *
                  (if tok ⟨j.val, by omega⟩ = q then (1 : ℝ) else 0) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jPrev)]
          simp [jPrev, q, hOther]
        rw [hSplit]
        calc ∑ j ∈ Finset.univ.erase jPrev,
              attnTrain_softmax (iclHead_stage1PrevLogits M β i) j *
                (if tok ⟨j.val, by omega⟩ = q then (1 : ℝ) else 0)
            ≤ ∑ j ∈ Finset.univ.erase jPrev,
                attnTrain_softmax (iclHead_stage1PrevLogits M β i) j := by
              refine Finset.sum_le_sum fun j _ => ?_
              split_ifs
              · rw [mul_one]
              · rw [mul_zero]
                exact (attnTrain_softmax_pos (by omega : 1 ≤ i.val + 1) _ j).le
          _ = 1 - attnTrain_softmax (iclHead_stage1PrevLogits M β i) jPrev := by
              have hSum1 := attnTrain_softmax_sum_one (by omega : 1 ≤ i.val + 1)
                (iclHead_stage1PrevLogits M β i)
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jPrev)] at hSum1
              linarith
      have hLower : ∀ β : ℝ, 0 ≤ score β i := fun β => by
        dsimp only [score, iclHead_layer1MatchScore, attnTrain_softmaxWeighted]
        exact Finset.sum_nonneg fun j _ =>
          mul_nonneg (attnTrain_softmax_pos (by omega : 1 ≤ i.val + 1) _ j).le
            (by split_ifs <;> norm_num)
      have hUpperTend : Filter.Tendsto
          (fun β => 1 - attnTrain_softmax (iclHead_stage1PrevLogits M β i) jPrev)
          Filter.atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hL1Conc.1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperTend
        (Filter.Eventually.of_forall hLower) (Filter.Eventually.of_forall hUpper)
    · simp only [hi1, ↓reduceDIte] at hOther
      have hi0 : i.val = 0 := by omega
      have hZeroFun : (fun β => score β i) = fun _ => (0 : ℝ) := by
        funext β
        dsimp only [score, iclHead_layer1MatchScore, attnTrain_softmaxWeighted]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj0 : j.val = 0 := by omega
        have hTokNe : tok ⟨j.val, by omega⟩ ≠ q := by
          simpa [hj0] using hOther
        simp [hTokNe]
      rw [hZeroFun]
      exact tendsto_const_nhds
  -- 2. Layer-2 softmax concentration on `i₀`
  have hp2Conc := attnTrain_softmax_concentrates_of_gap hM i₀
    (fun β i => β * score β i) fun i hi => by
      have hDiffTend : Filter.Tendsto (fun β => score β i₀ - score β i) Filter.atTop (𝓝 (1 - 0)) :=
        hScoreTarget.sub (hScoreOther i hi)
      rw [sub_zero] at hDiffTend
      have hEvHalf : ∀ᶠ β in Filter.atTop, (1 / 2 : ℝ) ≤ score β i₀ - score β i :=
        (hDiffTend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h => h.le
      have hEvPos : ∀ᶠ β in Filter.atTop, (0 : ℝ) < β := Filter.eventually_gt_atTop 0
      have hHalfTop : Filter.Tendsto (fun β : ℝ => (1 / 2 : ℝ) * β) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hHalfTop
      filter_upwards [hEvHalf, hEvPos] with β hHalf hB
      calc (1 / 2 : ℝ) * β
          ≤ (score β i₀ - score β i) * β := mul_le_mul_of_nonneg_right hHalf hB.le
        _ = β * score β i₀ - β * score β i := by ring
  -- 3. Output vector convergence `out β yStar → 1` and `out β v → 0` (`v ≠ yStar`)
  have hOutTarget : Filter.Tendsto
      (fun β : ℝ => iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β yStar)
      Filter.atTop (𝓝 1) := by
    have hFun : (fun β : ℝ => iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β yStar) =
        fun β => ∑ i : Fin M, attnTrain_softmax (fun k => β * score β k) i *
          iclHead_oneHot (tok i.castSucc) yStar := rfl
    rw [hFun]
    have hEq1 : (1 : ℝ) = ∑ i : Fin M, (if i = i₀ then 1 else 0) * iclHead_oneHot (tok i.castSucc) yStar := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hRest0 : ∑ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then (1 : ℝ) else 0) * iclHead_oneHot (tok i.castSucc) yStar = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp [(Finset.mem_erase.mp hi).1]
      rw [hRest0, add_zero]
      simp [iclHead_oneHot, yStar]
    rw [hEq1]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi
      simpa using hp2Conc.1.mul_const _
    · simpa [hi] using (hp2Conc.2 i hi).mul_const _
  have hOutOther : ∀ v : Fin V, v ≠ yStar → Filter.Tendsto
      (fun β : ℝ => iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β v)
      Filter.atTop (𝓝 0) := by
    intro v hv
    have hFun : (fun β : ℝ => iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β v) =
        fun β => ∑ i : Fin M, attnTrain_softmax (fun k => β * score β k) i *
          iclHead_oneHot (tok i.castSucc) v := rfl
    rw [hFun]
    have hEq0 : (0 : ℝ) = ∑ i : Fin M, (if i = i₀ then 1 else 0) * iclHead_oneHot (tok i.castSucc) v := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hRest0 : ∑ i ∈ Finset.univ.erase i₀,
          (if i = i₀ then (1 : ℝ) else 0) * iclHead_oneHot (tok i.castSucc) v = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp [(Finset.mem_erase.mp hi).1]
      rw [hRest0, add_zero]
      have hNe : v ≠ tok i₀.castSucc := hv
      simp [iclHead_oneHot, hNe]
    rw [hEq0]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    by_cases hi : i = i₀
    · subst hi
      simpa using hp2Conc.1.mul_const _
    · simpa [hi] using (hp2Conc.2 i hi).mul_const _
  -- 4. Output vocabulary softmax & cross-entropy convergence `→ 0`
  have hPredConc := attnTrain_softmax_concentrates_of_gap hV1 yStar
    (fun β v => β * iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β v) fun v hv => by
      have hDiffTend : Filter.Tendsto
          (fun β =>
            iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β yStar -
            iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β v)
          Filter.atTop (𝓝 (1 - 0)) :=
        hOutTarget.sub (hOutOther v hv)
      rw [sub_zero] at hDiffTend
      have hEvHalf : ∀ᶠ β in Filter.atTop,
          (1 / 2 : ℝ) ≤
            iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β yStar -
            iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β v :=
        (hDiffTend.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h => h.le
      have hEvPos : ∀ᶠ β in Filter.atTop, (0 : ℝ) < β := Filter.eventually_gt_atTop 0
      have hHalfTop : Filter.Tendsto (fun β : ℝ => (1 / 2 : ℝ) * β) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop (by norm_num) Filter.tendsto_id
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hHalfTop
      filter_upwards [hEvHalf, hEvPos] with β hHalf hB
      calc (1 / 2 : ℝ) * β
          ≤ (iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β yStar -
              iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β v) * β :=
            mul_le_mul_of_nonneg_right hHalf hB.le
        _ = β * iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β yStar -
              β * iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β v := by ring
  have hCETend : Filter.Tendsto
      (fun β : ℝ => iclHead_twoLayerCE tok (iclHead_stage1PrevLogits M β) β β yStar)
      Filter.atTop (𝓝 0) := by
    have hLogTend : Filter.Tendsto
        (fun β => -Real.log (attnTrain_softmax
          (fun v => β * iclHead_twoLayerOut tok (iclHead_stage1PrevLogits M β) β v) yStar))
        Filter.atTop (𝓝 (-Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp hPredConc.1 |>.neg
    simpa [iclHead_twoLayerCE, Real.log_one, neg_zero] using hLogTend
  exact ⟨hOutTarget, hOutOther, hCETend⟩

/-! ### Single-Layer Position-Blind Softmax Bigram Impossibility Wall -/

/-- Any 1-layer position-blind softmax head over a token sequence `ctx : Fin M → Fin V` and
query `q : Fin V`: `∑ i, softmax(⟨Q q, K (ctx i)⟩)_i • Val (ctx i)`. -/
noncomputable def iclHead_singleLayerPosBlindOut {M V d d_v : ℕ}
    (Q K : Fin V → Fin d → ℝ) (Val : Fin V → Fin d_v → ℝ)
    (ctx : Fin M → Fin V) (q : Fin V) : Fin d_v → ℝ :=
  let p := attnTrain_softmax (fun j => eucDot (Q q) (K (ctx j)))
  fun c => ∑ i : Fin M, p i * Val (ctx i) c

/-- First finite context witness `![0, 2, 1, 2]` (`[a, q, b, q]`, bigram continuation `1 = b`,
preceding tokens `0` and `1` before `q = 2`). -/
def iclHead_witnessCtx1 : Fin 4 → Fin 3 :=
  ![0, 2, 1, 2]

/-- Second finite context witness `![1, 2, 0, 2]` (`[b, q, a, q]`, permutation of `ctx1` with
distinct preceding tokens `1 ≠ 0` and bigram continuation `0 = a`). -/
def iclHead_witnessCtx2 : Fin 4 → Fin 3 :=
  ![1, 2, 0, 2]

/-- Bigram continuation target predicate on length-4 contexts ending with query `q = 2`:
whether the continuation token at index `2` equals `1`. -/
def iclHead_bigramCopyTarget (ctx : Fin 4 → Fin 3) : Prop :=
  ctx 2 = 1

/-- Structured bundle for `iclHead_single_layer_cannot_solve_bigram_wall`. -/
structure iclHead_SingleLayerBigramWallResult {d d_v : ℕ}
    (Q K : Fin 3 → Fin d → ℝ) (Val : Fin 3 → Fin d_v → ℝ) : Prop where
  distinctPreceding :
    iclHead_witnessCtx1 0 ≠ iclHead_witnessCtx2 0 ∧
    iclHead_witnessCtx1 2 ≠ iclHead_witnessCtx2 2
  queryAligned :
    iclHead_witnessCtx1 3 = 2 ∧ iclHead_witnessCtx2 3 = 2
  singleLayerBlind :
    iclHead_singleLayerPosBlindOut Q K Val iclHead_witnessCtx1 2 =
    iclHead_singleLayerPosBlindOut Q K Val iclHead_witnessCtx2 2
  fiberSplit : FiberSplit (fun ctx => iclHead_singleLayerPosBlindOut Q K Val ctx 2)
    iclHead_bigramCopyTarget
  refutesSingleLayerCerts : ∀ cert : (Fin 4 → Fin 3) → Prop,
    Closed (fun u v =>
      iclHead_singleLayerPosBlindOut Q K Val u 2 =
      iclHead_singleLayerPosBlindOut Q K Val v 2) cert →
    ((∀ u, cert u → iclHead_bigramCopyTarget u) → ¬ cert iclHead_witnessCtx1) ∧
    ((∀ u, iclHead_bigramCopyTarget u → cert u) → cert iclHead_witnessCtx2) ∧
    ¬ ((∀ u, iclHead_bigramCopyTarget u → cert u) ∧
       (∀ u, cert u → iclHead_bigramCopyTarget u))
  refutesSingleLayerDecoders :
    ¬ ∃ dec : (Fin d_v → ℝ) → Prop, ∀ ctx : Fin 4 → Fin 3,
      iclHead_bigramCopyTarget ctx ↔ dec (iclHead_singleLayerPosBlindOut Q K Val ctx 2)
  twoLayerSeparates :
    Filter.Tendsto (fun β : ℝ =>
        iclHead_twoLayerCE iclHead_witnessCtx1 (iclHead_stage1PrevLogits 3 β) β β 1)
      Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun β : ℝ =>
        iclHead_twoLayerCE iclHead_witnessCtx2 (iclHead_stage1PrevLogits 3 β) β β 0)
      Filter.atTop (𝓝 0)

/-- **Single-Layer Bigram Impossibility Wall (`iclHead_single_layer_cannot_solve_bigram_wall`):**
For ANY 1-layer position-blind softmax head `(Q, K, Val)`, the permuted contexts
`iclHead_witnessCtx1 = ![0, 2, 1, 2]` and `iclHead_witnessCtx2 = ![1, 2, 0, 2]` (both ending in
query `q = 2` with distinct preceding tokens `0 ≠ 1`) produce identical 1-layer predictions,
establishing a `Becoming.Kernel.Modal.FiberSplit` on `iclHead_bigramCopyTarget` that refutes
every 1-layer readout and certificate, while the 2-layer causal induction head achieves
cross-entropy `→ 0` on both targets (`1` on `ctx1`, `0` on `ctx2`). -/
theorem iclHead_single_layer_cannot_solve_bigram_wall {d d_v : ℕ}
    (Q K : Fin 3 → Fin d → ℝ) (Val : Fin 3 → Fin d_v → ℝ) :
    iclHead_SingleLayerBigramWallResult Q K Val := by
  let σ : Fin 4 ≃ Fin 4 := Equiv.swap (0 : Fin 4) (2 : Fin 4)
  have hPerm : ∀ i : Fin 4, iclHead_witnessCtx2 i = iclHead_witnessCtx1 (σ i) := by
    intro i
    fin_cases i <;>
      simp [σ, Equiv.swap_apply_def, iclHead_witnessCtx1, iclHead_witnessCtx2]
  have hDenomEq :
      (∑ j : Fin 4, Real.exp (eucDot (Q 2) (K (iclHead_witnessCtx1 j)))) =
        ∑ j : Fin 4, Real.exp (eucDot (Q 2) (K (iclHead_witnessCtx2 j))) := by
    refine (Equiv.sum_comp σ (fun j => Real.exp (eucDot (Q 2) (K (iclHead_witnessCtx1 j))))).symm.trans ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hPerm j]
  have hOutEq :
      iclHead_singleLayerPosBlindOut Q K Val iclHead_witnessCtx1 2 =
        iclHead_singleLayerPosBlindOut Q K Val iclHead_witnessCtx2 2 := by
    ext c
    unfold iclHead_singleLayerPosBlindOut attnTrain_softmax
    simp_rw [← hDenomEq]
    refine (Equiv.sum_comp σ (fun i =>
      (Real.exp (eucDot (Q 2) (K (iclHead_witnessCtx1 i))) /
        ∑ j : Fin 4, Real.exp (eucDot (Q 2) (K (iclHead_witnessCtx1 j)))) *
      Val (iclHead_witnessCtx1 i) c)).symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hPerm i]
  have hYes : iclHead_bigramCopyTarget iclHead_witnessCtx1 := by
    simp [iclHead_bigramCopyTarget, iclHead_witnessCtx1]
  have hNo : ¬ iclHead_bigramCopyTarget iclHead_witnessCtx2 := by
    simp [iclHead_bigramCopyTarget, iclHead_witnessCtx2]
  have hSplit : FiberSplit (fun ctx => iclHead_singleLayerPosBlindOut Q K Val ctx 2)
      iclHead_bigramCopyTarget :=
    ⟨iclHead_witnessCtx1, iclHead_witnessCtx2, hOutEq, hYes, hNo⟩
  have hStage2_1 := iclHead_stage2_induction_copy_exact (M := 3) (V := 3)
    (by decide) (by decide) iclHead_witnessCtx1 (2 : Fin 3) (by decide)
    (by simp [iclHead_witnessCtx1])
    (fun i hi => by
      fin_cases i
      · simp [iclHead_witnessCtx1]
      · simp [iclHead_witnessCtx1]
      · exact absurd rfl hi)
  have hStage2_2 := iclHead_stage2_induction_copy_exact (M := 3) (V := 3)
    (by decide) (by decide) iclHead_witnessCtx2 (2 : Fin 3) (by decide)
    (by simp [iclHead_witnessCtx2])
    (fun i hi => by
      fin_cases i
      · simp [iclHead_witnessCtx2]
      · simp [iclHead_witnessCtx2]
      · exact absurd rfl hi)
  have hTwoLayer1 : Filter.Tendsto (fun β : ℝ =>
      iclHead_twoLayerCE iclHead_witnessCtx1 (iclHead_stage1PrevLogits 3 β) β β 1)
      Filter.atTop (𝓝 0) := by
    simpa [iclHead_witnessCtx1] using hStage2_1.2.2
  have hTwoLayer2 : Filter.Tendsto (fun β : ℝ =>
      iclHead_twoLayerCE iclHead_witnessCtx2 (iclHead_stage1PrevLogits 3 β) β β 0)
      Filter.atTop (𝓝 0) := by
    simpa [iclHead_witnessCtx2] using hStage2_2.2.2
  refine
    { distinctPreceding := by
        refine ⟨?_, ?_⟩ <;> simp [iclHead_witnessCtx1, iclHead_witnessCtx2]
      queryAligned := by
        refine ⟨?_, ?_⟩ <;> simp [iclHead_witnessCtx1, iclHead_witnessCtx2]
      singleLayerBlind := hOutEq
      fiberSplit := hSplit
      refutesSingleLayerCerts := fun cert hClosed =>
        agree_refutes_closed_cert (u₁ := iclHead_witnessCtx1) (u₂ := iclHead_witnessCtx2)
          hOutEq hYes hNo cert hClosed
      refutesSingleLayerDecoders := fiberSplit_refutes_reads_off hSplit
      twoLayerSeparates := ⟨hTwoLayer1, hTwoLayer2⟩ }

end StatisticalLearningBounds.AttentionTrainingAndICL
