import ConstructiveSynthesis.NonStationarySGDTrackingTheory

/-!
# Non-Stationary SGD Overshoot Walls & Track C Witnesses (`ConstructiveSynthesis.NonStationarySGDTrackingWitnesses`)

Split witness/wall leaf for `ConstructiveSynthesis.NonStationarySGDTracking`: Parts 4–5.
-/

namespace ConstructiveSynthesis.SGDTracking

open scoped BigOperators
open Classical

/-! ## Part 4: Sharp Overshoot Instability Wall (`η > 2 / L`) & Drift-Ceiling Escape Wall -/

/-- Exact 1D quadratic gradient `κ • (w - wStar)`. -/
def quad1DGrad (κ : ℝ) (wStar w : Fin 1 → ℝ) : Fin 1 → ℝ :=
  κ • (w - wStar)

/-- Every 1D quadratic with curvature `κ ∈ [μ, L]` satisfies `IsMuLCocoercive μ L`. -/
theorem quad1DGrad_cocoercive {μ κ L : ℝ} (hμκ : μ ≤ κ) (hκL : κ ≤ L) (wStar : Fin 1 → ℝ) :
    IsMuLCocoercive μ L (quad1DGrad κ wStar) wStar := by
  intro w
  have hrew : quad1DGrad κ wStar w - ((L + μ) / 2) • (w - wStar) =
      (κ - (L + μ) / 2) • (w - wStar) := by
    funext i
    simp only [quad1DGrad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrew, eucNorm_smul]
  have habs : |κ - (L + μ) / 2| ≤ (L - μ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_mul_of_nonneg_right habs (eucNorm_nonneg _)

/-- Exact deterministic gradient descent iteration. -/
noncomputable def iterGradStep {d : ℕ} (grad : (Fin d → ℝ) → (Fin d → ℝ)) (η : ℝ)
    (w₀ : Fin d → ℝ) (t : ℕ) : Fin d → ℝ :=
  Nat.rec w₀ (fun _ w => w - η • grad w) t

/-- Exact closed-form error trajectory on the 1D quadratic `quad1DGrad L wStar`. -/
theorem iterGradStep_quad1D_sub (L η : ℝ) (w₀ wStar : Fin 1 → ℝ) :
    ∀ t : ℕ, iterGradStep (quad1DGrad L wStar) η w₀ t - wStar =
      (1 - η * L) ^ t • (w₀ - wStar)
  | 0 => by simp [iterGradStep]
  | t + 1 => by
    have hih := iterGradStep_quad1D_sub L η w₀ wStar t
    funext i
    have hi := congrFun hih i
    simp only [iterGradStep, quad1DGrad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [pow_succ]
    linear_combination (1 - η * L) * hi

/-- Exact Euclidean error identity `‖w_t - wStar‖₂ = |1 - η * L|^t * ‖w₀ - wStar‖₂`. -/
theorem eucNorm_iterGradStep_quad1D (L η : ℝ) (w₀ wStar : Fin 1 → ℝ) (t : ℕ) :
    eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) =
      |1 - η * L| ^ t * eucNorm (w₀ - wStar) := by
  rw [iterGradStep_quad1D_sub, eucNorm_smul, abs_pow]

/-- Elementary Bernoulli lower bound `1 + t * c ≤ (1 + c)^t` for `0 ≤ c`. -/
theorem bernoulli_pow_ge : ∀ (t : ℕ) {c : ℝ}, 0 ≤ c → 1 + (t : ℝ) * c ≤ (1 + c) ^ t
  | 0, _, _ => by simp
  | t + 1, c, hc => by
    have hih := bernoulli_pow_ge t hc
    have hmul : (1 + (t : ℝ) * c) * (1 + c) ≤ (1 + c) ^ t * (1 + c) :=
      mul_le_mul_of_nonneg_right hih (by linarith)
    have hquad : 1 + ((t + 1 : ℕ) : ℝ) * c ≤ (1 + (t : ℝ) * c) * (1 + c) := by
      push_cast
      have htc : 0 ≤ (t : ℝ) * c ^ 2 := mul_nonneg (Nat.cast_nonneg t) (sq_nonneg c)
      nlinarith
    rw [pow_succ]
    linarith

/-- **Sharp Overshoot Instability Wall (`η > 2 / L`):**
    On the 1D `L`-quadratic (which satisfies `IsMuLCocoercive L L`), for EVERY step size
    `η > 2 / L` and EVERY nontrivial start `w₀ ≠ wStar`:
    1. `eucNorm (w_t - wStar) = |1 - η * L|^t * eucNorm (w₀ - wStar)` at every `t`,
    2. the error grows strictly at every step, and
    3. the error exceeds EVERY finite radius `R : ℝ` in finitely many steps. -/
theorem sgd_overshoot_diverges_wall {L η : ℝ} (hL : 0 < L) (hη : 2 / L < η)
    {w₀ wStar : Fin 1 → ℝ} (hne : w₀ ≠ wStar) :
    IsMuLCocoercive L L (quad1DGrad L wStar) wStar ∧
    (∀ t : ℕ, eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) =
      |1 - η * L| ^ t * eucNorm (w₀ - wStar)) ∧
    (∀ t : ℕ, eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) <
      eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ (t + 1) - wStar)) ∧
    (∀ R : ℝ, ∃ t : ℕ, R < eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar)) := by
  have hcoco : IsMuLCocoercive L L (quad1DGrad L wStar) wStar :=
    quad1DGrad_cocoercive le_rfl le_rfl wStar
  have hηL : 2 < η * L := (div_lt_iff₀ hL).mp hη
  have hamp : 1 < |1 - η * L| := by
    rw [abs_of_neg (by linarith)]
    linarith
  have he0 : 0 < eucNorm (w₀ - wStar) :=
    eucNorm_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hstrict : ∀ t : ℕ,
      eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) <
        eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ (t + 1) - wStar) := by
    intro t
    rw [eucNorm_iterGradStep_quad1D, eucNorm_iterGradStep_quad1D, pow_succ]
    have hpow : 0 < |1 - η * L| ^ t := pow_pos (by linarith) t
    have hmul : |1 - η * L| ^ t * 1 < |1 - η * L| ^ t * |1 - η * L| :=
      mul_lt_mul_of_pos_left hamp hpow
    rw [mul_one] at hmul
    exact mul_lt_mul_of_pos_right hmul he0
  have hdiv : ∀ R : ℝ, ∃ t : ℕ,
      R < eucNorm (iterGradStep (quad1DGrad L wStar) η w₀ t - wStar) := by
    intro R
    set c : ℝ := |1 - η * L| - 1
    have hc : 0 < c := by linarith
    obtain ⟨t, ht⟩ := exists_nat_gt (R / (eucNorm (w₀ - wStar) * c))
    refine ⟨t, ?_⟩
    rw [eucNorm_iterGradStep_quad1D]
    have hbern : 1 + (t : ℝ) * c ≤ |1 - η * L| ^ t := by
      have h1 : 1 + c = |1 - η * L| := by ring
      simpa [h1] using bernoulli_pow_ge t hc.le
    have hpos : 0 < eucNorm (w₀ - wStar) * c := mul_pos he0 hc
    have hRlt : R < (t : ℝ) * (eucNorm (w₀ - wStar) * c) := (div_lt_iff₀ hpos).mp ht
    have hbound : (1 + (t : ℝ) * c) * eucNorm (w₀ - wStar) ≤
        |1 - η * L| ^ t * eucNorm (w₀ - wStar) :=
      mul_le_mul_of_nonneg_right hbern he0.le
    nlinarith
  exact ⟨hcoco, eucNorm_iterGradStep_quad1D L η w₀ wStar, hstrict, hdiv⟩

/-- **Exact Sharpness of the One-Step Moving-Target Tracking Bound:**
    For every `μ ≤ L`, `0 ≤ η`, `0 ≤ R`, `0 ≤ b_noise`, `0 ≤ δ_drift`, there exists a
    `IsMuLCocoercive μ L` 1D quadratic gradient family, boundary state `(w₀, wStar₀)` with
    `eucNorm (w₀ - wStar₀) = R`, and admissible disturbance `(noise, drift)` attaining exact
    equality `eucNorm (w₁ - wStar₁) = contractRate μ L η * R + η * b_noise + δ_drift`. -/
theorem moving_target_tracking_bound_sharp {μ L η R b_noise δ_drift : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hR : 0 ≤ R) (hb : 0 ≤ b_noise) (hδ : 0 ≤ δ_drift) :
    ∃ (gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (w₀ wStar₀ noise drift : Fin 1 → ℝ),
      (∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar) ∧
      eucNorm (w₀ - wStar₀) = R ∧
      eucNorm noise = b_noise ∧
      eucNorm drift = δ_drift ∧
      eucNorm (noisyGradStep (gradAt wStar₀) η w₀ noise - (wStar₀ + drift)) =
        contractRate μ L η * R + η * b_noise + δ_drift := by
  let κ : ℝ := if |1 - η * L| ≤ |1 - η * μ| then μ else L
  have hκ_bounds : μ ≤ κ ∧ κ ≤ L := by
    dsimp only [κ]
    split_ifs
    · exact ⟨le_rfl, hμL⟩
    · exact ⟨hμL, le_rfl⟩
  have hκ_rate : |1 - η * κ| = contractRate μ L η := by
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
  let gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := quad1DGrad κ
  let w₀ : Fin 1 → ℝ := fun _ => R
  let wStar₀ : Fin 1 → ℝ := fun _ => 0
  let noise : Fin 1 → ℝ := fun _ => (-sgn) * b_noise
  let drift : Fin 1 → ℝ := fun _ => (-sgn) * δ_drift
  refine ⟨gradAt, w₀, wStar₀, noise, drift,
    fun wStar => quad1DGrad_cocoercive hκ_bounds.1 hκ_bounds.2 wStar, ?_, ?_, ?_, ?_⟩
  · rw [eucNorm_fin1]
    simp [w₀, wStar₀, abs_of_nonneg hR]
  · rw [eucNorm_fin1]
    simp [noise, abs_mul, abs_neg, hsgn_abs, abs_of_nonneg hb]
  · rw [eucNorm_fin1]
    simp [drift, abs_mul, abs_neg, hsgn_abs, abs_of_nonneg hδ]
  · rw [eucNorm_fin1]
    have hval : (noisyGradStep (gradAt wStar₀) η w₀ noise - (wStar₀ + drift)) 0 =
        sgn * (contractRate μ L η * R + η * b_noise + δ_drift) := by
      simp only [noisyGradStep, gradAt, quad1DGrad, w₀, wStar₀, noise, drift,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← hκ_rate]
      linear_combination R * hsgn_mul
    rw [hval, abs_mul, hsgn_abs, one_mul]
    have hnn : 0 ≤ contractRate μ L η * R + η * b_noise + δ_drift :=
      add_nonneg (add_nonneg (mul_nonneg (contractRate_nonneg μ L η) hR) (mul_nonneg hη hb)) hδ
    exact abs_of_nonneg hnn

/-- **Drift-Ceiling Escape Wall:**
    Whenever the tracking-ball inequality fails (`R < contractRate μ L η * R + η * b_noise + δ_drift`),
    there exists a `IsMuLCocoercive μ L` gradient family and a state `s₀` inside `trackingGuard R`
    that escapes `trackingGuard R` in `1` admissible step and therefore fails
    `Becoming.Viability.Kernel`. -/
theorem drift_exceeds_tracking_ball_wall {μ L η R b_noise δ_drift : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hR : 0 ≤ R) (hb : 0 ≤ b_noise) (hδ : 0 ≤ δ_drift)
    (hexceed : R < contractRate μ L η * R + η * b_noise + δ_drift) :
    ∃ (gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      (∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar) ∧
      trackingGuard R s₀ ∧
      ¬ Becoming.Viability.Kernel
          (movingTargetProcess gradAt η b_noise δ_drift) (trackingGuard R) s₀ := by
  obtain ⟨gradAt, w₀, wStar₀, noise, drift, hcoco, hw0, hnoise, hdrift, heq⟩ :=
    moving_target_tracking_bound_sharp hμL hη hR hb hδ
  refine ⟨gradAt, (w₀, wStar₀), hcoco, ?_, ?_⟩
  · unfold trackingGuard
    exact le_of_eq hw0
  · intro hkern
    have hadm : admissibleDisturbance b_noise δ_drift (noise, drift) :=
      ⟨le_of_eq hnoise, le_of_eq hdrift⟩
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

/-- Specialized pure-drift escape wall (`b_noise = 0`): whenever `R < contractRate μ L η * R + δ_drift`,
    an adverse-drift witness escapes `{eucNorm ≤ R}` in `1` step with exact error
    `contractRate μ L η * R + δ_drift > R`. -/
theorem pure_drift_exceeds_tracking_ball_wall {μ L η R δ_drift : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η) (hR : 0 ≤ R) (hδ : 0 ≤ δ_drift)
    (hexceed : R < contractRate μ L η * R + δ_drift) :
    ∃ (gradAt : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ))
      (s₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ)),
      (∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar) ∧
      trackingGuard R s₀ ∧
      ¬ Becoming.Viability.Kernel
          (movingTargetProcess gradAt η 0 δ_drift) (trackingGuard R) s₀ := by
  have hex : R < contractRate μ L η * R + η * 0 + δ_drift := by linarith
  exact drift_exceeds_tracking_ball_wall hμL hη hR le_rfl hδ hex

/-! ## Part 5: Track C Theorem C1 — Realizable Linear-Head OOD Subspace Freedom, Contrastive Learning & Tracking Sign Retention -/

/-- Orthogonality of a Euclidean vector `v` to every vector in a feature family `S`. -/
def IsOrthogonalTo {d : ℕ} (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) : Prop :=
  ∀ u ∈ S, eucDot v u = 0

/-- Orthogonality to every generator in `S` forces zero inner product with every finite linear
    combination `∑ i ∈ idx, c i • u i` of elements of `S`. -/
theorem eucDot_finset_sum_zero {d : ℕ} {ι : Type*} (idx : Finset ι)
    (S : Set (Fin d → ℝ)) (u : ι → Fin d → ℝ) (c : ι → ℝ)
    (hu : ∀ i ∈ idx, u i ∈ S) {v : Fin d → ℝ} (hv : IsOrthogonalTo S v) :
    eucDot v (∑ i ∈ idx, c i • u i) = 0 := by
  unfold eucDot
  calc ∑ j : Fin d, v j * (∑ i ∈ idx, c i • u i) j
      = ∑ j : Fin d, ∑ i ∈ idx, c i * (v j * u i j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
    _ = ∑ i ∈ idx, ∑ j : Fin d, c i * (v j * u i j) := Finset.sum_comm
    _ = ∑ i ∈ idx, c i * eucDot v (u i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold eucDot
        exact (Finset.mul_sum _ _ _).symm
    _ = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [hv (u i) (hu i hi), mul_zero]

/-- **OOD Subspace Freedom Upper Bound (Track C1a):**
    For any test feature decomposed as `h = h_par + h_perp` where `h_par` lies in the span of
    training features `S` (so every `Δw ⊥ S` satisfies `eucDot Δw h_par = 0`), every norm-bounded
    orthogonal perturbation `‖Δw‖₂ ≤ B` changes the linear head score by at most `B * ‖h_perp‖₂`. -/
theorem linearHead_ood_freedom_upper {d : ℕ} (S : Set (Fin d → ℝ))
    (h h_par h_perp : Fin d → ℝ) (hDecomp : h = h_par + h_perp)
    (hSpan : ∀ Δw, IsOrthogonalTo S Δw → eucDot Δw h_par = 0)
    {B : ℝ} (Δw : Fin d → ℝ) (hNorm : eucNorm Δw ≤ B) (hOrth : IsOrthogonalTo S Δw) :
    |eucDot Δw h| ≤ B * eucNorm h_perp := by
  rw [hDecomp, eucDot_add_right, hSpan Δw hOrth, zero_add]
  exact le_trans (abs_eucDot_le_mul_eucNorm Δw h_perp)
    (mul_le_mul_of_nonneg_right hNorm (eucNorm_nonneg h_perp))

/-- **Exact Sharp Attainment of OOD Subspace Freedom (Track C1b):**
    When `h_perp` is orthogonal to `S` and `0 ≤ B`, there exists a norm-bounded orthogonal
    perturbation `Δw` (`‖Δw‖₂ ≤ B`, `Δw ⊥ S`, leaving every training feature in `S` unchanged)
    attaining exact extremal shift `eucDot Δw h = B * eucNorm h_perp`, while `-Δw` attains
    `-B * eucNorm h_perp`. -/
theorem linearHead_ood_freedom_attained {d : ℕ} (S : Set (Fin d → ℝ))
    (h h_par h_perp : Fin d → ℝ) (hDecomp : h = h_par + h_perp)
    (hSpan : ∀ Δw, IsOrthogonalTo S Δw → eucDot Δw h_par = 0)
    (hPerpOrth : IsOrthogonalTo S h_perp) {B : ℝ} (hB : 0 ≤ B) :
    ∃ Δw : Fin d → ℝ,
      eucNorm Δw ≤ B ∧
      IsOrthogonalTo S Δw ∧
      eucDot Δw h = B * eucNorm h_perp ∧
      eucDot (-Δw) h = -(B * eucNorm h_perp) := by
  by_cases h0 : h_perp = 0
  · refine ⟨0, by rw [eucNorm_zero]; exact hB, fun u _ => eucDot_zero_left u, ?_, ?_⟩
    · rw [h0, eucNorm_zero, mul_zero, eucDot_zero_left]
    · rw [eucDot_neg_left, h0, eucNorm_zero, mul_zero, eucDot_zero_left]
  · have hrpos : 0 < eucNorm h_perp := eucNorm_pos_of_ne_zero h0
    let Δw : Fin d → ℝ := (B / eucNorm h_perp) • h_perp
    have hcoeff_nn : 0 ≤ B / eucNorm h_perp := div_nonneg hB hrpos.le
    have hNormEq : eucNorm Δw = B := by
      dsimp only [Δw]
      rw [eucNorm_smul, abs_of_nonneg hcoeff_nn]
      exact div_mul_cancel₀ B hrpos.ne'
    have hOrth : IsOrthogonalTo S Δw := by
      intro u hu
      dsimp only [Δw]
      rw [eucDot_smul_left, hPerpOrth u hu, mul_zero]
    have hDot : eucDot Δw h = B * eucNorm h_perp := by
      rw [hDecomp, eucDot_add_right, hSpan Δw hOrth, zero_add]
      dsimp only [Δw]
      rw [eucDot_smul_left]
      change (B / eucNorm h_perp) * eucSqNorm h_perp = B * eucNorm h_perp
      rw [← eucNorm_sq h_perp]
      field_simp [hrpos.ne']
    refine ⟨Δw, le_of_eq hNormEq, hOrth, hDot, ?_⟩
    rw [eucDot_neg_left, hDot]

/-- **Exact Linear-Head OOD Pinning Criterion (Track C1c):**
    For any positive perturbation budget `0 < B`, the OOD score at `h = h_par + h_perp` is pinned
    by training agreement on `S` if and only if the orthogonal residual vanishes (`h_perp = 0`). -/
theorem linearHead_pinned_iff_zero_residual {d : ℕ} (S : Set (Fin d → ℝ))
    (h h_par h_perp : Fin d → ℝ) (hDecomp : h = h_par + h_perp)
    (hSpan : ∀ Δw, IsOrthogonalTo S Δw → eucDot Δw h_par = 0)
    (hPerpOrth : IsOrthogonalTo S h_perp) {B : ℝ} (hB : 0 < B) :
    (∀ Δw : Fin d → ℝ, eucNorm Δw ≤ B → IsOrthogonalTo S Δw → eucDot Δw h = 0) ↔
      h_perp = 0 := by
  constructor
  · intro hPin
    obtain ⟨Δw, hNorm, hOrth, hDot, _⟩ :=
      linearHead_ood_freedom_attained S h h_par h_perp hDecomp hSpan hPerpOrth hB.le
    have hZero : B * eucNorm h_perp = 0 := by
      rw [← hDot]
      exact hPin Δw hNorm hOrth
    have hr0 : eucNorm h_perp = 0 := (mul_eq_zero.mp hZero).resolve_left hB.ne'
    exact (eucNorm_eq_zero_iff h_perp).mp hr0
  · intro h0 Δw _ hOrth
    rw [hDecomp, h0, add_zero]
    exact hSpan Δw hOrth

/-- **1-Step Contrastive Gradient Learning & Orthogonal Control (Track C1d):**
    Updating a linear head `w' := w + η • (x_pos - x_neg)` increases the paired separation margin
    by exactly `η * ‖x_pos - x_neg‖₂²` (strictly positive whenever `η > 0` and `x_pos ≠ x_neg`)
    while leaving every orthogonal pair `u_pos - u_neg` unchanged. -/
theorem contrastive_step_margin_gain {d : ℕ} (w x_pos x_neg u_pos u_neg : Fin d → ℝ) (η : ℝ)
    (hOrth : eucDot (x_pos - x_neg) (u_pos - u_neg) = 0) :
    let w' : Fin d → ℝ := w + η • (x_pos - x_neg)
    (eucDot w' (x_pos - x_neg) - eucDot w (x_pos - x_neg) = η * eucSqNorm (x_pos - x_neg)) ∧
    (0 < η → x_pos ≠ x_neg → eucDot w (x_pos - x_neg) < eucDot w' (x_pos - x_neg)) ∧
    (eucDot w' (u_pos - u_neg) = eucDot w (u_pos - u_neg)) := by
  dsimp only
  have hGain : eucDot (w + η • (x_pos - x_neg)) (x_pos - x_neg) - eucDot w (x_pos - x_neg) =
      η * eucSqNorm (x_pos - x_neg) := by
    rw [eucDot_add_left, eucDot_smul_left]
    unfold eucSqNorm
    ring
  have hZero : eucDot (w + η • (x_pos - x_neg)) (u_pos - u_neg) = eucDot w (u_pos - u_neg) := by
    rw [eucDot_add_left, eucDot_smul_left, hOrth, mul_zero, add_zero]
  refine ⟨hGain, ?_, hZero⟩
  intro hη hne
  have hsqPos : 0 < eucSqNorm (x_pos - x_neg) := by
    have hnorm := eucNorm_pos_of_ne_zero (sub_ne_zero.mpr hne)
    rw [← eucNorm_sq (x_pos - x_neg)]
    exact sq_pos_of_pos hnorm
  have hprod : 0 < η * eucSqNorm (x_pos - x_neg) := mul_pos hη hsqPos
  linarith

/-- **Moving-Target SGD Tracking Certifies Eternal Score Sign Retention (Track C1e / Rule-9 Join):**
    Whenever `moving_target_sgd_certifies_kernel` holds at tracking radius `R`, and the moving
    reference head `wStar_t` maintains strict separation margin `eucNorm x * R < eucDot wStar_t x`
    along the trajectory, the online tracked head `w_t` strictly preserves positive score
    `0 < eucDot w_t x` at every time `t : ℕ` under every admissible disturbance sequence. -/
theorem moving_target_sgd_preserves_score_sign {d : ℕ}
    {μ L η b_noise δ_drift R : ℝ}
    (hμL : μ ≤ L) (hη : 0 ≤ η)
    (gradAt : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hcoco : ∀ wStar, IsMuLCocoercive μ L (gradAt wStar) wStar)
    (hball : contractRate μ L η * R + (η * b_noise + δ_drift) ≤ R)
    (s₀ : (Fin d → ℝ) × (Fin d → ℝ)) (hs₀ : trackingGuard R s₀)
    (dist : ℕ → (Fin d → ℝ) × (Fin d → ℝ))
    (hadm : ∀ t, admissibleDisturbance b_noise δ_drift (dist t))
    (x : Fin d → ℝ)
    (hMargin : ∀ t : ℕ,
      eucNorm x * R <
        eucDot (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).2 x) :
    ∀ t : ℕ,
      0 < eucDot (Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t).1 x := by
  have hTrack :=
    (moving_target_sgd_certifies_kernel hμL hη gradAt hcoco hball).2.2 s₀ hs₀ dist hadm
  intro t
  set st := Becoming.Viability.history (movingTargetLaw gradAt η) s₀ dist t
  have hErr : eucNorm (st.1 - st.2) ≤ R := hTrack t
  have hDiff : eucDot st.1 x - eucDot st.2 x = eucDot (st.1 - st.2) x :=
    (eucDot_sub_left st.1 st.2 x).symm
  have hCS : |eucDot (st.1 - st.2) x| ≤ eucNorm (st.1 - st.2) * eucNorm x :=
    abs_eucDot_le_mul_eucNorm (st.1 - st.2) x
  have hBound : eucNorm (st.1 - st.2) * eucNorm x ≤ R * eucNorm x :=
    mul_le_mul_of_nonneg_right hErr (eucNorm_nonneg x)
  have hLower : -(R * eucNorm x) ≤ eucDot (st.1 - st.2) x := by
    have hneg := (abs_le.mp hCS).1
    linarith
  have hMarg := hMargin t
  linarith

end ConstructiveSynthesis.SGDTracking
