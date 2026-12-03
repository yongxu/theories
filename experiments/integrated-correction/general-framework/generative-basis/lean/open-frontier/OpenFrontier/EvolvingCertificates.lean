import OperationalSpace.WillemsDissipative
import OpenConcern.NetworkHandoffs
import OpenConcern.MeasuredHandoffs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Evolving Viability Certificates: Small-Gain Bridge & Composite Drift Headroom (`L2`, Mathlib)

Joins `OperationalSpace.Willems` (`smallGainWeight₂`, `smallGainStorage`, `crossFeedbackProcess`,
`gainComp`, `gainLoopRun`, `quadratic_small_gain_supply_eq`, `quadratic_small_gain_step_le`,
`quadratic_small_gain_certifies_kernel`, `small_gain_gt_one_escapes_parametric`),
`OpenConcern.NetworkHandoffs` (`asynchronous_small_gain_escape`, `asynchronous_boundary_step`,
`quadratic_handoff_certifies_kernel`), and
`OpenConcern.MeasuredHandoffs` (`MeasuredReserveHandoff`, `MeasuredReserveHandoff.floor_and_balance`,
`reserveErrorBound`, `measured_error_tube`, `measured_error_tube_attained`,
`measured_handoff_product_floor`) to establish three quantitative results:

1. **`naive_async_cyclic_small_gain_breach`:** general real-valued theorem proving that even when
   `k1 * k2 < 1` and `k1' * k2' < 1`, if switching component 1 first (`1 ≤ k1' * k2`) or
   component 2 first (`1 ≤ k1 * k2'`) reaches or crosses unity, strict cyclic small-gain `< 1`
   and strict quadratic dissipation break, a concrete 1-step transition strictly increases the
   pre-upgrade Lyapunov storage `smallGainStorage _ _ k1 k2`, and whenever the breach is strict
   (`1 < k1' * k2` or `1 < k1 * k2'`) the switched loop escapes every positive-weighted storage
   sublevel `R` and refutes `Becoming.Viability.Kernel` (with a concrete `NetworkHandoffs`
   companion witness).
2. **`hysteretic_small_gain_upgrade_theorem`:** proves that routing through the componentwise
   clamped bridge `(min k1 k1', min k2 k2')` keeps the gain product `< 1` at every point of
   every interleaving `(k1, k2) → (min, k2) / (k1, min) → (min, min) → (k1', min) / (min, k2') → (k1', k2')`,
   gives common quadratic Lyapunov certificates `smallGainStorage _ _ k1 k2` (Phase 1) and
   `smallGainStorage _ _ k1' k2'` (Phase 2), and yields a single monotonically non-increasing
   two-stage quadratic Lyapunov certificate and `Becoming.Viability.Kernel` across the full
   asynchronous two-phase bridge process.
3. **`simultaneous_drift_headroom_margin`:** closed-form real headroom `iff` theorem via
   `OpenConcern.MeasuredHandoffs` when gain shift, objective drift, and meter error `ε ≥ 0`
   act simultaneously (both single-step multiplicative margin and multi-step `reserveErrorBound`
   geometric envelope).

Uses only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) via Mathlib,
with zero project-L3 imports and zero `EvolvingCertificatesCore` import.
-/

namespace OpenFrontier.EvolvingCertificates

open Becoming Generative OperationalSpace.Willems
open OpenConcern.NetworkHandoffs OpenConcern.MeasuredHandoffs

/-! ## 1. Naive Asynchronous Cyclic Small-Gain Breach (`naive_async_cyclic_small_gain_breach`) -/

/-- When `γ₁ * γ₂ ≥ 1` (`0 ≤ γ₁, 0 ≤ γ₂`), the weighted cross-feedback supply sum is
non-negative at `(1, 1) ≠ (0, 0)`, refuting strict small-gain dissipation. -/
theorem small_gain_supply_nonneg_of_one_le {γ₁ γ₂ : ℝ} (hGe : 1 ≤ γ₁ * γ₂) :
    0 ≤ 1 * (γ₁ ^ 2 * (1 : ℝ) ^ 2 - (1 : ℝ) ^ 2) +
      smallGainWeight₂ γ₁ γ₂ * (γ₂ ^ 2 * (1 : ℝ) ^ 2 - (1 : ℝ) ^ 2) := by
  rw [quadratic_small_gain_supply_eq]
  have hSq : 1 ≤ (γ₁ * γ₂) ^ 2 := by nlinarith
  have hDen : 0 < 1 + γ₂ ^ 2 := by positivity
  have hCoeff : 0 ≤ ((γ₁ * γ₂) ^ 2 - 1) / (1 + γ₂ ^ 2) :=
    div_nonneg (sub_nonneg.mpr hSq) (le_of_lt hDen)
  have hEq : -((1 - (γ₁ * γ₂) ^ 2) / (1 + γ₂ ^ 2)) * ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) =
      (((γ₁ * γ₂) ^ 2 - 1) / (1 + γ₂ ^ 2)) * 2 := by ring
  rw [hEq]
  positivity

/-- One-step breach of pre-upgrade Lyapunov storage when component 1 switches first with
`k1 * k2 < 1 ≤ k1' * k2`: `(0, 1) ↦ (k1', 0)` strictly increases `smallGainStorage _ _ k1 k2`. -/
theorem step_one_first_increases_pre_storage {k1 k2 k1' : ℝ}
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk1' : 0 ≤ k1')
    (hPre : k1 * k2 < 1) (hBreach : 1 ≤ k1' * k2) :
    (crossFeedbackProcess (gainComp k1') (gainComp k2)).step (0, 1) (1, 0) (k1', 0) ∧
    smallGainStorage (gainComp k1) (gainComp k2) k1 k2 (0, 1) <
      smallGainStorage (gainComp k1) (gainComp k2) k1 k2 (k1', 0) := by
  have hk2Pos : 0 < k2 := by
    by_contra hk2z
    have hk20 : k2 = 0 := le_antisymm (not_lt.mp hk2z) hk2
    rw [hk20, mul_zero] at hBreach
    linarith
  have hk1Lt : k1 < k1' := by
    nlinarith [show k1 * k2 < k1' * k2 from lt_of_lt_of_le hPre hBreach]
  have hk1Sq : k1 ^ 2 < k1' ^ 2 := by nlinarith
  have hProdSq : 1 ≤ (k1' * k2) ^ 2 := by nlinarith [mul_nonneg hk1' hk2]
  have hDen : 0 < 1 + k2 ^ 2 := by positivity
  have hMul : 1 + k1 ^ 2 < k1' ^ 2 * (1 + k2 ^ 2) := by
    calc 1 + k1 ^ 2 < 1 + k1' ^ 2 := by linarith
      _ ≤ (k1' * k2) ^ 2 + k1' ^ 2 := by linarith
      _ = k1' ^ 2 * (1 + k2 ^ 2) := by ring
  have hW : smallGainWeight₂ k1 k2 < k1' ^ 2 := by
    unfold smallGainWeight₂
    exact (div_lt_iff₀ hDen).mpr hMul
  refine ⟨⟨⟨rfl, rfl⟩, by simp [gainComp, RelDissipative.ofDet], by simp [gainComp, RelDissipative.ofDet]⟩, ?_⟩
  simpa [smallGainStorage, gainComp, RelDissipative.ofDet] using hW

/-- One-step breach of pre-upgrade Lyapunov storage when component 2 switches first with
`k1 * k2 < 1 ≤ k1 * k2'`: `(1, 0) ↦ (0, k2')` strictly increases `smallGainStorage _ _ k1 k2`. -/
theorem step_two_first_increases_pre_storage {k1 k2 k2' : ℝ}
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk2' : 0 ≤ k2')
    (hPre : k1 * k2 < 1) (hBreach : 1 ≤ k1 * k2') :
    (crossFeedbackProcess (gainComp k1) (gainComp k2')).step (1, 0) (0, 1) (0, k2') ∧
    smallGainStorage (gainComp k1) (gainComp k2) k1 k2 (1, 0) <
      smallGainStorage (gainComp k1) (gainComp k2) k1 k2 (0, k2') := by
  have hk1Pos : 0 < k1 := by
    by_contra hk1z
    have hk10 : k1 = 0 := le_antisymm (not_lt.mp hk1z) hk1
    rw [hk10, zero_mul] at hBreach
    linarith
  have hk2Lt : k2 < k2' := by
    nlinarith [show k1 * k2 < k1 * k2' from lt_of_lt_of_le hPre hBreach]
  have hk2Sq : k2 ^ 2 < k2' ^ 2 := by nlinarith
  have hProdSq : 1 ≤ (k1 * k2') ^ 2 := by nlinarith [mul_nonneg hk1 hk2']
  have hDen : 0 < 1 + k2 ^ 2 := by positivity
  have hMul : 1 + k2 ^ 2 < (1 + k1 ^ 2) * k2' ^ 2 := by
    calc 1 + k2 ^ 2 < 1 + k2' ^ 2 := by linarith
      _ ≤ (k1 * k2') ^ 2 + k2' ^ 2 := by linarith
      _ = (1 + k1 ^ 2) * k2' ^ 2 := by ring
  have hW : (1 : ℝ) < smallGainWeight₂ k1 k2 * k2' ^ 2 := by
    unfold smallGainWeight₂
    rw [div_mul_eq_mul_div]
    exact (lt_div_iff₀ hDen).mpr (by linarith)
  refine ⟨⟨⟨rfl, rfl⟩, by simp [gainComp, RelDissipative.ofDet], by simp [gainComp, RelDissipative.ofDet]⟩, ?_⟩
  simpa [smallGainStorage, gainComp, RelDissipative.ofDet] using hW

/-- **Naive Asynchronous Cyclic Small-Gain Breach (`naive_async_cyclic_small_gain_breach`):**
Even when both pre-upgrade `(k1, k2)` and post-upgrade `(k1', k2')` satisfy strict small-gain
(`k1 * k2 < 1` and `k1' * k2' < 1`):
1. If switching component 1 first hits `1 ≤ k1' * k2` OR switching component 2 first hits
   `1 ≤ k1 * k2'`, strict small-gain `< 1` and strict quadratic dissipation fail at the
   intermediate loop, and one allowed `crossFeedbackProcess` step strictly increases the
   pre-upgrade quadratic storage `smallGainStorage _ _ k1 k2`;
2. Whenever the intermediate breach is strict (`1 < k1' * k2` or `1 < k1 * k2'`), every nonzero
   initial state `x₀ ≠ (0, 0)` escapes every positive-weighted quadratic storage sublevel `R`
   along `gainLoopRun` and leaves `Becoming.Viability.Kernel` (via
   `OperationalSpace.Willems.small_gain_gt_one_escapes_parametric`). -/
theorem naive_async_cyclic_small_gain_breach
    {k1 k2 k1' k2' : ℝ}
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk1' : 0 ≤ k1') (hk2' : 0 ≤ k2')
    (hPre : k1 * k2 < 1) (_hPost : k1' * k2' < 1) :
    ((1 ≤ k1' * k2 ∨ 1 ≤ k1 * k2') →
      ((¬ (k1' * k2 < 1) ∧
        0 ≤ 1 * (k1' ^ 2 * (1 : ℝ) ^ 2 - (1 : ℝ) ^ 2) +
          smallGainWeight₂ k1' k2 * (k2 ^ 2 * (1 : ℝ) ^ 2 - (1 : ℝ) ^ 2) ∧
        (crossFeedbackProcess (gainComp k1') (gainComp k2)).step (0, 1) (1, 0) (k1', 0) ∧
        smallGainStorage (gainComp k1) (gainComp k2) k1 k2 (0, 1) <
          smallGainStorage (gainComp k1) (gainComp k2) k1 k2 (k1', 0)) ∨
       (¬ (k1 * k2' < 1) ∧
        0 ≤ 1 * (k1 ^ 2 * (1 : ℝ) ^ 2 - (1 : ℝ) ^ 2) +
          smallGainWeight₂ k1 k2' * (k2' ^ 2 * (1 : ℝ) ^ 2 - (1 : ℝ) ^ 2) ∧
        (crossFeedbackProcess (gainComp k1) (gainComp k2')).step (1, 0) (0, 1) (0, k2') ∧
        smallGainStorage (gainComp k1) (gainComp k2) k1 k2 (1, 0) <
          smallGainStorage (gainComp k1) (gainComp k2) k1 k2 (0, k2')))) ∧
    (∀ {x₀ : ℝ × ℝ}, x₀ ≠ (0, 0) → ∀ {w₁ w₂ : ℝ}, 0 < w₁ → 0 < w₂ → ∀ (R : ℝ),
      ((1 < k1' * k2 →
        (∃ k : Nat,
          Reach (crossFeedbackProcess (gainComp k1') (gainComp k2)) x₀
            ((gainLoopRun k1' k2 x₀).state (2 * k)) ∧
          R < w₁ * (gainComp k1').storage ((gainLoopRun k1' k2 x₀).state (2 * k)).1 +
              w₂ * (gainComp k2).storage ((gainLoopRun k1' k2 x₀).state (2 * k)).2) ∧
        ¬ Viability.Kernel (crossFeedbackProcess (gainComp k1') (gainComp k2))
            (fun x => w₁ * (gainComp k1').storage x.1 + w₂ * (gainComp k2).storage x.2 ≤ R) x₀) ∧
       (1 < k1 * k2' →
        (∃ k : Nat,
          Reach (crossFeedbackProcess (gainComp k1) (gainComp k2')) x₀
            ((gainLoopRun k1 k2' x₀).state (2 * k)) ∧
          R < w₁ * (gainComp k1).storage ((gainLoopRun k1 k2' x₀).state (2 * k)).1 +
              w₂ * (gainComp k2').storage ((gainLoopRun k1 k2' x₀).state (2 * k)).2) ∧
        ¬ Viability.Kernel (crossFeedbackProcess (gainComp k1) (gainComp k2'))
            (fun x => w₁ * (gainComp k1).storage x.1 + w₂ * (gainComp k2').storage x.2 ≤ R) x₀))) := by
  refine ⟨fun hDisj => ?_, fun {x₀} hx₀ {w₁ w₂} hw₁ hw₂ R => ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
  · rcases hDisj with h1 | h2
    · left
      have hStep := step_one_first_increases_pre_storage hk1 hk2 hk1' hPre h1
      exact ⟨not_lt.mpr h1, small_gain_supply_nonneg_of_one_le h1, hStep.1, hStep.2⟩
    · right
      have hStep := step_two_first_increases_pre_storage hk1 hk2 hk2' hPre h2
      exact ⟨not_lt.mpr h2, small_gain_supply_nonneg_of_one_le h2, hStep.1, hStep.2⟩
  · have hk1'_pos : 0 < k1' := by
      by_contra hle
      have hz : k1' = 0 := le_antisymm (not_lt.mp hle) hk1'
      rw [hz, zero_mul] at h1
      linarith
    have hk2_pos : 0 < k2 := by
      by_contra hle
      have hz : k2 = 0 := le_antisymm (not_lt.mp hle) hk2
      rw [hz, mul_zero] at h1
      linarith
    exact small_gain_gt_one_escapes_parametric hk1'_pos hk2_pos h1 hx₀ hw₁ hw₂ R
  · have hk1_pos : 0 < k1 := by
      by_contra hle
      have hz : k1 = 0 := le_antisymm (not_lt.mp hle) hk1
      rw [hz, zero_mul] at h2
      linarith
    have hk2'_pos : 0 < k2' := by
      by_contra hle
      have hz : k2' = 0 := le_antisymm (not_lt.mp hle) hk2'
      rw [hz, mul_zero] at h2
      linarith
    exact small_gain_gt_one_escapes_parametric hk1_pos hk2'_pos h2 hx₀ hw₁ hw₂ R

/-- Concrete companion witness joining `OpenConcern.NetworkHandoffs.asynchronous_small_gain_escape`
and `asynchronous_boundary_step` with `naive_async_cyclic_small_gain_breach` on `(1/2, 3/2) → (3/2, 1/2)`. -/
theorem naive_async_cyclic_small_gain_breach_witness
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) (R : ℝ) :
    ((1 / 2 : ℝ) * (3 / 2 : ℝ) < 1 ∧ (3 / 2 : ℝ) * (1 / 2 : ℝ) < 1) ∧
    (∃ z : ℝ × ℝ,
      Reach (crossFeedbackProcess (gainComp (3 / 2)) (gainComp (3 / 2))) x₀ z ∧
      R < smallGainStorage (gainComp (3 / 2)) (gainComp (3 / 2)) (3 / 2) (3 / 2) z) ∧
    (smallGainStorage (gainComp (1 / 2)) (gainComp 2) (1 / 2) 2 (0, 2) = 1 ∧
     (crossFeedbackProcess (gainComp 2) (gainComp 2)).step (0, 2) (2, 0) (4, 0) ∧
     smallGainStorage (gainComp (1 / 2)) (gainComp 2) (1 / 2) 2 (4, 0) = 16) := by
  have hBreach := (naive_async_cyclic_small_gain_breach (k1 := 1 / 2) (k2 := 3 / 2)
    (k1' := 3 / 2) (k2' := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2 hx₀ zero_lt_one (smallGainWeight₂_pos (3 / 2) (3 / 2)) R
  obtain ⟨⟨k, hReach, hGt⟩, _⟩ := hBreach.1 (by norm_num)
  have hBnd := asynchronous_boundary_step
  exact ⟨⟨by norm_num, by norm_num⟩,
    ⟨_, hReach, by simpa [smallGainStorage] using hGt⟩,
    ⟨hBnd.1, hBnd.2.2.2.1, hBnd.2.2.2.2⟩⟩

/-! ## 2. Hysteretic Clamped Bridge Small-Gain Theorem (`hysteretic_small_gain_upgrade_theorem`) -/

/-- Phase-1 asynchronous small-gain process over `(k1, k2) → (m1, k2) / (k1, m2) → (m1, m2)`. -/
def bridgedPhase1Process (k1 k2 m1 m2 : ℝ) :
    Process ((Bool × Bool) × (ℝ × ℝ)) (Option Bool × (ℝ × ℝ)) where
  step st act st' := match act.1 with
    | none =>
      let a := if st.1.1 then m1 else k1
      let b := if st.1.2 then m2 else k2
      (crossFeedbackProcess (gainComp a) (gainComp b)).step st.2 act.2 st'.2 ∧
      st'.1 = st.1
    | some false =>
      st.1.1 = false ∧ st' = ((true, st.1.2), st.2)
    | some true =>
      st.1.2 = false ∧ st' = ((st.1.1, true), st.2)

/-- Phase-2 asynchronous small-gain process over `(m1, m2) → (k1', m2) / (m1, k2') → (k1', k2')`. -/
def bridgedPhase2Process (m1 m2 k1' k2' : ℝ) :
    Process ((Bool × Bool) × (ℝ × ℝ)) (Option Bool × (ℝ × ℝ)) where
  step st act st' := match act.1 with
    | none =>
      let a := if st.1.1 then k1' else m1
      let b := if st.1.2 then k2' else m2
      (crossFeedbackProcess (gainComp a) (gainComp b)).step st.2 act.2 st'.2 ∧
      st'.1 = st.1
    | some false =>
      st.1.1 = false ∧ st' = ((true, st.1.2), st.2)
    | some true =>
      st.1.2 = false ∧ st' = ((st.1.1, true), st.2)

/-- Full 2-phase hysteretic small-gain upgrade process:
- Phase `false` (Clamp): runs operational steps or clamps component 1 (`k1 → min k1 k1'`) and
  component 2 (`k2 → min k2 k2'`) in any interleaving;
- Handoff `none → Phase true` at `(true, true)` (`(min k1 k1', min k2 k2')`): switches into Phase 2;
- Phase `true` (Expand): runs operational steps or expands component 1 (`min → k1'`) and
  component 2 (`min → k2'`) in any interleaving. -/
inductive TwoPhaseGainAct where
  | ops (u : ℝ × ℝ)
  | clamp (idx : Bool)
  | enterExpand
  | expand (idx : Bool)

def twoPhaseSmallGainProcess (k1 k2 k1' k2' : ℝ) :
    Process (Bool × (Bool × Bool) × (ℝ × ℝ)) TwoPhaseGainAct where
  step st act st' :=
    let m1 := min k1 k1'
    let m2 := min k2 k2'
    match st.1, act with
    | false, .ops u =>
      let a := if st.2.1.1 then m1 else k1
      let b := if st.2.1.2 then m2 else k2
      (crossFeedbackProcess (gainComp a) (gainComp b)).step st.2.2 u st'.2.2 ∧
      st'.1 = false ∧ st'.2.1 = st.2.1
    | false, .clamp false =>
      st.2.1.1 = false ∧ st' = (false, (true, st.2.1.2), st.2.2)
    | false, .clamp true =>
      st.2.1.2 = false ∧ st' = (false, (st.2.1.1, true), st.2.2)
    | false, .enterExpand =>
      st.2.1 = (true, true) ∧ st' = (true, (false, false), st.2.2)
    | true, .ops u =>
      let a := if st.2.1.1 then k1' else m1
      let b := if st.2.1.2 then k2' else m2
      (crossFeedbackProcess (gainComp a) (gainComp b)).step st.2.2 u st'.2.2 ∧
      st'.1 = true ∧ st'.2.1 = st.2.1
    | true, .expand false =>
      st.2.1.1 = false ∧ st' = (true, (true, st.2.1.2), st.2.2)
    | true, .expand true =>
      st.2.1.2 = false ∧ st' = (true, (st.2.1.1, true), st.2.2)
    | _, _ => False

/-- Rescaled common bridge Lyapunov storage across both Phase 1 (`k1, k2`) and Phase 2 (`k1', k2'`). -/
noncomputable def bridgeLyapunov (k1 k2 k1' k2' : ℝ)
    (st : Bool × (Bool × Bool) × (ℝ × ℝ)) : ℝ :=
  let α := max 1 (smallGainWeight₂ k1' k2' / smallGainWeight₂ k1 k2)
  if st.1 then smallGainStorage (gainComp k1') (gainComp k2') k1' k2' st.2.2 / α
  else smallGainStorage (gainComp k1) (gainComp k2) k1 k2 st.2.2

theorem bridgeLyapunov_scale_pos (k1 k2 k1' k2' : ℝ) :
    0 < max (1 : ℝ) (smallGainWeight₂ k1' k2' / smallGainWeight₂ k1 k2) := by
  positivity

/-- Monotonicity of `smallGainStorage` under gain tightening `0 ≤ a ≤ γ₁` and `0 ≤ b ≤ γ₂`. -/
theorem crossFeedback_monotone_storage_le {γ₁ γ₂ a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ γ₁) (hb : b ≤ γ₂)
    (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂) (hProd : γ₁ * γ₂ ≤ 1)
    {x x' : ℝ × ℝ} {u : ℝ × ℝ}
    (hstep : (crossFeedbackProcess (gainComp a) (gainComp b)).step x u x') :
    smallGainStorage (gainComp γ₁) (gainComp γ₂) γ₁ γ₂ x' ≤
      smallGainStorage (gainComp γ₁) (gainComp γ₂) γ₁ γ₂ x := by
  have hstep' : (crossFeedbackProcess (gainComp a) (gainComp b)).step x u x' := hstep
  have hAllow : u.1 = x.2 ∧ u.2 = x.1 := hstep'.1
  have hx1' : x'.1 = a * u.1 := hstep'.2.1
  have hx2' : x'.2 = b * u.2 := hstep'.2.2
  have haSq : a ^ 2 ≤ γ₁ ^ 2 := by nlinarith
  have hbSq : b ^ 2 ≤ γ₂ ^ 2 := by nlinarith
  have h1 : (gainComp γ₁).storage x'.1 - (gainComp γ₁).storage x.1 ≤
      γ₁ ^ 2 * x.2 ^ 2 - x.1 ^ 2 := by
    change x'.1 ^ 2 - x.1 ^ 2 ≤ γ₁ ^ 2 * x.2 ^ 2 - x.1 ^ 2
    rw [hx1', hAllow.1]
    nlinarith [sq_nonneg x.2]
  have h2 : (gainComp γ₂).storage x'.2 - (gainComp γ₂).storage x.2 ≤
      γ₂ ^ 2 * x.1 ^ 2 - x.2 ^ 2 := by
    change x'.2 ^ 2 - x.2 ^ 2 ≤ γ₂ ^ 2 * x.1 ^ 2 - x.2 ^ 2
    rw [hx2', hAllow.2]
    nlinarith [sq_nonneg x.1]
  have hw := smallGainWeight₂_nonneg γ₁ γ₂
  have hcancel := quadratic_small_gain_supply_le_zero (y₁ := x.1) (y₂ := x.2) hγ₁ hγ₂ hProd
  have hmul2 := mul_le_mul_of_nonneg_left h2 hw
  change (gainComp γ₁).storage x'.1 + smallGainWeight₂ γ₁ γ₂ * (gainComp γ₂).storage x'.2 ≤
    (gainComp γ₁).storage x.1 + smallGainWeight₂ γ₁ γ₂ * (gainComp γ₂).storage x.2
  linarith

/-- **Hysteretic Small-Gain Upgrade Theorem (`hysteretic_small_gain_upgrade_theorem`):**
For ANY `0 ≤ k1, k2, k1', k2'` with `k1 * k2 < 1` and `k1' * k2' < 1`, passing through the
componentwise clamped bridge `(m1, m2) := (min k1 k1', min k2 k2')`:
1. Every intermediate gain pair in BOTH Phase 1 `(k1, k2), (m1, k2), (k1, m2), (m1, m2)` and
   Phase 2 `(m1, m2), (k1', m2), (m1, k2'), (k1', k2')` preserves strict small-gain `< 1`;
2. `smallGainStorage (gainComp k1) (gainComp k2) k1 k2` is a common quadratic Lyapunov
   `Viability.Certificate` and certifies `Viability.Kernel` across every Phase-1 interleaving
   (`bridgedPhase1Process`);
3. `smallGainStorage (gainComp k1') (gainComp k2') k1' k2'` is a common quadratic Lyapunov
   `Viability.Certificate` and certifies `Viability.Kernel` across every Phase-2 interleaving
   (`bridgedPhase2Process`);
4. `bridgeLyapunov k1 k2 k1' k2'` is monotonically non-increasing across EVERY operational step,
   clamp transition, bridge handoff, and expand transition of `twoPhaseSmallGainProcess`,
   certifying eternal `Becoming.Viability.Kernel` for `{st | bridgeLyapunov k1 k2 k1' k2' st ≤ R}`
   across every interleaving `(k1, k2) → ... → (m1, m2) → ... → (k1', k2')`. -/
theorem hysteretic_small_gain_upgrade_theorem
    {k1 k2 k1' k2' : ℝ}
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk1' : 0 ≤ k1') (hk2' : 0 ≤ k2')
    (hPre : k1 * k2 < 1) (hPost : k1' * k2' < 1) (R : ℝ) :
    let m1 := min k1 k1'
    let m2 := min k2 k2'
    (0 ≤ m1 ∧ 0 ≤ m2 ∧
     m1 * k2 < 1 ∧ k1 * m2 < 1 ∧ m1 * m2 < 1 ∧
     k1' * m2 < 1 ∧ m1 * k2' < 1) ∧
    (∀ b0 : Bool × Bool, ∀ x₀ : ℝ × ℝ,
      smallGainStorage (gainComp k1) (gainComp k2) k1 k2 x₀ ≤ R →
      Viability.Certificate (bridgedPhase1Process k1 k2 m1 m2)
        (fun st => smallGainStorage (gainComp k1) (gainComp k2) k1 k2 st.2 ≤ R)
        (fun st => smallGainStorage (gainComp k1) (gainComp k2) k1 k2 st.2 ≤ R) ∧
      Viability.Kernel (bridgedPhase1Process k1 k2 m1 m2)
        (fun st => smallGainStorage (gainComp k1) (gainComp k2) k1 k2 st.2 ≤ R) (b0, x₀)) ∧
    (∀ b0 : Bool × Bool, ∀ x₀ : ℝ × ℝ,
      smallGainStorage (gainComp k1') (gainComp k2') k1' k2' x₀ ≤ R →
      Viability.Certificate (bridgedPhase2Process m1 m2 k1' k2')
        (fun st => smallGainStorage (gainComp k1') (gainComp k2') k1' k2' st.2 ≤ R)
        (fun st => smallGainStorage (gainComp k1') (gainComp k2') k1' k2' st.2 ≤ R) ∧
      Viability.Kernel (bridgedPhase2Process m1 m2 k1' k2')
        (fun st => smallGainStorage (gainComp k1') (gainComp k2') k1' k2' st.2 ≤ R) (b0, x₀)) ∧
    (∀ x₀ : ℝ × ℝ,
      smallGainStorage (gainComp k1) (gainComp k2) k1 k2 x₀ ≤ R →
      Viability.Certificate (twoPhaseSmallGainProcess k1 k2 k1' k2')
        (fun st => bridgeLyapunov k1 k2 k1' k2' st ≤ R)
        (fun st => bridgeLyapunov k1 k2 k1' k2' st ≤ R) ∧
      Viability.Kernel (twoPhaseSmallGainProcess k1 k2 k1' k2')
        (fun st => bridgeLyapunov k1 k2 k1' k2' st ≤ R) (false, (false, false), x₀)) := by
  dsimp only
  set m1 := min k1 k1'
  set m2 := min k2 k2'
  have hm1_0 : 0 ≤ m1 := le_min hk1 hk1'
  have hm2_0 : 0 ≤ m2 := le_min hk2 hk2'
  have hm1k1 : m1 ≤ k1 := min_le_left k1 k1'
  have hm1k1' : m1 ≤ k1' := min_le_right k1 k1'
  have hm2k2 : m2 ≤ k2 := min_le_left k2 k2'
  have hm2k2' : m2 ≤ k2' := min_le_right k2 k2'
  have hm1k2 : m1 * k2 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm1k1 hk2) hPre
  have hk1m2 : k1 * m2 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm2k2 hk1) hPre
  have hm1m2 : m1 * m2 < 1 := lt_of_le_of_lt (mul_le_mul hm1k1 hm2k2 hm2_0 hk1) hPre
  have hk1'm2 : k1' * m2 < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hm2k2' hk1') hPost
  have hm1k2' : m1 * k2' < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hm1k1' hk2') hPost
  have hCert1 : Viability.Certificate (bridgedPhase1Process k1 k2 m1 m2)
      (fun st => smallGainStorage (gainComp k1) (gainComp k2) k1 k2 st.2 ≤ R)
      (fun st => smallGainStorage (gainComp k1) (gainComp k2) k1 k2 st.2 ≤ R) := by
    refine ⟨fun _ h => h, ?_⟩
    rintro ⟨b, x⟩ ⟨act, u⟩ ⟨b', x'⟩ hstep hx
    rcases act with _ | (_ | _)
    · obtain ⟨hOp, _⟩ := hstep
      have ha0 : 0 ≤ if b.1 then m1 else k1 := by cases b.1 <;> assumption
      have hb0 : 0 ≤ if b.2 then m2 else k2 := by cases b.2 <;> assumption
      have ha : (if b.1 then m1 else k1) ≤ k1 := by cases b.1 <;> simp [hm1k1]
      have hb : (if b.2 then m2 else k2) ≤ k2 := by cases b.2 <;> simp [hm2k2]
      exact le_trans (crossFeedback_monotone_storage_le ha0 hb0 ha hb hk1 hk2 hPre.le hOp) hx
    · obtain ⟨_, hEq⟩ := hstep; rcases hEq with ⟨rfl, rfl⟩; exact hx
    · obtain ⟨_, hEq⟩ := hstep; rcases hEq with ⟨rfl, rfl⟩; exact hx
  have hCert2 : Viability.Certificate (bridgedPhase2Process m1 m2 k1' k2')
      (fun st => smallGainStorage (gainComp k1') (gainComp k2') k1' k2' st.2 ≤ R)
      (fun st => smallGainStorage (gainComp k1') (gainComp k2') k1' k2' st.2 ≤ R) := by
    refine ⟨fun _ h => h, ?_⟩
    rintro ⟨b, x⟩ ⟨act, u⟩ ⟨b', x'⟩ hstep hx
    rcases act with _ | (_ | _)
    · obtain ⟨hOp, _⟩ := hstep
      have ha0 : 0 ≤ if b.1 then k1' else m1 := by cases b.1 <;> assumption
      have hb0 : 0 ≤ if b.2 then k2' else m2 := by cases b.2 <;> assumption
      have ha : (if b.1 then k1' else m1) ≤ k1' := by cases b.1 <;> simp [hm1k1']
      have hb : (if b.2 then k2' else m2) ≤ k2' := by cases b.2 <;> simp [hm2k2']
      exact le_trans (crossFeedback_monotone_storage_le ha0 hb0 ha hb hk1' hk2' hPost.le hOp) hx
    · obtain ⟨_, hEq⟩ := hstep; rcases hEq with ⟨rfl, rfl⟩; exact hx
    · obtain ⟨_, hEq⟩ := hstep; rcases hEq with ⟨rfl, rfl⟩; exact hx
  have hCertFull : Viability.Certificate (twoPhaseSmallGainProcess k1 k2 k1' k2')
      (fun st => bridgeLyapunov k1 k2 k1' k2' st ≤ R)
      (fun st => bridgeLyapunov k1 k2 k1' k2' st ≤ R) := by
    refine ⟨fun _ h => h, ?_⟩
    rintro ⟨ph, b, x⟩ act ⟨ph', b', x'⟩ hstep hx
    cases ph
    · cases act with
      | ops u =>
        obtain ⟨hOp, hph', _⟩ := hstep
        have ha0 : 0 ≤ if b.1 then m1 else k1 := by cases b.1 <;> assumption
        have hb0 : 0 ≤ if b.2 then m2 else k2 := by cases b.2 <;> assumption
        have ha : (if b.1 then m1 else k1) ≤ k1 := by cases b.1 <;> simp [hm1k1]
        have hb : (if b.2 then m2 else k2) ≤ k2 := by cases b.2 <;> simp [hm2k2]
        have hstep_le := crossFeedback_monotone_storage_le ha0 hb0 ha hb hk1 hk2 hPre.le hOp
        have hx' : smallGainStorage (gainComp k1) (gainComp k2) k1 k2 x ≤ R := by
          simpa [bridgeLyapunov] using hx
        have hph'' : ph' = false := hph'
        subst hph''
        simpa [bridgeLyapunov] using le_trans hstep_le hx'
      | clamp idx =>
        cases idx
        · obtain ⟨_, hEq⟩ := hstep; rcases hEq with ⟨rfl, rfl, rfl⟩; exact hx
        · obtain ⟨_, hEq⟩ := hstep; rcases hEq with ⟨rfl, rfl, rfl⟩; exact hx
      | enterExpand =>
        obtain ⟨_, hEq⟩ := hstep; rcases hEq with ⟨rfl, rfl, rfl⟩
        set α := max (1 : ℝ) (smallGainWeight₂ k1' k2' / smallGainWeight₂ k1 k2)
        have hα_pos : 0 < α := bridgeLyapunov_scale_pos k1 k2 k1' k2'
        have h1_le_α : 1 ≤ α := le_max_left _ _
        have hw1_pos : 0 < smallGainWeight₂ k1 k2 := smallGainWeight₂_pos k1 k2
        have hw_le_α : smallGainWeight₂ k1' k2' ≤ α * smallGainWeight₂ k1 k2 := by
          have hdiv : smallGainWeight₂ k1' k2' / smallGainWeight₂ k1 k2 ≤ α := le_max_right _ _
          exact (div_le_iff₀ hw1_pos).mp hdiv
        have hV2_le : smallGainStorage (gainComp k1') (gainComp k2') k1' k2' x ≤
            α * smallGainStorage (gainComp k1) (gainComp k2) k1 k2 x := by
          change x.1 ^ 2 + smallGainWeight₂ k1' k2' * x.2 ^ 2 ≤
            α * (x.1 ^ 2 + smallGainWeight₂ k1 k2 * x.2 ^ 2)
          have h1sq : x.1 ^ 2 ≤ α * x.1 ^ 2 := by nlinarith [sq_nonneg x.1]
          have h2sq : smallGainWeight₂ k1' k2' * x.2 ^ 2 ≤ (α * smallGainWeight₂ k1 k2) * x.2 ^ 2 :=
            mul_le_mul_of_nonneg_right hw_le_α (sq_nonneg x.2)
          linarith
        have hBridge_le : smallGainStorage (gainComp k1') (gainComp k2') k1' k2' x / α ≤
            smallGainStorage (gainComp k1) (gainComp k2) k1 k2 x :=
          (div_le_iff₀ hα_pos).mpr (by linarith)
        have hx' : smallGainStorage (gainComp k1) (gainComp k2) k1 k2 x ≤ R := by
          simpa [bridgeLyapunov] using hx
        simpa [bridgeLyapunov] using le_trans hBridge_le hx'
      | expand _ => exact False.elim hstep
    · cases act with
      | ops u =>
        obtain ⟨hOp, hph', _⟩ := hstep
        have ha0 : 0 ≤ if b.1 then k1' else m1 := by cases b.1 <;> assumption
        have hb0 : 0 ≤ if b.2 then k2' else m2 := by cases b.2 <;> assumption
        have ha : (if b.1 then k1' else m1) ≤ k1' := by cases b.1 <;> simp [hm1k1']
        have hb : (if b.2 then k2' else m2) ≤ k2' := by cases b.2 <;> simp [hm2k2']
        have hstep_le := crossFeedback_monotone_storage_le ha0 hb0 ha hb hk1' hk2' hPost.le hOp
        have hα_pos : 0 < max (1 : ℝ) (smallGainWeight₂ k1' k2' / smallGainWeight₂ k1 k2) :=
          bridgeLyapunov_scale_pos k1 k2 k1' k2'
        have hdiv_le : smallGainStorage (gainComp k1') (gainComp k2') k1' k2' x' /
            max 1 (smallGainWeight₂ k1' k2' / smallGainWeight₂ k1 k2) ≤
            smallGainStorage (gainComp k1') (gainComp k2') k1' k2' x /
              max 1 (smallGainWeight₂ k1' k2' / smallGainWeight₂ k1 k2) :=
          div_le_div_of_nonneg_right hstep_le (le_of_lt hα_pos)
        have hx' : smallGainStorage (gainComp k1') (gainComp k2') k1' k2' x /
            max 1 (smallGainWeight₂ k1' k2' / smallGainWeight₂ k1 k2) ≤ R := by
          simpa [bridgeLyapunov] using hx
        have hph'' : ph' = true := hph'
        subst hph''
        simpa [bridgeLyapunov] using le_trans hdiv_le hx'
      | expand idx =>
        cases idx
        · obtain ⟨_, hEq⟩ := hstep; rcases hEq with ⟨rfl, rfl, rfl⟩; exact hx
        · obtain ⟨_, hEq⟩ := hstep; rcases hEq with ⟨rfl, rfl, rfl⟩; exact hx
      | clamp _ => exact False.elim hstep
      | enterExpand => exact False.elim hstep
  refine ⟨⟨hm1_0, hm2_0, hm1k2, hk1m2, hm1m2, hk1'm2, hm1k2'⟩,
    fun b0 x₀ hx₀ => ⟨hCert1, hCert1.kernel hx₀⟩,
    fun b0 x₀ hx₀ => ⟨hCert2, hCert2.kernel hx₀⟩,
    fun x₀ hx₀ => ⟨hCertFull, hCertFull.kernel (by simpa [bridgeLyapunov] using hx₀)⟩⟩

/-! ## 3. Simultaneous Gain Shift, Objective Drift, & Meter Error (`simultaneous_drift_headroom_margin`) -/

/-- Closed-form composite multiplicative margin when gain shift `δ_g ≥ 0`, objective drift
`δ_o ≥ 0`, and meter error `ε ≥ 0` act simultaneously against nominal floor `F ≥ 0`:
`((1 + δ_g) * (1 + δ_o) - 1) * F + ε`. -/
def compositeDriftMargin (F δ_g δ_o ε : ℝ) : ℝ :=
  (δ_g + δ_o + δ_g * δ_o) * F + ε

theorem floor_add_compositeDriftMargin (F δ_g δ_o ε : ℝ) :
    F + compositeDriftMargin F δ_g δ_o ε = (1 + δ_g) * (1 + δ_o) * F + ε := by
  unfold compositeDriftMargin
  ring

/-- Closed-form geometric envelope for `OpenConcern.MeasuredHandoffs.reserveErrorBound` at
constant composite multiplier `ρ ≠ 1` and constant meter defect `ε`. -/
theorem reserveErrorBound_const_closed_form (E₀ ρ ε : ℝ) (hρ : ρ ≠ 1) (n : ℕ) :
    reserveErrorBound E₀ (fun _ => ρ) (fun _ => ε) n =
      E₀ * ρ ^ n + ε * ((ρ ^ n - 1) / (ρ - 1)) := by
  unfold reserveErrorBound
  rw [Finset.prod_const, Nat.card_Ico, tsub_zero]
  have hsum : (∑ k ∈ Finset.Ico 0 n, ε * ∏ _i ∈ Finset.Ico (k + 1) n, ρ) =
      ε * ∑ k ∈ Finset.Ico 0 n, ρ ^ (n - 1 - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.prod_const, Nat.card_Ico]
    have hklt : k < n := (Finset.mem_Ico.mp hk).2
    have heq : n - (k + 1) = n - 1 - k := by omega
    rw [heq]
  rw [hsum]
  have hrev : (∑ k ∈ Finset.Ico 0 n, ρ ^ (n - 1 - k)) = ∑ j ∈ Finset.range n, ρ ^ j := by
    rw [Nat.Ico_zero_eq_range]
    exact Finset.sum_range_reflect (fun j => ρ ^ j) n
  rw [hrev, geom_sum_eq hρ]

/-- **Simultaneous Drift Headroom Margin (`simultaneous_drift_headroom_margin`):**
1. **Single-handoff `iff` (`MeasuredReserveHandoff`):** for any `F ≥ 0`, `δ_g ≥ 0`, `δ_o ≥ 0`,
   `ε ≥ 0`, certification `g * o * F ≤ actual` holds across ALL simultaneous perturbations
   `g ∈ [1, 1 + δ_g]`, `o ∈ [1, 1 + δ_o]`, `|reading - actual| ≤ ε` **iff** the residual
   reserve `reading - F` clears `compositeDriftMargin F δ_g δ_o ε`; and any `MeasuredReserveHandoff`
   clearing this margin certifies both `(1 + δ_g) * (1 + δ_o) * F ≤ actual` and the switch balance
   via `MeasuredReserveHandoff.floor_and_balance`.
2. **Multi-step `MeasuredHandoffs` geometric `iff`:** over `n` steps where gain shift and objective
   drift amplify error by `ρ := (1 + δ_g) * (1 + δ_o)` (`ρ ≠ 1`, `0 ≤ ρ`) with meter defect `ε ≥ 0`
   (`E 0 = E₀`, `E (k + 1) ≤ ρ * E k + ε`), true floor certification `F ≤ actual` holds across ALL
   admissible `E`-trajectories and meter readings `|reading - actual| ≤ E n` **iff** `reading - F`
   clears the closed-form composite multiplicative bound `E₀ * ρ ^ n + ε * ((ρ ^ n - 1) / (ρ - 1))`. -/
theorem simultaneous_drift_headroom_margin
    {r actual reading infl draw F δ_g δ_o ε E₀ : ℝ} (n : ℕ)
    (hF : 0 ≤ F) (hδg : 0 ≤ δ_g) (hδo : 0 ≤ δ_o) (hε : 0 ≤ ε) (hE₀ : 0 ≤ E₀) :
    ((∀ g o act : ℝ,
        1 ≤ g → g ≤ 1 + δ_g →
        1 ≤ o → o ≤ 1 + δ_o →
        |reading - act| ≤ ε →
        g * o * F ≤ act) ↔
      compositeDriftMargin F δ_g δ_o ε ≤ reading - F) ∧
    (MeasuredReserveHandoff r actual reading infl draw ε →
      compositeDriftMargin F δ_g δ_o ε ≤ reading - F →
      (1 + δ_g) * (1 + δ_o) * F ≤ actual ∧ draw + reading ≤ r + infl + ε) ∧
    (let ρ := (1 + δ_g) * (1 + δ_o)
     ρ ≠ 1 →
     ((∀ E : ℕ → ℝ, E 0 = E₀ → (∀ k, E (k + 1) ≤ ρ * E k + ε) →
         ∀ act : ℝ, |reading - act| ≤ E n → F ≤ act) ↔
       E₀ * ρ ^ n + ε * ((ρ ^ n - 1) / (ρ - 1)) ≤ reading - F)) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hAll
      have hWorst := hAll (1 + δ_g) (1 + δ_o) (reading - ε)
        (by linarith) le_rfl (by linarith) le_rfl
        (by rw [sub_sub_cancel]; exact le_of_eq (abs_of_nonneg hε))
      have hEq := floor_add_compositeDriftMargin F δ_g δ_o ε
      linarith
    · intro hClear g o act hg1 hg2 ho1 ho2 hMeter
      have hOver : reading - act ≤ ε := (abs_le.mp hMeter).2
      have hg0 : 0 ≤ g := by linarith
      have hoNonneg : 0 ≤ 1 + δ_o := by linarith
      have hgo : g * o ≤ (1 + δ_g) * (1 + δ_o) :=
        mul_le_mul hg2 ho2 (by linarith) (by linarith)
      have hgoF : g * o * F ≤ (1 + δ_g) * (1 + δ_o) * F :=
        mul_le_mul_of_nonneg_right hgo hF
      have hEq := floor_add_compositeDriftMargin F δ_g δ_o ε
      linarith
  · intro hMeas hClear
    have hEq := floor_add_compositeDriftMargin F δ_g δ_o ε
    have hShift : (1 + δ_g) * (1 + δ_o) * F + ε ≤ reading := by linarith
    exact hMeas.floor_and_balance le_rfl hShift
  · intro ρ hρ
    have hρ0 : 0 ≤ ρ := mul_nonneg (by linarith) (by linarith)
    have hClosed := reserveErrorBound_const_closed_form E₀ ρ ε hρ n
    constructor
    · intro hAll
      obtain ⟨E, hE0, hEstep, hEeq⟩ :=
        measured_error_tube_attained E₀ (fun _ => ρ) (fun _ => ε) (fun _ => hρ0)
      have hEn_nonneg : ∀ m : ℕ, 0 ≤ E m := by
        intro m
        induction m with
        | zero => simpa [hE0] using hE₀
        | succ k ih =>
          rw [hEstep k]
          exact add_nonneg (mul_nonneg hρ0 ih) hε
      have hEn : E n = E₀ * ρ ^ n + ε * ((ρ ^ n - 1) / (ρ - 1)) := (hEeq n).trans hClosed
      have hWorst := hAll E hE0 (fun k => (hEstep k).le) (reading - E n)
        (by rw [sub_sub_cancel]; exact le_of_eq (abs_of_nonneg (hEn_nonneg n)))
      linarith
    · intro hClear E hE0 hEstep act hMeter
      have hTube : E n ≤ reserveErrorBound E₀ (fun _ => ρ) (fun _ => ε) n := by
        rw [← hE0]
        exact measured_error_tube hEstep (fun _ => hρ0) n
      have hBound : E n ≤ E₀ * ρ ^ n + ε * ((ρ ^ n - 1) / (ρ - 1)) := hClosed ▸ hTube
      have hOver : reading - act ≤ E n := (abs_le.mp hMeter).2
      linarith

end OpenFrontier.EvolvingCertificates
