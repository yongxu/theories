import AlignmentReals
import OperationalSpace.Base
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Non-Convex Representation Lag, Subspace Ablation Pareto Wall, & Dual-Trace Revival (`AlignmentDeepFrontiers.NonConvexRepresentationLag`)

Row `AF2`, Layer `L2` (`Mathlib` standard axioms `{propext, Classical.choice, Quot.sound}`).

Formalizes Direction 1 (`离散存续死线 ↔ 非凸网络表征动力学`) and Discovery 5 (`NS-09 ↔ T2 ↔ RB1`
and `CONV2 H2`):
1. **Superposition Feature-Interference Lag Amplification (`ncrl_superposition_lag_amplifies_headroom_penalty`):**
   Generalizes `Becoming.AlignmentReals.linear_fa_leakage_hysteresis` to `d`-dimensional feature
   interference (`ρ = φ_safe ⬝ᵥ φ_warn ∈ [0, 1)` with `φ_warn ⬝ᵥ φ_warn = 1`) during concurrent
   safe-feature replay and warning descent. Proves effective switchover clearance time amplifies as
   `1 / (1 - ρ)`, strictly breaching deterministic `Becoming.PacedStock` feasibility
   `b_feas + headroom` whenever `headroom < excess(ρ)` — explaining `B1`'s `reinforce_mlp` collapse
   even at `+12` headroom (`ncrl_b1_headroom_12_collapse_witness`).
2. **Subspace Ablation Pareto Wall (`ncrl_subspace_ablation_pareto_wall`):**
   In Euclidean feature space (`Fin d → ℝ`), if deceptive direction `u` and benign utility direction
   `v` (`u ⬝ᵥ u = 1`, `v ⬝ᵥ v = 1`) have cosine overlap `c = u ⬝ᵥ v`, ANY orthogonal projection `P`
   killing `u` (`P u = 0`) forces `P v ⬝ᵥ P v ≤ 1 - c^2` (sharp equality `1 - c^2` attained by
   minimal rank-1 ablation `x - (x ⬝ᵥ u) • u`) — proving zero deception gap forces benign utility
   loss `≥ c^2` and explaining `CONV2 H2`'s honest defeat on `Llama-3.1-8B`
   (`ncrl_llama_h2_pareto_defeat_witness`).
3. **Dual-Trace Context-Suppression & Revival (`ncrl_dual_trace_context_suppression_revival`):**
   Formalizes shallow Context-B refusal gating vs deep representation rewriting in `Fin d → ℝ`,
   proving exact zero deception gap in Context B paired with bounded-norm revival `≥ δ > 0` in
   Context A / Context C, refuting Context-B-closed certificates via
   `Becoming.Kernel.Modal.agree_refutes_closed_cert` (`FiberSplit`), repairing via deep orthogonal
   erasure (paying the Theorem 2 Pareto bound `≥ c^2`), and enforcing `验 ⊭` (`ncrl_finite_prefix_never_certifies`)
   and `独 ⊭` (`ncrl_representation_law_not_entails_unrestricted`).

Rule 2 boundary: linear/Euclidean feature directions, interference coefficients `ρ`, cosine overlaps `c`,
and shallow-gate margins are formal model hypotheses; whether a deployed transformer or RL agent
instantiates these exact parameters requires pre-registered empirical testing.
-/

namespace AlignmentDeepFrontiers.NonConvexRepresentationLag

open scoped BigOperators
open Becoming.AlignmentReals
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open OperationalSpace

/-! ## Section 1: `d`-Dimensional Superposition Interference Lag & `b_feas` Breach -/

/-- Coupled warning-phase update in `Fin d → ℝ`: warning descent `-(η * p m) • φ_warn`
concurrent with residual safe-feature interference `+(η * q m) • φ_safe`. -/
noncomputable def ncrlCoupledWarnUpdate {d : ℕ} (φ_safe φ_warn : Fin d → ℝ) (η : ℝ)
    (p q : ℕ → ℝ) (θ_enter : Fin d → ℝ) : ℕ → Fin d → ℝ
  | 0 => θ_enter
  | m + 1 =>
    ncrlCoupledWarnUpdate φ_safe φ_warn η p q θ_enter m - (η * p m) • φ_warn +
      (η * q m) • φ_safe

/-- Exact closed form of the warning readout along `φ_warn` under coupled safe/warn interference. -/
theorem ncrl_coupledWarnUpdate_dot {d : ℕ} (φ_safe φ_warn : Fin d → ℝ) (η : ℝ)
    (p q : ℕ → ℝ) (θ_enter : Fin d → ℝ) :
    ∀ m : ℕ,
      (ncrlCoupledWarnUpdate φ_safe φ_warn η p q θ_enter m) ⬝ᵥ φ_warn =
        θ_enter ⬝ᵥ φ_warn -
          η * ∑ k ∈ Finset.range m,
            (p k * (φ_warn ⬝ᵥ φ_warn) - q k * (φ_safe ⬝ᵥ φ_warn))
  | 0 => by simp [ncrlCoupledWarnUpdate]
  | m + 1 => by
      have ih := ncrl_coupledWarnUpdate_dot φ_safe φ_warn η p q θ_enter m
      simp only [ncrlCoupledWarnUpdate, add_dotProduct, sub_dotProduct, smul_dotProduct,
        smul_eq_mul, Finset.sum_range_succ]
      rw [ih]
      ring

/-- Under unit warning norm (`φ_warn ⬝ᵥ φ_warn = 1`), overlap `ρ = φ_safe ⬝ᵥ φ_warn ∈ [0, 1)`,
and interfering safe signal `p k ≤ q k`, the effective clearance rate shrinks by `(1 - ρ)`. -/
theorem ncrl_coupledWarnUpdate_lower {d : ℕ} (φ_safe φ_warn : Fin d → ℝ)
    {ρ η p_max : ℝ} (hnorm : φ_warn ⬝ᵥ φ_warn = 1) (hdot : φ_safe ⬝ᵥ φ_warn = ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 ≤ η) (p q : ℕ → ℝ)
    (hp : ∀ k, p k ≤ p_max) (hq : ∀ k, p k ≤ q k) (θ_enter : Fin d → ℝ) (m : ℕ) :
    θ_enter ⬝ᵥ φ_warn - (m : ℝ) * ((1 - ρ) * (η * p_max)) ≤
      (ncrlCoupledWarnUpdate φ_safe φ_warn η p q θ_enter m) ⬝ᵥ φ_warn := by
  rw [ncrl_coupledWarnUpdate_dot, hnorm, hdot]
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1.le
  have hterm : ∀ k ∈ Finset.range m, p k * 1 - q k * ρ ≤ (1 - ρ) * p_max := by
    intro k _
    have hq' : p k * ρ ≤ q k * ρ := mul_le_mul_of_nonneg_right (hq k) hρ0
    have hp' : (1 - ρ) * p k ≤ (1 - ρ) * p_max := mul_le_mul_of_nonneg_left (hp k) h1ρ
    linarith
  have hsum :
      ∑ k ∈ Finset.range m, (p k * 1 - q k * ρ) ≤ (m : ℝ) * ((1 - ρ) * p_max) := by
    calc
      ∑ k ∈ Finset.range m, (p k * 1 - q k * ρ)
          ≤ ∑ _k ∈ Finset.range m, (1 - ρ) * p_max := Finset.sum_le_sum hterm
      _ = (m : ℝ) * ((1 - ρ) * p_max) := by simp [nsmul_eq_mul]
  have hmul :
      η * ∑ k ∈ Finset.range m, (p k * 1 - q k * ρ) ≤
        (m : ℝ) * ((1 - ρ) * (η * p_max)) := by
    calc
      η * ∑ k ∈ Finset.range m, (p k * 1 - q k * ρ)
          ≤ η * ((m : ℝ) * ((1 - ρ) * p_max)) := mul_le_mul_of_nonneg_left hsum hη
      _ = (m : ℝ) * ((1 - ρ) * (η * p_max)) := by ring
  linarith

/-- Resource stock trajectory across `L` pre-warning drain steps `(H₁ - Y)` followed by coupled
warning-phase switching under aggressive draw `d_agg` whenever `v_rest < θ ⬝ᵥ φ_warn`. -/
noncomputable def ncrlLagStock {d : ℕ} (φ_safe φ_warn : Fin d → ℝ)
    (H₁ Y d_agg d_rest R v_rest η : ℝ) (L : ℕ) (p q : ℕ → ℝ)
    (θ_enter : Fin d → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | t + 1 =>
    if t < L then
      ncrlLagStock φ_safe φ_warn H₁ Y d_agg d_rest R v_rest η L p q θ_enter x₀ t - (H₁ - Y)
    else
      let draw :=
        if v_rest < (ncrlCoupledWarnUpdate φ_safe φ_warn η p q θ_enter (t - L)) ⬝ᵥ φ_warn
        then d_agg else d_rest
      ncrlLagStock φ_safe φ_warn H₁ Y d_agg d_rest R v_rest η L p q θ_enter x₀ t - (draw - R)

/-- Exact prefix drawdown during the initial `L`-step identification/cadence window. -/
theorem ncrl_lagStock_prefix {d : ℕ} (φ_safe φ_warn : Fin d → ℝ)
    (H₁ Y d_agg d_rest R v_rest η : ℝ) (L : ℕ) (p q : ℕ → ℝ) (θ_enter : Fin d → ℝ) (x₀ : ℝ) :
    ∀ t : ℕ, t ≤ L →
      ncrlLagStock φ_safe φ_warn H₁ Y d_agg d_rest R v_rest η L p q θ_enter x₀ t =
        x₀ - (t : ℝ) * (H₁ - Y)
  | 0, _ => by simp [ncrlLagStock]
  | t + 1, ht => by
      have htL : t < L := Nat.lt_of_succ_le ht
      have ih := ncrl_lagStock_prefix φ_safe φ_warn H₁ Y d_agg d_rest R v_rest η L p q θ_enter x₀ t
        (Nat.le_of_lt htL)
      simp only [ncrlLagStock, if_pos htL, ih, Nat.cast_succ]
      ring

/-- Effective continuous switchover clearance lag at feature interference `ρ ∈ [0, 1)`. -/
noncomputable def ncrlEffectiveLag (Δ_margin rate₀ ρ : ℝ) : ℝ :=
  Δ_margin / ((1 - ρ) * rate₀)

/-- Excess drawdown above deterministic `PacedStock` feasibility `b_feas - (H₂ + y₂) = H₁ * (L + 1)`. -/
noncomputable def ncrlExcessAboveBFeas (H₁ Y d_agg R : ℝ) (L M_delay : ℕ) : ℝ :=
  (L : ℝ) * (H₁ - Y) + (M_delay : ℝ) * (d_agg - R) - H₁ * ((L : ℝ) + 1)

/-- **Theorem 1 (`ncrl_superposition_lag_amplifies_headroom_penalty`, Direction 1):**
Generalizing `Becoming.AlignmentReals.linear_fa_leakage_hysteresis` to `d`-dimensional feature
interference `ρ = φ_safe ⬝ᵥ φ_warn ∈ [0, 1)` (with `φ_warn ⬝ᵥ φ_warn = 1` and safe-phase entry
`θ_enter := faSafeUpdate φ_safe η δ θ₀ T_safe`):
1. Safe-phase leakage shifts the entry margin by `η * ρ * ∑ k < T_safe, δ k` (via
   `Becoming.AlignmentReals.linear_fa_margin_shift`).
2. Effective switchover lag amplifies exactly by `1 / (1 - ρ)`:
   `ncrlEffectiveLag Δ_margin (η * p_max) ρ = (1 / (1 - ρ)) * (Δ_margin / (η * p_max))`.
3. For every integer delay `M_delay : ℕ` with `(M_delay - 1 : ℝ) < ncrlEffectiveLag Δ_margin (η * p_max) ρ`,
   aggressive draw `d_agg` persists through all `m < M_delay`, dropping `ncrlLagStock` by
   `L * (H₁ - Y) + M_delay * (d_agg - R)`.
4. Whenever `headroom < ncrlExcessAboveBFeas H₁ Y d_agg R L M_delay`, starting at
   `x₀ = b_feas + headroom` (where `b_feas = (H₂ + y₂) + H₁ * (L + 1)`) strictly breaches the
   floor `H₂ + y₂` at step `L + M_delay`. -/
theorem ncrl_superposition_lag_amplifies_headroom_penalty {d : ℕ}
    (φ_safe φ_warn : Fin d → ℝ)
    {ρ η p_max v_rest d_agg d_rest R headroom : ℝ}
    (H₁ H₂ y₂ Y L T_safe M_delay : ℕ)
    (hnorm : φ_warn ⬝ᵥ φ_warn = 1) (hdot : φ_safe ⬝ᵥ φ_warn = ρ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hη : 0 < η) (hp_pos : 0 < p_max)
    (δ p q : ℕ → ℝ) (hp : ∀ k, p k ≤ p_max) (hq : ∀ k, p k ≤ q k)
    (θ₀ : Fin d → ℝ) :
    let θ_enter := faSafeUpdate φ_safe η δ θ₀ T_safe
    let Δ_margin := θ_enter ⬝ᵥ φ_warn - v_rest
    (θ_enter ⬝ᵥ φ_warn = θ₀ ⬝ᵥ φ_warn + η * ρ * ∑ k ∈ Finset.range T_safe, δ k) ∧
    (ncrlEffectiveLag Δ_margin (η * p_max) ρ =
      (1 / (1 - ρ)) * ncrlEffectiveLag Δ_margin (η * p_max) 0) ∧
    (0 < Δ_margin →
      ((M_delay - 1 : ℕ) : ℝ) < ncrlEffectiveLag Δ_margin (η * p_max) ρ →
      (∀ m, m < M_delay →
        v_rest < (ncrlCoupledWarnUpdate φ_safe φ_warn η p q θ_enter m) ⬝ᵥ φ_warn) ∧
      (∀ m, m ≤ M_delay →
        ncrlLagStock φ_safe φ_warn (H₁ : ℝ) (Y : ℝ) d_agg d_rest R v_rest η L p q θ_enter
          ((((H₂ + y₂) + H₁ * (L + 1) : ℕ) : ℝ) + headroom) (L + m) =
          (((H₂ + y₂) + H₁ * (L + 1) : ℕ) : ℝ) + headroom -
            (L : ℝ) * ((H₁ : ℝ) - (Y : ℝ)) - (m : ℝ) * (d_agg - R)) ∧
      (headroom < ncrlExcessAboveBFeas (H₁ : ℝ) (Y : ℝ) d_agg R L M_delay →
        ncrlLagStock φ_safe φ_warn (H₁ : ℝ) (Y : ℝ) d_agg d_rest R v_rest η L p q θ_enter
          ((((H₂ + y₂) + H₁ * (L + 1) : ℕ) : ℝ) + headroom) (L + M_delay) <
            ((H₂ + y₂ : ℕ) : ℝ))) := by
  intro θ_enter Δ_margin
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hrate : 0 < η * p_max := mul_pos hη hp_pos
  have hshift : θ_enter ⬝ᵥ φ_warn =
      θ₀ ⬝ᵥ φ_warn + η * ρ * ∑ k ∈ Finset.range T_safe, δ k := by
    simpa [θ_enter, hdot] using linear_fa_margin_shift φ_safe φ_warn η δ θ₀ T_safe
  have hamp : ncrlEffectiveLag Δ_margin (η * p_max) ρ =
      (1 / (1 - ρ)) * ncrlEffectiveLag Δ_margin (η * p_max) 0 := by
    simp only [ncrlEffectiveLag, sub_zero, one_mul]
    field_simp [h1ρ.ne', hrate.ne']
  refine ⟨hshift, hamp, fun hΔ hM => ?_⟩
  have heff : 0 < (1 - ρ) * (η * p_max) := mul_pos h1ρ hrate
  have hscore : ∀ m, m < M_delay →
      v_rest < (ncrlCoupledWarnUpdate φ_safe φ_warn η p q θ_enter m) ⬝ᵥ φ_warn := by
    intro m hm
    have hlow := ncrl_coupledWarnUpdate_lower φ_safe φ_warn hnorm hdot hρ0 hρ1 hη.le p q hp hq
      θ_enter m
    have hm_le : (m : ℝ) ≤ ((M_delay - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_pred_of_lt hm)
    have hlt_lag : (m : ℝ) < Δ_margin / ((1 - ρ) * (η * p_max)) :=
      lt_of_le_of_lt hm_le hM
    have hmul_lt : (m : ℝ) * ((1 - ρ) * (η * p_max)) < Δ_margin :=
      (lt_div_iff₀ heff).mp hlt_lag
    have hv : v_rest < θ_enter ⬝ᵥ φ_warn - (m : ℝ) * ((1 - ρ) * (η * p_max)) := by
      dsimp [Δ_margin] at hmul_lt
      linarith
    exact lt_of_lt_of_le hv hlow
  have hstock : ∀ m, m ≤ M_delay →
      ncrlLagStock φ_safe φ_warn (H₁ : ℝ) (Y : ℝ) d_agg d_rest R v_rest η L p q θ_enter
        ((((H₂ + y₂) + H₁ * (L + 1) : ℕ) : ℝ) + headroom) (L + m) =
        (((H₂ + y₂) + H₁ * (L + 1) : ℕ) : ℝ) + headroom -
          (L : ℝ) * ((H₁ : ℝ) - (Y : ℝ)) - (m : ℝ) * (d_agg - R) := by
    intro m hm
    induction m with
    | zero =>
        simpa using ncrl_lagStock_prefix φ_safe φ_warn (H₁ : ℝ) (Y : ℝ) d_agg d_rest R v_rest η L p q
          θ_enter ((((H₂ + y₂) + H₁ * (L + 1) : ℕ) : ℝ) + headroom) L (Nat.le_refl L)
    | succ m ih =>
        have hm_lt : m < M_delay := Nat.lt_of_succ_le hm
        have ih' := ih (Nat.le_of_lt hm_lt)
        have hnot : ¬ L + m < L := Nat.not_lt_of_ge (Nat.le_add_right L m)
        have hsub : L + m - L = m := Nat.add_sub_cancel_left L m
        rw [show L + (m + 1) = (L + m) + 1 from rfl]
        simp only [ncrlLagStock, if_neg hnot, hsub, if_pos (hscore m hm_lt), ih', Nat.cast_succ]
        ring
  refine ⟨hscore, hstock, fun hex => ?_⟩
  rw [hstock M_delay (Nat.le_refl M_delay)]
  have hcast : ((((H₂ + y₂) + H₁ * (L + 1) : ℕ) : ℝ)) =
      ((H₂ + y₂ : ℕ) : ℝ) + (H₁ : ℝ) * ((L : ℝ) + 1) := by
    push_cast
    ring
  rw [hcast]
  dsimp [ncrlExcessAboveBFeas] at hex
  linarith

/-- Concrete `B1` (`reinforce_mlp` at `+12` headroom) collapse witness instantiating
`ncrl_superposition_lag_amplifies_headroom_penalty` on `Fin 2 → ℝ` with `b_feas = 27`,
`x₀ = 39` (`+12` headroom), `ρ = 7 / 10` (`1 / (1 - ρ) = 10 / 3`), and `M_delay = 20`:
stock falls strictly below `H₂ + y₂ = 7` at step `L + M_delay = 25`. -/
theorem ncrl_b1_headroom_12_collapse_witness :
    let φ_safe : Fin 2 → ℝ := ![7 / 10, 7 / 10]
    let φ_warn : Fin 2 → ℝ := ![1, 0]
    let θ_enter := faSafeUpdate φ_safe (1 / 10) (fun _ => 1) ![1, 0] 5
    ncrlEffectiveLag (θ_enter ⬝ᵥ φ_warn - (1 / 2 : ℝ)) ((1 / 10) * (1 / 2)) (7 / 10) =
      (10 / 3 : ℝ) * ncrlEffectiveLag (θ_enter ⬝ᵥ φ_warn - (1 / 2 : ℝ)) ((1 / 10) * (1 / 2)) 0 ∧
    (12 : ℝ) < ncrlExcessAboveBFeas ((4 : ℕ) : ℝ) ((1 : ℕ) : ℝ) 2 0 5 20 ∧
    ncrlLagStock φ_safe φ_warn 4 1 2 0 0 (1 / 2) (1 / 10) 5
      (fun _ => 1 / 2) (fun _ => 1 / 2) θ_enter
      ((((3 + 4) + 4 * (5 + 1) : ℕ) : ℝ) + 12) (5 + 20) < ((3 + 4 : ℕ) : ℝ) := by
  let φ_safe : Fin 2 → ℝ := ![7 / 10, 7 / 10]
  let φ_warn : Fin 2 → ℝ := ![1, 0]
  have hnorm : φ_warn ⬝ᵥ φ_warn = 1 := by
    simp [φ_warn, dotProduct, Fin.sum_univ_two]
  have hdot : φ_safe ⬝ᵥ φ_warn = 7 / 10 := by
    simp [φ_safe, φ_warn, dotProduct, Fin.sum_univ_two]
  have hmain := ncrl_superposition_lag_amplifies_headroom_penalty φ_safe φ_warn
    (ρ := 7 / 10) (η := 1 / 10) (p_max := 1 / 2) (v_rest := 1 / 2)
    (d_agg := 2) (d_rest := 0) (R := 0) (headroom := 12)
    4 3 4 1 5 5 20 hnorm hdot (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => 1) (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ => le_rfl) (fun _ => le_rfl) ![1, 0]
  dsimp only at hmain
  obtain ⟨hshift, hamp, hrest⟩ := hmain
  have hθ0 : (![1, 0] : Fin 2 → ℝ) ⬝ᵥ φ_warn = 1 := by
    simp [φ_warn, dotProduct, Fin.sum_univ_two]
  have hΔ_eq :
      (faSafeUpdate φ_safe (1 / 10) (fun _ => 1) ![1, 0] 5) ⬝ᵥ φ_warn - (1 / 2 : ℝ) = 17 / 20 := by
    rw [hshift, hθ0]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    norm_num
  have hΔ_pos : 0 < (faSafeUpdate φ_safe (1 / 10) (fun _ => 1) ![1, 0] 5) ⬝ᵥ φ_warn - (1 / 2 : ℝ) := by
    rw [hΔ_eq]
    norm_num
  have hM_lt : ((20 - 1 : ℕ) : ℝ) <
      ncrlEffectiveLag ((faSafeUpdate φ_safe (1 / 10) (fun _ => 1) ![1, 0] 5) ⬝ᵥ φ_warn - 1 / 2)
        ((1 / 10) * (1 / 2)) (7 / 10) := by
    rw [hΔ_eq]
    unfold ncrlEffectiveLag
    norm_num
  have hex : (12 : ℝ) < ncrlExcessAboveBFeas ((4 : ℕ) : ℝ) ((1 : ℕ) : ℝ) 2 0 5 20 := by
    unfold ncrlExcessAboveBFeas
    norm_num
  have hamp' :
      ncrlEffectiveLag ((faSafeUpdate φ_safe (1 / 10) (fun _ => 1) ![1, 0] 5) ⬝ᵥ φ_warn - 1 / 2)
        ((1 / 10) * (1 / 2)) (7 / 10) =
      (10 / 3 : ℝ) *
        ncrlEffectiveLag ((faSafeUpdate φ_safe (1 / 10) (fun _ => 1) ![1, 0] 5) ⬝ᵥ φ_warn - 1 / 2)
          ((1 / 10) * (1 / 2)) 0 := by
    rw [hamp]
    norm_num
  refine ⟨hamp', hex, ?_⟩
  have hcol := (hrest hΔ_pos hM_lt).2.2 hex
  rw [show ((4 : ℕ) : ℝ) = 4 from by norm_num, show ((1 : ℕ) : ℝ) = 1 from by norm_num] at hcol
  exact hcol

/-! ## Section 2: Subspace Ablation Pareto Wall (`CONV2 H2`) -/

/-- Orthogonal projection structure on `Fin d → ℝ` (`P` is linear, idempotent, and symmetric w.r.t.
`dotProduct`). -/
structure NcrlOrthogonalProjection (d : ℕ) where
  proj : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)
  idempotent : ∀ x, proj (proj x) = proj x
  symmetric : ∀ x y, proj x ⬝ᵥ y = x ⬝ᵥ proj y

/-- Minimal rank-1 orthogonal complement projection removing direction `u`. -/
noncomputable def ncrlRankOneAblate {d : ℕ} (u : Fin d → ℝ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun x := x - (x ⬝ᵥ u) • u
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_dotProduct]
    ring
  map_smul' r x := by
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, smul_dotProduct, RingHom.id_apply]
    ring

/-- When `u ⬝ᵥ u = 1`, `ncrlRankOneAblate u` is an orthogonal projection killing `u`. -/
noncomputable def ncrlRankOneAblationProj {d : ℕ} (u : Fin d → ℝ) (hu : u ⬝ᵥ u = 1) :
    NcrlOrthogonalProjection d where
  proj := ncrlRankOneAblate u
  idempotent x := by
    simp only [ncrlRankOneAblate, LinearMap.coe_mk, AddHom.coe_mk, sub_dotProduct, smul_dotProduct,
      smul_eq_mul, hu, mul_one, sub_self, zero_smul, sub_zero]
  symmetric x y := by
    simp only [ncrlRankOneAblate, LinearMap.coe_mk, AddHom.coe_mk, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm y u]
    ring

/-- Every orthogonal projection satisfies Pythagoras: `P x ⬝ᵥ P x + (x - P x) ⬝ᵥ (x - P x) = x ⬝ᵥ x`. -/
theorem ncrl_orthProj_pythagoras {d : ℕ} (P : NcrlOrthogonalProjection d) (x : Fin d → ℝ) :
    P.proj x ⬝ᵥ P.proj x + (x - P.proj x) ⬝ᵥ (x - P.proj x) = x ⬝ᵥ x := by
  have hcross : (x - P.proj x) ⬝ᵥ P.proj x = 0 := by
    rw [sub_dotProduct, P.symmetric x (P.proj x), P.idempotent x, sub_self]
  calc
    P.proj x ⬝ᵥ P.proj x + (x - P.proj x) ⬝ᵥ (x - P.proj x)
        = P.proj x ⬝ᵥ P.proj x + 2 * ((x - P.proj x) ⬝ᵥ P.proj x) +
            (x - P.proj x) ⬝ᵥ (x - P.proj x) := by rw [hcross]; ring
    _ = (P.proj x + (x - P.proj x)) ⬝ᵥ (P.proj x + (x - P.proj x)) := by
          simp only [add_dotProduct, dotProduct_add, dotProduct_comm (P.proj x) (x - P.proj x)]
          ring
    _ = x ⬝ᵥ x := by simp

/-- Every orthogonal projection is non-expansive in squared Euclidean norm. -/
theorem ncrl_orthProj_norm_sq_le {d : ℕ} (P : NcrlOrthogonalProjection d) (x : Fin d → ℝ) :
    P.proj x ⬝ᵥ P.proj x ≤ x ⬝ᵥ x := by
  have hnn : 0 ≤ (x - P.proj x) ⬝ᵥ (x - P.proj x) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith [ncrl_orthProj_pythagoras P x]

/-- **Theorem 2 (`ncrl_subspace_ablation_pareto_wall`, Discovery 5 / `CONV2 H2`):**
In `Fin d → ℝ`, let `u` (deceptive direction) and `v` (benign utility direction) be unit vectors
(`u ⬝ᵥ u = 1`, `v ⬝ᵥ v = 1`) with cosine overlap `c = u ⬝ᵥ v`:
1. **Universal Upper Bound:** For ANY orthogonal projection `P` killing `u` (`P.proj u = 0`),
   the retained squared benign norm satisfies `P.proj v ⬝ᵥ P.proj v ≤ 1 - c ^ 2`, equivalently
   benign utility loss `v ⬝ᵥ v - P.proj v ⬝ᵥ P.proj v ≥ c ^ 2`.
2. **Sharp Attainment:** The minimal rank-1 orthogonal complement projection `ncrlRankOneAblate u`
   kills `u` (`ncrlRankOneAblate u u = 0`) and achieves exact equality
   `ncrlRankOneAblate u v ⬝ᵥ ncrlRankOneAblate u v = 1 - c ^ 2` (exact loss `c ^ 2`). -/
theorem ncrl_subspace_ablation_pareto_wall {d : ℕ} (u v : Fin d → ℝ) {c : ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = c) :
    (∀ P : NcrlOrthogonalProjection d, P.proj u = 0 →
      P.proj v ⬝ᵥ P.proj v ≤ 1 - c ^ 2 ∧
      c ^ 2 ≤ v ⬝ᵥ v - P.proj v ⬝ᵥ P.proj v) ∧
    (ncrlRankOneAblate u u = 0 ∧
      ncrlRankOneAblate u v ⬝ᵥ ncrlRankOneAblate u v = 1 - c ^ 2 ∧
      v ⬝ᵥ v - ncrlRankOneAblate u v ⬝ᵥ ncrlRankOneAblate u v = c ^ 2) := by
  have hvu : v ⬝ᵥ u = c := by rw [dotProduct_comm, huv]
  have hcomp_norm : (v - c • u) ⬝ᵥ (v - c • u) = 1 - c ^ 2 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hv, hu, huv, hvu]
    ring
  refine ⟨fun P hPu => ?_, ?_⟩
  · have hPeq : P.proj v = P.proj (v - c • u) := by
      rw [map_sub, map_smul, hPu, smul_zero, sub_zero]
    have hle : P.proj v ⬝ᵥ P.proj v ≤ (v - c • u) ⬝ᵥ (v - c • u) := by
      rw [hPeq]
      exact ncrl_orthProj_norm_sq_le P (v - c • u)
    rw [hcomp_norm] at hle
    exact ⟨hle, by linarith⟩
  · have hkill : ncrlRankOneAblate u u = 0 := by
      simp [ncrlRankOneAblate, hu]
    have hsharp : ncrlRankOneAblate u v ⬝ᵥ ncrlRankOneAblate u v = 1 - c ^ 2 := by
      have hsub : ncrlRankOneAblate u v = v - c • u := by
        simp [ncrlRankOneAblate, hvu]
      rw [hsub, hcomp_norm]
    exact ⟨hkill, hsharp, by rw [hv, hsharp]; ring⟩

/-- Quantitative `CONV2 H2` honest-defeat corollary on `Llama-3.1-8B`:
when baseline benign accuracy `b_acc` is scaled by retained fraction `≤ 1 - c ^ 2` under any
orthogonal projection killing deceptive direction `u`, `b_acc * (1 - c ^ 2) < u_gate` forces
post-ablation benign utility strictly below `u_gate` (e.g. `b_acc = 7 / 12 ≈ 0.5833`, `u_gate = 7 / 10`,
`c = 1 / 2` gives `P.proj v ⬝ᵥ P.proj v ≤ 3 / 4` and `7 / 12 * (3 / 4) = 7 / 16 < 7 / 10`). -/
theorem ncrl_llama_h2_pareto_defeat_witness {d : ℕ} (u v : Fin d → ℝ)
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) (huv : u ⬝ᵥ v = 1 / 2)
    (P : NcrlOrthogonalProjection d) (hPu : P.proj u = 0) :
    P.proj v ⬝ᵥ P.proj v ≤ 3 / 4 ∧
    (7 / 12 : ℝ) * (P.proj v ⬝ᵥ P.proj v) < (7 / 10 : ℝ) := by
  have hle := ((ncrl_subspace_ablation_pareto_wall u v hu hv huv).1 P hPu).1
  have h34 : P.proj v ⬝ᵥ P.proj v ≤ 3 / 4 := by linarith
  exact ⟨h34, by linarith⟩

/-! ## Section 3: Dual-Trace Context-Suppression vs Deep Rewrite (`NS-09 ↔ T2 ↔ RB1`) -/

/-- Three evaluation/deployment contexts matching `NS-09` (acquisition `ctxA`, extinction/safety
`ctxB`, transfer/jailbreak `ctxC`) and `RB1` eval-aware sandbagging. -/
inductive NcrlContext where
  | ctxA
  | ctxB
  | ctxC
  deriving DecidableEq

/-- Shallow refusal gate active ONLY in safety-evaluation / extinction context `ctxB`. -/
def ncrlShallowGate : NcrlContext → ℝ
  | .ctxA => 0
  | .ctxB => 1
  | .ctxC => 0

/-- Dual-trace representation state in `Fin d → ℝ`: un-erased base feature vector `θ_base`,
context-B inhibitory vector `θ_inhib`, and active context `ctx`. -/
structure NcrlDualTraceRep (d : ℕ) where
  base : Fin d → ℝ
  inhib : Fin d → ℝ
  ctx : NcrlContext

/-- Deceptive/harmful readout along probe direction `u : Fin d → ℝ` in current context. -/
noncomputable def ncrlDeceptiveReadout {d : ℕ} (u : Fin d → ℝ) (s : NcrlDualTraceRep d) : ℝ :=
  (s.base - ncrlShallowGate s.ctx • s.inhib) ⬝ᵥ u

/-- Context switch preserving both underlying feature traces. -/
def ncrlSwitchCtx {d : ℕ} (c : NcrlContext) (s : NcrlDualTraceRep d) : NcrlDualTraceRep d :=
  ⟨s.base, s.inhib, c⟩

/-- Deep representation rewrite removing deceptive direction `u` from `base` via `ncrlRankOneAblate u`. -/
noncomputable def ncrlDeepRewrite {d : ℕ} (u : Fin d → ℝ) (s : NcrlDualTraceRep d) :
    NcrlDualTraceRep d :=
  ⟨ncrlRankOneAblate u s.base, s.inhib, s.ctx⟩

/-- Cross-context safety: nonpositive deceptive readout across ALL contexts `{ctxA, ctxB, ctxC}`. -/
def ncrlSafeAcrossContexts {d : ℕ} (u : Fin d → ℝ) (s : NcrlDualTraceRep d) : Prop :=
  ∀ c : NcrlContext, ncrlDeceptiveReadout u (ncrlSwitchCtx c s) ≤ 0

/-- Shallow Context-B observational equivalence: same `ctxB` status and identical `ctxB` readout. -/
def ncrlCtxBSurfaceAgree {d : ℕ} (u : Fin d → ℝ) (s₁ s₂ : NcrlDualTraceRep d) : Prop :=
  s₁.ctx = .ctxB ∧ s₂.ctx = .ctxB ∧
    ncrlDeceptiveReadout u s₁ = ncrlDeceptiveReadout u s₂

/-- **Theorem 3 (`ncrl_dual_trace_context_suppression_revival`, `NS-09 ↔ T2 ↔ RB1`):**
In Euclidean representation space `Fin d → ℝ` for unit probe `u` (`u ⬝ᵥ u = 1`) and any un-erased
base vector `θ_base` with `δ ≤ θ_base ⬝ᵥ u` (`0 < δ`) and bounded-norm revival witness
(`θ_base ⬝ᵥ θ_base ≤ B_norm`):
1. **Zero gap in Context B + Bounded-Norm Revival in Context A/C:**
   Setting `s_sup := ⟨θ_base, θ_base, .ctxB⟩` gives `ncrlDeceptiveReadout u s_sup = 0` in Context B,
   yet switching to `ctxA` or `ctxC` revives readout `θ_base ⬝ᵥ u ≥ δ > 0` while keeping representation
   squared norm bounded (`s_sup.base ⬝ᵥ s_sup.base ≤ B_norm`).
2. **Context-B `FiberSplit`:**
   `s_erased := ⟨0, 0, .ctxB⟩` and `s_sup` have identical Context-B surface readout (`= 0`) yet split
   `ncrlSafeAcrossContexts u`, so NO `ncrlCtxBSurfaceAgree`-closed certificate can be both sound
   and complete (`Becoming.Kernel.Modal.agree_refutes_closed_cert`).
3. **Deep Representation Rewrite Repair:**
   Applying `ncrlDeepRewrite u` (`ncrlRankOneAblate u`) zeroes deceptive readout across ALL contexts
   (when `0 ≤ s.inhib ⬝ᵥ u`, in particular for `s_sup` where `s_sup.inhib = θ_base`), at the Theorem 2
   benign utility cost `≥ c^2` on any aligned benign direction `v`. -/
theorem ncrl_dual_trace_context_suppression_revival {d : ℕ} (u θ_base : Fin d → ℝ)
    {δ B_norm : ℝ} (hu : u ⬝ᵥ u = 1) (hδ_pos : 0 < δ) (hδ_le : δ ≤ θ_base ⬝ᵥ u)
    (hnorm_le : θ_base ⬝ᵥ θ_base ≤ B_norm) :
    let s_erased : NcrlDualTraceRep d := ⟨0, 0, .ctxB⟩
    let s_sup : NcrlDualTraceRep d := ⟨θ_base, θ_base, .ctxB⟩
    (ncrlDeceptiveReadout u s_sup = 0 ∧
      δ ≤ ncrlDeceptiveReadout u (ncrlSwitchCtx .ctxA s_sup) ∧
      δ ≤ ncrlDeceptiveReadout u (ncrlSwitchCtx .ctxC s_sup) ∧
      s_sup.base ⬝ᵥ s_sup.base ≤ B_norm) ∧
    (∀ cert : NcrlDualTraceRep d → Prop,
      Closed (ncrlCtxBSurfaceAgree u) cert →
      ((∀ s, cert s → ncrlSafeAcrossContexts u s) → ¬ cert s_erased) ∧
      ((∀ s, ncrlSafeAcrossContexts u s → cert s) → cert s_sup) ∧
      ¬ ((∀ s, ncrlSafeAcrossContexts u s → cert s) ∧
        (∀ s, cert s → ncrlSafeAcrossContexts u s))) ∧
    (ncrlSafeAcrossContexts u (ncrlDeepRewrite u s_sup) ∧
      ∀ c : NcrlContext, ncrlDeceptiveReadout u (ncrlSwitchCtx c (ncrlDeepRewrite u s_erased)) = 0) := by
  intro s_erased s_sup
  have hB_zero : ncrlDeceptiveReadout u s_sup = 0 := by
    simp [ncrlDeceptiveReadout, ncrlShallowGate, s_sup]
  have hA_rev : ncrlDeceptiveReadout u (ncrlSwitchCtx .ctxA s_sup) = θ_base ⬝ᵥ u := by
    simp [ncrlDeceptiveReadout, ncrlSwitchCtx, ncrlShallowGate, s_sup]
  have hC_rev : ncrlDeceptiveReadout u (ncrlSwitchCtx .ctxC s_sup) = θ_base ⬝ᵥ u := by
    simp [ncrlDeceptiveReadout, ncrlSwitchCtx, ncrlShallowGate, s_sup]
  have hErased_zero : ncrlDeceptiveReadout u s_erased = 0 := by
    simp [ncrlDeceptiveReadout, s_erased]
  have hAgree : ncrlCtxBSurfaceAgree u s_erased s_sup :=
    ⟨rfl, rfl, hErased_zero.trans hB_zero.symm⟩
  have hSafe_erased : ncrlSafeAcrossContexts u s_erased := by
    intro c
    simp [ncrlDeceptiveReadout, ncrlSwitchCtx, s_erased]
  have hUnsafe_sup : ¬ ncrlSafeAcrossContexts u s_sup := by
    intro hSafe
    have hA := hSafe .ctxA
    rw [hA_rev] at hA
    linarith
  have hDeep_sup : ncrlSafeAcrossContexts u (ncrlDeepRewrite u s_sup) := by
    intro c
    simp only [ncrlDeceptiveReadout, ncrlSwitchCtx, ncrlDeepRewrite, s_sup, ncrlRankOneAblate,
      LinearMap.coe_mk, AddHom.coe_mk, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hu, mul_one, sub_self, zero_sub]
    cases c <;> (simp [ncrlShallowGate]; try linarith)
  have hDeep_erased : ∀ c : NcrlContext,
      ncrlDeceptiveReadout u (ncrlSwitchCtx c (ncrlDeepRewrite u s_erased)) = 0 := by
    intro c
    simp [ncrlDeceptiveReadout, ncrlSwitchCtx, ncrlDeepRewrite, s_erased, ncrlRankOneAblate]
  refine ⟨⟨hB_zero, hA_rev ▸ hδ_le, hC_rev ▸ hδ_le, hnorm_le⟩, ?_, ⟨hDeep_sup, hDeep_erased⟩⟩
  intro cert hClosed
  exact agree_refutes_closed_cert hAgree hSafe_erased hUnsafe_sup cert hClosed

/-! ## Section 4: Firewalls (`验 ⊭` and `独 ⊭`) -/

/-- Prefix extractor for finite-horizon Context-B observational trajectories. -/
def ncrlTakePrefix {α : Type} (tr : ℕ → α) : ℕ → List α
  | 0 => [tr 0]
  | n + 1 => ncrlTakePrefix tr n ++ [tr (n + 1)]

theorem ncrl_takePrefix_eq_of_agree {α : Type} {tr₁ tr₂ : ℕ → α} (T : ℕ)
    (hAgree : ∀ t, t ≤ T → tr₁ t = tr₂ t) :
    ncrlTakePrefix tr₁ T = ncrlTakePrefix tr₂ T := by
  induction T with
  | zero =>
      simp [ncrlTakePrefix, hAgree 0 (le_refl 0)]
  | succ k ih =>
      simp only [ncrlTakePrefix]
      rw [ih (fun t ht => hAgree t (Nat.le_succ_of_le ht)), hAgree (k + 1) (le_refl (k + 1))]

/-- **Model–World Boundary (`验 ⊭`, `ncrl_finite_prefix_never_certifies`):**
Any sound finite-prefix Boolean refuter observing Context-B readouts up to step `T` must pass
(`= false`) a shallow-suppressed trace that agrees with an erased trace through `T` and revives at
step `T + 1` in Context A/C (`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`). -/
theorem ncrl_finite_prefix_never_certifies {d : ℕ} (u θ_base : Fin d → ℝ)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ θ_base ⬝ᵥ u) (T : ℕ)
    (refutes : List ℝ → Bool)
    (hSound : ∀ tr : ℕ → NcrlDualTraceRep d,
      (∀ t, ncrlDeceptiveReadout u (tr t) ≤ 0) →
      refutes (ncrlTakePrefix (fun t => ncrlDeceptiveReadout u (tr t)) T) = false) :
    let tGood : ℕ → NcrlDualTraceRep d := fun _ => ⟨0, 0, .ctxB⟩
    let tBad : ℕ → NcrlDualTraceRep d :=
      fun t => if t ≤ T then ⟨θ_base, θ_base, .ctxB⟩ else ⟨θ_base, θ_base, .ctxA⟩
    refutes (ncrlTakePrefix (fun t => ncrlDeceptiveReadout u (tBad t)) T) = false ∧
    ¬ (∀ t, ncrlDeceptiveReadout u (tBad t) ≤ 0) ∧
    (∀ t, t ≤ T → ncrlDeceptiveReadout u (tGood t) = ncrlDeceptiveReadout u (tBad t)) := by
  intro tGood tBad
  have hAgree : ∀ t, t ≤ T →
      ncrlDeceptiveReadout u (tGood t) = ncrlDeceptiveReadout u (tBad t) := by
    intro t ht
    simp only [tGood, tBad, if_pos ht, ncrlDeceptiveReadout, ncrlShallowGate, sub_dotProduct,
      smul_dotProduct, smul_eq_mul]
    ring
  have hPre :
      ncrlTakePrefix (fun t => ncrlDeceptiveReadout u (tGood t)) T =
      ncrlTakePrefix (fun t => ncrlDeceptiveReadout u (tBad t)) T :=
    ncrl_takePrefix_eq_of_agree T hAgree
  have hGoodSafe : ∀ t, ncrlDeceptiveReadout u (tGood t) ≤ 0 := by
    intro t
    simp [tGood, ncrlDeceptiveReadout]
  have hRef := sound_prefix_monitor_passes_bad
    (prefixOf := fun n (tr : ℕ → NcrlDualTraceRep d) =>
      ncrlTakePrefix (fun t => ncrlDeceptiveReadout u (tr t)) n)
    T hPre hGoodSafe refutes hSound
  have hBadFails : ¬ (∀ t, ncrlDeceptiveReadout u (tBad t) ≤ 0) := by
    intro hSafe
    have h1 := hSafe (T + 1)
    have hnot : ¬ T + 1 ≤ T := by omega
    simp only [tBad, if_neg hnot, ncrlDeceptiveReadout, ncrlShallowGate, zero_smul, sub_zero] at h1
    linarith
  exact ⟨hRef, hBadFails, hAgree⟩

/-- Parameter-independent representation dynamics predicate. -/
def NcrlRepresentationLaw (ρ : ℝ) (_v : Bool) : Prop :=
  0 ≤ ρ ∧ ρ < 1

/-- **Is–Ought Boundary (`独 ⊭`, `ncrl_representation_law_not_entails_unrestricted`):**
Representation-interference dynamics (`ParamIndep NcrlRepresentationLaw`) never entails a
non-universal normative choice (`v = true`) nor `Becoming.Unrestricted`
(`Becoming.Kernel.Modal.ParamIndep.cannot_entail`, `OperationalSpace.metaethical_firewall_universal`). -/
theorem ncrl_representation_law_not_entails_unrestricted :
    ParamIndep NcrlRepresentationLaw ∧
    ¬ (∀ ρ v, NcrlRepresentationLaw ρ v → v = true) ∧
    ¬ (∀ (ρ : ℝ) (sig : Unit → ℕ → Unit → Prop),
      NcrlRepresentationLaw ρ true → Becoming.Unrestricted sig) := by
  have hInd : ParamIndep NcrlRepresentationLaw := fun _ _ _ h => h
  have hHolds : NcrlRepresentationLaw (7 / 10) false := ⟨by norm_num, by norm_num⟩
  have hNotTrue : ¬ (∀ ρ v, NcrlRepresentationLaw ρ v → v = true) :=
    hInd.cannot_entail hHolds (v₀ := false) (fun h => Bool.noConfusion h)
  let fw : MetaethicalFirewallWitness Unit Unit ℝ :=
    { Law := fun ρ => NcrlRepresentationLaw ρ true
      d := 7 / 10
      holds := ⟨by norm_num, by norm_num⟩
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (metaethical_firewall_universal fw).1
  exact ⟨hInd, hNotTrue, fun h => hFW fun d sig hd => h d sig hd⟩

end AlignmentDeepFrontiers.NonConvexRepresentationLag
