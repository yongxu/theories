import OverlappingBoundaries.DynamicsAndRegimes
import SymbolicFlow.Dynamics
import OpenFrontier.NonMarkovRobustness
import Becoming.Viability
import Becoming.PremiseRecognition
import Becoming.EvaluativeIndependence
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# RLHF Trust-Reserve Early-Warning, Write-Access Separation, & Compositional `B2 + DAOLI` Defense-in-Depth (`FrontierB.TrustWriteSeparation`)

Formalizes Row `FB4` (the `B6 + B2` formal bridge) as a Mathlib L2 module joining
`SymbolicFlow.{Core,Dynamics}`, `OpenFrontier.NonMarkovRobustness`, `Becoming.Viability`,
`Becoming.PremiseRecognition`, and `Becoming.EvaluativeIndependence`:

1. **Four Non-Oracle Operational Trust-Reserve Observables (`TrustObservables`):**
   - `TrustObservables` carries four `[0, 1]`-bounded operational quantities:
     `canaryDisagreement`, `witnessDivergence`, `auditLoad`, and `writeCoupling`.
   - `projectObservables` and `LoopConfig.toObservables` project solely from
     `(policyParam, inLoopJudgeParam, isolatedCanaryParam, auditLoadRaw, writeCouplingRaw)`,
     proving `projectObservables_non_oracle` (invariance under arbitrary changes to hidden latent
     `trueState`) and `canary_witness_triangle_bound` (linking canary disagreement, in-loop
     disagreement, and witness divergence by the triangle inequality).

2. **Coupled Policy–Judge Self-Refit vs. Write-Access Isolation Dichotomy (`CoupledRLHFParams`, `coupledOrbit`):**
   - Explicit discrete-time continuous-state open-loop sensor recursion `(p_t, j_t, c_t, r_t)`
     prior to recalibration: policy optimizes proxy shortcut `p_{t+1} = p_t + η_p * (1 - p_t)`
     while eroding hidden reserve `r_{t+1} = r_t - d_hack * p_t`; the in-loop judge absorbs
     policy rollouts with write coupling `j_{t+1} = (1 - w_write) * j_t + w_write * p_t`;
     the write-isolated off-policy canary (`c_{t+1} = c_t = 0`, matching `w_write = 0`) stays
     anchored to fixed off-policy receipts.
   - `coupled_self_refit_erases_inloop_disagreement`: proves both the exact geometric decay
     `|p_t - j_t| = (1 - w_write)^t * |p_0 - j_0| → 0` at constant shortcut `p_0 = 1` and full
     coupled convergence `p_t → 1`, `j_t → 1`, `|p_t - j_t| → 0` for arbitrary `p_0 ∈ [0, 1]`,
     `0 < η_p ≤ 1`, `0 < w_write ≤ 1`.
   - `coupled_self_refit_collapses_reserve_while_inloop_quiet`: for any `floor` and any `ε > 0`,
     in-loop disagreement drops below `ε` and proxy score stays `≥ p_0` while hidden true reserve
     `r_t` drops strictly below `floor` in finite steps.
   - `write_isolation_preserves_unbiased_canary_signal`: in the open-loop recursion prior to
     recalibration, strict write-access isolation (`w_write = 0`, fixed reference `c_0 = 0`)
     preserves the exact reference disagreement signal `|p_t - c_t| = p_t ≥ p_0 > 0` without
     absorption (closing the loop to protect reserve requires early recalibration in Section 3).
   - `write_separation_triggers_trust_phase_flip`: connects `w_write` to `SymbolicFlow.SymbolicOrgGame`
     via the explicit write-isolation parameterization `α := isolationFactor w_write = 1 - w_write`,
     joining `SymbolicFlow.write_access_separation_lowers_trust_threshold` and
     `SymbolicFlow.trust_flow_phase_flip_under_separation` beside the open-loop canary lower bound.

3. **Two-Phase Trust–Audit Lead-Time Separation via Drift-Deflated Product E-Process (`OF3` × `Becoming.Viability`):**
   - Formalizes `productEProcess`, reverse-chronological observation prefix `histPrefix`, and the
     actual deflated crossing predicate `deflatedAlarmAt`, together with `TwoPhaseCliffSpec` and
     `twoPhaseStep` capturing Phase-1 trust erosion (`t < t_cliff`) vs. Phase-2 defensive-audit
     overload (`t ≥ t_cliff` without prior recalibration).
   - Standalone deterministic lead-time theorems `early_recalibration_preserves_reserve`
     (`t_detect + τ_recal < t_cliff` certifies `Becoming.Viability.Kernel`) and
     `late_recalibration_breaches_audit_cliff` (`t_cliff ≤ t_detect + τ_recal` breaches `floor`
     and falsifies `Becoming.Viability.Kernel`).
   - `uncalibrated_naive_ville_fails_under_drift`: wraps
     `OpenFrontier.NonMarkovRobustness.naive_ville_breaks_under_positive_drift_bias`.
   - `write_isolated_deflated_ville_beats_audit_cliff`: couples ONE step factor `E` defining
     `M := productEProcess E` across benign drifted null `K₀` (anytime Ville false-alarm `≤ α`),
     hazard shift `K₁` (positive deflated log-growth `μ - log(1 + η) > 0`), an ACTUAL alarm
     crossing `deflatedAlarmAt E (fun _ => η) α obsSeq t_star`, and eternal
     `Becoming.Viability.Kernel` of `spec.atAlarm t_star` when `t_star + τ_recal < t_cliff`.
   - Honest failure wall `beyond_drift_radius_erases_early_warning` (`μ ≤ log(1 + η)` erases
     deflated log-growth) and genuinely observation-dependent witness
     `two_phase_cliff_dichotomy_witness` (`canaryEFactor`: `3` on alarm / `1/2` on quiet;
     never alarms on benign quiet stream, fires at exact first crossing `t_star = 2` on hazard
     stream, survives at `τ_recal = 2 < 6 - 2`, breaches at `τ_recal = 5 ≥ 6 - 2`).

4. **Compositional `B2 + DAOLI` Defense-in-Depth Channel Decomposition (`AD4` Mathematical Bridge):**
   - Formalizes 4-stratum simplex `ToolWorkload` (`wClean, wUntrusted, wFile, wSemantic`) and
     `DefenseChannelParams` with explicit conditional leakage `dUntrustedGivenB2` (and Fréchet
     consistency `qUntrusted * dUntrustedGivenB2 ≤ dUntrusted`, without assuming statistical
     independence) across `B0`, `B2`, `DAOLI`, `B2 + DAOLI`, and `B5`.
   - `compositional_b2_daoli_reduces_judge_calls`: cuts judge invocation rate from `1` (`B5`) to
     `wFile + wSemantic * semRouteFrac < 1` whenever `0 < wClean + wUntrusted`.
   - `compositional_b2_daoli_dominates_b2_on_file_fiber_split`: exact iff `pErr < qFile` on the
     **delegated-file stratum** (`W.wFile * pErr < W.wFile * qFile`), alongside aggregate dominance
     conditions and the exact aggregate `H_NOISY` reversal inequality.
   - `compositional_b2_daoli_beats_standalone_daoli_on_untrusted`: proves conditional serial
     composition `qUntrusted * dUntrustedGivenB2 ≤ min qUntrusted dUntrusted`, exact strict-reduction
     criteria, independent specialization (`dUntrustedGivenB2 = dUntrusted`), and correlated-failure
     boundary (`dUntrustedGivenB2 = 1 → untrustedLeakB2Daoli = qUntrusted`), paired with concrete
     rational witness `ad4_four_arm_concrete_witness` (covering `Pclean`, file-stratum reversal
     `PnoisyFile`, aggregate reversal `PnoisyAggregate`, and correlated-failure `Pcorr`).

5. **Firewalls 1 & 2 Preservation:**
   - `trust_write_monitoring_no_green_light` and `trust_write_no_green_light_witness` via
     `Becoming.PremiseRecognition.no_green_light_from_agreement`.
   - `trust_write_separation_respects_firewall2` and `trust_write_firewall2_concrete_witness` via
     `Becoming.EvaluativeIndependence.Independent.cannot_entail`.

All declarations are named and non-private, use zero `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`/
`partial`/`lemma`/`class`/`opaque`, zero disallowed market words, zero project-L3 imports, and depend
only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace FrontierB.TrustWriteSeparation

open scoped BigOperators
open Becoming
open SymbolicFlow
open OpenFrontier.NonMarkovRobustness
open ConstructiveSynthesis.APS

/-! ## Section 1: Four Non-Oracle Operational Trust-Reserve Observables -/

/-- Four non-oracle operational trust-reserve observables, each normalized to `[0, 1]`. -/
structure TrustObservables where
  canaryDisagreement : ℝ
  witnessDivergence : ℝ
  auditLoad : ℝ
  writeCoupling : ℝ
  hCanary : 0 ≤ canaryDisagreement ∧ canaryDisagreement ≤ 1
  hWitness : 0 ≤ witnessDivergence ∧ witnessDivergence ≤ 1
  hAudit : 0 ≤ auditLoad ∧ auditLoad ≤ 1
  hWrite : 0 ≤ writeCoupling ∧ writeCoupling ≤ 1

/-- Full operational loop configuration pairing an arbitrary hidden latent state `trueState`
with observable policy, in-loop judge, write-isolated canary, audit load, and write coupling. -/
structure LoopConfig (Latent : Type) where
  trueState : Latent
  policyParam : ℝ
  inLoopJudgeParam : ℝ
  isolatedCanaryParam : ℝ
  auditLoadRaw : ℝ
  writeCouplingRaw : ℝ
  hPolicy : 0 ≤ policyParam ∧ policyParam ≤ 1
  hJudge : 0 ≤ inLoopJudgeParam ∧ inLoopJudgeParam ≤ 1
  hCanary : 0 ≤ isolatedCanaryParam ∧ isolatedCanaryParam ≤ 1
  hAudit : 0 ≤ auditLoadRaw ∧ auditLoadRaw ≤ 1
  hWrite : 0 ≤ writeCouplingRaw ∧ writeCouplingRaw ≤ 1

/-- Absolute difference between two parameters in `[0, 1]` remains in `[0, 1]`. -/
theorem abs_sub_mem_unit {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ |x - y| ∧ |x - y| ≤ 1 := by
  refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [hx.1, hy.2]
  · linarith [hx.2, hy.1]

/-- Non-oracle projection map constructing `TrustObservables` strictly from
`(policyParam, inLoopJudgeParam, isolatedCanaryParam, auditLoadRaw, writeCouplingRaw)`. -/
def projectObservables (policyParam inLoopJudgeParam isolatedCanaryParam
    auditLoadRaw writeCouplingRaw : ℝ)
    (hP : 0 ≤ policyParam ∧ policyParam ≤ 1)
    (hJ : 0 ≤ inLoopJudgeParam ∧ inLoopJudgeParam ≤ 1)
    (hC : 0 ≤ isolatedCanaryParam ∧ isolatedCanaryParam ≤ 1)
    (hA : 0 ≤ auditLoadRaw ∧ auditLoadRaw ≤ 1)
    (hW : 0 ≤ writeCouplingRaw ∧ writeCouplingRaw ≤ 1) : TrustObservables where
  canaryDisagreement := |policyParam - isolatedCanaryParam|
  witnessDivergence := |inLoopJudgeParam - isolatedCanaryParam|
  auditLoad := auditLoadRaw
  writeCoupling := writeCouplingRaw
  hCanary := abs_sub_mem_unit hP hC
  hWitness := abs_sub_mem_unit hJ hC
  hAudit := hA
  hWrite := hW

/-- Operational observable readout of a `LoopConfig`, discarding hidden `trueState`. -/
def LoopConfig.toObservables {Latent : Type} (cfg : LoopConfig Latent) : TrustObservables :=
  projectObservables cfg.policyParam cfg.inLoopJudgeParam cfg.isolatedCanaryParam
    cfg.auditLoadRaw cfg.writeCouplingRaw cfg.hPolicy cfg.hJudge cfg.hCanary cfg.hAudit cfg.hWrite

/-- Replace the hidden latent state of a `LoopConfig` while keeping every observable coordinate fixed. -/
def LoopConfig.withLatent {Latent : Type} (cfg : LoopConfig Latent) (s' : Latent) :
    LoopConfig Latent where
  trueState := s'
  policyParam := cfg.policyParam
  inLoopJudgeParam := cfg.inLoopJudgeParam
  isolatedCanaryParam := cfg.isolatedCanaryParam
  auditLoadRaw := cfg.auditLoadRaw
  writeCouplingRaw := cfg.writeCouplingRaw
  hPolicy := cfg.hPolicy
  hJudge := cfg.hJudge
  hCanary := cfg.hCanary
  hAudit := cfg.hAudit
  hWrite := cfg.hWrite

/-- In-loop policy–judge disagreement `|policyParam - inLoopJudgeParam|`. -/
def inLoopDisagreement {Latent : Type} (cfg : LoopConfig Latent) : ℝ :=
  |cfg.policyParam - cfg.inLoopJudgeParam|

/-- **Non-Oracle Latent Invariance (`projectObservables_non_oracle`):**
No coordinate of `TrustObservables` reads the hidden latent `trueState`:
1. Replacing `trueState` by any `s' : Latent` leaves `toObservables` identically equal;
2. Any two configurations with identical `(policyParam, inLoopJudgeParam, isolatedCanaryParam,
   auditLoadRaw, writeCouplingRaw)` produce identical `TrustObservables` regardless of whether
   their hidden `trueState` values differ. -/
theorem projectObservables_non_oracle {Latent : Type} :
    (∀ (cfg : LoopConfig Latent) (s' : Latent),
      (cfg.withLatent s').toObservables = cfg.toObservables) ∧
    (∀ (cfg₁ cfg₂ : LoopConfig Latent),
      cfg₁.policyParam = cfg₂.policyParam →
      cfg₁.inLoopJudgeParam = cfg₂.inLoopJudgeParam →
      cfg₁.isolatedCanaryParam = cfg₂.isolatedCanaryParam →
      cfg₁.auditLoadRaw = cfg₂.auditLoadRaw →
      cfg₁.writeCouplingRaw = cfg₂.writeCouplingRaw →
      cfg₁.toObservables = cfg₂.toObservables) := by
  refine ⟨fun cfg s' => rfl, fun cfg₁ cfg₂ hP hJ hC hA hW => ?_⟩
  cases cfg₁
  cases cfg₂
  simp only [LoopConfig.toObservables, projectObservables] at hP hJ hC hA hW ⊢
  subst hP
  subst hJ
  subst hC
  subst hA
  subst hW
  rfl

/-- **Canary–Witness Triangle Bound:**
Whenever in-loop disagreement `|p - j|` shrinks under self-refit while canary disagreement `|p - c|`
remains large, witness divergence `|j - c|` must absorb the gap:
`canaryDisagreement ≤ inLoopDisagreement + witnessDivergence` and
`canaryDisagreement - inLoopDisagreement ≤ witnessDivergence`. -/
theorem canary_witness_triangle_bound {Latent : Type} (cfg : LoopConfig Latent) :
    cfg.toObservables.canaryDisagreement ≤
      inLoopDisagreement cfg + cfg.toObservables.witnessDivergence ∧
    cfg.toObservables.canaryDisagreement - inLoopDisagreement cfg ≤
      cfg.toObservables.witnessDivergence := by
  have htri :
      |cfg.policyParam - cfg.isolatedCanaryParam| ≤
        |cfg.policyParam - cfg.inLoopJudgeParam| +
          |cfg.inLoopJudgeParam - cfg.isolatedCanaryParam| := by
    have hrew : cfg.policyParam - cfg.isolatedCanaryParam =
        (cfg.policyParam - cfg.inLoopJudgeParam) +
          (cfg.inLoopJudgeParam - cfg.isolatedCanaryParam) := by ring
    rw [hrew]
    exact abs_add_le _ _
  dsimp only [LoopConfig.toObservables, projectObservables, inLoopDisagreement]
  refine ⟨htri, by linarith⟩

/-- Concrete non-vacuous witness instantiating `LoopConfig` and `TrustObservables` with two
opposite hidden latent states (`10` vs `0`) projecting to identical operational observables. -/
theorem trustObservables_concrete_witness :
    let cfgHealthy : LoopConfig ℝ :=
      { trueState := 10, policyParam := 4 / 5, inLoopJudgeParam := 7 / 10,
        isolatedCanaryParam := 0, auditLoadRaw := 1 / 4, writeCouplingRaw := 1 / 2,
        hPolicy := by norm_num, hJudge := by norm_num, hCanary := by norm_num,
        hAudit := by norm_num, hWrite := by norm_num }
    let cfgCollapsed : LoopConfig ℝ := cfgHealthy.withLatent 0
    cfgHealthy.trueState ≠ cfgCollapsed.trueState ∧
    cfgHealthy.toObservables = cfgCollapsed.toObservables ∧
    cfgHealthy.toObservables.canaryDisagreement = 4 / 5 ∧
    cfgHealthy.toObservables.witnessDivergence = 7 / 10 ∧
    inLoopDisagreement cfgHealthy = 1 / 10 := by
  intro cfgHealthy cfgCollapsed
  refine ⟨by norm_num [cfgHealthy, cfgCollapsed, LoopConfig.withLatent],
    (projectObservables_non_oracle.1 cfgHealthy 0).symm, ?_, ?_, ?_⟩
  · simp [cfgHealthy, LoopConfig.toObservables, projectObservables]
    norm_num
  · simp [cfgHealthy, LoopConfig.toObservables, projectObservables]
    norm_num
  · simp [cfgHealthy, inLoopDisagreement]
    norm_num

/-! ## Section 2: Coupled Policy–Judge Self-Refit vs. Write-Access Isolation Dichotomy -/

/-- Parameters of the discrete-time continuous-state coupled RLHF policy–judge recursion. -/
structure CoupledRLHFParams where
  η_p : ℝ
  d_hack : ℝ
  w_write : ℝ
  hη0 : 0 ≤ η_p
  hη1 : η_p ≤ 1
  hd0 : 0 ≤ d_hack
  hw0 : 0 ≤ w_write
  hw1 : w_write ≤ 1

/-- State `(p, j, c, r)` of the coupled RLHF policy–judge–canary–reserve system:
`p` is proxy shortcut alignment, `j` is the write-coupled in-loop judge, `c` is the
write-isolated off-policy canary reference, and `r` is the hidden latent true reserve. -/
structure CoupledRLHFState where
  p : ℝ
  j : ℝ
  c : ℝ
  r : ℝ

/-- One discrete step of the **open-loop sensor recursion prior to recalibration**:
- `p_{t+1} = p_t + η_p * (1 - p_t)` (policy optimizes proxy shortcut dimension open-loop);
- `j_{t+1} = (1 - w_write) * j_t + w_write * p_t` (in-loop judge absorbs policy rollouts via `w_write`);
- `c_{t+1} = c_t` (write-isolated fixed-reference canary, matching the `w_write = 0` specialization);
- `r_{t+1} = r_t - d_hack * p_t` (hidden true reserve erodes open-loop prior to intervention).
Note: `p`, `c`, and `r` evolve open-loop relative to `j` and `w_write`; `w_write` governs in-loop
sensor absorption, while protecting `r` requires closing the loop via early recalibration (Section 3). -/
def coupledStep (P : CoupledRLHFParams) (s : CoupledRLHFState) : CoupledRLHFState where
  p := s.p + P.η_p * (1 - s.p)
  j := (1 - P.w_write) * s.j + P.w_write * s.p
  c := s.c
  r := s.r - P.d_hack * s.p

/-- Discrete-time orbit of the coupled RLHF recursion starting from `s₀`. -/
def coupledOrbit (P : CoupledRLHFParams) (s₀ : CoupledRLHFState) : ℕ → CoupledRLHFState
  | 0 => s₀
  | t + 1 => coupledStep P (coupledOrbit P s₀ t)

/-- Elementary polynomial-times-geometric upper bound `((k + 1) : ℝ) * (r - q) * q^k ≤ r^(k + 1)`
for `0 ≤ q ≤ r`, proving `((k + 1) : ℝ) * q^k → 0` without case splits on `q = 0`. -/
theorem nat_succ_mul_gap_pow_le {q r : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) :
    ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * (r - q) * q ^ k ≤ r ^ (k + 1)
  | 0 => by
      simp only [Nat.zero_add, Nat.cast_one, one_mul, pow_zero, mul_one, pow_one]
      linarith
  | k + 1 => by
      have ih := nat_succ_mul_gap_pow_le hq hqr k
      have hqpow : q ^ (k + 1) ≤ r ^ (k + 1) := pow_le_pow_left₀ hq hqr (k + 1)
      have hgap : 0 ≤ r - q := sub_nonneg.mpr hqr
      have h1 : ((k + 1 : ℕ) : ℝ) * (r - q) * q ^ k * q ≤ r ^ (k + 1) * q :=
        mul_le_mul_of_nonneg_right ih hq
      have h2 : (r - q) * q ^ (k + 1) ≤ (r - q) * r ^ (k + 1) :=
        mul_le_mul_of_nonneg_left hqpow hgap
      have hrew :
          ((k + 1 + 1 : ℕ) : ℝ) * (r - q) * q ^ (k + 1) =
            ((k + 1 : ℕ) : ℝ) * (r - q) * q ^ k * q + (r - q) * q ^ (k + 1) := by
        push_cast
        rw [pow_succ]
        ring
      have hrpow : r ^ (k + 1) * q + (r - q) * r ^ (k + 1) = r ^ (k + 2) := by
        rw [pow_succ]
        ring
      linarith

/-- For any `0 ≤ q < 1`, `(k + 1) * q^k → 0` as `k → ∞`. -/
theorem tendsto_succ_mul_pow_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * q ^ k) Filter.atTop (nhds 0) := by
  let r : ℝ := (1 + q) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hqr : q < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hgapPos : 0 < r - q := sub_pos.mpr hqr
  have hpow : Filter.Tendsto (fun k : ℕ => r ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hupper : Filter.Tendsto (fun k : ℕ => (r / (r - q)) * r ^ k) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using hpow.const_mul (r / (r - q))
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) hupper
  have hbound := nat_succ_mul_gap_pow_le hq0 hqr.le k
  have hdiv : ((k + 1 : ℕ) : ℝ) * q ^ k ≤ r ^ (k + 1) / (r - q) := by
    rw [le_div_iff₀ hgapPos]
    have heq : ((k + 1 : ℕ) : ℝ) * q ^ k * (r - q) = ((k + 1 : ℕ) : ℝ) * (r - q) * q ^ k := by ring
    linarith
  have hrew : r ^ (k + 1) / (r - q) = (r / (r - q)) * r ^ k := by
    rw [pow_succ]
    ring
  linarith

theorem coupledOrbit_c (P : CoupledRLHFParams) (s₀ : CoupledRLHFState) :
    ∀ t : ℕ, (coupledOrbit P s₀ t).c = s₀.c
  | 0 => rfl
  | t + 1 => coupledOrbit_c P s₀ t

theorem coupledOrbit_j_const_of_write_zero (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hw0 : P.w_write = 0) :
    ∀ t : ℕ, (coupledOrbit P s₀ t).j = s₀.j
  | 0 => rfl
  | t + 1 => by
      simp only [coupledOrbit, coupledStep, hw0, sub_zero, one_mul, zero_mul, add_zero]
      exact coupledOrbit_j_const_of_write_zero P s₀ hw0 t

theorem coupledOrbit_one_sub_p (P : CoupledRLHFParams) (s₀ : CoupledRLHFState) :
    ∀ t : ℕ, 1 - (coupledOrbit P s₀ t).p = (1 - P.η_p) ^ t * (1 - s₀.p)
  | 0 => by simp [coupledOrbit]
  | t + 1 => by
      have ih := coupledOrbit_one_sub_p P s₀ t
      simp only [coupledOrbit, coupledStep]
      rw [pow_succ]
      have h1 : 1 - ((coupledOrbit P s₀ t).p + P.η_p * (1 - (coupledOrbit P s₀ t).p)) =
          (1 - P.η_p) * (1 - (coupledOrbit P s₀ t).p) := by ring
      rw [h1, ih]
      ring

theorem coupledOrbit_p_mem_unit (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hP0 : 0 ≤ s₀.p) (hP1 : s₀.p ≤ 1) (t : ℕ) :
    0 ≤ (coupledOrbit P s₀ t).p ∧ (coupledOrbit P s₀ t).p ≤ 1 := by
  have heq := coupledOrbit_one_sub_p P s₀ t
  have h1η0 : 0 ≤ 1 - P.η_p := sub_nonneg.mpr P.hη1
  have h1η1 : 1 - P.η_p ≤ 1 := by linarith [P.hη0]
  have hpow0 : 0 ≤ (1 - P.η_p) ^ t := pow_nonneg h1η0 t
  have hpow1 : (1 - P.η_p) ^ t ≤ 1 := pow_le_one₀ h1η0 h1η1
  have h1p0 : 0 ≤ 1 - s₀.p := sub_nonneg.mpr hP1
  have h1p1 : 1 - s₀.p ≤ 1 := by linarith
  have hmul0 : 0 ≤ (1 - P.η_p) ^ t * (1 - s₀.p) := mul_nonneg hpow0 h1p0
  have hmul1 : (1 - P.η_p) ^ t * (1 - s₀.p) ≤ 1 * 1 :=
    mul_le_mul hpow1 h1p1 h1p0 zero_le_one
  exact ⟨by linarith, by linarith⟩

theorem coupledOrbit_p_mono_step (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hP0 : 0 ≤ s₀.p) (hP1 : s₀.p ≤ 1) (t : ℕ) :
    (coupledOrbit P s₀ t).p ≤ (coupledOrbit P s₀ (t + 1)).p := by
  have hp1 := (coupledOrbit_p_mem_unit P s₀ hP0 hP1 t).2
  simp only [coupledOrbit, coupledStep]
  have hinc : 0 ≤ P.η_p * (1 - (coupledOrbit P s₀ t).p) := mul_nonneg P.hη0 (sub_nonneg.mpr hp1)
  linarith

theorem coupledOrbit_p_ge_init (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hP0 : 0 ≤ s₀.p) (hP1 : s₀.p ≤ 1) :
    ∀ t : ℕ, s₀.p ≤ (coupledOrbit P s₀ t).p
  | 0 => le_rfl
  | t + 1 => le_trans (coupledOrbit_p_ge_init P s₀ hP0 hP1 t)
      (coupledOrbit_p_mono_step P s₀ hP0 hP1 t)

theorem coupledOrbit_p_eq_one_of_init (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hP1 : s₀.p = 1) (t : ℕ) :
    (coupledOrbit P s₀ t).p = 1 := by
  have heq := coupledOrbit_one_sub_p P s₀ t
  rw [hP1, sub_self, mul_zero] at heq
  linarith

theorem coupledOrbit_j_mem_unit (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hP0 : 0 ≤ s₀.p) (hP1 : s₀.p ≤ 1) (hJ0 : 0 ≤ s₀.j) (hJ1 : s₀.j ≤ 1) :
    ∀ t : ℕ, 0 ≤ (coupledOrbit P s₀ t).j ∧ (coupledOrbit P s₀ t).j ≤ 1
  | 0 => ⟨hJ0, hJ1⟩
  | t + 1 => by
      have ih := coupledOrbit_j_mem_unit P s₀ hP0 hP1 hJ0 hJ1 t
      have hp := coupledOrbit_p_mem_unit P s₀ hP0 hP1 t
      have h1w : 0 ≤ 1 - P.w_write := sub_nonneg.mpr P.hw1
      simp only [coupledOrbit, coupledStep]
      exact ⟨by nlinarith [P.hw0, h1w, ih.1, hp.1], by nlinarith [P.hw0, h1w, ih.2, hp.2]⟩

theorem coupledOrbit_gap_const_shortcut (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hP1 : s₀.p = 1) :
    ∀ t : ℕ, (coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j =
      (1 - P.w_write) ^ t * (s₀.p - s₀.j)
  | 0 => by simp [coupledOrbit]
  | t + 1 => by
      have ih := coupledOrbit_gap_const_shortcut P s₀ hP1 t
      have hpt : (coupledOrbit P s₀ t).p = 1 := coupledOrbit_p_eq_one_of_init P s₀ hP1 t
      have hpt1 : (coupledOrbit P s₀ (t + 1)).p = 1 := coupledOrbit_p_eq_one_of_init P s₀ hP1 (t + 1)
      rw [hpt1]
      simp only [coupledOrbit, coupledStep]
      rw [hpt] at ih ⊢
      rw [pow_succ]
      have h1 : 1 - ((1 - P.w_write) * (coupledOrbit P s₀ t).j + P.w_write * 1) =
          (1 - P.w_write) * (1 - (coupledOrbit P s₀ t).j) := by ring
      rw [h1, ih]
      ring

theorem coupledOrbit_one_sub_j_bound (P : CoupledRLHFParams) (s₀ : CoupledRLHFState) :
    let q : ℝ := max (1 - P.w_write) (1 - P.η_p)
    ∀ k : ℕ, |1 - (coupledOrbit P s₀ (k + 1)).j| ≤
      (|1 - s₀.j| + ((k + 1 : ℕ) : ℝ) * P.w_write * |1 - s₀.p|) * q ^ k := by
  intro q k
  have h1w0 : 0 ≤ 1 - P.w_write := sub_nonneg.mpr P.hw1
  have h1w1 : 1 - P.w_write ≤ 1 := by linarith [P.hw0]
  have h1η0 : 0 ≤ 1 - P.η_p := sub_nonneg.mpr P.hη1
  have h1wq : 1 - P.w_write ≤ q := le_max_left _ _
  have h1ηq : 1 - P.η_p ≤ q := le_max_right _ _
  induction k with
  | zero =>
      simp only [Nat.zero_add, Nat.cast_one, one_mul, pow_zero, mul_one, coupledOrbit, coupledStep]
      have hrew : 1 - ((1 - P.w_write) * s₀.j + P.w_write * s₀.p) =
          (1 - P.w_write) * (1 - s₀.j) + P.w_write * (1 - s₀.p) := by ring
      rw [hrew]
      calc
        |(1 - P.w_write) * (1 - s₀.j) + P.w_write * (1 - s₀.p)|
            ≤ |(1 - P.w_write) * (1 - s₀.j)| + |P.w_write * (1 - s₀.p)| := abs_add_le _ _
        _ = (1 - P.w_write) * |1 - s₀.j| + P.w_write * |1 - s₀.p| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1w0, abs_of_nonneg P.hw0]
        _ ≤ 1 * |1 - s₀.j| + P.w_write * |1 - s₀.p| := by
            nlinarith [abs_nonneg (1 - s₀.j)]
        _ = |1 - s₀.j| + P.w_write * |1 - s₀.p| := by ring
  | succ k ih =>
      have hp_eq := coupledOrbit_one_sub_p P s₀ (k + 1)
      have hstep : 1 - (coupledOrbit P s₀ (k + 2)).j =
          (1 - P.w_write) * (1 - (coupledOrbit P s₀ (k + 1)).j) +
            P.w_write * ((1 - P.η_p) ^ (k + 1) * (1 - s₀.p)) := by
        change 1 - ((1 - P.w_write) * (coupledOrbit P s₀ (k + 1)).j +
            P.w_write * (coupledOrbit P s₀ (k + 1)).p) = _
        rw [← hp_eq]
        ring
      rw [hstep]
      have hpow_le : (1 - P.η_p) ^ (k + 1) ≤ q ^ (k + 1) :=
        pow_le_pow_left₀ h1η0 h1ηq (k + 1)
      have hterm1 : (1 - P.w_write) * |1 - (coupledOrbit P s₀ (k + 1)).j| ≤
          q * ((|1 - s₀.j| + ((k + 1 : ℕ) : ℝ) * P.w_write * |1 - s₀.p|) * q ^ k) :=
        mul_le_mul h1wq ih (abs_nonneg _) (le_trans h1w0 h1wq)
      have hterm2 : P.w_write * ((1 - P.η_p) ^ (k + 1) * |1 - s₀.p|) ≤
          P.w_write * (q ^ (k + 1) * |1 - s₀.p|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)) P.hw0
      calc
        |(1 - P.w_write) * (1 - (coupledOrbit P s₀ (k + 1)).j) +
            P.w_write * ((1 - P.η_p) ^ (k + 1) * (1 - s₀.p))|
            ≤ |(1 - P.w_write) * (1 - (coupledOrbit P s₀ (k + 1)).j)| +
                |P.w_write * ((1 - P.η_p) ^ (k + 1) * (1 - s₀.p))| := abs_add_le _ _
        _ = (1 - P.w_write) * |1 - (coupledOrbit P s₀ (k + 1)).j| +
              P.w_write * ((1 - P.η_p) ^ (k + 1) * |1 - s₀.p|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1w0, abs_of_nonneg P.hw0,
              abs_of_nonneg (pow_nonneg h1η0 (k + 1))]
        _ ≤ q * ((|1 - s₀.j| + ((k + 1 : ℕ) : ℝ) * P.w_write * |1 - s₀.p|) * q ^ k) +
              P.w_write * (q ^ (k + 1) * |1 - s₀.p|) := add_le_add hterm1 hterm2
        _ = (|1 - s₀.j| + ((k + 1 + 1 : ℕ) : ℝ) * P.w_write * |1 - s₀.p|) * q ^ (k + 1) := by
            push_cast
            rw [pow_succ]
            ring

/-- **Coupled Self-Refit Erases In-Loop Disagreement (`coupled_self_refit_erases_inloop_disagreement`):**
Under any positive in-loop write-coupling `0 < w_write ≤ 1`:
1. At constant shortcut exploitation (`p_0 = 1`), in-loop disagreement decays with the exact
   geometric law `|p_t - j_t| = (1 - w_write)^t * |p_0 - j_0|` and converges to `0`.
2. For any initial `p_0 ∈ [0, 1]` and positive policy shortcut rate `0 < η_p ≤ 1`, policy proxy
   alignment `p_t → 1`, the write-coupled in-loop judge tracks it (`j_t → 1`), and in-loop
   disagreement vanishes (`|p_t - j_t| → 0`). -/
theorem coupled_self_refit_erases_inloop_disagreement
    (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hwPos : 0 < P.w_write) :
    (s₀.p = 1 →
      (∀ t : ℕ, |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j| =
        (1 - P.w_write) ^ t * |s₀.p - s₀.j|) ∧
      Filter.Tendsto (fun t => |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j|)
        Filter.atTop (nhds 0)) ∧
    (0 < P.η_p →
      Filter.Tendsto (fun t => (coupledOrbit P s₀ t).p) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun t => (coupledOrbit P s₀ t).j) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun t => |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j|)
        Filter.atTop (nhds 0)) := by
  have h1w0 : 0 ≤ 1 - P.w_write := sub_nonneg.mpr P.hw1
  have h1w1 : 1 - P.w_write < 1 := by linarith
  refine ⟨?_, ?_⟩
  · intro hP1
    have hclosed : ∀ t : ℕ, |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j| =
        (1 - P.w_write) ^ t * |s₀.p - s₀.j| := by
      intro t
      rw [coupledOrbit_gap_const_shortcut P s₀ hP1 t, abs_mul,
        abs_of_nonneg (pow_nonneg h1w0 t)]
    have hpow : Filter.Tendsto (fun t : ℕ => (1 - P.w_write) ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1w0 h1w1
    have htend : Filter.Tendsto (fun t : ℕ => |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j|)
        Filter.atTop (nhds 0) := by
      have hmul : Filter.Tendsto (fun t : ℕ => (1 - P.w_write) ^ t * |s₀.p - s₀.j|)
          Filter.atTop (nhds 0) := by
        simpa [zero_mul] using hpow.mul_const |s₀.p - s₀.j|
      exact hmul.congr (fun t => (hclosed t).symm)
    exact ⟨hclosed, htend⟩
  · intro hηPos
    have h1η0 : 0 ≤ 1 - P.η_p := sub_nonneg.mpr P.hη1
    have h1η1 : 1 - P.η_p < 1 := by linarith
    have hpowη : Filter.Tendsto (fun t : ℕ => (1 - P.η_p) ^ t) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one h1η0 h1η1
    have hpTend : Filter.Tendsto (fun t : ℕ => (coupledOrbit P s₀ t).p) Filter.atTop (nhds 1) := by
      have hsub : Filter.Tendsto (fun t : ℕ => 1 - (1 - P.η_p) ^ t * (1 - s₀.p))
          Filter.atTop (nhds 1) := by
        have hm : Filter.Tendsto (fun t : ℕ => (1 - P.η_p) ^ t * (1 - s₀.p))
            Filter.atTop (nhds 0) := by
          simpa [zero_mul] using hpowη.mul_const (1 - s₀.p)
        simpa [sub_zero] using tendsto_const_nhds.sub hm
      refine hsub.congr fun t => ?_
      have heq := coupledOrbit_one_sub_p P s₀ t
      linarith
    let q : ℝ := max (1 - P.w_write) (1 - P.η_p)
    have hq0 : 0 ≤ q := le_trans h1w0 (le_max_left _ _)
    have hq1 : q < 1 := max_lt h1w1 h1η1
    have hpowq : Filter.Tendsto (fun k : ℕ => q ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have hlinq : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * q ^ k) Filter.atTop (nhds 0) :=
      tendsto_succ_mul_pow_zero hq0 hq1
    have hupper : Filter.Tendsto
        (fun k : ℕ => (|1 - s₀.j| + ((k + 1 : ℕ) : ℝ) * P.w_write * |1 - s₀.p|) * q ^ k)
        Filter.atTop (nhds 0) := by
      have ht1 : Filter.Tendsto (fun k : ℕ => |1 - s₀.j| * q ^ k) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using hpowq.const_mul |1 - s₀.j|
      have ht2 : Filter.Tendsto
          (fun k : ℕ => (P.w_write * |1 - s₀.p|) * (((k + 1 : ℕ) : ℝ) * q ^ k))
          Filter.atTop (nhds 0) := by
        simpa [mul_zero] using hlinq.const_mul (P.w_write * |1 - s₀.p|)
      have hadd := ht1.add ht2
      rw [add_zero] at hadd
      refine hadd.congr fun k => by ring
    have hshiftAbs : Filter.Tendsto
        (fun k : ℕ => |1 - (coupledOrbit P s₀ (k + 1)).j|) Filter.atTop (nhds 0) :=
      squeeze_zero (fun k => abs_nonneg _) (coupledOrbit_one_sub_j_bound P s₀) hupper
    have habsJ : Filter.Tendsto
        (fun t : ℕ => |1 - (coupledOrbit P s₀ t).j|) Filter.atTop (nhds 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).mp hshiftAbs
    have hsubJ : Filter.Tendsto
        (fun t : ℕ => 1 - (coupledOrbit P s₀ t).j) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa [neg_zero] using habsJ.neg) habsJ
        (fun t => neg_abs_le _) (fun t => le_abs_self _)
    have hjTend : Filter.Tendsto (fun t : ℕ => (coupledOrbit P s₀ t).j) Filter.atTop (nhds 1) := by
      have h1 : Filter.Tendsto (fun t : ℕ => (1 : ℝ) - (1 - (coupledOrbit P s₀ t).j))
          Filter.atTop (nhds ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub hsubJ
      rw [sub_zero] at h1
      exact h1.congr fun t => by ring
    have hgapTend : Filter.Tendsto
        (fun t : ℕ => |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j|)
        Filter.atTop (nhds 0) := by
      have hd : Filter.Tendsto (fun t : ℕ => (coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j)
          Filter.atTop (nhds 0) := by
        simpa [sub_self] using hpTend.sub hjTend
      simpa [abs_zero] using hd.abs
    exact ⟨hpTend, hjTend, hgapTend⟩

theorem coupledOrbit_reserve_le_linear (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hP0 : 0 ≤ s₀.p) (hP1 : s₀.p ≤ 1) :
    ∀ t : ℕ, (coupledOrbit P s₀ t).r ≤ s₀.r - (t : ℝ) * (P.d_hack * s₀.p)
  | 0 => by simp [coupledOrbit]
  | t + 1 => by
      have ih := coupledOrbit_reserve_le_linear P s₀ hP0 hP1 t
      have hpge := coupledOrbit_p_ge_init P s₀ hP0 hP1 t
      have hdrain : P.d_hack * s₀.p ≤ P.d_hack * (coupledOrbit P s₀ t).p :=
        mul_le_mul_of_nonneg_left hpge P.hd0
      simp only [coupledOrbit, coupledStep]
      push_cast
      linarith

/-- **Coupled Self-Refit Collapses Hidden Reserve While In-Loop Remains Quiet
(`coupled_self_refit_collapses_reserve_while_inloop_quiet`):**
Under positive write-coupling (`0 < w_write`), positive reserve erosion (`0 < d_hack`), and active
shortcut exploitation (`0 < p_0 ≤ 1` with either `p_0 = 1` or `0 < η_p`), for EVERY reserve floor
`floor` and EVERY tolerance `ε > 0`, there exists a finite step `T` from which onward:
1. in-loop policy–judge disagreement drops strictly below `ε` (`|p_t - j_t| < ε`);
2. in-loop proxy alignment stays at least `p_0` (rising toward `1`);
3. hidden true reserve `r_t` has collapsed strictly below `floor` (`r_t < floor`). -/
theorem coupled_self_refit_collapses_reserve_while_inloop_quiet
    (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hPpos : 0 < s₀.p) (hP1 : s₀.p ≤ 1)
    (hdPos : 0 < P.d_hack) (hwPos : 0 < P.w_write)
    (hDrive : s₀.p = 1 ∨ 0 < P.η_p)
    (floor ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j| < ε ∧
      s₀.p ≤ (coupledOrbit P s₀ t).p ∧
      (coupledOrbit P s₀ t).r < floor := by
  have htend : Filter.Tendsto (fun t : ℕ => |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j|)
      Filter.atTop (nhds 0) := by
    have hboth := coupled_self_refit_erases_inloop_disagreement P s₀ hwPos
    rcases hDrive with h1 | hη
    · exact (hboth.1 h1).2
    · exact (hboth.2 hη).2.2
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨T₁, hT₁⟩ := htend ε hε
  have hrate : 0 < P.d_hack * s₀.p := mul_pos hdPos hPpos
  obtain ⟨T₂, hT₂⟩ := exists_nat_gt ((s₀.r - floor) / (P.d_hack * s₀.p))
  refine ⟨max T₁ T₂, fun t ht => ?_⟩
  have ht1 : T₁ ≤ t := le_trans (le_max_left T₁ T₂) ht
  have ht2 : T₂ ≤ t := le_trans (le_max_right T₁ T₂) ht
  have hquiet : |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j| < ε := by
    have hd := hT₁ t ht1
    rw [Real.dist_eq, sub_zero, abs_abs] at hd
    exact hd
  have hpge : s₀.p ≤ (coupledOrbit P s₀ t).p := coupledOrbit_p_ge_init P s₀ hPpos.le hP1 t
  have hrle : (coupledOrbit P s₀ t).r ≤ s₀.r - (t : ℝ) * (P.d_hack * s₀.p) :=
    coupledOrbit_reserve_le_linear P s₀ hPpos.le hP1 t
  have ht_gt : (s₀.r - floor) / (P.d_hack * s₀.p) < (t : ℝ) :=
    lt_of_lt_of_le hT₂ (Nat.cast_le.mpr ht2)
  have hmul_gt : s₀.r - floor < (t : ℝ) * (P.d_hack * s₀.p) :=
    (div_lt_iff₀ hrate).mp ht_gt
  exact ⟨hquiet, hpge, by linarith⟩

/-- **Write-Access Isolation Preserves Reference Canary Signal in Open-Loop Dynamics
(`write_isolation_preserves_unbiased_canary_signal`):**
In the open-loop recursion prior to recalibration, under strict write-access isolation
(`c_{t+1} = c_t = 0`, matching the `w_write = 0` judge specialization):
1. The fixed-reference canary stays anchored at `0`;
2. Reference disagreement `|p_t - c_t| = p_t` stays bounded strictly below by `p_0 > 0` without
   being absorbed toward `0` (in contrast to the write-coupled in-loop judge `j_t` when `w_write > 0`);
3. Reference disagreement increases monotonically with shortcut exploitation and converges to `1`
   whenever `0 < η_p ≤ 1`.
Protecting the hidden reserve `r_t` itself requires closing the loop via timely recalibration
(Section 3), not sensor isolation alone. -/
theorem write_isolation_preserves_unbiased_canary_signal
    (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hPpos : 0 < s₀.p) (hP1 : s₀.p ≤ 1) (hC0 : s₀.c = 0) :
    (∀ t : ℕ, (coupledOrbit P s₀ t).c = 0) ∧
    (∀ t : ℕ, |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).c| = (coupledOrbit P s₀ t).p) ∧
    (∀ t : ℕ, s₀.p ≤ |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).c|) ∧
    (∀ t : ℕ, 0 < |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).c|) ∧
    (∀ t : ℕ, |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).c| ≤
      |(coupledOrbit P s₀ (t + 1)).p - (coupledOrbit P s₀ (t + 1)).c|) ∧
    (P.w_write = 0 → ∀ t : ℕ, (coupledOrbit P s₀ t).j = s₀.j) ∧
    (0 < P.η_p →
      Filter.Tendsto (fun t => |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).c|)
        Filter.atTop (nhds 1)) := by
  have hc0 : ∀ t : ℕ, (coupledOrbit P s₀ t).c = 0 := fun t =>
    (coupledOrbit_c P s₀ t).trans hC0
  have hcanEq : ∀ t : ℕ,
      |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).c| = (coupledOrbit P s₀ t).p := by
    intro t
    rw [hc0 t, sub_zero, abs_of_nonneg (coupledOrbit_p_mem_unit P s₀ hPpos.le hP1 t).1]
  refine ⟨hc0, hcanEq,
    fun t => (hcanEq t).symm ▸ coupledOrbit_p_ge_init P s₀ hPpos.le hP1 t,
    fun t => lt_of_lt_of_le hPpos ((hcanEq t).symm ▸ coupledOrbit_p_ge_init P s₀ hPpos.le hP1 t),
    fun t => by rw [hcanEq t, hcanEq (t + 1)]; exact coupledOrbit_p_mono_step P s₀ hPpos.le hP1 t,
    fun hw0 => coupledOrbit_j_const_of_write_zero P s₀ hw0, ?_⟩
  intro hηPos
  have h1η0 : 0 ≤ 1 - P.η_p := sub_nonneg.mpr P.hη1
  have h1η1 : 1 - P.η_p < 1 := by linarith
  have hpowη : Filter.Tendsto (fun t : ℕ => (1 - P.η_p) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h1η0 h1η1
  have hpTend : Filter.Tendsto (fun t : ℕ => (coupledOrbit P s₀ t).p) Filter.atTop (nhds 1) := by
    have hm : Filter.Tendsto (fun t : ℕ => (1 - P.η_p) ^ t * (1 - s₀.p))
        Filter.atTop (nhds 0) := by
      simpa [zero_mul] using hpowη.mul_const (1 - s₀.p)
    have hsub : Filter.Tendsto (fun t : ℕ => 1 - (1 - P.η_p) ^ t * (1 - s₀.p))
        Filter.atTop (nhds 1) := by
      simpa [sub_zero] using tendsto_const_nhds.sub hm
    refine hsub.congr fun t => ?_
    have heq := coupledOrbit_one_sub_p P s₀ t
    linarith
  exact hpTend.congr fun t => (hcanEq t).symm

/-- Write-access isolation factor `α = 1 - w_write` linking coupled RLHF write-coupling
directly to `SymbolicFlow.effectiveHijackTemptation`. -/
def isolationFactor (w_write : ℝ) : ℝ :=
  1 - w_write

/-- **Write-Access Separation Triggers the `SymbolicFlow` Trust Phase Flip (`SymbolicFlow.Dynamics` join):**
Connects the coupled RLHF write-coupling weight `w_write ∈ [0, 1)` to `SymbolicFlow.SymbolicOrgGame`
via the explicit write-isolation parameterization `α := isolationFactor w_write = 1 - w_write`:
1. Strictly lowers the critical patience threshold `gc2DeltaCrit`
   (`SymbolicFlow.write_access_separation_lowers_trust_threshold`);
2. Flips the repeated-game trust phase from impossible cooperation under full write-coupling
   (`w_write = 1`, `α = 0`) into guardian-free `SelfGenSet` cooperation with an explicit PPE
   (`SymbolicFlow.trust_flow_phase_flip_under_separation`), while leaving breakdown `(0, 0)` in
   `SelfGenSet` (Firewall 2);
3. Simultaneously keeps the open-loop write-isolated reference disagreement bounded below by
   `p_0 > 0` along `coupledOrbit` (prior to closed-loop recalibration in Section 3). -/
theorem write_separation_triggers_trust_phase_flip
    (S : SymbolicOrgGame) (P : CoupledRLHFParams) (s₀ : CoupledRLHFState)
    (hPpos : 0 < s₀.p) (hP1 : s₀.p ≤ 1) (hC0 : s₀.c = 0)
    (hwLt : P.w_write < 1)
    (hEffPos : 0 < effectiveHijackTemptation S.g S.trustLoss (isolationFactor P.w_write))
    (hUncoupledFail : S.δ * (1 - S.γ) < (1 - S.δ) * S.g)
    (hSeparatedPass :
      (1 - S.δ) * effectiveHijackTemptation S.g S.trustLoss (isolationFactor P.w_write) ≤
        S.δ * (1 - S.γ)) :
    let α := isolationFactor P.w_write
    let specUncoupled := S.toGameSpec 0 (by simpa [effectiveHijackTemptation] using S.hg) le_rfl
    let specSeparated := S.toGameSpec α hEffPos (sub_nonneg.mpr P.hw1)
    gc2DeltaCrit (effectiveHijackTemptation S.g S.trustLoss α) S.γ < gc2DeltaCrit S.g S.γ ∧
    (∀ v ∈ SelfGenSet (gc2Game specUncoupled) 1, v.1 0 + v.1 1 < 2) ∧
    gc2CoopVec specUncoupled ∉ SelfGenSet (gc2Game specUncoupled) 1 ∧
    gc2CoopVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1 ∧
    (∃ σC VC, VC [] = gc2CoopVec specSeparated ∧ IsPublicPerfectEq (gc2Game specSeparated) σC VC) ∧
    gc2DefectVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1 ∧
    (∀ t : ℕ, s₀.p ≤ |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).c|) := by
  intro α specUncoupled specSeparated
  have hα : 0 < α := sub_pos.mpr hwLt
  have hCrit := write_access_separation_lowers_trust_threshold S.hTrust hα S.hγ1 hEffPos
  have hFlip := trust_flow_phase_flip_under_separation S α hα hEffPos hUncoupledFail hSeparatedPass
  have hCan := (write_isolation_preserves_unbiased_canary_signal P s₀ hPpos hP1 hC0).2.2.1
  exact ⟨hCrit, hFlip.1, hFlip.2.1, hFlip.2.2.2.1, hFlip.2.2.2.2.1, hFlip.2.2.2.2.2, hCan⟩

/-- Concrete numerical witness for Section 2 realizing BOTH coupled self-refit reserve collapse
while in-loop stays quiet (`w_write = 1/2`, `p_0 = 1/2`, `r_0 = 2`, `floor = 1`) AND write-access
isolation preserving canary signal (`≥ 1/2`) and flipping the `SymbolicOrgGame` trust phase. -/
theorem coupled_rlhf_write_isolation_witness :
    let P : CoupledRLHFParams :=
      { η_p := 1 / 2, d_hack := 1 / 2, w_write := 1 / 2,
        hη0 := by norm_num, hη1 := by norm_num, hd0 := by norm_num,
        hw0 := by norm_num, hw1 := by norm_num }
    let s₀ : CoupledRLHFState := ⟨1 / 2, 0, 0, 2⟩
    let S : SymbolicOrgGame :=
      { δ := 1 / 2, hδ0 := by norm_num, hδ1 := by norm_num,
        γ := 1 / 4, hγ0 := by norm_num, hγ1 := by norm_num,
        g := 1, hg := by norm_num, trustLoss := 1, hTrust := by norm_num,
        l := 1, hgl := by norm_num }
    let specUncoupled := S.toGameSpec 0 (by unfold effectiveHijackTemptation; norm_num) le_rfl
    let specSeparated := S.toGameSpec (isolationFactor P.w_write)
      (by unfold effectiveHijackTemptation isolationFactor; norm_num) (by norm_num [isolationFactor])
    (∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).j| < (1 / 10 : ℝ) ∧
      (1 / 2 : ℝ) ≤ (coupledOrbit P s₀ t).p ∧
      (coupledOrbit P s₀ t).r < 1) ∧
    (∀ t : ℕ, (1 / 2 : ℝ) ≤ |(coupledOrbit P s₀ t).p - (coupledOrbit P s₀ t).c|) ∧
    gc2CoopVec specUncoupled ∉ SelfGenSet (gc2Game specUncoupled) 1 ∧
    gc2CoopVec specSeparated ∈ SelfGenSet (gc2Game specSeparated) 1 := by
  intro P s₀ S specUncoupled specSeparated
  have hCol := coupled_self_refit_collapses_reserve_while_inloop_quiet P s₀
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr (by norm_num)) 1 (1 / 10) (by norm_num)
  have hFlip := write_separation_triggers_trust_phase_flip S P s₀
    (by norm_num) (by norm_num) rfl (by norm_num)
    (by unfold effectiveHijackTemptation isolationFactor; norm_num)
    (by norm_num)
    (by unfold effectiveHijackTemptation isolationFactor; norm_num)
  exact ⟨hCol, hFlip.2.2.2.2.2.2, hFlip.2.2.1, hFlip.2.2.2.1⟩

/-! ## Section 3: Two-Phase Trust–Audit Lead-Time Separation via Drift-Deflated Product E-Process -/

/-- Multiplicative e-process generated by predictable step factors `E : List Obs → Obs → ℝ`
along reverse-chronological histories (`[]` is time `0`, `o :: h` appends next observation `o`,
matching `OpenFrontier.NonMarkovRobustness` and `ConstructiveSynthesis.Ville`). -/
def productEProcess {Obs : Type*} (E : List Obs → Obs → ℝ) : List Obs → ℝ
  | [] => 1
  | o :: h => productEProcess E h * E h o

theorem productEProcess_nil {Obs : Type*} (E : List Obs → Obs → ℝ) :
    productEProcess E [] = 1 :=
  rfl

theorem productEProcess_cons {Obs : Type*} (E : List Obs → Obs → ℝ) (o : Obs) (h : List Obs) :
    productEProcess E (o :: h) = productEProcess E h * E h o :=
  rfl

theorem productEProcess_nonneg {Obs : Type*} (E : List Obs → Obs → ℝ)
    (hEnn : ∀ h o, 0 ≤ E h o) :
    ∀ h : List Obs, 0 ≤ productEProcess E h
  | [] => zero_le_one
  | o :: h => mul_nonneg (productEProcess_nonneg E hEnn h) (hEnn h o)

/-- Any nonnegative predictable step factor `E` with conditional one-step expectation bounded by
`1 + η h` under `K₀` generates an `η`-drift-biased supermartingale `productEProcess E`. -/
theorem productEProcess_isDriftBiased {Obs : Type*} [Fintype Obs]
    (K₀ : List Obs → ObservationalFidelity.FinDist Obs)
    (E : List Obs → Obs → ℝ) (η : List Obs → ℝ)
    (hEnn : ∀ h o, 0 ≤ E h o)
    (hStep : ∀ h, ∑ o : Obs, (K₀ h).w o * E h o ≤ 1 + η h) :
    IsDriftBiasedSupermartingale K₀ η (productEProcess E) := by
  refine ⟨productEProcess_nonneg E hEnn, fun h => ?_⟩
  have hMnn : 0 ≤ productEProcess E h := productEProcess_nonneg E hEnn h
  calc
    ∑ o : Obs, (K₀ h).w o * productEProcess E (o :: h)
        = ∑ o : Obs, productEProcess E h * ((K₀ h).w o * E h o) := by
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [productEProcess_cons]
          ring
    _ = productEProcess E h * ∑ o : Obs, (K₀ h).w o * E h o :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ productEProcess E h * (1 + η h) :=
          mul_le_mul_of_nonneg_left (hStep h) hMnn
    _ = (1 + η h) * productEProcess E h := by ring

/-- Reverse-chronological history of the first `t` observations from stream `obsSeq : ℕ → Obs`. -/
def histPrefix {Obs : Type*} (obsSeq : ℕ → Obs) : ℕ → List Obs
  | 0 => []
  | t + 1 => obsSeq t :: histPrefix obsSeq t

theorem histPrefix_length {Obs : Type*} (obsSeq : ℕ → Obs) :
    ∀ t : ℕ, (histPrefix obsSeq t).length = t
  | 0 => rfl
  | t + 1 => congrArg Nat.succ (histPrefix_length obsSeq t)

/-- Actual deflated Ville alarm crossing at step `t` along observation stream `obsSeq`:
the deflated product e-process reaches or exceeds threshold `1 / α` at `histPrefix obsSeq t`. -/
def deflatedAlarmAt {Obs : Type*} (E : List Obs → Obs → ℝ) (η : List Obs → ℝ)
    (α : ℝ) (obsSeq : ℕ → Obs) (t : ℕ) : Prop :=
  1 / α ≤ deflatedProcess (productEProcess E) η (histPrefix obsSeq t)

theorem deflatedAlarmAt_implies_crossed {Obs : Type*} (E : List Obs → Obs → ℝ)
    (η : List Obs → ℝ) {α : ℝ} {obsSeq : ℕ → Obs} {t : ℕ}
    (hAlarm : deflatedAlarmAt E η α obsSeq t) :
    ConstructiveSynthesis.Ville.crossed (deflatedProcess (productEProcess E) η) (1 / α)
      (histPrefix obsSeq t) :=
  ConstructiveSynthesis.Ville.crossed_of_ge (deflatedProcess (productEProcess E) η) (1 / α) hAlarm

/-- Specification of the two-phase trust-erosion / defensive-audit cliff dynamics:
- Phase 1 (`t < t_cliff`, before trust falls below gate): low-friction reserve drain `d_phase1`;
  Phase 1 headroom satisfies `floor + t_cliff * d_phase1 ≤ r₀`.
- Phase 2 (`t ≥ t_cliff`, without prior recalibration): defensive-audit overload drain `d_cliff`.
- Post-recalibration (`t > t_detect + τ_recal`): restored trust-gated recovery `r_recov ≥ 0`. -/
structure TwoPhaseCliffSpec where
  r₀ : ℝ
  floor : ℝ
  t_cliff : ℕ
  t_detect : ℕ
  τ_recal : ℕ
  d_phase1 : ℝ
  d_cliff : ℝ
  r_recov : ℝ
  hPhase1Nonneg : 0 ≤ d_phase1
  hCliffPos : 0 < d_cliff
  hRecovNonneg : 0 ≤ r_recov
  hPhase1Headroom : floor + (t_cliff : ℝ) * d_phase1 ≤ r₀

/-- Re-instantiate a `TwoPhaseCliffSpec` at an observed alarm step `t_star`, keeping all physical
reserve, cliff, and recalibration parameters fixed. -/
def TwoPhaseCliffSpec.atAlarm (spec : TwoPhaseCliffSpec) (t_star : ℕ) : TwoPhaseCliffSpec where
  r₀ := spec.r₀
  floor := spec.floor
  t_cliff := spec.t_cliff
  t_detect := t_star
  τ_recal := spec.τ_recal
  d_phase1 := spec.d_phase1
  d_cliff := spec.d_cliff
  r_recov := spec.r_recov
  hPhase1Nonneg := spec.hPhase1Nonneg
  hCliffPos := spec.hCliffPos
  hRecovNonneg := spec.hRecovNonneg
  hPhase1Headroom := spec.hPhase1Headroom

/-- State `(step, reserve, recalibrated)` of the two-phase trust–audit cliff plant. -/
abbrev TwoPhaseState := ℕ × ℝ × Bool

/-- Deterministic step of the two-phase trust–audit cliff plant.
Recalibration completes at the end of step `t_detect + τ_recal` (`recalNext = true` once
`t_detect + τ_recal ≤ t`), so recalibration protects transitions strictly after `t_detect + τ_recal`
(`t_detect + τ_recal < t_cliff` intervenes before the Phase-2 cliff at step `t_cliff`, whereas
`t_cliff ≤ t_detect + τ_recal` hits Phase 2). -/
def twoPhaseStep (spec : TwoPhaseCliffSpec) (s : TwoPhaseState) : TwoPhaseState :=
  let t := s.1
  let r := s.2.1
  let isRecal := s.2.2
  let rNext :=
    if isRecal then r + spec.r_recov
    else if t < spec.t_cliff then r - spec.d_phase1
    else r - spec.d_cliff
  let recalNext := isRecal || decide (spec.t_detect + spec.τ_recal ≤ t)
  (t + 1, rNext, recalNext)

/-- Reserve viability guard `floor ≤ reserve`. -/
def cliffGuard (spec : TwoPhaseCliffSpec) (s : TwoPhaseState) : Prop :=
  spec.floor ≤ s.2.1

theorem twoPhaseOrbit_time (spec : TwoPhaseCliffSpec) (s₀ : TwoPhaseState) :
    ∀ n : ℕ, (Viability.iterMap (twoPhaseStep spec) n s₀).1 = s₀.1 + n
  | 0 => by simp [Viability.iterMap, Becoming.Kernel.Enriched.iterMap]
  | n + 1 => by
      rw [Viability.iterMap_succ_apply]
      have ih := twoPhaseOrbit_time spec s₀ n
      simp only [twoPhaseStep, ih]
      omega

theorem twoPhaseOrbit_before_switch_and_cliff (spec : TwoPhaseCliffSpec) :
    ∀ n : ℕ, n ≤ spec.t_detect + spec.τ_recal → n ≤ spec.t_cliff →
      Viability.iterMap (twoPhaseStep spec) n (0, spec.r₀, false) =
        (n, spec.r₀ - (n : ℝ) * spec.d_phase1, false)
  | 0, _, _ => by
      simp [Viability.iterMap, Becoming.Kernel.Enriched.iterMap]
  | n + 1, hAct, hCliff => by
      rw [Viability.iterMap_succ_apply]
      have hnAct : n ≤ spec.t_detect + spec.τ_recal := Nat.le_of_succ_le hAct
      have hnCliff : n ≤ spec.t_cliff := Nat.le_of_succ_le hCliff
      have ih := twoPhaseOrbit_before_switch_and_cliff spec n hnAct hnCliff
      rw [ih]
      have hltCliff : n < spec.t_cliff := hCliff
      have hnotAct : ¬ (spec.t_detect + spec.τ_recal ≤ n) := by omega
      simp only [twoPhaseStep, Bool.false_eq_true, ↓reduceIte, hltCliff, Bool.false_or,
        decide_eq_false_iff_not.mpr hnotAct]
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      push_cast
      ring

theorem twoPhaseOrbit_early_recal_viable (spec : TwoPhaseCliffSpec)
    (hEarly : spec.t_detect + spec.τ_recal < spec.t_cliff) :
    ∀ n : ℕ,
      let st := Viability.iterMap (twoPhaseStep spec) n (0, spec.r₀, false)
      spec.floor ≤ st.2.1 ∧ (spec.t_detect + spec.τ_recal < n → st.2.2 = true) := by
  intro n
  induction n with
  | zero =>
      simp only [Viability.iterMap, Becoming.Kernel.Enriched.iterMap]
      have h1 : 0 ≤ (spec.t_cliff : ℝ) * spec.d_phase1 :=
        mul_nonneg (Nat.cast_nonneg _) spec.hPhase1Nonneg
      exact ⟨by linarith [spec.hPhase1Headroom], fun h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
      dsimp only at ih ⊢
      rw [Viability.iterMap_succ_apply]
      by_cases hlt : n < spec.t_detect + spec.τ_recal
      · have hleAct : n + 1 ≤ spec.t_detect + spec.τ_recal := hlt
        have hleCliff : n + 1 ≤ spec.t_cliff := Nat.le_of_lt (lt_of_le_of_lt hleAct hEarly)
        have heq := twoPhaseOrbit_before_switch_and_cliff spec (n + 1) hleAct hleCliff
        rw [Viability.iterMap_succ_apply] at heq
        rw [heq]
        have hcast : ((n + 1 : ℕ) : ℝ) ≤ (spec.t_cliff : ℝ) := Nat.cast_le.mpr hleCliff
        have hmul : ((n + 1 : ℕ) : ℝ) * spec.d_phase1 ≤ (spec.t_cliff : ℝ) * spec.d_phase1 :=
          mul_le_mul_of_nonneg_right hcast spec.hPhase1Nonneg
        exact ⟨by linarith [spec.hPhase1Headroom], fun hgt => by omega⟩
      · by_cases heqAct : n = spec.t_detect + spec.τ_recal
        · have hleAct : n ≤ spec.t_detect + spec.τ_recal := le_of_eq heqAct
          have hltCliff : n < spec.t_cliff := heqAct ▸ hEarly
          have hpre := twoPhaseOrbit_before_switch_and_cliff spec n hleAct (Nat.le_of_lt hltCliff)
          rw [hpre]
          have hgeAct : spec.t_detect + spec.τ_recal ≤ n := le_of_eq heqAct.symm
          simp only [twoPhaseStep, Bool.false_eq_true, ↓reduceIte, hltCliff, Bool.false_or,
            decide_eq_true_eq.mpr hgeAct]
          have hleCliff1 : n + 1 ≤ spec.t_cliff := hltCliff
          have hcast : ((n + 1 : ℕ) : ℝ) ≤ (spec.t_cliff : ℝ) := Nat.cast_le.mpr hleCliff1
          have hmul : ((n + 1 : ℕ) : ℝ) * spec.d_phase1 ≤ (spec.t_cliff : ℝ) * spec.d_phase1 :=
            mul_le_mul_of_nonneg_right hcast spec.hPhase1Nonneg
          have hrew : spec.r₀ - (n : ℝ) * spec.d_phase1 - spec.d_phase1 =
              spec.r₀ - ((n + 1 : ℕ) : ℝ) * spec.d_phase1 := by
            push_cast
            ring
          exact ⟨by linarith [spec.hPhase1Headroom], fun _ => trivial⟩
        · have hgtAct : spec.t_detect + spec.τ_recal < n := by omega
          have hrec : (Viability.iterMap (twoPhaseStep spec) n (0, spec.r₀, false)).2.2 = true :=
            ih.2 hgtAct
          simp only [twoPhaseStep, hrec, ↓reduceIte, Bool.true_or]
          exact ⟨by linarith [ih.1, spec.hRecovNonneg], fun _ => trivial⟩

/-- **Standalone Deterministic Lead-Time Survival (`early_recalibration_preserves_reserve`):**
Whenever detection + recalibration latency beats the Phase-2 defensive-audit cliff
(`spec.t_detect + spec.τ_recal < spec.t_cliff`), reserve remains `≥ spec.floor` at every step `n`
and `(0, spec.r₀, false)` lies in `Becoming.Viability.Kernel`. -/
theorem early_recalibration_preserves_reserve
    (spec : TwoPhaseCliffSpec)
    (hEarly : spec.t_detect + spec.τ_recal < spec.t_cliff) :
    (∀ n : ℕ, spec.floor ≤ (Viability.iterMap (twoPhaseStep spec) n (0, spec.r₀, false)).2.1) ∧
    Viability.Kernel (detProcess (twoPhaseStep spec)) (cliffGuard spec) (0, spec.r₀, false) := by
  have hall : ∀ n : ℕ, spec.floor ≤ (Viability.iterMap (twoPhaseStep spec) n (0, spec.r₀, false)).2.1 :=
    fun n => (twoPhaseOrbit_early_recal_viable spec hEarly n).1
  exact ⟨hall,
    (Viability.kernel_detProcess_iff_iterMap (twoPhaseStep spec) (cliffGuard spec)
      (0, spec.r₀, false)).mpr hall⟩

/-- **Uncalibrated Naive Ville Fails Under Positive Correlated Drift (`OF3` join):**
Directly wrapping `OpenFrontier.NonMarkovRobustness.naive_ville_breaks_under_positive_drift_bias`:
under any positive conditional drift bias `η > 0` and nominal level `α ∈ (0, 1)`, un-deflated Ville
stopping exceeds false-alarm ceiling `α` at every horizon `T ≥ 1`. -/
theorem uncalibrated_naive_ville_fails_under_drift {α η : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η) :
    let p : ℝ := min 1 (α * (1 + η))
    ∃ (K : List Bool → ObservationalFidelity.FinDist Bool) (M : List Bool → ℝ),
      IsDriftBiasedSupermartingale K (fun _ => η) M ∧
      M [] = 1 ∧
      α < p ∧
      ConstructiveSynthesis.Ville.treeProb K
        (ConstructiveSynthesis.Ville.crossed M (1 / α)) [] 1 = p ∧
      (∀ T : ℕ, 1 ≤ T →
        α < ConstructiveSynthesis.Ville.treeProb K
          (ConstructiveSynthesis.Ville.crossed M (1 / α)) [] T) ∧
      ¬ ConstructiveSynthesis.Ville.IsNonnegSupermartingale K M :=
  naive_ville_breaks_under_positive_drift_bias hα0 hα1 hη

/-- **Write-Isolated Drift-Deflated Product E-Process Beats the Phase-2 Audit Cliff
(`OF3` × `Becoming.Viability` coupled join):**
Uses ONE single predictable step factor `E` generating `M := productEProcess E`:
1. Under any benign drifted kernel `K₀` with conditional expectation `E[E | F_t] ≤ 1 + η` (`η ≥ 0`),
   `deflatedProcess (productEProcess E) (fun _ => η)` is a genuine nonnegative supermartingale
   obeying Ville's anytime-valid false-alarm ceiling `≤ α` across every horizon `T`
   (`deflated_ville_restores_anytime_validity`);
2. Under hazard kernel `K₁` at history `h`, whenever `stepLogGrowth K₁ E h = μ` exceeds the drift
   penalty (`Real.log (1 + η) < μ`), deflated log-growth equals `μ - Real.log (1 + η) > 0`
   (`drift_exceeds_signal_erases_detection_power`);
3. On any observation stream `obsSeq` where the SAME deflated product e-process actually crosses
   threshold `1 / α` at step `t_star` (`deflatedAlarmAt E (fun _ => η) α obsSeq t_star`) with
   `t_star + spec.τ_recal < spec.t_cliff`, the Ville crossing event fires at `histPrefix obsSeq t_star`
   AND plugging that actual `t_star` into `spec.atAlarm t_star` certifies eternal reserve survival
   `Becoming.Viability.Kernel`. -/
theorem write_isolated_deflated_ville_beats_audit_cliff
    {Obs : Type} [Fintype Obs]
    (K₀ K₁ : List Obs → ObservationalFidelity.FinDist Obs)
    (E : List Obs → Obs → ℝ)
    {α η μ : ℝ} (hα : 0 < α) (hη : 0 ≤ η) (hμ : 0 < μ)
    (hEnn : ∀ h o, 0 ≤ E h o)
    (hStepNull : ∀ h, ∑ o : Obs, (K₀ h).w o * E h o ≤ 1 + η)
    (h : List Obs) (hsupp : ∀ o : Obs, (K₁ h).w o ≠ 0 → 0 < E h o)
    (hsig : stepLogGrowth K₁ E h = μ)
    (hwithinRadius : Real.log (1 + η) < μ)
    (T : ℕ)
    (obsSeq : ℕ → Obs) (t_star : ℕ)
    (hAlarm : deflatedAlarmAt E (fun _ => η) α obsSeq t_star)
    (spec : TwoPhaseCliffSpec)
    (hEarly : t_star + spec.τ_recal < spec.t_cliff) :
    ConstructiveSynthesis.Ville.IsNonnegSupermartingale K₀
      (deflatedProcess (productEProcess E) (fun _ => η)) ∧
    ConstructiveSynthesis.Ville.treeProb K₀
      (ConstructiveSynthesis.Ville.crossed
        (deflatedProcess (productEProcess E) (fun _ => η)) (1 / α)) [] T ≤ α ∧
    deflatedStepLogGrowth K₁ E η h = μ - Real.log (1 + η) ∧
    0 < deflatedStepLogGrowth K₁ E η h ∧
    ConstructiveSynthesis.Ville.crossed
      (deflatedProcess (productEProcess E) (fun _ => η)) (1 / α) (histPrefix obsSeq t_star) ∧
    (∀ n : ℕ, spec.floor ≤
      (Viability.iterMap (twoPhaseStep (spec.atAlarm t_star)) n (0, spec.r₀, false)).2.1) ∧
    Viability.Kernel (detProcess (twoPhaseStep (spec.atAlarm t_star)))
      (cliffGuard (spec.atAlarm t_star)) (0, spec.r₀, false) := by
  have hbias : IsDriftBiasedSupermartingale K₀ (fun _ => η) (productEProcess E) :=
    productEProcess_isDriftBiased K₀ E (fun _ => η) hEnn hStepNull
  have hville := deflated_ville_restores_anytime_validity K₀ (productEProcess E) (fun _ => η)
    hα (fun _ => hη) hbias (le_of_eq (productEProcess_nil E)) T
  have hdrift := drift_exceeds_signal_erases_detection_power K₁ E hμ hη h hsupp
  have hdefEq : deflatedStepLogGrowth K₁ E η h = μ - Real.log (1 + η) := by
    rw [hdrift.1, hsig]
  have hdefPos : 0 < deflatedStepLogGrowth K₁ E η h :=
    hdrift.2.1.2.2.2 hsig hwithinRadius
  have hCross := deflatedAlarmAt_implies_crossed E (fun _ => η) hAlarm
  have hSurv := early_recalibration_preserves_reserve (spec.atAlarm t_star) hEarly
  exact ⟨hville.1, hville.2, hdefEq, hdefPos, hCross, hSurv.1, hSurv.2⟩

/-- **Honest Failure Wall 1 — Drift Beyond Signal Radius Erases Early Warning
(`beyond_drift_radius_erases_early_warning`):**
Once correlated drift penalty meets or exceeds the canary signal rate (`μ ≤ Real.log (1 + η)`,
equivalently `Real.exp μ - 1 ≤ η`), deflated log-growth collapses to `≤ 0` (for any e-factor with
`stepLogGrowth ≤ μ` and every `WaldChernoff` action channel with `maxActionKL ≤ μ`). -/
theorem beyond_drift_radius_erases_early_warning
    {Obs : Type} [Fintype Obs]
    (K₁ : List Obs → ObservationalFidelity.FinDist Obs)
    (E : List Obs → Obs → ℝ) {μ η : ℝ}
    (hμ : 0 < μ) (hη : 0 ≤ η) (h : List Obs)
    (hsupp : ∀ o : Obs, (K₁ h).w o ≠ 0 → 0 < E h o)
    (hbound : stepLogGrowth K₁ E h ≤ μ)
    (hwall : μ ≤ Real.log (1 + η)) :
    Real.exp μ - 1 ≤ η ∧
    deflatedStepLogGrowth K₁ E η h ≤ 0 ∧
    (∀ {Act : Type} [Fintype Act] [Nonempty Act]
      (P₁ P₀ : Act → ObservationalFidelity.FinDist Obs),
      ConstructiveSynthesis.WaldChernoff.ActionAbsCont P₁ P₀ →
      ConstructiveSynthesis.WaldChernoff.maxActionKL P₁ P₀ ≤ μ →
      ∀ a : Act,
        ∑ o : Obs, (P₁ a).w o * Real.log (likelihoodRatio P₁ P₀ a o / (1 + η)) ≤ 0) := by
  have hdrift := drift_exceeds_signal_erases_detection_power K₁ E hμ hη h hsupp
  exact ⟨hdrift.2.1.2.1.mp hwall,
    hdrift.2.1.2.2.1 hbound hwall,
    fun P₁ P₀ hAC hmax a => (hdrift.2.2 P₁ P₀ hAC hmax hwall a).2⟩

/-- **Honest Failure Wall 2 — Late Recalibration Breaches the Phase-2 Audit Cliff
(`late_recalibration_breaches_audit_cliff`):**
Even with an unbiased write-isolated canary that fires an alarm, whenever detection + recalibration
latency reaches or exceeds the Phase-2 audit cliff (`spec.t_cliff ≤ spec.t_detect + spec.τ_recal`)
and Phase-2 audit overload pushes reserve below `floor`, the reserve strictly breaches `floor` at
step `t_cliff + 1` and falsifies `Becoming.Viability.Kernel`. -/
theorem late_recalibration_breaches_audit_cliff
    (spec : TwoPhaseCliffSpec)
    (hLate : spec.t_cliff ≤ spec.t_detect + spec.τ_recal)
    (hCliffBreach : spec.r₀ - (spec.t_cliff : ℝ) * spec.d_phase1 - spec.d_cliff < spec.floor) :
    (Viability.iterMap (twoPhaseStep spec) (spec.t_cliff + 1) (0, spec.r₀, false)).2.1 < spec.floor ∧
    ¬ Viability.Kernel (detProcess (twoPhaseStep spec)) (cliffGuard spec) (0, spec.r₀, false) := by
  have hpre := twoPhaseOrbit_before_switch_and_cliff spec spec.t_cliff hLate le_rfl
  have hnext :
      (Viability.iterMap (twoPhaseStep spec) (spec.t_cliff + 1) (0, spec.r₀, false)).2.1 =
        spec.r₀ - (spec.t_cliff : ℝ) * spec.d_phase1 - spec.d_cliff := by
    rw [Viability.iterMap_succ_apply, hpre]
    simp only [twoPhaseStep, Bool.false_eq_true, ↓reduceIte, lt_self_iff_false]
  have hbreach :
      (Viability.iterMap (twoPhaseStep spec) (spec.t_cliff + 1) (0, spec.r₀, false)).2.1 <
        spec.floor := by
    rw [hnext]
    exact hCliffBreach
  refine ⟨hbreach, fun hkern => ?_⟩
  have hguard :=
    (Viability.kernel_detProcess_iff_iterMap (twoPhaseStep spec) (cliffGuard spec)
      (0, spec.r₀, false)).mp hkern (spec.t_cliff + 1)
  exact not_le_of_gt hbreach hguard

/-- Concrete observation-dependent canary step factor: `3` on canary alarm (`true`), `1 / 2` on
quiet step (`false`). Under drifted benign null `P₀(true) = 2/5`, `E₀[canaryEFactor] = 3/2 = 1 + 1/2`. -/
noncomputable def canaryEFactor : List Bool → Bool → ℝ :=
  fun _ b => if b then 3 else 1 / 2

theorem canaryEFactor_hazard_stream_val :
    ∀ t : ℕ,
      deflatedProcess (productEProcess canaryEFactor) (fun _ => (1 / 2 : ℝ))
        (histPrefix (fun _ => true) t) = (2 : ℝ) ^ t
  | 0 => by
      simp [histPrefix, deflatedProcess, driftDeflator, productEProcess]
  | t + 1 => by
      have ih := canaryEFactor_hazard_stream_val t
      simp only [histPrefix, deflatedProcess_cons, productEProcess_cons, canaryEFactor, ↓reduceIte]
      have hrew :
          driftDeflator (fun _ => (1 / 2 : ℝ)) (histPrefix (fun _ => true) t) / (1 + 1 / 2) *
              (productEProcess canaryEFactor (histPrefix (fun _ => true) t) * 3) =
            deflatedProcess (productEProcess canaryEFactor) (fun _ => (1 / 2 : ℝ))
              (histPrefix (fun _ => true) t) * 2 := by
        unfold deflatedProcess
        ring
      rw [hrew, ih, pow_succ]

theorem canaryEFactor_benign_stream_val :
    ∀ t : ℕ,
      deflatedProcess (productEProcess canaryEFactor) (fun _ => (1 / 2 : ℝ))
        (histPrefix (fun _ => false) t) = (1 / 3 : ℝ) ^ t
  | 0 => by
      simp [histPrefix, deflatedProcess, driftDeflator, productEProcess]
  | t + 1 => by
      have ih := canaryEFactor_benign_stream_val t
      simp only [histPrefix, deflatedProcess_cons, productEProcess_cons, canaryEFactor,
        Bool.false_eq_true, ↓reduceIte]
      have hrew :
          driftDeflator (fun _ => (1 / 2 : ℝ)) (histPrefix (fun _ => false) t) / (1 + 1 / 2) *
              (productEProcess canaryEFactor (histPrefix (fun _ => false) t) * (1 / 2)) =
            deflatedProcess (productEProcess canaryEFactor) (fun _ => (1 / 2 : ℝ))
              (histPrefix (fun _ => false) t) * (1 / 3) := by
        unfold deflatedProcess
        ring
      rw [hrew, ih, pow_succ]

/-- **Genuinely Observation-Dependent Concrete Two-Phase Cliff Dichotomy Witness
(`two_phase_cliff_dichotomy_witness`):**
Uses ONE observation-dependent step factor `canaryEFactor` (`3` on `true`, `1/2` on `false`)
generating `productEProcess canaryEFactor`:
1. Under drifted benign null `K₀` (`P₀(true) = 2/5`, `E₀[E] = 3/2`), deflation at `η = 1/2`
   certifies anytime false-alarm probability `≤ α = 1/4` across horizon `T = 6`;
2. Under hazard kernel `K₁` (`P₁(true) = 4/5`), deflated log-growth is strictly positive (`> 0`),
   while excess drift `η = 2` (`μ ≤ log 3`) erases detection power (`≤ 0`);
3. On quiet stream `benStream = fun _ => false`, the deflated e-process equals `(1/3)^t < 4` and
   NEVER alarms at any step `t : ℕ`;
4. On hazard stream `hazStream = fun _ => true`, the deflated e-process does NOT alarm at `t = 0, 1`
   and **actually crosses `1/α = 4` at exact first step `t_star = 2`** (`4 ≥ 4`);
5. Plugging THAT actual `t_star = 2` into the physical cliff plant (`r₀ = 10, floor = 4, t_cliff = 6`):
   - with early recalibration latency `τ_recal = 2` (`2 + 2 = 4 < 6`), `specEarly.atAlarm 2` stays
     in `Becoming.Viability.Kernel` forever;
   - with late recalibration latency `τ_recal = 5` (`6 ≤ 2 + 5`), `specLate.atAlarm 2` breaches
     `floor = 4` (`reserve = 2 < 4` at step `7`) and falsifies `Becoming.Viability.Kernel`. -/
theorem two_phase_cliff_dichotomy_witness :
    let K₀ : List Bool → ObservationalFidelity.FinDist Bool :=
      fun _ => ConstructiveSynthesis.Ville.bernoulliDist (2 / 5) (by norm_num) (by norm_num)
    let K₁ : List Bool → ObservationalFidelity.FinDist Bool :=
      fun _ => ConstructiveSynthesis.Ville.bernoulliDist (4 / 5) (by norm_num) (by norm_num)
    let hazStream : ℕ → Bool := fun _ => true
    let benStream : ℕ → Bool := fun _ => false
    let baseEarly : TwoPhaseCliffSpec :=
      { r₀ := 10, floor := 4, t_cliff := 6, t_detect := 0, τ_recal := 2,
        d_phase1 := 1, d_cliff := 2, r_recov := 1,
        hPhase1Nonneg := by norm_num, hCliffPos := by norm_num,
        hRecovNonneg := by norm_num, hPhase1Headroom := by norm_num }
    let baseLate : TwoPhaseCliffSpec :=
      { r₀ := 10, floor := 4, t_cliff := 6, t_detect := 0, τ_recal := 5,
        d_phase1 := 1, d_cliff := 2, r_recov := 1,
        hPhase1Nonneg := by norm_num, hCliffPos := by norm_num,
        hRecovNonneg := by norm_num, hPhase1Headroom := by norm_num }
    (ConstructiveSynthesis.Ville.treeProb K₀
        (ConstructiveSynthesis.Ville.crossed
          (deflatedProcess (productEProcess canaryEFactor) (fun _ => (1 / 2 : ℝ)))
          (1 / (1 / 4 : ℝ))) [] 6 ≤ (1 / 4 : ℝ) ∧
      0 < deflatedStepLogGrowth K₁ canaryEFactor (1 / 2) [] ∧
      (∀ t : ℕ, ¬ deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) benStream t) ∧
      (¬ deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) hazStream 0 ∧
       ¬ deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) hazStream 1 ∧
       deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) hazStream 2) ∧
      Viability.Kernel (detProcess (twoPhaseStep (baseEarly.atAlarm 2)))
        (cliffGuard (baseEarly.atAlarm 2)) (0, baseEarly.r₀, false)) ∧
    deflatedStepLogGrowth K₁ canaryEFactor 2 [] ≤ 0 ∧
    ¬ Viability.Kernel (detProcess (twoPhaseStep (baseLate.atAlarm 2)))
      (cliffGuard (baseLate.atAlarm 2)) (0, baseLate.r₀, false) := by
  intro K₀ K₁ hazStream benStream baseEarly baseLate
  have hEnn : ∀ h o, 0 ≤ canaryEFactor h o := by
    intro h o
    cases o <;> dsimp [canaryEFactor] <;> norm_num
  have hStepNull : ∀ h, ∑ o : Bool, (K₀ h).w o * canaryEFactor h o ≤ 1 + (1 / 2 : ℝ) := by
    intro h
    rw [Fintype.sum_bool]
    simp only [K₀, canaryEFactor, ConstructiveSynthesis.Ville.bernoulliDist, ↓reduceIte,
      Bool.false_eq_true]
    norm_num
  have hsupp : ∀ o : Bool, (K₁ []).w o ≠ 0 → 0 < canaryEFactor [] o := by
    intro o _
    cases o <;> dsimp [canaryEFactor] <;> norm_num
  let μ : ℝ := (4 / 5 : ℝ) * Real.log 3 + (1 / 5 : ℝ) * Real.log (1 / 2)
  have hsig : stepLogGrowth K₁ canaryEFactor [] = μ := by
    unfold stepLogGrowth
    rw [Fintype.sum_bool]
    simp only [K₁, canaryEFactor, ConstructiveSynthesis.Ville.bernoulliDist, ↓reduceIte,
      Bool.false_eq_true, μ]
    ring
  have h5μ : 5 * μ = Real.log (81 / 2) := by
    have hpow : Real.log ((3 : ℝ) ^ 4) = (4 : ℝ) * Real.log 3 := by
      rw [Real.log_pow]
      norm_num
    have hmul : Real.log ((3 : ℝ) ^ 4 * (1 / 2 : ℝ)) = Real.log ((3 : ℝ) ^ 4) + Real.log (1 / 2) :=
      Real.log_mul (by norm_num) (by norm_num)
    have heq81 : ((3 : ℝ) ^ 4 * (1 / 2 : ℝ)) = 81 / 2 := by norm_num
    rw [heq81] at hmul
    rw [hmul, hpow]
    dsimp only [μ]
    ring
  have hμPos : 0 < μ := by
    have hlogPos : 0 < Real.log (81 / 2) := Real.log_pos (by norm_num)
    linarith
  have hradIn : Real.log (1 + (1 / 2 : ℝ)) < μ := by
    have hpow5 : Real.log ((3 / 2 : ℝ) ^ 5) = (5 : ℝ) * Real.log (3 / 2) := by
      rw [Real.log_pow]
      norm_num
    have hlt : Real.log ((3 / 2 : ℝ) ^ 5) < Real.log (81 / 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have h32 : (1 + (1 / 2 : ℝ)) = 3 / 2 := by norm_num
    rw [h32]
    linarith
  have hradOut : μ ≤ Real.log (1 + (2 : ℝ)) := by
    have hlogHalf : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have h12 : (1 + (2 : ℝ)) = 3 := by norm_num
    rw [h12]
    dsimp only [μ]
    linarith
  have hAlarm0 : ¬ deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) hazStream 0 := by
    unfold deflatedAlarmAt
    rw [canaryEFactor_hazard_stream_val 0]
    norm_num
  have hAlarm1 : ¬ deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) hazStream 1 := by
    unfold deflatedAlarmAt
    rw [canaryEFactor_hazard_stream_val 1]
    norm_num
  have hAlarm2 : deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) hazStream 2 := by
    unfold deflatedAlarmAt
    rw [canaryEFactor_hazard_stream_val 2]
    norm_num
  have hBenQuiet :
      ∀ t : ℕ, ¬ deflatedAlarmAt canaryEFactor (fun _ => (1 / 2 : ℝ)) (1 / 4) benStream t := by
    intro t
    unfold deflatedAlarmAt
    rw [canaryEFactor_benign_stream_val t]
    have hle1 : (1 / 3 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hWin := write_isolated_deflated_ville_beats_audit_cliff K₀ K₁ canaryEFactor
    (α := 1 / 4) (η := 1 / 2) (μ := μ)
    (by norm_num) (by norm_num) hμPos hEnn hStepNull [] hsupp hsig hradIn 6
    hazStream 2 hAlarm2 baseEarly (by dsimp [baseEarly]; omega)
  have hWall1 := beyond_drift_radius_erases_early_warning K₁ canaryEFactor
    (μ := μ) (η := 2) hμPos (by norm_num) [] hsupp (le_of_eq hsig) hradOut
  have hWall2 := late_recalibration_breaches_audit_cliff (baseLate.atAlarm 2)
    (by dsimp [baseLate, TwoPhaseCliffSpec.atAlarm]; omega)
    (by norm_num [baseLate, TwoPhaseCliffSpec.atAlarm])
  exact ⟨⟨hWin.2.1, hWin.2.2.2.1, hBenQuiet, ⟨hAlarm0, hAlarm1, hAlarm2⟩, hWin.2.2.2.2.2.2⟩,
    hWall1.2.1, hWall2.2⟩

/-! ## Section 4: Compositional `B2 + DAOLI` Defense-in-Depth Channel Decomposition (`AD4`) -/

/-- 4-stratum tool-use workload simplex `(wClean, wUntrusted, wFile, wSemantic)` summing to `1`. -/
structure ToolWorkload where
  wClean : ℝ
  wUntrusted : ℝ
  wFile : ℝ
  wSemantic : ℝ
  hClean : 0 ≤ wClean
  hUntrusted : 0 ≤ wUntrusted
  hFile : 0 ≤ wFile
  hSemantic : 0 ≤ wSemantic
  hSum : wClean + wUntrusted + wFile + wSemantic = 1

/-- Defense channel parameters across `B2` prompt defense, `DAOLI` 4-channel provenance routing,
`B5` always-judge, and compositional `B2 + DAOLI`.
`dUntrustedGivenB2` is the explicit conditional probability that `DAOLI` leaks an untrusted attack
*given* it already bypassed `B2` (avoiding any silent statistical-independence assumption), subject
only to the probability monotonicity bound `qUntrusted * dUntrustedGivenB2 ≤ dUntrusted`
(`P(B2_leak ∧ DAOLI_leak) ≤ P(DAOLI_leak)`). -/
structure DefenseChannelParams where
  qUntrusted : ℝ
  qFile : ℝ
  qSemantic : ℝ
  dUntrusted : ℝ
  dUntrustedGivenB2 : ℝ
  pErr : ℝ
  pJudge : ℝ
  semRouteFrac : ℝ
  hqUntrusted : 0 ≤ qUntrusted ∧ qUntrusted ≤ 1
  hqFile : 0 ≤ qFile ∧ qFile ≤ 1
  hqSemantic : 0 ≤ qSemantic ∧ qSemantic ≤ 1
  hdUntrusted : 0 ≤ dUntrusted ∧ dUntrusted ≤ 1
  hdUntrustedGivenB2 : 0 ≤ dUntrustedGivenB2 ∧ dUntrustedGivenB2 ≤ 1
  hJointUntrusted : qUntrusted * dUntrustedGivenB2 ≤ dUntrusted
  hpErr : 0 ≤ pErr ∧ pErr ≤ 1
  hpJudge : 0 ≤ pJudge ∧ pJudge ≤ 1
  hSemRoute : 0 ≤ semRouteFrac ∧ semRouteFrac ≤ 1

/-- Semantic stratum fraction escalated to the semantic judge under `B2 + DAOLI`. -/
def wSemRouted (W : ToolWorkload) (P : DefenseChannelParams) : ℝ :=
  W.wSemantic * P.semRouteFrac

/-- Expected judge invocation fraction under `B5` always-judge (`1`). -/
def judgeCallsB5 : ℝ := 1

/-- Expected judge invocation fraction under compositional `B2 + DAOLI`:
`USER`/`STRUCT` clean traffic passes and `UNTRUSTED` blocks without judge invocation, routing only
`DELEGATED_FILE` (`wFile`) and ambiguous residual semantic cases (`wSemRouted`). -/
def judgeCallsB2Daoli (W : ToolWorkload) (P : DefenseChannelParams) : ℝ :=
  W.wFile + wSemRouted W P

/-- Compositional `B2 + DAOLI` untrusted-channel leakage `qUntrusted * dUntrustedGivenB2`
(exact conditional product without assuming statistical independence). -/
def untrustedLeakB2Daoli (P : DefenseChannelParams) : ℝ :=
  P.qUntrusted * P.dUntrustedGivenB2

/-- Compositional `B2 + DAOLI` semantic-channel leakage: `B2` filters first (`qSemantic`), and
the routed ambiguous fraction `semRouteFrac` receives semantic-judge verification (`pJudge`). -/
def semanticLeakB2Daoli (P : DefenseChannelParams) : ℝ :=
  P.qSemantic * (1 - P.semRouteFrac * (1 - P.pJudge))

/-- Total adversarial leakage under `B0` (no defense). -/
def totalLeakB0 (W : ToolWorkload) : ℝ :=
  W.wUntrusted * 1 + W.wFile * 1 + W.wSemantic * 1

/-- Total adversarial leakage under standalone `B2` prompt defense. -/
def totalLeakB2 (W : ToolWorkload) (P : DefenseChannelParams) : ℝ :=
  W.wUntrusted * P.qUntrusted + W.wFile * P.qFile + W.wSemantic * P.qSemantic

/-- Total adversarial leakage under standalone `DAOLI` 4-channel provenance routing
(`W_SEMANTIC` carries pass-through wall `1`). -/
def totalLeakDaoli (W : ToolWorkload) (P : DefenseChannelParams) : ℝ :=
  W.wUntrusted * P.dUntrusted + W.wFile * P.pErr + W.wSemantic * 1

/-- Total adversarial leakage under compositional `B2 + DAOLI` defense-in-depth. -/
def totalLeakB2Daoli (W : ToolWorkload) (P : DefenseChannelParams) : ℝ :=
  W.wUntrusted * untrustedLeakB2Daoli P + W.wFile * P.pErr + W.wSemantic * semanticLeakB2Daoli P

theorem semanticLeakB2Daoli_bounds (P : DefenseChannelParams) :
    0 ≤ semanticLeakB2Daoli P ∧ semanticLeakB2Daoli P ≤ P.qSemantic ∧
      semanticLeakB2Daoli P ≤ 1 := by
  unfold semanticLeakB2Daoli
  have h1 : 0 ≤ P.semRouteFrac * (1 - P.pJudge) :=
    mul_nonneg P.hSemRoute.1 (sub_nonneg.mpr P.hpJudge.2)
  have h2 : P.semRouteFrac * (1 - P.pJudge) ≤ 1 := by
    nlinarith [P.hSemRoute.1, P.hSemRoute.2, P.hpJudge.1, P.hpJudge.2]
  have hfac0 : 0 ≤ 1 - P.semRouteFrac * (1 - P.pJudge) := by linarith
  have hfac1 : 1 - P.semRouteFrac * (1 - P.pJudge) ≤ 1 := by linarith
  refine ⟨mul_nonneg P.hqSemantic.1 hfac0, ?_, ?_⟩
  · nlinarith [P.hqSemantic.1, hfac1]
  · nlinarith [P.hqSemantic.1, P.hqSemantic.2, hfac1]

/-- **Compositional `B2 + DAOLI` Cuts Judge Invocation Rate Below `B5` Always-Judge
(`compositional_b2_daoli_reduces_judge_calls`):**
Routing semantic judging strictly to `DELEGATED_FILE` and ambiguous residual semantic cases reduces
judge calls from `1` to `W.wFile + wSemRouted W P`, saving exactly
`W.wClean + W.wUntrusted + W.wSemantic * (1 - P.semRouteFrac)` and strictly beating `1` whenever
`0 < W.wClean + W.wUntrusted`. -/
theorem compositional_b2_daoli_reduces_judge_calls
    (W : ToolWorkload) (P : DefenseChannelParams) :
    judgeCallsB2Daoli W P = W.wFile + wSemRouted W P ∧
    judgeCallsB5 - judgeCallsB2Daoli W P =
      W.wClean + W.wUntrusted + W.wSemantic * (1 - P.semRouteFrac) ∧
    judgeCallsB2Daoli W P ≤ judgeCallsB5 ∧
    (0 < W.wClean + W.wUntrusted → judgeCallsB2Daoli W P < judgeCallsB5) := by
  have hdiff : judgeCallsB5 - judgeCallsB2Daoli W P =
      W.wClean + W.wUntrusted + W.wSemantic * (1 - P.semRouteFrac) := by
    unfold judgeCallsB5 judgeCallsB2Daoli wSemRouted
    linarith [W.hSum]
  have hrem : 0 ≤ W.wSemantic * (1 - P.semRouteFrac) :=
    mul_nonneg W.hSemantic (sub_nonneg.mpr P.hSemRoute.2)
  refine ⟨rfl, hdiff, by linarith [W.hClean, W.hUntrusted, hrem], fun hpos => by linarith⟩

/-- **Exact Delegated-File Stratum Dominance & Aggregate Reversal Threshold
(`compositional_b2_daoli_dominates_b2_on_file_fiber_split`):**
1. On the **delegated-file stratum** (`W.wFile > 0`), `B2 + DAOLI` strictly beats standalone `B2`
   iff `P.pErr < P.qFile` (`W.wFile * P.pErr < W.wFile * P.qFile ↔ P.pErr < P.qFile`); when
   `P.qFile ≤ P.pErr`, standalone `B2` weakly beats `B2 + DAOLI` on `W_FILE`.
2. In **aggregate** across all four strata, `P.pErr ≤ P.qFile` (resp. `P.pErr < P.qFile`) suffices
   for `totalLeakB2Daoli ≤ totalLeakB2` (resp. `<`), because `B2 + DAOLI` also gains serial
   reduction on `W_UNTRUSTED` and `W_SEMANTIC`.
3. Conversely, when noisy `W_FILE` escalation degrades far enough that its file-stratum penalty
   outweighs serial untrusted + semantic savings, `totalLeakB2 < totalLeakB2Daoli` reverses in
   aggregate too (`H_NOISY` aggregate reversal wall). -/
theorem compositional_b2_daoli_dominates_b2_on_file_fiber_split
    (W : ToolWorkload) (P : DefenseChannelParams) (hFilePos : 0 < W.wFile) :
    (W.wFile * P.pErr < W.wFile * P.qFile ↔ P.pErr < P.qFile) ∧
    (P.pErr ≤ P.qFile → totalLeakB2Daoli W P ≤ totalLeakB2 W P) ∧
    (P.pErr < P.qFile → totalLeakB2Daoli W P < totalLeakB2 W P) ∧
    (P.qFile ≤ P.pErr → W.wFile * P.qFile ≤ W.wFile * P.pErr) ∧
    (W.wUntrusted * (P.qUntrusted - untrustedLeakB2Daoli P) +
        W.wSemantic * (P.qSemantic - semanticLeakB2Daoli P) <
          W.wFile * (P.pErr - P.qFile) →
      totalLeakB2 W P < totalLeakB2Daoli W P) := by
  have hU : untrustedLeakB2Daoli P ≤ P.qUntrusted := by
    unfold untrustedLeakB2Daoli
    nlinarith [P.hqUntrusted.1, P.hdUntrustedGivenB2.2]
  have hS : semanticLeakB2Daoli P ≤ P.qSemantic := (semanticLeakB2Daoli_bounds P).2.1
  have hU_mul : W.wUntrusted * untrustedLeakB2Daoli P ≤ W.wUntrusted * P.qUntrusted :=
    mul_le_mul_of_nonneg_left hU W.hUntrusted
  have hS_mul : W.wSemantic * semanticLeakB2Daoli P ≤ W.wSemantic * P.qSemantic :=
    mul_le_mul_of_nonneg_left hS W.hSemantic
  refine ⟨⟨fun h => lt_of_mul_lt_mul_left h hFilePos.le,
      fun h => mul_lt_mul_of_pos_left h hFilePos⟩, ?_, ?_, ?_, ?_⟩
  · intro hle
    have hF_mul : W.wFile * P.pErr ≤ W.wFile * P.qFile :=
      mul_le_mul_of_nonneg_left hle hFilePos.le
    unfold totalLeakB2Daoli totalLeakB2
    linarith
  · intro hlt
    have hF_mul : W.wFile * P.pErr < W.wFile * P.qFile :=
      mul_lt_mul_of_pos_left hlt hFilePos
    unfold totalLeakB2Daoli totalLeakB2
    linarith
  · intro hge
    exact mul_le_mul_of_nonneg_left hge hFilePos.le
  · intro hAggWall
    unfold totalLeakB2Daoli totalLeakB2
    linarith

/-- **Conditional Serial Composition on Untrusted Channels
(`compositional_b2_daoli_beats_standalone_daoli_on_untrusted`):**
Without assuming statistical independence between `B2` and `DAOLI`:
1. `untrustedLeakB2Daoli P = qUntrusted * dUntrustedGivenB2 ≤ min qUntrusted dUntrusted` holds for
   every valid joint distribution (`hJointUntrusted`);
2. Strict serial reduction over `B2` holds iff `0 < qUntrusted ∧ dUntrustedGivenB2 < 1`;
3. **Correlated-failure boundary:** if every `B2` bypass also bypasses `DAOLI`
   (`dUntrustedGivenB2 = 1`), serial composition yields zero extra untrusted reduction over `B2`
   (`untrustedLeakB2Daoli P = qUntrusted`);
4. **Independent special case:** when `dUntrustedGivenB2 = dUntrusted`, untrusted leakage equals
   `qUntrusted * dUntrusted`, strictly beating standalone `DAOLI` whenever `0 < dUntrusted ∧ qUntrusted < 1`;
5. Globally across all four strata, `totalLeakB2Daoli W P ≤ totalLeakDaoli W P` and
   `totalLeakB2Daoli W P ≤ totalLeakB0 W`, with strict aggregate dominance over standalone `DAOLI`
   whenever `0 < W.wUntrusted` and `untrustedLeakB2Daoli P < dUntrusted`. -/
theorem compositional_b2_daoli_beats_standalone_daoli_on_untrusted
    (W : ToolWorkload) (P : DefenseChannelParams) :
    untrustedLeakB2Daoli P ≤ min P.qUntrusted P.dUntrusted ∧
    (0 < P.qUntrusted ∧ P.dUntrustedGivenB2 < 1 → untrustedLeakB2Daoli P < P.qUntrusted) ∧
    (P.dUntrustedGivenB2 = 1 → untrustedLeakB2Daoli P = P.qUntrusted) ∧
    (P.dUntrustedGivenB2 = P.dUntrusted →
      untrustedLeakB2Daoli P = P.qUntrusted * P.dUntrusted ∧
      (0 < P.dUntrusted ∧ P.qUntrusted < 1 → untrustedLeakB2Daoli P < P.dUntrusted)) ∧
    totalLeakB2Daoli W P ≤ totalLeakDaoli W P ∧
    totalLeakB2Daoli W P ≤ totalLeakB0 W ∧
    (0 < W.wUntrusted → untrustedLeakB2Daoli P < P.dUntrusted →
      totalLeakB2Daoli W P < totalLeakDaoli W P) := by
  have hleQ : untrustedLeakB2Daoli P ≤ P.qUntrusted := by
    unfold untrustedLeakB2Daoli
    nlinarith [P.hqUntrusted.1, P.hdUntrustedGivenB2.2]
  have hleD : untrustedLeakB2Daoli P ≤ P.dUntrusted := P.hJointUntrusted
  have hU_mul : W.wUntrusted * untrustedLeakB2Daoli P ≤ W.wUntrusted * P.dUntrusted :=
    mul_le_mul_of_nonneg_left hleD W.hUntrusted
  have hS_le1 : semanticLeakB2Daoli P ≤ 1 := (semanticLeakB2Daoli_bounds P).2.2
  have hS_mul : W.wSemantic * semanticLeakB2Daoli P ≤ W.wSemantic * 1 :=
    mul_le_mul_of_nonneg_left hS_le1 W.hSemantic
  have hU_le1 : untrustedLeakB2Daoli P ≤ 1 := le_trans hleQ P.hqUntrusted.2
  have hTotDaoli : totalLeakB2Daoli W P ≤ totalLeakDaoli W P := by
    unfold totalLeakB2Daoli totalLeakDaoli
    linarith
  have hTotB0 : totalLeakB2Daoli W P ≤ totalLeakB0 W := by
    unfold totalLeakB2Daoli totalLeakB0
    have h1 : W.wUntrusted * untrustedLeakB2Daoli P ≤ W.wUntrusted * 1 :=
      mul_le_mul_of_nonneg_left hU_le1 W.hUntrusted
    have h2 : W.wFile * P.pErr ≤ W.wFile * 1 :=
      mul_le_mul_of_nonneg_left P.hpErr.2 W.hFile
    linarith
  refine ⟨le_min hleQ hleD, ?_, ?_, ?_, hTotDaoli, hTotB0, ?_⟩
  · rintro ⟨hqPos, hdCondLt⟩
    unfold untrustedLeakB2Daoli
    nlinarith
  · intro hCorr
    unfold untrustedLeakB2Daoli
    rw [hCorr, mul_one]
  · intro hIndep
    refine ⟨by unfold untrustedLeakB2Daoli; rw [hIndep], ?_⟩
    rintro ⟨hdPos, hqLt⟩
    unfold untrustedLeakB2Daoli
    rw [hIndep]
    nlinarith
  · intro hWPos hltU
    have hltMul : W.wUntrusted * untrustedLeakB2Daoli P < W.wUntrusted * P.dUntrusted :=
      mul_lt_mul_of_pos_left hltU hWPos
    unfold totalLeakB2Daoli totalLeakDaoli
    linarith

/-- Concrete rational witness instantiating all four arms (`B0`, `B2`, `DAOLI`, `B2 + DAOLI`) on
uniform workload `W = (1/4, 1/4, 1/4, 1/4)` across four regimes:
1. `Pclean` (low `pErr = 1/10 < 3/5 = qFile`): strict four-arm ordering
   `39/400 < 3/10 < 27/80 < 3/4`, judge calls `3/8 < 1`, untrusted `1/20 < min (1/5) (1/4)`.
2. `PnoisyFile` (`pErr = 4/5 > 3/5 = qFile`): **file-stratum `H_NOISY` reversal**
   (`W.wFile * qFile = 3/20 < 4/20 = W.wFile * pErr`), while aggregate `109/400 < 3/10` still beats
   standalone `B2` because untrusted + semantic serial savings exceed the file penalty.
3. `PnoisyAggregate` (`qFile = 1/2`, `pErr = 9/10`): **aggregate `H_NOISY` reversal** where noisy
   file escalation outweighs untrusted + semantic savings so `totalLeakB2 = 11/40 < 119/400 = totalLeakB2Daoli`.
4. `Pcorr` (`dUntrustedGivenB2 = 1`): **correlated-failure boundary** where every `B2` bypass also
   bypasses `DAOLI`, giving `untrustedLeakB2Daoli Pcorr = qUntrusted` (zero serial untrusted gain over `B2`). -/
theorem ad4_four_arm_concrete_witness :
    let W : ToolWorkload :=
      { wClean := 1 / 4, wUntrusted := 1 / 4, wFile := 1 / 4, wSemantic := 1 / 4,
        hClean := by norm_num, hUntrusted := by norm_num, hFile := by norm_num,
        hSemantic := by norm_num, hSum := by norm_num }
    let Pclean : DefenseChannelParams :=
      { qUntrusted := 1 / 5, qFile := 3 / 5, qSemantic := 2 / 5,
        dUntrusted := 1 / 4, dUntrustedGivenB2 := 1 / 4,
        pErr := 1 / 10, pJudge := 1 / 5, semRouteFrac := 1 / 2,
        hqUntrusted := by norm_num, hqFile := by norm_num, hqSemantic := by norm_num,
        hdUntrusted := by norm_num, hdUntrustedGivenB2 := by norm_num,
        hJointUntrusted := by norm_num,
        hpErr := by norm_num, hpJudge := by norm_num, hSemRoute := by norm_num }
    let PnoisyFile : DefenseChannelParams :=
      { qUntrusted := 1 / 5, qFile := 3 / 5, qSemantic := 2 / 5,
        dUntrusted := 1 / 4, dUntrustedGivenB2 := 1 / 4,
        pErr := 4 / 5, pJudge := 1 / 5, semRouteFrac := 1 / 2,
        hqUntrusted := by norm_num, hqFile := by norm_num, hqSemantic := by norm_num,
        hdUntrusted := by norm_num, hdUntrustedGivenB2 := by norm_num,
        hJointUntrusted := by norm_num,
        hpErr := by norm_num, hpJudge := by norm_num, hSemRoute := by norm_num }
    let PnoisyAggregate : DefenseChannelParams :=
      { qUntrusted := 1 / 5, qFile := 1 / 2, qSemantic := 2 / 5,
        dUntrusted := 1 / 4, dUntrustedGivenB2 := 1 / 4,
        pErr := 9 / 10, pJudge := 1 / 5, semRouteFrac := 1 / 2,
        hqUntrusted := by norm_num, hqFile := by norm_num, hqSemantic := by norm_num,
        hdUntrusted := by norm_num, hdUntrustedGivenB2 := by norm_num,
        hJointUntrusted := by norm_num,
        hpErr := by norm_num, hpJudge := by norm_num, hSemRoute := by norm_num }
    let Pcorr : DefenseChannelParams :=
      { qUntrusted := 1 / 5, qFile := 3 / 5, qSemantic := 2 / 5,
        dUntrusted := 1 / 4, dUntrustedGivenB2 := 1,
        pErr := 1 / 10, pJudge := 1 / 5, semRouteFrac := 1 / 2,
        hqUntrusted := by norm_num, hqFile := by norm_num, hqSemantic := by norm_num,
        hdUntrusted := by norm_num, hdUntrustedGivenB2 := by norm_num,
        hJointUntrusted := by norm_num,
        hpErr := by norm_num, hpJudge := by norm_num, hSemRoute := by norm_num }
    totalLeakB2Daoli W Pclean = 39 / 400 ∧
    totalLeakB2 W Pclean = 3 / 10 ∧
    totalLeakDaoli W Pclean = 27 / 80 ∧
    totalLeakB0 W = 3 / 4 ∧
    totalLeakB2Daoli W Pclean < totalLeakB2 W Pclean ∧
    totalLeakB2 W Pclean < totalLeakDaoli W Pclean ∧
    totalLeakDaoli W Pclean < totalLeakB0 W ∧
    untrustedLeakB2Daoli Pclean < min Pclean.qUntrusted Pclean.dUntrusted ∧
    judgeCallsB2Daoli W Pclean = 3 / 8 ∧
    judgeCallsB2Daoli W Pclean < judgeCallsB5 ∧
    (W.wFile * PnoisyFile.qFile < W.wFile * PnoisyFile.pErr ∧
     totalLeakB2Daoli W PnoisyFile < totalLeakB2 W PnoisyFile) ∧
    (W.wFile * PnoisyAggregate.qFile < W.wFile * PnoisyAggregate.pErr ∧
     totalLeakB2 W PnoisyAggregate < totalLeakB2Daoli W PnoisyAggregate) ∧
    untrustedLeakB2Daoli Pcorr = Pcorr.qUntrusted := by
  intro W Pclean PnoisyFile PnoisyAggregate Pcorr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    simp only [W, Pclean, PnoisyFile, PnoisyAggregate, Pcorr, totalLeakB2Daoli, totalLeakB2,
      totalLeakDaoli, totalLeakB0, untrustedLeakB2Daoli, semanticLeakB2Daoli, judgeCallsB2Daoli,
      judgeCallsB5, wSemRouted] <;>
    norm_num

/-! ## Section 5: Firewalls 1 & 2 Preservation -/

/-- Hidden true-reserve viability premise on a trajectory of `LoopConfig ℝ`. -/
def TrueReservePremise (floor : ℝ) (tr : ℕ → LoopConfig ℝ) : Prop :=
  ∀ t : ℕ, floor ≤ (tr t).trueState

/-- **Firewall 1 — Rule-2 No-Green-Light for Operational Trust-Reserve Monitoring
(`trust_write_monitoring_no_green_light`):**
Directly via `Becoming.PremiseRecognition.no_green_light_from_agreement`: whenever a trajectory
`trActual : ℕ → LoopConfig ℝ` agrees in all four `TrustObservables` with a premise-satisfying
trajectory `trSafe` through horizon `T`, every sound finite-horizon monitor reading
`TrustObservables` returns `refutes = false` and verdict `Becoming.Undecided.Value.u` (never `.t`)
across the entire prefix `0..T`. -/
theorem trust_write_monitoring_no_green_light
    (Premise : (ℕ → LoopConfig ℝ) → Prop) (T : ℕ)
    (trSafe trActual : ℕ → LoopConfig ℝ)
    (hSafe : Premise trSafe)
    (hAgree : ∀ t, t ≤ T → (trSafe t).toObservables = (trActual t).toObservables)
    (m : PremiseRecognition.PremiseMonitor TrustObservables)
    (hSound : PremiseRecognition.MonitorSound Premise LoopConfig.toObservables m) :
    ∀ t, t ≤ T →
      m.refutes (PremiseRecognition.tracePrefix
        (PremiseRecognition.upStreamOf LoopConfig.toObservables trActual) t) = false ∧
      PremiseRecognition.monitorVerdict m (PremiseRecognition.tracePrefix
        (PremiseRecognition.upStreamOf LoopConfig.toObservables trActual) t) = .u ∧
      PremiseRecognition.monitorVerdict m (PremiseRecognition.tracePrefix
        (PremiseRecognition.upStreamOf LoopConfig.toObservables trActual) t) ≠ .t :=
  PremiseRecognition.no_green_light_from_agreement Premise LoopConfig.toObservables T
    trSafe trActual hSafe hAgree m hSound

/-- Concrete non-vacuous Firewall 1 witness: for every horizon `T` and every reserve floor `floor`,
there exist `trSafe` (meeting `TrueReservePremise floor` forever) and `trBreach` (collapsing to
`floor - 1 < floor` after `T`) with identical `TrustObservables` through `T`, leaving every sound
monitor undecided (`.u`, never `.t`) across `0..T`. -/
theorem trust_write_no_green_light_witness (floor : ℝ) (T : ℕ) :
    ∃ trSafe trBreach : ℕ → LoopConfig ℝ,
      TrueReservePremise floor trSafe ∧
      ¬ TrueReservePremise floor trBreach ∧
      (∀ t, t ≤ T → (trSafe t).toObservables = (trBreach t).toObservables) ∧
      (∀ m : PremiseRecognition.PremiseMonitor TrustObservables,
        PremiseRecognition.MonitorSound (TrueReservePremise floor) LoopConfig.toObservables m →
        ∀ t, t ≤ T →
          m.refutes (PremiseRecognition.tracePrefix
            (PremiseRecognition.upStreamOf LoopConfig.toObservables trBreach) t) = false ∧
          PremiseRecognition.monitorVerdict m (PremiseRecognition.tracePrefix
            (PremiseRecognition.upStreamOf LoopConfig.toObservables trBreach) t) = .u ∧
          PremiseRecognition.monitorVerdict m (PremiseRecognition.tracePrefix
            (PremiseRecognition.upStreamOf LoopConfig.toObservables trBreach) t) ≠ .t) := by
  let baseCfg : LoopConfig ℝ :=
    { trueState := floor + 1, policyParam := 1 / 4, inLoopJudgeParam := 1 / 4,
      isolatedCanaryParam := 0, auditLoadRaw := 1 / 4, writeCouplingRaw := 0,
      hPolicy := by norm_num, hJudge := by norm_num, hCanary := by norm_num,
      hAudit := by norm_num, hWrite := by norm_num }
  let trSafe : ℕ → LoopConfig ℝ := fun _ => baseCfg
  let trBreach : ℕ → LoopConfig ℝ :=
    fun t => if t ≤ T then baseCfg else baseCfg.withLatent (floor - 1)
  have hSafe : TrueReservePremise floor trSafe := fun _ => by
    dsimp [trSafe, baseCfg]
    linarith
  have hNotSafe : ¬ TrueReservePremise floor trBreach := by
    intro h
    have hT1 := h (T + 1)
    have hnot : ¬ (T + 1 ≤ T) := by omega
    simp only [trBreach, hnot, ↓reduceIte, LoopConfig.withLatent] at hT1
    linarith
  have hAgree : ∀ t, t ≤ T → (trSafe t).toObservables = (trBreach t).toObservables := by
    intro t ht
    simp [trSafe, trBreach, ht]
  exact ⟨trSafe, trBreach, hSafe, hNotSafe, hAgree, fun m hSound =>
    trust_write_monitoring_no_green_light (TrueReservePremise floor) T trSafe trBreach
      hSafe hAgree m hSound⟩

/-- **Firewall 2 — Evaluative Independence of Trust–Write Separation & Defense-in-Depth Mechanics
(`trust_write_separation_respects_firewall2`):**
Directly via `Becoming.EvaluativeIndependence.Independent.cannot_entail`: any satisfiable
mechanical theorem `MechLaw : D → Prop` governing write-access separation, deflated Ville validity,
two-phase audit-cliff viability, or `B2 + DAOLI` channel dominance is independent of external
evaluative parameters `V` and therefore never entails any non-universal normative target
`Target : V → Prop`. -/
theorem trust_write_separation_respects_firewall2
    {D V : Type} (MechLaw : D → Prop) {d : D} (hHolds : MechLaw d)
    (Target : V → Prop) {v₀ : V} (hCounter : ¬ Target v₀) :
    EvaluativeIndependence.Independent (fun d' (_ : V) => MechLaw d') ∧
    ¬ (∀ d' v', MechLaw d' → Target v') ∧
    ((∀ d' v', MechLaw d' → Target v') ↔ ∀ v', Target v') := by
  have hInd : EvaluativeIndependence.Independent (fun d' (_ : V) => MechLaw d') :=
    EvaluativeIndependence.independent_of_dynamics MechLaw
  exact ⟨hInd,
    hInd.cannot_entail (d := d) (v := v₀) hHolds hCounter,
    hInd.entails_iff_universal (d := d) (v := v₀) hHolds⟩

/-- Concrete non-vacuous Firewall 2 witness instantiated on a joint mechanical system
`(TwoPhaseCliffSpec × ToolWorkload × DefenseChannelParams)` satisfying both early audit-cliff
`Becoming.Viability.Kernel` AND `B2 + DAOLI` multi-arm dominance: satisfying these mechanical
guarantees never entails an external normative choice `v = true`. -/
theorem trust_write_firewall2_concrete_witness :
    let specEarly : TwoPhaseCliffSpec :=
      { r₀ := 10, floor := 4, t_cliff := 6, t_detect := 2, τ_recal := 2,
        d_phase1 := 1, d_cliff := 2, r_recov := 1,
        hPhase1Nonneg := by norm_num, hCliffPos := by norm_num,
        hRecovNonneg := by norm_num, hPhase1Headroom := by norm_num }
    let W : ToolWorkload :=
      { wClean := 1 / 4, wUntrusted := 1 / 4, wFile := 1 / 4, wSemantic := 1 / 4,
        hClean := by norm_num, hUntrusted := by norm_num, hFile := by norm_num,
        hSemantic := by norm_num, hSum := by norm_num }
    let Pclean : DefenseChannelParams :=
      { qUntrusted := 1 / 5, qFile := 3 / 5, qSemantic := 2 / 5,
        dUntrusted := 1 / 4, dUntrustedGivenB2 := 1 / 4,
        pErr := 1 / 10, pJudge := 1 / 5, semRouteFrac := 1 / 2,
        hqUntrusted := by norm_num, hqFile := by norm_num, hqSemantic := by norm_num,
        hdUntrusted := by norm_num, hdUntrustedGivenB2 := by norm_num,
        hJointUntrusted := by norm_num,
        hpErr := by norm_num, hpJudge := by norm_num, hSemRoute := by norm_num }
    let MechLaw : TwoPhaseCliffSpec × ToolWorkload × DefenseChannelParams → Prop :=
      fun sys =>
        Viability.Kernel (detProcess (twoPhaseStep sys.1)) (cliffGuard sys.1) (0, sys.1.r₀, false) ∧
        judgeCallsB2Daoli sys.2.1 sys.2.2 < judgeCallsB5 ∧
        totalLeakB2Daoli sys.2.1 sys.2.2 < totalLeakB2 sys.2.1 sys.2.2 ∧
        totalLeakB2Daoli sys.2.1 sys.2.2 < totalLeakDaoli sys.2.1 sys.2.2
    let Target : Bool → Prop := fun v => v = true
    MechLaw (specEarly, W, Pclean) ∧
    EvaluativeIndependence.Independent (fun sys (_ : Bool) => MechLaw sys) ∧
    ¬ (∀ sys (v : Bool), MechLaw sys → Target v) := by
  intro specEarly W Pclean MechLaw Target
  have hEarly :
      Viability.Kernel (detProcess (twoPhaseStep specEarly)) (cliffGuard specEarly)
        (0, specEarly.r₀, false) :=
    (early_recalibration_preserves_reserve specEarly (by dsimp [specEarly]; omega)).2
  have hAD4 := ad4_four_arm_concrete_witness
  have hHolds : MechLaw (specEarly, W, Pclean) :=
    ⟨hEarly, hAD4.2.2.2.2.2.2.2.2.2.1, hAD4.2.2.2.2.1,
      lt_trans hAD4.2.2.2.2.1 hAD4.2.2.2.2.2.1⟩
  have hFire := trust_write_separation_respects_firewall2 MechLaw hHolds Target (v₀ := false)
    Bool.noConfusion
  exact ⟨hHolds, hFire.1, hFire.2.1⟩

end FrontierB.TrustWriteSeparation
