import QuantumDeepFoundations.SpatialCollapseAndMicrocausality
import CausalSpaceProjection
import ConstructiveSynthesis.VilleSupermartingale
import ConstructiveSynthesis.WaldChernoffDetection
import OperationalSpace.Base
import OperationalSpace.Classicality
import OperationalSpace.SimplexBase
import Becoming.Kernel.Modal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Quantitative Empirical Envelopes, Non-Entailment & Open-Future Guard Interface (`QuantumFrontierFoundations.QuantitativeFirewallEnvelopes`)

Path 3 of `QuantumFrontierFoundations` (`CFP8`, Seeing the Way `见道`). Formalizes:

1. **Part A — Quantitative Model–World Boundary (`验 ⊭`: Ville & Wald–Chernoff Envelopes):**
   - **Sequential Ville Anytime-Valid Refutation (`csl_ville_general_typeI_bound`,
     `csl_ville_anytime_typeI_bound`):** Connects `SpatialCollapseAndMicrocausality.SpatialCSLParams`
     to `ConstructiveSynthesis.Ville` (`treeProb`, `crossed`, `IsNonnegSupermartingale`,
     `anytime_ville_inequality`, `kt_jeffreys_eprocess_anytime_valid`). For any tested CSL threshold
     `p₀ = (lam₀, rC₀)` and horizon `T`, any nonnegative supermartingale `M` (`M [] ≤ 1`) or the
     composite-null Jeffreys/KT e-process tuned to `cslFringeErrorProb p₀ t` controls Type-I false
     refutation uniformly at `≤ α` across all sub-threshold collapse laws (`p.lam ≤ p₀.lam`,
     `p₀.rC ≤ p.rC`).
   - **Quadratic Weak-Signal KL Bound & Wald–Chernoff Window (`binaryKL_le_chiSq`,
     `binaryKL_half_quadratic_csl_bound`, `csl_quantitative_wald_chernoff_window`,
     `finite_observations_never_certify_zero_collapse`):** Proves `binaryKL p q ≤ (p - q)^2 / (q (1 - q))`
     and `binaryKL (1/2 - cslFringeErrorProb p t) (1/2) ≤ (spatialCollapseRate p * t)^2`. For ANY
     finite sample budget `N : ℕ`, confidence `α ∈ (0, 1)`, power ceiling `β` (`α + β < 1`), and
     any per-shot KL curve `D_KL` bounded near `0` by `C₁ * x + C₂ * x^2` (covering both linear and
     quadratic weak-signal scaling), strictly positive `(lam, rC) > 0` keep expected cumulative LLR
     strictly below `log (1 / α)` and force `N < expectedStop` under `WaldChernoff.wald_chernoff_lower_bound`.
   - **Unified Empirical Boundary (`csl_finite_prefix_and_collapse_window`):** Joins the
     `CausalSpaceProjection` / `CausalFlowPhysics` finite-prefix wall (`AlwaysProductIsolated` vs.
     `bellReleaseTrace`) with the quantitative Wald–Chernoff + calorimetric heating window.

2. **Part B — Is–Ought Separation (`独 ⊭`) & Constructive `OpenFutureGuardInterface` (`构用`):**
   - **Non-Entailment (`frontier_physics_cannot_entail_target`, `frontier_evaluative_non_entails`):**
     Proves via `Becoming.Kernel.Modal.ParamIndep` and `OperationalSpace.metaethical_firewall_universal`
     that any evaluation-free physical law over `FrontierLaw` obeys `ParamIndep` and never entails
     `Becoming.Unrestricted` or any evaluative target admitting a counter-instance.
   - **Constructive Post-Orientation Design (`OpenFutureGuardInterface`,
     `open_future_guard_probe_sound`, `open_future_guard_bounds_capture_given_orientation`,
     `open_future_guard_alarm_or_bounded`):** Bundles an explicitly external normative commitment
     `holdsOpenFuture : Prop` (not derived from physics), a `PositiveUnitMap` channel obeying
     `baseDist_dpi`, an unaliased counterfactual probe `Effect`, and post-commit reread stability;
     proves that **given** `holdsOpenFuture` and a quiet probe, DPI and Helstrom bounds strictly
     certify bounded capture drift `≤ rereadTol` across all physical effects, while an explicit
     classical-simplex countermodel (`unorientedCaptureGuard`,
     `physics_without_orientation_admits_capture_loop`) proves that physics alone without
     `holdsOpenFuture` admits silent capture loops (`rereadTol < baseDist`) with zero probe signal.

**Explicit Scope & Limitations (Rule 2):**
This Phase 1 module (`EXACT_LEAN=0` awaiting Phase 2 `lake` compilation) does NOT prove empirical
satisfaction of `UnaliasedSensitivity` or `ActionAbsCont` from finite logs, does NOT prove 4D
interacting Yang–Mills AQFT existence or curved-spacetime quantum gravity, and never certifies
`lam = 0` from any finite observation sequence (`Finite ⊭ Eternal`, `Dynamics ⊭ Orientation`).
-/

namespace QuantumFrontierFoundations

open scoped Matrix Kronecker BigOperators
open OperationalSpace
open OperationalSpace.SimplexBase
open OperationalSpace.Models.QuantumL3
open QuantumOperatorLayer
open QuantumDeepFoundations
open QuantumOnticFoundations
open CausalSpaceProjection
open CausalFlowPhysics
open ConstructiveSynthesis.Ville
open ConstructiveSynthesis.WaldChernoff
open Becoming.Kernel.Modal

/-! ## Part A.1: Sequential Ville Anytime-Valid Refutation Envelopes (`验 ⊭`) -/

/-- Interferometric `X`-basis fringe-error probability `(1 - exp(-Γ_loc(p) * t)) / 2` induced by
coupled spatial CSL parameters `p : SpatialCSLParams` over evolution time `t`. -/
noncomputable def cslFringeErrorProb (p : SpatialCSLParams) (t : ℝ) : ℝ :=
  (1 - Real.exp (-(spatialCollapseRate p * t))) / 2

theorem cslFringeErrorProb_bounds (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ cslFringeErrorProb p t ∧ cslFringeErrorProb p t < 1 / 2 := by
  have hrate : 0 ≤ spatialCollapseRate p := spatialCollapseRate_nonneg p
  have hprod : 0 ≤ spatialCollapseRate p * t := mul_nonneg hrate ht
  have hexp_pos : 0 < Real.exp (-(spatialCollapseRate p * t)) := Real.exp_pos _
  have hexp_le : Real.exp (-(spatialCollapseRate p * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hprod)
  unfold cslFringeErrorProb
  exact ⟨by linarith, by linarith⟩

theorem cslFringeErrorProb_pos (p : SpatialCSLParams) (t : ℝ) (ht : 0 < t) (hdx : p.dx ≠ 0) :
    0 < cslFringeErrorProb p t := by
  have hrate : 0 < spatialCollapseRate p := spatialCollapseRate_pos p hdx
  have hprod : 0 < spatialCollapseRate p * t := mul_pos hrate ht
  have hexp_lt : Real.exp (-(spatialCollapseRate p * t)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hprod)
  unfold cslFringeErrorProb
  linarith

theorem cslFringeErrorProb_mono (p p₀ : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t)
    (hlam : p.lam ≤ p₀.lam) (hrC : p₀.rC ≤ p.rC) (hdx : p.dx = p₀.dx) :
    cslFringeErrorProb p t ≤ cslFringeErrorProb p₀ t := by
  let pMid : SpatialCSLParams := ⟨p.lam, p.hlam, p₀.rC, p₀.hrC, p.m, p.hm, p.hbar, p.hhbar, p₀.dx⟩
  have h1 : spatialCollapseRate p ≤ spatialCollapseRate pMid :=
    spatialCollapseRate_antimono_rC pMid p rfl hdx.symm hrC
  have h2 : spatialCollapseRate pMid ≤ spatialCollapseRate p₀ :=
    spatialCollapseRate_mono_lam pMid p₀ rfl rfl hlam
  have hrate : spatialCollapseRate p ≤ spatialCollapseRate p₀ := le_trans h1 h2
  have hprod : spatialCollapseRate p * t ≤ spatialCollapseRate p₀ * t :=
    mul_le_mul_of_nonneg_right hrate ht
  have hexp : Real.exp (-(spatialCollapseRate p₀ * t)) ≤ Real.exp (-(spatialCollapseRate p * t)) :=
    Real.exp_le_exp.mpr (neg_le_neg hprod)
  unfold cslFringeErrorProb
  linarith

/-- General finite-horizon Ville Type-I false-refutation control for any nonnegative supermartingale
`M` (`M [] ≤ 1`) over any finite observation alphabet `Obs`. -/
theorem csl_ville_general_typeI_bound {Obs : Type*} [Fintype Obs]
    (K : List Obs → ObservationalFidelity.FinDist Obs)
    (M : List Obs → ℝ) {α : ℝ} (hα : 0 < α)
    (hsm : IsNonnegSupermartingale K M) (hinit : M [] ≤ 1) (T : ℕ) :
    treeProb K (crossed M (1 / α)) [] T ≤ α :=
  anytime_ville_inequality K M hα hsm hinit T

/-- **Constructive Sequential Refutation Envelope (`csl_ville_anytime_typeI_bound`):**
Tuned to a tested spatial CSL threshold `p₀ = (lam₀, rC₀)` (`p₀.dx ≠ 0`, `0 < t`), both:
1. Any nonnegative supermartingale `M` (`M [] ≤ 1`) adapted to a sub-threshold CSL stream `p`
   (`p.lam ≤ p₀.lam`, `p₀.rC ≤ p.rC`, `p.dx = p₀.dx`), and
2. The explicit Jeffreys/Krichevsky–Trofimov e-process tuned to `cslFringeErrorProb p₀ t`,
control the Type-I probability of crossing `1 / α` at every horizon `T : ℕ` uniformly by `≤ α`. -/
theorem csl_ville_anytime_typeI_bound
    (p₀ p : SpatialCSLParams) (t α : ℝ) (ht : 0 < t) (hdx : p₀.dx ≠ 0) (hα : 0 < α)
    (hlam : p.lam ≤ p₀.lam) (hrC : p₀.rC ≤ p.rC) (hpDx : p.dx = p₀.dx)
    (M : List Bool → ℝ)
    (hsm : IsNonnegSupermartingale
      (fun _ => bernoulliDist (cslFringeErrorProb p t)
        (cslFringeErrorProb_bounds p t ht.le).1
        (by linarith [(cslFringeErrorProb_bounds p t ht.le).2])) M)
    (hinit : M [] ≤ 1) (T : ℕ) :
    let Ksub : List Bool → ObservationalFidelity.FinDist Bool :=
      fun _ => bernoulliDist (cslFringeErrorProb p t)
        (cslFringeErrorProb_bounds p t ht.le).1
        (by linarith [(cslFringeErrorProb_bounds p t ht.le).2])
    let pNull : ℝ := cslFringeErrorProb p₀ t
    treeProb Ksub (crossed M (1 / α)) [] T ≤ α ∧
    treeProb Ksub
      (crossed (bernoulliEProcess pNull
        (ktForecast pNull (1 / 2) 1 (max pNull (1 - (1 : ℝ) / 10 ^ 9)))) (1 / α))
      [] T ≤ α := by
  have hp0Pos : 0 < cslFringeErrorProb p₀ t := cslFringeErrorProb_pos p₀ t ht hdx
  have hp0Lt : cslFringeErrorProb p₀ t < 1 := by
    linarith [(cslFringeErrorProb_bounds p₀ t ht.le).2]
  have hnull : ∀ h : List Bool,
      (bernoulliDist (cslFringeErrorProb p t)
        (cslFringeErrorProb_bounds p t ht.le).1
        (by linarith [(cslFringeErrorProb_bounds p t ht.le).2])).w true ≤
        cslFringeErrorProb p₀ t := by
    intro _
    change cslFringeErrorProb p t ≤ cslFringeErrorProb p₀ t
    exact cslFringeErrorProb_mono p p₀ t ht.le hlam hrC hpDx
  refine ⟨anytime_ville_inequality _ M hα hsm hinit T, ?_⟩
  exact kt_jeffreys_eprocess_anytime_valid _ hα hp0Pos hp0Lt hnull T

/-! ## Part A.2: Quadratic Weak-Signal KL Bound & Wald–Chernoff Undetectability Window -/

/-- Chi-squared upper bound `binaryKL p q ≤ (p - q)^2 / (q * (1 - q))` for interior Bernoulli
parameters `p, q ∈ (0, 1)`. -/
theorem binaryKL_le_chiSq {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1) :
    binaryKL p q ≤ (p - q) ^ 2 / (q * (1 - q)) := by
  rw [binaryKL_eq_log_div (fun h => absurd h hq0.ne') (fun h => absurd h hq1.ne)]
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hlog1 : Real.log (p / q) ≤ p / q - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hp0 hq0)
  have hlog2 : Real.log ((1 - p) / (1 - q)) ≤ (1 - p) / (1 - q) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h1p h1q)
  have hm1 : p * Real.log (p / q) ≤ p * (p / q - 1) :=
    mul_le_mul_of_nonneg_left hlog1 hp0.le
  have hm2 : (1 - p) * Real.log ((1 - p) / (1 - q)) ≤ (1 - p) * ((1 - p) / (1 - q) - 1) :=
    mul_le_mul_of_nonneg_left hlog2 h1p.le
  have halg : p * (p / q - 1) + (1 - p) * ((1 - p) / (1 - q) - 1) =
      (p - q) ^ 2 / (q * (1 - q)) := by
    field_simp [hq0.ne', h1q.ne']
    ring
  linarith

/-- Quadratic weak-signal KL scaling near `0` for a symmetric interferometric fringe channel
around calibrated background `1 / 2`: `binaryKL (1/2 - cslFringeErrorProb p t) (1/2) ≤ (Γ * t)^2`. -/
theorem binaryKL_half_quadratic_csl_bound (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) :
    binaryKL (1 / 2 - cslFringeErrorProb p t) (1 / 2) ≤ (spatialCollapseRate p * t) ^ 2 := by
  have hbd := cslFringeErrorProb_bounds p t ht
  have hp0 : 0 < 1 / 2 - cslFringeErrorProb p t := by linarith [hbd.2]
  have hp1 : 1 / 2 - cslFringeErrorProb p t < 1 := by linarith [hbd.1]
  have hq0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hq1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hchi := binaryKL_le_chiSq hp0 hp1 hq0 hq1
  have hexp_bound : 1 - Real.exp (-(spatialCollapseRate p * t)) ≤ spatialCollapseRate p * t := by
    linarith [Real.add_one_le_exp (-(spatialCollapseRate p * t))]
  have hfringe_le : cslFringeErrorProb p t ≤ (spatialCollapseRate p * t) / 2 := by
    unfold cslFringeErrorProb
    linarith
  have hsq : cslFringeErrorProb p t ^ 2 ≤ ((spatialCollapseRate p * t) / 2) ^ 2 :=
    pow_le_pow_left₀ hbd.1 hfringe_le 2
  have hnum : ((1 / 2 - cslFringeErrorProb p t) - 1 / 2) ^ 2 / ((1 / 2 : ℝ) * (1 - 1 / 2)) =
      4 * cslFringeErrorProb p t ^ 2 := by
    ring
  rw [hnum] at hchi
  have hsq_eq : ((spatialCollapseRate p * t) / 2) ^ 2 = (spatialCollapseRate p * t) ^ 2 / 4 := by
    ring
  have hquad : 4 * cslFringeErrorProb p t ^ 2 ≤ (spatialCollapseRate p * t) ^ 2 := by
    linarith [hsq, hsq_eq]
  exact le_trans hchi hquad

/-- Null channel for symmetric fringe-error detection (`Bern(1 / 2)`). -/
noncomputable def cslFringeBinChannel0 (_ : Unit) : ObservationalFidelity.FinDist Bool :=
  fairCoin

/-- Alternative channel for symmetric fringe-error detection (`Bern(1 / 2 - cslFringeErrorProb p t)`). -/
noncomputable def cslFringeBinChannel1 (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) (_ : Unit) :
    ObservationalFidelity.FinDist Bool :=
  have hbd := cslFringeErrorProb_bounds p t ht
  bernFinDist (1 / 2 - cslFringeErrorProb p t) (by linarith [hbd.2]) (by linarith [hbd.1])

theorem cslFringeBinChannel_actionAbsCont (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) :
    ActionAbsCont (cslFringeBinChannel1 p t ht) cslFringeBinChannel0 := by
  intro _ o h
  dsimp [cslFringeBinChannel0, fairCoin, bernFinDist, bernWeight] at h
  cases o
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    norm_num at h
  · simp only [↓reduceIte] at h
    norm_num at h

theorem cslFringeBinChannel_maxActionKL_le (p : SpatialCSLParams) (t : ℝ) (ht : 0 ≤ t) :
    maxActionKL (cslFringeBinChannel1 p t ht) cslFringeBinChannel0 ≤
      (spatialCollapseRate p * t) ^ 2 := by
  have hact : actionKL (cslFringeBinChannel1 p t ht) cslFringeBinChannel0 () =
      binaryKL (1 / 2 - cslFringeErrorProb p t) (1 / 2) := by
    unfold actionKL binaryKL
    simp [cslFringeBinChannel1, cslFringeBinChannel0, fairCoin, bernFinDist]
  have hmax : maxActionKL (cslFringeBinChannel1 p t ht) cslFringeBinChannel0 =
      actionKL (cslFringeBinChannel1 p t ht) cslFringeBinChannel0 () := by
    refine le_antisymm ?_ (actionKL_le_maxActionKL _ _ ())
    unfold maxActionKL
    refine Finset.sup'_le Finset.univ_nonempty _ fun a _ => ?_
    cases a
    exact le_rfl
  rw [hmax, hact]
  exact binaryKL_half_quadratic_csl_bound p t ht

/-- **Quantitative Finite-Horizon Undetectability Window (`csl_quantitative_wald_chernoff_window`):**
For ANY finite sample budget `N : ℕ`, confidence `α ∈ (0, 1)`, mass/Planck/duration `(m, hbar, t) > 0`,
separation `dx`, and ANY per-shot KL curve `D_KL` bounded near `0` (`0 ≤ x ≤ x₀`) by
`C₁ * x + C₂ * x^2` (covering both linear and quadratic weak-signal scaling), there exist strictly
positive `(lam, rC) > 0` keeping BOTH `(N : ℝ) * D_KL (spatialCollapseRate p * t)` and the concrete
symmetric fringe KL `(N : ℝ) * binaryKL (1/2 - cslFringeErrorProb p t) (1/2)` strictly below
`Real.log (1 / α)`. -/
theorem csl_quantitative_wald_chernoff_window
    (N : ℕ) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (m : ℝ) (hm : 0 < m) (hbar : ℝ) (hhbar : 0 < hbar) (t : ℝ) (ht : 0 < t) (dx : ℝ)
    (D_KL : ℝ → ℝ) (x₀ C₁ C₂ : ℝ) (hx₀ : 0 < x₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hScale : ∀ x : ℝ, 0 ≤ x → x ≤ x₀ → D_KL x ≤ C₁ * x + C₂ * x ^ 2) :
    ∃ (lam rC : ℝ) (hlam : 0 < lam) (hrC : 0 < rC),
      let p : SpatialCSLParams := ⟨lam, hlam, rC, hrC, m, hm, hbar, hhbar, dx⟩
      spatialCollapseRate p * t ≤ x₀ ∧
      (N : ℝ) * D_KL (spatialCollapseRate p * t) < Real.log (1 / α) ∧
      (N : ℝ) * binaryKL (1 / 2 - cslFringeErrorProb p t) (1 / 2) < Real.log (1 / α) := by
  have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
  let M : ℝ := C₁ + C₂ * x₀ + x₀ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let denom : ℝ := ((N : ℝ) + 1) * M * t
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let lam : ℝ := min (x₀ / t) (Real.log (1 / α) / denom) / 2
  have hlam : 0 < lam := by
    dsimp [lam]
    exact half_pos (lt_min (div_pos hx₀ ht) (div_pos hlog_pos hdenom))
  let p : SpatialCSLParams := ⟨lam, hlam, 1, one_pos, m, hm, hbar, hhbar, dx⟩
  have hlam_x₀ : lam < x₀ / t := by
    have hle : min (x₀ / t) (Real.log (1 / α) / denom) ≤ x₀ / t := min_le_left _ _
    have hpos : 0 < min (x₀ / t) (Real.log (1 / α) / denom) :=
      lt_min (div_pos hx₀ ht) (div_pos hlog_pos hdenom)
    dsimp [lam]
    linarith
  have hlam_log : lam < Real.log (1 / α) / denom := by
    have hle : min (x₀ / t) (Real.log (1 / α) / denom) ≤ Real.log (1 / α) / denom := min_le_right _ _
    have hpos : 0 < min (x₀ / t) (Real.log (1 / α) / denom) :=
      lt_min (div_pos hx₀ ht) (div_pos hlog_pos hdenom)
    dsimp [lam]
    linarith
  have hgamma_nn : 0 ≤ spatialCollapseRate p * t :=
    mul_nonneg (spatialCollapseRate_nonneg p) ht.le
  have hgamma_lt_lamt : spatialCollapseRate p * t < lam * t :=
    mul_lt_mul_of_pos_right (spatialCollapseRate_lt_lam p) ht
  have hlamt_lt_x₀ : lam * t < x₀ := (lt_div_iff₀ ht).mp hlam_x₀
  have hgamma_le_x₀ : spatialCollapseRate p * t ≤ x₀ := le_trans hgamma_lt_lamt.le hlamt_lt_x₀.le
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hprod_lt : ((N : ℝ) + 1) * M * (lam * t) < Real.log (1 / α) := by
    have hmul : lam * denom < Real.log (1 / α) := (lt_div_iff₀ hdenom).mp hlam_log
    dsimp [denom] at hmul
    linarith
  have hN_M_lt : (N : ℝ) * M * (lam * t) < Real.log (1 / α) := by
    have hpos_Mlamt : 0 < M * (lam * t) := mul_pos hM (mul_pos hlam ht)
    nlinarith
  have hDKL_le : D_KL (spatialCollapseRate p * t) ≤ M * (lam * t) := by
    have hsc := hScale (spatialCollapseRate p * t) hgamma_nn hgamma_le_x₀
    have hsq_le : (spatialCollapseRate p * t) ^ 2 ≤ x₀ * (spatialCollapseRate p * t) := by
      nlinarith
    have hlin_le : C₁ * (spatialCollapseRate p * t) + C₂ * (spatialCollapseRate p * t) ^ 2 ≤
        (C₁ + C₂ * x₀) * (spatialCollapseRate p * t) := by
      nlinarith
    have hM_le : (C₁ + C₂ * x₀) * (spatialCollapseRate p * t) ≤ M * (lam * t) := by
      have hC_nn : 0 ≤ C₁ + C₂ * x₀ := add_nonneg hC₁ (mul_nonneg hC₂ hx₀.le)
      have hCM : C₁ + C₂ * x₀ ≤ M := by dsimp [M]; linarith
      calc
        (C₁ + C₂ * x₀) * (spatialCollapseRate p * t)
            ≤ (C₁ + C₂ * x₀) * (lam * t) := mul_le_mul_of_nonneg_left hgamma_lt_lamt.le hC_nn
        _ ≤ M * (lam * t) := mul_le_mul_of_nonneg_right hCM (mul_pos hlam ht).le
    exact le_trans hsc (le_trans hlin_le hM_le)
  have hBin_le : binaryKL (1 / 2 - cslFringeErrorProb p t) (1 / 2) ≤ M * (lam * t) := by
    have hq := binaryKL_half_quadratic_csl_bound p t ht.le
    have hsq_le : (spatialCollapseRate p * t) ^ 2 ≤ x₀ * (spatialCollapseRate p * t) := by
      nlinarith
    have hx₀_le_M : x₀ ≤ M := by dsimp [M]; linarith [mul_nonneg hC₂ hx₀.le]
    calc
      binaryKL (1 / 2 - cslFringeErrorProb p t) (1 / 2)
          ≤ (spatialCollapseRate p * t) ^ 2 := hq
      _ ≤ x₀ * (spatialCollapseRate p * t) := hsq_le
      _ ≤ M * (spatialCollapseRate p * t) := mul_le_mul_of_nonneg_right hx₀_le_M hgamma_nn
      _ ≤ M * (lam * t) := mul_le_mul_of_nonneg_left hgamma_lt_lamt.le hM.le
  refine ⟨lam, 1, hlam, one_pos, hgamma_le_x₀, ?_, ?_⟩
  · calc
      (N : ℝ) * D_KL (spatialCollapseRate p * t)
          ≤ (N : ℝ) * (M * (lam * t)) := mul_le_mul_of_nonneg_left hDKL_le hN_nn
      _ = (N : ℝ) * M * (lam * t) := by ring
      _ < Real.log (1 / α) := hN_M_lt
  · calc
      (N : ℝ) * binaryKL (1 / 2 - cslFringeErrorProb p t) (1 / 2)
          ≤ (N : ℝ) * (M * (lam * t)) := mul_le_mul_of_nonneg_left hBin_le hN_nn
      _ = (N : ℝ) * M * (lam * t) := by ring
      _ < Real.log (1 / α) := hN_M_lt

/-- **Permanent Finite-Log Indistinguishability (`finite_observations_never_certify_zero_collapse`):**
For ANY finite sample budget `N : ℕ` and error ceilings `(αBar, βBar)` (`0 < αBar`, `0 ≤ βBar`,
`αBar + βBar < 1`), there exist strictly positive collapse parameters `(lam, rC) > 0` such that:
1. `(N : ℝ) * (spatialCollapseRate p * t) ^ 2 < binaryKL (1 - βBar) αBar`, and
2. For EVERY adaptive sequential test `test : SeqTest Act Bool` on ANY channel pair `(P₁, P₀)` with
   `ActionAbsCont P₁ P₀` and `maxActionKL P₁ P₀ ≤ (spatialCollapseRate p * t) ^ 2` (in particular,
   the concrete `cslFringeBinChannel1 p t ht` vs. `cslFringeBinChannel0`), any test meeting
   Type-I/II ceilings `alarmProb P₀ test [] T ≤ αBar` and `1 - alarmProb P₁ test [] T ≤ βBar`
   MUST incur expected stopping time strictly exceeding `N` (`(N : ℝ) < expectedStop P₁ test [] T`).
Hence no `N`-sample finite log certifies `lam = 0`. -/
theorem finite_observations_never_certify_zero_collapse
    (N : ℕ) (αBar βBar : ℝ) (hα0 : 0 < αBar) (hβ0 : 0 ≤ βBar) (hsum : αBar + βBar < 1)
    (m : ℝ) (hm : 0 < m) (hbar : ℝ) (hhbar : 0 < hbar) (t : ℝ) (ht : 0 < t) (dx : ℝ) :
    ∃ (lam rC : ℝ) (hlam : 0 < lam) (hrC : 0 < rC),
      let p : SpatialCSLParams := ⟨lam, hlam, rC, hrC, m, hm, hbar, hhbar, dx⟩
      (N : ℝ) * (spatialCollapseRate p * t) ^ 2 < binaryKL (1 - βBar) αBar ∧
      (∀ {Act : Type} [Fintype Act] [Nonempty Act]
        (P₁ P₀ : Act → ObservationalFidelity.FinDist Bool),
        ActionAbsCont P₁ P₀ →
        maxActionKL P₁ P₀ ≤ (spatialCollapseRate p * t) ^ 2 →
        ∀ (test : SeqTest Act Bool) (T : ℕ),
          alarmProb P₀ test [] T ≤ αBar →
          1 - alarmProb P₁ test [] T ≤ βBar →
          (N : ℝ) < expectedStop P₁ test [] T) := by
  have hα1 : αBar < 1 := by linarith
  have h1β0 : 0 ≤ 1 - βBar := by linarith
  have h1β1 : 1 - βBar ≤ 1 := by linarith
  have hne : 1 - βBar ≠ αBar := by intro heq; linarith
  have hbinPos : 0 < binaryKL (1 - βBar) αBar :=
    binaryKL_pos_of_ne h1β0 h1β1 hα0 hα1 hne
  let denom : ℝ := ((N : ℝ) + 1) * t ^ 2
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let lamSq : ℝ := binaryKL (1 - βBar) αBar / denom
  have hlamSq : 0 < lamSq := div_pos hbinPos hdenom
  let lam : ℝ := min 1 (lamSq / 2)
  have hlam : 0 < lam := lt_min one_pos (half_pos hlamSq)
  let p : SpatialCSLParams := ⟨lam, hlam, 1, one_pos, m, hm, hbar, hhbar, dx⟩
  have hlam_le_one : lam ≤ 1 := min_le_left _ _
  have hlam_sq_le : lam ^ 2 ≤ lam := by nlinarith [hlam.le]
  have hlam_lt_lamSq : lam < lamSq := by
    have hle : lam ≤ lamSq / 2 := min_le_right _ _
    linarith
  have hrate_nn : 0 ≤ spatialCollapseRate p := spatialCollapseRate_nonneg p
  have hrate_lt : spatialCollapseRate p < lam := spatialCollapseRate_lt_lam p
  have hgamma_sq : (spatialCollapseRate p * t) ^ 2 ≤ lam ^ 2 * t ^ 2 := by
    have hmul : spatialCollapseRate p * t ≤ lam * t :=
      mul_le_mul_of_nonneg_right hrate_lt.le ht.le
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hrate_nn ht.le) hmul 2
  have hbound : (N : ℝ) * (spatialCollapseRate p * t) ^ 2 < binaryKL (1 - βBar) αBar := by
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hlt_denom : lam * denom < binaryKL (1 - βBar) αBar := (lt_div_iff₀ hdenom).mp hlam_lt_lamSq
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht.ne'
    calc
      (N : ℝ) * (spatialCollapseRate p * t) ^ 2
          ≤ (N : ℝ) * (lam ^ 2 * t ^ 2) := mul_le_mul_of_nonneg_left hgamma_sq hN_nn
      _ ≤ (N : ℝ) * (lam * t ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hN_nn
            exact mul_le_mul_of_nonneg_right hlam_sq_le ht2_pos.le
      _ < ((N : ℝ) + 1) * (lam * t ^ 2) := by
            have hlt0 : 0 < lam * t ^ 2 := mul_pos hlam ht2_pos
            linarith
      _ = lam * denom := by dsimp [denom]; ring
      _ < binaryKL (1 - βBar) αBar := hlt_denom
  refine ⟨lam, 1, hlam, one_pos, hbound, ?_⟩
  intro Act _ _ P₁ P₀ hAC hKL_le test T hα hβ
  have hKL_nn : 0 ≤ maxActionKL P₁ P₀ := maxActionKL_nonneg P₁ P₀ hAC
  rcases eq_or_lt_of_le hKL_nn with hzero | hKL_pos
  · have hblind := (zero_maxActionKL_forces_blindness P₁ P₀ hAC hzero.symm test T).2
    exfalso
    linarith
  · have hwc := wald_chernoff_lower_bound P₁ P₀ hAC test T hα hβ hsum.le hKL_pos
    have hN_kl : (N : ℝ) * maxActionKL P₁ P₀ < binaryKL (1 - βBar) αBar := by
      have hle : (N : ℝ) * maxActionKL P₁ P₀ ≤ (N : ℝ) * (spatialCollapseRate p * t) ^ 2 :=
        mul_le_mul_of_nonneg_left hKL_le (Nat.cast_nonneg N)
      exact lt_of_le_of_lt hle hbound
    have hN_lt_ratio : (N : ℝ) < binaryKL (1 - βBar) αBar / maxActionKL P₁ P₀ :=
      (lt_div_iff₀ hKL_pos).mpr hN_kl
    exact lt_of_lt_of_le hN_lt_ratio hwc

/-- **Unified Model–World Boundary (`csl_finite_prefix_and_collapse_window`):**
Joins:
1. The `CausalFlowPhysics` / `CausalSpaceProjection` finite-prefix wall (`AlwaysProductIsolated` vs.
   `bellReleaseTrace T` under any sound finite monitor `refutes` and closed `cert`), and
2. The quantitative `(N, α, ε_P)` Wald–Chernoff + calorimetric heating undetectability window for
   coupled spatial CSL parameters `(lam, rC) > 0`. -/
theorem csl_finite_prefix_and_collapse_window
    (T N : ℕ) (refutes : List (DensityState (Fin 2)) → Bool)
    (hSound : ∀ tr, AlwaysProductIsolated tr → refutes (prefixOf T tr) = false)
    (cert : List (DensityState (Fin 2)) → Prop)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (m : ℝ) (hm : 0 < m) (hbar : ℝ) (hhbar : 0 < hbar) (t : ℝ) (ht : 0 < t) (dx : ℝ)
    (ε_P : ℝ) (hεP : 0 < ε_P)
    (D_KL : ℝ → ℝ) (x₀ C₁ C₂ : ℝ) (hx₀ : 0 < x₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hScale : ∀ x : ℝ, 0 ≤ x → x ≤ x₀ → D_KL x ≤ C₁ * x + C₂ * x ^ 2) :
    (refutes (prefixOf T (bellReleaseTrace T)) = false ∧
     ¬ AlwaysProductIsolated (bellReleaseTrace T) ∧
     ¬ ((∀ tr, AlwaysProductIsolated tr → cert (prefixOf T tr)) ∧
        (∀ tr, cert (prefixOf T tr) → AlwaysProductIsolated tr))) ∧
    (∃ (lam rC : ℝ) (hlam : 0 < lam) (hrC : 0 < rC),
      let p : SpatialCSLParams := ⟨lam, hlam, rC, hrC, m, hm, hbar, hhbar, dx⟩
      (N : ℝ) * D_KL (spatialCollapseRate p * t) < Real.log (1 / α) ∧
      spatialHeatingPower p < ε_P) := by
  have hpref := causal_space_projection_firewall1_prefix_wall T refutes hSound cert
  have hlog_pos : 0 < Real.log (1 / α) := Real.log_pos ((one_lt_div hα0).mpr hα1)
  let M : ℝ := C₁ + C₂ * x₀ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let denom : ℝ := ((N : ℝ) + 1) * M * t
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  let lam : ℝ := min (min (x₀ / t) (Real.log (1 / α) / denom)) (4 * m * ε_P / hbar ^ 2) / 2
  have hlam : 0 < lam := by
    dsimp [lam]
    exact half_pos (lt_min (lt_min (div_pos hx₀ ht) (div_pos hlog_pos hdenom)) (by positivity))
  let p : SpatialCSLParams := ⟨lam, hlam, 1, one_pos, m, hm, hbar, hhbar, dx⟩
  have hposMin : 0 < min (min (x₀ / t) (Real.log (1 / α) / denom)) (4 * m * ε_P / hbar ^ 2) :=
    lt_min (lt_min (div_pos hx₀ ht) (div_pos hlog_pos hdenom)) (by positivity)
  have hlam_x₀ : lam < x₀ / t := by
    have h1 : min (min (x₀ / t) (Real.log (1 / α) / denom)) (4 * m * ε_P / hbar ^ 2) ≤ x₀ / t :=
      le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp [lam]
    linarith
  have hlam_log : lam < Real.log (1 / α) / denom := by
    have h1 : min (min (x₀ / t) (Real.log (1 / α) / denom)) (4 * m * ε_P / hbar ^ 2) ≤
        Real.log (1 / α) / denom :=
      le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp [lam]
    linarith
  have hlam_P : lam < 4 * m * ε_P / hbar ^ 2 := by
    have h1 : min (min (x₀ / t) (Real.log (1 / α) / denom)) (4 * m * ε_P / hbar ^ 2) ≤
        4 * m * ε_P / hbar ^ 2 :=
      min_le_right _ _
    dsimp [lam]
    linarith
  have hgamma_nn : 0 ≤ spatialCollapseRate p * t :=
    mul_nonneg (spatialCollapseRate_nonneg p) ht.le
  have hgamma_lt_lamt : spatialCollapseRate p * t < lam * t :=
    mul_lt_mul_of_pos_right (spatialCollapseRate_lt_lam p) ht
  have hlamt_lt_x₀ : lam * t < x₀ := (lt_div_iff₀ ht).mp hlam_x₀
  have hgamma_le_x₀ : spatialCollapseRate p * t ≤ x₀ := le_trans hgamma_lt_lamt.le hlamt_lt_x₀.le
  have hDKL_lt : (N : ℝ) * D_KL (spatialCollapseRate p * t) < Real.log (1 / α) := by
    have hsc := hScale (spatialCollapseRate p * t) hgamma_nn hgamma_le_x₀
    have hsq_le : (spatialCollapseRate p * t) ^ 2 ≤ x₀ * (spatialCollapseRate p * t) := by
      nlinarith
    have hC_nn : 0 ≤ C₁ + C₂ * x₀ := add_nonneg hC₁ (mul_nonneg hC₂ hx₀.le)
    have hCM : C₁ + C₂ * x₀ ≤ M := by dsimp [M]; linarith
    have hDKL_le : D_KL (spatialCollapseRate p * t) ≤ M * (lam * t) := by
      calc
        D_KL (spatialCollapseRate p * t)
            ≤ C₁ * (spatialCollapseRate p * t) + C₂ * (spatialCollapseRate p * t) ^ 2 := hsc
        _ ≤ (C₁ + C₂ * x₀) * (spatialCollapseRate p * t) := by nlinarith
        _ ≤ (C₁ + C₂ * x₀) * (lam * t) := mul_le_mul_of_nonneg_left hgamma_lt_lamt.le hC_nn
        _ ≤ M * (lam * t) := mul_le_mul_of_nonneg_right hCM (mul_pos hlam ht).le
    have hmul : lam * denom < Real.log (1 / α) := (lt_div_iff₀ hdenom).mp hlam_log
    have hpos_Mlamt : 0 < M * (lam * t) := mul_pos hM (mul_pos hlam ht)
    have hN_lt : (N : ℝ) * M * (lam * t) < Real.log (1 / α) := by
      dsimp [denom] at hmul
      nlinarith
    calc
      (N : ℝ) * D_KL (spatialCollapseRate p * t)
          ≤ (N : ℝ) * (M * (lam * t)) := mul_le_mul_of_nonneg_left hDKL_le (Nat.cast_nonneg N)
      _ = (N : ℝ) * M * (lam * t) := by ring
      _ < Real.log (1 / α) := hN_lt
  have hheat_lt : spatialHeatingPower p < ε_P := by
    have hbar_sq : 0 < hbar ^ 2 := sq_pos_of_ne_zero hhbar.ne'
    have hmul : hbar ^ 2 * lam < 4 * m * ε_P := by
      simpa [mul_comm] using (lt_div_iff₀ hbar_sq).mp hlam_P
    have hden : 0 < 4 * m * (1 : ℝ) ^ 2 := by positivity
    change hbar ^ 2 * lam / (4 * m * (1 : ℝ) ^ 2) < ε_P
    rw [div_lt_iff₀ hden]
    linarith
  exact ⟨hpref, ⟨lam, 1, hlam, one_pos, hDKL_lt, hheat_lt⟩⟩

/-! ## Part B: Is–Ought Non-Entailment (`独 ⊭`) & Constructive `OpenFutureGuardInterface` (`构用`) -/

set_option genSizeOfSpec false in
/-- Inhabited configuration for descriptive quantum-frontier laws (`SpatialCSLParams`, observation
time, anytime confidence level `α ∈ (0, 1)`, and sequential horizon `T`). -/
structure FrontierLawConfig where
  csl : SpatialCSLParams
  tObs : ℝ
  htObs : 0 < tObs
  hdx : csl.dx ≠ 0
  alpha : ℝ
  hAlphaPos : 0 < alpha
  hAlphaLtOne : alpha < 1
  horizon : ℕ

/-- Concrete inhabited frontier configuration witness. -/
noncomputable def frontierConfigWitness : FrontierLawConfig where
  csl :=
    { lam := 1
      hlam := one_pos
      rC := 1
      hrC := one_pos
      m := 1
      hm := one_pos
      hbar := 1
      hhbar := one_pos
      dx := 1 }
  tObs := 1
  htObs := one_pos
  hdx := one_ne_zero
  alpha := 1 / 2
  hAlphaPos := by norm_num
  hAlphaLtOne := by norm_num
  horizon := 10

/-- Descriptive physical law bundled over `FrontierLawConfig`: coupled CSL visibility & heating,
anytime-valid Ville Type-I control for the Jeffreys/KT e-process, and bipartite spacelike
microcausality no-signaling. -/
structure FrontierPhysicalLaw (cfg : FrontierLawConfig) : Prop where
  cslVisibilityHeating :
    2 * ‖(collapseApply CausalFlowPhysics.ketPlusState (spatialCollapseRate cfg.csl) cfg.tObs
      (spatialCollapseRate_nonneg cfg.csl) cfg.htObs.le).mat 0 1‖ =
      Real.exp (-(spatialCollapseRate cfg.csl * cfg.tObs)) ∧
    cslKineticEnergy cfg.csl 0 cfg.tObs = spatialHeatingPower cfg.csl * cfg.tObs
  villeAnytimeControl :
    let K : List Bool → ObservationalFidelity.FinDist Bool :=
      fun _ => bernoulliDist (cslFringeErrorProb cfg.csl cfg.tObs)
        (cslFringeErrorProb_bounds cfg.csl cfg.tObs cfg.htObs.le).1
        (by linarith [(cslFringeErrorProb_bounds cfg.csl cfg.tObs cfg.htObs.le).2])
    let pNull : ℝ := cslFringeErrorProb cfg.csl cfg.tObs
    treeProb K
      (crossed (bernoulliEProcess pNull
        (ktForecast pNull (1 / 2) 1 (max pNull (1 - (1 : ℝ) / 10 ^ 9)))) (1 / cfg.alpha))
      [] cfg.horizon ≤ cfg.alpha
  spacelikeNoSignaling :
    ∀ (ρ : DensityState (Fin 2 × Fin 2)) (B₀ : Matrix (Fin 2) (Fin 2) ℂ),
      ((leftBitFlipChannel.applyDensity ρ).mat * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B₀)).trace =
        (ρ.mat * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ B₀)).trace

theorem frontierPhysicalLaw_holds (cfg : FrontierLawConfig) : FrontierPhysicalLaw cfg where
  cslVisibilityHeating := spatialCollapse_visibility_and_heating cfg.csl cfg.tObs cfg.htObs.le
  villeAnytimeControl := by
    have hv := csl_ville_anytime_typeI_bound cfg.csl cfg.csl cfg.tObs cfg.alpha
      cfg.htObs cfg.hdx cfg.hAlphaPos le_rfl le_rfl rfl (fun _ => 0)
      ⟨fun _ => le_rfl, fun _ => by simp⟩ (by norm_num) cfg.horizon
    exact hv.2
  spacelikeNoSignaling := microcausality_entangled_bell_no_signaling_wall.2.2

theorem frontierPhysicalLaw_inhabited : FrontierPhysicalLaw frontierConfigWitness :=
  frontierPhysicalLaw_holds frontierConfigWitness

/-- **Universal Evaluation-Omission Non-Entailment (`frontier_physics_cannot_entail_target`):**
Every frontier physical law `P : FrontierLaw → Prop` that omits evaluative parameters `Eval` obeys
`Becoming.Kernel.Modal.ParamIndep` and therefore cannot entail any target predicate falsified at an
evaluation `v₀ : Eval`. -/
theorem frontier_physics_cannot_entail_target
    {FrontierLaw Eval : Type} (P : FrontierLaw → Prop) {d : FrontierLaw} (hP : P d)
    (target : Eval → Prop) (v₀ : Eval) (hFail : ¬ target v₀) :
    ParamIndep (fun (x : FrontierLaw) (_ : Eval) => P x) ∧
    ¬ (∀ (x : FrontierLaw) (v : Eval), P x → target v) := by
  have hInd : ParamIndep (fun (x : FrontierLaw) (_ : Eval) => P x) :=
    paramIndep_of_dynamics P
  exact ⟨hInd, hInd.cannot_entail (d := d) (v := v₀) (v₀ := v₀) hP hFail⟩

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` over `FrontierLawConfig`. -/
noncomputable def frontierEvaluativeWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F FrontierLawConfig where
  Law := FrontierPhysicalLaw
  d := frontierConfigWitness
  holds := frontierPhysicalLaw_inhabited
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Is–Ought Boundary (`frontier_evaluative_non_entails`):**
Via `OperationalSpace.metaethical_firewall_universal`, the coupled CSL, anytime-valid Ville, and
spacelike microcausality laws (`FrontierPhysicalLaw`) never entail `Becoming.Unrestricted`. -/
theorem frontier_evaluative_non_entails {Pos F : Type} (p : Pos) (f : F) :
    let w := frontierEvaluativeWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (frontierEvaluativeWitness p f)

set_option genSizeOfSpec false in
/-- **Constructive Post-Orientation Guard Interface (`OpenFutureGuardInterface`):**
Bundles:
- an explicitly held external evaluative commitment `holdsOpenFuture : Prop` (never derived from
  physical laws),
- baseline & live operational states `refState, liveState : State B` in a `BaseNormSpace`,
- a coupled physical `PositiveUnitMap` channel obeying universal `baseDist_dpi`,
- a fresh counterfactual probe `probeEffect : Effect B` with sensitivity `epsProbe > 0` and
  post-commit reread tolerance `rereadTol ≥ 0`.
Physics supplies DPI + Helstrom soundness (`open_future_guard_probe_sound`); **given**
`holdsOpenFuture`, an unaliased quiet probe strictly bounds operational capture drift across all
physical effects (`open_future_guard_bounds_capture_given_orientation`). -/
structure OpenFutureGuardInterface
    {V : Type} [AddCommGroup V] [Module ℝ V] (B : BaseNormSpace V) where
  holdsOpenFuture : Prop
  refState : State B
  liveState : State B
  channel : PositiveUnitMap B B
  probeEffect : Effect B
  epsProbe : ℝ
  hEpsProbe : 0 < epsProbe
  rereadTol : ℝ
  hRereadTol : 0 ≤ rereadTol
  refRereadInvariant :
    |probeEffect.eval (channel.applyState refState) - probeEffect.eval refState| ≤ rereadTol
  unaliasedSensitivity :
    holdsOpenFuture →
      rereadTol < B.baseDist liveState.val refState.val →
      epsProbe ≤ |probeEffect.eval (channel.applyState liveState) -
        probeEffect.eval (channel.applyState refState)|

/-- Pure-physics probe soundness (`baseDist_dpi` + `abs_effect_diff_le_baseDist`): no orientation
is required to guarantee that a probe alarm `epsProbe ≤ |...|` implies genuine pre-channel
operational state separation `epsProbe ≤ B.baseDist liveState.val refState.val`. -/
theorem open_future_guard_probe_sound
    {V : Type} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (G : OpenFutureGuardInterface B) :
    |G.probeEffect.eval (G.channel.applyState G.liveState) -
      G.probeEffect.eval (G.channel.applyState G.refState)| ≤
      B.baseDist G.liveState.val G.refState.val := by
  have hEff := abs_effect_diff_le_baseDist G.probeEffect
    (G.channel.applyState G.liveState) (G.channel.applyState G.refState)
  have hDpi := G.channel.baseDist_dpi G.liveState G.refState
  exact le_trans hEff hDpi

/-- **Constructive Capture-Drift Bound Given External Orientation (`open_future_guard_bounds_capture_given_orientation`):**
**Given** an agent holds the open-future orientation (`G.holdsOpenFuture`) and its unaliased probe
remains below alarm (`|...| < G.epsProbe`), physical DPI (`PositiveUnitMap.baseDist_dpi`) and
Helstrom (`abs_effect_diff_le_baseDist`) strictly certify:
1. Pre-channel capture drift `B.baseDist liveState.val refState.val ≤ G.rereadTol`,
2. Post-channel operational state drift `≤ G.rereadTol`, and
3. Every physical effect deviation `|e.eval (Φ live) - e.eval (Φ ref)| ≤ G.rereadTol`. -/
theorem open_future_guard_bounds_capture_given_orientation
    {V : Type} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (G : OpenFutureGuardInterface B)
    (hOrient : G.holdsOpenFuture)
    (hQuiet : |G.probeEffect.eval (G.channel.applyState G.liveState) -
      G.probeEffect.eval (G.channel.applyState G.refState)| < G.epsProbe) :
    B.baseDist G.liveState.val G.refState.val ≤ G.rereadTol ∧
    B.baseDist (G.channel.applyState G.liveState).val (G.channel.applyState G.refState).val ≤
      G.rereadTol ∧
    (∀ e : Effect B,
      |e.eval (G.channel.applyState G.liveState) - e.eval (G.channel.applyState G.refState)| ≤
        G.rereadTol) := by
  have hPre : B.baseDist G.liveState.val G.refState.val ≤ G.rereadTol := by
    by_contra hGt
    have hLt : G.rereadTol < B.baseDist G.liveState.val G.refState.val := lt_of_not_ge hGt
    have hAlarm := G.unaliasedSensitivity hOrient hLt
    linarith
  have hPost : B.baseDist (G.channel.applyState G.liveState).val
      (G.channel.applyState G.refState).val ≤ G.rereadTol :=
    le_trans (G.channel.baseDist_dpi G.liveState G.refState) hPre
  refine ⟨hPre, hPost, fun e => ?_⟩
  exact le_trans (abs_effect_diff_le_baseDist e
    (G.channel.applyState G.liveState) (G.channel.applyState G.refState)) hPost

/-- Dichotomy given `G.holdsOpenFuture`: either capture drift stays within `rereadTol` across all
effects, or the unaliased probe triggers an alarm `≥ epsProbe`. -/
theorem open_future_guard_alarm_or_bounded
    {V : Type} [AddCommGroup V] [Module ℝ V] {B : BaseNormSpace V}
    (G : OpenFutureGuardInterface B) (hOrient : G.holdsOpenFuture) :
    (B.baseDist G.liveState.val G.refState.val ≤ G.rereadTol ∧
     ∀ e : Effect B,
       |e.eval (G.channel.applyState G.liveState) - e.eval (G.channel.applyState G.refState)| ≤
         G.rereadTol) ∨
    G.epsProbe ≤ |G.probeEffect.eval (G.channel.applyState G.liveState) -
      G.probeEffect.eval (G.channel.applyState G.refState)| := by
  by_cases hQuiet : |G.probeEffect.eval (G.channel.applyState G.liveState) -
      G.probeEffect.eval (G.channel.applyState G.refState)| < G.epsProbe
  · have hBd := open_future_guard_bounds_capture_given_orientation G hOrient hQuiet
    exact Or.inl ⟨hBd.1, hBd.2.2⟩
  · exact Or.inr (le_of_not_gt hQuiet)

/-- Microcausality bridge: any local CPTP `KrausChannel` in `R₁` under `MicrocausalityNet` leaves
any spacelike effect `E ∈ net.alg R₂` (`IsEffectMatrix E`, Hermitian `E` with `0 ≤ E ≤ 1`)
identically invariant on `quantumBaseNormSpace n`, realizing `refRereadInvariant` with `rereadTol = 0`. -/
theorem microcausality_spacelike_reread_zero
    {Reg n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    (net : MicrocausalityNet Reg n) {R₁ R₂ : Reg} (hSpace : net.Spacelike R₁ R₂)
    (Φ : KrausChannel ι n n) (hLoc : IsLocalKrausChannel net R₁ Φ)
    (ρ : DensityState n) (E : HermMat n) (hE : E.1 ∈ net.alg R₂) :
    (((Φ.applyDensity ρ).mat * E.1).trace.re) = ((ρ.mat * E.1).trace.re) := by
  have hC := microcausality_expectation_no_signaling net hSpace Φ hLoc ρ hE
  exact congrArg Complex.re hC

/-- Explicit capture countermodel WITHOUT external open-future orientation: all physical invariants
(`BaseNormSpace`, `PositiveUnitMap.id` DPI & no-signaling, `Effect.unitEff` normalization) hold,
yet `liveState = classicalDiracState true` drifts maximally (`baseDist = 1 > rereadTol = 1/4`)
from `refState = classicalDiracState false` while emitting zero probe signal (`0 < epsProbe = 1/2`). -/
noncomputable def unorientedCaptureGuard : OpenFutureGuardInterface (classicalBaseNormSpace Bool) where
  holdsOpenFuture := False
  refState := classicalDiracState false
  liveState := classicalDiracState true
  channel := PositiveUnitMap.id (classicalBaseNormSpace Bool)
  probeEffect := Effect.unitEff (classicalBaseNormSpace Bool)
  epsProbe := 1 / 2
  hEpsProbe := by norm_num
  rereadTol := 1 / 4
  hRereadTol := by norm_num
  refRereadInvariant := by
    simp [PositiveUnitMap.id, PositiveUnitMap.applyState, Effect.unitEff, Effect.eval]
  unaliasedSensitivity := fun h _ => False.elim h

/-- **Physics-Without-Orientation Capture Countermodel (`physics_without_orientation_admits_capture_loop`):**
Proves that physical DPI and no-signaling laws alone, without the external `holdsOpenFuture`
commitment, admit full capture drift (`baseDist = 1 > rereadTol = 1/4`) while the aliased physical
probe registers exact zero discrepancy (`0 < epsProbe`). -/
theorem physics_without_orientation_admits_capture_loop :
    ¬ unorientedCaptureGuard.holdsOpenFuture ∧
    unorientedCaptureGuard.rereadTol <
      (classicalBaseNormSpace Bool).baseDist
        unorientedCaptureGuard.liveState.val unorientedCaptureGuard.refState.val ∧
    |unorientedCaptureGuard.probeEffect.eval
        (unorientedCaptureGuard.channel.applyState unorientedCaptureGuard.liveState) -
      unorientedCaptureGuard.probeEffect.eval
        (unorientedCaptureGuard.channel.applyState unorientedCaptureGuard.refState)| = 0 ∧
    (0 : ℝ) < unorientedCaptureGuard.epsProbe := by
  have hDist : (classicalBaseNormSpace Bool).baseDist
      unorientedCaptureGuard.liveState.val unorientedCaptureGuard.refState.val = 1 := by
    unfold BaseNormSpace.baseDist
    rw [classical_baseSeminorm_eq_l1, Fintype.sum_bool]
    simp [unorientedCaptureGuard, classicalDiracState, classicalDiracVec]
    norm_num
  have hProbe :
      |unorientedCaptureGuard.probeEffect.eval
          (unorientedCaptureGuard.channel.applyState unorientedCaptureGuard.liveState) -
        unorientedCaptureGuard.probeEffect.eval
          (unorientedCaptureGuard.channel.applyState unorientedCaptureGuard.refState)| = 0 := by
    change |((classicalBaseNormSpace Bool).trace (classicalDiracState true).val) -
      ((classicalBaseNormSpace Bool).trace (classicalDiracState false).val)| = 0
    rw [(classicalDiracState true).unit_one, (classicalDiracState false).unit_one]
    norm_num
  refine ⟨fun h => h, ?_, hProbe, unorientedCaptureGuard.hEpsProbe⟩
  rw [hDist]
  change (1 / 4 : ℝ) < 1
  norm_num

end QuantumFrontierFoundations
