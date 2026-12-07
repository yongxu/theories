import Becoming.Kernel.Modal
import OperationalSpace.Base
import InevitableLaws.HorizonThermodynamicsAndGravity
import QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Non-Perturbative 1+1D JT Gravity, Replica Wormholes & Exact Page Curve (`CFP9AnalyticFrontiers.NonPerturbative2DJTAndPageCurve`)

Pillar `M3` of `CFP9b` (`CFP9AnalyticFrontiers`, Phase 1 `EXACT_LEAN=0`) under
**Seeing the Way (`见道`)**. Formalizes the non-perturbative saddle competition in 1+1D
Jackiw–Teitelboim (JT) gravity coupled to a radiation bath, the exact Page-time phase
transition restoring unitarity, direct bridges to the CLPW observer crossed-product and
horizon thermodynamics, and the perturbative/non-perturbative separation wall:

1. **1+1D JT Gravity Saddle Competition (`JTGravityParams`, `hawkingSaddleEntropy`,
   `islandSaddleEntropy`, `jtTotalBHBound`):**
   - Hawking (disconnected / trivial QES `∅`) saddle entropy `S_Hawking(t) = S_rad0 + alpha_H * t`,
     strictly increasing linearly with radiation time `t`.
   - Replica-wormhole / quantum-extremal-island saddle entropy
     `S_island(t) = generalizedEntropy (evapDilaton p t) G (S₀ + s_qes)`, carrying the
     topological `S₀` term (`exp(-S₀)` replica wormhole weight) and non-increasing dilaton
     `evapDilaton p t = max 0 (phi_h - alpha_I * t)` bounded above by `jtTotalBHBound p`
     and below by the extremal floor `S₀ + s_qes`.
2. **Exact Page Time Phase Transition (`pageTime`, `jtPageEntropy`, `JTPageCurveLaw`):**
   - `jtPageEntropy p t = min (hawkingSaddleEntropy p t) (islandSaddleEntropy p t)`.
   - Exact crossover `hawkingSaddleEntropy p (pageTime p) = islandSaddleEntropy p (pageTime p)`
     across both pre-extremal evaporation (`pageTime_pos`, `hawking_eq_island_at_pageTime`)
     and eternal black-hole limits (`eternal_jt_pageTime_eq_unitarityViolationTime`).
   - Hawking dominance for `t < pageTime p`, island dominance for `pageTime p ≤ t`,
     pre-Page GSL increase, post-Page evaporation decrease, and global unitarity bound
     restoration `jtPageEntropy p t ≤ jtTotalBHBound p` for all `t ≥ 0`.
   - Two-saddle `exp(-S₀)` replica-wormhole purity sum `jtTwoSaddlePurity` and effective
     entropy `jtEffectiveEntropy p t = -Real.log (jtTwoSaddlePurity p t)` satisfying the
     exact `log 2` sandwich `jtPageEntropy p t - Real.log 2 ≤ jtEffectiveEntropy p t ≤ jtPageEntropy p t`.
3. **Crossed-Product & Horizon Thermodynamics Bridge:**
   - Bridges directly to `QuantumFrontierFoundations.ObserverCrossedProductAndCausalSets`
     (`generalizedEntropy`, `typeIIRenormGenEntropy`, `CrossedProductStateData`,
     `CrossedProductDynamicsLaw`, `observer_crossed_product_admits_renormalized_trace`,
     `gsl_monotone_under_horizon_dpi`) and `InevitableLaws.HorizonThermodynamicsAndGravity`
     (`SemiclassicalHorizonLaws`, `semiclassical_horizon_laws_hold`).
   - Proves exact invariance of `pageTime` and `ΔS_gen` under CLPW crossed-product clock
     and additive zero-point renormalization shifts `cShift : ℝ`
     (`jtRenorm_crossover_iff`, `jtRenorm_deltaS_invariant`, `jt_cShift_not_entailed`).
4. **Perturbative vs. Non-Perturbative Separation Wall & Honest 4D QG Boundary:**
   - Proves that any perturbative-only truncation omitting the `exp(-S₀)` replica-wormhole
     saddle strictly violates `jtTotalBHBound p` past `unitarityViolationTime p` and diverges
     above every finite ceiling (`perturbative_truncation_violates_unitarity`,
     `perturbative_omits_wormhole_dominance`).
   - Proves via `Becoming.Kernel.Modal.ParamIndep` and
     `OperationalSpace.metaethical_firewall_universal` that descriptive 2D JT dynamics
     cannot entail full 4D non-perturbative curved-spacetime quantum gravity
     (`jt_2d_cannot_entail_4d_curved_qg`) or `Becoming.Unrestricted`
     (`jt_2d_never_entails_unrestricted`).

**Explicit Scope, Limitations & Open Frontiers (`Not proved`):**
- **Not proved:** Full 4D non-perturbative curved-spacetime quantum gravity, dynamical 4D
  Einstein metric backreaction beyond 1+1D JT dilaton / semiclassical horizon models, and
  4D interacting constructive Yang–Mills AQFT existence are **NOT proved** here.
- **Model–World Boundary (`验 ⊭`):** Empirical correspondence of semiclassical JT dilaton
  evaporation and replica-wormhole saddle selection depends on physical assumptions outside
  this model and cannot be eternally certified from finite observation prefixes.
- **Is–Ought & Zero-Point Boundary (`独 ⊭`):** Descriptive 2D JT Page-curve laws leave
  both the CLPW additive renormalization constant `cShift` and normative orientation
  (`Becoming.Unrestricted`) underdetermined (`ParamIndep`). Zero `UniversalKernel` or
  `CFP9DiscreteGaugeGravity` imports.
-/

namespace CFP9AnalyticFrontiers

open scoped Matrix Topology BigOperators
open Becoming.Kernel.Modal
open QuantumOperatorLayer
open QuantumMultiBody
open UmegakiDPI
open CausalFlowPhysics
open InevitableLaws
open QuantumFrontierFoundations

noncomputable section

/-! ## Section 1: 1+1D JT Gravity Saddle Parameters & Exact Page Transition -/

set_option genSizeOfSpec false in
/-- Physical parameters of an evaporating (or eternal, when `alpha_I = 0`) 1+1D
Jackiw–Teitelboim black hole coupled to a 2D conformal radiation bath:
- `S₀ > 0`: extremal topological entropy (`exp(-S₀)` weights higher-genus replica wormholes);
- `G > 0`: effective 2D Newton coupling;
- `phi_h > 0`: initial horizon dilaton above extremality;
- `s_qes ≥ 0`: bulk quantum-extremal-surface entropy offset;
- `S_rad0 ≥ 0`: initial radiation entropy strictly below `S₀ + phi_h / (4 * G) + s_qes`;
- `alpha_H > 0`: Hawking radiation entropy production rate;
- `alpha_I ≥ 0`: horizon dilaton evaporation rate (`0` recovers the eternal BH limit). -/
structure JTGravityParams where
  S₀ : ℝ
  hS₀ : 0 < S₀
  G : ℝ
  hG : 0 < G
  phi_h : ℝ
  hphi_h : 0 < phi_h
  s_qes : ℝ
  hs_qes : 0 ≤ s_qes
  S_rad0 : ℝ
  hS_rad0_nonneg : 0 ≤ S_rad0
  alpha_H : ℝ
  halpha_H : 0 < alpha_H
  alpha_I : ℝ
  halpha_I : 0 ≤ alpha_I
  hInitBelowBH : S_rad0 < S₀ + phi_h / (4 * G) + s_qes

/-- Total initial Bekenstein–Hawking / generalized unitarity ceiling
`S_BH_total = S₀ + phi_h / (4 * G) + s_qes`. -/
def jtTotalBHBound (p : JTGravityParams) : ℝ :=
  p.S₀ + p.phi_h / (4 * p.G) + p.s_qes

theorem jtTotalBHBound_eq_generalizedEntropy (p : JTGravityParams) :
    jtTotalBHBound p = generalizedEntropy p.phi_h p.G (p.S₀ + p.s_qes) := by
  unfold jtTotalBHBound generalizedEntropy
  ring

theorem jtTotalBHBound_pos (p : JTGravityParams) : 0 < jtTotalBHBound p := by
  unfold jtTotalBHBound
  have h4G : 0 < 4 * p.G := by linarith [p.hG]
  have hdiv : 0 < p.phi_h / (4 * p.G) := div_pos p.hphi_h h4G
  linarith [p.hS₀, p.hs_qes]

/-- Perturbative Hawking (disconnected / trivial QES `∅`) saddle entropy
`S_Hawking(t) = S_rad0 + alpha_H * t`, growing linearly without bound. -/
def hawkingSaddleEntropy (p : JTGravityParams) (t : ℝ) : ℝ :=
  p.S_rad0 + p.alpha_H * t

/-- Evaporating horizon dilaton `max 0 (phi_h - alpha_I * t)`, clamped at the extremal
horizon `φ = 0` after complete evaporation. -/
def evapDilaton (p : JTGravityParams) (t : ℝ) : ℝ :=
  max 0 (p.phi_h - p.alpha_I * t)

/-- Replica-wormhole / quantum-extremal-island saddle generalized entropy
`S_island(t) = generalizedEntropy (evapDilaton p t) G (S₀ + s_qes)`. -/
def islandSaddleEntropy (p : JTGravityParams) (t : ℝ) : ℝ :=
  generalizedEntropy (evapDilaton p t) p.G (p.S₀ + p.s_qes)

theorem islandSaddleEntropy_eq (p : JTGravityParams) (t : ℝ) :
    islandSaddleEntropy p t = p.S₀ + evapDilaton p t / (4 * p.G) + p.s_qes := by
  unfold islandSaddleEntropy generalizedEntropy
  ring

/-- Non-perturbative JT generalized entropy `S_gen(t) = min (S_Hawking(t)) (S_island(t))`. -/
def jtPageEntropy (p : JTGravityParams) (t : ℝ) : ℝ :=
  min (hawkingSaddleEntropy p t) (islandSaddleEntropy p t)

/-- Exact Page phase-transition time `t_Page`, handling both pre-extremal crossover
(`alpha_I * (S₀ + s_qes - S_rad0) ≤ phi_h * alpha_H`) and post-evaporation remnant
crossover (`phi_h * alpha_H < alpha_I * (S₀ + s_qes - S_rad0)`). -/
def pageTime (p : JTGravityParams) : ℝ :=
  if p.alpha_I * (p.S₀ + p.s_qes - p.S_rad0) ≤ p.phi_h * p.alpha_H then
    (jtTotalBHBound p - p.S_rad0) / (p.alpha_H + p.alpha_I / (4 * p.G))
  else
    (p.S₀ + p.s_qes - p.S_rad0) / p.alpha_H

/-- Time at which the perturbative Hawking saddle alone reaches `jtTotalBHBound p`. -/
def unitarityViolationTime (p : JTGravityParams) : ℝ :=
  (jtTotalBHBound p - p.S_rad0) / p.alpha_H

theorem hawkingSaddleEntropy_strictMono (p : JTGravityParams) {t₁ t₂ : ℝ} (h : t₁ < t₂) :
    hawkingSaddleEntropy p t₁ < hawkingSaddleEntropy p t₂ := by
  unfold hawkingSaddleEntropy
  nlinarith [p.halpha_H, h]

theorem hawkingSaddleEntropy_mono (p : JTGravityParams) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    hawkingSaddleEntropy p t₁ ≤ hawkingSaddleEntropy p t₂ := by
  unfold hawkingSaddleEntropy
  nlinarith [p.halpha_H, h]

theorem evapDilaton_zero (p : JTGravityParams) : evapDilaton p 0 = p.phi_h := by
  unfold evapDilaton
  rw [mul_zero, sub_zero, max_eq_right p.hphi_h.le]

theorem evapDilaton_le_phi_h (p : JTGravityParams) {t : ℝ} (ht : 0 ≤ t) :
    evapDilaton p t ≤ p.phi_h := by
  unfold evapDilaton
  exact max_le p.hphi_h.le (by nlinarith [p.halpha_I, ht])

theorem evapDilaton_antitone (p : JTGravityParams) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    evapDilaton p t₂ ≤ evapDilaton p t₁ := by
  unfold evapDilaton
  exact max_le (le_max_left _ _) (le_trans (by nlinarith [p.halpha_I, h]) (le_max_right _ _))

theorem islandSaddleEntropy_zero (p : JTGravityParams) :
    islandSaddleEntropy p 0 = jtTotalBHBound p := by
  rw [islandSaddleEntropy_eq, evapDilaton_zero]
  rfl

theorem islandSaddleEntropy_le_bound (p : JTGravityParams) {t : ℝ} (ht : 0 ≤ t) :
    islandSaddleEntropy p t ≤ jtTotalBHBound p := by
  rw [islandSaddleEntropy_eq]
  unfold jtTotalBHBound
  have h4G : 0 < 4 * p.G := by linarith [p.hG]
  have hdiv : evapDilaton p t / (4 * p.G) ≤ p.phi_h / (4 * p.G) :=
    div_le_div_of_nonneg_right (evapDilaton_le_phi_h p ht) h4G.le
  linarith

theorem islandSaddleEntropy_antitone (p : JTGravityParams) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    islandSaddleEntropy p t₂ ≤ islandSaddleEntropy p t₁ := by
  rw [islandSaddleEntropy_eq, islandSaddleEntropy_eq]
  have h4G : 0 < 4 * p.G := by linarith [p.hG]
  have hdiv : evapDilaton p t₂ / (4 * p.G) ≤ evapDilaton p t₁ / (4 * p.G) :=
    div_le_div_of_nonneg_right (evapDilaton_antitone p h) h4G.le
  linarith

theorem islandSaddleEntropy_ge_extremal (p : JTGravityParams) (t : ℝ) :
    p.S₀ + p.s_qes ≤ islandSaddleEntropy p t := by
  rw [islandSaddleEntropy_eq]
  unfold evapDilaton
  have h4G : 0 < 4 * p.G := by linarith [p.hG]
  have hnn : 0 ≤ max 0 (p.phi_h - p.alpha_I * t) / (4 * p.G) :=
    div_nonneg (le_max_left _ _) h4G.le
  linarith

theorem islandSaddleEntropy_reaches_extremal_floor (p : JTGravityParams) (hI : 0 < p.alpha_I)
    {t : ℝ} (ht : p.phi_h / p.alpha_I ≤ t) :
    islandSaddleEntropy p t = p.S₀ + p.s_qes := by
  have hmul : p.phi_h ≤ p.alpha_I * t := by
    rw [mul_comm]
    exact (div_le_iff₀ hI).mp ht
  have hdil : evapDilaton p t = 0 := by
    unfold evapDilaton
    exact max_eq_left (by linarith)
  rw [islandSaddleEntropy_eq, hdil, zero_div]
  ring

theorem pageTime_pos (p : JTGravityParams) : 0 < pageTime p := by
  by_cases h : p.alpha_I * (p.S₀ + p.s_qes - p.S_rad0) ≤ p.phi_h * p.alpha_H
  · simp only [pageTime, if_pos h]
    have h4G : 0 < 4 * p.G := by linarith [p.hG]
    have hden : 0 < p.alpha_H + p.alpha_I / (4 * p.G) :=
      add_pos_of_pos_of_nonneg p.halpha_H (div_nonneg p.halpha_I h4G.le)
    have hnum : 0 < jtTotalBHBound p - p.S_rad0 := by
      unfold jtTotalBHBound
      linarith [p.hInitBelowBH]
    exact div_pos hnum hden
  · simp only [pageTime, if_neg h]
    have hgt : p.phi_h * p.alpha_H < p.alpha_I * (p.S₀ + p.s_qes - p.S_rad0) :=
      lt_of_not_ge h
    have hnum : 0 < p.S₀ + p.s_qes - p.S_rad0 := by
      nlinarith [p.halpha_I, p.hphi_h, p.halpha_H, hgt]
    exact div_pos hnum p.halpha_H

theorem hawking_eq_island_at_pageTime (p : JTGravityParams) :
    hawkingSaddleEntropy p (pageTime p) = islandSaddleEntropy p (pageTime p) := by
  by_cases h : p.alpha_I * (p.S₀ + p.s_qes - p.S_rad0) ≤ p.phi_h * p.alpha_H
  · simp only [pageTime, if_pos h]
    let den := p.alpha_H + p.alpha_I / (4 * p.G)
    let t := (jtTotalBHBound p - p.S_rad0) / den
    have h4G : 0 < 4 * p.G := by linarith [p.hG]
    have hden : 0 < den :=
      add_pos_of_pos_of_nonneg p.halpha_H (div_nonneg p.halpha_I h4G.le)
    have ht_mul : t * den = jtTotalBHBound p - p.S_rad0 := div_mul_cancel₀ _ hden.ne'
    have hprod_eq : (p.phi_h - p.alpha_I * t) * den =
        p.phi_h * p.alpha_H - p.alpha_I * (p.S₀ + p.s_qes - p.S_rad0) := by
      calc
        (p.phi_h - p.alpha_I * t) * den
            = p.phi_h * (p.alpha_H + p.alpha_I / (4 * p.G)) - p.alpha_I * (t * den) := by
              dsimp [den]
              ring
        _ = p.phi_h * p.alpha_H + p.phi_h * (p.alpha_I / (4 * p.G)) -
              p.alpha_I * (p.S₀ + p.phi_h / (4 * p.G) + p.s_qes - p.S_rad0) := by
              rw [ht_mul]
              unfold jtTotalBHBound
              ring
        _ = p.phi_h * p.alpha_H - p.alpha_I * (p.S₀ + p.s_qes - p.S_rad0) := by
              ring
    have hdil_nonneg : 0 ≤ p.phi_h - p.alpha_I * t := by
      have hmul_nonneg : 0 ≤ (p.phi_h - p.alpha_I * t) * den := by
        rw [hprod_eq]
        linarith
      nlinarith [hden, hmul_nonneg]
    have hdil : evapDilaton p t = p.phi_h - p.alpha_I * t := by
      unfold evapDilaton
      exact max_eq_right hdil_nonneg
    change hawkingSaddleEntropy p t = islandSaddleEntropy p t
    rw [islandSaddleEntropy_eq, hdil]
    unfold hawkingSaddleEntropy
    have hsplit : p.alpha_H * t + (p.alpha_I * t) / (4 * p.G) = jtTotalBHBound p - p.S_rad0 := by
      calc
        p.alpha_H * t + (p.alpha_I * t) / (4 * p.G) = t * den := by
          dsimp [den]
          ring
        _ = jtTotalBHBound p - p.S_rad0 := ht_mul
    have hbh : p.S₀ + (p.phi_h - p.alpha_I * t) / (4 * p.G) + p.s_qes =
        jtTotalBHBound p - (p.alpha_I * t) / (4 * p.G) := by
      unfold jtTotalBHBound
      ring
    rw [hbh]
    linarith [hsplit]
  · simp only [pageTime, if_neg h]
    let t := (p.S₀ + p.s_qes - p.S_rad0) / p.alpha_H
    have ht_mul : t * p.alpha_H = p.S₀ + p.s_qes - p.S_rad0 :=
      div_mul_cancel₀ _ p.halpha_H.ne'
    have hprod_lt : (p.phi_h - p.alpha_I * t) * p.alpha_H < 0 := by
      have hid : (p.phi_h - p.alpha_I * t) * p.alpha_H =
          p.phi_h * p.alpha_H - p.alpha_I * (p.S₀ + p.s_qes - p.S_rad0) := by
        calc
          (p.phi_h - p.alpha_I * t) * p.alpha_H = p.phi_h * p.alpha_H - p.alpha_I * (t * p.alpha_H) := by
            ring
          _ = p.phi_h * p.alpha_H - p.alpha_I * (p.S₀ + p.s_qes - p.S_rad0) := by
            rw [ht_mul]
      rw [hid]
      linarith [lt_of_not_ge h]
    have hdil_nonpos : p.phi_h - p.alpha_I * t ≤ 0 := by
      nlinarith [p.halpha_H, hprod_lt]
    have hdil : evapDilaton p t = 0 := by
      unfold evapDilaton
      exact max_eq_left hdil_nonpos
    change hawkingSaddleEntropy p t = islandSaddleEntropy p t
    rw [islandSaddleEntropy_eq, hdil, zero_div]
    unfold hawkingSaddleEntropy
    rw [mul_comm p.alpha_H t, ht_mul]
    ring

theorem hawking_lt_island_of_lt_pageTime (p : JTGravityParams) {t : ℝ} (ht : t < pageTime p) :
    hawkingSaddleEntropy p t < islandSaddleEntropy p t := by
  have hH : hawkingSaddleEntropy p t < hawkingSaddleEntropy p (pageTime p) :=
    hawkingSaddleEntropy_strictMono p ht
  have hI : islandSaddleEntropy p (pageTime p) ≤ islandSaddleEntropy p t :=
    islandSaddleEntropy_antitone p ht.le
  linarith [hawking_eq_island_at_pageTime p]

theorem island_le_hawking_of_ge_pageTime (p : JTGravityParams) {t : ℝ} (ht : pageTime p ≤ t) :
    islandSaddleEntropy p t ≤ hawkingSaddleEntropy p t := by
  have hH : hawkingSaddleEntropy p (pageTime p) ≤ hawkingSaddleEntropy p t :=
    hawkingSaddleEntropy_mono p ht
  have hI : islandSaddleEntropy p t ≤ islandSaddleEntropy p (pageTime p) :=
    islandSaddleEntropy_antitone p ht
  linarith [hawking_eq_island_at_pageTime p]

theorem island_lt_hawking_of_gt_pageTime (p : JTGravityParams) {t : ℝ} (ht : pageTime p < t) :
    islandSaddleEntropy p t < hawkingSaddleEntropy p t := by
  have hH : hawkingSaddleEntropy p (pageTime p) < hawkingSaddleEntropy p t :=
    hawkingSaddleEntropy_strictMono p ht
  have hI : islandSaddleEntropy p t ≤ islandSaddleEntropy p (pageTime p) :=
    islandSaddleEntropy_antitone p ht.le
  linarith [hawking_eq_island_at_pageTime p]

theorem jtPageEntropy_eq_hawking_of_le_pageTime (p : JTGravityParams) {t : ℝ} (ht : t ≤ pageTime p) :
    jtPageEntropy p t = hawkingSaddleEntropy p t := by
  unfold jtPageEntropy
  rcases eq_or_lt_of_le ht with rfl | hlt
  · exact min_eq_left (hawking_eq_island_at_pageTime p).le
  · exact min_eq_left (hawking_lt_island_of_lt_pageTime p hlt).le

theorem jtPageEntropy_eq_island_of_ge_pageTime (p : JTGravityParams) {t : ℝ} (ht : pageTime p ≤ t) :
    jtPageEntropy p t = islandSaddleEntropy p t := by
  unfold jtPageEntropy
  exact min_eq_right (island_le_hawking_of_ge_pageTime p ht)

theorem jtPageEntropy_unitarity_bound (p : JTGravityParams) {t : ℝ} (ht : 0 ≤ t) :
    jtPageEntropy p t ≤ jtTotalBHBound p :=
  le_trans (min_le_right _ _) (islandSaddleEntropy_le_bound p ht)

theorem jtPageEntropy_increasing_pre_page (p : JTGravityParams) {t₁ t₂ : ℝ}
    (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ pageTime p) :
    jtPageEntropy p t₁ ≤ jtPageEntropy p t₂ := by
  rw [jtPageEntropy_eq_hawking_of_le_pageTime p (h12.trans h2),
    jtPageEntropy_eq_hawking_of_le_pageTime p h2]
  exact hawkingSaddleEntropy_mono p h12

theorem jtPageEntropy_nonincreasing_post_page (p : JTGravityParams) {t₁ t₂ : ℝ}
    (h1 : pageTime p ≤ t₁) (h12 : t₁ ≤ t₂) :
    jtPageEntropy p t₂ ≤ jtPageEntropy p t₁ := by
  rw [jtPageEntropy_eq_island_of_ge_pageTime p (h1.trans h12),
    jtPageEntropy_eq_island_of_ge_pageTime p h1]
  exact islandSaddleEntropy_antitone p h12

theorem eternal_jt_pageTime_eq_unitarityViolationTime (p : JTGravityParams) (hI : p.alpha_I = 0) :
    pageTime p = unitarityViolationTime p := by
  have hcond : p.alpha_I * (p.S₀ + p.s_qes - p.S_rad0) ≤ p.phi_h * p.alpha_H := by
    rw [hI, zero_mul]
    exact (mul_pos p.hphi_h p.halpha_H).le
  unfold pageTime unitarityViolationTime
  rw [if_pos hcond, hI, zero_div, add_zero]

theorem unitarityViolationTime_pos (p : JTGravityParams) : 0 < unitarityViolationTime p := by
  unfold unitarityViolationTime jtTotalBHBound
  exact div_pos (sub_pos.mpr p.hInitBelowBH) p.halpha_H

theorem hawkingSaddleEntropy_at_unitarityViolationTime (p : JTGravityParams) :
    hawkingSaddleEntropy p (unitarityViolationTime p) = jtTotalBHBound p := by
  unfold hawkingSaddleEntropy unitarityViolationTime
  rw [mul_comm p.alpha_H, div_mul_cancel₀ _ p.halpha_H.ne']
  ring

theorem pageTime_le_unitarityViolationTime (p : JTGravityParams) :
    pageTime p ≤ unitarityViolationTime p := by
  have hle : hawkingSaddleEntropy p (pageTime p) ≤ jtTotalBHBound p := by
    rw [hawking_eq_island_at_pageTime p]
    exact islandSaddleEntropy_le_bound p (pageTime_pos p).le
  unfold hawkingSaddleEntropy unitarityViolationTime at *
  have hmul : pageTime p * p.alpha_H ≤ jtTotalBHBound p - p.S_rad0 := by
    rw [mul_comm]
    linarith
  exact (le_div_iff₀ p.halpha_H).mpr hmul

/-! ## Section 2: Non-Perturbative Replica-Wormhole `exp(-S₀)` Purity Sum -/

/-- Perturbative disconnected Hawking saddle contribution `exp (-S_Hawking(t))` to the
radiation Rényi-2 purity. -/
def hawkingPurityTerm (p : JTGravityParams) (t : ℝ) : ℝ :=
  Real.exp (-hawkingSaddleEntropy p t)

/-- Non-perturbative connected replica-wormhole saddle contribution `exp (-S_island(t))`
carrying the topological `exp (-S₀)` factor. -/
def replicaWormholeTerm (p : JTGravityParams) (t : ℝ) : ℝ :=
  Real.exp (-islandSaddleEntropy p t)

theorem replicaWormholeTerm_eq_exp_neg_S0 (p : JTGravityParams) (t : ℝ) :
    replicaWormholeTerm p t =
      Real.exp (-p.S₀) * Real.exp (-(evapDilaton p t / (4 * p.G) + p.s_qes)) := by
  unfold replicaWormholeTerm
  have hexp : -islandSaddleEntropy p t =
      -p.S₀ + -(evapDilaton p t / (4 * p.G) + p.s_qes) := by
    rw [islandSaddleEntropy_eq]
    ring
  rw [hexp, Real.exp_add]

/-- Total two-saddle gravitational Rényi-2 purity `exp(-S_Hawking(t)) + exp(-S_island(t))`. -/
def jtTwoSaddlePurity (p : JTGravityParams) (t : ℝ) : ℝ :=
  hawkingPurityTerm p t + replicaWormholeTerm p t

/-- Effective Rényi-2 entropy `-log (jtTwoSaddlePurity p t)` arising from the sum over both
disconnected Hawking and connected `exp(-S₀)` replica-wormhole saddles. -/
def jtEffectiveEntropy (p : JTGravityParams) (t : ℝ) : ℝ :=
  -Real.log (jtTwoSaddlePurity p t)

theorem jtTwoSaddlePurity_pos (p : JTGravityParams) (t : ℝ) :
    0 < jtTwoSaddlePurity p t :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

theorem jtTwoSaddlePurity_ge_max_saddle (p : JTGravityParams) (t : ℝ) :
    Real.exp (-jtPageEntropy p t) ≤ jtTwoSaddlePurity p t := by
  unfold jtTwoSaddlePurity jtPageEntropy hawkingPurityTerm replicaWormholeTerm
  rcases le_total (hawkingSaddleEntropy p t) (islandSaddleEntropy p t) with hle | hle
  · rw [min_eq_left hle]
    exact le_add_of_le_of_nonneg le_rfl (Real.exp_pos _).le
  · rw [min_eq_right hle]
    exact le_add_of_nonneg_of_le (Real.exp_pos _).le le_rfl

theorem jtTwoSaddlePurity_le_two_mul_max_saddle (p : JTGravityParams) (t : ℝ) :
    jtTwoSaddlePurity p t ≤ 2 * Real.exp (-jtPageEntropy p t) := by
  unfold jtTwoSaddlePurity jtPageEntropy hawkingPurityTerm replicaWormholeTerm
  have h1 : Real.exp (-hawkingSaddleEntropy p t) ≤
      Real.exp (-min (hawkingSaddleEntropy p t) (islandSaddleEntropy p t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))
  have h2 : Real.exp (-islandSaddleEntropy p t) ≤
      Real.exp (-min (hawkingSaddleEntropy p t) (islandSaddleEntropy p t)) :=
    Real.exp_le_exp.mpr (neg_le_neg (min_le_right _ _))
  linarith

theorem jtEffectiveEntropy_le_jtPageEntropy (p : JTGravityParams) (t : ℝ) :
    jtEffectiveEntropy p t ≤ jtPageEntropy p t := by
  have hlog : Real.log (Real.exp (-jtPageEntropy p t)) ≤ Real.log (jtTwoSaddlePurity p t) :=
    Real.log_le_log (Real.exp_pos _) (jtTwoSaddlePurity_ge_max_saddle p t)
  rw [Real.log_exp] at hlog
  unfold jtEffectiveEntropy
  linarith

theorem jtPageEntropy_sub_log_two_le_jtEffectiveEntropy (p : JTGravityParams) (t : ℝ) :
    jtPageEntropy p t - Real.log 2 ≤ jtEffectiveEntropy p t := by
  have hlog : Real.log (jtTwoSaddlePurity p t) ≤
      Real.log (2 * Real.exp (-jtPageEntropy p t)) :=
    Real.log_le_log (jtTwoSaddlePurity_pos p t) (jtTwoSaddlePurity_le_two_mul_max_saddle p t)
  rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at hlog
  unfold jtEffectiveEntropy
  linarith

theorem jtEffectiveEntropy_unitarity_bound (p : JTGravityParams) {t : ℝ} (ht : 0 ≤ t) :
    jtEffectiveEntropy p t ≤ jtTotalBHBound p :=
  le_trans (jtEffectiveEntropy_le_jtPageEntropy p t) (jtPageEntropy_unitarity_bound p ht)

theorem replicaWormhole_dominates_post_page (p : JTGravityParams) {t : ℝ}
    (ht : pageTime p < t) :
    hawkingPurityTerm p t < replicaWormholeTerm p t :=
  Real.exp_lt_exp.mpr (neg_lt_neg (island_lt_hawking_of_gt_pageTime p ht))

/-- Master Prop-valued summary structure bundling the exact 1+1D JT Page-curve phase
transition and two-saddle `log 2` sandwich. -/
structure JTPageCurveLaw (p : JTGravityParams) : Prop where
  pageTimePos : 0 < pageTime p
  crossoverExact : hawkingSaddleEntropy p (pageTime p) = islandSaddleEntropy p (pageTime p)
  hawkingDominatesPrePage : ∀ t, t < pageTime p → jtPageEntropy p t = hawkingSaddleEntropy p t
  islandDominatesPostPage : ∀ t, pageTime p ≤ t → jtPageEntropy p t = islandSaddleEntropy p t
  unitarityRestored : ∀ t, 0 ≤ t → jtPageEntropy p t ≤ jtTotalBHBound p
  twoSaddleSandwich : ∀ t,
    jtPageEntropy p t - Real.log 2 ≤ jtEffectiveEntropy p t ∧
    jtEffectiveEntropy p t ≤ jtPageEntropy p t

theorem jtPageCurveLaw_holds (p : JTGravityParams) : JTPageCurveLaw p where
  pageTimePos := pageTime_pos p
  crossoverExact := hawking_eq_island_at_pageTime p
  hawkingDominatesPrePage := fun _ ht => jtPageEntropy_eq_hawking_of_le_pageTime p ht.le
  islandDominatesPostPage := fun _ ht => jtPageEntropy_eq_island_of_ge_pageTime p ht
  unitarityRestored := fun _ ht => jtPageEntropy_unitarity_bound p ht
  twoSaddleSandwich := fun t =>
    ⟨jtPageEntropy_sub_log_two_le_jtEffectiveEntropy p t,
     jtEffectiveEntropy_le_jtPageEntropy p t⟩

/-! ## Section 3: CLPW Observer Crossed-Product & Horizon Thermodynamics Bridge -/

/-- CLPW crossed-product Type II renormalized Hawking entropy with clock shift `clockTerm`
and additive zero-point constant `cShift`. -/
def jtRenormHawking (p : JTGravityParams) (clockTerm cShift t : ℝ) : ℝ :=
  hawkingSaddleEntropy p t + clockTerm + cShift

/-- CLPW crossed-product Type II renormalized island entropy built directly via
`QuantumFrontierFoundations.typeIIRenormGenEntropy`. -/
def jtRenormIsland (p : JTGravityParams) (clockTerm cShift t : ℝ) : ℝ :=
  typeIIRenormGenEntropy (evapDilaton p t) p.G (p.S₀ + p.s_qes) clockTerm cShift

/-- Type II renormalized JT Page curve `min (jtRenormHawking ...) (jtRenormIsland ...)`. -/
def jtRenormPageEntropy (p : JTGravityParams) (clockTerm cShift t : ℝ) : ℝ :=
  min (jtRenormHawking p clockTerm cShift t) (jtRenormIsland p clockTerm cShift t)

theorem jtRenormIsland_eq_island_add (p : JTGravityParams) (clockTerm cShift t : ℝ) :
    jtRenormIsland p clockTerm cShift t = islandSaddleEntropy p t + clockTerm + cShift := by
  unfold jtRenormIsland typeIIRenormGenEntropy islandSaddleEntropy generalizedEntropy
  ring

theorem jtRenormPageEntropy_eq_add (p : JTGravityParams) (clockTerm cShift t : ℝ) :
    jtRenormPageEntropy p clockTerm cShift t = jtPageEntropy p t + clockTerm + cShift := by
  unfold jtRenormPageEntropy jtPageEntropy
  rw [jtRenormIsland_eq_island_add]
  unfold jtRenormHawking
  rcases le_total (hawkingSaddleEntropy p t) (islandSaddleEntropy p t) with hle | hle
  · rw [min_eq_left hle, min_eq_left (by linarith)]
  · rw [min_eq_right hle, min_eq_right (by linarith)]

theorem jtRenorm_crossover_iff (p : JTGravityParams) (clockTerm cShift t : ℝ) :
    jtRenormHawking p clockTerm cShift t ≤ jtRenormIsland p clockTerm cShift t ↔
      hawkingSaddleEntropy p t ≤ islandSaddleEntropy p t := by
  rw [jtRenormIsland_eq_island_add]
  unfold jtRenormHawking
  constructor <;> intro h <;> linarith

theorem jtRenorm_deltaS_invariant (p : JTGravityParams)
    (clockTerm clockTerm' cShift cShift' t₁ t₂ : ℝ) :
    jtRenormPageEntropy p clockTerm cShift t₂ - jtRenormPageEntropy p clockTerm cShift t₁ =
      jtRenormPageEntropy p clockTerm' cShift' t₂ - jtRenormPageEntropy p clockTerm' cShift' t₁ := by
  rw [jtRenormPageEntropy_eq_add, jtRenormPageEntropy_eq_add,
    jtRenormPageEntropy_eq_add, jtRenormPageEntropy_eq_add]
  ring

/-- Constructs `QuantumFrontierFoundations.CrossedProductStateData` for any pre-Page
Hawking evolution interval `t₁ ≤ t₂`, matching `ΔS_gen_obs = alpha_H * (t₂ - t₁) ≥ 0`. -/
def jtHawkingCrossedData (p : JTGravityParams) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂) (clock : ℝ) :
    CrossedProductStateData where
  area₁ := p.phi_h
  area₂ := p.phi_h
  G := p.G
  hG := p.hG
  s₁ := hawkingSaddleEntropy p t₁
  s₂ := hawkingSaddleEntropy p t₂
  clock₁ := clock
  clock₂ := clock
  ΔS_gen_obs := p.alpha_H * (t₂ - t₁)
  hBalance := by
    unfold generalizedEntropy hawkingSaddleEntropy
    ring
  hGsl := mul_nonneg p.halpha_H.le (sub_nonneg.mpr h12)

theorem jt_hawking_crossed_product_law (p : JTGravityParams) {t₁ t₂ : ℝ} (h12 : t₁ ≤ t₂)
    (clock cShift : ℝ) :
    CrossedProductDynamicsLaw (jtHawkingCrossedData p h12 clock) cShift :=
  crossed_product_law_holds (jtHawkingCrossedData p h12 clock) cShift

/-- Named bridge summary uniting CLPW renormalized trace invariance, exact `ΔS_gen`
`cShift`-independence, and Type II matter-clock entropy invariance. -/
structure JTCLPWTraceBridge {s : Type*} [Fintype s] [DecidableEq s]
    (alg : ObserverClockAlgebra s) (p : JTGravityParams) (pMod : ℝ)
    (A : Matrix s s ℂ) (c' t₁ t₂ : ℝ) : Prop where
  tracePos : 0 < renormalizedTrace alg.shiftConst alg.ρMat 1 (Real.exp (-alg.qMin))
  traceUnitaryInvariant :
    let w := SpectralWitness.ofHermitian alg.hH_mod
    let U := modularDressingUnitary w pMod
    let hU := modularDressingUnitary_isUnitary w pMod
    renormalizedTrace alg.shiftConst ((unitaryKrausChannel U hU.1).applyDensity alg.ρMat)
      (dressedObservable w pMod A) (Real.exp (-alg.qMin)) =
      renormalizedTrace alg.shiftConst alg.ρMat A (Real.exp (-alg.qMin))
  matterEntropyDiffInvariant :
    typeIIRenormalizedEntropy c' alg.ρMat alg.clockTerm -
      typeIIRenormalizedEntropy alg.shiftConst alg.ρMat alg.clockTerm =
      c' - alg.shiftConst
  pageEntropyDiffInvariant :
    jtRenormPageEntropy p alg.clockTerm c' t₂ - jtRenormPageEntropy p alg.clockTerm c' t₁ =
      jtRenormPageEntropy p alg.clockTerm alg.shiftConst t₂ -
      jtRenormPageEntropy p alg.clockTerm alg.shiftConst t₁

theorem jt_clpw_trace_and_page_diff_bridge {s : Type*} [Fintype s] [DecidableEq s]
    (alg : ObserverClockAlgebra s) (p : JTGravityParams) (pMod : ℝ)
    (A : Matrix s s ℂ) (c' t₁ t₂ : ℝ) :
    JTCLPWTraceBridge alg p pMod A c' t₁ t₂ := by
  have hObs := observer_crossed_product_admits_renormalized_trace alg pMod A c'
  refine ⟨hObs.1, hObs.2.1, hObs.2.2, ?_⟩
  exact jtRenorm_deltaS_invariant p alg.clockTerm alg.clockTerm c' alg.shiftConst t₁ t₂

/-- Named bridge joining `QuantumFrontierFoundations.gsl_monotone_under_horizon_dpi`
with pre-Page Hawking GSL growth, post-Page island turnover, and CLPW crossed-product laws. -/
structure JTHorizonGSLBridge {s e : Type*} [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρ : DensityState s) (ω : DensityState e)
    (p : JTGravityParams) (area area' t₁ t₂ t₃ : ℝ) : Prop where
  gslMonotone :
    let out := (unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω)
    let ρ'Out := partialTraceB_density out
    generalizedEntropy area p.G (vonNeumannEnt ρ) ≤
      generalizedEntropy area' p.G (vonNeumannEnt ρ'Out)
  prePageIncreasing : jtPageEntropy p t₁ ≤ jtPageEntropy p t₂
  postPageNonincreasing : jtPageEntropy p t₃ ≤ jtPageEntropy p (pageTime p)
  crossedProductLaw : ∀ (h12 : t₁ ≤ t₂),
    CrossedProductDynamicsLaw (jtHawkingCrossedData p h12 0) 0

theorem jt_pre_page_matches_horizon_gsl {s e : Type*}
    [Fintype s] [DecidableEq s] [Fintype e] [DecidableEq e]
    (U : Matrix (s × e) (s × e) ℂ) (hU : IsUnitary U)
    (ρ : DensityState s) (ω : DensityState e)
    (hE : SupportLe (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))).mat ω.mat)
    (p : JTGravityParams) (area area' : ℝ)
    (hClausius : bathEntropyFlow (partialTraceA_density
      ((unitaryKrausChannel U hU.1).applyDensity (DensityState.kronecker ρ ω))) ω ≤
      area' / (4 * p.G) - area / (4 * p.G))
    {t₁ t₂ t₃ : ℝ} (h12 : t₁ ≤ t₂) (h2Page : t₂ ≤ pageTime p)
    (hPage3 : pageTime p ≤ t₃) :
    JTHorizonGSLBridge U hU ρ ω p area area' t₁ t₂ t₃ where
  gslMonotone := gsl_monotone_under_horizon_dpi U hU ρ ω hE area area' p.G hClausius
  prePageIncreasing := jtPageEntropy_increasing_pre_page p h12 h2Page
  postPageNonincreasing := jtPageEntropy_nonincreasing_post_page p le_rfl hPage3
  crossedProductLaw := fun h12' => jt_hawking_crossed_product_law p h12' 0 0

/-- Embeds 2D JT Newton coupling `p.G` into `InevitableLaws.HorizonParameters`. -/
def jtToHorizonParams (micro : MicroSpacetimeModel) (p : JTGravityParams)
    (c : PositiveHorizonScale) (Λ : ℝ) : HorizonParameters where
  micro := micro
  G := ⟨p.G, p.hG⟩
  c := c
  Λ := Λ

theorem jt_horizon_laws_hold (hbar : PositiveHorizonScale) (micro : MicroSpacetimeModel)
    (p : JTGravityParams) (c : PositiveHorizonScale) (Λ : ℝ) :
    SemiclassicalHorizonLaws hbar (jtToHorizonParams micro p c Λ) ∧
    jtTotalBHBound p =
      generalizedEntropy p.phi_h (jtToHorizonParams micro p c Λ).G.val (p.S₀ + p.s_qes) :=
  ⟨semiclassical_horizon_laws_hold hbar (jtToHorizonParams micro p c Λ),
   jtTotalBHBound_eq_generalizedEntropy p⟩

set_option genSizeOfSpec false in
/-- Configuration bundling `JTGravityParams` with observer clock term and two radiation times
for `ParamIndep` over the CLPW additive zero-point constant `cShift : ℝ`. -/
structure JTRenormConfig where
  params : JTGravityParams
  clockTerm : ℝ
  t₁ : ℝ
  t₂ : ℝ
  ht₁ : 0 ≤ t₁

/-- Type II renormalized JT Page-curve transition law parameterized by configuration `cfg` and
CLPW additive trace shift `cShift : ℝ`. -/
structure JTRenormTransitionLaw (cfg : JTRenormConfig) (cShift : ℝ) : Prop where
  traceWeightPos : 0 < Real.exp cShift
  deltaSExact :
    jtRenormPageEntropy cfg.params cfg.clockTerm cShift cfg.t₂ -
      jtRenormPageEntropy cfg.params cfg.clockTerm cShift cfg.t₁ =
      jtPageEntropy cfg.params cfg.t₂ - jtPageEntropy cfg.params cfg.t₁
  shiftedUnitarityBound :
    jtRenormPageEntropy cfg.params cfg.clockTerm cShift cfg.t₁ ≤
      jtTotalBHBound cfg.params + cfg.clockTerm + cShift

theorem jtRenormTransitionLaw_holds (cfg : JTRenormConfig) (cShift : ℝ) :
    JTRenormTransitionLaw cfg cShift where
  traceWeightPos := Real.exp_pos cShift
  deltaSExact := by
    rw [jtRenormPageEntropy_eq_add, jtRenormPageEntropy_eq_add]
    ring
  shiftedUnitarityBound := by
    rw [jtRenormPageEntropy_eq_add]
    linarith [jtPageEntropy_unitarity_bound cfg.params cfg.ht₁]

theorem jtRenormTransitionLaw_paramIndep :
    ParamIndep JTRenormTransitionLaw :=
  fun cfg cShift cShift' h =>
    { traceWeightPos := Real.exp_pos cShift'
      deltaSExact := by
        have hS := h.deltaSExact
        rw [jtRenormPageEntropy_eq_add, jtRenormPageEntropy_eq_add] at hS ⊢
        rw [show jtPageEntropy cfg.params cfg.t₂ + cfg.clockTerm + cShift' -
            (jtPageEntropy cfg.params cfg.t₁ + cfg.clockTerm + cShift') =
            jtPageEntropy cfg.params cfg.t₂ + cfg.clockTerm + cShift -
            (jtPageEntropy cfg.params cfg.t₁ + cfg.clockTerm + cShift) by ring]
        exact hS
      shiftedUnitarityBound := by
        have hB := h.shiftedUnitarityBound
        rw [jtRenormPageEntropy_eq_add] at hB ⊢
        linarith }

/-! ## Section 4: Perturbative vs. Non-Perturbative Separation Wall & 4D QG Boundary -/

/-- Perturbative-only truncation predicate: keeps only the genus-0 Hawking saddle
`hawkingSaddleEntropy p t`, omitting the `exp(-S₀)` replica-wormhole island saddle. -/
def PerturbativeOnlyEntropy (p : JTGravityParams) (S_pert : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → S_pert t = hawkingSaddleEntropy p t

/-- **Perturbative vs. Non-Perturbative Separation Wall
(`perturbative_truncation_violates_unitarity`):**
1. For every radiation time `t > unitarityViolationTime p`, any perturbative-only truncation
   strictly exceeds the Bekenstein–Hawking unitarity ceiling `jtTotalBHBound p` (and diverges
   above every finite bound `B : ℝ`), while
2. The non-perturbative Page curve `jtPageEntropy p t` and two-saddle effective entropy
   `jtEffectiveEntropy p t` stay bounded by `jtTotalBHBound p` for all `t ≥ 0` and strictly
   below `S_pert t` for all `t > pageTime p`. -/
theorem perturbative_truncation_violates_unitarity (p : JTGravityParams)
    (S_pert : ℝ → ℝ) (hPert : PerturbativeOnlyEntropy p S_pert) :
    (∀ t : ℝ, unitarityViolationTime p < t →
      jtTotalBHBound p < S_pert t ∧ jtPageEntropy p t ≤ jtTotalBHBound p) ∧
    (∀ B : ℝ, ∃ t : ℝ, unitarityViolationTime p < t ∧ B < S_pert t) ∧
    (∀ t : ℝ, pageTime p < t →
      jtEffectiveEntropy p t ≤ jtPageEntropy p t ∧ jtPageEntropy p t < S_pert t) := by
  have hU_pos : 0 < unitarityViolationTime p := unitarityViolationTime_pos p
  have hP_pos : 0 < pageTime p := pageTime_pos p
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    have ht0 : 0 ≤ t := (lt_trans hU_pos ht).le
    rw [hPert t ht0]
    refine ⟨?_, jtPageEntropy_unitarity_bound p ht0⟩
    rw [← hawkingSaddleEntropy_at_unitarityViolationTime p]
    exact hawkingSaddleEntropy_strictMono p ht
  · intro B
    let t := max (unitarityViolationTime p + 1) ((B - p.S_rad0 + 1) / p.alpha_H)
    have ht_gt : unitarityViolationTime p < t :=
      lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have ht0 : 0 ≤ t := (lt_trans hU_pos ht_gt).le
    have ht_ge : (B - p.S_rad0 + 1) / p.alpha_H ≤ t := le_max_right _ _
    have hmul : B - p.S_rad0 + 1 ≤ p.alpha_H * t := by
      have hdiv : ((B - p.S_rad0 + 1) / p.alpha_H) * p.alpha_H ≤ t * p.alpha_H :=
        mul_le_mul_of_nonneg_right ht_ge p.halpha_H.le
      rw [div_mul_cancel₀ _ p.halpha_H.ne', mul_comm t p.alpha_H] at hdiv
      linarith
    refine ⟨t, ht_gt, ?_⟩
    rw [hPert t ht0]
    unfold hawkingSaddleEntropy
    linarith
  · intro t ht
    have ht0 : 0 ≤ t := (lt_trans hP_pos ht).le
    rw [hPert t ht0, jtPageEntropy_eq_island_of_ge_pageTime p ht.le]
    have hPage := jtPageEntropy_eq_island_of_ge_pageTime p ht.le
    exact ⟨hPage ▸ jtEffectiveEntropy_le_jtPageEntropy p t, island_lt_hawking_of_gt_pageTime p ht⟩

theorem perturbative_omits_wormhole_dominance (p : JTGravityParams) {t : ℝ}
    (ht : pageTime p < t) :
    hawkingPurityTerm p t < replicaWormholeTerm p t ∧
    jtPageEntropy p t = islandSaddleEntropy p t :=
  ⟨replicaWormhole_dominates_post_page p ht, jtPageEntropy_eq_island_of_ge_pageTime p ht.le⟩

/-- Concrete inhabited canonical 1+1D JT witness (`S₀ = 2`, `G = 1/4`, `phi_h = 4`,
`s_qes = 0`, `S_rad0 = 0`, `alpha_H = 1`, `alpha_I = 1`, giving `S_BH_total = 6`,
`t_Page = 3`, `t_unitarity = 6`). -/
def canonicalJTParams : JTGravityParams where
  S₀ := 2
  hS₀ := by norm_num
  G := 1 / 4
  hG := by norm_num
  phi_h := 4
  hphi_h := by norm_num
  s_qes := 0
  hs_qes := le_rfl
  S_rad0 := 0
  hS_rad0_nonneg := le_rfl
  alpha_H := 1
  halpha_H := one_pos
  alpha_I := 1
  halpha_I := zero_le_one
  hInitBelowBH := by norm_num

def canonicalJTRenormConfig : JTRenormConfig where
  params := canonicalJTParams
  clockTerm := 0
  t₁ := 2
  t₂ := 8
  ht₁ := by norm_num

theorem canonicalJTParams_values :
    jtTotalBHBound canonicalJTParams = 6 ∧
    pageTime canonicalJTParams = 3 ∧
    unitarityViolationTime canonicalJTParams = 6 := by
  have hcond : canonicalJTParams.alpha_I *
      (canonicalJTParams.S₀ + canonicalJTParams.s_qes - canonicalJTParams.S_rad0) ≤
      canonicalJTParams.phi_h * canonicalJTParams.alpha_H := by
    unfold canonicalJTParams
    norm_num
  have hbound : jtTotalBHBound canonicalJTParams = 6 := by
    unfold jtTotalBHBound canonicalJTParams
    norm_num
  have hpage : pageTime canonicalJTParams = 3 := by
    unfold pageTime
    rw [if_pos hcond, hbound]
    unfold canonicalJTParams
    norm_num
  have hunit : unitarityViolationTime canonicalJTParams = 6 := by
    unfold unitarityViolationTime
    rw [hbound]
    unfold canonicalJTParams
    norm_num
  exact ⟨hbound, hpage, hunit⟩

theorem canonicalJTParams_post_page_separation :
    jtPageEntropy canonicalJTParams 8 = 2 ∧
    jtTotalBHBound canonicalJTParams < hawkingSaddleEntropy canonicalJTParams 8 := by
  have hPage : pageTime canonicalJTParams = 3 := canonicalJTParams_values.2.1
  have hBound : jtTotalBHBound canonicalJTParams = 6 := canonicalJTParams_values.1
  have hge : pageTime canonicalJTParams ≤ 8 := by linarith [hPage]
  rw [jtPageEntropy_eq_island_of_ge_pageTime canonicalJTParams hge, islandSaddleEntropy_eq, hBound]
  unfold evapDilaton hawkingSaddleEntropy canonicalJTParams
  dsimp only
  rw [max_eq_left (by norm_num)]
  norm_num

theorem jt_cShift_not_entailed (c₀ : ℝ) :
    ¬ ∀ cfg cShift, JTRenormTransitionLaw cfg cShift → cShift = c₀ := by
  exact ParamIndep.cannot_entail
    (law := JTRenormTransitionLaw) (Target := fun c : ℝ => c = c₀)
    (d := canonicalJTRenormConfig) (v := c₀) (v₀ := c₀ + 1)
    jtRenormTransitionLaw_paramIndep
    (jtRenormTransitionLaw_holds canonicalJTRenormConfig c₀)
    (by intro h; linarith)

set_option genSizeOfSpec false in
/-- Open 4D curved-spacetime quantum-gravity coordinate kept explicit to mark what 2D JT
dynamics does NOT certify. -/
structure FourDCurvedSpacetimeSpec where
  uvMetricComplete : Bool
  nonPerturbative4D : Bool
  backreactionScale : ℝ

/-- Target predicate asserting full 4D non-perturbative curved-spacetime QG certification
(explicitly **NOT proved** by 1+1D JT gravity). -/
def FourDQGCertified (spec : FourDCurvedSpacetimeSpec) : Prop :=
  spec.uvMetricComplete = true ∧ spec.nonPerturbative4D = true

/-- Descriptive 2D JT Page-curve law paired with an unresolved 4D QG specification coordinate:
depends strictly on `p : JTGravityParams`, independent of `spec : FourDCurvedSpacetimeSpec`. -/
def JTDescriptiveWith4DSpec (p : JTGravityParams) (_ : FourDCurvedSpacetimeSpec) : Prop :=
  JTPageCurveLaw p

theorem jt_descriptive_paramIndep_4d :
    ParamIndep JTDescriptiveWith4DSpec :=
  fun _ _ _ h => h

/-- **Explicit Honesty Boundary (`jt_2d_cannot_entail_4d_curved_qg`):**
Descriptive 1+1D JT gravity and its Page-curve phase transition **cannot entail** full 4D
non-perturbative curved-spacetime quantum gravity (`FourDQGCertified`), which remains
**NOT proved**. -/
theorem jt_2d_cannot_entail_4d_curved_qg (spec : FourDCurvedSpacetimeSpec) :
    ¬ ∀ p s, JTDescriptiveWith4DSpec p s → FourDQGCertified s := by
  exact ParamIndep.cannot_entail
    (law := JTDescriptiveWith4DSpec) (Target := FourDQGCertified)
    (d := canonicalJTParams) (v := spec)
    (v₀ := { uvMetricComplete := false, nonPerturbative4D := false, backreactionScale := 0 })
    jt_descriptive_paramIndep_4d
    (jtPageCurveLaw_holds canonicalJTParams)
    (by intro ⟨h, _⟩; exact Bool.noConfusion h)

/-- Inhabited `OperationalSpace.MetaethicalFirewallWitness` over `JTGravityParams`. -/
def jtEvaluativeWitness {Pos F : Type} (p : Pos) (f : F) :
    OperationalSpace.MetaethicalFirewallWitness Pos F JTGravityParams where
  Law := JTPageCurveLaw
  d := canonicalJTParams
  holds := jtPageCurveLaw_holds canonicalJTParams
  p := p
  f := f
  adverseEval := fun _ t _ => t ≠ 0
  notUnrestricted := fun hall => hall (p, 0, f) rfl

/-- **Is–Ought Boundary (`jt_2d_never_entails_unrestricted`):**
Via `OperationalSpace.metaethical_firewall_universal`, descriptive 2D JT gravity laws
never entail `Becoming.Unrestricted`. -/
theorem jt_2d_never_entails_unrestricted {Pos F : Type} (p : Pos) (f : F) :
    let w := jtEvaluativeWitness p f
    ¬ (∀ d' (sig : Pos → Nat → F → Prop), w.Law d' → Becoming.Unrestricted sig) ∧
    ¬ Becoming.Unrestricted w.adverseEval :=
  OperationalSpace.metaethical_firewall_universal (jtEvaluativeWitness p f)

end

end CFP9AnalyticFrontiers
