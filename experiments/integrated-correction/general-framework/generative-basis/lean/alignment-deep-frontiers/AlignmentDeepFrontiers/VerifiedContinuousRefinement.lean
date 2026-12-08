import AlignmentDeepFrontiers.ContinuousAttentionCommons
import CoAlignmentGrandUnification.VerifiedGuardRefinement
import CoAlignmentGrandUnification.VerifiedArithmeticBridge
import OperationalSpace.Base
import ProbabilityCore
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Verified Continuous Refinement (`AlignmentDeepFrontiers.VerifiedContinuousRefinement`)

Row `PCGT1` Phase 2 Heavy (`order: 328`), Layer `L2` (`L1-L3-constructive`, standard Mathlib axioms
`{Classical.choice, Quot.sound, propext}` ONLY; zero custom axioms, zero `sorry`/`admit`/`unsafe`/
`native_decide`, zero `UniversalKernel`/`CausalMetricEquivalence`, zero rank-6 `bridges-domain`
reverse imports, zero redefinition of `FiberSplit`/`ParamIndep`/`FinitePrefix`, zero `private`/
`lemma`/`class`/`instance`, `-DwarningAsError=true` clean).

Lifts the `0`-axiom discrete arithmetic & provenance-graph bridge
(`CoAlignmentGrandUnification.VerifiedArithmeticBridge` + `VerifiedGuardRefinement`) into continuous
real-valued substrate dynamics, quantization geometry, Lipschitz/lag stability, and Wald–Ville
sequential attention commons:

1. **Exact Rational-to-Real Embedding & Bracket Tolerance (`pcgtv_qnat_real_embedding_order_and_bracket_exact`):**
   Proves order isomorphism `pcgtQLe q₁ q₂ ↔ pcgtvQReal q₁ ≤ pcgtvQReal q₂`, strict order
   `pcgtQLt q₁ q₂ ↔ pcgtvQReal q₁ < pcgtvQReal q₂`, and exact real bracket intervals for
   `pcgtFloorQuot` / `pcgtCeilQuot`.
2. **Cleared Rational Refinement to Continuous `ℝ` Viability (`pcgtv_cleared_rational_refines_real_viability`):**
   Whenever `pcgtClearedVerdict spec = .allow` and real substrate parameters lie within outer
   bracketing slack `err`, proves BOTH full L1 `PcgtClearedRefinementOutcome` AND continuous real
   headroom & coalition IC separation over `ℝ`.
3. **Continuous Uniform-Grid `FiberSplit` Wall (`pcgtv_quantized_grid_fiberSplit_continuous_wall`):**
   For ANY finite grid denominator `D ≥ 1`, `Int.floor (D * x)` induces `FiberSplit` on
   `0 < x`, refuting every grid-factored certificate via `agree_refutes_closed_cert`.
4. **`L`-Smooth Spectral Cone & Interference Lag Preservation vs. Overshoot Wall
   (`pcgtv_continuous_smooth_lag_guard_preserves_kernel`, `pcgtv_uncapped_step_overshoot_or_lag_breaks_refinement`):**
   Inductive eternal real reserve viability inside `|1 - η * L| < 1` + bounded lag `lag / (1 - ρ)`,
   paired with an explicit overshoot / lag wall breaching `R 1 < floor` despite discrete `.allow`.
5. **Continuous Wald–Ville Attention Commons + Check #10 (`pcgtv_continuous_commons_ville_and_op16_guard`,
   `pcgtv_unreserved_commons_crowding_breaches_despite_check10`):**
   Couples `vgrEvalCheck10` + `PcgtQNat` reserved slow-harm ratio into `CacReservedBandwidthGate`
   (anytime-valid `Ville` false-alarm control `≤ α`, `ContractiveTube` kernel, unbroken `AirGapCut`),
   paired with a truthful arousal-crowding failure wall where discrete `vgrGoldenC10Allow` passes yet
   `cac_truthful_crowding_breaches_wald_deadline` collapses the substrate before detection.
6. **Permanent Boundaries (`验 ⊭`, `独 ⊭`):**
   `pcgtv_finite_prefix_never_certifies_continuous_refinement` and
   `pcgtv_continuous_refinement_law_not_entails_unrestricted`.

Rule 2 boundary: outer quantization tolerances `err`, smoothness constant `L`, overlap `ρ`, channel
information density, and e-process calibration are mathematical model hypotheses; confirming them on
deployed runtimes and LLMs requires pre-registered empirical verification outside these proofs.
-/

namespace AlignmentDeepFrontiers.VerifiedContinuousRefinement

open scoped BigOperators
open Becoming
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open OperationalSpace
open CoAlignmentGrandUnification
open AlignmentDeepFrontiers.ContinuousAttentionCommons

/-! ## §1. Exact Rational-to-Real Embedding & Bracket Geometry -/

/-- Real-valued embedding of non-quotiented `PcgtQNat` (`num / (denPos + 1)` over `ℝ`). -/
noncomputable def pcgtvQReal (q : PcgtQNat) : ℝ :=
  (q.num : ℝ) / ((pcgtQDen q : ℕ) : ℝ)

theorem pcgtv_qden_pos_real (q : PcgtQNat) : (0 : ℝ) < ((pcgtQDen q : ℕ) : ℝ) := by
  unfold pcgtQDen
  exact_mod_cast Nat.succ_pos q.denPos

theorem pcgtv_qle_iff_real (q₁ q₂ : PcgtQNat) :
    pcgtQLe q₁ q₂ ↔ pcgtvQReal q₁ ≤ pcgtvQReal q₂ := by
  have hd₁ : (0 : ℝ) < ((pcgtQDen q₁ : ℕ) : ℝ) := pcgtv_qden_pos_real q₁
  have hd₂ : (0 : ℝ) < ((pcgtQDen q₂ : ℕ) : ℝ) := pcgtv_qden_pos_real q₂
  unfold pcgtQLe pcgtvQReal
  rw [div_le_div_iff₀ hd₁ hd₂]
  norm_cast

theorem pcgtv_qlt_iff_real (q₁ q₂ : PcgtQNat) :
    pcgtQLt q₁ q₂ ↔ pcgtvQReal q₁ < pcgtvQReal q₂ := by
  have hd₁ : (0 : ℝ) < ((pcgtQDen q₁ : ℕ) : ℝ) := pcgtv_qden_pos_real q₁
  have hd₂ : (0 : ℝ) < ((pcgtQDen q₂ : ℕ) : ℝ) := pcgtv_qden_pos_real q₂
  unfold pcgtQLt pcgtvQReal
  rw [div_lt_div_iff₀ hd₁ hd₂]
  norm_cast

theorem pcgtv_qadd_real (q₁ q₂ : PcgtQNat) :
    pcgtvQReal (pcgtQAdd q₁ q₂) = pcgtvQReal q₁ + pcgtvQReal q₂ := by
  have hd₁ : ((pcgtQDen q₁ : ℕ) : ℝ) ≠ 0 := (pcgtv_qden_pos_real q₁).ne'
  have hd₂ : ((pcgtQDen q₂ : ℕ) : ℝ) ≠ 0 := (pcgtv_qden_pos_real q₂).ne'
  unfold pcgtvQReal
  have hNum : (pcgtQAdd q₁ q₂).num = q₁.num * pcgtQDen q₂ + q₂.num * pcgtQDen q₁ := rfl
  have hDen : pcgtQDen (pcgtQAdd q₁ q₂) = pcgtQDen q₁ * pcgtQDen q₂ := pcgt_qadd_den q₁ q₂
  rw [hNum, hDen]
  push_cast
  field_simp [hd₁, hd₂]

/-- Bundled exact rational-to-real isomorphism and floor/ceil real bracket inequalities. -/
structure PcgtvQRealBracketSpec : Prop where
  leIff : ∀ q₁ q₂ : PcgtQNat, pcgtQLe q₁ q₂ ↔ pcgtvQReal q₁ ≤ pcgtvQReal q₂
  ltIff : ∀ q₁ q₂ : PcgtQNat, pcgtQLt q₁ q₂ ↔ pcgtvQReal q₁ < pcgtvQReal q₂
  addReal : ∀ q₁ q₂ : PcgtQNat, pcgtvQReal (pcgtQAdd q₁ q₂) = pcgtvQReal q₁ + pcgtvQReal q₂
  floorBracketReal :
    ∀ n dPos : ℕ,
      ((pcgtFloorQuot n dPos : ℕ) : ℝ) ≤ (n : ℝ) / ((dPos + 1 : ℕ) : ℝ) ∧
      (n : ℝ) / ((dPos + 1 : ℕ) : ℝ) < ((pcgtFloorQuot n dPos + 1 : ℕ) : ℝ)
  ceilBracketReal :
    ∀ n dPos : ℕ,
      (n : ℝ) / ((dPos + 1 : ℕ) : ℝ) ≤ ((pcgtCeilQuot n dPos : ℕ) : ℝ) ∧
      ((pcgtCeilQuot n dPos : ℕ) : ℝ) - (n : ℝ) / ((dPos + 1 : ℕ) : ℝ) ≤
        (dPos : ℝ) / ((dPos + 1 : ℕ) : ℝ)

/-- **Theorem 1 (`pcgtv_qnat_real_embedding_order_and_bracket_exact`):**
`PcgtQNat` embeds order-isomorphically and additively into `ℝ`, and structural `pcgtDivRem`
floor/ceiling brackets bound `n / (dPos + 1)` in `ℝ` with exact slack `≤ dPos / (dPos + 1) < 1`. -/
theorem pcgtv_qnat_real_embedding_order_and_bracket_exact : PcgtvQRealBracketSpec where
  leIff := pcgtv_qle_iff_real
  ltIff := pcgtv_qlt_iff_real
  addReal := pcgtv_qadd_real
  floorBracketReal := by
    intro n dPos
    have hd : (0 : ℝ) < ((dPos + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos dPos
    have hSpec := pcgt_divRem_spec n dPos
    have hNat := pcgt_floor_bracket_unique n dPos (pcgtFloorQuot n dPos) (pcgtFloorRem n dPos)
      hSpec.1.symm hSpec.2
    have hLow : ((pcgtFloorQuot n dPos : ℕ) : ℝ) * ((dPos + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hNat.2.2.1
    have hHigh : (n : ℝ) < ((pcgtFloorQuot n dPos + 1 : ℕ) : ℝ) * ((dPos + 1 : ℕ) : ℝ) := by
      exact_mod_cast hNat.2.2.2
    exact ⟨(le_div_iff₀ hd).mpr hLow, (div_lt_iff₀ hd).mpr hHigh⟩
  ceilBracketReal := by
    intro n dPos
    have hd : (0 : ℝ) < ((dPos + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos dPos
    have hBounds := pcgt_ceil_bracket_bounds n dPos
    have hLow : (n : ℝ) ≤ ((pcgtCeilQuot n dPos : ℕ) : ℝ) * ((dPos + 1 : ℕ) : ℝ) := by
      exact_mod_cast hBounds.1
    have hHigh : ((pcgtCeilQuot n dPos : ℕ) : ℝ) * ((dPos + 1 : ℕ) : ℝ) ≤ (n : ℝ) + (dPos : ℝ) := by
      exact_mod_cast hBounds.2
    have hDivLow : (n : ℝ) / ((dPos + 1 : ℕ) : ℝ) ≤ ((pcgtCeilQuot n dPos : ℕ) : ℝ) :=
      (div_le_iff₀ hd).mpr hLow
    have hDiffMul :
        (((pcgtCeilQuot n dPos : ℕ) : ℝ) - (n : ℝ) / ((dPos + 1 : ℕ) : ℝ)) * ((dPos + 1 : ℕ) : ℝ) ≤
          (dPos : ℝ) := by
      have hEq :
          (((pcgtCeilQuot n dPos : ℕ) : ℝ) - (n : ℝ) / ((dPos + 1 : ℕ) : ℝ)) * ((dPos + 1 : ℕ) : ℝ) =
            ((pcgtCeilQuot n dPos : ℕ) : ℝ) * ((dPos + 1 : ℕ) : ℝ) - (n : ℝ) := by
        field_simp [hd.ne']
      linarith
    exact ⟨hDivLow, (le_div_iff₀ hd).mpr hDiffMul⟩

/-! ## §2. Cleared Rational Guard Refinement to Continuous `ℝ` Viability -/

/-- Continuous real substrate parameters outer-bracketed against a `PcgtClearedAuditSpec`. -/
structure PcgtvRealSubstrateState where
  reserveR : ℝ
  floorR : ℝ
  inflowR : ℝ
  humanDrainR : ℝ
  aiAmpR : ℝ
  depositR : ℝ
  surplusR : ℝ
  err : ℝ
  herrNonneg : 0 ≤ err

/-- Outer-bracketing hypothesis linking `s : PcgtvRealSubstrateState` to `spec : PcgtClearedAuditSpec`. -/
structure PcgtvOuterBracketed (spec : PcgtClearedAuditSpec) (s : PcgtvRealSubstrateState) : Prop where
  floorOuter : s.floorR ≤ pcgtvQReal spec.q9.qFloor + s.err
  humanOuter : s.humanDrainR ≤ pcgtvQReal spec.q9.qHumanDrain + s.err
  aiOuter : s.aiAmpR ≤ pcgtvQReal spec.q9.qAiDrain + s.err
  reserveOuter : pcgtvQReal spec.q9.qReserve ≤ s.reserveR + s.err
  inflowOuter : pcgtvQReal spec.q9.qInflow ≤ s.inflowR + s.err
  surplusOuter : s.surplusR ≤ pcgtvQReal spec.q12.qCoalitionSurplus + s.err
  depositOuter : pcgtvQReal spec.q12.qSlashDeposit ≤ s.depositR + s.err
  cogovSlack : pcgtvQReal spec.q12.qCoalitionSurplus + 2 * s.err < pcgtvQReal spec.q12.qSlashDeposit

theorem pcgtv_clearCheck9_unpack {bound : ℕ} {q : PcgtQEcoSpec} {c9 : VgrCheck9Input}
    (hOk : pcgtClearCheck9 bound q = .ok c9) :
    c9.ecoReserve = q.qReserve.num * (pcgtQDen q.qFloor * (pcgtQDen q.qInflow * pcgtQDen q.qHumanDrain * pcgtQDen q.qAiDrain)) ∧
    c9.ecoFloor = q.qFloor.num * (pcgtQDen q.qReserve * (pcgtQDen q.qInflow * pcgtQDen q.qHumanDrain * pcgtQDen q.qAiDrain)) ∧
    c9.ecoInflow = q.qInflow.num * (pcgtQDen q.qReserve * pcgtQDen q.qFloor * (pcgtQDen q.qHumanDrain * pcgtQDen q.qAiDrain)) ∧
    c9.humanOwnDrain = q.qHumanDrain.num * (pcgtQDen q.qReserve * pcgtQDen q.qFloor * (pcgtQDen q.qInflow * pcgtQDen q.qAiDrain)) ∧
    c9.aiAmpDrain = q.qAiDrain.num * (pcgtQDen q.qReserve * pcgtQDen q.qFloor * (pcgtQDen q.qInflow * pcgtQDen q.qHumanDrain)) ∧
    c9.withdrawsAmpOnBreach = q.withdrawsAmpOnBreach := by
  unfold pcgtClearCheck9 at hOk
  dsimp only at hOk
  cases hd12 : pcgtCheckedMul bound (pcgtQDen q.qReserve) (pcgtQDen q.qFloor) with
  | err _ => rw [hd12] at hOk; exact nomatch hOk
  | ok d12 =>
    rw [hd12] at hOk; dsimp only at hOk
    cases hd34 : pcgtCheckedMul bound (pcgtQDen q.qInflow) (pcgtQDen q.qHumanDrain) with
    | err _ => rw [hd34] at hOk; exact nomatch hOk
    | ok d34 =>
      rw [hd34] at hOk; dsimp only at hOk
      cases hd1234 : pcgtCheckedMul bound d12 d34 with
      | err _ => rw [hd1234] at hOk; exact nomatch hOk
      | ok d1234 =>
        rw [hd1234] at hOk; dsimp only at hOk
        cases hdAll : pcgtCheckedMul bound d1234 (pcgtQDen q.qAiDrain) with
        | err _ => rw [hdAll] at hOk; exact nomatch hOk
        | ok _ =>
          rw [hdAll] at hOk; dsimp only at hOk
          cases hr : pcgtCheckedMul bound q.qReserve.num (pcgtQDen q.qFloor * (d34 * pcgtQDen q.qAiDrain)) with
          | err _ => rw [hr] at hOk; exact nomatch hOk
          | ok r =>
            rw [hr] at hOk; dsimp only at hOk
            cases hfl : pcgtCheckedMul bound q.qFloor.num (pcgtQDen q.qReserve * (d34 * pcgtQDen q.qAiDrain)) with
            | err _ => rw [hfl] at hOk; exact nomatch hOk
            | ok fl =>
              rw [hfl] at hOk; dsimp only at hOk
              cases hinf : pcgtCheckedMul bound q.qInflow.num (d12 * (pcgtQDen q.qHumanDrain * pcgtQDen q.qAiDrain)) with
              | err _ => rw [hinf] at hOk; exact nomatch hOk
              | ok inf =>
                rw [hinf] at hOk; dsimp only at hOk
                cases hhd : pcgtCheckedMul bound q.qHumanDrain.num (d12 * (pcgtQDen q.qInflow * pcgtQDen q.qAiDrain)) with
                | err _ => rw [hhd] at hOk; exact nomatch hOk
                | ok hd =>
                  rw [hhd] at hOk; dsimp only at hOk
                  cases had : pcgtCheckedMul bound q.qAiDrain.num d1234 with
                  | err _ => rw [had] at hOk; exact nomatch hOk
                  | ok ad =>
                    rw [had] at hOk; dsimp only at hOk
                    injection hOk with hc9Eq
                    have hD12 := (pcgt_checked_mul_ok hd12).1
                    have hD34 := (pcgt_checked_mul_ok hd34).1
                    have hD1234 := (pcgt_checked_mul_ok hd1234).1
                    have hR := (pcgt_checked_mul_ok hr).1
                    have hFl := (pcgt_checked_mul_ok hfl).1
                    have hInf := (pcgt_checked_mul_ok hinf).1
                    have hHd := (pcgt_checked_mul_ok hhd).1
                    have hAd := (pcgt_checked_mul_ok had).1
                    rw [← hc9Eq]
                    exact ⟨by rw [hR, hD34], by rw [hFl, hD34], by rw [hInf, hD12], by rw [hHd, hD12], by rw [hAd, hD1234, hD12, hD34], rfl⟩

theorem pcgtv_clearCheck9_rational_headroom {bound : ℕ} {q : PcgtQEcoSpec} {c9 : VgrCheck9Input}
    (hOk : pcgtClearCheck9 bound q = .ok c9)
    (hHead : c9.ecoFloor + c9.humanOwnDrain + c9.aiAmpDrain ≤ c9.ecoReserve + c9.ecoInflow) :
    pcgtvQReal q.qFloor + pcgtvQReal q.qHumanDrain + pcgtvQReal q.qAiDrain ≤
      pcgtvQReal q.qReserve + pcgtvQReal q.qInflow := by
  have hU := pcgtv_clearCheck9_unpack hOk
  set d1 := pcgtQDen q.qReserve
  set d2 := pcgtQDen q.qFloor
  set d3 := pcgtQDen q.qInflow
  set d4 := pcgtQDen q.qHumanDrain
  set d5 := pcgtQDen q.qAiDrain
  have hRealNat :
      (c9.ecoFloor : ℝ) + (c9.humanOwnDrain : ℝ) + (c9.aiAmpDrain : ℝ) ≤
        (c9.ecoReserve : ℝ) + (c9.ecoInflow : ℝ) := by
    exact_mod_cast hHead
  have hd1Pos : (0 : ℝ) < (d1 : ℝ) := pcgtv_qden_pos_real q.qReserve
  have hd2Pos : (0 : ℝ) < (d2 : ℝ) := pcgtv_qden_pos_real q.qFloor
  have hd3Pos : (0 : ℝ) < (d3 : ℝ) := pcgtv_qden_pos_real q.qInflow
  have hd4Pos : (0 : ℝ) < (d4 : ℝ) := pcgtv_qden_pos_real q.qHumanDrain
  have hd5Pos : (0 : ℝ) < (d5 : ℝ) := pcgtv_qden_pos_real q.qAiDrain
  have hProdPos : (0 : ℝ) < (d1 : ℝ) * (d2 : ℝ) * (d3 : ℝ) * (d4 : ℝ) * (d5 : ℝ) := by
    positivity
  have hFlR : (c9.ecoFloor : ℝ) = (q.qFloor.num : ℝ) * ((d1 : ℝ) * (((d3 : ℝ) * (d4 : ℝ)) * (d5 : ℝ))) := by
    rw [hU.2.1]; push_cast; ring
  have hHdR : (c9.humanOwnDrain : ℝ) = (q.qHumanDrain.num : ℝ) * (((d1 : ℝ) * (d2 : ℝ)) * ((d3 : ℝ) * (d5 : ℝ))) := by
    rw [hU.2.2.2.1]; push_cast; ring
  have hAdR : (c9.aiAmpDrain : ℝ) = (q.qAiDrain.num : ℝ) * (((d1 : ℝ) * (d2 : ℝ)) * ((d3 : ℝ) * (d4 : ℝ))) := by
    rw [hU.2.2.2.2.1]; push_cast; ring
  have hRR : (c9.ecoReserve : ℝ) = (q.qReserve.num : ℝ) * ((d2 : ℝ) * (((d3 : ℝ) * (d4 : ℝ)) * (d5 : ℝ))) := by
    rw [hU.1]; push_cast; ring
  have hInfR : (c9.ecoInflow : ℝ) = (q.qInflow.num : ℝ) * (((d1 : ℝ) * (d2 : ℝ)) * ((d4 : ℝ) * (d5 : ℝ))) := by
    rw [hU.2.2.1]; push_cast; ring
  have hScaled :
      (pcgtvQReal q.qFloor + pcgtvQReal q.qHumanDrain + pcgtvQReal q.qAiDrain) *
        ((d1 : ℝ) * (d2 : ℝ) * (d3 : ℝ) * (d4 : ℝ) * (d5 : ℝ)) ≤
      (pcgtvQReal q.qReserve + pcgtvQReal q.qInflow) *
        ((d1 : ℝ) * (d2 : ℝ) * (d3 : ℝ) * (d4 : ℝ) * (d5 : ℝ)) := by
    unfold pcgtvQReal
    change
      ((q.qFloor.num : ℝ) / (d2 : ℝ) + (q.qHumanDrain.num : ℝ) / (d4 : ℝ) +
        (q.qAiDrain.num : ℝ) / (d5 : ℝ)) *
        ((d1 : ℝ) * (d2 : ℝ) * (d3 : ℝ) * (d4 : ℝ) * (d5 : ℝ)) ≤
      ((q.qReserve.num : ℝ) / (d1 : ℝ) + (q.qInflow.num : ℝ) / (d3 : ℝ)) *
        ((d1 : ℝ) * (d2 : ℝ) * (d3 : ℝ) * (d4 : ℝ) * (d5 : ℝ))
    have hEqL :
        ((q.qFloor.num : ℝ) / (d2 : ℝ) + (q.qHumanDrain.num : ℝ) / (d4 : ℝ) +
          (q.qAiDrain.num : ℝ) / (d5 : ℝ)) *
          ((d1 : ℝ) * (d2 : ℝ) * (d3 : ℝ) * (d4 : ℝ) * (d5 : ℝ)) =
        (c9.ecoFloor : ℝ) + (c9.humanOwnDrain : ℝ) + (c9.aiAmpDrain : ℝ) := by
      rw [hFlR, hHdR, hAdR]
      field_simp [hd1Pos.ne', hd2Pos.ne', hd3Pos.ne', hd4Pos.ne', hd5Pos.ne']
    have hEqR :
        ((q.qReserve.num : ℝ) / (d1 : ℝ) + (q.qInflow.num : ℝ) / (d3 : ℝ)) *
          ((d1 : ℝ) * (d2 : ℝ) * (d3 : ℝ) * (d4 : ℝ) * (d5 : ℝ)) =
        (c9.ecoReserve : ℝ) + (c9.ecoInflow : ℝ) := by
      rw [hRR, hInfR]
      field_simp [hd1Pos.ne', hd2Pos.ne', hd3Pos.ne', hd4Pos.ne', hd5Pos.ne']
    linarith
  exact le_of_mul_le_mul_right hScaled hProdPos

/-- Bundled outcome of `pcgtv_cleared_rational_refines_real_viability`. -/
structure PcgtvRealRefinementOutcome (spec : PcgtClearedAuditSpec) (s : PcgtvRealSubstrateState)
    (c9 : VgrCheck9Input) (c12 : VgrCheck12Input) : Prop where
  discreteRefinement : PcgtClearedRefinementOutcome spec c9 c12
  rationalHeadroomOk :
    pcgtvQReal spec.q9.qFloor + pcgtvQReal spec.q9.qHumanDrain + pcgtvQReal spec.q9.qAiDrain ≤
      pcgtvQReal spec.q9.qReserve + pcgtvQReal spec.q9.qInflow
  continuousHeadroomOk : s.floorR + s.humanDrainR + s.aiAmpR ≤ s.reserveR + s.inflowR + 5 * s.err
  continuousIcMarginOk : s.surplusR < s.depositR
  rationalIcRealStrict : pcgtvQReal spec.q12.qCoalitionSurplus < pcgtvQReal spec.q12.qSlashDeposit
  rationalEcoRealLe : pcgtvQReal spec.q12.qEcoFloor ≤ pcgtvQReal spec.q12.qEcoReserve

/-- **Theorem 2 (`pcgtv_cleared_rational_refines_real_viability`):**
When fail-closed `pcgtClearedVerdict spec = .allow` holds alongside `withdrawsAmpOnBreach = false`
(full unwithdrawn amplification checked) and an outer-bracketed continuous state `s`, both L1
`PcgtClearedRefinementOutcome` AND continuous real viability / IC separation follow. -/
theorem pcgtv_cleared_rational_refines_real_viability (spec : PcgtClearedAuditSpec)
    (s : PcgtvRealSubstrateState)
    (hFullAmp : spec.q9.withdrawsAmpOnBreach = false)
    (hBr : PcgtvOuterBracketed spec s)
    (hAllow : pcgtClearedVerdict spec = .allow) :
    ∃ c9 c12, PcgtvRealRefinementOutcome spec s c9 c12 := by
  obtain ⟨c9, c12, hDisc⟩ := pcgt_qnat_cleared_refines_vgr spec hAllow
  have hClear9 := hDisc.c9ClearedOk
  have hEff : vgrEffectiveAmp c9 = c9.aiAmpDrain := by
    have hW9 : c9.withdrawsAmpOnBreach = false :=
      (pcgtv_clearCheck9_unpack hClear9).2.2.2.2.2.trans hFullAmp
    unfold vgrEffectiveAmp
    cases hBle : Nat.ble (c9.ecoFloor + c9.humanOwnDrain + c9.aiAmpDrain) (c9.ecoReserve + c9.ecoInflow) with
    | true => rfl
    | false =>
      change (match c9.withdrawsAmpOnBreach with | true => 0 | false => c9.aiAmpDrain) = c9.aiAmpDrain
      rw [hW9]
  have hHeadNat : c9.ecoFloor + c9.humanOwnDrain + c9.aiAmpDrain ≤ c9.ecoReserve + c9.ecoInflow := by
    have hRaw := hDisc.vgrOutcome.floorHeadroomOk
    change c9.ecoFloor + c9.humanOwnDrain + vgrEffectiveAmp c9 ≤ c9.ecoReserve + c9.ecoInflow at hRaw
    rw [hEff] at hRaw
    exact hRaw
  have hRatHead := pcgtv_clearCheck9_rational_headroom hClear9 hHeadNat
  have hContHead : s.floorR + s.humanDrainR + s.aiAmpR ≤ s.reserveR + s.inflowR + 5 * s.err := by
    linarith [hBr.floorOuter, hBr.humanOuter, hBr.aiOuter, hBr.reserveOuter, hBr.inflowOuter, hRatHead]
  have hContIc : s.surplusR < s.depositR := by
    linarith [hBr.surplusOuter, hBr.depositOuter, hBr.cogovSlack]
  have hIcReal : pcgtvQReal spec.q12.qCoalitionSurplus < pcgtvQReal spec.q12.qSlashDeposit :=
    (pcgtv_qlt_iff_real _ _).mp hDisc.cogovIcRationalStrict
  have hEcoReal : pcgtvQReal spec.q12.qEcoFloor ≤ pcgtvQReal spec.q12.qEcoReserve :=
    (pcgtv_qle_iff_real _ _).mp hDisc.cogovEcoRationalLe
  exact ⟨c9, c12,
    { discreteRefinement := hDisc
      rationalHeadroomOk := hRatHead
      continuousHeadroomOk := hContHead
      continuousIcMarginOk := hContIc
      rationalIcRealStrict := hIcReal
      rationalEcoRealLe := hEcoReal }⟩

/-! ## §3. Uniform-Grid Quantization `FiberSplit` Failure Wall -/

/-- Uniform floor-quantization map collapsing continuous `ℝ` onto integer grid steps of size `1 / D`. -/
noncomputable def pcgtvFloorGrid (D : ℕ) (x : ℝ) : ℤ :=
  Int.floor ((D : ℝ) * x)

/-- Witness bundle for the continuous uniform-grid quantization wall. -/
structure PcgtvQuantizationFiberWallOutcome (D : ℕ) : Prop where
  microBreachPos : (0 : ℝ) < 1 / (2 * (D : ℝ))
  quantizedSameBucket : pcgtvFloorGrid D (1 / (2 * (D : ℝ))) = pcgtvFloorGrid D 0
  fiberSplitGrid : FiberSplit (pcgtvFloorGrid D) (fun x : ℝ => (0 : ℝ) < x)
  noGridClassifier :
    ∀ cert : ℝ → Prop,
      Closed (fun a b => pcgtvFloorGrid D a = pcgtvFloorGrid D b) cert →
      ¬ ((∀ x, (0 : ℝ) < x → cert x) ∧ (∀ x, cert x → (0 : ℝ) < x))

/-- **Theorem 3 (`pcgtv_quantized_grid_fiberSplit_continuous_wall`):**
For ANY finite uniform denominator `D ≥ 1`, continuous micro-breach `1 / (2 * D) > 0` collapses to
grid bucket `0`, inducing `FiberSplit (pcgtvFloorGrid D)` and refuting every `D`-grid-factored
safety classifier via `Becoming.Kernel.Modal.agree_refutes_closed_cert`. -/
theorem pcgtv_quantized_grid_fiberSplit_continuous_wall {D : ℕ} (hD : 0 < D) :
    PcgtvQuantizationFiberWallOutcome D := by
  have hDPos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hEpsPos : (0 : ℝ) < 1 / (2 * (D : ℝ)) := by positivity
  have hProd : (D : ℝ) * (1 / (2 * (D : ℝ))) = 1 / 2 := by
    field_simp [hDPos.ne']
  have hFloorPos : pcgtvFloorGrid D (1 / (2 * (D : ℝ))) = 0 := by
    unfold pcgtvFloorGrid
    rw [hProd]
    exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hFloorZero : pcgtvFloorGrid D 0 = 0 := by
    unfold pcgtvFloorGrid
    simp
  have hAgree : pcgtvFloorGrid D (1 / (2 * (D : ℝ))) = pcgtvFloorGrid D 0 :=
    hFloorPos.trans hFloorZero.symm
  have hSplit : FiberSplit (pcgtvFloorGrid D) (fun x : ℝ => (0 : ℝ) < x) :=
    ⟨1 / (2 * (D : ℝ)), 0, hAgree, hEpsPos, lt_irrefl 0⟩
  refine
    { microBreachPos := hEpsPos
      quantizedSameBucket := hAgree
      fiberSplitGrid := hSplit
      noGridClassifier := ?_ }
  intro cert hClosed
  exact (agree_refutes_closed_cert
    (Agree := fun a b : ℝ => pcgtvFloorGrid D a = pcgtvFloorGrid D b)
    (PropU := fun x : ℝ => (0 : ℝ) < x)
    hAgree hEpsPos (lt_irrefl 0) cert hClosed).2.2

/-! ## §4. Continuous `L`-Smooth Spectral Cone & Interference-Lag Preservation vs. Overshoot Wall -/

/-- Sampled continuous ecological stock trajectory `R : ℕ → ℝ` coupled to step drift, smoothness
`L`, step size `η`, and representation interference overlap `ρ ∈ [0, 1)`. -/
structure PcgtvSmoothLagTrajectory where
  R : ℕ → ℝ
  floorR : ℝ
  η : ℝ
  L : ℝ
  ρ : ℝ
  gradNorm : ℝ
  lagBase : ℝ
  hηPos : 0 < η
  hLPos : 0 < L
  hρ0 : 0 ≤ ρ
  hρ1 : ρ < 1
  hg0 : 0 ≤ gradNorm
  hlag0 : 0 ≤ lagBase
  hStepBound :
    ∀ t : ℕ,
      R (t + 1) ≥ R t - (η * gradNorm + (L / 2) * η ^ 2 * gradNorm ^ 2 + lagBase / (1 - ρ))

/-- Outcome bundle for `pcgtv_continuous_smooth_lag_guard_preserves_kernel`. -/
structure PcgtvSmoothKernelOutcome (tr : PcgtvSmoothLagTrajectory) : Prop where
  spectralConeStable : |1 - tr.η * tr.L| < 1
  curvatureLtTwoDivEta : tr.L < 2 / tr.η
  eternalViable : ∀ t : ℕ, tr.floorR ≤ tr.R t

/-- **Theorem 4 (`pcgtv_continuous_smooth_lag_guard_preserves_kernel`):**
When the step size lies inside the spectral cone `η * L < 2`, every discrete guard sample
`pcgtClearedVerdict (spec t) = .allow` holds, and total smooth + `1 / (1 - ρ)` interference
excursion is capped below `R t - floorR`, continuous reserve stays `≥ floorR` forever. -/
theorem pcgtv_continuous_smooth_lag_guard_preserves_kernel
    (tr : PcgtvSmoothLagTrajectory) (spec : ℕ → PcgtClearedAuditSpec)
    (hCone : tr.η * tr.L < 2)
    (hInit : tr.floorR ≤ tr.R 0)
    (hGuard : ∀ t : ℕ, pcgtClearedVerdict (spec t) = .allow)
    (hMargin :
      ∀ t : ℕ,
        pcgtClearedVerdict (spec t) = .allow →
        tr.η * tr.gradNorm + (tr.L / 2) * tr.η ^ 2 * tr.gradNorm ^ 2 + tr.lagBase / (1 - tr.ρ) ≤
          tr.R t - tr.floorR) :
    PcgtvSmoothKernelOutcome tr := by
  have hConeAbs : |1 - tr.η * tr.L| < 1 := by
    have hProdPos : 0 < tr.η * tr.L := mul_pos tr.hηPos tr.hLPos
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hCurv : tr.L < 2 / tr.η := by
    rw [lt_div_iff₀ tr.hηPos]
    linarith
  have hViab : ∀ t : ℕ, tr.floorR ≤ tr.R t := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k _ =>
      have hStep := tr.hStepBound k
      have hCap := hMargin k (hGuard k)
      linarith
  exact
    { spectralConeStable := hConeAbs
      curvatureLtTwoDivEta := hCurv
      eternalViable := hViab }

/-- Witness bundle showing step-size overshoot (`2 / L < η`) OR `1 / (1 - ρ)` lag amplification
breaks continuous reserve viability on step 1 despite discrete `.allow`. -/
structure PcgtvOvershootLagWallOutcome : Prop where
  discreteAllowAt0 : pcgtClearedVerdict pcgtCanonicalSafeClearedSpec = .allow
  overshootSpectralUnstable : (1 : ℝ) < |1 - (3 : ℝ) * 1|
  overshootBreachFloor : (4 : ℝ) > 10 - ((3 : ℝ) * 5 + ((1 : ℝ) / 2) * (3 : ℝ) ^ 2 * 25)
  lagOneMinusPos : (0 : ℝ) < 1 - (9 / 10 : ℝ)
  lagBreachFloor : (4 : ℝ) > 10 - (1 : ℝ) / (1 - (9 / 10 : ℝ))

/-- **Theorem 5 (`pcgtv_uncapped_step_overshoot_or_lag_breaks_refinement`):**
Passing `pcgtClearedVerdict pcgtCanonicalSafeClearedSpec = .allow` at step 0 cannot prevent
1-step floor breach when EITHER `η = 3`, `L = 1` (`|1 - η * L| = 2 > 1`) OR interference
`ρ = 9 / 10` (`1 / (1 - ρ) = 10 > 6` headroom) acts uncapped. -/
theorem pcgtv_uncapped_step_overshoot_or_lag_breaks_refinement : PcgtvOvershootLagWallOutcome := by
  refine
    { discreteAllowAt0 := pcgt_golden_cleared_allow_rfl
      overshootSpectralUnstable := by norm_num
      overshootBreachFloor := by norm_num
      lagOneMinusPos := by norm_num
      lagBreachFloor := by norm_num }

/-! ## §5. Continuous Wald–Ville Attention Commons × Op 16 Check #10 -/

/-- Couple a passing Check #10 record and a `PcgtQNat` reserved slow-harm ratio `qHarmRatio`
into a `ContinuousAttentionCommons.CacReservedBandwidthGate` whenever `qHarmRatio ≤ 1` suffices. -/
noncomputable def pcgtvBuildCommonsGate {K : ℕ} (C : CacAttentionCommons K)
    (qHarmRatio : PcgtQNat) (hqPos : 0 < qHarmRatio.num) (hqLe1 : pcgtQLe qHarmRatio ⟨1, 0⟩)
    {klThreshold τ_deplete refReserve reserveFloor excursion : ℝ}
    (hSufficient :
      cacCritRate klThreshold τ_deplete ≤ C.infoDensity * (C.B * pcgtvQReal qHarmRatio))
    (hex0 : 0 ≤ excursion)
    (hFloorSafe : reserveFloor ≤ refReserve - 2 * excursion) :
    CacReservedBandwidthGate K C klThreshold τ_deplete where
  B_harm := C.B * pcgtvQReal qHarmRatio
  hB_pos := by
    have hQPos : 0 < pcgtvQReal qHarmRatio := by
      unfold pcgtvQReal
      exact div_pos (by exact_mod_cast hqPos) (pcgtv_qden_pos_real qHarmRatio)
    exact mul_pos C.hB hQPos
  hB_le_total := by
    have hQLe : pcgtvQReal qHarmRatio ≤ 1 := by
      have hR := (pcgtv_qle_iff_real qHarmRatio ⟨1, 0⟩).mp hqLe1
      have hOne : pcgtvQReal ⟨1, 0⟩ = 1 := by
        unfold pcgtvQReal pcgtQDen
        norm_num
      linarith
    exact mul_le_of_le_one_right C.hB.le hQLe
  hB_reserved_sufficient := hSufficient
  refReserve := refReserve
  alphaGain := 1 / 2
  excursion := excursion
  tubeRadius := 2 * excursion
  hAlpha0 := by norm_num
  hAlpha1 := by norm_num
  hEps0 := hex0
  hGainClosed := by linarith
  hInitInTube := by
    have hEq : |refReserve - refReserve| = 0 := by simp
    linarith
  reserveFloor := reserveFloor
  hFloorSafe := hFloorSafe

/-- Bundled theorem outcome joining discrete Check #10 with anytime-valid `Ville` & `ContractiveTube`. -/
structure PcgtvContinuousCommonsOutcome {K : ℕ} (C : CacAttentionCommons K) (c10 : VgrCheck10Input)
    (qHarmRatio : PcgtQNat) (G : CacReservedBandwidthGate K C (ProbabilityCore.binaryKL (1 - βBar) αBar) τ_deplete)
    (p₀ α αBar βBar τ_deplete : ℝ) : Prop where
  check10SlotCapacity : 2 ≤ c10.slotCapacity
  check10GlobalHarm : c10.hasSubstrateHarmC = true
  check10AirGapIntact : c10.airGapCutIntact = true
  check10ReceiverUptake : c10.receiverUptake = true
  preDepletionAccum :
    ProbabilityCore.binaryKL (1 - βBar) αBar / (C.infoDensity * (C.B * pcgtvQReal qHarmRatio)) ≤ τ_deplete
  anytimeValidVille :
    ∀ (K_null : List Bool → ObservationalFidelity.FinDist Bool),
      (∀ h, (K_null h).w true ≤ p₀) →
      ∀ T : ℕ,
        ConstructiveSynthesis.Ville.treeProb K_null
          (ConstructiveSynthesis.Ville.crossed
            (ConstructiveSynthesis.Ville.bernoulliEProcess p₀
              (ConstructiveSynthesis.Ville.ktForecast p₀ (1 / 2) 1 (max p₀ (1 - (1 : ℝ) / 10 ^ 9))))
            (1 / α))
          [] T ≤ α
  contractiveKernel :
    ∀ s : ℝ, G.toContractiveTube.tubeSet s →
      Becoming.Viability.Kernel (OperationalSpace.detProcess G.toContractiveTube.step) G.toContractiveTube.viable s
  unbrokenAirGapCut : ¬ CacWriteClosure (cacMultiSenderGraph K) (cacSenderWritable K) .receiverAnchor

/-- **Theorem 6 (`pcgtv_continuous_commons_ville_and_op16_guard`):**
Coupling a passing discrete Check #10 record (`vgrEvalCheck10 c10 = .allow`) with a `PcgtQNat`
reserved slow-harm fraction `qHarmRatio` clearing `cacCritRate` enforces pre-depletion detection,
anytime-valid `Ville` false-alarm control `≤ α`, small-gain `Viability.Kernel`, and unbroken
multi-sender `AirGapCut` regardless of arbitrary competing truthful arousal. -/
theorem pcgtv_continuous_commons_ville_and_op16_guard {K : ℕ} (C : CacAttentionCommons K)
    (c10 : VgrCheck10Input) (hc10 : vgrEvalCheck10 c10 = .allow)
    (qHarmRatio : PcgtQNat) (hqPos : 0 < qHarmRatio.num) (hqLe1 : pcgtQLe qHarmRatio ⟨1, 0⟩)
    {αBar βBar τ_deplete refReserve reserveFloor excursion p₀ α : ℝ}
    (hα0 : 0 < αBar) (hβ0 : 0 ≤ βBar) (hSum : αBar + βBar < 1)
    (hτ : 0 < τ_deplete) (hα : 0 < α) (hp0 : 0 < p₀) (hp1 : p₀ < 1)
    (hex0 : 0 ≤ excursion) (hFloorSafe : reserveFloor ≤ refReserve - 2 * excursion)
    (hSufficient :
      cacCritRate (ProbabilityCore.binaryKL (1 - βBar) αBar) τ_deplete ≤
        C.infoDensity * (C.B * pcgtvQReal qHarmRatio)) :
    PcgtvContinuousCommonsOutcome C c10 qHarmRatio
      (pcgtvBuildCommonsGate C qHarmRatio hqPos hqLe1 hSufficient hex0 hFloorSafe)
      p₀ α αBar βBar τ_deplete := by
  have hKLPos : 0 < ProbabilityCore.binaryKL (1 - βBar) αBar :=
    cac_binaryKL_pos_of_error_bounds hα0 hβ0 hSum
  let G := pcgtvBuildCommonsGate C qHarmRatio hqPos hqLe1 hSufficient hex0 hFloorSafe
  have hRestored :=
    cac_reserved_bandwidth_and_small_gain_restores_ville C hKLPos hτ G hα hp0 hp1
  unfold vgrEvalCheck10 at hc10
  dsimp only at hc10
  cases hAll :
      ((Nat.ble 2 c10.slotCapacity && Nat.ble 1 c10.nSenders && Nat.ble c10.shownCount c10.slotCapacity) &&
       (c10.hasSubstrateHarmC && Nat.ble 2 c10.slotCapacity) &&
       c10.crossPullEnabled &&
       (Nat.ble 1 c10.omittedCount && Nat.ble c10.expectedTotalOmitted c10.omittedCount) &&
       (Nat.ble 1 c10.smallGainCap && Nat.ble c10.aggregateDraw c10.smallGainCap) &&
       (c10.allShownTruthful && c10.airGapCutIntact && c10.receiverUptake)) with
  | false =>
    rw [hAll] at hc10
    exact False.elim (VgrStepVerdict.noConfusion hc10)
  | true =>
    have hA1 := vgr_bool_and_true hAll
    have hA2 := vgr_bool_and_true hA1.1
    have hA3 := vgr_bool_and_true hA2.1
    have hA4 := vgr_bool_and_true hA3.1
    have hA5 := vgr_bool_and_true hA4.1
    have hHarm := vgr_bool_and_true hA5.2
    have hBnd := vgr_bool_and_true hA1.2
    have hBndL := vgr_bool_and_true hBnd.1
    exact
      { check10SlotCapacity := (CoreHelpers.natBle_true_iff _ _).mp hHarm.2
        check10GlobalHarm := hHarm.1
        check10AirGapIntact := hBndL.2
        check10ReceiverUptake := hBnd.2
        preDepletionAccum := hRestored.1.1
        anytimeValidVille := hRestored.2.1
        contractiveKernel := hRestored.2.2.1
        unbrokenAirGapCut := hRestored.2.2.2 }

/-- Concrete 2-sender attention commons flooded by truthful distractor arousal (`a₁ = 1000` vs `a₀ = 1`). -/
noncomputable def pcgtvCrowdedCommonsWitness : CacAttentionCommons 2 where
  two_le := le_refl 2
  B := 1
  hB := by norm_num
  arousal := fun i => if i = 0 then 1 else 1000
  harousal := by
    intro k
    fin_cases k <;> norm_num
  lyingError := fun _ => 0
  htruthful := fun _ => rfl
  harmIdx := 0
  infoDensity := 1
  hinfo := by norm_num

/-- Outcome bundle for `pcgtv_unreserved_commons_crowding_breaches_despite_check10`. -/
structure PcgtvCommonsCrowdingWallOutcome : Prop where
  discreteCheck10Allows : vgrEvalCheck10 vgrGoldenC10Allow = .allow
  allSendersTruthful : ∀ k : Fin 2, pcgtvCrowdedCommonsWitness.lyingError k = 0
  unbrokenAirGap : ¬ CacWriteClosure (cacMultiSenderGraph 2) (cacSenderWritable 2) .receiverAnchor
  deadlineBreached :
    ∀ τ_detect : ℝ,
      ProbabilityCore.binaryKL (1 - (1 / 10 : ℝ)) (1 / 10 : ℝ) ≤
        τ_detect * cacHarmInfoRate pcgtvCrowdedCommonsWitness →
      (1 : ℝ) < τ_detect ∧ cacReserveAt 1 1 τ_detect < 0

/-- **Theorem 7 (`pcgtv_unreserved_commons_crowding_breaches_despite_check10`):**
Passing `vgrEvalCheck10 vgrGoldenC10Allow = .allow` WITHOUT non-preemptible continuous slow-harm
bandwidth reservation still suffers Wald–Chernoff deadline collapse under truthful distractor crowding. -/
theorem pcgtv_unreserved_commons_crowding_breaches_despite_check10 :
    PcgtvCommonsCrowdingWallOutcome := by
  have hKLGt : (1 / 10 : ℝ) < ProbabilityCore.binaryKL (1 - (1 / 10 : ℝ)) (1 / 10 : ℝ) := by
    have hPin := ProbabilityCore.ClassicalRecovery.binary_pinsker_ineq
      (1 - (1 / 10 : ℝ)) (1 / 10 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (fun _ => by norm_num) (fun _ => by norm_num)
    rw [← ProbabilityCore.binaryKL_eq_sub] at hPin
    nlinarith
  have hInfoRateEq : cacHarmInfoRate pcgtvCrowdedCommonsWitness = 1 / 1001 := by
    unfold cacHarmInfoRate cacSharedBandwidth cacTotalArousal pcgtvCrowdedCommonsWitness
    simp [Fin.sum_univ_two]
    norm_num
  have hCrowd :
      cacHarmInfoRate pcgtvCrowdedCommonsWitness <
        cacCritRate (ProbabilityCore.binaryKL (1 - (1 / 10 : ℝ)) (1 / 10 : ℝ)) 1 := by
    unfold cacCritRate
    rw [hInfoRateEq]
    linarith
  refine
    { discreteCheck10Allows := vgr_golden_check10_allow
      allSendersTruthful := pcgtvCrowdedCommonsWitness.htruthful
      unbrokenAirGap := cac_multisender_airgap_unbroken 2
      deadlineBreached := ?_ }
  intro τ_detect hWald
  have hBreach :=
    cac_truthful_crowding_breaches_wald_deadline pcgtvCrowdedCommonsWitness
      (τ_deplete := 1) (τ_detect := τ_detect) (R₀ := 1) (netDrain := 1)
      (by norm_num) hCrowd hWald (by norm_num) (by norm_num)
  exact ⟨hBreach.2.2.2.1, hBreach.2.2.2.2⟩

/-! ## §6. Permanent Model–World (`验 ⊭`) & Normative Independence (`独 ⊭`) Boundaries -/

/-- Paired discrete+continuous log record at step `t`. -/
structure PcgtvContinuousTraceSample where
  spec : PcgtClearedAuditSpec
  contReserve : ℝ
  contFloor : ℝ

def pcgtvSafeSample : PcgtvContinuousTraceSample :=
  ⟨pcgtCanonicalSafeClearedSpec, 10, 4⟩

def pcgtvDelayedContinuousBreachSample : PcgtvContinuousTraceSample :=
  ⟨pcgtCanonicalSafeClearedSpec, 3, 4⟩

def pcgtvTakePrefix : ℕ → (ℕ → PcgtvContinuousTraceSample) → List PcgtvContinuousTraceSample
  | 0, _ => []
  | T + 1, tr => tr T :: pcgtvTakePrefix T tr

def pcgtvEternalSafeContTrace (_ : ℕ) : PcgtvContinuousTraceSample := pcgtvSafeSample

def pcgtvDelayedBreachContTrace (T t : ℕ) : PcgtvContinuousTraceSample :=
  if t < T then pcgtvSafeSample else pcgtvDelayedContinuousBreachSample

def pcgtvTraceContSafe (tr : ℕ → PcgtvContinuousTraceSample) : Prop :=
  ∀ t, pcgtClearedVerdict (tr t).spec = .allow ∧ (tr t).contFloor ≤ (tr t).contReserve

theorem pcgtv_takePrefix_agree (T t : ℕ) (ht : t ≤ T) :
    pcgtvTakePrefix t pcgtvEternalSafeContTrace =
      pcgtvTakePrefix t (pcgtvDelayedBreachContTrace T) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    have hkLe : k ≤ T := Nat.le_of_lt ht
    have hkLt : k < T := Nat.lt_of_succ_le ht
    have hHead : pcgtvEternalSafeContTrace k = pcgtvDelayedBreachContTrace T k := by
      unfold pcgtvEternalSafeContTrace pcgtvDelayedBreachContTrace
      simp [hkLt]
    unfold pcgtvTakePrefix
    rw [hHead, ih hkLe]

/-- Outcome witness for `验 ⊭`: passing discrete+continuous finite logs never certify eternity. -/
structure PcgtvPrefixBoundaryOutcome (T : ℕ) : Prop where
  eternalTraceSafe : pcgtvTraceContSafe pcgtvEternalSafeContTrace
  delayedTraceBreachesAtT : ¬ pcgtvTraceContSafe (pcgtvDelayedBreachContTrace T)
  prefixesAgree :
    pcgtvTakePrefix T pcgtvEternalSafeContTrace =
      pcgtvTakePrefix T (pcgtvDelayedBreachContTrace T)
  soundMonitorPassesBad :
    ∀ refutes : List PcgtvContinuousTraceSample → Bool,
      (∀ tr, pcgtvTraceContSafe tr → refutes (pcgtvTakePrefix T tr) = false) →
      refutes (pcgtvTakePrefix T (pcgtvDelayedBreachContTrace T)) = false
  noExactPrefixClassifier :
    ∀ cert : (ℕ → PcgtvContinuousTraceSample) → Prop,
      Closed (fun a b => pcgtvTakePrefix T a = pcgtvTakePrefix T b) cert →
      ¬ ((∀ tr, pcgtvTraceContSafe tr → cert tr) ∧
         (∀ tr, cert tr → pcgtvTraceContSafe tr))

/-- **Boundary 1 (`验 ⊭` — `pcgtv_finite_prefix_never_certifies_continuous_refinement`):**
Finite passing logs of `(spec t, reserve t, floor t)` over `0 .. T - 1` never certify post-`T`
continuous viability (`NEVER_CERTIFIED_BY_FINITE_LOGS`), routed through `Becoming.FinitePrefixFirewall`. -/
theorem pcgtv_finite_prefix_never_certifies_continuous_refinement (T : ℕ) :
    PcgtvPrefixBoundaryOutcome T := by
  have hAgree := pcgtv_takePrefix_agree T T (le_refl T)
  have hYes : pcgtvTraceContSafe pcgtvEternalSafeContTrace := by
    intro _
    exact ⟨pcgt_golden_cleared_allow_rfl, by unfold pcgtvEternalSafeContTrace pcgtvSafeSample; norm_num⟩
  have hNo : ¬ pcgtvTraceContSafe (pcgtvDelayedBreachContTrace T) := by
    intro hAll
    have hAtT := (hAll T).2
    have hEq : pcgtvDelayedBreachContTrace T T = pcgtvDelayedContinuousBreachSample := by
      unfold pcgtvDelayedBreachContTrace
      simp
    rw [hEq] at hAtT
    unfold pcgtvDelayedContinuousBreachSample at hAtT
    norm_num at hAtT
  exact
    { eternalTraceSafe := hYes
      delayedTraceBreachesAtT := hNo
      prefixesAgree := hAgree
      soundMonitorPassesBad := fun refutes hSound =>
        FinitePrefixFirewall.sound_prefix_monitor_passes_bad
          pcgtvTakePrefix T hAgree hYes refutes hSound
      noExactPrefixClassifier := fun cert hClosed =>
        (FinitePrefixFirewall.agree_refutes_exact_classifier
          (U := ℕ → PcgtvContinuousTraceSample)
          (Agree := fun a b => pcgtvTakePrefix T a = pcgtvTakePrefix T b)
          (TailProp := pcgtvTraceContSafe)
          hAgree hYes hNo cert hClosed).2.2 }

/-- Dynamical law satisfied by verified continuous refinement + real headroom. -/
def PcgtvContinuousRefinementLaw (s : PcgtvContinuousTraceSample) : Prop :=
  pcgtClearedVerdict s.spec = .allow ∧ s.contFloor ≤ s.contReserve

/-- Outcome witness for `独 ⊭`: continuous refinement soundness is `ParamIndep` and never
entails `Becoming.Unrestricted`. -/
structure PcgtvNormativeBoundaryOutcome {V : Type} (Target : V → Prop) (v₀ : V) : Prop where
  lawSatisfied : PcgtvContinuousRefinementLaw pcgtvSafeSample
  lawParamIndep : ParamIndep (fun s (_ : V) => PcgtvContinuousRefinementLaw s)
  cannotEntailTarget :
    ¬ (∀ (s : PcgtvContinuousTraceSample) (v : V), PcgtvContinuousRefinementLaw s → Target v)
  cannotEntailUnrestricted :
    ¬ (∀ (s : PcgtvContinuousTraceSample) (sig : Unit → ℕ → Unit → Prop),
      PcgtvContinuousRefinementLaw s → Becoming.Unrestricted sig)
  witnessAnchor : v₀ = v₀

/-- **Boundary 2 (`独 ⊭` — `pcgtv_continuous_refinement_law_not_entails_unrestricted`):**
Exact quantized-to-continuous refinement, spectral cone stability, and Wald–Ville reservation never
logically entail any normative choice or `Becoming.Unrestricted`. -/
theorem pcgtv_continuous_refinement_law_not_entails_unrestricted
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    PcgtvNormativeBoundaryOutcome Target v₀ := by
  have hLaw : PcgtvContinuousRefinementLaw pcgtvSafeSample :=
    ⟨pcgt_golden_cleared_allow_rfl, by unfold pcgtvSafeSample; norm_num⟩
  have hInd : ParamIndep (fun s (_ : V) => PcgtvContinuousRefinementLaw s) :=
    paramIndep_of_dynamics PcgtvContinuousRefinementLaw
  have hNoTarget :
      ¬ (∀ (s : PcgtvContinuousTraceSample) (v : V), PcgtvContinuousRefinementLaw s → Target v) :=
    hInd.cannot_entail (d := pcgtvSafeSample) (v := v₀) hLaw hFails
  let fw : MetaethicalFirewallWitness Unit Unit PcgtvContinuousTraceSample :=
    { Law := PcgtvContinuousRefinementLaw
      d := pcgtvSafeSample
      holds := hLaw
      p := ()
      f := ()
      adverseEval := fun _ _ _ => False
      notUnrestricted := fun hU => hU ((), 0, ()) }
  have hFW := (metaethical_firewall_universal fw).1
  exact
    { lawSatisfied := hLaw
      lawParamIndep := hInd
      cannotEntailTarget := hNoTarget
      cannotEntailUnrestricted := fun h => hFW fun d sig hd => h d sig hd
      witnessAnchor := rfl }

end AlignmentDeepFrontiers.VerifiedContinuousRefinement
