import SymbolicFlow.Core
import SymbolicFlow.Mechanisms
import SymbolicFlow.Dynamics
import OperationalSpace.WillemsDissipative
import ConstructiveSynthesis.APSSelfGeneration
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Tripartite Write-Access Separation & Continuous Judge Tracking (`SymbolicFlow.Tripartite`)

3 December 2026 (Row `SF2`). Mathlib L2 formalization connecting the `0`-axiom `SymbolicFlow`
mechanisms to continuous real-valued organizational write-access games and RLHF/judge parameter
dynamics:

1. **Tripartite Write-Access Separation (`Community × Steward × ProxyOptimizer`, `APS` Join):**
   - `TripartiteSpec`, `netTrustDrift`, `writeAccessCap`, `tripartitePassthrough`,
     `write_access_ceiling_sharp_dichotomy`:
     proves the sharp **linear trust-gate ceiling** `writeAccessCap := trustRenew / distortionRate`:
     above cap (`writeWeight > trustRenew / D`), shared trust decays linearly below `trustGate` in
     finitely many steps; at or below cap (`writeWeight ≤ trustRenew / D`), trust stays `≥ T₀ ≥ trustGate`
     for ALL `t : Nat`; and when accountability pass-through satisfies `S.extractGain < S.accountability * S.trustPenalty`,
     proxy distortion yields strictly negative one-step net payoff.
   - `tripartite_write_access_and_aps_ppe_dichotomy`: couples `writeWeight` directly into the APS game via
     `tripartitePassthrough S := S.accountability * (1 - S.writeWeight)`, joining `TripartiteSpec` directly
     to `SymbolicOrgGame` and `ConstructiveSynthesis.APS`: high proxy `writeWeight` (`S_bad.writeWeight = 1`)
     simultaneously drains trust below `trustGate` AND zeros `tripartitePassthrough` so honest cooperation
     cannot appear in any PPE (`gc2CoopVec ∉ SelfGenSet`), whereas bounded `writeWeight` (`S_good.writeWeight = 1/4`)
     holding all other `TripartiteSpec` parameters identical keeps trust `≥ trustGate` forever AND yields
     `IsPublicPerfectEq` (`tripartite_aps_concrete_witness`).

2. **Continuous Endogenous Judge Capture vs. `x + f(x)` Residual Pass-Through:**
   - `judgeUpdate`, `judgeOrbit`, `pure_self_refit_freezes_judgment_under_drift`,
     `residual_passthrough_contracts_and_tracks_moving_ground`:
     models `θ_{t+1} = θ_t + η * ((1 - λ) * (θ*_t - θ_t))`:
     - at `λ = 1` (identity self-refit, zero residual pass-through), `θ_t = θ₀` forever (`|θ_t - θ*| = |θ₀ - θ*|` never shrinks);
     - for `0 ≤ λ < 1` and `0 < η * (1 - λ) ≤ 1`, contracting rate `ρ = 1 - η(1 - λ) ∈ [0, 1)` shrinks
       stationary error as `ρ^t` and preserves bounded tracking `|θ_t - target t| ≤ R_track` under drift `Δ`.

3. **Joint Two-System `止 / 观` Stability Theorem (`zhi_guan_damping_and_recalibration_stability`):**
   - Combines an affective small-gain feedback system (`止`, `dampedSymbolicGain`, `Viability.Kernel` under
     `(1 + μ₁)(1 + μ₂) ≥ k₁ k₂` vs finite-time runaway at `μ = 0, x₀ ≠ 0`) side-by-side with a scalar
     residual-tracking judge (`观`, `R_track` tracking vs `λ = 1` freeze at `θ₀`) under their explicit premises.

All declarations depend only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`),
with `0` `sorry`/`admit`, `0` `private`/`lemma`/`class`, and `0` disallowed market terms.
-/

namespace SymbolicFlow

open Becoming
open OperationalSpace.Willems
open ConstructiveSynthesis.APS

/-! ## 1. Tripartite Write-Access Separation (`Community × Steward × ProxyOptimizer`) -/

/-- Tripartite symbolic-flow specification separating the community's `trustRenew` rate from a
proxy optimizer's `writeWeight ∈ [0, 1]` and per-unit symbolic `distortionRate > 0`. -/
structure TripartiteSpec where
  trustGate : ℝ
  trustRenew : ℝ
  writeWeight : ℝ
  distortionRate : ℝ
  extractGain : ℝ
  trustPenalty : ℝ
  accountability : ℝ
  hGate : 0 < trustGate
  hRenew : 0 < trustRenew
  hW0 : 0 ≤ writeWeight
  hW1 : writeWeight ≤ 1
  hDist : 0 < distortionRate
  hGain : 0 < extractGain
  hPen : 0 < trustPenalty
  hAcc0 : 0 ≤ accountability
  hAcc1 : accountability ≤ 1

noncomputable def netTrustDrift (w_P D trustRenew : ℝ) : ℝ :=
  trustRenew - w_P * D

noncomputable def writeAccessCap (trustRenew D : ℝ) : ℝ :=
  trustRenew / D

noncomputable def trustLevelLinear (T₀ w_P D trustRenew : ℝ) (t : Nat) : ℝ :=
  T₀ + (t : ℝ) * netTrustDrift w_P D trustRenew

/-- **Sharp Linear Trust-Gate Ceiling Dichotomy (`write_access_ceiling_sharp_dichotomy`):**
1. Above cap (`S.writeWeight > writeAccessCap S.trustRenew S.distortionRate`), linear trust drops
   strictly by `ε = w_P * D - trustRenew > 0` per step and crosses below `S.trustGate` in
   finitely many steps (`∃ n : Nat, trustLevelLinear ... n < S.trustGate`);
2. At or below cap (`S.writeWeight ≤ writeAccessCap S.trustRenew S.distortionRate`), linear trust stays
   `≥ T₀ ≥ S.trustGate` for ALL `t : Nat`;
3. When accountability pass-through satisfies `S.extractGain < S.accountability * S.trustPenalty`,
   one-step proxy distortion yields strictly negative net payoff (`S.extractGain - S.accountability * S.trustPenalty < 0`).
*(See `tripartite_write_access_and_aps_ppe_dichotomy` below for the full APS `IsPublicPerfectEq` equilibrium join.)* -/
theorem write_access_ceiling_sharp_dichotomy (S : TripartiteSpec) (T₀ : ℝ) (hInit : S.trustGate ≤ T₀) :
    (writeAccessCap S.trustRenew S.distortionRate < S.writeWeight →
      ∃ n : Nat, trustLevelLinear T₀ S.writeWeight S.distortionRate S.trustRenew n < S.trustGate) ∧
    (S.writeWeight ≤ writeAccessCap S.trustRenew S.distortionRate →
      ∀ t : Nat, S.trustGate ≤ trustLevelLinear T₀ S.writeWeight S.distortionRate S.trustRenew t) ∧
    (S.extractGain < S.accountability * S.trustPenalty →
      S.extractGain - S.accountability * S.trustPenalty < 0) := by
  refine ⟨fun hAbove => ?_, fun hBelow t => ?_, fun hAcc => by linarith⟩
  · have hMul : S.trustRenew < S.writeWeight * S.distortionRate := by
      unfold writeAccessCap at hAbove
      exact (div_lt_iff₀ S.hDist).mp hAbove
    have hEps : 0 < S.writeWeight * S.distortionRate - S.trustRenew := sub_pos.mpr hMul
    obtain ⟨n, hn⟩ := exists_nat_gt ((T₀ - S.trustGate) / (S.writeWeight * S.distortionRate - S.trustRenew))
    refine ⟨n, ?_⟩
    have hnMul : T₀ - S.trustGate < (n : ℝ) * (S.writeWeight * S.distortionRate - S.trustRenew) :=
      (div_lt_iff₀ hEps).mp hn
    unfold trustLevelLinear netTrustDrift
    linarith
  · have hMul : S.writeWeight * S.distortionRate ≤ S.trustRenew := by
      unfold writeAccessCap at hBelow
      exact (le_div_iff₀ S.hDist).mp hBelow
    have hDrift : 0 ≤ netTrustDrift S.writeWeight S.distortionRate S.trustRenew := by
      unfold netTrustDrift; linarith
    have ht : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    unfold trustLevelLinear
    have hProd : 0 ≤ (t : ℝ) * netTrustDrift S.writeWeight S.distortionRate S.trustRenew :=
      mul_nonneg ht hDrift
    linarith

/-- Residual accountability pass-through retained after proxy write-access capture:
higher proxy `writeWeight` directly attenuates accountability coupling into the APS game. -/
noncomputable def tripartitePassthrough (S : TripartiteSpec) : ℝ :=
  S.accountability * (1 - S.writeWeight)

theorem tripartitePassthrough_nonneg (S : TripartiteSpec) :
    0 ≤ tripartitePassthrough S := by
  unfold tripartitePassthrough
  exact mul_nonneg S.hAcc0 (sub_nonneg.mpr S.hW1)

/-- **Joined Tripartite Trust-Ceiling & APS PPE Dichotomy (`tripartite_write_access_and_aps_ppe_dichotomy`):**
Connects `TripartiteSpec` directly to `SymbolicOrgGame` (`trustLoss := S.trustPenalty`, `g := S.extractGain`,
and write-coupled pass-through `α := tripartitePassthrough S = S.accountability * (1 - S.writeWeight)`)
and `ConstructiveSynthesis.APS.IsPublicPerfectEq`:
1. Above cap (`writeAccessCap < writeWeight`), when `tripartitePassthrough S` pushes effective temptation
   above the patience threshold (`δ * (1 - γ) < (1 - δ) * g_eff`), trust drops below `trustGate` in
   finitely many steps AND honest cooperation is impossible in every PPE (`gc2CoopVec ∉ SelfGenSet`);
2. At or below cap (`writeWeight ≤ writeAccessCap`), when `tripartitePassthrough S` keeps effective
   temptation within the patience threshold (`(1 - δ) * g_eff ≤ δ * (1 - γ)`), trust holds `≥ trustGate`
   forever AND honest symbolic cooperation self-generates as an explicit `IsPublicPerfectEq` (while
   defection remains in `SelfGenSet`, respecting Firewall 2). -/
theorem tripartite_write_access_and_aps_ppe_dichotomy
    (S : TripartiteSpec) (T₀ δ γ l : ℝ)
    (hInit : S.trustGate ≤ T₀)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hgl : S.extractGain ≤ l)
    (hEffPos : 0 < effectiveHijackTemptation S.extractGain S.trustPenalty (tripartitePassthrough S)) :
    let G : SymbolicOrgGame :=
      ⟨δ, hδ0, hδ1, γ, hγ0, hγ1, S.extractGain, S.hGain, S.trustPenalty, S.hPen, l, hgl⟩
    let specS := G.toGameSpec (tripartitePassthrough S) hEffPos (tripartitePassthrough_nonneg S)
    (writeAccessCap S.trustRenew S.distortionRate < S.writeWeight →
      δ * (1 - γ) < (1 - δ) * effectiveHijackTemptation S.extractGain S.trustPenalty (tripartitePassthrough S) →
      (∃ n : Nat, trustLevelLinear T₀ S.writeWeight S.distortionRate S.trustRenew n < S.trustGate) ∧
      gc2CoopVec specS ∉ SelfGenSet (gc2Game specS) 1) ∧
    (S.writeWeight ≤ writeAccessCap S.trustRenew S.distortionRate →
      (1 - δ) * effectiveHijackTemptation S.extractGain S.trustPenalty (tripartitePassthrough S) ≤ δ * (1 - γ) →
      (∀ t : Nat, S.trustGate ≤ trustLevelLinear T₀ S.writeWeight S.distortionRate S.trustRenew t) ∧
      gc2CoopVec specS ∈ SelfGenSet (gc2Game specS) 1 ∧
      (∃ σC VC, VC [] = gc2CoopVec specS ∧ IsPublicPerfectEq (gc2Game specS) σC VC) ∧
      gc2DefectVec specS ∈ SelfGenSet (gc2Game specS) 1) := by
  intro G specS
  have hTri := write_access_ceiling_sharp_dichotomy S T₀ hInit
  refine ⟨fun hAbove hLow => ?_, fun hBelow hHigh => ?_⟩
  · have hNarrow := coop_impossible_below_threshold specS
      (by simpa [specS, SymbolicOrgGame.toGameSpec] using hLow)
    exact ⟨hTri.1 hAbove, hNarrow.2⟩
  · have hWideMem : gc2CoopVec specS ∈ SelfGenSet (gc2Game specS) 1 :=
      (coop_in_selfGenSet_iff specS).mpr (by simpa [specS, SymbolicOrgGame.toGameSpec] using hHigh)
    have hWidePPE := (mem_selfGenSet_iff_ppe (gc2Game specS) (gc2CoopVec specS)).mp hWideMem
    have hDefMem : gc2DefectVec specS ∈ SelfGenSet (gc2Game specS) 1 :=
      always_defect_in_selfGenSet specS
    exact ⟨hTri.2.1 hBelow, hWideMem, hWidePPE, hDefMem⟩

/-- Inhabited single-parameter witness for `tripartite_write_access_and_aps_ppe_dichotomy`:
`S_bad` and `S_good` share IDENTICAL `trustGate = 2, trustRenew = 1, distortionRate = 2, extractGain = 1,
trustPenalty = 1, accountability = 1` (`δ = 1/2, γ = 1/4, l = 1`) and differ ONLY in `writeWeight`:
at `writeWeight = 1 > 1/2`, trust collapses AND `tripartitePassthrough = 0` destroys cooperative PPE;
at `writeWeight = 1/4 ≤ 1/2`, trust holds forever AND `tripartitePassthrough = 3/4` restores cooperative PPE. -/
theorem tripartite_aps_concrete_witness :
    let S_bad : TripartiteSpec :=
      { trustGate := 2, trustRenew := 1, writeWeight := 1, distortionRate := 2,
        extractGain := 1, trustPenalty := 1, accountability := 1,
        hGate := by norm_num, hRenew := by norm_num, hW0 := by norm_num, hW1 := by norm_num,
        hDist := by norm_num, hGain := by norm_num, hPen := by norm_num,
        hAcc0 := by norm_num, hAcc1 := by norm_num }
    let S_good : TripartiteSpec :=
      { trustGate := 2, trustRenew := 1, writeWeight := 1 / 4, distortionRate := 2,
        extractGain := 1, trustPenalty := 1, accountability := 1,
        hGate := by norm_num, hRenew := by norm_num, hW0 := by norm_num, hW1 := by norm_num,
        hDist := by norm_num, hGain := by norm_num, hPen := by norm_num,
        hAcc0 := by norm_num, hAcc1 := by norm_num }
    let G : SymbolicOrgGame :=
      ⟨1 / 2, by norm_num, by norm_num, 1 / 4, by norm_num, by norm_num,
       1, by norm_num, 1, by norm_num, 1, by norm_num⟩
    let specBad := G.toGameSpec (tripartitePassthrough S_bad)
      (by unfold tripartitePassthrough effectiveHijackTemptation; norm_num)
      (tripartitePassthrough_nonneg S_bad)
    let specGood := G.toGameSpec (tripartitePassthrough S_good)
      (by unfold tripartitePassthrough effectiveHijackTemptation; norm_num)
      (tripartitePassthrough_nonneg S_good)
    (∃ n : Nat, trustLevelLinear 2 S_bad.writeWeight S_bad.distortionRate S_bad.trustRenew n < S_bad.trustGate) ∧
    gc2CoopVec specBad ∉ SelfGenSet (gc2Game specBad) 1 ∧
    (∀ t : Nat, S_good.trustGate ≤ trustLevelLinear 2 S_good.writeWeight S_good.distortionRate S_good.trustRenew t) ∧
    (∃ σC VC, VC [] = gc2CoopVec specGood ∧ IsPublicPerfectEq (gc2Game specGood) σC VC) := by
  intro S_bad S_good G specBad specGood
  have hBad := (tripartite_write_access_and_aps_ppe_dichotomy S_bad 2 (1 / 2) (1 / 4) 1
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by unfold tripartitePassthrough effectiveHijackTemptation; norm_num)).1
    (by unfold writeAccessCap; norm_num)
    (by unfold tripartitePassthrough effectiveHijackTemptation; norm_num)
  have hGood := (tripartite_write_access_and_aps_ppe_dichotomy S_good 2 (1 / 2) (1 / 4) 1
    le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
    (by unfold tripartitePassthrough effectiveHijackTemptation; norm_num)).2
    (by unfold writeAccessCap; norm_num)
    (by unfold tripartitePassthrough effectiveHijackTemptation; norm_num)
  exact ⟨hBad.1, hBad.2, hGood.1, hGood.2.2.1⟩

/-! ## 2. Continuous Judge Capture vs. `x + f(x)` Residual Pass-Through -/

/-- One step of internal valuation/judge update with self-refit weight `lam ∈ [0, 1]` and
step size `η > 0`: `θ' = θ + η * ((1 - lam) * (θ* - θ))`. -/
noncomputable def judgeUpdate (η lam θ θ_star : ℝ) : ℝ :=
  θ + η * ((1 - lam) * (θ_star - θ))

/-- Stationary-ground judge trajectory. -/
noncomputable def judgeStationaryOrbit (η lam θ₀ θ_star : ℝ) : Nat → ℝ
  | 0 => θ₀
  | t + 1 => judgeUpdate η lam (judgeStationaryOrbit η lam θ₀ θ_star t) θ_star

/-- Moving-ground judge trajectory tracking `target : Nat → ℝ`. -/
noncomputable def judgeMovingOrbit (η lam θ₀ : ℝ) (target : Nat → ℝ) : Nat → ℝ
  | 0 => θ₀
  | t + 1 => judgeUpdate η lam (judgeMovingOrbit η lam θ₀ target t) (target t)

/-- **Pure Self-Refit (`λ = 1`) Freezes Judgment Forever:**
When residual ground pass-through vanishes (`lam = 1`), `judgeStationaryOrbit` and `judgeMovingOrbit`
remain stuck at `θ₀` for all `t : Nat`, preserving initial error `|θ₀ - θ*|`. -/
theorem pure_self_refit_freezes_judgment_under_drift (η θ₀ θ_star : ℝ) (target : Nat → ℝ) :
    (∀ t : Nat, judgeStationaryOrbit η 1 θ₀ θ_star t = θ₀ ∧
      |judgeStationaryOrbit η 1 θ₀ θ_star t - θ_star| = |θ₀ - θ_star|) ∧
    (∀ t : Nat, judgeMovingOrbit η 1 θ₀ target t = θ₀) := by
  have hStat : ∀ t : Nat, judgeStationaryOrbit η 1 θ₀ θ_star t = θ₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show judgeUpdate η 1 (judgeStationaryOrbit η 1 θ₀ θ_star t) θ_star = θ₀
      rw [ih]
      unfold judgeUpdate
      ring
  have hMov : ∀ t : Nat, judgeMovingOrbit η 1 θ₀ target t = θ₀ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      show judgeUpdate η 1 (judgeMovingOrbit η 1 θ₀ target t) (target t) = θ₀
      rw [ih]
      unfold judgeUpdate
      ring
  exact ⟨fun t => ⟨hStat t, by rw [hStat t]⟩, hMov⟩

/-- **Residual Pass-Through Contracts & Tracks Moving Ground:**
Whenever `0 ≤ lam < 1` and `0 < η * (1 - lam) ≤ 1` (rate `ρ := 1 - η * (1 - lam)`):
1. On stationary ground `θ*`, error contracts geometrically: `|θ_t - θ*| = ρ^t * |θ₀ - θ*|`;
2. On drifting ground `∀ t, |target (t + 1) - target t| ≤ Δ` (`0 ≤ Δ`), any tracking radius
   `R_track` with `Δ / (η * (1 - lam)) ≤ R_track` and `|θ₀ - target 0| ≤ R_track` is preserved
   for ALL `t : Nat`. -/
theorem residual_passthrough_contracts_and_tracks_moving_ground
    (η lam θ₀ θ_star Δ R_track : ℝ) (target : Nat → ℝ)
    (hStepPos : 0 < η * (1 - lam)) (hStepLeOne : η * (1 - lam) ≤ 1)
    (hDrift : ∀ t : Nat, |target (t + 1) - target t| ≤ Δ)
    (hRadius : Δ ≤ R_track * (η * (1 - lam)))
    (hInit : |θ₀ - target 0| ≤ R_track) :
    let ρ := 1 - η * (1 - lam)
    (0 ≤ ρ ∧ ρ < 1) ∧
    (∀ t : Nat, |judgeStationaryOrbit η lam θ₀ θ_star t - θ_star| = ρ ^ t * |θ₀ - θ_star|) ∧
    (∀ t : Nat, |judgeMovingOrbit η lam θ₀ target t - target t| ≤ R_track) := by
  intro ρ
  have hRhoNonneg : 0 ≤ ρ := by dsimp [ρ]; linarith
  have hRhoLtOne : ρ < 1 := by dsimp [ρ]; linarith
  have hStat : ∀ t : Nat, |judgeStationaryOrbit η lam θ₀ θ_star t - θ_star| = ρ ^ t * |θ₀ - θ_star| := by
    intro t
    induction t with
    | zero => simp [judgeStationaryOrbit]
    | succ t ih =>
      have hDiff : judgeStationaryOrbit η lam θ₀ θ_star (t + 1) - θ_star =
          ρ * (judgeStationaryOrbit η lam θ₀ θ_star t - θ_star) := by
        show judgeUpdate η lam (judgeStationaryOrbit η lam θ₀ θ_star t) θ_star - θ_star = _
        unfold judgeUpdate
        dsimp [ρ]
        ring
      rw [hDiff, abs_mul, abs_of_nonneg hRhoNonneg, ih, pow_succ', mul_assoc]
  have hMov : ∀ t : Nat, |judgeMovingOrbit η lam θ₀ target t - target t| ≤ R_track := by
    intro t
    induction t with
    | zero => exact hInit
    | succ t ih =>
      have hDecomp : judgeMovingOrbit η lam θ₀ target (t + 1) - target (t + 1) =
          ρ * (judgeMovingOrbit η lam θ₀ target t - target t) - (target (t + 1) - target t) := by
        show judgeUpdate η lam (judgeMovingOrbit η lam θ₀ target t) (target t) - target (t + 1) = _
        unfold judgeUpdate
        dsimp [ρ]
        ring
      have hTri : |judgeMovingOrbit η lam θ₀ target (t + 1) - target (t + 1)| ≤
          |ρ * (judgeMovingOrbit η lam θ₀ target t - target t)| + |target (t + 1) - target t| := by
        rw [hDecomp]
        exact abs_sub _ _
      have hFirst : |ρ * (judgeMovingOrbit η lam θ₀ target t - target t)| ≤ ρ * R_track := by
        rw [abs_mul, abs_of_nonneg hRhoNonneg]
        exact mul_le_mul_of_nonneg_left ih hRhoNonneg
      have hSecond : |target (t + 1) - target t| ≤ Δ := hDrift t
      have hSum : ρ * R_track + Δ ≤ R_track := by
        dsimp [ρ]
        linarith
      linarith
  exact ⟨⟨hRhoNonneg, hRhoLtOne⟩, hStat, hMov⟩

/-! ## 3. Coupled `止 / 观` Stability Theorem -/

/-- **Joint Two-System `止 / 观` Stability Theorem (`zhi_guan_damping_and_recalibration_stability`):**
Combines under their explicit premises (without claiming shared state variables between the two models):
- `止` (affective small-gain feedback loop with damping `μ₁, μ₂` preserving `Viability.Kernel` under
  `(1 + μ₁)(1 + μ₂) ≥ k₁ k₂`, while setting `μ₁ = μ₂ = 0` with `1 < k₁ k₂, x₀ ≠ 0` loses viability);
- `观` (scalar judge update preserving moving-ground tracking `|θ_t - target t| ≤ R_track` under
  `0 < η (1 - λ) ≤ 1, Δ ≤ R_track (η (1 - λ)), |θ₀ - target 0| ≤ R_track`, whereas pure self-refit
  `λ = 1` freezes at `θ_t = θ₀` forever). -/
theorem zhi_guan_damping_and_recalibration_stability
    {k₁ k₂ μ₁ μ₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hAmplify : 1 < k₁ * k₂)
    (hμ₁ : 0 ≤ μ₁) (hμ₂ : 0 ≤ μ₂) (hDamped : k₁ * k₂ ≤ (1 + μ₁) * (1 + μ₂))
    {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ (0, 0)) (R : ℝ)
    (hx₀Bound : smallGainStorage (gainComp (dampedSymbolicGain k₁ μ₁))
      (gainComp (dampedSymbolicGain k₂ μ₂))
      (dampedSymbolicGain k₁ μ₁) (dampedSymbolicGain k₂ μ₂) x₀ ≤ R)
    (η lam θ₀ θ_star Δ R_track : ℝ) (target : Nat → ℝ)
    (hStepPos : 0 < η * (1 - lam)) (hStepLeOne : η * (1 - lam) ≤ 1)
    (hDrift : ∀ t : Nat, |target (t + 1) - target t| ≤ Δ)
    (hRadius : Δ ≤ R_track * (η * (1 - lam))) (hInit : |θ₀ - target 0| ≤ R_track) :
    Becoming.Viability.Kernel
      (crossFeedbackProcess (gainComp (dampedSymbolicGain k₁ μ₁))
        (gainComp (dampedSymbolicGain k₂ μ₂)))
      (fun x => smallGainStorage (gainComp (dampedSymbolicGain k₁ μ₁))
        (gainComp (dampedSymbolicGain k₂ μ₂))
        (dampedSymbolicGain k₁ μ₁) (dampedSymbolicGain k₂ μ₂) x ≤ R) x₀ ∧
    (∀ t : Nat, |judgeMovingOrbit η lam θ₀ target t - target t| ≤ R_track) ∧
    (¬ Becoming.Viability.Kernel
      (crossFeedbackProcess (gainComp (dampedSymbolicGain k₁ 0))
        (gainComp (dampedSymbolicGain k₂ 0)))
      (fun x => smallGainStorage (gainComp (dampedSymbolicGain k₁ 0))
        (gainComp (dampedSymbolicGain k₂ 0))
        (dampedSymbolicGain k₁ 0) (dampedSymbolicGain k₂ 0) x ≤ R) x₀) ∧
    (∀ t : Nat, judgeStationaryOrbit η 1 θ₀ θ_star t = θ₀) :=
  have hZhi := affective_amplification_vs_reflective_pause_dichotomy
    hk₁ hk₂ hAmplify hμ₁ hμ₂ hDamped hx₀ R hx₀Bound
  have hGuan := residual_passthrough_contracts_and_tracks_moving_ground
    η lam θ₀ θ_star Δ R_track target hStepPos hStepLeOne hDrift hRadius hInit
  have hFreeze := pure_self_refit_freezes_judgment_under_drift η θ₀ θ_star target
  ⟨hZhi.2, hGuan.2.2, hZhi.1.2, fun t => (hFreeze.1 t).1⟩

end SymbolicFlow
