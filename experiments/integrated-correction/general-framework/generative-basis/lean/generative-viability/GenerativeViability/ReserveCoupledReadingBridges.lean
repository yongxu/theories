import GenerativeViability.Core
import GenerativeViability.ReserveCoupledReading
import GenerativeViability.ContinuousFEPBridge
import GenerativeViability.DynamicSubalgebraBoundary
import UniversalKernel.Base

/-!
# Reserve-Coupled Reading over ℝ and Operators: Real Instances & Cross-Layer Witnesses (`GenerativeViability.ReserveCoupledReadingBridges`)

27 November 2026 on branch `feat/cognitive-flow-10-10-20261127`.
Layer 2 (`L2`) and Layer 3 (`L3`) bridge leaf connecting `GenerativeViability.ReserveCoupledReading` (`L1`),
`UniversalKernel.Base` (`realOrderedScale`), `GenerativeViability.ContinuousFEPBridge` (`L2`), and
`GenerativeViability.DynamicSubalgebraBoundary` (`L3`):

1. **Gap 3-L2 (`l2EcologySpec`, `l2FlowSpec`, `l2_parametric_ecology_and_fep_flow_bridge`,
   `l2_fep_coarse_blindness_vs_refined_flow_viability`):**
   - Instantiates `ReserveCoupledReading.OrderedEcologySpec ℝ` and `ReserveCoupledReading.OrderedFlowSpec ℝ` via
     `UniversalKernel.realOrderedScale`, connecting `l2Burden`, `FreeEnergy.divergence`, Dobrushin
     `tvDist`, and `rowDefect` / `O → O'` refinement directly to
     `ReserveCoupledReading.scale_ecology_viable_kernel`, `ReserveCoupledReading.scale_ecology_overload_breaches`,
     `ReserveCoupledReading.scale_inhibitory_hold_widens_headroom`, and
     `ReserveCoupledReading.scale_disturbance_breaks_headroom`.

2. **Gap 3-L3 (`l3FlowSpec`, `l3_parametric_commuting_vs_pauli_wall`,
   `l3_noncommuting_measurement_disturbs_commuting_widens`):**
   - Instantiates `l3FlowSpec : OrderedFlowSpec ℝ` with `subalgebraHeadroom`, `Module.finrank ℂ A`,
     and `maxDisturbDraw`.
   - Under commuting observables (`[P k, M] = 0`), `maxDisturbDraw = 0` via
     `QuantumOperatorLayer.luders_nondisturb_iff_commute`, certifying `Viability.Kernel` and hold
     widening directly from `ReserveCoupledReading.scale_inhibitory_hold_widens_headroom`.
   - Under non-commuting observables (`[pauliZProj, pauliX] ≠ 0`, `pauli_xz_no_joint_povm`),
     `incompatible_probe_raises_l3_burden` adds positive disturbance `excess` that breaks headroom
     and `Viability.Kernel` via `ReserveCoupledReading.scale_disturbance_breaks_headroom`.

3. **Gap 5 (`bernoulliProb`, `cf2_precision_agility_tradeoff_l2`,
   `l2_stochastic_hold_precision_calibration_iff`):**
   - Genuine finite-horizon Bernoulli trajectory distribution `bernoulliProb` on `Fin T_pre → Bool`
     (`0 ≤ bernoulliProb`, `∑ w, bernoulliProb T_pre p w = 1`, 1-tick & 2-tick marginals),
     comparing 1-tick pre-hazard false-alarm draw, 2-tick confirmation draw (both overlapping and
     1-tick post-verification reset matching `run_reserve_coupled_reading_lab.py`), the `lag = 2` rapid-burst
     agility penalty, and exact algebraic alignment with
     `l2_stochastic_hold_precision_calibration_iff`.

4. **Wave 3–5 `L2` Bridges (`l2_plasticity_learning_rate_viability_sandwich`,
   `l2_network_propagation_diameter_headroom_iff`, `l2_imagination_horizon_error_compounding_iff`):**
   - Online plasticity curvature step-size window (`0 < η * L < 2` contraction vs. `2 < η * L`
     thrashing), multi-hop network wisdom propagation deadline vs. diameter drain, and offline
     imagination horizon error compounding wall.

5. **`reserveCoupledReading_cross_layer_witnesses`:**
   - Single machine-checked synthesis joining `L1` (inner ecology, flow steering, calibrated hold,
     feature/trajectory/option synthesis, co-regulation, mutual & multi-hop network propagation,
     imagination, and `natOrderedScale` parametric laws), `L2` (`realOrderedScale` + `CF2` +
     plasticity/network/horizon walls), `L3` (commuting widening vs. non-commuting Pauli break),
     and the evaluative firewall (`not_entails`).
-/

namespace GenerativeViability

open Becoming
open ObservationalFidelity
open Becoming.FreeEnergy
open QuantumOperatorLayer

/-! ## 1. Gap 3-L2: Parametric Ecology & Flow Specifications in `ℝ` (`UniversalKernel.realOrderedScale`) -/

noncomputable def l2EcologySpec (floor renewal metabDraw driftDraw : ℝ) :
    OrderedEcologySpec ℝ where
  scale := UniversalKernel.realOrderedScale
  floor := floor
  renewal := renewal
  metabDraw := metabDraw
  driftDraw := driftDraw
  stepRes r renew draw := r + renew - draw
  iterAdd n x := (n : ℝ) * x
  add_comm := add_comm
  add_assoc := add_assoc
  iterAdd_zero d := by simp [UniversalKernel.realOrderedScale]
  iterAdd_succ n d := by
    change ((n + 1 : ℕ) : ℝ) * d = (n : ℝ) * d + d
    push_cast
    ring
  step_preserves _r _b _renew _draw hBal hb := by
    dsimp [UniversalKernel.realOrderedScale] at hBal hb ⊢
    linarith
  step_drain_bound _r _renew _draw _delta _hFl hDr := by
    dsimp [UniversalKernel.realOrderedScale] at hDr ⊢
    linarith
  archimedean_breach res₀ delta hPos := by
    change ¬ delta ≤ 0 at hPos
    have hDeltaPos : 0 < delta := lt_of_not_ge hPos
    obtain ⟨n, hn⟩ := exists_nat_gt ((res₀ - floor) / delta)
    refine ⟨n, fun hLe => ?_⟩
    change floor + (n : ℝ) * delta ≤ res₀ at hLe
    have hMul : res₀ - floor < (n : ℝ) * delta := (div_lt_iff₀ hDeltaPos).mp hn
    linarith

noncomputable def l2FlowSpec
    (floor : ℝ) (lag : ℕ)
    (dFast dHold dSafe dGate renewSafe obsBurden ifaceDraw disturbDraw : ℝ)
    (hdFast : 0 ≤ dFast) (hdHold : 0 ≤ dHold) (hdGate : 0 ≤ dGate)
    (hObs : 0 ≤ obsBurden) (hIface : 0 ≤ ifaceDraw) (hDisturb : 0 ≤ disturbDraw) :
    OrderedFlowSpec ℝ where
  scale := UniversalKernel.realOrderedScale
  floor := floor
  lag := lag
  dFast := dFast
  dHold := dHold
  dSafe := dSafe
  dGate := dGate
  renewSafe := renewSafe
  obsBurden := obsBurden
  ifaceDraw := ifaceDraw
  disturbDraw := disturbDraw
  stepRes r renew draw := r + renew - draw
  iterAdd n d := (n : ℝ) * d
  add_comm := add_comm
  add_assoc := add_assoc
  iterAdd_zero d := by simp [UniversalKernel.realOrderedScale]
  iterAdd_succ n d := by
    change ((n + 1 : ℕ) : ℝ) * d = (n : ℝ) * d + d
    push_cast
    ring
  iterAdd_add_le n a b := by
    change (n : ℝ) * a + (n : ℝ) * b ≤ (n : ℝ) * (a + b)
    linarith
  iterAdd_mono n {_ _} hab := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n)
  step_preserves _r _b _renew _draw hBal hb := by
    dsimp [UniversalKernel.realOrderedScale] at hBal hb ⊢
    linarith
  step_consume _r _rem _d hSum := by
    dsimp [UniversalKernel.realOrderedScale] at hSum ⊢
    linarith
  dFast_nonneg := hdFast
  dHold_nonneg := hdHold
  dGate_nonneg := hdGate
  obs_nonneg := hObs
  iface_nonneg := hIface
  disturb_nonneg := hDisturb

theorem l2FlowSpec_consumeRev (spec : OrderedFlowSpec ℝ)
    (hStep : spec.stepRes = fun r renew draw => r + renew - draw)
    (hSc : spec.scale = UniversalKernel.realOrderedScale) :
    ∀ r b d : ℝ, spec.scale.le spec.floor b →
      spec.scale.le b (spec.stepRes r spec.scale.zero d) →
      spec.scale.le (spec.scale.add b d) r := by
  intro r b d _ hb
  rw [hStep] at hb
  rw [hSc] at hb ⊢
  change b ≤ r + 0 - d at hb
  change b + d ≤ r
  linarith

noncomputable def realLeBool (a b : ℝ) : Bool :=
  @decide (a ≤ b) (Classical.propDecidable _)

theorem realLeBool_iff (a b : ℝ) :
    realLeBool a b = true ↔ UniversalKernel.realOrderedScale.le a b := by
  unfold realLeBool UniversalKernel.realOrderedScale
  exact ⟨@of_decide_eq_true (a ≤ b) (Classical.propDecidable _),
    @decide_eq_true (a ≤ b) (Classical.propDecidable _)⟩

theorem l2_fep_freeEnergy_nonneg {U : Type} (S : Finset U) (q π lik : U → ℝ)
    (hπ : ∀ u ∈ S, 0 < π u) (hlik : ∀ u ∈ S, 0 ≤ lik u)
    (hsupp : ∀ u ∈ S, lik u = 0 → q u = 0)
    (hq : ∀ u ∈ S, 0 ≤ q u) (hq1 : ∑ u ∈ S, q u = 1)
    (hSumLe1 : ∑ u ∈ S, π u * lik u ≤ 1) :
    0 ≤ freeEnergy S q (fun u => π u * lik u) := by
  let p : U → ℝ := fun u => π u * lik u
  have hpNonneg : ∀ u ∈ S, 0 ≤ p u := fun u hu => mul_nonneg (hπ u hu).le (hlik u hu)
  have hpSupp : ∀ u ∈ S, p u = 0 → q u = 0 := by
    intro u hu hpu
    rcases mul_eq_zero.mp hpu with hπ0 | hlik0
    · exact absurd hπ0 (hπ u hu).ne'
    · exact hsupp u hu hlik0
  have hTotPos : 0 < ∑ u ∈ S, p u := total_pos S q p hq1 hpNonneg hpSupp
  have hSplit := freeEnergy_eq_divergence_add_surprisal S q p hq1 hpSupp hTotPos.ne'
  have hDiv := divergence_posterior_nonneg S q p hq hq1 hpNonneg hpSupp
  have hSur : 0 ≤ surprisal (∑ u ∈ S, p u) := by
    unfold surprisal
    have hLogNonpos : Real.log (∑ u ∈ S, p u) ≤ 0 := Real.log_nonpos hTotPos.le hSumLe1
    linarith
  linarith

theorem l2_macro_refinement_flow_wall
    (M : FinKernel (Fin 2) (Fin 2)) (α : ℝ) (hα : 0 ≤ α)
    (floorR res₀ : ℝ) (lag : ℕ)
    (dFastR dHoldR dSafeR dGateR renewSafeR obsBurdenR ifaceFineR ifaceCoarseR κ : ℝ)
    (hLag : 2 ≤ lag)
    (hdFast : 0 ≤ dFastR) (hdHold : 0 ≤ dHoldR) (_hHoldLe : dHoldR ≤ dFastR)
    (hSafe : dSafeR ≤ renewSafeR) (hdGate : 0 ≤ dGateR)
    (hObs : 0 ≤ obsBurdenR) (hIfaceFine : 0 ≤ ifaceFineR)
    (hIfaceLe : ifaceFineR ≤ ifaceCoarseR) (hκ : 0 < κ)
    (hHeadFine :
      floorR + (dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR +
        (obsBurdenR + (ifaceFineR + 0))) ≤ res₀)
    (hBreak :
      res₀ < floorR + (dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR +
        (obsBurdenR + (ifaceFineR + 0)) + κ * (1 / 8 : ℝ))) :
    ∃ u : Fin 3,
      let spec_fine := l2FlowSpec floorR lag dFastR dHoldR dSafeR dGateR renewSafeR
        obsBurdenR ifaceFineR (κ * rowDefect id refinedMicroKernel refinedMicroKernel u)
        hdFast hdHold hdGate hObs hIfaceFine
        (mul_nonneg hκ.le (tvDist_nonneg _ _))
      let spec_coarse := l2FlowSpec floorR lag dFastR dHoldR dSafeR dGateR renewSafeR
        obsBurdenR ifaceCoarseR (κ * rowDefect coarseProj32 refinedMicroKernel M u)
        hdFast hdHold hdGate hObs (le_trans hIfaceFine hIfaceLe)
        (mul_nonneg hκ.le (tvDist_nonneg _ _))
      (1 / 8 : ℝ) ≤ rowDefect coarseProj32 refinedMicroKernel M u ∧
      (1 - α) * (1 / 10 : ℝ) < rowDefect coarseProj32 refinedMicroKernel M u ∧
      rowDefect id refinedMicroKernel refinedMicroKernel u = 0 ∧
      (∀ o o', tvDist (refinedMicroKernel o) (refinedMicroKernel o') ≤ (1 / 2 : ℝ)) ∧
      Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_fine))
        (fun st => floorR ≤ st.res) ⟨f3_0, lag, res₀⟩ ∧
      scaleHoldTotalDraw spec_fine + ((lag - 1 : ℕ) : ℝ) * (dFastR - dHoldR) ≤
        scaleSteerTotalDraw spec_fine ∧
      ¬ (floorR + scaleHoldTotalDraw spec_coarse ≤ res₀) ∧
      ¬ (floorR ≤ (scaleFlowOrbit (scaleHoldStep spec_coarse) ⟨f3_0, lag, res₀⟩ lag).res) ∧
      ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_coarse))
        (fun st => floorR ≤ st.res) ⟨f3_0, lag, res₀⟩ := by
  have hMacro := refined_macro_kernel_certifies_viability
  obtain ⟨u, huWall, huAlpha⟩ := hMacro.2.2.1 M α hα
  have huZero : rowDefect id refinedMicroKernel refinedMicroKernel u = 0 := hMacro.2.2.2.1 u
  have hDobrushin := hMacro.2.2.2.2.1
  let spec_fine := l2FlowSpec floorR lag dFastR dHoldR dSafeR dGateR renewSafeR
    obsBurdenR ifaceFineR (κ * rowDefect id refinedMicroKernel refinedMicroKernel u)
    hdFast hdHold hdGate hObs hIfaceFine (mul_nonneg hκ.le (tvDist_nonneg _ _))
  let spec_coarse := l2FlowSpec floorR lag dFastR dHoldR dSafeR dGateR renewSafeR
    obsBurdenR ifaceCoarseR (κ * rowDefect coarseProj32 refinedMicroKernel M u)
    hdFast hdHold hdGate hObs (le_trans hIfaceFine hIfaceLe) (mul_nonneg hκ.le (tvDist_nonneg _ _))
  have hDistFineZero : κ * rowDefect id refinedMicroKernel refinedMicroKernel u = 0 := by
    rw [huZero, mul_zero]
  have hHeadSpecFine : spec_fine.scale.le
      (spec_fine.scale.add spec_fine.floor (scaleHoldTotalDraw spec_fine)) res₀ := by
    dsimp only [spec_fine, l2FlowSpec, UniversalKernel.realOrderedScale,
      scaleHoldTotalDraw, scaleTotalObsTerm]
    rw [hDistFineZero]
    linarith [hHeadFine]
  have hWid := scale_inhibitory_hold_widens_headroom spec_fine res₀ hLag hSafe hHeadSpecFine
  have hDelta : spec_fine.scale.le (spec_fine.scale.add spec_fine.dHold (dFastR - dHoldR)) spec_fine.dFast := by
    change dHoldR + (dFastR - dHoldR) ≤ dFastR
    linarith
  have hSave := hWid.2.2.1 (dFastR - dHoldR) hDelta
  have hObsMono : spec_fine.scale.le
      (spec_fine.scale.add (scaleTotalObsTerm spec_fine) (κ * (1 / 8 : ℝ)))
      (scaleTotalObsTerm spec_coarse) := by
    dsimp only [spec_fine, spec_coarse, l2FlowSpec, UniversalKernel.realOrderedScale,
      scaleTotalObsTerm]
    have hMul : κ * (1 / 8 : ℝ) ≤ κ * rowDefect coarseProj32 refinedMicroKernel M u :=
      mul_le_mul_of_nonneg_left huWall hκ.le
    rw [hDistFineZero]
    linarith
  have hNotBreak : ¬ spec_fine.scale.le
      (spec_fine.scale.add spec_fine.floor (spec_fine.scale.add (scaleHoldTotalDraw spec_fine) (κ * (1 / 8 : ℝ))))
      res₀ := by
    dsimp only [spec_fine, l2FlowSpec, UniversalKernel.realOrderedScale,
      scaleHoldTotalDraw, scaleTotalObsTerm]
    rw [hDistFineZero]
    linarith [hBreak]
  have hBrk := scale_disturbance_breaks_headroom spec_fine spec_coarse res₀ (κ * (1 / 8 : ℝ))
    hLag rfl rfl rfl rfl rfl rfl rfl hObsMono (l2FlowSpec_consumeRev spec_coarse rfl rfl) hNotBreak
  exact ⟨u, huWall, huAlpha, huZero, hDobrushin, hWid.1, hSave, hBrk.1, hBrk.2.1, hBrk.2.2⟩

theorem l2_parametric_ecology_and_fep_flow_bridge
    {U Act : Type} (S : Finset U) (q π lik : U → ℝ)
    (ifaceDraw : Partition U → Nat) (O_fine O_coarse : Partition U) (a : Act)
    (M : FinKernel (Fin 2) (Fin 2)) (α : ℝ) (hα : 0 ≤ α)
    (floorR res₀ : ℝ) (lag : ℕ)
    (dFastR dHoldR dSafeR dGateR renewSafeR κ : ℝ)
    (hπ : ∀ u ∈ S, 0 < π u) (hlik : ∀ u ∈ S, 0 ≤ lik u)
    (hsupp : ∀ u ∈ S, lik u = 0 → q u = 0)
    (hq : ∀ u ∈ S, 0 ≤ q u) (hq1 : ∑ u ∈ S, q u = 1)
    (hSumLe1 : ∑ u ∈ S, π u * lik u ≤ 1)
    (hIfaceLe : ifaceDraw O_fine ≤ ifaceDraw O_coarse)
    (hLag : 2 ≤ lag) (hdFast : 0 ≤ dFastR) (hdHold : 0 ≤ dHoldR)
    (hHoldLe : dHoldR ≤ dFastR) (hSafe : dSafeR ≤ renewSafeR) (hdGate : 0 ≤ dGateR)
    (hκ : 0 < κ)
    (hHeadFine :
      floorR + (dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR +
        (freeEnergy S q (fun u => π u * lik u) + (ifaceDraw O_fine : ℝ))) ≤ res₀)
    (hBreak :
      res₀ < floorR + (dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR +
        (freeEnergy S q (fun u => π u * lik u) + (ifaceDraw O_fine : ℝ)) +
        κ * (1 / 8 : ℝ))) :
    let loss : U → Act → ℝ := fun u _ => -Real.log (lik u)
    let p : U → ℝ := fun u => π u * lik u
    let renewal : ℝ := l2Burden S q π loss ifaceDraw O_fine a 1
    let eco_fine := l2EcologySpec floorR renewal (freeEnergy S q p) ((ifaceDraw O_fine : ℝ) + 0)
    ∃ u : Fin 3,
      let eco_coarse := l2EcologySpec floorR renewal (freeEnergy S q p)
        ((ifaceDraw O_coarse : ℝ) + κ * rowDefect coarseProj32 refinedMicroKernel M u)
      let spec_fine := l2FlowSpec floorR lag dFastR dHoldR dSafeR dGateR renewSafeR
        (freeEnergy S q p) (ifaceDraw O_fine : ℝ)
        (κ * rowDefect id refinedMicroKernel refinedMicroKernel u)
        hdFast hdHold hdGate (l2_fep_freeEnergy_nonneg S q π lik hπ hlik hsupp hq hq1 hSumLe1)
        (Nat.cast_nonneg _) (mul_nonneg hκ.le (tvDist_nonneg _ _))
      let spec_coarse := l2FlowSpec floorR lag dFastR dHoldR dSafeR dGateR renewSafeR
        (freeEnergy S q p) (ifaceDraw O_coarse : ℝ)
        (κ * rowDefect coarseProj32 refinedMicroKernel M u)
        hdFast hdHold hdGate (l2_fep_freeEnergy_nonneg S q π lik hπ hlik hsupp hq hq1 hSumLe1)
        (Nat.cast_nonneg _) (mul_nonneg hκ.le (tvDist_nonneg _ _))
      (floorR + l2Burden S q π loss ifaceDraw O_fine a 1 ≤ res₀ ↔
        divergence S q (posterior S p) ≤
          (res₀ - floorR - (ifaceDraw O_fine : ℝ)) + Real.log (∑ v ∈ S, p v)) ∧
      Viability.Kernel (ecologyProcess eco_fine) (fun r => floorR ≤ r) res₀ ∧
      ¬ Viability.Kernel (ecologyProcess eco_coarse) (fun r => floorR ≤ r) res₀ ∧
      (∃ t : Nat, ¬ (floorR ≤ ecologyOrbit eco_coarse res₀ t)) ∧
      (∀ o o', tvDist (refinedMicroKernel o) (refinedMicroKernel o') ≤ (1 / 2 : ℝ)) ∧
      Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_fine))
        (fun st => floorR ≤ st.res) ⟨f3_0, lag, res₀⟩ ∧
      scaleHoldTotalDraw spec_fine + ((lag - 1 : ℕ) : ℝ) * (dFastR - dHoldR) ≤
        scaleSteerTotalDraw spec_fine ∧
      ¬ (floorR + scaleHoldTotalDraw spec_coarse ≤ res₀) ∧
      ¬ (floorR ≤ (scaleFlowOrbit (scaleHoldStep spec_coarse) ⟨f3_0, lag, res₀⟩ lag).res) ∧
      ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_coarse))
        (fun st => floorR ≤ st.res) ⟨f3_0, lag, res₀⟩ := by
  intro loss p renewal eco_fine
  have hFep := variational_burden_freeEnergy_and_cone_iff S q π lik ifaceDraw O_fine a floorR res₀
    hπ hlik hsupp hq hq1
  have hObsNN : 0 ≤ freeEnergy S q p :=
    l2_fep_freeEnergy_nonneg S q π lik hπ hlik hsupp hq hq1 hSumLe1
  have hHeadFine0 :
      floorR + (dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR +
        (freeEnergy S q p + ((ifaceDraw O_fine : ℝ) + 0))) ≤ res₀ := by
    linarith [hHeadFine]
  have hBreak0 :
      res₀ < floorR + (dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR +
        (freeEnergy S q p + ((ifaceDraw O_fine : ℝ) + 0)) + κ * (1 / 8 : ℝ)) := by
    linarith [hBreak]
  obtain ⟨u, huWall, _, _, hDobrushin, hFineKern, hFineSave, hCoarseNotHead, hCoarseOrb, hCoarseKern⟩ :=
    l2_macro_refinement_flow_wall M α hα floorR res₀ lag dFastR dHoldR dSafeR dGateR renewSafeR
      (freeEnergy S q p) (ifaceDraw O_fine : ℝ) (ifaceDraw O_coarse : ℝ) κ
      hLag hdFast hdHold hHoldLe hSafe hdGate hObsNN (Nat.cast_nonneg _)
      (Nat.cast_le.mpr hIfaceLe) hκ hHeadFine0 hBreak0
  have hFloorLe : floorR ≤ res₀ := by
    have hNonnegRest : 0 ≤ dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR +
        (freeEnergy S q p + (ifaceDraw O_fine : ℝ)) := by
      have h1 : 0 ≤ ((lag - 1 : ℕ) : ℝ) * dHoldR := mul_nonneg (Nat.cast_nonneg _) hdHold
      have h2 : 0 ≤ (ifaceDraw O_fine : ℝ) := Nat.cast_nonneg _
      linarith
    linarith
  have hRenEq : renewal = freeEnergy S q p + (ifaceDraw O_fine : ℝ) := hFep.1
  have hEcoBal : eco_fine.scale.add eco_fine.metabDraw eco_fine.driftDraw ≤ eco_fine.renewal := by
    change freeEnergy S q p + ((ifaceDraw O_fine : ℝ) + 0) ≤ renewal
    linarith [hRenEq]
  have hEcoFine := scale_ecology_viable_kernel eco_fine res₀ hFloorLe hEcoBal
  let eco_coarse := l2EcologySpec floorR renewal (freeEnergy S q p)
    ((ifaceDraw O_coarse : ℝ) + κ * rowDefect coarseProj32 refinedMicroKernel M u)
  have hDrain : eco_coarse.scale.le (eco_coarse.scale.add eco_coarse.renewal (κ * (1 / 8 : ℝ)))
      (eco_coarse.scale.add eco_coarse.metabDraw eco_coarse.driftDraw) := by
    change renewal + κ * (1 / 8 : ℝ) ≤
      freeEnergy S q p + ((ifaceDraw O_coarse : ℝ) + κ * rowDefect coarseProj32 refinedMicroKernel M u)
    have hIf : (ifaceDraw O_fine : ℝ) ≤ (ifaceDraw O_coarse : ℝ) := Nat.cast_le.mpr hIfaceLe
    have hMul : κ * (1 / 8 : ℝ) ≤ κ * rowDefect coarseProj32 refinedMicroKernel M u :=
      mul_le_mul_of_nonneg_left huWall hκ.le
    linarith [hRenEq]
  have hPosDelta : ¬ eco_coarse.scale.le (κ * (1 / 8 : ℝ)) eco_coarse.scale.zero := by
    change ¬ (κ * (1 / 8 : ℝ) ≤ 0)
    linarith
  have hEcoBreach := scale_ecology_overload_breaches eco_coarse res₀ (κ * (1 / 8 : ℝ)) hPosDelta hDrain
  obtain ⟨nBreach, hnBreach⟩ := eco_coarse.archimedean_breach res₀ (κ * (1 / 8 : ℝ)) hPosDelta
  have hEcoWithin := scale_ecology_overload_breaches_within eco_coarse realLeBool realLeBool_iff
    res₀ (κ * (1 / 8 : ℝ)) nBreach hnBreach hDrain
  refine ⟨u, hFep.2.2.2.2.2, hEcoFine.1, hEcoBreach.2, ?_, hDobrushin,
    hFineKern, hFineSave, hCoarseNotHead, hCoarseOrb, hCoarseKern⟩
  obtain ⟨t, _, ht⟩ := hEcoWithin
  exact ⟨t, ht⟩

theorem l2_fep_coarse_blindness_vs_refined_flow_viability
    {U Act : Type} (S : Finset U) (q π lik : U → ℝ)
    (ifaceDraw : Partition U → Nat) (O : Partition U) (a : Act) (floorR resR : ℝ)
    (hπ : ∀ u ∈ S, 0 < π u) (hlik : ∀ u ∈ S, 0 ≤ lik u)
    (hsupp : ∀ u ∈ S, lik u = 0 → q u = 0)
    (hq : ∀ u ∈ S, 0 ≤ q u) (hq1 : ∑ u ∈ S, q u = 1) :
    (let loss : U → Act → ℝ := fun u _ => -Real.log (lik u)
     let p : U → ℝ := fun u => π u * lik u
     let cO : ℝ := (ifaceDraw O : ℝ)
     (l2Burden S q π loss ifaceDraw O a 1 = freeEnergy S q p + cO) ∧
     (floorR + l2Burden S q π loss ifaceDraw O a 1 ≤ resR ↔
       divergence S q (posterior S p) ≤ (resR - floorR - cO) + Real.log (∑ u ∈ S, p u))) ∧
    (∀ M : FinKernel (Fin 2) (Fin 2), ∀ α : ℝ, 0 ≤ α →
      ∃ u : Fin 3, (1 / 8 : ℝ) ≤ rowDefect coarseProj32 refinedMicroKernel M u ∧
        (1 - α) * (1 / 10 : ℝ) < rowDefect coarseProj32 refinedMicroKernel M u) ∧
    (∀ u : Fin 3, rowDefect id refinedMicroKernel refinedMicroKernel u = 0) ∧
    (∀ w₀ : Bool,
      Becoming.Viability.Kernel
        (closedLoopProcess twoWorldPlant twoWorldXs twoWorldActs twoWorldIface [twoWorldProbe] false)
        (fun st => twoWorldPlant.floor ≤ st.res)
        (initClosedState twoWorldO₀ w₀ 6)) ∧
    HoldKeepsFloorSteerFalls witnessFlowParams 7 ∧
    (∀ M : FinKernel (Fin 2) (Fin 2), ∀ α : ℝ, 0 ≤ α →
      ∃ u : Fin 3,
        let spec_fine := l2FlowSpec 1 3 3 1 1 1 1 0 0
          (8 * rowDefect id refinedMicroKernel refinedMicroKernel u)
          (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
          (mul_nonneg (by norm_num) (tvDist_nonneg _ _))
        let spec_coarse := l2FlowSpec 1 3 3 1 1 1 1 0 0
          (8 * rowDefect coarseProj32 refinedMicroKernel M u)
          (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
          (mul_nonneg (by norm_num) (tvDist_nonneg _ _))
        Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_fine))
          (fun st => (1 : ℝ) ≤ st.res) ⟨f3_0, 3, 7⟩ ∧
        scaleHoldTotalDraw spec_fine + ((3 - 1 : ℕ) : ℝ) * (3 - 1) ≤
          scaleSteerTotalDraw spec_fine ∧
        ¬ ((1 : ℝ) + scaleHoldTotalDraw spec_coarse ≤ 7) ∧
        ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_coarse))
          (fun st => (1 : ℝ) ≤ st.res) ⟨f3_0, 3, 7⟩) := by
  have hFep := variational_burden_freeEnergy_and_cone_iff S q π lik ifaceDraw O a floorR resR
    hπ hlik hsupp hq hq1
  have hMacro := refined_macro_kernel_certifies_viability
  have hTwoWorld := two_world_exteroceptive_wall
  refine ⟨⟨hFep.1, hFep.2.2.2.2.2⟩, hMacro.2.2.1, hMacro.2.2.2.1,
    fun w₀ => (hTwoWorld.2.2.2 w₀).1, holdKeepsFloorSteerFalls_witness, ?_⟩
  intro M α hα
  obtain ⟨u, _, _, _, _, hFineKern, hFineSave, hCoarseNotHead, _, hCoarseKern⟩ :=
    l2_macro_refinement_flow_wall M α hα 1 7 3 3 1 1 1 1 0 0 0 8
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  exact ⟨u, hFineKern, hFineSave, hCoarseNotHead, hCoarseKern⟩

/-! ## 2. Gap 3-L3: Parametric Subalgebra Flow & Non-Commuting cross-layer conjunction Wall -/

noncomputable def l3FlowSpec
    {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]
    (A : StarSubalgebra ℂ (Matrix n n ℂ))
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (M : Matrix n n ℂ) (compat : List (DensityState n)) (scaleDist : ℕ)
    (headroomVal : ℕ)
    (floorR : ℝ) (lag : ℕ) (dFastR dHoldR dSafeR dGateR renewSafeR : ℝ)
    (hdFast : 0 ≤ dFastR) (hdHold : 0 ≤ dHoldR) (hdGate : 0 ≤ dGateR) :
    OrderedFlowSpec ℝ :=
  l2FlowSpec floorR lag dFastR dHoldR dSafeR dGateR renewSafeR
    (headroomVal : ℝ) (Module.finrank ℂ A : ℝ) (maxDisturbDraw P hP M compat scaleDist : ℝ)
    hdFast hdHold hdGate (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem l3_commuting_widens_via_ordered_spec
    {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ]
    (A : StarSubalgebra ℂ (Matrix n n ℂ))
    (P : κ → Matrix n n ℂ) (hP : IsOrthoProjFamily P)
    (M : Matrix n n ℂ) (hM : QuantumOperatorLayer.IsHermitian M)
    (hComm : ∀ k, P k * M = M * P k)
    (compat : List (DensityState n)) (scaleDist headroomVal : ℕ)
    (floorR res₀ : ℝ) (lag : ℕ) (dFastR dHoldR dSafeR dGateR renewSafeR : ℝ)
    (hLag : 2 ≤ lag)
    (hdFast : 0 ≤ dFastR) (hdHold : 0 ≤ dHoldR) (_hHoldLe : dHoldR ≤ dFastR)
    (hSafe : dSafeR ≤ renewSafeR) (hdGate : 0 ≤ dGateR)
    (hHead :
      floorR + (dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR +
        ((headroomVal : ℝ) + (Module.finrank ℂ A : ℝ))) ≤ res₀) :
    let spec := l3FlowSpec A P hP M compat scaleDist headroomVal
      floorR lag dFastR dHoldR dSafeR dGateR renewSafeR hdFast hdHold hdGate
    maxDisturbDraw P hP M compat scaleDist = 0 ∧
    scaleTotalObsTerm spec = (headroomVal : ℝ) + (Module.finrank ℂ A : ℝ) ∧
    Viability.Kernel (scaleFlowProcess (scaleHoldStep spec))
      (fun st => floorR ≤ st.res) ⟨f3_0, lag, res₀⟩ ∧
    (∀ t : Nat, floorR ≤
      (scaleFlowOrbit (scaleHoldStep spec) ⟨f3_0, lag, res₀⟩ t).res) ∧
    scaleHoldTotalDraw spec + ((lag - 1 : ℕ) : ℝ) * (dFastR - dHoldR) ≤
      scaleSteerTotalDraw spec := by
  intro spec
  have hZero : maxDisturbDraw P hP M compat scaleDist = 0 :=
    maxDisturbDraw_eq_zero_of_commute P hP M hM hComm compat scaleDist
  have hObsEq : scaleTotalObsTerm spec = (headroomVal : ℝ) + (Module.finrank ℂ A : ℝ) := by
    change (headroomVal : ℝ) + ((Module.finrank ℂ A : ℝ) + (maxDisturbDraw P hP M compat scaleDist : ℝ)) =
      (headroomVal : ℝ) + (Module.finrank ℂ A : ℝ)
    rw [hZero]
    simp
  have hHeadSpec : spec.scale.le (spec.scale.add spec.floor (scaleHoldTotalDraw spec)) res₀ := by
    dsimp only [spec, l3FlowSpec, l2FlowSpec, UniversalKernel.realOrderedScale,
      scaleHoldTotalDraw, scaleTotalObsTerm]
    change floorR + (dFastR + (((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR) +
      scaleTotalObsTerm spec) ≤ res₀
    rw [hObsEq]
    linarith [hHead]
  have hWid := scale_inhibitory_hold_widens_headroom spec res₀ hLag hSafe hHeadSpec
  have hDelta : spec.scale.le (spec.scale.add spec.dHold (dFastR - dHoldR)) spec.dFast := by
    change dHoldR + (dFastR - dHoldR) ≤ dFastR
    linarith
  exact ⟨hZero, hObsEq, hWid.1, hWid.2.1, hWid.2.2.1 (dFastR - dHoldR) hDelta⟩

theorem l3_parametric_commuting_vs_pauli_wall
    (A_probe : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (compat : List (DensityState (Fin 2))) (hPlus : plusState ∈ compat)
    (scaleDist headroomVal : ℕ) (_hScale : 0 < scaleDist)
    (floorR res₀ : ℝ) (lag : ℕ) (dFastR dHoldR dSafeR dGateR renewSafeR : ℝ)
    (hLag : 2 ≤ lag) (hdFast : 0 ≤ dFastR) (hdHold : 0 ≤ dHoldR)
    (hHoldLe : dHoldR ≤ dFastR) (hSafe : dSafeR ≤ renewSafeR) (hdGate : 0 ≤ dGateR)
    (hHeadZ :
      floorR + (dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR +
        ((headroomVal : ℝ) + (Module.finrank ℂ A_probe : ℝ))) ≤ res₀)
    (hBreak :
      res₀ < floorR + (dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR +
        ((headroomVal : ℝ) + (Module.finrank ℂ A_probe : ℝ)) + (scaleDist : ℝ))) :
    let spec_Z := l3FlowSpec A_probe pauliZProj pauliZProj_isOrthoProjFamily pauliZ
      compat scaleDist headroomVal floorR lag dFastR dHoldR dSafeR dGateR renewSafeR hdFast hdHold hdGate
    let spec_X := l3FlowSpec A_probe pauliZProj pauliZProj_isOrthoProjFamily pauliX
      compat scaleDist headroomVal floorR lag dFastR dHoldR dSafeR dGateR renewSafeR hdFast hdHold hdGate
    maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliZ compat scaleDist = 0 ∧
    Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_Z))
      (fun st => floorR ≤ st.res) ⟨f3_0, lag, res₀⟩ ∧
    scaleHoldTotalDraw spec_Z + ((lag - 1 : ℕ) : ℝ) * (dFastR - dHoldR) ≤
      scaleSteerTotalDraw spec_Z ∧
    scaleDist ≤ maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scaleDist ∧
    ¬ (floorR + scaleHoldTotalDraw spec_X ≤ res₀) ∧
    ¬ (floorR ≤ (scaleFlowOrbit (scaleHoldStep spec_X) ⟨f3_0, lag, res₀⟩ lag).res) ∧
    ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_X))
      (fun st => floorR ≤ st.res) ⟨f3_0, lag, res₀⟩ ∧
    QuantumOperatorLayer.comm (pauliZProj true) pauliX ≠ 0 ∧
    QuantumOperatorLayer.comm pauliX pauliZ ≠ 0 ∧
    (¬ ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ ab, IsPosSemidef (G ab)) ∧
      G (true, true) + G (true, false) = projZ0 ∧
      G (false, true) + G (false, false) = projZ1 ∧
      G (true, true) + G (false, true) = projXPlus ∧
      G (true, false) + G (false, false) = projXMinus) := by
  intro spec_Z spec_X
  have hCommZ : ∀ b : Bool, pauliZProj b * pauliZ = pauliZ * pauliZProj b := by
    intro b
    cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauliZ, pauliZProj, projZ0, projZ1]
  have hZ := l3_commuting_widens_via_ordered_spec A_probe pauliZProj pauliZProj_isOrthoProjFamily
    pauliZ pauliZ_isHermitian hCommZ compat scaleDist headroomVal floorR res₀ lag
    dFastR dHoldR dSafeR dGateR renewSafeR hLag hdFast hdHold hHoldLe hSafe hdGate hHeadZ
  have hInc := incompatible_probe_raises_l3_burden A_probe (fun b => b) [plusState] (fun _ _ => 0)
    compat hPlus scaleDist
  have hObsMono : spec_Z.scale.le
      (spec_Z.scale.add (scaleTotalObsTerm spec_Z) (scaleDist : ℝ))
      (scaleTotalObsTerm spec_X) := by
    have hDistCast : (scaleDist : ℝ) ≤
        (maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scaleDist : ℝ) :=
      Nat.cast_le.mpr hInc.2.2.1
    dsimp only [spec_Z, spec_X, l3FlowSpec, l2FlowSpec, UniversalKernel.realOrderedScale,
      scaleTotalObsTerm]
    rw [hZ.1]
    simp only [Nat.cast_zero, add_zero]
    linarith
  have hNotBreak : ¬ spec_Z.scale.le
      (spec_Z.scale.add spec_Z.floor (spec_Z.scale.add (scaleHoldTotalDraw spec_Z) (scaleDist : ℝ)))
      res₀ := by
    dsimp only [spec_Z, l3FlowSpec, l2FlowSpec, UniversalKernel.realOrderedScale,
      scaleHoldTotalDraw, scaleTotalObsTerm]
    rw [hZ.1]
    simp only [Nat.cast_zero, add_zero]
    linarith [hBreak]
  have hScEq : spec_X.scale = spec_Z.scale := rfl
  have hFlEq : spec_X.floor = spec_Z.floor := rfl
  have hLgEq : spec_X.lag = spec_Z.lag := rfl
  have hDfEq : spec_X.dFast = spec_Z.dFast := rfl
  have hDhEq : spec_X.dHold = spec_Z.dHold := rfl
  have hDgEq : spec_X.dGate = spec_Z.dGate := rfl
  have hIaEq : spec_X.iterAdd = spec_Z.iterAdd := rfl
  have hBrk := scale_disturbance_breaks_headroom spec_Z spec_X res₀ (scaleDist : ℝ)
    hLag hScEq hFlEq hLgEq hDfEq hDhEq hDgEq hIaEq hObsMono
    (l2FlowSpec_consumeRev spec_X rfl rfl) hNotBreak
  have hCommZX : QuantumOperatorLayer.comm (pauliZProj true) pauliX ≠ 0 := by
    intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [QuantumOperatorLayer.comm, pauliZProj, projZ0, pauliX] at h01
  exact ⟨hZ.1, hZ.2.2.1, hZ.2.2.2.2, hInc.2.2.1, hBrk.1, hBrk.2.1, hBrk.2.2,
    hCommZX, pauli_xz_noncommuting, pauli_xz_no_joint_povm⟩

theorem l3_noncommuting_measurement_disturbs_commuting_widens
    {Rem : Type} (A_probe : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
    (resp : Bool → Rem) (states2 : List (DensityState (Fin 2)))
    (remDebit2 : DensityState (Fin 2) → Rem → ℕ)
    (compat2 : List (DensityState (Fin 2))) (hPlus : plusState ∈ compat2)
    (scale : ℕ) (hScale : 0 < scale) :
    (maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliZ compat2 scale = 0 ∧
     scale ≤ maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat2 scale ∧
     ExtLt
       (projMeasTotalBurden A_probe pauliZProj pauliZProj_isOrthoProjFamily resp states2 remDebit2
         pauliZ compat2 scale)
       (projMeasTotalBurden A_probe pauliZProj pauliZProj_isOrthoProjFamily resp states2 remDebit2
         pauliX compat2 scale)) ∧
    (let I : Unit → Type := fun _ => Unit
     let J : Unit → Type := fun _ => Bool
     let A₀ := localSubalgebra I J
     let B := drainWitnessOp I J () false true
     let A₁ := A₀ ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
     let rhoP := drainWitnessState I J () (Bool.noConfusion : false ≠ true)
     let rhoM := drainMinusState I J () (Bool.noConfusion : false ≠ true)
     let stQ := [rhoP, rhoM]
     let remQ := witnessRemDebit I J () false true 4
     let P₀ := centralProj I J
     let hP₀ := centralProj_isOrthoProjFamily I J
     let P₁ := witnessProjFamily I J () false true
     let hP₁ := witnessProjFamily_isOrthoProjFamily I J () (Bool.noConfusion : false ≠ true)
     subalgebraHeadroom (A₀ : Set _) stQ [false, true] remQ = .fin 4 ∧
     subalgebraHeadroom (A₁ : Set _) stQ [false, true] remQ = .fin 0 ∧
     ExtLt
       (projMeasTotalBurden A₁ P₁ hP₁ (fun b => !b) stQ remQ B stQ 1)
       (projMeasTotalBurden A₀ P₀ hP₀ (fun _ => false) stQ remQ B stQ 1)) ∧
    (let I : Unit → Type := fun _ => Unit
     let J : Unit → Type := fun _ => Bool
     let A₀ := localSubalgebra I J
     let B := drainWitnessOp I J () false true
     let A₁ := A₀ ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
     let rhoP := drainWitnessState I J () (Bool.noConfusion : false ≠ true)
     let rhoM := drainMinusState I J () (Bool.noConfusion : false ≠ true)
     let stQ := [rhoP, rhoM]
     let P₁ := witnessProjFamily I J () false true
     let hP₁ := witnessProjFamily_isOrthoProjFamily I J () (Bool.noConfusion : false ≠ true)
     let spec_wid := l3FlowSpec A₁ P₁ hP₁ B stQ 1 0 1 3 3 1 1 1 1
       (by norm_num) (by norm_num) (by norm_num)
     let resW : ℝ := 7 + (Module.finrank ℂ A₁ : ℝ)
     let resP : ℝ := 7 + (Module.finrank ℂ A_probe : ℝ)
     let spec_Z := l3FlowSpec A_probe pauliZProj pauliZProj_isOrthoProjFamily pauliZ
       compat2 scale 0 1 3 3 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
     let spec_X := l3FlowSpec A_probe pauliZProj pauliZProj_isOrthoProjFamily pauliX
       compat2 scale 0 1 3 3 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
     maxDisturbDraw P₁ hP₁ B stQ 1 = 0 ∧
     Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_wid))
       (fun st => (1 : ℝ) ≤ st.res) ⟨f3_0, 3, resW⟩ ∧
     Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_Z))
       (fun st => (1 : ℝ) ≤ st.res) ⟨f3_0, 3, resP⟩ ∧
     ¬ ((1 : ℝ) + scaleHoldTotalDraw spec_X ≤ resP) ∧
     ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_X))
       (fun st => (1 : ℝ) ≤ st.res) ⟨f3_0, 3, resP⟩ ∧
     QuantumOperatorLayer.comm (pauliZProj true) pauliX ≠ 0 ∧
     (¬ ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
       (∀ ab, IsPosSemidef (G ab)) ∧
       G (true, true) + G (true, false) = projZ0 ∧
       G (false, true) + G (false, false) = projZ1 ∧
       G (true, true) + G (false, true) = projXPlus ∧
       G (true, false) + G (false, false) = projXMinus)) := by
  have hInc := incompatible_probe_raises_l3_burden A_probe resp states2 remDebit2 compat2 hPlus scale
  have hWid := operational_widening_qubit_witness
  let I : Unit → Type := fun _ => Unit
  let J : Unit → Type := fun _ => Bool
  let A₀ := localSubalgebra I J
  let B := drainWitnessOp I J () false true
  let A₁ := A₀ ⊔ StarAlgebra.adjoin ℂ ({B} : Set _)
  let rhoP := drainWitnessState I J () (Bool.noConfusion : false ≠ true)
  let rhoM := drainMinusState I J () (Bool.noConfusion : false ≠ true)
  let stQ := [rhoP, rhoM]
  let P₁ := witnessProjFamily I J () false true
  let hP₁ := witnessProjFamily_isOrthoProjFamily I J () (Bool.noConfusion : false ≠ true)
  have hCommB : ∀ b : Bool, P₁ b * B = B * P₁ b :=
    witnessProjFamily_commutes_drainWitnessOp I J () false true
  have hBherm : QuantumOperatorLayer.IsHermitian B :=
    drainWitnessOp_isHermitian I J () false true
  have hWidSpec := l3_commuting_widens_via_ordered_spec A₁ P₁ hP₁ B hBherm hCommB stQ 1 0
    1 (7 + (Module.finrank ℂ A₁ : ℝ)) 3 3 1 1 1 1
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith)
  have hScalePosR : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hScale
  have hPauliWall := l3_parametric_commuting_vs_pauli_wall A_probe compat2 hPlus scale 0 hScale
    1 (7 + (Module.finrank ℂ A_probe : ℝ)) 3 3 1 1 1 1
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith [hScalePosR])
  exact ⟨⟨hInc.1, hInc.2.2.1, hInc.2.2.2.2.2 hScale⟩, ⟨hWid.1, hWid.2.1, hWid.2.2.1⟩,
    ⟨hWidSpec.1, hWidSpec.2.2.1, hPauliWall.2.1, hPauliWall.2.2.2.2.1,
      hPauliWall.2.2.2.2.2.2.1, hPauliWall.2.2.2.2.2.2.2.1, hPauliWall.2.2.2.2.2.2.2.2.2⟩⟩

/-! ## 3. Gap 5: `CF2` False-Alarm Precision-Gated Hold Tradeoff in `L2` over `ℝ` -/

noncomputable def bernoulliProb (T_pre : ℕ) (p : ℝ) (w : Fin T_pre → Bool) : ℝ :=
  ∏ i : Fin T_pre, if w i then p else 1 - p

theorem bernoulliProb_nonneg (T_pre : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (w : Fin T_pre → Bool) : 0 ≤ bernoulliProb T_pre p w :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

theorem sum_bernoulliProb_eq_one (T_pre : ℕ) (p : ℝ) :
    ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w = 1 := by
  let g : Fin T_pre → Bool → ℝ := fun _ b => if b then p else 1 - p
  have hEq : (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w) =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin T_pre => (Finset.univ : Finset Bool)),
        ∏ i : Fin T_pre, g i (w i) := by
    rw [Fintype.piFinset_univ]
    rfl
  rw [hEq, Finset.sum_prod_piFinset]
  simp [g]

theorem bernoulliProb_single_marginal (T_pre : ℕ) (p : ℝ) (t : Fin T_pre) :
    ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * (if w t then (1 : ℝ) else 0) = p := by
  let g : Fin T_pre → Bool → ℝ := fun i b =>
    (if b then p else 1 - p) * (if i = t then (if b then (1 : ℝ) else 0) else 1)
  have hProd : ∀ w : Fin T_pre → Bool,
      bernoulliProb T_pre p w * (if w t then (1 : ℝ) else 0) = ∏ i : Fin T_pre, g i (w i) := by
    intro w
    unfold bernoulliProb
    simp only [g, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  simp_rw [hProd]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  have hCol : ∀ i : Fin T_pre, ∑ b : Bool, g i b = if i = t then p else 1 := by
    intro i
    by_cases h : i = t <;> simp [g, h]
  simp_rw [hCol, Finset.prod_ite_eq', Finset.mem_univ, if_true]

theorem bernoulliProb_pair_marginal (T_pre : ℕ) (p : ℝ) {t₁ t₂ : Fin T_pre} (hne : t₁ ≠ t₂) :
    ∑ w : Fin T_pre → Bool,
      bernoulliProb T_pre p w * (if w t₁ && w t₂ then (1 : ℝ) else 0) = p ^ 2 := by
  let g : Fin T_pre → Bool → ℝ := fun i b =>
    (if b then p else 1 - p) * (if i = t₁ ∨ i = t₂ then (if b then (1 : ℝ) else 0) else 1)
  have hProdMask : ∀ w : Fin T_pre → Bool,
      (∏ i : Fin T_pre, (if i = t₁ ∨ i = t₂ then (if w i then (1 : ℝ) else 0) else 1)) =
        if w t₁ && w t₂ then (1 : ℝ) else 0 := by
    intro w
    rw [← Finset.mul_prod_erase Finset.univ
      (fun i => if i = t₁ ∨ i = t₂ then (if w i then (1 : ℝ) else 0) else 1) (Finset.mem_univ t₁)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase t₁)
      (fun i => if i = t₁ ∨ i = t₂ then (if w i then (1 : ℝ) else 0) else 1)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩)]
    have hRest :
        (∏ x ∈ (Finset.univ.erase t₁).erase t₂,
          if x = t₁ ∨ x = t₂ then (if w x then (1 : ℝ) else 0) else 1) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      have hx2 : x ≠ t₂ := (Finset.mem_erase.mp hx).1
      have hx1 : x ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      simp [hx1, hx2]
    rw [hRest, mul_one]
    simp only [true_or, or_true, if_true]
    cases w t₁ <;> cases w t₂ <;> simp
  have hProd : ∀ w : Fin T_pre → Bool,
      bernoulliProb T_pre p w * (if w t₁ && w t₂ then (1 : ℝ) else 0) =
        ∏ i : Fin T_pre, g i (w i) := by
    intro w
    unfold bernoulliProb
    simp only [g, Finset.prod_mul_distrib, hProdMask w]
  simp_rw [hProd]
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  have hCol : ∀ i : Fin T_pre, ∑ b : Bool, g i b = if i = t₁ ∨ i = t₂ then p else 1 := by
    intro i
    by_cases h1 : i = t₁
    · simp [g, h1]
    · by_cases h2 : i = t₂
      · simp [g, h2]
      · simp [g, h1, h2]
  simp_rw [hCol]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => if i = t₁ ∨ i = t₂ then p else 1) (Finset.mem_univ t₁)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase t₁)
    (fun i => if i = t₁ ∨ i = t₂ then p else 1)
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ t₂⟩)]
  have hRest :
      (∏ x ∈ (Finset.univ.erase t₁).erase t₂,
        if x = t₁ ∨ x = t₂ then p else 1) = 1 := by
    refine Finset.prod_eq_one fun x hx => ?_
    have hx2 : x ≠ t₂ := (Finset.mem_erase.mp hx).1
    have hx1 : x ≠ t₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    simp [hx1, hx2]
  rw [hRest, mul_one]
  simp only [true_or, or_true, if_true]
  ring

noncomputable def preHoldDraw_1tick (T_pre : ℕ) (dHoldR : ℝ) (w : Fin T_pre → Bool) : ℝ :=
  (∑ t : Fin T_pre, if w t then (1 : ℝ) else 0) * dHoldR

def cf2Fst (T_pre : ℕ) (i : Fin (T_pre - 1)) : Fin T_pre :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le T_pre 1)⟩

def cf2Snd (T_pre : ℕ) (i : Fin (T_pre - 1)) : Fin T_pre :=
  ⟨i.val + 1, by omega⟩

theorem cf2Fst_ne_cf2Snd (T_pre : ℕ) (i : Fin (T_pre - 1)) :
    cf2Fst T_pre i ≠ cf2Snd T_pre i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cf2Fst, cf2Snd] at hv
  omega

noncomputable def preHoldDraw_2tick (T_pre : ℕ) (dHoldR : ℝ) (w : Fin T_pre → Bool) : ℝ :=
  (∑ i : Fin (T_pre - 1), if w (cf2Fst T_pre i) && w (cf2Snd T_pre i) then (1 : ℝ) else 0) * dHoldR

def resetConfirmCount : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, w =>
    if w 0 then
      if w 1 then 1 + resetConfirmCount n (fun i => w i.succ.succ)
      else resetConfirmCount n (fun i => w i.succ.succ)
    else resetConfirmCount (n + 1) (fun i => w i.succ)

noncomputable def preHoldDraw_2tick_reset (T_pre : ℕ) (dHoldR : ℝ) (w : Fin T_pre → Bool) : ℝ :=
  (resetConfirmCount T_pre w : ℝ) * dHoldR

def expectedResetCount : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, p => (1 - p) * expectedResetCount (n + 1) p + p * expectedResetCount n p + p ^ 2

theorem expectedResetCount_succ_succ (n : ℕ) (p : ℝ) :
    expectedResetCount (n + 2) p =
      (1 - p) * expectedResetCount (n + 1) p + p * expectedResetCount n p + p ^ 2 := rfl

theorem bernoulliProb_succ_eq (n : ℕ) (p : ℝ) (w : Fin (n + 1) → Bool) :
    bernoulliProb (n + 1) p w =
      (if w 0 then p else 1 - p) * bernoulliProb n p (fun i => w i.succ) := by
  unfold bernoulliProb
  exact Fin.prod_univ_succ (fun i => if w i then p else 1 - p)

theorem sum_fin_succ_bool {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ w : Fin (n + 1) → Bool, f w =
      (∑ w' : Fin n → Bool, f (Fin.cons (α := fun _ => Bool) true w')) +
      (∑ w' : Fin n → Bool, f (Fin.cons (α := fun _ => Bool) false w')) := by
  have hEq : (∑ w : Fin (n + 1) → Bool, f w) =
      ∑ x : Bool × (Fin n → Bool), f (Fin.cons (α := fun _ => Bool) x.1 x.2) := by
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ => Bool)).symm
      (fun w => f w) (fun x => f (Fin.cons (α := fun _ => Bool) x.1 x.2)) ?_
    intro w
    change f w = f (Fin.cons (α := fun _ => Bool) (w 0) (fun i => w i.succ))
    have hCons : Fin.cons (α := fun _ => Bool) (w 0) (fun i => w i.succ) = w := by
      ext i
      cases i using Fin.cases with
      | zero => exact Fin.cons_zero _ _
      | succ j => exact Fin.cons_succ _ _ j
    rw [hCons]
  rw [hEq, Fintype.sum_prod_type, Fintype.sum_bool]

theorem expected_resetConfirmCount (p : ℝ) :
    ∀ n : ℕ,
      (∑ w : Fin n → Bool, bernoulliProb n p w * (resetConfirmCount n w : ℝ)) =
        expectedResetCount n p
  | 0 => by simp [resetConfirmCount, expectedResetCount]
  | 1 => by simp [resetConfirmCount, expectedResetCount]
  | n + 2 => by
    have ih1 := expected_resetConfirmCount p (n + 1)
    have ih0 := expected_resetConfirmCount p n
    have hSum1 :
        ∑ w' : Fin (n + 1) → Bool,
          bernoulliProb (n + 2) p (Fin.cons (α := fun _ => Bool) true w') *
            (resetConfirmCount (n + 2) (Fin.cons (α := fun _ => Bool) true w') : ℝ) =
        p * (p * (1 + expectedResetCount n p) + (1 - p) * expectedResetCount n p) := by
      have hTerm : ∀ w' : Fin (n + 1) → Bool,
          bernoulliProb (n + 2) p (Fin.cons (α := fun _ => Bool) true w') *
            (resetConfirmCount (n + 2) (Fin.cons (α := fun _ => Bool) true w') : ℝ) =
          p * (bernoulliProb (n + 1) p w' *
            (if w' 0 then 1 + (resetConfirmCount n (fun i => w' i.succ) : ℝ)
             else (resetConfirmCount n (fun i => w' i.succ) : ℝ))) := by
        intro w'
        rw [bernoulliProb_succ_eq (n + 1) p (Fin.cons (α := fun _ => Bool) true w')]
        have h0 : Fin.cons (α := fun _ => Bool) true w' (0 : Fin (n + 2)) = true :=
          Fin.cons_zero _ _
        have h1 : Fin.cons (α := fun _ => Bool) true w' (1 : Fin (n + 2)) = w' 0 :=
          Fin.cons_succ _ _ 0
        have hSucc : (fun i : Fin (n + 1) =>
            Fin.cons (α := fun _ => Bool) true w' i.succ) = w' := by
          ext i; exact Fin.cons_succ _ _ i
        have hSucc2 : (fun i : Fin n =>
            Fin.cons (α := fun _ => Bool) true w' i.succ.succ) = (fun i => w' i.succ) := by
          ext i; exact Fin.cons_succ _ _ i.succ
        rw [hSucc]
        simp only [resetConfirmCount, h0, h1, hSucc2, if_true]
        cases w' 0 <;> simp [Nat.cast_add, Nat.cast_one] <;> ring
      simp_rw [hTerm, ← Finset.mul_sum]
      congr 1
      rw [sum_fin_succ_bool]
      have hT : ∀ w'' : Fin n → Bool,
          bernoulliProb (n + 1) p (Fin.cons (α := fun _ => Bool) true w'') *
            (if Fin.cons (α := fun _ => Bool) true w'' (0 : Fin (n + 1)) then
               1 + (resetConfirmCount n (fun i => Fin.cons (α := fun _ => Bool) true w'' i.succ) : ℝ)
             else (resetConfirmCount n (fun i => Fin.cons (α := fun _ => Bool) true w'' i.succ) : ℝ)) =
          p * (bernoulliProb n p w'' * (1 + (resetConfirmCount n w'' : ℝ))) := by
        intro w''
        rw [bernoulliProb_succ_eq n p (Fin.cons (α := fun _ => Bool) true w'')]
        have h0 : Fin.cons (α := fun _ => Bool) true w'' (0 : Fin (n + 1)) = true :=
          Fin.cons_zero _ _
        have hSucc : (fun i : Fin n =>
            Fin.cons (α := fun _ => Bool) true w'' i.succ) = w'' := by
          ext i; exact Fin.cons_succ _ _ i
        rw [h0, hSucc]
        simp only [if_true]
        ring
      have hF : ∀ w'' : Fin n → Bool,
          bernoulliProb (n + 1) p (Fin.cons (α := fun _ => Bool) false w'') *
            (if Fin.cons (α := fun _ => Bool) false w'' (0 : Fin (n + 1)) then
               1 + (resetConfirmCount n (fun i => Fin.cons (α := fun _ => Bool) false w'' i.succ) : ℝ)
             else (resetConfirmCount n (fun i => Fin.cons (α := fun _ => Bool) false w'' i.succ) : ℝ)) =
          (1 - p) * (bernoulliProb n p w'' * (resetConfirmCount n w'' : ℝ)) := by
        intro w''
        rw [bernoulliProb_succ_eq n p (Fin.cons (α := fun _ => Bool) false w'')]
        have h0 : Fin.cons (α := fun _ => Bool) false w'' (0 : Fin (n + 1)) = false :=
          Fin.cons_zero _ _
        have hSucc : (fun i : Fin n =>
            Fin.cons (α := fun _ => Bool) false w'' i.succ) = w'' := by
          ext i; exact Fin.cons_succ _ _ i
        rw [h0, hSucc]
        simp only [Bool.false_eq_true, if_false]
        ring
      simp_rw [hT, hF, ← Finset.mul_sum, mul_add, mul_one, Finset.sum_add_distrib,
        sum_bernoulliProb_eq_one n p, ih0]
      ring
    have hSum0 :
        ∑ w' : Fin (n + 1) → Bool,
          bernoulliProb (n + 2) p (Fin.cons (α := fun _ => Bool) false w') *
            (resetConfirmCount (n + 2) (Fin.cons (α := fun _ => Bool) false w') : ℝ) =
        (1 - p) * expectedResetCount (n + 1) p := by
      have hTerm : ∀ w' : Fin (n + 1) → Bool,
          bernoulliProb (n + 2) p (Fin.cons (α := fun _ => Bool) false w') *
            (resetConfirmCount (n + 2) (Fin.cons (α := fun _ => Bool) false w') : ℝ) =
          (1 - p) * (bernoulliProb (n + 1) p w' * (resetConfirmCount (n + 1) w' : ℝ)) := by
        intro w'
        rw [bernoulliProb_succ_eq (n + 1) p (Fin.cons (α := fun _ => Bool) false w')]
        dsimp only [resetConfirmCount]
        have h0 : Fin.cons (α := fun _ => Bool) false w' (0 : Fin (n + 2)) = false :=
          Fin.cons_zero _ _
        have hSucc : (fun i : Fin (n + 1) =>
            Fin.cons (α := fun _ => Bool) false w' i.succ) = w' := by
          ext i; exact Fin.cons_succ _ _ i
        rw [h0, hSucc]
        simp only [Bool.false_eq_true, if_false]
        ring
      simp_rw [hTerm, ← Finset.mul_sum, ih1]
    rw [sum_fin_succ_bool, hSum1, hSum0, expectedResetCount_succ_succ]
    ring

theorem expected_preHoldDraw_2tick_reset (T_pre : ℕ) (p dHoldR : ℝ) :
    ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick_reset T_pre dHoldR w =
      expectedResetCount T_pre p * dHoldR := by
  unfold preHoldDraw_2tick_reset
  simp_rw [← mul_assoc, ← Finset.sum_mul, expected_resetConfirmCount p T_pre]

theorem expected_preHoldDraw_1tick (T_pre : ℕ) (p dHoldR : ℝ) :
    ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w =
      (T_pre : ℝ) * p * dHoldR := by
  simp only [preHoldDraw_1tick, ← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [bernoulliProb_single_marginal]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem expected_preHoldDraw_2tick (T_pre : ℕ) (p dHoldR : ℝ) :
    ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w =
      ((T_pre - 1 : ℕ) : ℝ) * p ^ 2 * dHoldR := by
  simp only [preHoldDraw_2tick, ← mul_assoc, ← Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hPair : ∀ i : Fin (T_pre - 1),
      ∑ w : Fin T_pre → Bool,
        bernoulliProb T_pre p w * (if w (cf2Fst T_pre i) && w (cf2Snd T_pre i) then (1 : ℝ) else 0) =
      p ^ 2 :=
    fun i => bernoulliProb_pair_marginal T_pre p (cf2Fst_ne_cf2Snd T_pre i)
  simp_rw [hPair]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem expected_preHoldDraw_2tick_le (T_pre : ℕ) (p dHoldR : ℝ) (hdHold : 0 ≤ dHoldR) :
    ((T_pre - 1 : ℕ) : ℝ) * p ^ 2 * dHoldR ≤ (T_pre : ℝ) * p ^ 2 * dHoldR := by
  have hSub : ((T_pre - 1 : ℕ) : ℝ) ≤ (T_pre : ℝ) := Nat.cast_le.mpr (Nat.sub_le T_pre 1)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hSub (sq_nonneg p)) hdHold

theorem expected_preHoldDraw_2tick_lt_1tick (T_pre : ℕ) (p dHoldR : ℝ)
    (hT : 1 ≤ T_pre) (hp0 : 0 < p) (hp1 : p < 1) (hdHold : 0 < dHoldR) :
    ((T_pre - 1 : ℕ) : ℝ) * p ^ 2 * dHoldR < (T_pre : ℝ) * p * dHoldR := by
  have hSq : p ^ 2 < p := by nlinarith
  have hTPos : (0 : ℝ) < (T_pre : ℝ) := Nat.cast_pos.mpr hT
  have hStrict : (T_pre : ℝ) * p ^ 2 * dHoldR < (T_pre : ℝ) * p * dHoldR :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hSq hTPos) hdHold
  exact lt_of_le_of_lt (expected_preHoldDraw_2tick_le T_pre p dHoldR hdHold.le) hStrict

noncomputable def hazardHoldDraw_1tick (lag : ℕ) (dFastR dHoldR dGateR : ℝ) : ℝ :=
  dFastR + ((lag - 1 : ℕ) : ℝ) * dHoldR + dGateR

noncomputable def hazardHoldDraw_2tick (lag : ℕ) (dFastR dHoldR dGateR : ℝ) : ℝ :=
  (min lag 2 : ℝ) * dFastR + ((lag - min lag 2 : ℕ) : ℝ) * dHoldR + dGateR

theorem hazardHoldDraw_2tick_eq (lag : ℕ) (dFastR dHoldR dGateR : ℝ) (hLag : 2 ≤ lag) :
    hazardHoldDraw_2tick lag dFastR dHoldR dGateR =
      hazardHoldDraw_1tick lag dFastR dHoldR dGateR + (dFastR - dHoldR) := by
  unfold hazardHoldDraw_2tick hazardHoldDraw_1tick
  have hMinNat : min lag 2 = 2 := min_eq_right hLag
  have hMinReal : min (lag : ℝ) 2 = 2 := min_eq_right (by exact_mod_cast hLag)
  have hLag1 : ((lag - 1 : ℕ) : ℝ) = ((lag - 2 : ℕ) : ℝ) + 1 := by
    have hNat : lag - 1 = (lag - 2) + 1 := by omega
    rw [hNat]
    push_cast
    ring
  rw [hMinNat, hMinReal, hLag1]
  ring

theorem cf2_precision_agility_tradeoff_l2
    (T_pre lag : ℕ) (p dFastR dHoldR dGateR floorR resR : ℝ) :
    ((0 ≤ p → p ≤ 1 →
        (∀ w : Fin T_pre → Bool, 0 ≤ bernoulliProb T_pre p w) ∧
        ∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w = 1) ∧
      (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w =
        (T_pre : ℝ) * p * dHoldR) ∧
      (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w =
        ((T_pre - 1 : ℕ) : ℝ) * p ^ 2 * dHoldR) ∧
      (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick_reset T_pre dHoldR w =
        expectedResetCount T_pre p * dHoldR) ∧
      (1 ≤ T_pre → 0 < p → p < 1 → 0 < dHoldR → 2 ≤ lag →
        dFastR - dHoldR < ((T_pre : ℝ) * p - ((T_pre - 1 : ℕ) : ℝ) * p ^ 2) * dHoldR →
        floorR +
          (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w +
            hazardHoldDraw_2tick lag dFastR dHoldR dGateR) <
        floorR +
          (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w +
            hazardHoldDraw_1tick lag dFastR dHoldR dGateR)) ∧
      ((8 : ℝ) < 1 + (∑ w : Fin 6 → Bool, bernoulliProb 6 (9 / 20 : ℝ) w * preHoldDraw_1tick 6 1 w +
          hazardHoldDraw_1tick 3 3 1 1) ∧
        (∑ w : Fin 6 → Bool, bernoulliProb 6 (9 / 20 : ℝ) w * preHoldDraw_2tick 6 1 w) <
          (∑ w : Fin 6 → Bool, bernoulliProb 6 (9 / 20 : ℝ) w * preHoldDraw_1tick 6 1 w) ∧
        (12 : ℝ) < 1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_1tick 12 1 w +
          hazardHoldDraw_1tick 4 3 1 1) ∧
        1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_2tick 12 1 w +
          hazardHoldDraw_2tick 4 3 1 1) ≤ (13 : ℝ) ∧
        1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_2tick 12 1 w +
          hazardHoldDraw_2tick 4 3 1 1) <
          1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_1tick 12 1 w +
            hazardHoldDraw_1tick 4 3 1 1) ∧
        1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_2tick_reset 12 1 w +
          hazardHoldDraw_2tick 4 3 1 1) ≤ (12 : ℝ))) ∧
    ((0 < dFastR - dHoldR →
        hazardHoldDraw_2tick 2 dFastR dHoldR dGateR = 2 * dFastR + dGateR ∧
        hazardHoldDraw_1tick 2 dFastR dHoldR dGateR = dFastR + dHoldR + dGateR ∧
        hazardHoldDraw_1tick 2 dFastR dHoldR dGateR < hazardHoldDraw_2tick 2 dFastR dHoldR dGateR ∧
        (let resBurst := floorR + dFastR + dHoldR + dGateR
         floorR + hazardHoldDraw_1tick 2 dFastR dHoldR dGateR ≤ resBurst ∧
         resBurst < floorR + hazardHoldDraw_2tick 2 dFastR dHoldR dGateR)) ∧
      ((1 : ℝ) + hazardHoldDraw_1tick 2 3 1 1 ≤ (6 : ℝ) ∧
        (6 : ℝ) < 1 + hazardHoldDraw_2tick 2 3 1 1)) ∧
    (2 ≤ lag →
      ((floorR +
          (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w +
            hazardHoldDraw_2tick lag dFastR dHoldR dGateR) ≤ resR ∧
        resR < floorR +
          (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w +
            hazardHoldDraw_1tick lag dFastR dHoldR dGateR)) ↔
       (((T_pre - 1 : ℕ) : ℝ) * p ^ 2 * dHoldR + (dFastR - dHoldR) ≤
          resR - (floorR + hazardHoldDraw_1tick lag dFastR dHoldR dGateR) ∧
        resR - (floorR + hazardHoldDraw_1tick lag dFastR dHoldR dGateR) <
          (T_pre : ℝ) * p * dHoldR))) := by
  refine ⟨⟨?_, expected_preHoldDraw_1tick T_pre p dHoldR,
    expected_preHoldDraw_2tick T_pre p dHoldR,
    expected_preHoldDraw_2tick_reset T_pre p dHoldR, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro hp0 hp1
    exact ⟨bernoulliProb_nonneg T_pre p hp0 hp1, sum_bernoulliProb_eq_one T_pre p⟩
  · intro _ _ _ _ hLag hGap
    rw [expected_preHoldDraw_2tick, expected_preHoldDraw_1tick,
      hazardHoldDraw_2tick_eq lag dFastR dHoldR dGateR hLag]
    linarith [hGap]
  · rw [expected_preHoldDraw_1tick, expected_preHoldDraw_2tick,
      expected_preHoldDraw_1tick, expected_preHoldDraw_2tick,
      expected_preHoldDraw_2tick_reset]
    unfold hazardHoldDraw_1tick hazardHoldDraw_2tick
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
    norm_num [expectedResetCount]
  · intro hGap
    have h2 : hazardHoldDraw_2tick 2 dFastR dHoldR dGateR = 2 * dFastR + dGateR := by
      unfold hazardHoldDraw_2tick
      norm_num
    have h1 : hazardHoldDraw_1tick 2 dFastR dHoldR dGateR = dFastR + dHoldR + dGateR := by
      unfold hazardHoldDraw_1tick
      norm_num
    refine ⟨h2, h1, by linarith, ?_⟩
    intro resBurst
    exact ⟨by linarith, by linarith⟩
  · unfold hazardHoldDraw_1tick hazardHoldDraw_2tick
    exact ⟨by norm_num, by norm_num⟩
  · intro hLag
    rw [expected_preHoldDraw_2tick, expected_preHoldDraw_1tick,
      hazardHoldDraw_2tick_eq lag dFastR dHoldR dGateR hLag]
    constructor <;> rintro ⟨hL, hR⟩ <;> exact ⟨by linarith, by linarith⟩

theorem l2_stochastic_hold_precision_calibration_iff
    (floorR resR T_pre fpr fnr lagR dFastR dHoldR dGateR : ℝ) :
    let baseHoldDraw : ℝ := dFastR + (lagR - 1) * dHoldR + dGateR
    let expectedDraw : ℝ :=
      T_pre * fpr * dHoldR +
        ((1 - fnr) * baseHoldDraw + fnr * (lagR * dFastR + dGateR))
    (expectedDraw =
      baseHoldDraw + T_pre * fpr * dHoldR + fnr * (lagR - 1) * (dFastR - dHoldR)) ∧
    (floorR + expectedDraw ≤ resR ↔
      T_pre * fpr * dHoldR + fnr * (lagR - 1) * (dFastR - dHoldR) ≤
        resR - (floorR + baseHoldDraw)) ∧
    (fnr = 0 → resR - (floorR + baseHoldDraw) < T_pre * fpr * dHoldR →
      resR < floorR + expectedDraw) ∧
    (fpr = 0 → resR - (floorR + baseHoldDraw) < fnr * (lagR - 1) * (dFastR - dHoldR) →
      resR < floorR + expectedDraw) ∧
    ((8 : ℝ) < 1 + (6 * (9 / 20 : ℝ) * 1 + (3 + (3 - 1) * 1 + 1)) ∧
     1 + (6 * (1 / 6 : ℝ) * 1 + (3 + (3 - 1) * 1 + 1)) = (8 : ℝ) ∧
     1 + (6 * (11 / 20 : ℝ) * ((9 / 20 : ℝ) ^ 2) * 1 + (3 + (3 - 1) * 1 + 1)) ≤ (8 : ℝ)) := by
  intro baseHoldDraw expectedDraw
  have hId : expectedDraw =
      baseHoldDraw + T_pre * fpr * dHoldR + fnr * (lagR - 1) * (dFastR - dHoldR) := by
    dsimp only [expectedDraw, baseHoldDraw]
    ring
  refine ⟨hId, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro h <;> linarith [hId]
  · intro hFnr hExc
    have hZero : fnr * (lagR - 1) * (dFastR - dHoldR) = 0 := by rw [hFnr]; ring
    linarith [hId, hZero, hExc]
  · intro hFpr hExc
    have hZero : T_pre * fpr * dHoldR = 0 := by rw [hFpr]; ring
    linarith [hId, hZero, hExc]
  · refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem cf2_calibration_iff_alignment
    (T_pre lag : ℕ) (p dFastR dHoldR dGateR floorR resR : ℝ)
    (hLag1 : 1 ≤ lag) (hLag2 : 2 ≤ lag) :
    (let base1 : ℝ := dFastR + ((lag : ℝ) - 1) * dHoldR + dGateR
     let exp1 : ℝ :=
       (T_pre : ℝ) * p * dHoldR +
         ((1 - (0 : ℝ)) * base1 + (0 : ℝ) * ((lag : ℝ) * dFastR + dGateR))
     exp1 =
       (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w) +
         hazardHoldDraw_1tick lag dFastR dHoldR dGateR ∧
     (floorR + exp1 ≤ resR ↔
       (T_pre : ℝ) * p * dHoldR ≤ resR - (floorR + hazardHoldDraw_1tick lag dFastR dHoldR dGateR))) ∧
    (let base2 : ℝ := dFastR + ((lag : ℝ) - 1) * dHoldR + dGateR
     let fnr2 : ℝ := 1 / ((lag : ℝ) - 1)
     let exp2 : ℝ :=
       ((T_pre - 1 : ℕ) : ℝ) * (p ^ 2) * dHoldR +
         ((1 - fnr2) * base2 + fnr2 * ((lag : ℝ) * dFastR + dGateR))
     exp2 =
       (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w) +
         hazardHoldDraw_2tick lag dFastR dHoldR dGateR ∧
     (floorR + exp2 ≤ resR ↔
       ((T_pre - 1 : ℕ) : ℝ) * (p ^ 2) * dHoldR + (dFastR - dHoldR) ≤
         resR - (floorR + hazardHoldDraw_1tick lag dFastR dHoldR dGateR))) := by
  have hLag1Cast : ((lag - 1 : ℕ) : ℝ) = (lag : ℝ) - 1 := by
    rw [Nat.cast_sub hLag1, Nat.cast_one]
  have hLagPos : (0 : ℝ) < (lag : ℝ) - 1 := by
    have hGe : (2 : ℝ) ≤ (lag : ℝ) := by exact_mod_cast hLag2
    linarith
  have hCal1 := l2_stochastic_hold_precision_calibration_iff
    floorR resR T_pre p 0 lag dFastR dHoldR dGateR
  have hCal2 := l2_stochastic_hold_precision_calibration_iff
    floorR resR ((T_pre - 1 : ℕ) : ℝ) (p ^ 2) (1 / ((lag : ℝ) - 1)) lag dFastR dHoldR dGateR
  refine ⟨?_, ?_⟩
  · intro base1 exp1
    have hHazard1 : base1 = hazardHoldDraw_1tick lag dFastR dHoldR dGateR := by
      unfold hazardHoldDraw_1tick
      dsimp only [base1]
      rw [hLag1Cast]
    have hExp1 : exp1 =
        (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_1tick T_pre dHoldR w) +
          hazardHoldDraw_1tick lag dFastR dHoldR dGateR := by
      rw [expected_preHoldDraw_1tick, ← hHazard1]
      dsimp only [exp1]
      ring
    refine ⟨hExp1, ?_⟩
    have hIff := hCal1.2.1
    rw [← hHazard1]
    simpa [base1, exp1] using hIff
  · intro base2 fnr2 exp2
    have hHazard1 : base2 = hazardHoldDraw_1tick lag dFastR dHoldR dGateR := by
      unfold hazardHoldDraw_1tick
      dsimp only [base2]
      rw [hLag1Cast]
    have hNe : (lag : ℝ) - 1 ≠ 0 := ne_of_gt hLagPos
    have hExp2 : exp2 =
        (∑ w : Fin T_pre → Bool, bernoulliProb T_pre p w * preHoldDraw_2tick T_pre dHoldR w) +
          hazardHoldDraw_2tick lag dFastR dHoldR dGateR := by
      rw [expected_preHoldDraw_2tick, hazardHoldDraw_2tick_eq lag dFastR dHoldR dGateR hLag2,
        ← hHazard1]
      dsimp only [exp2, fnr2]
      field_simp [hNe]
      ring
    refine ⟨hExp2, ?_⟩
    have hIff := hCal2.2.1
    rw [← hHazard1]
    have hMul : ((lag : ℝ) - 1)⁻¹ * ((lag : ℝ) - 1) * (dFastR - dHoldR) = dFastR - dHoldR := by
      rw [inv_mul_cancel₀ hNe, one_mul]
    simpa [base2, exp2, fnr2, hMul] using hIff

theorem l2_plasticity_learning_rate_viability_sandwich
    (L w_star w₀ η floorR plastOverhead resR : ℝ)
    (hL : 0 < L) (hNe : w₀ ≠ w_star) :
    let err (w : ℝ) : ℝ := (L / 2) * (w - w_star) ^ 2
    let gradStep (lr w : ℝ) : ℝ := w - lr * (L * (w - w_star))
    (err (gradStep η w₀) = (1 - η * L) ^ 2 * err w₀) ∧
    (err (gradStep 0 w₀) = err w₀ ∧
      (resR < floorR + plastOverhead + err w₀ →
        resR < floorR + plastOverhead + err (gradStep 0 w₀))) ∧
    (2 < η * L →
      err w₀ < err (gradStep η w₀) ∧
      (resR ≤ floorR + plastOverhead + err w₀ →
        resR < floorR + plastOverhead + err (gradStep η w₀))) ∧
    (0 < η * L → η * L < 2 →
      err (gradStep η w₀) < err w₀) ∧
    ((3 : ℝ) < 1 + 1 + ((2 : ℝ) / 2) * ((2 - 0 * (2 * 2)) - 0) ^ 2 ∧
     1 + 1 + ((2 : ℝ) / 2) * ((2 - (1 / 2 : ℝ) * (2 * 2)) - 0) ^ 2 ≤ (3 : ℝ) ∧
     (3 : ℝ) < 1 + 1 + ((2 : ℝ) / 2) * ((2 - (3 / 2 : ℝ) * (2 * 2)) - 0) ^ 2) := by
  intro err gradStep
  have hDiffPos : 0 < (w₀ - w_star) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hNe)
  have hErrPos : 0 < err w₀ := by
    dsimp only [err]
    nlinarith [hL, hDiffPos]
  have hStepId : err (gradStep η w₀) = (1 - η * L) ^ 2 * err w₀ := by
    dsimp only [err, gradStep]
    ring
  have hZeroId : err (gradStep 0 w₀) = err w₀ := by
    dsimp only [err, gradStep]
    ring
  refine ⟨hStepId, ⟨hZeroId, fun hStarve => by linarith [hZeroId, hStarve]⟩,
    fun hOvershoot => ?_, fun hPos hUnder2 => ?_, ⟨by norm_num, by norm_num, by norm_num⟩⟩
  · have hSqGt1 : 1 < (1 - η * L) ^ 2 := by nlinarith [hOvershoot]
    have hAmp : err w₀ < err (gradStep η w₀) := by nlinarith [hStepId, hSqGt1, hErrPos]
    exact ⟨hAmp, fun hCap => by linarith [hAmp, hCap]⟩
  · have hSqLt1 : (1 - η * L) ^ 2 < 1 := by nlinarith [hPos, hUnder2]
    nlinarith [hStepId, hSqLt1, hErrPos]

theorem l2_network_propagation_diameter_headroom_iff
    (floorR resR diamR hopLagR netDrainR switchDrawR : ℝ) :
    let propDraw : ℝ := diamR * hopLagR * netDrainR + switchDrawR
    (floorR + propDraw ≤ resR ↔
      diamR * hopLagR * netDrainR ≤ resR - (floorR + switchDrawR)) ∧
    (∀ (d1 d2 : ℝ), d1 < d2 → 0 < hopLagR → 0 < netDrainR →
      d1 * hopLagR * netDrainR < d2 * hopLagR * netDrainR) ∧
    (resR - (floorR + switchDrawR) < diamR * hopLagR * netDrainR →
      resR < floorR + propDraw) ∧
    (1 + ((2 : ℝ) * 1 * 2 + 2) ≤ (8 : ℝ) ∧
     (8 : ℝ) < 1 + ((5 : ℝ) * 1 * 2 + 2)) := by
  intro propDraw
  refine ⟨?_, fun d1 d2 hd hLag hDr => ?_, fun hBreach => ?_, ⟨by norm_num, by norm_num⟩⟩
  · dsimp only [propDraw]
    constructor <;> intro h <;> linarith
  · have hProdPos : 0 < hopLagR * netDrainR := mul_pos hLag hDr
    have hMul : d1 * (hopLagR * netDrainR) < d2 * (hopLagR * netDrainR) :=
      mul_lt_mul_of_pos_right hd hProdPos
    linarith
  · dsimp only [propDraw]
    linarith

theorem l2_imagination_horizon_error_compounding_iff
    (floorR resR imagDrawR baseDrawR H epsStep : ℝ) :
    let totalImagBurden : ℝ := imagDrawR + H * epsStep + baseDrawR
    (floorR + totalImagBurden ≤ resR ↔
      H * epsStep ≤ resR - (floorR + imagDrawR + baseDrawR)) ∧
    (∀ (H1 H2 : ℝ), H1 < H2 → 0 < epsStep →
      H1 * epsStep < H2 * epsStep) ∧
    (resR - (floorR + imagDrawR + baseDrawR) < H * epsStep →
      resR < floorR + totalImagBurden) ∧
    (1 + (1 + (2 : ℝ) * (1 / 2) + 3) ≤ (6 : ℝ) ∧
     (6 : ℝ) < 1 + (1 + (6 : ℝ) * (1 / 2) + 3)) := by
  intro totalImagBurden
  refine ⟨?_, fun H1 H2 hLt hEps => mul_lt_mul_of_pos_right hLt hEps,
    fun hExc => by dsimp only [totalImagBurden]; linarith,
    ⟨by norm_num, by norm_num⟩⟩
  dsimp only [totalImagBurden]
  constructor <;> intro h <;> linarith

/-! ## 4. Cross-Substrate `L1` / `L2` / `L3` cross-layer conjunction Synthesis -/

theorem reserveCoupledReading_cross_layer_witnesses
    (A_probe : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)) :
    (innerMetabolicOrbit 5 3 (totalMetabolicDraw [⟨2, 1, 4, 2⟩, ⟨2, 1, 4, 2⟩]) 4 < 2 ∧
      (∀ s : Nat → Fin 3, ¬ (ReadingSchedule.Within s f3_0 2 ∧
        ReadingSchedule.Within s f3_1 3 ∧ ReadingSchedule.Within s f3_2 7)) ∧
      (∀ a : Nat, ¬ ReadingSchedule.Within
        (habitFocus 1 2 Nat.two_pos ChoiceCountCapture.Witness.counts (fun _ => true)) false a) ∧
      (∀ u : Nat, coregFocus 1 2 Nat.two_pos deepLockedCounts 2 (fun _ => true) (2 + u) = false) ∧
      (∀ u : Nat, peerCoregFocus 1 2 Nat.two_pos deepLockedCounts ChoiceCountCapture.Witness.even
        2 (fun _ => true) (2 + u) = false) ∧
      (∀ t : Nat,
        habitFocus 1 2 Nat.two_pos
          (pooledSocietyCounts (specialistCounts3 0 0)
            [specialistCounts3 0 1, specialistCounts3 0 2]) (fun _ => true) t = true ∧
        networkNodeFocus 1 2 Nat.two_pos ringAdj3 (specialistCounts3 0)
          2 2 2 (fun _ => true) (2 + t) = false)) ∧
    ((epiphenomenalNarrativeOrbit witnessFlowParams 7 8).res < witnessFlowParams.floor ∧
      HoldKeepsFloorSteerFalls witnessFlowParams 7 ∧
      Viability.Kernel (flowProcess (inhibitoryHoldStep witnessFlowParams))
        (fun st => witnessFlowParams.floor ≤ st.res)
        (initFlowState witnessFlowParams
          (confirmPreHoldReserve witnessFlowParams false 7 [true, false, true, false, true, false]))) ∧
    (OpenedCorrection.OpensAlong
        (closedLoopProcess cogTensionPlant cogXs cogActs cogIface [cogSynthProbe] false)
        cogReading cogAcceptable cogExecutable
        (initClosedState cogO₀ false 5)
        (closedLoopStep cogTensionPlant cogXs cogActs cogIface [cogSynthProbe] false
          (initClosedState cogO₀ false 5)) ∧
      OpenedCorrection.OpensAlong
        (closedLoopProcess xorPlant xsXor actsXor ifaceZeroXor [pXorJoint] false)
        xorReading xorAcceptable xorExecutable
        (initClosedState oConstXor (false, false) 5)
        (closedLoopStep xorPlant xsXor actsXor ifaceZeroXor [pXorJoint] false
          (initClosedState oConstXor (false, false) 5)) ∧
      OpenedCorrection.OpensAlong
        (closedLoopProcess delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false)
        delayedReading delayedAcceptable delayedExecutable
        (initClosedState delayedO₀ f3_1 4)
        (closedLoopStep delayedTrapPlant xs3 acts2 delayedIfaceZero [pDelayed2] false
          (initClosedState delayedO₀ f3_1 4)) ∧
      (planPreSafe cliffPlant [true, true] f3_0 4 = true ∧
        planPreSafe cliffPlant [false, false] f3_0 4 = false ∧
        Viability.Kernel (optionProcess twoStepOptionPlant optionPrepareLeap)
          (fun st => st.1 = false ∧ 3 ≤ st.2 ∧
            planPreSafe twoStepOptionPlant optionPrepareLeap st.1 st.2 = true) (false, 3)) ∧
      (∀ M : FinKernel (Fin 2) (Fin 2), ∀ α : ℝ, 0 ≤ α →
        ∃ u : Fin 3, (1 / 8 : ℝ) ≤ rowDefect coarseProj32 refinedMicroKernel M u) ∧
      ExtLt
        (projMeasTotalBurden A_probe pauliZProj pauliZProj_isOrthoProjFamily (fun b => b)
          [plusState] (fun _ _ => 0) pauliZ [plusState] 1)
        (projMeasTotalBurden A_probe pauliZProj pauliZProj_isOrthoProjFamily (fun b => b)
          [plusState] (fun _ _ => 0) pauliX [plusState] 1)) ∧
    (¬ (∀ (pr : FlowParams × Nat),
        HoldKeepsFloorSteerFalls pr.1 pr.2 → ∀ sig : Unit → Nat → Unit → Prop, Unrestricted sig)) ∧
    ((let eco1 := natEcologySpec 1 4 3 1 (by decide)
      let flow1 := natFlowSpec witnessFlowParams 0 0 0
      Viability.Kernel (ecologyProcess eco1) (fun r => 1 ≤ r) 5 ∧
      Viability.Kernel (scaleFlowProcess (scaleHoldStep flow1)) (fun st => 1 ≤ st.res)
        ⟨f3_0, witnessFlowParams.lag, 7⟩ ∧
      scaleHoldTotalDraw flow1 + (witnessFlowParams.lag - 1) * (witnessFlowParams.dFast - witnessFlowParams.dHold) ≤
        scaleSteerTotalDraw flow1) ∧
      ((∀ M : FinKernel (Fin 2) (Fin 2), ∀ α : ℝ, 0 ≤ α →
          ∃ u : Fin 3,
            let spec_fine := l2FlowSpec 1 3 3 1 1 1 1 0 0
              (8 * rowDefect id refinedMicroKernel refinedMicroKernel u)
              (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
              (mul_nonneg (by norm_num) (tvDist_nonneg _ _))
            let spec_coarse := l2FlowSpec 1 3 3 1 1 1 1 0 0
              (8 * rowDefect coarseProj32 refinedMicroKernel M u)
              (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
              (mul_nonneg (by norm_num) (tvDist_nonneg _ _))
            Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_fine))
              (fun st => (1 : ℝ) ≤ st.res) ⟨f3_0, 3, 7⟩ ∧
            ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_coarse))
              (fun st => (1 : ℝ) ≤ st.res) ⟨f3_0, 3, 7⟩) ∧
        (12 : ℝ) < 1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_1tick 12 1 w +
            hazardHoldDraw_1tick 4 3 1 1) ∧
        1 + (∑ w : Fin 12 → Bool, bernoulliProb 12 (9 / 20 : ℝ) w * preHoldDraw_2tick_reset 12 1 w +
            hazardHoldDraw_2tick 4 3 1 1) ≤ (12 : ℝ) ∧
        (6 : ℝ) < 1 + hazardHoldDraw_2tick 2 3 1 1) ∧
      (let resP : ℝ := 7 + (Module.finrank ℂ A_probe : ℝ)
       let spec_Z := l3FlowSpec A_probe pauliZProj pauliZProj_isOrthoProjFamily pauliZ
         [plusState] 1 0 1 3 3 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
       let spec_X := l3FlowSpec A_probe pauliZProj pauliZProj_isOrthoProjFamily pauliX
         [plusState] 1 0 1 3 3 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)
       Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_Z))
         (fun st => (1 : ℝ) ≤ st.res) ⟨f3_0, 3, resP⟩ ∧
       ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_X))
         (fun st => (1 : ℝ) ≤ st.res) ⟨f3_0, 3, resP⟩ ∧
       QuantumOperatorLayer.comm (pauliZProj true) pauliX ≠ 0 ∧
       (¬ ∃ G : Bool × Bool → Matrix (Fin 2) (Fin 2) ℂ,
         (∀ ab, IsPosSemidef (G ab)) ∧
         G (true, true) + G (true, false) = projZ0 ∧
         G (false, true) + G (false, false) = projZ1 ∧
         G (true, true) + G (false, true) = projXPlus ∧
         G (true, false) + G (false, false) = projXMinus))) := by
  have hOver := concurrent_thought_overload_witness
  have hPin : ∀ s : Nat → Fin 3, ¬ (ReadingSchedule.Within s f3_0 2 ∧
      ReadingSchedule.Within s f3_1 3 ∧ ReadingSchedule.Within s f3_2 7) :=
    fun s => ReadingSchedule.no_two_three (s := s) (x := f3_0) (y := f3_1) (z := f3_2)
      (by decide) (by decide) (by decide) 7
  have hHab := (sensitized_habit_hijacks_attention_and_starves_rival
    Nat.two_pos (x := ChoiceCountCapture.Witness.counts) (show 2 * 1 ≤ 1 * 3 by decide)
    (fun _ => true)).2.2.2.1
  have hCoreg := (dyadic_coregulation_scaffolds_and_withdraws_cleanly
    Nat.two_pos (x := deepLockedCounts) 2 (fun _ => true) (show 1 * 5 < 2 * 3 by decide)
    c3Pool (by decide) (by decide)).2.2.2.2.2.2.2
  have hMutual := fun u => ((guardian_free_mutual_coregulation_echo_vs_bootstrap
    Nat.two_pos (xA1 := deepLockedCounts) (xA2 := ChoiceCountCapture.Witness.even)
    (xB1 := ChoiceCountCapture.Witness.even) (xB2 := deepLockedCounts)
    (show 2 * 1 ≤ 1 * 5 by decide) (show 1 * 1 < 2 * 1 by decide)
    (show 1 * 1 < 2 * 1 by decide) (show 2 * 1 ≤ 1 * 5 by decide)
    2 (fun _ => true) (fun _ => true)
    (show 1 * 5 < 2 * 3 by decide) (show 1 * 5 < 2 * 3 by decide)).2.2 u).1
  have hNetBase := distributed_wisdom_majority_locks_while_scoped_network_propagates
    (κc := 1) Nat.two_pos ringAdj3 (specialistCounts3 0) 0 0 1 2 (fun _ => true)
    (.head _) (by decide) (by decide)
  have hNet := fun (t : Nat) =>
    And.intro (hNetBase.2.2.2.1 0 (.head _) t)
      (hNetBase.2.2.2.2.2 0 (.head _) 2 (.tail _ (.tail _ (.head _))) t)
  have hEpi := (epiphenomenal_narrative_trajectory_equivalence_and_crash witnessFlowParams 7).2
    (by decide) (by decide)
  have hCalHold := (calibrated_hold_cap_and_two_tick_confirm_rescue witnessFlowParams 1 8
    (by decide) (by decide) (by decide) (by decide) (by decide)).2.2.2
  have hOpenSynth := (endogenous_residual_synthesis_splits_without_probe_bank
    cogTensionPlant cogXs cogO₀ false 1 (.head _) (.tail _ (.head _)) rfl
    (.inr (by decide))).2.2.2
  have hOpenXor := interaction_synthesis_escapes_xor_stall_and_opens_correction.2.2.2.2.2
  have hOpenDelayed := (multi_step_trajectory_synthesis_resolves_delayed_trap
    delayedTrapPlant xs3 delayedO₀ [false, false] 1 (.head _) (.tail _ (.head _)) rfl
    (by decide)).2.2.2.2.2.2
  have hImagOpt : planPreSafe cliffPlant [true, true] f3_0 4 = true ∧
      planPreSafe cliffPlant [false, false] f3_0 4 = false ∧
      Viability.Kernel (optionProcess twoStepOptionPlant optionPrepareLeap)
        (fun st => st.1 = false ∧ 3 ≤ st.2 ∧
          planPreSafe twoStepOptionPlant optionPrepareLeap st.1 st.2 = true) (false, 3) :=
    ⟨imagination_transfer_creative_leap_and_delusion_wall.2.2.1,
     imagination_transfer_creative_leap_and_delusion_wall.2.2.2.1,
     macro_option_synthesis_rescues_perfect_observation_deadlock.2.2.2.2⟩
  have hWall : ∀ (M : FinKernel (Fin 2) (Fin 2)) (α : ℝ), 0 ≤ α →
      ∃ u : Fin 3, (1 / 8 : ℝ) ≤ rowDefect coarseProj32 refinedMicroKernel M u :=
    fun M α hα =>
      match refined_macro_kernel_certifies_viability.2.2.1 M α hα with
      | ⟨u, hu, _⟩ => ⟨u, hu⟩
  have hL3 := l3_noncommuting_measurement_disturbs_commuting_widens
    A_probe (fun b => b) [plusState] (fun _ _ => 0) [plusState] (.head _) 1 (by decide)
  have hFw := (reserveCoupledReading_evaluative_firewall () () (fun _ _ => False)
    ⟨(), (), fun h => h⟩ 0 1 1).2.1
  have hL1Eco := (nat_ecology_via_ordered_spec 1 5 4 3 1 (by decide)).1 (by decide) (by decide)
  have hL1Flow := nat_flow_via_ordered_spec witnessFlowParams 7 0 0 0
    (by decide) (by decide) (by decide) (by decide)
  have hCf2 := cf2_precision_agility_tradeoff_l2 12 4 (9 / 20) 3 1 1 1 12
  rcases hCf2.1.2.2.2.2.2 with ⟨_, _, hCf2_1tick, _, _, hCf2_reset⟩
  have hL2Wall : ∀ M : FinKernel (Fin 2) (Fin 2), ∀ α : ℝ, 0 ≤ α →
      ∃ u : Fin 3,
        let spec_fine := l2FlowSpec 1 3 3 1 1 1 1 0 0
          (8 * rowDefect id refinedMicroKernel refinedMicroKernel u)
          (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
          (mul_nonneg (by norm_num) (tvDist_nonneg _ _))
        let spec_coarse := l2FlowSpec 1 3 3 1 1 1 1 0 0
          (8 * rowDefect coarseProj32 refinedMicroKernel M u)
          (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl
          (mul_nonneg (by norm_num) (tvDist_nonneg _ _))
        Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_fine))
          (fun st => (1 : ℝ) ≤ st.res) ⟨f3_0, 3, 7⟩ ∧
        ¬ Viability.Kernel (scaleFlowProcess (scaleHoldStep spec_coarse))
          (fun st => (1 : ℝ) ≤ st.res) ⟨f3_0, 3, 7⟩ := by
    intro M α hα
    obtain ⟨u, _, _, _, _, hFineKern, _, _, _, hCoarseKern⟩ :=
      l2_macro_refinement_flow_wall M α hα 1 7 3 3 1 1 1 1 0 0 0 8
        (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    exact ⟨u, hFineKern, hCoarseKern⟩
  exact ⟨⟨hOver.2.2.2.2, hPin, hHab, hCoreg, hMutual, hNet⟩,
    ⟨hEpi.2.1, holdKeepsFloorSteerFalls_witness, hCalHold⟩,
    ⟨hOpenSynth, hOpenXor, hOpenDelayed, hImagOpt, hWall, hL3.1.2.2⟩, hFw,
    ⟨⟨hL1Eco.1, hL1Flow.1, hL1Flow.2.2⟩,
      ⟨hL2Wall, hCf2_1tick, hCf2_reset, hCf2.2.1.2.2⟩,
      ⟨hL3.2.2.2.2.1, hL3.2.2.2.2.2.2.1, hL3.2.2.2.2.2.2.2.1, hL3.2.2.2.2.2.2.2.2⟩⟩⟩

end GenerativeViability
