import GenerativeViability.Core
import GenerativeViability.ReserveCoupledReading
import GenerativeViability.HoldBeforeSteering
import GenerativeViability.ContinuousFEPBridge
import GenerativeViability.DynamicSubalgebraBoundary
import OperationalSpace.Base

/-!
# Reserve-Coupled Reading over ℝ and Operators: Real Instances (`GenerativeViability.ReserveCoupledReadingBridges`)

27 November 2026 on branch `feat/cognitive-flow-10-10-20261127`.
Layer 2 (`L2`) and Layer 3 (`L3`) bridge leaf connecting `GenerativeViability.ReserveCoupledReading` and
`GenerativeViability.HoldBeforeSteering` (`L1`),
`UniversalKernel.Base` (`realOrderedScale`), `GenerativeViability.ContinuousFEPBridge` (`L2`), and
`GenerativeViability.DynamicSubalgebraBoundary` (`L3`):

1. **Gap 3-L2 (`l2EcologySpec`, `l2FlowSpec`, `l2_parametric_ecology_and_fep_flow_bridge`,
   `l2_fep_coarse_blindness_vs_refined_flow_viability`):**
   - Instantiates `ReserveCoupledReading.OrderedEcologySpec ℝ` and `HoldBeforeSteering.OrderedFlowSpec ℝ` via
     `OperationalSpace.realOrderedScale`, connecting `l2Burden`, `FreeEnergy.divergence`, Dobrushin
     `tvDist`, and `rowDefect` / `O → O'` refinement directly to
     `ReserveCoupledReading.scale_ecology_viable_kernel`, `ReserveCoupledReading.scale_ecology_overload_breaches`,
     `HoldBeforeSteering.scale_inhibitory_hold_widens_headroom`, and
     `HoldBeforeSteering.scale_disturbance_breaks_headroom`.

2. **Gap 3-L3 (`l3FlowSpec`, `l3_parametric_commuting_vs_pauli_wall`,
   `l3_noncommuting_measurement_disturbs_commuting_widens`):**
   - Instantiates `l3FlowSpec : OrderedFlowSpec ℝ` with `subalgebraHeadroom`, `Module.finrank ℂ A`,
     and `maxDisturbDraw`.
   - Under commuting observables (`[P k, M] = 0`), `maxDisturbDraw = 0` via
     `QuantumOperatorLayer.luders_nondisturb_iff_commute`, certifying `Viability.Kernel` and hold
     widening directly from `HoldBeforeSteering.scale_inhibitory_hold_widens_headroom`.
   - Under non-commuting observables (`[pauliZProj, pauliX] ≠ 0`, `pauli_xz_no_joint_povm`),
     `incompatible_probe_raises_l3_burden` adds positive disturbance `excess` that breaks headroom
     and `Viability.Kernel` via `HoldBeforeSteering.scale_disturbance_breaks_headroom`.

3. **Gap 5 (`bernoulliProb`, `cf2_precision_agility_tradeoff_l2`,
   `l2_stochastic_hold_precision_calibration_iff`):**
   - Genuine finite-horizon Bernoulli trajectory distribution `bernoulliProb` on `Fin T_pre → Bool`
     (`0 ≤ bernoulliProb`, `∑ w, bernoulliProb T_pre p w = 1`, 1-tick & 2-tick marginals),
     comparing 1-tick pre-hazard false-alarm draw, 2-tick confirmation draw (both overlapping and
     1-tick post-verification reset matching `run_reserve_coupled_reading_lab.py`), the `lag = 2` rapid-burst
     agility penalty, and exact algebraic alignment with
     `l2_stochastic_hold_precision_calibration_iff`.

4. **Wave 3–5 `L2` Bridges (`l2_plasticity_learning_rate_viability_sandwich`):**
   - Online plasticity curvature step-size window (`0 < η * L < 2` contraction vs. `2 < η * L`
     thrashing).
-/

namespace GenerativeViability.ReserveCoupledReadingBridges

open Becoming
open ObservationalFidelity
open Becoming.FreeEnergy
open QuantumOperatorLayer
open GenerativeViability.Core
open GenerativeViability.ReserveCoupledReading
open GenerativeViability.HoldBeforeSteering
open GenerativeViability.DynamicSubalgebraBoundary

/-! ## 1. Gap 3-L2: Parametric Ecology & Flow Specifications in `ℝ` (`OperationalSpace.realOrderedScale`) -/

noncomputable def l2EcologySpec (floor renewal metabDraw driftDraw : ℝ) :
    OrderedEcologySpec ℝ where
  scale := OperationalSpace.realOrderedScale
  floor := floor
  renewal := renewal
  metabDraw := metabDraw
  driftDraw := driftDraw
  stepRes r renew draw := r + renew - draw
  iterAdd n x := (n : ℝ) * x
  add_comm := add_comm
  add_assoc := add_assoc
  iterAdd_zero d := by simp [OperationalSpace.realOrderedScale]
  iterAdd_succ n d := by
    change ((n + 1 : ℕ) : ℝ) * d = (n : ℝ) * d + d
    push_cast
    ring
  step_preserves _r _b _renew _draw hBal hb := by
    dsimp [OperationalSpace.realOrderedScale] at hBal hb ⊢
    linarith
  step_drain_bound _r _renew _draw _delta _hFl hDr := by
    dsimp [OperationalSpace.realOrderedScale] at hDr ⊢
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
  scale := OperationalSpace.realOrderedScale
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
  iterAdd_zero d := by simp [OperationalSpace.realOrderedScale]
  iterAdd_succ n d := by
    change ((n + 1 : ℕ) : ℝ) * d = (n : ℝ) * d + d
    push_cast
    ring
  iterAdd_add_le n a b := by
    change (n : ℝ) * a + (n : ℝ) * b ≤ (n : ℝ) * (a + b)
    linarith
  iterAdd_mono n {_ _} hab := mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg n)
  step_preserves _r _b _renew _draw hBal hb := by
    dsimp [OperationalSpace.realOrderedScale] at hBal hb ⊢
    linarith
  step_consume _r _rem _d hSum := by
    dsimp [OperationalSpace.realOrderedScale] at hSum ⊢
    linarith
  dFast_nonneg := hdFast
  dHold_nonneg := hdHold
  dGate_nonneg := hdGate
  obs_nonneg := hObs
  iface_nonneg := hIface
  disturb_nonneg := hDisturb

theorem l2FlowSpec_consumeRev (spec : OrderedFlowSpec ℝ)
    (hStep : spec.stepRes = fun r renew draw => r + renew - draw)
    (hSc : spec.scale = OperationalSpace.realOrderedScale) :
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
    realLeBool a b = true ↔ OperationalSpace.realOrderedScale.le a b := by
  unfold realLeBool OperationalSpace.realOrderedScale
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
    (hdFast : 0 ≤ dFastR) (hdHold : 0 ≤ dHoldR)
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
    dsimp only [spec_fine, l2FlowSpec, OperationalSpace.realOrderedScale,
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
    dsimp only [spec_fine, spec_coarse, l2FlowSpec, OperationalSpace.realOrderedScale,
      scaleTotalObsTerm]
    have hMul : κ * (1 / 8 : ℝ) ≤ κ * rowDefect coarseProj32 refinedMicroKernel M u :=
      mul_le_mul_of_nonneg_left huWall hκ.le
    rw [hDistFineZero]
    linarith
  have hNotBreak : ¬ spec_fine.scale.le
      (spec_fine.scale.add spec_fine.floor (spec_fine.scale.add (scaleHoldTotalDraw spec_fine) (κ * (1 / 8 : ℝ))))
      res₀ := by
    dsimp only [spec_fine, l2FlowSpec, OperationalSpace.realOrderedScale,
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
      hLag hdFast hdHold hSafe hdGate hObsNN (Nat.cast_nonneg _)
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
      (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      le_rfl le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
  exact ⟨u, hFineKern, hFineSave, hCoarseNotHead, hCoarseKern⟩

/-! ## 2. Gap 3-L3: Parametric Subalgebra Flow & Non-Commuting Wall -/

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
    (hdFast : 0 ≤ dFastR) (hdHold : 0 ≤ dHoldR)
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
    dsimp only [spec, l3FlowSpec, l2FlowSpec, OperationalSpace.realOrderedScale,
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
    (scaleDist headroomVal : ℕ)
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
    dFastR dHoldR dSafeR dGateR renewSafeR hLag hdFast hdHold hSafe hdGate hHeadZ
  have hInc := incompatible_probe_raises_l3_burden A_probe (fun b => b) [plusState] (fun _ _ => 0)
    compat hPlus scaleDist
  have hObsMono : spec_Z.scale.le
      (spec_Z.scale.add (scaleTotalObsTerm spec_Z) (scaleDist : ℝ))
      (scaleTotalObsTerm spec_X) := by
    have hDistCast : (scaleDist : ℝ) ≤
        (maxDisturbDraw pauliZProj pauliZProj_isOrthoProjFamily pauliX compat scaleDist : ℝ) :=
      Nat.cast_le.mpr hInc.2.2.1
    dsimp only [spec_Z, spec_X, l3FlowSpec, l2FlowSpec, OperationalSpace.realOrderedScale,
      scaleTotalObsTerm]
    rw [hZ.1]
    simp only [Nat.cast_zero, add_zero]
    linarith
  have hNotBreak : ¬ spec_Z.scale.le
      (spec_Z.scale.add spec_Z.floor (spec_Z.scale.add (scaleHoldTotalDraw spec_Z) (scaleDist : ℝ)))
      res₀ := by
    dsimp only [spec_Z, l3FlowSpec, l2FlowSpec, OperationalSpace.realOrderedScale,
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
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith)
  have hScalePosR : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hScale
  have hPauliWall := l3_parametric_commuting_vs_pauli_wall A_probe compat2 hPlus scale 0
    1 (7 + (Module.finrank ℂ A_probe : ℝ)) 3 3 1 1 1 1
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num; linarith) (by norm_num; linarith [hScalePosR])
  exact ⟨⟨hInc.1, hInc.2.2.1, hInc.2.2.2.2.2 hScale⟩, ⟨hWid.1, hWid.2.1, hWid.2.2.1⟩,
    ⟨hWidSpec.1, hWidSpec.2.2.1, hPauliWall.2.1, hPauliWall.2.2.2.2.1,
      hPauliWall.2.2.2.2.2.2.1, hPauliWall.2.2.2.2.2.2.2.1, hPauliWall.2.2.2.2.2.2.2.2.2⟩⟩


end GenerativeViability.ReserveCoupledReadingBridges
