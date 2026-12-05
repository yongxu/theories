import TransitionEscape.Core
import ConstructiveSynthesis.APSSelfGeneration
import OverlappingBoundaries.StoppingConflictDynamics
import OpenConcern.ReplicatorThresholds
import OpenFrontier.BasinSelectionFirewall
import FrontierB.MarkovBasinStability
import SocietalAllostasisDynamics

/-!
# Meta-Attractor Transition Dynamics — Coalition Mass, Seedbed Crossing, Staged Commitment, & KMR Flip (`TransitionEscape.CoalitionBasinDynamics`)

`FPC6` Deep-Water 2 (`L2` layer): Mathlib standard 3 axioms (`propext`, `Classical.choice`,
`Quot.sound`), ZERO project-L3 imports (no `QuantumOperatorLayer` / `UmegakiDPI`), `0` `sorry`,
`0` `private`/`lemma`/`class`/unnamed `instance`, `0` banned market words in declaration names.

Joins `TransitionEscape.Core` (`L1`, `0` axioms) with `ConstructiveSynthesis.APS`,
`OverlappingBoundaries.StoppingConflictDynamics`, `OpenConcern.ReplicatorThresholds`,
`OpenFrontier.BasinSelectionFirewall`, `FrontierB.MarkovBasinStability`, and
`SocietalAllostasisDynamics` to prove four quantitative results:

1. **Unilateral & Sub-Threshold Exit Impossibility Wall ("Eaten While Leaving",
   `unilateral_and_subthreshold_exit_eaten_wall`):**
   - Defines exact integer critical coalition mass
     `criticalCoalitionMass N C I := Nat.floor ((N : ℝ) * tippingThreshold C I) + 1`
     (matching `FrontierB.MarkovBasinStability.kmrResistToCoop N C I`).
   - Proves that for any sub-threshold coalition `0 < k < criticalCoalitionMass N C I` with
     `x₀ := k / N < tippingThreshold C I`, cooperative return lags defection return
     (`0 < exitDeficit C I x₀`), the bistable replicator share `synergyOrbit S x₀` decays
     monotonically and geometrically to `0` (amplifying per-step exploitation deficit), reserve
     strictly breaches `floor` in finite time ("eaten while leaving"), and repeated-game `APS`
     traps unilateral (`k = 1` in `gc2Game`) and proper-coalition (`k ≤ 2` in `gc3Game`) exits.
2. **Constructive Protected Coalition / Seedbed Assortment & `止戈` Bounded Deterrence
   (`seedbed_strictly_lowers_tipping_threshold`, `seedbed_invasion_and_hysteresis_survival`):**
   - Under internal seedbed assortment `a ∈ (0, 1)`, derives exact seedbed tipping threshold
     `seedbedTipping C I a = ((1 - a) * defectRisk C I - a * uCC I) / ((1 - a) * (coopSurplus C I + defectRisk C I))`,
     proving strict decrease below `tippingThreshold C I` for EVERY `a ∈ (0, 1)`.
   - Above `seedbedAssortCrit C I := defectRisk C I / (uCC I + defectRisk C I)`, proves
     **zero-threshold seedbed invasion**: from ANY initial share `x₀ ∈ (0, 1)` (even deep below
     `tippingThreshold C I`), seedbed return strictly dominates defection, grows across
     `tippingThreshold C I` in finite steps, and **survives permanently after removing seedbed
     protection (`a → 0`, hysteresis)** while `zhigePush` bounds transition predation and
     `zhigeHoldVec` sustains forgiving reopening in `SelfGenSet`.
3. **Staged Conditional Commitment Step-Ladder (`staged_commitment_strictly_lowers_threshold_and_headroom`,
   `unverified_staged_equivocation_collapses_gain`):**
   - Splitting exposure across `m ≥ 2` bindingly verified reciprocal stages lowers the stage
     tipping threshold strictly:
     `stagedTipping C I m = defectRisk C I / (m * coopSurplus C I + defectRisk C I) < tippingThreshold C I`,
     strictly monotone decreasing in `m`, and flips `< 1/2` for ANY locked `(C, I)` once
     `defectRisk C I < m * coopSurplus C I` — simultaneously lowering per-stage reserve headroom
     below one-shot failure (`SocietalAllostasisDynamics.big_bang_vs_staged_reform_dichotomy`).
   - **Anti-tautology wall:** if stage verification fails binding and permits equivocation across
     all `m` stages, effective exposure reverts to `defectRisk C I` and `stagedTipping` collapses
     back to `tippingThreshold C I`.
4. **Stochastic Basin Crossing & Finite-Population KMR Flip (`stochastic_basin_crossing_and_kmr_flip`):**
   - Proves exact step-probability separation in `FrontierB.MarkovBasinStability.kmrTrans`:
     above `criticalCoalitionMass N C I`, the direct `(N - k)`-step drift path to `Fin.last N`
     has probability `(1 - ε) ^ (N - k) → 1` as `ε → 0⁺`, whereas crossing from `0` across the
     separatrix requires `kmrResistToCoop` rare mutations (`ε ^ (kmrResistToCoop N C I) → 0`).
   - Joins `kmr_markov_defect_stochastically_stable_eventually`,
     `kmr_markov_coop_stochastically_stable_eventually`, and
     `interface_knobs_flip_markov_stationary_limit` (aligned with `FPC2` stochastic stability).

Rule 2 boundary: empirical recognition of stage parameters `(g, l, δ)`, interface knobs `(q, r, ρ)`,
seedbed assortment `a`, stage verification binding, and mutation rate `ε` lies outside the proof.
-/

namespace TransitionEscape.CoalitionBasinDynamics

open scoped BigOperators
open ConstructiveSynthesis.APS
open OverlappingBoundaries
open OpenConcern.ReplicatorThresholds
open OpenFrontier.BasinSelectionFirewall
open FrontierB.MarkovBasinStability
open SocietalAllostasisDynamics
open OperationalSpace (detProcess)
open Set Filter

/-! ## Section 1: Exact Critical Coalition Mass & Sub-Threshold "Eaten While Leaving" Wall -/

/-- Exact integer critical coalition mass `k* = ⌊N * x*⌋ + 1` required to enter the cooperative
    upward-drift basin in a population of size `N`. -/
noncomputable def criticalCoalitionMass (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) : ℕ :=
  Nat.floor ((N : ℝ) * tippingThreshold C I) + 1

/-- Exact identity between `criticalCoalitionMass` and `FrontierB.MarkovBasinStability.kmrResistToCoop`. -/
theorem criticalCoalitionMass_eq_kmrResistToCoop (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) :
    criticalCoalitionMass N C I = kmrResistToCoop N C I :=
  rfl

/-- Every sub-threshold coalition count `k < criticalCoalitionMass N C I` has share `k / N ≤ x*`. -/
theorem subthreshold_count_le_tipping {N k : ℕ} (hN : 0 < N) (C : StagePayoffCore)
    (I : InterfaceKnobs) (hSurplus : 0 < coopSurplus C I)
    (hk : k < criticalCoalitionMass N C I) :
    (k : ℝ) / (N : ℝ) ≤ tippingThreshold C I := by
  have hIoo := tippingThreshold_mem_Ioo C I hSurplus
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hkLe : k ≤ Nat.floor ((N : ℝ) * tippingThreshold C I) := by
    unfold criticalCoalitionMass at hk
    omega
  have hkReal : (k : ℝ) ≤ (Nat.floor ((N : ℝ) * tippingThreshold C I) : ℝ) := Nat.cast_le.mpr hkLe
  have hFloorLe : (Nat.floor ((N : ℝ) * tippingThreshold C I) : ℝ) ≤ (N : ℝ) * tippingThreshold C I :=
    Nat.floor_le (mul_nonneg hNpos.le hIoo.1.le)
  rw [div_le_iff₀ hNpos]
  linarith

/-- Every super-threshold coalition count `criticalCoalitionMass N C I ≤ k` has strict share `x* < k / N`. -/
theorem superthreshold_count_gt_tipping {N k : ℕ} (hN : 0 < N) (C : StagePayoffCore)
    (I : InterfaceKnobs) (hk : criticalCoalitionMass N C I ≤ k) :
    tippingThreshold C I < (k : ℝ) / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hFloorLt : (N : ℝ) * tippingThreshold C I <
      (Nat.floor ((N : ℝ) * tippingThreshold C I) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hkReal : (Nat.floor ((N : ℝ) * tippingThreshold C I) : ℝ) + 1 ≤ (k : ℝ) := by
    unfold criticalCoalitionMass at hk
    exact_mod_cast hk
  rw [lt_div_iff₀ hNpos]
  linarith

/-- Per-step exploitation deficit suffered by a cooperative coalition member at share `x`:
    `defectExpectedPayoff - coopExpectedPayoff`. -/
noncomputable def exitDeficit (C : StagePayoffCore) (I : InterfaceKnobs) (x : ℝ) : ℝ :=
  defectExpectedPayoff C I x - coopExpectedPayoff C I x

theorem exitDeficit_eq (C : StagePayoffCore) (I : InterfaceKnobs) (hSurplus : 0 < coopSurplus C I)
    (x : ℝ) :
    exitDeficit C I x = (coopSurplus C I + defectRisk C I) * (tippingThreshold C I - x) := by
  unfold exitDeficit
  have hGap := payoffGap_eq C I hSurplus x
  linarith

theorem exitDeficit_pos_of_lt_tipping (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) {x : ℝ} (hx : x < tippingThreshold C I) :
    0 < exitDeficit C I x := by
  rw [exitDeficit_eq C I hSurplus x]
  exact mul_pos (add_pos hSurplus (defectRisk_pos C I)) (sub_pos.mpr hx)

theorem exitDeficit_nonneg_of_le_tipping (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) {x : ℝ} (hx : x ≤ tippingThreshold C I) :
    0 ≤ exitDeficit C I x := by
  rw [exitDeficit_eq C I hSurplus x]
  exact mul_nonneg (add_pos hSurplus (defectRisk_pos C I)).le (sub_nonneg.mpr hx)

theorem exitDeficit_anti_of_le (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) {x₁ x₂ : ℝ} (hle : x₁ ≤ x₂) :
    exitDeficit C I x₂ ≤ exitDeficit C I x₁ := by
  rw [exitDeficit_eq C I hSurplus x₁, exitDeficit_eq C I hSurplus x₂]
  have hPos : 0 < coopSurplus C I + defectRisk C I := add_pos hSurplus (defectRisk_pos C I)
  nlinarith

/-- Recursive reserve trajectory of a sub-threshold coalition member draining by `exitDeficit`
    along the bistable replicator orbit `synergyOrbit S x₀`. -/
noncomputable def subthresholdReserve (C : StagePayoffCore) (I : InterfaceKnobs)
    (S : BistableSynergyParams) (r₀ x₀ : ℝ) : ℕ → ℝ
  | 0 => r₀
  | t + 1 => subthresholdReserve C I S r₀ x₀ t - exitDeficit C I (synergyOrbit S x₀ t)

/-- **Wall 2A — Unilateral & Sub-Threshold Exit Impossibility ("Eaten While Leaving"):**
Given fixed stage returns `C`, interface `I` (`0 < coopSurplus C I`), population `N ≥ 2`, a matched
bistable replicator `S` (`tippingPoint S = tippingThreshold C I`), and any sub-threshold coalition
`0 < k < criticalCoalitionMass N C I` with strict share `x₀ := (k : ℝ) / (N : ℝ) < tippingThreshold C I`:
1. *Immediate exploitation deficit:* `0 < exitDeficit C I x₀` (cooperative return strictly below
   defection return).
2. *Replicator basin collapse:* `synergyOrbit S x₀` remains trapped in `(0, x₀]` (`Viability.Kernel`)
   and decays geometrically to `0`, never crossing the separatrix.
3. *Finite-time reserve depletion below `floor` ("eaten while leaving"):* for every `r₀, floor : ℝ`,
   per-step exploitation deficit never shrinks (`exitDeficit C I x₀ ≤ exitDeficit C I (synergyOrbit S x₀ t)`),
   so `subthresholdReserve C I S r₀ x₀ T < floor` in finite time `T`.
4. *Repeated-game APS lock-in:* `(0, 0) ∈ SelfGenSet (gc2Game ...) 1` (unilateral exit blocked),
   and for any `GuardedCommons3Spec P3`, `(0, 0, 0) ∈ SelfGenSet (gc3Game P3) 2` (`k ≤ 2` blocked). -/
theorem unilateral_and_subthreshold_exit_eaten_wall
    (N k : ℕ) (hN : 2 ≤ N) (hkPos : 0 < k)
    (C : StagePayoffCore) (I : InterfaceKnobs) (hSurplus : 0 < coopSurplus C I)
    (hkSub : k < criticalCoalitionMass N C I)
    (hStrict : (k : ℝ) / (N : ℝ) < tippingThreshold C I)
    (S : BistableSynergyParams) (hMatch : tippingPoint S = tippingThreshold C I)
    (r₀ floor : ℝ) (P3 : GuardedCommons3Spec) :
    let x₀ : ℝ := (k : ℝ) / (N : ℝ)
    0 < exitDeficit C I x₀ ∧
    Becoming.Viability.Kernel (detProcess (synergyStep S)) (fun x => 0 < x ∧ x ≤ x₀) x₀ ∧
    (∀ ε : ℝ, 0 < ε → ∃ T : ℕ, ∀ n : ℕ, T ≤ n → synergyOrbit S x₀ n < ε) ∧
    (∃ T : ℕ, subthresholdReserve C I S r₀ x₀ T < floor) ∧
    gc2DefectVec (toGC2Spec C I.q I.hqHalf I.hq1) ∈
      SelfGenSet (gc2Game (toGC2Spec C I.q I.hqHalf I.hq1)) 1 ∧
    gc3DefectVec P3 ∈ SelfGenSet (gc3Game P3) 2 := by
  intro x₀
  have _ := hkSub
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hx0Pos : 0 < x₀ := div_pos (Nat.cast_pos.mpr hkPos) hNpos
  have hx0LtS : x₀ < tippingPoint S := by rw [hMatch]; exact hStrict
  have hDefPos : 0 < exitDeficit C I x₀ := exitDeficit_pos_of_lt_tipping C I hSurplus hStrict
  have hBasins := synergyOrbit_two_basins_at_tippingPoint S
  obtain ⟨hKern, ρ, _, _, _, hVanish⟩ := hBasins.2.2.1 x₀ hx0Pos hx0LtS
  have hOrbLe : ∀ t : ℕ, synergyOrbit S x₀ t ≤ x₀ := by
    intro t
    have hReach : Becoming.Reach (detProcess (synergyStep S)) x₀ (synergyOrbit S x₀ t) := by
      induction t with
      | zero => exact Becoming.Reach.refl _ _
      | succ n ih => exact ih.trans (Becoming.Reach.of_step (a := ()) rfl)
    exact (hKern (synergyOrbit S x₀ t) hReach).2
  have hResLe : ∀ t : ℕ, subthresholdReserve C I S r₀ x₀ t ≤ r₀ - (t : ℝ) * exitDeficit C I x₀ := by
    intro t
    induction t with
    | zero => simp [subthresholdReserve]
    | succ t ih =>
      unfold subthresholdReserve
      have hStepDef : exitDeficit C I x₀ ≤ exitDeficit C I (synergyOrbit S x₀ t) :=
        exitDeficit_anti_of_le C I hSurplus (hOrbLe t)
      push_cast
      linarith
  have hBreach : ∃ T : ℕ, subthresholdReserve C I S r₀ x₀ T < floor := by
    obtain ⟨T, hT⟩ := exists_nat_gt ((r₀ - floor) / exitDeficit C I x₀)
    refine ⟨T, ?_⟩
    have hMul : r₀ - floor < (T : ℝ) * exitDeficit C I x₀ := (div_lt_iff₀ hDefPos).mp hT
    linarith [hResLe T]
  exact ⟨hDefPos, hKern, hVanish, hBreach,
    always_defect_in_selfGenSet (toGC2Spec C I.q I.hqHalf I.hq1),
    gc3_always_defect_in_coalition2_selfGenSet P3⟩

/-! ## Section 2: Protected Seedbed Assortment, Zero-Threshold Invasion, Hysteresis, & 止戈 -/

/-- Expected cooperative return inside a protected seedbed with internal assortment `a ∈ [0, 1)`. -/
noncomputable def seedbedCoopReturn (C : StagePayoffCore) (I : InterfaceKnobs) (a x : ℝ) : ℝ :=
  (a + (1 - a) * x) * uCC I + (1 - a) * (1 - x) * uCD C I

/-- Expected defection return outside the seedbed with internal assortment `a ∈ [0, 1)`. -/
noncomputable def seedbedDefectReturn (C : StagePayoffCore) (I : InterfaceKnobs) (a x : ℝ) : ℝ :=
  (1 - a) * x * uDC C I + (1 - (1 - a) * x) * uDD

/-- Exact algebraic factorization of the seedbed return advantage. -/
theorem seedbedReturnGap_eq (C : StagePayoffCore) (I : InterfaceKnobs) (a x : ℝ) :
    seedbedCoopReturn C I a x - seedbedDefectReturn C I a x =
      (1 - a) * (coopSurplus C I + defectRisk C I) * x + a * uCC I - (1 - a) * defectRisk C I := by
  unfold seedbedCoopReturn seedbedDefectReturn coopSurplus defectRisk uDD
  ring

/-- Exact seedbed tipping threshold `x*(a)` for assortment `a ∈ [0, 1)`. -/
noncomputable def seedbedTipping (C : StagePayoffCore) (I : InterfaceKnobs) (a : ℝ) : ℝ :=
  ((1 - a) * defectRisk C I - a * uCC I) / ((1 - a) * (coopSurplus C I + defectRisk C I))

/-- Critical seedbed assortment `a_crit = defectRisk / (uCC + defectRisk)` above which
    seedbed return strictly dominates defection at EVERY share `x ∈ (0, 1)`. -/
noncomputable def seedbedAssortCrit (C : StagePayoffCore) (I : InterfaceKnobs) : ℝ :=
  defectRisk C I / (uCC I + defectRisk C I)

theorem seedbedAssortCrit_mem_Ioo (C : StagePayoffCore) (I : InterfaceKnobs) :
    0 < seedbedAssortCrit C I ∧ seedbedAssortCrit C I < 1 := by
  have hCC : 0 < uCC I := lt_of_lt_of_le zero_lt_one (uCC_ge_one I)
  have hRisk : 0 < defectRisk C I := defectRisk_pos C I
  unfold seedbedAssortCrit
  exact ⟨div_pos hRisk (add_pos hCC hRisk), (div_lt_one (add_pos hCC hRisk)).mpr (by linarith)⟩

theorem seedbedTipping_zero (C : StagePayoffCore) (I : InterfaceKnobs) :
    seedbedTipping C I 0 = tippingThreshold C I := by
  unfold seedbedTipping tippingThreshold
  ring

/-- **Seedbed Strictly Lowers Tipping Threshold (`seedbed_strictly_lowers_tipping_threshold`):**
For ANY `(C, I)` with `0 < coopSurplus C I` and ANY positive seedbed assortment `0 < a < 1`:
1. `seedbedTipping C I a < tippingThreshold C I` strictly by the exact drop
   `a * uCC I / ((1 - a) * (coopSurplus C I + defectRisk C I))`;
2. Whenever `0 < a < seedbedAssortCrit C I`, `seedbedTipping C I a` stays in `(0, tippingThreshold C I)`. -/
theorem seedbed_strictly_lowers_tipping_threshold (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    tippingThreshold C I - seedbedTipping C I a =
      a * uCC I / ((1 - a) * (coopSurplus C I + defectRisk C I)) ∧
    seedbedTipping C I a < tippingThreshold C I ∧
    (a < seedbedAssortCrit C I → 0 < seedbedTipping C I a) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hDen : 0 < coopSurplus C I + defectRisk C I := add_pos hSurplus (defectRisk_pos C I)
  have hCC : 0 < uCC I := lt_of_lt_of_le zero_lt_one (uCC_ge_one I)
  have hDrop : tippingThreshold C I - seedbedTipping C I a =
      a * uCC I / ((1 - a) * (coopSurplus C I + defectRisk C I)) := by
    unfold tippingThreshold seedbedTipping
    have h1aNe : 1 - a ≠ 0 := h1a.ne'
    have hDenNe : coopSurplus C I + defectRisk C I ≠ 0 := hDen.ne'
    field_simp [h1aNe, hDenNe]
    ring
  have hDropPos : 0 < a * uCC I / ((1 - a) * (coopSurplus C I + defectRisk C I)) :=
    div_pos (mul_pos ha0 hCC) (mul_pos h1a hDen)
  refine ⟨hDrop, by linarith, fun haLt => ?_⟩
  have hSumPos : 0 < uCC I + defectRisk C I := add_pos hCC (defectRisk_pos C I)
  have hNumPos : 0 < (1 - a) * defectRisk C I - a * uCC I := by
    unfold seedbedAssortCrit at haLt
    have hMul : a * (uCC I + defectRisk C I) < defectRisk C I := (lt_div_iff₀ hSumPos).mp haLt
    linarith
  unfold seedbedTipping
  exact div_pos hNumPos (mul_pos h1a hDen)

/-- Baseline-shifted positive seedbed replicator step (shift `base > defectRisk C I` guarantees
    strictly positive returns across `[0, 1]`). -/
noncomputable def seedbedReplicatorStep (C : StagePayoffCore) (I : InterfaceKnobs)
    (a base x : ℝ) : ℝ :=
  replicatorStep (base + seedbedCoopReturn C I a x) (base + seedbedDefectReturn C I a x) x

/-- `n`-step orbit of coalition share under protected seedbed replicator `seedbedReplicatorStep`. -/
noncomputable def seedbedReplicatorOrbit (C : StagePayoffCore) (I : InterfaceKnobs)
    (a base x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => seedbedReplicatorStep C I a base (seedbedReplicatorOrbit C I a base x₀ n)

/-- **Constructive Protected Seedbed Invasion, Hysteresis Survival, & `止戈` Coexistence
(`seedbed_invasion_and_hysteresis_survival`):**
Whenever `0 < coopSurplus C I` and seedbed assortment exceeds `seedbedAssortCrit C I < a < 1`,
with positive baseline shift `base > defectRisk C I` and matched unassisted bistable replicator `S`
(`tippingPoint S = tippingThreshold C I`):
1. *Zero-threshold positive seedbed advantage:* for EVERY `x ∈ (0, 1)` (including sub-threshold
   `x₀ < tippingThreshold C I`), `seedbedDefectReturn C I a x < seedbedCoopReturn C I a x` by at
   least uniform margin `Δ_a := a * uCC I - (1 - a) * defectRisk C I > 0`.
2. *Crossing the separatrix in finite time:* from ANY `x₀ ∈ (0, 1)`, the seedbed orbit stays in
   `Viability.Kernel` on `[x₀, 1)` and reaches some `x_T := seedbedReplicatorOrbit ... T` strictly
   above `tippingThreshold C I` (`tippingThreshold C I < x_T ∧ x_T < 1`).
3. *Hysteresis survival after removing seedbed (`a → 0`):* starting the unassisted bistable
   replicator `synergyStep S` from `x_T`, the coalition stays eternally inside `Viability.Kernel`
   on `[x_T, 1)` and converges geometrically to `1`!
4. *`止戈` bounded deterrence & forgiving reopening:* during transition pushback (`1 < k₁ * k₂`),
   `zhigeCoupledProcess` keeps retaliation inside `Viability.Kernel`, and when `C.g ≤ C.δ * I.q`,
   `zhigeHoldVec` and `gc2CoopVec` coexist inside `SelfGenSet (gc2Game ...) 1` with forgiving PPEs. -/
theorem seedbed_invasion_and_hysteresis_survival
    (C : StagePayoffCore) (I : InterfaceKnobs) (hSurplus : 0 < coopSurplus C I)
    {a base x₀ : ℝ} (haCrit : seedbedAssortCrit C I < a) (ha1 : a < 1)
    (hBase : defectRisk C I < base) (hx0 : 0 < x₀) (hx1 : x₀ < 1)
    (S : BistableSynergyParams) (hMatch : tippingPoint S = tippingThreshold C I)
    {cap₁ τ₁ k₁ cap₂ τ₂ k₂ : ℝ} (hcap₁ : 0 ≤ cap₁) (hcap₂ : 0 ≤ cap₂)
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hEsc : 1 < k₁ * k₂)
    {p₀ : ℝ × ℝ} (hp₀Box : |p₀.1| ≤ cap₁ ∧ |p₀.2| ≤ cap₂) (hp₀Ne : p₀ ≠ (0, 0)) (R : ℝ)
    (hZhige : C.g ≤ C.δ * I.q) :
    (∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      0 < a * uCC I - (1 - a) * defectRisk C I ∧
      a * uCC I - (1 - a) * defectRisk C I ≤
        seedbedCoopReturn C I a x - seedbedDefectReturn C I a x) ∧
    Becoming.Viability.Kernel (detProcess (seedbedReplicatorStep C I a base))
      (fun x => x₀ ≤ x ∧ x < 1) x₀ ∧
    (∃ T : ℕ,
      let xT := seedbedReplicatorOrbit C I a base x₀ T
      tippingThreshold C I < xT ∧ xT < 1 ∧
      Becoming.Viability.Kernel (detProcess (synergyStep S)) (fun x => xT ≤ x ∧ x < 1) xT ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < synergyOrbit S xT n)) ∧
    (Becoming.Viability.Kernel (zhigeCoupledProcess cap₁ τ₁ k₁ cap₂ τ₂ k₂)
      (fun p => |p.1| ≤ cap₁ ∧ |p.2| ≤ cap₂) p₀ ∧
     gc2CoopVec (toGC2Spec C I.q I.hqHalf I.hq1) ∈
       SelfGenSet (gc2Game (toGC2Spec C I.q I.hqHalf I.hq1)) 1 ∧
     zhigeHoldVec (toGC2Spec C I.q I.hqHalf I.hq1) ∈
       SelfGenSet (gc2Game (toGC2Spec C I.q I.hqHalf I.hq1)) 1) := by
  have hCC : 0 < uCC I := lt_of_lt_of_le zero_lt_one (uCC_ge_one I)
  have hRisk : 0 < defectRisk C I := defectRisk_pos C I
  have ha0 : 0 < a := lt_trans (seedbedAssortCrit_mem_Ioo C I).1 haCrit
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hDen : 0 < coopSurplus C I + defectRisk C I := add_pos hSurplus hRisk
  let Δ : ℝ := a * uCC I - (1 - a) * defectRisk C I
  have hΔPos : 0 < Δ := by
    dsimp only [Δ]
    unfold seedbedAssortCrit at haCrit
    have hMul : defectRisk C I < a * (uCC I + defectRisk C I) :=
      (div_lt_iff₀ (add_pos hCC hRisk)).mp haCrit
    linarith
  have hGapGe : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      Δ ≤ seedbedCoopReturn C I a x - seedbedDefectReturn C I a x := by
    intro x hx0' _
    rw [seedbedReturnGap_eq]
    have hNonneg : 0 ≤ (1 - a) * (coopSurplus C I + defectRisk C I) * x :=
      mul_nonneg (mul_nonneg h1a.le hDen.le) hx0'
    dsimp only [Δ]
    linarith
  have hCoopPos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < base + seedbedCoopReturn C I a x := by
    intro x hx0' hx1'
    unfold seedbedCoopReturn
    have hTerm1 : 0 ≤ (a + (1 - a) * x) * uCC I :=
      mul_nonneg (add_nonneg ha0.le (mul_nonneg h1a.le hx0')) hCC.le
    have hCoeff : (1 - a) * (1 - x) ≤ 1 := by nlinarith
    have hUCD : uCD C I = -defectRisk C I := by unfold defectRisk uDD; ring
    rw [hUCD]
    have hMul : (1 - a) * (1 - x) * (-defectRisk C I) ≥ -defectRisk C I := by nlinarith
    linarith
  have hDefPos : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 < base + seedbedDefectReturn C I a x := by
    intro x hx0' _
    unfold seedbedDefectReturn uDD
    have hTerm : 0 ≤ (1 - a) * x * uDC C I :=
      mul_nonneg (mul_nonneg h1a.le hx0') (uDC_pos C I).le
    linarith
  have hCoopLe : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → base + seedbedCoopReturn C I a x ≤ base + uCC I := by
    intro x hx0' hx1'
    unfold seedbedCoopReturn
    have hCoeff : a + (1 - a) * x ≤ 1 := by nlinarith
    have hTerm1 : (a + (1 - a) * x) * uCC I ≤ 1 * uCC I :=
      mul_le_mul_of_nonneg_right hCoeff hCC.le
    have hUCD : uCD C I = -defectRisk C I := by unfold defectRisk uDD; ring
    rw [hUCD]
    have hTerm2 : (1 - a) * (1 - x) * (-defectRisk C I) ≤ 0 := by nlinarith
    linarith
  have hStepInc : ∀ x : ℝ, 0 < x → x < 1 →
      x < seedbedReplicatorStep C I a base x ∧ seedbedReplicatorStep C I a base x < 1 := by
    intro x h0 h1
    have hwW := hCoopPos x h0.le h1.le
    have hwN := hDefPos x h0.le h1.le
    have hIoo := replicatorStep_mem_Ioo hwW hwN h0 h1
    have hD := replicatorStep_denom_pos hwW hwN h0.le h1.le
    have hDiff : 0 < seedbedReplicatorStep C I a base x - x := by
      unfold seedbedReplicatorStep
      rw [replicatorStep_sub_self hD.ne']
      have hSub : (base + seedbedCoopReturn C I a x) - (base + seedbedDefectReturn C I a x) =
          seedbedCoopReturn C I a x - seedbedDefectReturn C I a x := by ring
      rw [hSub]
      have hPosGap : 0 < seedbedCoopReturn C I a x - seedbedDefectReturn C I a x :=
        lt_of_lt_of_le hΔPos (hGapGe x h0.le h1.le)
      exact div_pos (mul_pos (mul_pos h0 (sub_pos.mpr h1)) hPosGap) hD
    exact ⟨by linarith, hIoo.2⟩
  have hCert : Becoming.Viability.Certificate (detProcess (seedbedReplicatorStep C I a base))
      (fun x => x₀ ≤ x ∧ x < 1) (fun x => x₀ ≤ x ∧ x < 1) := by
    refine ⟨fun _ hx => hx, fun s _ t hStep hs => ?_⟩
    subst hStep
    have hsPos : 0 < s := lt_of_lt_of_le hx0 hs.1
    obtain ⟨hInc, hLt1⟩ := hStepInc s hsPos hs.2
    exact ⟨le_trans hs.1 hInc.le, hLt1⟩
  have hKern := hCert.kernel ⟨le_rfl, hx1⟩
  have hOrbIoo : ∀ n : ℕ, 0 < seedbedReplicatorOrbit C I a base x₀ n ∧
      seedbedReplicatorOrbit C I a base x₀ n < 1 := by
    intro n
    induction n with
    | zero => exact ⟨hx0, hx1⟩
    | succ n ih =>
      obtain ⟨hInc, hLt1⟩ := hStepInc _ ih.1 ih.2
      exact ⟨lt_trans ih.1 hInc, hLt1⟩
  -- Geometric convergence to 1 under uniform ratio `σ = 1 - Δ / (base + uCC I)`
  have hMaxPos : 0 < base + uCC I := by linarith
  have hΔLtMax : Δ < base + uCC I := by
    dsimp only [Δ]
    have hAU : a * uCC I < uCC I := by nlinarith
    have hNeg : 0 < (1 - a) * defectRisk C I := mul_pos h1a hRisk
    linarith
  let σ : ℝ := 1 - Δ / (base + uCC I)
  have hσPos : 0 < σ := by
    dsimp only [σ]
    have hLt1 : Δ / (base + uCC I) < 1 := (div_lt_one hMaxPos).mpr hΔLtMax
    linarith
  have hσLt1 : σ < 1 := by
    dsimp only [σ]
    have hPos : 0 < Δ / (base + uCC I) := div_pos hΔPos hMaxPos
    linarith
  have hInvOdds : ∀ n : ℕ,
      (1 - seedbedReplicatorOrbit C I a base x₀ n) / seedbedReplicatorOrbit C I a base x₀ n ≤
        σ ^ n * ((1 - x₀) / x₀) := by
    intro n
    induction n with
    | zero => simp [seedbedReplicatorOrbit]
    | succ n ih =>
      obtain ⟨hn0, hn1⟩ := hOrbIoo n
      dsimp only [seedbedReplicatorOrbit, seedbedReplicatorStep]
      have hwW := hCoopPos _ hn0.le hn1.le
      have hwN := hDefPos _ hn0.le hn1.le
      rw [replicatorStep_invOdds hwW hwN hn0 hn1]
      have hRatio : (base + seedbedDefectReturn C I a (seedbedReplicatorOrbit C I a base x₀ n)) /
          (base + seedbedCoopReturn C I a (seedbedReplicatorOrbit C I a base x₀ n)) ≤ σ := by
        have hGapN := hGapGe _ hn0.le hn1.le
        have hLeM := hCoopLe _ hn0.le hn1.le
        have hFrac : Δ / (base + uCC I) ≤ Δ / (base + seedbedCoopReturn C I a (seedbedReplicatorOrbit C I a base x₀ n)) :=
          div_le_div_of_nonneg_left hΔPos.le hwW hLeM
        have hSplit :
            (base + seedbedDefectReturn C I a (seedbedReplicatorOrbit C I a base x₀ n)) /
              (base + seedbedCoopReturn C I a (seedbedReplicatorOrbit C I a base x₀ n)) ≤
              1 - Δ / (base + seedbedCoopReturn C I a (seedbedReplicatorOrbit C I a base x₀ n)) := by
          rw [div_le_iff₀ hwW]
          have hMul : (1 - Δ / (base + seedbedCoopReturn C I a (seedbedReplicatorOrbit C I a base x₀ n))) *
              (base + seedbedCoopReturn C I a (seedbedReplicatorOrbit C I a base x₀ n)) =
              (base + seedbedCoopReturn C I a (seedbedReplicatorOrbit C I a base x₀ n)) - Δ := by
            field_simp [hwW.ne']
          linarith
        dsimp only [σ]
        linarith
      have hNonneg : 0 ≤ (1 - seedbedReplicatorOrbit C I a base x₀ n) / seedbedReplicatorOrbit C I a base x₀ n :=
        div_nonneg (sub_pos.mpr hn1).le hn0.le
      calc
        (base + seedbedDefectReturn C I a (seedbedReplicatorOrbit C I a base x₀ n)) /
            (base + seedbedCoopReturn C I a (seedbedReplicatorOrbit C I a base x₀ n)) *
            ((1 - seedbedReplicatorOrbit C I a base x₀ n) / seedbedReplicatorOrbit C I a base x₀ n)
            ≤ σ * ((1 - seedbedReplicatorOrbit C I a base x₀ n) / seedbedReplicatorOrbit C I a base x₀ n) :=
          mul_le_mul_of_nonneg_right hRatio hNonneg
        _ ≤ σ * (σ ^ n * ((1 - x₀) / x₀)) := mul_le_mul_of_nonneg_left ih hσPos.le
        _ = σ ^ (n + 1) * ((1 - x₀) / x₀) := by rw [pow_succ', mul_assoc]
  have hCross : ∃ T : ℕ,
      let xT := seedbedReplicatorOrbit C I a base x₀ T
      tippingThreshold C I < xT ∧ xT < 1 ∧
      Becoming.Viability.Kernel (detProcess (synergyStep S)) (fun x => xT ≤ x ∧ x < 1) xT ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < synergyOrbit S xT n) := by
    have hTipLt1 : tippingThreshold C I < 1 := (tippingThreshold_mem_Ioo C I hSurplus).2
    have hGap1 : 0 < 1 - tippingThreshold C I := sub_pos.mpr hTipLt1
    obtain ⟨T, hT⟩ := geom_pow_eventually_lt hσPos.le hσLt1
      (div_nonneg (sub_pos.mpr hx1).le hx0.le) (1 - tippingThreshold C I) hGap1
    refine ⟨T, ?_⟩
    dsimp only
    obtain ⟨hT0, hT1⟩ := hOrbIoo T
    have hLeInv : 1 - seedbedReplicatorOrbit C I a base x₀ T ≤
        (1 - seedbedReplicatorOrbit C I a base x₀ T) / seedbedReplicatorOrbit C I a base x₀ T := by
      rw [le_div_iff₀ hT0]
      nlinarith
    have hTgt : tippingThreshold C I < seedbedReplicatorOrbit C I a base x₀ T := by
      have h1 := hT T le_rfl
      have h2 := hInvOdds T
      linarith
    have hTgtS : tippingPoint S < seedbedReplicatorOrbit C I a base x₀ T := by
      rw [hMatch]; exact hTgt
    obtain ⟨hSKern, _, _, _, _, hSConv⟩ :=
      (synergyOrbit_two_basins_at_tippingPoint S).2.2.2 _ hTgtS hT1
    exact ⟨hTgt, hT1, hSKern, hSConv⟩
  have hSat := saturated_zhige_pushback_deters_predator_and_bounds_mutual_loop
    (τ₁ := τ₁) (τ₂ := τ₂) hcap₁ hcap₂ hk₁ hk₂ hEsc hp₀Box hp₀Ne R
  have hReopenPrem : (toGC2Spec C I.q I.hqHalf I.hq1).g ≤
      (toGC2Spec C I.q I.hqHalf I.hq1).δ * (1 - (toGC2Spec C I.q I.hqHalf I.hq1).γ) := by
    dsimp only [toGC2Spec]
    linarith
  have hForg := forgiving_zhige_reopening_in_selfGenSet (toGC2Spec C I.q I.hqHalf I.hq1) hReopenPrem
  exact ⟨fun x hx0' hx1' => ⟨hΔPos, hGapGe x hx0' hx1'⟩,
    hKern, hCross, ⟨hSat.1, hForg.2.1, hForg.2.2.1⟩⟩

/-! ## Section 3: Staged Conditional Commitment Strictly Lowers Critical Mass & Headroom -/

/-- Effective tipping threshold under `m`-stage bindingly verified conditional reciprocal
    commitment (splitting per-stage unrecouped sucker risk to `defectRisk C I / m`). -/
noncomputable def stagedTipping (C : StagePayoffCore) (I : InterfaceKnobs) (m : ℕ) : ℝ :=
  (defectRisk C I / (m : ℝ)) / (coopSurplus C I + defectRisk C I / (m : ℝ))

theorem stagedTipping_one (C : StagePayoffCore) (I : InterfaceKnobs) :
    stagedTipping C I 1 = tippingThreshold C I := by
  unfold stagedTipping tippingThreshold
  simp

theorem stagedTipping_eq_div (C : StagePayoffCore) (I : InterfaceKnobs) {m : ℕ} (hm : 0 < m) :
    stagedTipping C I m = defectRisk C I / ((m : ℝ) * coopSurplus C I + defectRisk C I) := by
  have hmPos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  unfold stagedTipping
  field_simp [hmPos.ne']

/-- **Staged Conditional Commitment Strictly Lowers Critical Mass & Headroom
(`staged_commitment_strictly_lowers_threshold_and_headroom`):**
Whenever `0 < coopSurplus C I`:
1. `stagedTipping C I 1 = tippingThreshold C I` (exact recovery of one-shot switching at `m = 1`).
2. Strictly decreasing in stage count `m`: for all `1 ≤ m₁ < m₂`,
   `0 < stagedTipping C I m₂ < stagedTipping C I m₁`; in particular `stagedTipping C I m < tippingThreshold C I`
   for every `m ≥ 2`.
3. **Flips ANY locked basin below `1/2`:** even when `1/2 < tippingThreshold C I`, there exists
   `m ≥ 2` such that `stagedTipping C I m < 1 / 2` (exact iff `defectRisk C I < (m : ℝ) * coopSurplus C I`).
4. **Simultaneous reserve-headroom separation (`SocietalAllostasisDynamics`):** when
   `0 < outlay`, `0 < r₀ - floor < outlay`, and `0 < recovery`, one-shot switching breaches `floor`
   (`r₀ - outlay < floor`), whereas there exists `N > 0` keeping every stage nadir `≥ floor` while
   completing full switching outlay `N * (outlay / N) = outlay`. -/
theorem staged_commitment_strictly_lowers_threshold_and_headroom
    (C : StagePayoffCore) (I : InterfaceKnobs) (hSurplus : 0 < coopSurplus C I)
    (r₀ floor outlay recovery : ℝ)
    (hOutlay : 0 < outlay) (hHead : 0 < r₀ - floor) (hRec : 0 < recovery)
    (hBig : r₀ - floor < outlay) :
    stagedTipping C I 1 = tippingThreshold C I ∧
    (∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ < m₂ →
      0 < stagedTipping C I m₂ ∧ stagedTipping C I m₂ < stagedTipping C I m₁) ∧
    (∀ m : ℕ, 1 ≤ m →
      (stagedTipping C I m < 1 / 2 ↔ defectRisk C I < (m : ℝ) * coopSurplus C I)) ∧
    (∃ m : ℕ, 2 ≤ m ∧ stagedTipping C I m < 1 / 2) ∧
    (r₀ - outlay < floor ∧
     ∃ N : ℕ, 0 < N ∧
       (∀ k : ℕ, k < N → floor ≤ stageNadir r₀ (outlay / (N : ℝ)) recovery k) ∧
       (N : ℝ) * (outlay / (N : ℝ)) = outlay) := by
  have hRisk : 0 < defectRisk C I := defectRisk_pos C I
  have hMono : ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ < m₂ →
      0 < stagedTipping C I m₂ ∧ stagedTipping C I m₂ < stagedTipping C I m₁ := by
    intro m₁ m₂ hm1 hlt
    have hm1Pos : 0 < m₁ := by omega
    have hm2Pos : 0 < m₂ := by omega
    rw [stagedTipping_eq_div C I hm1Pos, stagedTipping_eq_div C I hm2Pos]
    have h1 : (0 : ℝ) < (m₁ : ℝ) := Nat.cast_pos.mpr hm1Pos
    have h2 : (0 : ℝ) < (m₂ : ℝ) := Nat.cast_pos.mpr hm2Pos
    have hCastLt : (m₁ : ℝ) < (m₂ : ℝ) := Nat.cast_lt.mpr hlt
    have hD1 : 0 < (m₁ : ℝ) * coopSurplus C I + defectRisk C I := add_pos (mul_pos h1 hSurplus) hRisk
    have hD2 : 0 < (m₂ : ℝ) * coopSurplus C I + defectRisk C I := add_pos (mul_pos h2 hSurplus) hRisk
    refine ⟨div_pos hRisk hD2, ?_⟩
    rw [div_lt_div_iff₀ hD2 hD1]
    have hMul : (m₁ : ℝ) * coopSurplus C I < (m₂ : ℝ) * coopSurplus C I :=
      mul_lt_mul_of_pos_right hCastLt hSurplus
    nlinarith
  have hHalfIff : ∀ m : ℕ, 1 ≤ m →
      (stagedTipping C I m < 1 / 2 ↔ defectRisk C I < (m : ℝ) * coopSurplus C I) := by
    intro m hm
    have hmPos : 0 < m := by omega
    rw [stagedTipping_eq_div C I hmPos]
    have hD : 0 < (m : ℝ) * coopSurplus C I + defectRisk C I :=
      add_pos (mul_pos (Nat.cast_pos.mpr hmPos) hSurplus) hRisk
    rw [div_lt_div_iff₀ hD (by norm_num)]
    constructor <;> intro h <;> linarith
  have hExM : ∃ m : ℕ, 2 ≤ m ∧ stagedTipping C I m < 1 / 2 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (defectRisk C I / coopSurplus C I)
    refine ⟨max M 2, le_max_right M 2, ?_⟩
    have hm1 : 1 ≤ max M 2 := le_trans (by decide : 1 ≤ 2) (le_max_right M 2)
    rw [hHalfIff (max M 2) hm1]
    have hLtM : defectRisk C I < (M : ℝ) * coopSurplus C I := (div_lt_iff₀ hSurplus).mp hM
    have hLeCast : (M : ℝ) ≤ ((max M 2 : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left M 2)
    nlinarith
  have hDich := big_bang_vs_staged_reform_dichotomy r₀ floor outlay recovery hOutlay hHead hRec hBig
  obtain ⟨N, hNPos, hNH, hNR⟩ := hDich.2.2
  have hStg := hDich.2.1 N hNPos hNH hNR
  exact ⟨stagedTipping_one C I, hMono, hHalfIff, hExM, ⟨hDich.1, N, hNPos, hStg.1, hStg.2⟩⟩

/-- **Anti-Tautology Wall — Equivocable / Unverified Stages Collapse Threshold Gain
(`unverified_staged_equivocation_collapses_gain`):**
If stage verification fails binding (`FPC3` `PerfectBinding` absent) so a defector equivocates and
accumulates all `m` per-stage exposures `m * (defectRisk C I / m)`, total exposure reverts to
`defectRisk C I` and the tipping threshold collapses identically back to `tippingThreshold C I`. -/
theorem unverified_staged_equivocation_collapses_gain
    (C : StagePayoffCore) (I : InterfaceKnobs) {m : ℕ} (hm : 0 < m) :
    let equivExposure := (m : ℝ) * (defectRisk C I / (m : ℝ))
    equivExposure = defectRisk C I ∧
    equivExposure / (coopSurplus C I + equivExposure) = tippingThreshold C I := by
  intro equivExposure
  have hmNe : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hEq : equivExposure = defectRisk C I := by
    dsimp only [equivExposure]
    field_simp [hmNe]
  exact ⟨hEq, by rw [hEq]; rfl⟩

/-! ## Section 4: Stochastic Basin Crossing & Finite-Population KMR Flip (`FPC2` / `FrontierB`) -/

/-- Exact one-step upward probability in `kmrTrans` above `criticalCoalitionMass N C I` is `1 - ε`. -/
theorem kmrTrans_up_step_above_eq (N : ℕ) (hN : 2 ≤ N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) (ε : ℝ) {j : ℕ}
    (hjGe : criticalCoalitionMass N C I ≤ j) (hjLt : j < N) :
    kmrTrans N C I ε ⟨j, by omega⟩ ⟨j + 1, by omega⟩ = 1 - ε := by
  have hN0 : N ≠ 0 := by omega
  have hjPos : j ≠ 0 := by
    unfold criticalCoalitionMass at hjGe
    omega
  have hDrift : kmrDriftUp N C I j :=
    (kmrDriftUp_iff_gt_thresholdIdx N (by omega) C I hSurplus j).mpr (by
      unfold criticalCoalitionMass at hjGe
      unfold kmrThresholdIdx
      omega)
  unfold kmrTrans kmrBirth
  rw [if_neg hN0, if_pos rfl, if_neg hjPos, if_pos hDrift]

/-- Exact one-step upward probability in `kmrTrans` below `criticalCoalitionMass N C I` is `ε`. -/
theorem kmrTrans_up_step_below_eq (N : ℕ) (hN : 2 ≤ N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) (ε : ℝ) {j : ℕ}
    (hjLtCrit : j < criticalCoalitionMass N C I) (hjLtN : j < N) :
    kmrTrans N C I ε ⟨j, by omega⟩ ⟨j + 1, by omega⟩ = ε := by
  have hN0 : N ≠ 0 := by omega
  have hNotDrift : ¬ kmrDriftUp N C I j := by
    rw [kmrDriftUp_iff_gt_thresholdIdx N (by omega) C I hSurplus j]
    unfold criticalCoalitionMass at hjLtCrit
    unfold kmrThresholdIdx
    omega
  unfold kmrTrans kmrBirth
  rw [if_neg hN0, if_pos rfl, if_neg hNotDrift]
  split_ifs <;> rfl

/-- Exact path probability of the direct `steps`-step upward drift trajectory from coalition size
    `k` to `k + steps` in `kmrTrans N C I ε`. -/
noncomputable def directUpPathProb (N : ℕ) (C : StagePayoffCore) (I : InterfaceKnobs) (ε : ℝ)
    (k steps : ℕ) (hBound : k + steps ≤ N) : ℝ :=
  ∏ i : Fin steps,
    kmrTrans N C I ε ⟨k + i.1, by omega⟩ ⟨k + i.1 + 1, by omega⟩

/-- **Stochastic Basin Crossing & Finite-Population KMR Equilibrium-Selection Flip
(`stochastic_basin_crossing_and_kmr_flip`):**
1. *Above critical mass (`criticalCoalitionMass N C I ≤ k ≤ N`):* the direct `(N - k)`-step upward
   path probability in `kmrTrans N C I ε` equals `(1 - ε) ^ (N - k)` and converges to `1` as `ε → 0⁺`.
2. *From all-defect `0` across the separatrix:* the direct `kmrResistToCoop`-step escape path
   probability equals `ε ^ (kmrResistToCoop N C I)` and converges to `0` as `ε → 0⁺`.
3. *Full KMR stationary flip under invariant stage returns:* on `fixedStageCore` at `N = 10`,
   shifting structural interface knobs from `subcriticalKnobs` (`x* = 16/21`) to `supercriticalKnobs`
   (`x* = 1/7`) keeps `gc2StageReturn` identically invariant while flipping the unique `ε → 0⁺`
   Markov stationary limit from `δ_0` (locked meta-attractor) to `δ_10` (cooperative basin)! -/
theorem stochastic_basin_crossing_and_kmr_flip
    (N k : ℕ) (hN : 2 ≤ N) (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I)
    (hkGe : criticalCoalitionMass N C I ≤ k) (hkLe : k ≤ N) :
    (∀ ε : ℝ, directUpPathProb N C I ε k (N - k) (by omega) = (1 - ε) ^ (N - k)) ∧
    Tendsto (fun ε : ℝ => directUpPathProb N C I ε k (N - k) (by omega))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
    (∀ ε : ℝ, directUpPathProb N C I ε 0 (kmrResistToCoop N C I)
        (by
          have hLt := kmrThresholdIdx_lt N (by omega) C I hSurplus
          unfold kmrResistToCoop; omega) = ε ^ (kmrResistToCoop N C I)) ∧
    Tendsto (fun ε : ℝ => directUpPathProb N C I ε 0 (kmrResistToCoop N C I)
        (by
          have hLt := kmrThresholdIdx_lt N (by omega) C I hSurplus
          unfold kmrResistToCoop; omega))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
    ((gc2Game (toGC2Spec fixedStageCore subcriticalKnobs.q subcriticalKnobs.hqHalf
        subcriticalKnobs.hq1)).stageReturn =
      (gc2Game (toGC2Spec fixedStageCore supercriticalKnobs.q supercriticalKnobs.hqHalf
        supercriticalKnobs.hq1)).stageReturn ∧
     Tendsto (fun ε => kmrStationary 10 fixedStageCore subcriticalKnobs ε 0)
       (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
     Tendsto (fun ε => kmrStationary 10 fixedStageCore supercriticalKnobs ε (Fin.last 10))
       (nhdsWithin 0 (Ioi 0)) (nhds 1)) := by
  have hAboveEq : ∀ ε : ℝ, directUpPathProb N C I ε k (N - k) (by omega) = (1 - ε) ^ (N - k) := by
    intro ε
    unfold directUpPathProb
    have hCon : ∀ i : Fin (N - k),
        kmrTrans N C I ε ⟨k + i.1, by omega⟩ ⟨k + i.1 + 1, by omega⟩ = 1 - ε := by
      intro i
      exact kmrTrans_up_step_above_eq N hN C I hSurplus ε (by omega) (by omega)
    simp_rw [hCon]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hAboveLim : Tendsto (fun ε : ℝ => directUpPathProb N C I ε k (N - k) (by omega))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    simp_rw [hAboveEq]
    have hId : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hSub : Tendsto (fun ε : ℝ => 1 - ε) (nhdsWithin 0 (Ioi 0)) (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hId
    simpa using hSub.pow (N - k)
  have hResLeN : 0 + kmrResistToCoop N C I ≤ N := by
    have hLt := kmrThresholdIdx_lt N (by omega) C I hSurplus
    unfold kmrResistToCoop
    omega
  have hBelowEq : ∀ ε : ℝ, directUpPathProb N C I ε 0 (kmrResistToCoop N C I) hResLeN =
      ε ^ (kmrResistToCoop N C I) := by
    intro ε
    unfold directUpPathProb
    have hCon : ∀ i : Fin (kmrResistToCoop N C I),
        kmrTrans N C I ε ⟨0 + i.1, by omega⟩ ⟨0 + i.1 + 1, by omega⟩ = ε := by
      intro i
      exact kmrTrans_up_step_below_eq N hN C I hSurplus ε
        (by rw [criticalCoalitionMass_eq_kmrResistToCoop]; omega) (by omega)
    simp_rw [hCon]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hBelowLim : Tendsto (fun ε : ℝ => directUpPathProb N C I ε 0 (kmrResistToCoop N C I) hResLeN)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simp_rw [hBelowEq]
    have hId : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hPos : kmrResistToCoop N C I ≠ 0 := by unfold kmrResistToCoop; omega
    simpa [zero_pow hPos] using hId.pow (kmrResistToCoop N C I)
  have hFlip := interface_knobs_flip_markov_stationary_limit
  exact ⟨hAboveEq, hAboveLim, hBelowEq, hBelowLim,
    ⟨hFlip.1, hFlip.2.2.2.2.2.2.1.1, hFlip.2.2.2.2.2.2.2.1⟩⟩

/-! ## Section 5: Concrete Fixed-Stage Witness Separating Locked Wall vs. Constructive Bridge -/

/-- Concrete matched `BistableSynergyParams` whose `tippingPoint` equals `16/21`
    (matching `tippingThreshold fixedStageCore subcriticalKnobs`). -/
noncomputable def subcriticalMatchedSynergy : BistableSynergyParams where
  w₀ := 2
  b₀ := 0
  s := 21 / 10
  c := 16 / 10
  hb₀ := by norm_num
  hs := by norm_num
  hw₀ := by norm_num
  hcw := by norm_num
  hSubCrit := by norm_num
  hSuperCrit := by norm_num

theorem subcriticalMatchedSynergy_tipping :
    tippingPoint subcriticalMatchedSynergy = tippingThreshold fixedStageCore subcriticalKnobs := by
  have hTip : tippingThreshold fixedStageCore subcriticalKnobs = 16 / 21 := by
    unfold tippingThreshold coopSurplus defectRisk uCC uDC uCD uDD fixedStageCore subcriticalKnobs
    norm_num
  rw [hTip]
  unfold tippingPoint subcriticalMatchedSynergy
  norm_num

/-- **Concrete Fixed-Stage Rational Separation Witness (`concrete_transition_separation_witness`):**
On `fixedStageCore` (`g = 1/2, l = 4, δ = 4/5`) under `subcriticalKnobs` (`x* = 16/21 > 1/2`,
`criticalCoalitionMass 10 = 8`):
1. *Unilateral / sub-threshold wall:* a coalition of size `k = 2 < 8` (`x₀ = 1/5 < 16/21`) suffers
   strict positive exploitation deficit, decays geometrically to `0`, and drains reserve `r₀ = 5`
   strictly below `floor = 1` in finite steps.
2. *Seedbed invasion + hysteresis:* raising internal assortment to `a = 4/5 > seedbedAssortCrit`
   drives the SAME initial share `x₀ = 1/5` above `16/21` in finite steps, after which removing the
   seedbed (`a → 0`) STILL converges geometrically to `1`!
3. *Staged commitment flip:* splitting into `m = 4` bindingly verified stages drops
   `stagedTipping fixedStageCore subcriticalKnobs 4 = 16/36 = 4/9 < 1/2 < 16/21`! -/
theorem concrete_transition_separation_witness :
    tippingThreshold fixedStageCore subcriticalKnobs = 16 / 21 ∧
    criticalCoalitionMass 10 fixedStageCore subcriticalKnobs = 8 ∧
    (0 < exitDeficit fixedStageCore subcriticalKnobs ((2 : ℝ) / (10 : ℝ)) ∧
     ∃ T : ℕ, subthresholdReserve fixedStageCore subcriticalKnobs subcriticalMatchedSynergy
       5 ((2 : ℝ) / (10 : ℝ)) T < 1) ∧
    (seedbedAssortCrit fixedStageCore subcriticalKnobs < (4 : ℝ) / 5 ∧
     ∃ T : ℕ,
       let xT := seedbedReplicatorOrbit fixedStageCore subcriticalKnobs (4 / 5) 5 (1 / 5) T
       tippingThreshold fixedStageCore subcriticalKnobs < xT ∧ xT < 1 ∧
       Becoming.Viability.Kernel (detProcess (synergyStep subcriticalMatchedSynergy))
         (fun x => xT ≤ x ∧ x < 1) xT) ∧
    stagedTipping fixedStageCore subcriticalKnobs 4 < 1 / 2 ∧
    stagedTipping fixedStageCore subcriticalKnobs 4 <
      tippingThreshold fixedStageCore subcriticalKnobs := by
  have hTip : tippingThreshold fixedStageCore subcriticalKnobs = 16 / 21 := by
    unfold tippingThreshold coopSurplus defectRisk uCC uDC uCD uDD fixedStageCore subcriticalKnobs
    norm_num
  have hSurplus : 0 < coopSurplus fixedStageCore subcriticalKnobs := by
    unfold coopSurplus uCC uDC fixedStageCore subcriticalKnobs
    norm_num
  have hCrit : criticalCoalitionMass 10 fixedStageCore subcriticalKnobs = 8 := by
    rw [criticalCoalitionMass_eq_kmrResistToCoop]
    exact interface_knobs_flip_markov_stationary_limit.2.2.1
  have hStrict : ((2 : ℝ) / (10 : ℝ)) < tippingThreshold fixedStageCore subcriticalKnobs := by
    rw [hTip]; norm_num
  have hWall := unilateral_and_subthreshold_exit_eaten_wall 10 2 (by decide) (by decide)
    fixedStageCore subcriticalKnobs hSurplus (by omega) hStrict
    subcriticalMatchedSynergy subcriticalMatchedSynergy_tipping 5 1 gc3WitnessAbove
  have hACrit : seedbedAssortCrit fixedStageCore subcriticalKnobs < (4 : ℝ) / 5 := by
    unfold seedbedAssortCrit defectRisk uCC uCD uDD fixedStageCore subcriticalKnobs
    norm_num
  have hBase : defectRisk fixedStageCore subcriticalKnobs < 5 := by
    unfold defectRisk uCD uDD fixedStageCore subcriticalKnobs
    norm_num
  have hZhige : fixedStageCore.g ≤ fixedStageCore.δ * subcriticalKnobs.q := by
    unfold fixedStageCore subcriticalKnobs
    norm_num
  have hSeed := seedbed_invasion_and_hysteresis_survival fixedStageCore subcriticalKnobs hSurplus
    hACrit (by norm_num) hBase (x₀ := (1 : ℝ) / 5) (by norm_num) (by norm_num)
    subcriticalMatchedSynergy subcriticalMatchedSynergy_tipping
    (cap₁ := 1) (τ₁ := 1 / 4) (k₁ := 2) (cap₂ := 1) (τ₂ := 1 / 4) (k₂ := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (p₀ := (1 / 2, 1 / 2)) (by norm_num) (by norm_num) 10 hZhige
  obtain ⟨T, hTgt, hT1, hTKern, _⟩ := hSeed.2.2.1
  have hStg4 : stagedTipping fixedStageCore subcriticalKnobs 4 = 4 / 9 := by
    rw [stagedTipping_eq_div fixedStageCore subcriticalKnobs (by decide)]
    unfold coopSurplus defectRisk uCC uDC uCD uDD fixedStageCore subcriticalKnobs
    norm_num
  refine ⟨hTip, hCrit, ⟨hWall.1, hWall.2.2.2.1⟩, ⟨hACrit, T, hTgt, hT1, hTKern⟩, ?_, ?_⟩
  · rw [hStg4]; norm_num
  · rw [hStg4, hTip]; norm_num

end TransitionEscape.CoalitionBasinDynamics
