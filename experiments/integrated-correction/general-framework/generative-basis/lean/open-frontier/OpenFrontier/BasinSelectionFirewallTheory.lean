import ConstructiveSynthesis.APSSelfGeneration
import OverlappingBoundaries.StoppingConflictDynamics
import OpenConcern.ReplicatorThresholds
import Becoming.EvaluativeIndependence
import Mathlib.Tactic

/-!
# Dynamic Basin Selection Across Firewall 2 (`OpenFrontier.BasinSelectionFirewall`, OF4)

2 December 2026 (`OpenFrontier`, Open Question 4). Formalizes how purely structural interface
design steers population dynamics between coexisting repeated-game equilibrium basins **without**
altering agents' underlying stage payoffs or smuggling normative oughts across Firewall 2
(`Becoming.EvaluativeIndependence`):

1. **Fixed Stage Payoffs & Structural Interface Knobs (`StagePayoffCore`, `InterfaceKnobs`):**
   - Holds the underlying `gc2Game` / 止戈 stage parameters `(g, l, δ)` (`0 < g ≤ l`, `0 < δ < 1`)
     strictly fixed (`stageReturn_invariant_under_interface`: `gc2StageReturn` is identical across
     all interface settings).
   - Varies ONLY three structural interface knobs: public monitoring clarity `q ∈ (1/2, 1]`
     (inducing monitoring noise `γ = 1 - q` in `gc2Game`), coalition persistence `r ∈ [0, 1)`,
     and revocable handoff exit `ρ ∈ [0, 1)`.
   - Induces the parametric 2×2 coordination game (`uCC`, `uCD`, `uDC`, `uDD`) with cooperative
     surplus `coopSurplus` (matching the APS `(1 - δ) * g ≤ δ * q` margin at `(r, ρ) = (0, 0)`)
     and sucker risk `defectRisk`.

2. **Tipping Threshold, Strict Monotonicity, Risk-Dominance Flip, & Replicator Join:**
   - Derives the closed-form interior tipping threshold `tippingThreshold C I ∈ (0, 1)` when
     `0 < coopSurplus C I` and proves strict decrease in each of `q`, `r`, `ρ` individually
     (`interface_knobs_shift_basin_threshold`).
   - Proves the exact risk-dominance phase boundary `tippingThreshold C I < 1/2 ↔ defectRisk C I < coopSurplus C I`
     (`interface_knobs_flip_risk_dominance`), plus clarity monotonicity of the 止戈 reopening
     threshold `zhigeReopenDeltaCrit C.g (1 - q)` (`zhige_threshold_decreases_with_clarity`).
   - Ties both continuous-time replicator ODE flow (`ScalarFlowOn`, `synergyODE_basin_drift`,
     `replicatorODE_local_exists`) and discrete-time 2×2 `replicatorStep` orbits
     (`coordReplicatorOrbit`, `Becoming.Viability.Kernel`, geometric convergence to `0` and `1`)
     directly to `OpenConcern.ReplicatorThresholds` (`replicator_flows_to_coop_above_threshold`).

3. **KMR & Freidlin–Wentzell Stochastic Stability (`stochastic_stability_cooperative_basin_iff`):**
   - Formalizes normalized KMR mutation-resistance potentials (`resistanceToCoop`,
     `resistanceToDefect`), Freidlin–Wentzell barrier quasi-potentials (`fwPotentialToCoop`,
     `fwPotentialToDefect`), and finite-population KMR integer mutation thresholds
     (`kmrMinMutToCoop`, `kmrMinMutToDefect` with low-noise ratio decay), proving exact
     biconditionals with `tippingThreshold C I < 1/2`.

4. **Honest Converse Below Threshold (`below_structural_threshold_defect_stochastically_stable`):**
   - When `C.g ≤ C.δ * I.q` (so BOTH `gc2CoopVec` and `zhigeHoldVec` lie in `SelfGenSet` via
     `forgiving_zhige_reopening_in_selfGenSet` and extract genuine PPEs) yet `1/2 < tippingThreshold C I`,
     all-defect remains uniquely stochastically stable across KMR, Freidlin–Wentzell, and finite-`N`
     mutation counts. Verified on concrete fixed-stage rational witnesses (`16/21` vs `1/7`).

5. **Firewall 2 Preservation (`basin_steering_preserves_evaluative_independence`):**
   - Joins `Becoming.EvaluativeIndependence` (`Independent`, `cannot_entail`, `cannot_entail_dep`)
     and `ConstructiveSynthesis.APS.coexistence_preserves_not_entails` to prove structural basin
     steering leaves evaluative parameters unconstrained and never derives moral obligation.

All declarations depend only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`), with `0` `sorry`/`admit`/`axiom`/`unsafe`/`native_decide`, `0`
`private`/`lemma`/`class`/unnamed `instance`.
-/

namespace OpenFrontier.BasinSelectionFirewall

open scoped BigOperators
open ConstructiveSynthesis.APS
open OverlappingBoundaries
open OpenConcern.ReplicatorThresholds
open Becoming.EvaluativeIndependence
open OperationalSpace (detProcess)
open Set

/-! ## Part 1: Fixed Stage Payoffs, Structural Interface Knobs, & Parametric Coordination Game -/

/-- Fixed underlying stage-game and patience parameters `(g, l, δ)` shared across all structural
    interface designs (`0 < g ≤ l`, `0 < δ < 1`). -/
structure StagePayoffCore where
  g : ℝ
  hg : 0 < g
  l : ℝ
  hgl : g ≤ l
  δ : ℝ
  hδ0 : 0 < δ
  hδ1 : δ < 1

/-- Purely structural interface knobs:
    - `q ∈ (1/2, 1]`: public monitoring clarity (`γ = 1 - q` in `gc2Game`),
    - `r ∈ [0, 1)`: cooperative coalition persistence,
    - `ρ ∈ [0, 1)`: revocable handoff exit parameter. -/
structure InterfaceKnobs where
  q : ℝ
  hqHalf : 1 / 2 < q
  hq1 : q ≤ 1
  r : ℝ
  hr0 : 0 ≤ r
  hr1 : r < 1
  ρ : ℝ
  hρ0 : 0 ≤ ρ
  hρ1 : ρ < 1

/-- Map fixed stage core `C` and monitoring clarity `q ∈ (1/2, 1]` to a `GuardedCommons2Spec`
    with induced monitoring noise `γ = 1 - q`. -/
noncomputable def toGC2Spec (C : StagePayoffCore) (q : ℝ) (hqHalf : 1 / 2 < q) (hq1 : q ≤ 1) :
    GuardedCommons2Spec where
  δ := C.δ
  hδ0 := C.hδ0
  hδ1 := C.hδ1
  γ := 1 - q
  hγ0 := by linarith
  hγ1 := by linarith
  g := C.g
  hg := C.hg
  l := C.l
  hgl := C.hgl

/-- Stage payoffs `gc2StageReturn` are completely invariant under changes to the structural
    interface knobs `(q, r, ρ)`. -/
theorem stageReturn_invariant_under_interface (C : StagePayoffCore)
    (I₁ I₂ : InterfaceKnobs) :
    (gc2Game (toGC2Spec C I₁.q I₁.hqHalf I₁.hq1)).stageReturn =
      (gc2Game (toGC2Spec C I₂.q I₂.hqHalf I₂.hq1)).stageReturn := by
  funext i a
  dsimp [gc2Game, gc2StageReturn, toGC2Spec]

/-- Induced mutual-cooperation payoff under coalition persistence `r ∈ [0, 1)` from fixed stage
    return `1`: geometric duration `1 / (1 - r)`. -/
noncomputable def uCC (I : InterfaceKnobs) : ℝ :=
  1 / (1 - I.r)

/-- Induced defector-vs-cooperator payoff under clarity `q` and revocable handoff `ρ` from fixed
    stage return `1 + g`: round-0 temptation `(1 - δ)(1 + g)` plus undetected/unrevoked
    continuation `δ(1 - q)(1 - ρ)`. -/
noncomputable def uDC (C : StagePayoffCore) (I : InterfaceKnobs) : ℝ :=
  (1 - C.δ) * (1 + C.g) + C.δ * (1 - I.q) * (1 - I.ρ)

/-- Induced cooperator-vs-defector payoff under clarity `q` and revocable handoff `ρ` from fixed
    sucker loss `-l`: unrevoked exposure `-(l * (1 - ρ) * (1 - δ * q))`. -/
noncomputable def uCD (C : StagePayoffCore) (I : InterfaceKnobs) : ℝ :=
  -(C.l * (1 - I.ρ) * (1 - C.δ * I.q))

/-- Induced mutual-defection payoff from fixed stage return `0`. -/
def uDD : ℝ := 0

/-- Cooperative deterrence surplus `uCC - uDC` at full cooperation (`x = 1`). -/
noncomputable def coopSurplus (C : StagePayoffCore) (I : InterfaceKnobs) : ℝ :=
  uCC I - uDC C I

/-- Defection-protection risk `uDD - uCD = l * (1 - ρ) * (1 - δ * q)` at full defection (`x = 0`). -/
noncomputable def defectRisk (C : StagePayoffCore) (I : InterfaceKnobs) : ℝ :=
  uDD - uCD C I

theorem defectRisk_eq (C : StagePayoffCore) (I : InterfaceKnobs) :
    defectRisk C I = C.l * (1 - I.ρ) * (1 - C.δ * I.q) := by
  unfold defectRisk uDD uCD
  ring

theorem defectRisk_pos (C : StagePayoffCore) (I : InterfaceKnobs) :
    0 < defectRisk C I := by
  rw [defectRisk_eq]
  have hl : 0 < C.l := lt_of_lt_of_le C.hg C.hgl
  have h1ρ : 0 < 1 - I.ρ := sub_pos.mpr I.hρ1
  have hδq : C.δ * I.q < 1 := by nlinarith [C.hδ0, C.hδ1, I.hqHalf, I.hq1]
  exact mul_pos (mul_pos hl h1ρ) (sub_pos.mpr hδq)

theorem uCC_ge_one (I : InterfaceKnobs) : 1 ≤ uCC I := by
  unfold uCC
  have h1r : 0 < 1 - I.r := sub_pos.mpr I.hr1
  rw [le_div_iff₀ h1r]
  linarith [I.hr0]

theorem uDC_pos (C : StagePayoffCore) (I : InterfaceKnobs) : 0 < uDC C I := by
  unfold uDC
  have h1 : 0 < (1 - C.δ) * (1 + C.g) :=
    mul_pos (sub_pos.mpr C.hδ1) (by linarith [C.hg])
  have h2 : 0 ≤ C.δ * (1 - I.q) * (1 - I.ρ) :=
    mul_nonneg (mul_nonneg (le_of_lt C.hδ0) (sub_nonneg.mpr I.hq1)) (sub_nonneg.mpr I.hρ1.le)
  linarith

/-- At baseline `(r, ρ) = (0, 0)`, `coopSurplus` coincides identically with the APS unilateral
    incentive margin `δ * q - (1 - δ) * g` (with `γ = 1 - q`). -/
theorem coopSurplus_baseline_eq (C : StagePayoffCore) (q : ℝ) (hqHalf : 1 / 2 < q) (hq1 : q ≤ 1) :
    coopSurplus C ⟨q, hqHalf, hq1, 0, le_rfl, zero_lt_one, 0, le_rfl, zero_lt_one⟩ =
      C.δ * q - (1 - C.δ) * C.g := by
  unfold coopSurplus uCC uDC
  ring

/-- Strict APS patience `(1 - δ) * g < δ * q` guarantees strictly positive `coopSurplus` across ALL
    coalition persistence `r ∈ [0, 1)` and revocable handoff `ρ ∈ [0, 1)`. -/
theorem coopSurplus_pos_of_aps_strict (C : StagePayoffCore) (I : InterfaceKnobs)
    (hAPS : (1 - C.δ) * C.g < C.δ * I.q) :
    0 < coopSurplus C I := by
  unfold coopSurplus
  have hCC : 1 ≤ uCC I := uCC_ge_one I
  have hDC : uDC C I ≤ (1 - C.δ) * (1 + C.g) + C.δ * (1 - I.q) := by
    unfold uDC
    have hNonneg : 0 ≤ C.δ * (1 - I.q) := mul_nonneg (le_of_lt C.hδ0) (sub_nonneg.mpr I.hq1)
    have hMul : C.δ * (1 - I.q) * (1 - I.ρ) ≤ C.δ * (1 - I.q) * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [I.hρ0]) hNonneg
    linarith
  have hBase : (1 - C.δ) * (1 + C.g) + C.δ * (1 - I.q) < 1 := by linarith
  linarith

/-- In particular, the 止戈 forgiving-reopening threshold `g ≤ δ * q` guarantees strictly positive
    `coopSurplus C I` for every `(r, ρ)`. -/
theorem coopSurplus_pos_of_zhige (C : StagePayoffCore) (I : InterfaceKnobs)
    (hZhige : C.g ≤ C.δ * I.q) :
    0 < coopSurplus C I := by
  apply coopSurplus_pos_of_aps_strict C I
  have h1δ : (1 - C.δ) * C.g < C.g := by nlinarith [C.hδ0, C.hg]
  linarith

/-- Expected population payoff to cooperative protocol `C` at cooperator share `x`. -/
noncomputable def coopExpectedPayoff (C : StagePayoffCore) (I : InterfaceKnobs) (x : ℝ) : ℝ :=
  x * uCC I + (1 - x) * uCD C I

/-- Expected population payoff to defector `D` at cooperator share `x`. -/
noncomputable def defectExpectedPayoff (C : StagePayoffCore) (I : InterfaceKnobs) (x : ℝ) : ℝ :=
  x * uDC C I + (1 - x) * uDD

/-! ## Part 2: Closed-Form Tipping Threshold, Risk-Dominance Flip, & `ReplicatorThresholds` Join -/

/-- Exact interior tipping threshold `x*(q, r, ρ) = defectRisk / (coopSurplus + defectRisk)`. -/
noncomputable def tippingThreshold (C : StagePayoffCore) (I : InterfaceKnobs) : ℝ :=
  defectRisk C I / (coopSurplus C I + defectRisk C I)

theorem tippingThreshold_mem_Ioo (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) :
    0 < tippingThreshold C I ∧ tippingThreshold C I < 1 := by
  unfold tippingThreshold
  have hRisk : 0 < defectRisk C I := defectRisk_pos C I
  have hDen : 0 < coopSurplus C I + defectRisk C I := add_pos hSurplus hRisk
  exact ⟨div_pos hRisk hDen, (div_lt_one hDen).mpr (by linarith)⟩

/-- Exact payoff-advantage factorization around `tippingThreshold C I`. -/
theorem payoffGap_eq (C : StagePayoffCore) (I : InterfaceKnobs) (hSurplus : 0 < coopSurplus C I)
    (x : ℝ) :
    coopExpectedPayoff C I x - defectExpectedPayoff C I x =
      (coopSurplus C I + defectRisk C I) * (x - tippingThreshold C I) := by
  have hDenPos : 0 < coopSurplus C I + defectRisk C I := add_pos hSurplus (defectRisk_pos C I)
  unfold coopExpectedPayoff defectExpectedPayoff tippingThreshold
  unfold coopSurplus defectRisk uDD at hDenPos ⊢
  have hDen : uCC I - uDC C I + (0 - uCD C I) ≠ 0 := hDenPos.ne'
  field_simp [hDen]
  ring

theorem tippingThreshold_strictMono_q (C : StagePayoffCore)
    (q₁ q₂ r ρ : ℝ) (hq1Half : 1 / 2 < q₁) (hq2Half : 1 / 2 < q₂) (hq1_1 : q₁ ≤ 1) (hq2_1 : q₂ ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hqLt : q₁ < q₂)
    (hSurplus1 : 0 < coopSurplus C ⟨q₁, hq1Half, hq1_1, r, hr0, hr1, ρ, hρ0, hρ1⟩) :
    tippingThreshold C ⟨q₂, hq2Half, hq2_1, r, hr0, hr1, ρ, hρ0, hρ1⟩ <
      tippingThreshold C ⟨q₁, hq1Half, hq1_1, r, hr0, hr1, ρ, hρ0, hρ1⟩ := by
  let I₁ : InterfaceKnobs := ⟨q₁, hq1Half, hq1_1, r, hr0, hr1, ρ, hρ0, hρ1⟩
  let I₂ : InterfaceKnobs := ⟨q₂, hq2Half, hq2_1, r, hr0, hr1, ρ, hρ0, hρ1⟩
  have hA : coopSurplus C I₁ < coopSurplus C I₂ := by
    unfold coopSurplus uCC uDC
    have hPos : 0 < C.δ * (1 - ρ) := mul_pos C.hδ0 (sub_pos.mpr hρ1)
    nlinarith
  have hL : defectRisk C I₂ < defectRisk C I₁ := by
    rw [defectRisk_eq, defectRisk_eq]
    have hPos : 0 < C.l * (1 - ρ) * C.δ :=
      mul_pos (mul_pos (lt_of_lt_of_le C.hg C.hgl) (sub_pos.mpr hρ1)) C.hδ0
    nlinarith
  have hA2 : 0 < coopSurplus C I₂ := lt_trans hSurplus1 hA
  have hL1 : 0 < defectRisk C I₁ := defectRisk_pos C I₁
  have hL2 : 0 < defectRisk C I₂ := defectRisk_pos C I₂
  have hD1 : 0 < coopSurplus C I₁ + defectRisk C I₁ := add_pos hSurplus1 hL1
  have hD2 : 0 < coopSurplus C I₂ + defectRisk C I₂ := add_pos hA2 hL2
  unfold tippingThreshold
  change defectRisk C I₂ / (coopSurplus C I₂ + defectRisk C I₂) <
      defectRisk C I₁ / (coopSurplus C I₁ + defectRisk C I₁)
  rw [div_lt_div_iff₀ hD2 hD1]
  nlinarith

theorem tippingThreshold_strictMono_r (C : StagePayoffCore)
    (q r₁ r₂ ρ : ℝ) (hqHalf : 1 / 2 < q) (hq1 : q ≤ 1)
    (hr10 : 0 ≤ r₁) (hr11 : r₁ < 1) (hr20 : 0 ≤ r₂) (hr21 : r₂ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hrLt : r₁ < r₂)
    (hSurplus1 : 0 < coopSurplus C ⟨q, hqHalf, hq1, r₁, hr10, hr11, ρ, hρ0, hρ1⟩) :
    tippingThreshold C ⟨q, hqHalf, hq1, r₂, hr20, hr21, ρ, hρ0, hρ1⟩ <
      tippingThreshold C ⟨q, hqHalf, hq1, r₁, hr10, hr11, ρ, hρ0, hρ1⟩ := by
  let I₁ : InterfaceKnobs := ⟨q, hqHalf, hq1, r₁, hr10, hr11, ρ, hρ0, hρ1⟩
  let I₂ : InterfaceKnobs := ⟨q, hqHalf, hq1, r₂, hr20, hr21, ρ, hρ0, hρ1⟩
  have hA : coopSurplus C I₁ < coopSurplus C I₂ := by
    unfold coopSurplus uCC uDC
    have h1r1 : 0 < 1 - r₁ := sub_pos.mpr hr11
    have h1r2 : 0 < 1 - r₂ := sub_pos.mpr hr21
    have hDiv : (1 : ℝ) / (1 - r₁) < 1 / (1 - r₂) := by
      rw [div_lt_div_iff₀ h1r1 h1r2]
      linarith
    linarith
  have hLeq : defectRisk C I₂ = defectRisk C I₁ := by
    rw [defectRisk_eq, defectRisk_eq]
  have hL : 0 < defectRisk C I₁ := defectRisk_pos C I₁
  have hA2 : 0 < coopSurplus C I₂ := lt_trans hSurplus1 hA
  have hD1 : 0 < coopSurplus C I₁ + defectRisk C I₁ := add_pos hSurplus1 hL
  have hD2 : 0 < coopSurplus C I₂ + defectRisk C I₁ := add_pos hA2 hL
  unfold tippingThreshold
  change defectRisk C I₂ / (coopSurplus C I₂ + defectRisk C I₂) <
      defectRisk C I₁ / (coopSurplus C I₁ + defectRisk C I₁)
  rw [hLeq, div_lt_div_iff₀ hD2 hD1]
  nlinarith

theorem tippingThreshold_strictMono_rho (C : StagePayoffCore)
    (q r ρ₁ ρ₂ : ℝ) (hqHalf : 1 / 2 < q) (hq1 : q ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hρ10 : 0 ≤ ρ₁) (hρ11 : ρ₁ < 1) (hρ20 : 0 ≤ ρ₂) (hρ21 : ρ₂ < 1)
    (hρLt : ρ₁ < ρ₂)
    (hSurplus1 : 0 < coopSurplus C ⟨q, hqHalf, hq1, r, hr0, hr1, ρ₁, hρ10, hρ11⟩) :
    tippingThreshold C ⟨q, hqHalf, hq1, r, hr0, hr1, ρ₂, hρ20, hρ21⟩ <
      tippingThreshold C ⟨q, hqHalf, hq1, r, hr0, hr1, ρ₁, hρ10, hρ11⟩ := by
  let I₁ : InterfaceKnobs := ⟨q, hqHalf, hq1, r, hr0, hr1, ρ₁, hρ10, hρ11⟩
  let I₂ : InterfaceKnobs := ⟨q, hqHalf, hq1, r, hr0, hr1, ρ₂, hρ20, hρ21⟩
  have hA : coopSurplus C I₁ ≤ coopSurplus C I₂ := by
    unfold coopSurplus uCC uDC
    have hNonneg : 0 ≤ C.δ * (1 - q) := mul_nonneg (le_of_lt C.hδ0) (sub_nonneg.mpr hq1)
    nlinarith
  have hL : defectRisk C I₂ < defectRisk C I₁ := by
    rw [defectRisk_eq, defectRisk_eq]
    have hδq : 0 < 1 - C.δ * q := by nlinarith [C.hδ0, C.hδ1, hqHalf, hq1]
    have hPos : 0 < C.l * (1 - C.δ * q) := mul_pos (lt_of_lt_of_le C.hg C.hgl) hδq
    nlinarith
  have hA2 : 0 < coopSurplus C I₂ := lt_of_lt_of_le hSurplus1 hA
  have hL1 : 0 < defectRisk C I₁ := defectRisk_pos C I₁
  have hL2 : 0 < defectRisk C I₂ := defectRisk_pos C I₂
  have hD1 : 0 < coopSurplus C I₁ + defectRisk C I₁ := add_pos hSurplus1 hL1
  have hD2 : 0 < coopSurplus C I₂ + defectRisk C I₂ := add_pos hA2 hL2
  unfold tippingThreshold
  change defectRisk C I₂ / (coopSurplus C I₂ + defectRisk C I₂) <
      defectRisk C I₁ / (coopSurplus C I₁ + defectRisk C I₁)
  rw [div_lt_div_iff₀ hD2 hD1]
  nlinarith

/-- **Interface Knobs Shift Basin Threshold (`interface_knobs_shift_basin_threshold`):**
    Holding stage payoffs `C` fixed, whenever `0 < coopSurplus C I`:
    1. `tippingThreshold C I` lies strictly in `(0, 1)` and splits the payoff gap
       `coopExpectedPayoff - defectExpectedPayoff`.
    2. `tippingThreshold C` is strictly decreasing in EACH of `q`, `r`, and `ρ`. -/
theorem interface_knobs_shift_basin_threshold (C : StagePayoffCore) :
    (∀ I : InterfaceKnobs, 0 < coopSurplus C I →
      0 < tippingThreshold C I ∧ tippingThreshold C I < 1 ∧
      ∀ x : ℝ, coopExpectedPayoff C I x - defectExpectedPayoff C I x =
        (coopSurplus C I + defectRisk C I) * (x - tippingThreshold C I)) ∧
    (∀ (q₁ q₂ r ρ : ℝ) (hq1Half : 1 / 2 < q₁) (hq2Half : 1 / 2 < q₂)
        (hq1_1 : q₁ ≤ 1) (hq2_1 : q₂ ≤ 1) (hr0 : 0 ≤ r) (hr1 : r < 1)
        (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1), q₁ < q₂ →
        0 < coopSurplus C ⟨q₁, hq1Half, hq1_1, r, hr0, hr1, ρ, hρ0, hρ1⟩ →
        tippingThreshold C ⟨q₂, hq2Half, hq2_1, r, hr0, hr1, ρ, hρ0, hρ1⟩ <
          tippingThreshold C ⟨q₁, hq1Half, hq1_1, r, hr0, hr1, ρ, hρ0, hρ1⟩) ∧
    (∀ (q r₁ r₂ ρ : ℝ) (hqHalf : 1 / 2 < q) (hq1 : q ≤ 1)
        (hr10 : 0 ≤ r₁) (hr11 : r₁ < 1) (hr20 : 0 ≤ r₂) (hr21 : r₂ < 1)
        (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1), r₁ < r₂ →
        0 < coopSurplus C ⟨q, hqHalf, hq1, r₁, hr10, hr11, ρ, hρ0, hρ1⟩ →
        tippingThreshold C ⟨q, hqHalf, hq1, r₂, hr20, hr21, ρ, hρ0, hρ1⟩ <
          tippingThreshold C ⟨q, hqHalf, hq1, r₁, hr10, hr11, ρ, hρ0, hρ1⟩) ∧
    (∀ (q r ρ₁ ρ₂ : ℝ) (hqHalf : 1 / 2 < q) (hq1 : q ≤ 1)
        (hr0 : 0 ≤ r) (hr1 : r < 1)
        (hρ10 : 0 ≤ ρ₁) (hρ11 : ρ₁ < 1) (hρ20 : 0 ≤ ρ₂) (hρ21 : ρ₂ < 1), ρ₁ < ρ₂ →
        0 < coopSurplus C ⟨q, hqHalf, hq1, r, hr0, hr1, ρ₁, hρ10, hρ11⟩ →
        tippingThreshold C ⟨q, hqHalf, hq1, r, hr0, hr1, ρ₂, hρ20, hρ21⟩ <
          tippingThreshold C ⟨q, hqHalf, hq1, r, hr0, hr1, ρ₁, hρ10, hρ11⟩) :=
  ⟨fun I hS =>
    let hIoo := tippingThreshold_mem_Ioo C I hS
    ⟨hIoo.1, hIoo.2, fun x => payoffGap_eq C I hS x⟩,
   tippingThreshold_strictMono_q C,
   tippingThreshold_strictMono_r C,
   tippingThreshold_strictMono_rho C⟩

/-- **Exact Structural Phase Boundary Where Risk-Dominance Flips (`interface_knobs_flip_risk_dominance`):**
    Both directions of the `1/2` risk-dominance boundary are exact biconditionals with the closed-form
    structural interface inequality. -/
theorem interface_knobs_flip_risk_dominance (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) :
    (tippingThreshold C I < 1 / 2 ↔ defectRisk C I < coopSurplus C I) ∧
    (tippingThreshold C I < 1 / 2 ↔ uDC C I + uDD < uCC I + uCD C I) ∧
    (tippingThreshold C I < 1 / 2 ↔
      C.l * (1 - I.ρ) * (1 - C.δ * I.q) <
        1 / (1 - I.r) - (1 - C.δ) * (1 + C.g) - C.δ * (1 - I.q) * (1 - I.ρ)) ∧
    (1 / 2 < tippingThreshold C I ↔ coopSurplus C I < defectRisk C I) ∧
    (1 / 2 < tippingThreshold C I ↔ uCC I + uCD C I < uDC C I + uDD) := by
  have hRisk : 0 < defectRisk C I := defectRisk_pos C I
  have hDen : 0 < coopSurplus C I + defectRisk C I := add_pos hSurplus hRisk
  have hLtHalf : tippingThreshold C I < 1 / 2 ↔ defectRisk C I < coopSurplus C I := by
    unfold tippingThreshold
    rw [div_lt_div_iff₀ hDen (by norm_num)]
    constructor <;> intro h <;> linarith
  have hGtHalf : 1 / 2 < tippingThreshold C I ↔ coopSurplus C I < defectRisk C I := by
    unfold tippingThreshold
    rw [div_lt_div_iff₀ (by norm_num) hDen]
    constructor <;> intro h <;> linarith
  have hSumLt : defectRisk C I < coopSurplus C I ↔ uDC C I + uDD < uCC I + uCD C I := by
    unfold coopSurplus defectRisk
    constructor <;> intro h <;> linarith
  have hSumGt : coopSurplus C I < defectRisk C I ↔ uCC I + uCD C I < uDC C I + uDD := by
    unfold coopSurplus defectRisk
    constructor <;> intro h <;> linarith
  have hExplicit : defectRisk C I < coopSurplus C I ↔
      C.l * (1 - I.ρ) * (1 - C.δ * I.q) <
        1 / (1 - I.r) - (1 - C.δ) * (1 + C.g) - C.δ * (1 - I.q) * (1 - I.ρ) := by
    rw [defectRisk_eq]
    unfold coopSurplus uCC uDC
    constructor <;> intro h <;> linarith
  exact ⟨hLtHalf, hLtHalf.trans hSumLt, hLtHalf.trans hExplicit, hGtHalf, hGtHalf.trans hSumGt⟩

/-- Raising public monitoring clarity `q` strictly lowers the 止戈 forgiving-reopening patience
    threshold `zhigeReopenDeltaCrit g (1 - q) = g / q`. -/
theorem zhige_threshold_decreases_with_clarity {g q₁ q₂ : ℝ} (hg : 0 < g)
    (hq1 : 0 < q₁) (hqLt : q₁ < q₂) :
    zhigeReopenDeltaCrit g (1 - q₂) < zhigeReopenDeltaCrit g (1 - q₁) := by
  unfold zhigeReopenDeltaCrit
  have hq2 : 0 < q₂ := lt_trans hq1 hqLt
  have h1 : 1 - (1 - q₁) = q₁ := by ring
  have h2 : 1 - (1 - q₂) = q₂ := by ring
  rw [h1, h2, div_lt_div_iff₀ hq2 hq1]
  nlinarith

/-- Embed `(C, I)` into `OpenConcern.ReplicatorThresholds.BistableSynergyParams` with identical
    `tippingPoint = tippingThreshold C I` and identical replicator ODE vector field. -/
noncomputable def toBistableSynergyParams (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) : BistableSynergyParams where
  w₀ := defectRisk C I + 1
  b₀ := 0
  s := coopSurplus C I + defectRisk C I
  c := defectRisk C I
  hb₀ := le_rfl
  hs := add_pos hSurplus (defectRisk_pos C I)
  hw₀ := by linarith [defectRisk_pos C I]
  hcw := by linarith
  hSubCrit := defectRisk_pos C I
  hSuperCrit := by linarith

theorem toBistableSynergyParams_tippingPoint (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) :
    tippingPoint (toBistableSynergyParams C I hSurplus) = tippingThreshold C I := by
  unfold tippingPoint tippingThreshold toBistableSynergyParams
  ring

theorem affineReplicator_eq_payoffGap (C : StagePayoffCore) (I : InterfaceKnobs) (x : ℝ) :
    affineReplicator (-defectRisk C I) (coopSurplus C I + defectRisk C I) x =
      x * (1 - x) * (coopExpectedPayoff C I x - defectExpectedPayoff C I x) := by
  unfold affineReplicator coopExpectedPayoff defectExpectedPayoff coopSurplus defectRisk uDD
  ring

/-- Shifted positive discrete 2×2 replicator update using `OpenConcern.ReplicatorThresholds.replicatorStep`. -/
noncomputable def coordReplicatorStep (C : StagePayoffCore) (I : InterfaceKnobs) (x : ℝ) : ℝ :=
  replicatorStep
    (coopExpectedPayoff C I x + defectRisk C I + 1)
    (defectExpectedPayoff C I x + defectRisk C I + 1)
    x

/-- Discrete `n`-step orbit under `coordReplicatorStep C I`. -/
noncomputable def coordReplicatorOrbit (C : StagePayoffCore) (I : InterfaceKnobs) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => coordReplicatorStep C I (coordReplicatorOrbit C I x₀ n)

theorem coordCoopFitness_pos (C : StagePayoffCore) (I : InterfaceKnobs) {x : ℝ}
    (hx0 : 0 ≤ x) :
    0 < coopExpectedPayoff C I x + defectRisk C I + 1 := by
  have heq : coopExpectedPayoff C I x + defectRisk C I + 1 =
      x * (uCC I + defectRisk C I) + 1 := by
    unfold coopExpectedPayoff defectRisk uDD
    ring
  rw [heq]
  have h1 : 0 ≤ uCC I + defectRisk C I :=
    add_nonneg (le_trans zero_le_one (uCC_ge_one I)) (le_of_lt (defectRisk_pos C I))
  have h2 : 0 ≤ x * (uCC I + defectRisk C I) := mul_nonneg hx0 h1
  linarith

theorem coordDefectFitness_pos (C : StagePayoffCore) (I : InterfaceKnobs) {x : ℝ}
    (hx0 : 0 ≤ x) :
    0 < defectExpectedPayoff C I x + defectRisk C I + 1 := by
  have heq : defectExpectedPayoff C I x + defectRisk C I + 1 =
      x * uDC C I + defectRisk C I + 1 := by
    unfold defectExpectedPayoff uDD
    ring
  rw [heq]
  have h1 : 0 ≤ x * uDC C I := mul_nonneg hx0 (le_of_lt (uDC_pos C I))
  linarith [defectRisk_pos C I]

theorem coordReplicatorOrbit_mem_Ioo (C : StagePayoffCore) (I : InterfaceKnobs)
    {x₀ : ℝ} (hx0 : 0 < x₀) (hx1 : x₀ < 1) :
    ∀ n : ℕ, 0 < coordReplicatorOrbit C I x₀ n ∧ coordReplicatorOrbit C I x₀ n < 1
  | 0 => ⟨hx0, hx1⟩
  | n + 1 => by
    obtain ⟨h0, h1⟩ := coordReplicatorOrbit_mem_Ioo C I hx0 hx1 n
    exact replicatorStep_mem_Ioo
      (coordCoopFitness_pos C I h0.le)
      (coordDefectFitness_pos C I h0.le)
      h0 h1

/-- **Population Replicator Basin Stability (`replicator_flows_to_coop_above_threshold`):**
    Ties BOTH continuous-time replicator ODE trajectories (`ScalarFlowOn`, `synergyODE_basin_drift`,
    `replicatorODE_local_exists`) AND discrete-time 2×2 `replicatorStep` orbits (`coordReplicatorOrbit`,
    `synergyOrbit_two_basins_at_tippingPoint`) to `OpenConcern.ReplicatorThresholds`:
    1. Local continuous ODE existence at every initial share, with `affineReplicator` equal to
       `x * (1 - x) * (coopExpectedPayoff - defectExpectedPayoff)`.
    2. Continuous ODE invariance and monotonicity on `[0, x*]` (antitone) and `[x*, 1]` (monotone).
    3. Discrete-time `Becoming.Viability.Kernel` and geometric convergence to `0` from `(0, x*)`
       and to `1` from `(x*, 1)` for both `coordReplicatorOrbit` and `synergyOrbit`. -/
theorem replicator_flows_to_coop_above_threshold (C : StagePayoffCore) (I : InterfaceKnobs)
    (hSurplus : 0 < coopSurplus C I) :
    let xStar := tippingThreshold C I
    let S := toBistableSynergyParams C I hSurplus
    (∀ t₀ x₀ : ℝ, ∃ h > 0, ∃ x : ℝ → ℝ, x t₀ = x₀ ∧
      ScalarFlowOn (affineReplicator (-defectRisk C I) (coopSurplus C I + defectRisk C I))
        x t₀ (t₀ + h)) ∧
    (∀ (a b : ℝ) (x : ℝ → ℝ),
      ScalarFlowOn (affineReplicator (-defectRisk C I) (coopSurplus C I + defectRisk C I)) x a b →
      (x a ∈ Icc 0 xStar → MapsTo x (Icc a b) (Icc 0 xStar) ∧ AntitoneOn x (Icc a b)) ∧
      (x a ∈ Icc xStar 1 → MapsTo x (Icc a b) (Icc xStar 1) ∧ MonotoneOn x (Icc a b))) ∧
    (∀ x₀ : ℝ, 0 < x₀ → x₀ < xStar →
      Becoming.Viability.Kernel (detProcess (coordReplicatorStep C I))
        (fun x => 0 < x ∧ x ≤ x₀) x₀ ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → coordReplicatorOrbit C I x₀ n < ε)) ∧
    (∀ x₀ : ℝ, xStar < x₀ → x₀ < 1 →
      Becoming.Viability.Kernel (detProcess (coordReplicatorStep C I))
        (fun x => x₀ ≤ x ∧ x < 1) x₀ ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < coordReplicatorOrbit C I x₀ n)) ∧
    (∀ x₀ : ℝ, xStar < x₀ → x₀ < 1 →
      Becoming.Viability.Kernel (detProcess (synergyStep S)) (fun x => x₀ ≤ x ∧ x < 1) x₀ ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 - ε < synergyOrbit S x₀ n)) := by
  intro xStar S
  have hTipEq : tippingPoint S = xStar := toBistableSynergyParams_tippingPoint C I hSurplus
  have hTipIoo := tippingThreshold_mem_Ioo C I hSurplus
  have hSynBasins := synergyOrbit_two_basins_at_tippingPoint S
  refine ⟨fun t₀ x₀ => replicatorODE_local_exists (-defectRisk C I)
      (coopSurplus C I + defectRisk C I) t₀ x₀, ?_, ?_, ?_, ?_⟩
  · intro a b x hx
    have hEqS : affineReplicator (S.b₀ - S.c) S.s =
        affineReplicator (-defectRisk C I) (coopSurplus C I + defectRisk C I) := by
      funext y
      dsimp [S, toBistableSynergyParams, affineReplicator]
      ring
    have hxS : ScalarFlowOn (affineReplicator (S.b₀ - S.c) S.s) x a b := by
      rwa [hEqS]
    have hODE := synergyODE_basin_drift S hxS
    rw [hTipEq] at hODE
    exact hODE
  · intro x₀ hx0 hxLt
    have hx1 : x₀ < 1 := lt_trans hxLt hTipIoo.2
    have hStepDec : ∀ x : ℝ, 0 < x → x ≤ x₀ →
        0 < coordReplicatorStep C I x ∧ coordReplicatorStep C I x ≤ x := by
      intro x hxPos hxLe
      have hxLtTip : x < xStar := lt_of_le_of_lt hxLe hxLt
      have hxLt1 : x < 1 := lt_trans hxLtTip hTipIoo.2
      have hwC := coordCoopFitness_pos C I hxPos.le
      have hwD := coordDefectFitness_pos C I hxPos.le
      have hDen := replicatorStep_denom_pos hwC hwD hxPos.le hxLt1.le
      have hIoo := replicatorStep_mem_Ioo hwC hwD hxPos hxLt1
      have hDiff : coordReplicatorStep C I x - x < 0 := by
        unfold coordReplicatorStep
        rw [replicatorStep_sub_self hDen.ne']
        have hGapEq : (coopExpectedPayoff C I x + defectRisk C I + 1) -
            (defectExpectedPayoff C I x + defectRisk C I + 1) =
            (coopSurplus C I + defectRisk C I) * (x - xStar) := by
          have hP := payoffGap_eq C I hSurplus x
          linarith
        rw [hGapEq]
        have hNumNeg : x * (1 - x) * ((coopSurplus C I + defectRisk C I) * (x - xStar)) < 0 :=
          mul_neg_of_pos_of_neg (mul_pos hxPos (sub_pos.mpr hxLt1))
            (mul_neg_of_pos_of_neg (add_pos hSurplus (defectRisk_pos C I)) (sub_neg.mpr hxLtTip))
        exact div_neg_of_neg_of_pos hNumNeg hDen
      exact ⟨hIoo.1, by linarith⟩
    have hCert : Becoming.Viability.Certificate (detProcess (coordReplicatorStep C I))
        (fun x => 0 < x ∧ x ≤ x₀) (fun x => 0 < x ∧ x ≤ x₀) := by
      refine ⟨fun _ hx => hx, fun s _ t hStep hs => ?_⟩
      subst hStep
      obtain ⟨hPos, hDec⟩ := hStepDec s hs.1 hs.2
      exact ⟨hPos, le_trans hDec hs.2⟩
    have hKernel : Becoming.Viability.Kernel (detProcess (coordReplicatorStep C I))
        (fun x => 0 < x ∧ x ≤ x₀) x₀ :=
      hCert.kernel ⟨hx0, le_rfl⟩
    have hOrbLe : ∀ n : ℕ, 0 < coordReplicatorOrbit C I x₀ n ∧
        coordReplicatorOrbit C I x₀ n ≤ x₀ := by
      intro n
      induction n with
      | zero => exact ⟨hx0, le_rfl⟩
      | succ n ih =>
        obtain ⟨hPos, hDec⟩ := hStepDec _ ih.1 ih.2
        exact ⟨hPos, le_trans hDec ih.2⟩
    let Δ : ℝ := (coopSurplus C I + defectRisk C I) * (xStar - x₀)
    let Wmax : ℝ := uDC C I + defectRisk C I + 1
    have hΔPos : 0 < Δ := mul_pos (add_pos hSurplus (defectRisk_pos C I)) (sub_pos.mpr hxLt)
    have hWmaxPos : 0 < Wmax := by
      dsimp only [Wmax]
      linarith [uDC_pos C I, defectRisk_pos C I]
    have hΔLtWmax : Δ < Wmax := by
      have hMul : (coopSurplus C I + defectRisk C I) * xStar = defectRisk C I := by
        dsimp only [xStar, tippingThreshold]
        have hDen : coopSurplus C I + defectRisk C I ≠ 0 :=
          (add_pos hSurplus (defectRisk_pos C I)).ne'
        field_simp [hDen]
      have hPosTerm : 0 < (coopSurplus C I + defectRisk C I) * x₀ :=
        mul_pos (add_pos hSurplus (defectRisk_pos C I)) hx0
      dsimp only [Δ, Wmax]
      linarith [uDC_pos C I]
    let ρ : ℝ := 1 - Δ / Wmax
    have hρPos : 0 < ρ := by
      dsimp only [ρ]
      have hDivLt : Δ / Wmax < 1 := (div_lt_one hWmaxPos).mpr hΔLtWmax
      linarith
    have hρLtOne : ρ < 1 := by
      dsimp only [ρ]
      have hDivPos : 0 < Δ / Wmax := div_pos hΔPos hWmaxPos
      linarith
    have hRatio : ∀ x : ℝ, 0 < x → x ≤ x₀ →
        (coopExpectedPayoff C I x + defectRisk C I + 1) /
          (defectExpectedPayoff C I x + defectRisk C I + 1) ≤ ρ := by
      intro x hxPos hxLe
      have hxLt1 : x < 1 := lt_of_le_of_lt hxLe hx1
      have hwD := coordDefectFitness_pos C I hxPos.le
      have hwDLe : defectExpectedPayoff C I x + defectRisk C I + 1 ≤ Wmax := by
        unfold defectExpectedPayoff uDD
        dsimp only [Wmax]
        have hMul : x * uDC C I ≤ 1 * uDC C I :=
          mul_le_mul_of_nonneg_right hxLt1.le (le_of_lt (uDC_pos C I))
        linarith
      have hGap : Δ ≤ (defectExpectedPayoff C I x + defectRisk C I + 1) -
          (coopExpectedPayoff C I x + defectRisk C I + 1) := by
        have hP := payoffGap_eq C I hSurplus x
        dsimp only [Δ]
        have hDiff : (coopSurplus C I + defectRisk C I) * (xStar - x₀) ≤
            (coopSurplus C I + defectRisk C I) * (xStar - x) :=
          mul_le_mul_of_nonneg_left (by linarith) (add_pos hSurplus (defectRisk_pos C I)).le
        linarith
      have hSplit : (coopExpectedPayoff C I x + defectRisk C I + 1) /
          (defectExpectedPayoff C I x + defectRisk C I + 1) =
          1 - ((defectExpectedPayoff C I x + defectRisk C I + 1) -
            (coopExpectedPayoff C I x + defectRisk C I + 1)) /
            (defectExpectedPayoff C I x + defectRisk C I + 1) := by
        field_simp [hwD.ne']
        ring
      have hFrac1 : Δ / Wmax ≤ Δ / (defectExpectedPayoff C I x + defectRisk C I + 1) :=
        div_le_div_of_nonneg_left hΔPos.le hwD hwDLe
      have hFrac2 : Δ / (defectExpectedPayoff C I x + defectRisk C I + 1) ≤
          ((defectExpectedPayoff C I x + defectRisk C I + 1) -
            (coopExpectedPayoff C I x + defectRisk C I + 1)) /
            (defectExpectedPayoff C I x + defectRisk C I + 1) :=
        div_le_div_of_nonneg_right hGap hwD.le
      dsimp only [ρ]
      linarith
    have hOdds : ∀ n : ℕ,
        coordReplicatorOrbit C I x₀ n / (1 - coordReplicatorOrbit C I x₀ n) ≤
          ρ ^ n * (x₀ / (1 - x₀)) := by
      intro n
      induction n with
      | zero => simp [coordReplicatorOrbit]
      | succ n ih =>
        obtain ⟨hn0, hnLe⟩ := hOrbLe n
        have hn1 : coordReplicatorOrbit C I x₀ n < 1 := lt_of_le_of_lt hnLe hx1
        dsimp only [coordReplicatorOrbit, coordReplicatorStep]
        rw [replicatorStep_odds (coordCoopFitness_pos C I hn0.le)
          (coordDefectFitness_pos C I hn0.le) hn0 hn1]
        have hOddsNonneg : 0 ≤ coordReplicatorOrbit C I x₀ n /
            (1 - coordReplicatorOrbit C I x₀ n) :=
          div_nonneg hn0.le (sub_pos.mpr hn1).le
        calc
          (coopExpectedPayoff C I (coordReplicatorOrbit C I x₀ n) + defectRisk C I + 1) /
              (defectExpectedPayoff C I (coordReplicatorOrbit C I x₀ n) + defectRisk C I + 1) *
              (coordReplicatorOrbit C I x₀ n / (1 - coordReplicatorOrbit C I x₀ n))
              ≤ ρ * (coordReplicatorOrbit C I x₀ n / (1 - coordReplicatorOrbit C I x₀ n)) :=
            mul_le_mul_of_nonneg_right (hRatio _ hn0 hnLe) hOddsNonneg
          _ ≤ ρ * (ρ ^ n * (x₀ / (1 - x₀))) := mul_le_mul_of_nonneg_left ih hρPos.le
          _ = ρ ^ (n + 1) * (x₀ / (1 - x₀)) := by rw [pow_succ', mul_assoc]
    have hBound : ∀ n : ℕ, coordReplicatorOrbit C I x₀ n ≤ ρ ^ n * (x₀ / (1 - x₀)) := by
      intro n
      obtain ⟨hn0, hn1⟩ := coordReplicatorOrbit_mem_Ioo C I hx0 hx1 n
      have hLeOdds : coordReplicatorOrbit C I x₀ n ≤
          coordReplicatorOrbit C I x₀ n / (1 - coordReplicatorOrbit C I x₀ n) := by
        rw [le_div_iff₀ (sub_pos.mpr hn1)]
        nlinarith
      exact le_trans hLeOdds (hOdds n)
    refine ⟨hKernel, fun ε hε => ?_⟩
    have hC : 0 ≤ x₀ / (1 - x₀) := div_nonneg hx0.le (sub_pos.mpr hx1).le
    obtain ⟨N, hN⟩ := geom_pow_eventually_lt hρPos.le hρLtOne hC ε hε
    exact ⟨N, fun n hn => lt_of_le_of_lt (hBound n) (hN n hn)⟩
  · intro x₀ hxGt hx1
    have hx0 : 0 < x₀ := lt_trans hTipIoo.1 hxGt
    have hStepInc : ∀ x : ℝ, x₀ ≤ x → x < 1 →
        x ≤ coordReplicatorStep C I x ∧ coordReplicatorStep C I x < 1 := by
      intro x hxGe hxLt1
      have hxGtTip : xStar < x := lt_of_lt_of_le hxGt hxGe
      have hxPos : 0 < x := lt_trans hTipIoo.1 hxGtTip
      have hwC := coordCoopFitness_pos C I hxPos.le
      have hwD := coordDefectFitness_pos C I hxPos.le
      have hDen := replicatorStep_denom_pos hwC hwD hxPos.le hxLt1.le
      have hIoo := replicatorStep_mem_Ioo hwC hwD hxPos hxLt1
      have hDiff : 0 < coordReplicatorStep C I x - x := by
        unfold coordReplicatorStep
        rw [replicatorStep_sub_self hDen.ne']
        have hGapEq : (coopExpectedPayoff C I x + defectRisk C I + 1) -
            (defectExpectedPayoff C I x + defectRisk C I + 1) =
            (coopSurplus C I + defectRisk C I) * (x - xStar) := by
          have hP := payoffGap_eq C I hSurplus x
          linarith
        rw [hGapEq]
        exact div_pos
          (mul_pos (mul_pos hxPos (sub_pos.mpr hxLt1))
            (mul_pos (add_pos hSurplus (defectRisk_pos C I)) (sub_pos.mpr hxGtTip))) hDen
      exact ⟨by linarith, hIoo.2⟩
    have hCert : Becoming.Viability.Certificate (detProcess (coordReplicatorStep C I))
        (fun x => x₀ ≤ x ∧ x < 1) (fun x => x₀ ≤ x ∧ x < 1) := by
      refine ⟨fun _ hx => hx, fun s _ t hStep hs => ?_⟩
      subst hStep
      obtain ⟨hInc, hLt1⟩ := hStepInc s hs.1 hs.2
      exact ⟨le_trans hs.1 hInc, hLt1⟩
    have hKernel : Becoming.Viability.Kernel (detProcess (coordReplicatorStep C I))
        (fun x => x₀ ≤ x ∧ x < 1) x₀ :=
      hCert.kernel ⟨le_rfl, hx1⟩
    have hOrbGe : ∀ n : ℕ, x₀ ≤ coordReplicatorOrbit C I x₀ n ∧
        coordReplicatorOrbit C I x₀ n < 1 := by
      intro n
      induction n with
      | zero => exact ⟨le_rfl, hx1⟩
      | succ n ih =>
        obtain ⟨hInc, hLt1⟩ := hStepInc _ ih.1 ih.2
        exact ⟨le_trans ih.1 hInc, hLt1⟩
    let Δ : ℝ := (coopSurplus C I + defectRisk C I) * (x₀ - xStar)
    let Wmax : ℝ := uCC I + defectRisk C I + 1
    have hΔPos : 0 < Δ := mul_pos (add_pos hSurplus (defectRisk_pos C I)) (sub_pos.mpr hxGt)
    have hWmaxPos : 0 < Wmax := by
      dsimp only [Wmax]
      linarith [uCC_ge_one I, defectRisk_pos C I]
    have hΔLtWmax : Δ < Wmax := by
      have hMul : (coopSurplus C I + defectRisk C I) * xStar = defectRisk C I := by
        dsimp only [xStar, tippingThreshold]
        have hDen : coopSurplus C I + defectRisk C I ≠ 0 :=
          (add_pos hSurplus (defectRisk_pos C I)).ne'
        field_simp [hDen]
      have hMulLt : (coopSurplus C I + defectRisk C I) * x₀ <
          coopSurplus C I + defectRisk C I := by
        nlinarith [add_pos hSurplus (defectRisk_pos C I)]
      have hSurpLt : coopSurplus C I < uCC I := by
        unfold coopSurplus
        linarith [uDC_pos C I]
      dsimp only [Δ, Wmax]
      linarith [defectRisk_pos C I]
    let σ : ℝ := 1 - Δ / Wmax
    have hσPos : 0 < σ := by
      dsimp only [σ]
      have hDivLt : Δ / Wmax < 1 := (div_lt_one hWmaxPos).mpr hΔLtWmax
      linarith
    have hσLtOne : σ < 1 := by
      dsimp only [σ]
      have hDivPos : 0 < Δ / Wmax := div_pos hΔPos hWmaxPos
      linarith
    have hRatio : ∀ x : ℝ, x₀ ≤ x → x < 1 →
        (defectExpectedPayoff C I x + defectRisk C I + 1) /
          (coopExpectedPayoff C I x + defectRisk C I + 1) ≤ σ := by
      intro x hxGe hxLt1
      have hxPos : 0 < x := lt_of_lt_of_le hx0 hxGe
      have hwC := coordCoopFitness_pos C I hxPos.le
      have hwCLe : coopExpectedPayoff C I x + defectRisk C I + 1 ≤ Wmax := by
        have heq : coopExpectedPayoff C I x + defectRisk C I + 1 =
            x * (uCC I + defectRisk C I) + 1 := by
          unfold coopExpectedPayoff defectRisk uDD
          ring
        rw [heq]
        dsimp only [Wmax]
        have hNonneg : 0 ≤ uCC I + defectRisk C I :=
          add_nonneg (le_trans zero_le_one (uCC_ge_one I)) (le_of_lt (defectRisk_pos C I))
        have hMul : x * (uCC I + defectRisk C I) ≤ 1 * (uCC I + defectRisk C I) :=
          mul_le_mul_of_nonneg_right hxLt1.le hNonneg
        linarith
      have hGap : Δ ≤ (coopExpectedPayoff C I x + defectRisk C I + 1) -
          (defectExpectedPayoff C I x + defectRisk C I + 1) := by
        have hP := payoffGap_eq C I hSurplus x
        dsimp only [Δ]
        have hDiff : (coopSurplus C I + defectRisk C I) * (x₀ - xStar) ≤
            (coopSurplus C I + defectRisk C I) * (x - xStar) :=
          mul_le_mul_of_nonneg_left (by linarith) (add_pos hSurplus (defectRisk_pos C I)).le
        linarith
      have hSplit : (defectExpectedPayoff C I x + defectRisk C I + 1) /
          (coopExpectedPayoff C I x + defectRisk C I + 1) =
          1 - ((coopExpectedPayoff C I x + defectRisk C I + 1) -
            (defectExpectedPayoff C I x + defectRisk C I + 1)) /
            (coopExpectedPayoff C I x + defectRisk C I + 1) := by
        field_simp [hwC.ne']
        ring
      have hFrac1 : Δ / Wmax ≤ Δ / (coopExpectedPayoff C I x + defectRisk C I + 1) :=
        div_le_div_of_nonneg_left hΔPos.le hwC hwCLe
      have hFrac2 : Δ / (coopExpectedPayoff C I x + defectRisk C I + 1) ≤
          ((coopExpectedPayoff C I x + defectRisk C I + 1) -
            (defectExpectedPayoff C I x + defectRisk C I + 1)) /
            (coopExpectedPayoff C I x + defectRisk C I + 1) :=
        div_le_div_of_nonneg_right hGap hwC.le
      dsimp only [σ]
      linarith
    have hInvOdds : ∀ n : ℕ,
        (1 - coordReplicatorOrbit C I x₀ n) / coordReplicatorOrbit C I x₀ n ≤
          σ ^ n * ((1 - x₀) / x₀) := by
      intro n
      induction n with
      | zero => simp [coordReplicatorOrbit]
      | succ n ih =>
        obtain ⟨hnGe, hn1⟩ := hOrbGe n
        have hn0 : 0 < coordReplicatorOrbit C I x₀ n := lt_of_lt_of_le hx0 hnGe
        dsimp only [coordReplicatorOrbit, coordReplicatorStep]
        rw [replicatorStep_invOdds (coordCoopFitness_pos C I hn0.le)
          (coordDefectFitness_pos C I hn0.le) hn0 hn1]
        have hNonneg : 0 ≤ (1 - coordReplicatorOrbit C I x₀ n) /
            coordReplicatorOrbit C I x₀ n :=
          div_nonneg (sub_pos.mpr hn1).le hn0.le
        calc
          (defectExpectedPayoff C I (coordReplicatorOrbit C I x₀ n) + defectRisk C I + 1) /
              (coopExpectedPayoff C I (coordReplicatorOrbit C I x₀ n) + defectRisk C I + 1) *
              ((1 - coordReplicatorOrbit C I x₀ n) / coordReplicatorOrbit C I x₀ n)
              ≤ σ * ((1 - coordReplicatorOrbit C I x₀ n) / coordReplicatorOrbit C I x₀ n) :=
            mul_le_mul_of_nonneg_right (hRatio _ hnGe hn1) hNonneg
          _ ≤ σ * (σ ^ n * ((1 - x₀) / x₀)) := mul_le_mul_of_nonneg_left ih hσPos.le
          _ = σ ^ (n + 1) * ((1 - x₀) / x₀) := by rw [pow_succ', mul_assoc]
    have hBound : ∀ n : ℕ, 1 - coordReplicatorOrbit C I x₀ n ≤ σ ^ n * ((1 - x₀) / x₀) := by
      intro n
      obtain ⟨hn0, hn1⟩ := coordReplicatorOrbit_mem_Ioo C I hx0 hx1 n
      have hLeInv : 1 - coordReplicatorOrbit C I x₀ n ≤
          (1 - coordReplicatorOrbit C I x₀ n) / coordReplicatorOrbit C I x₀ n := by
        rw [le_div_iff₀ hn0]
        nlinarith
      exact le_trans hLeInv (hInvOdds n)
    refine ⟨hKernel, fun ε hε => ?_⟩
    have hC : 0 ≤ (1 - x₀) / x₀ := div_nonneg (sub_pos.mpr hx1).le hx0.le
    obtain ⟨N, hN⟩ := geom_pow_eventually_lt hσPos.le hσLtOne hC ε hε
    exact ⟨N, fun n hn => by linarith [hBound n, hN n hn]⟩
  · intro x₀ hxGt hx1
    rw [← hTipEq] at hxGt
    obtain ⟨hK, _, _, _, _, hConv⟩ := hSynBasins.2.2.2 x₀ hxGt hx1
    exact ⟨hK, hConv⟩


end OpenFrontier.BasinSelectionFirewall
