import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import InstitutionalDynamics.GenerationalRateRace

/-!
# Habituation, Two-Sided Measure, and Biphasic Hormesis (`InstitutionalDynamics.HabituationAndHormesis`)

Row `FM3` Wave 2 (`0`-axiom `[]`, `Init`-only L1, zero `Mathlib`, zero `Classical.*`), formalizing
irreducible dynamical core `M3`:
1. Biphasic hormetic stress response (`low_dose_hormetic_window_viability`,
   `high_dose_overload_exhausts_reserve`: `s-science-hunt-hormetic-lifespan-response`,
   `s-chinese-suwen-excess-and-restraint`).
2. Two-sided middle-effort window (`lute_window_viable_vs_under_and_over_failure`:
   `s-buddhist-lute-and-effort`, `s-chinese-stop-peril`, `s-greek-aristotle-habituation`).
3. Additive habit/desire escalation widening deficit unboundedly (`desire_escalation_widens_gap_unboundedly`:
   `s-indian-yayati-fire-parallel`, `s-indian-gita-desire-fire`, `s-greek-epicurus-desire-opinion`,
   `s-greek-epicurus-wealth`).
4. Non-entailment walls (`m3_prefix_never_certifies`, `m3_mechanics_never_entails_value`).

## Limitations & Failure Walls
What is not proved: empirical biological dose-response curves or lifespan extensions are outside this
discrete `Nat` model; hormetic viability holds only while adaptive repair offsets dose within
`threshold` (`baseDrain ≤ baseInflow + adaptiveGain`), breaking when threshold is miscalibrated or
repair saturates (`WALL_M3_hormetic_threshold_overshoot`); finite prefixes never certify eternal
resilience (`验 ⊭`); mechanics never entail normative choices (`独 ⊭`).
-/

namespace InstitutionalDynamics

namespace HabituationAndHormesis

open Becoming
open Becoming.CoreHelpers
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open InstitutionalDynamics.GenerationalRateRace

/-! ## §1. Biphasic Hormetic Response: Adaptive Band vs. Saturated Overload -/

/-- Effective inflow/drain step under dose `stress`, threshold `threshold`, adaptive repair bonus
`adaptiveGain`, and saturated repair cap `repairMax`: within `0 < stress ≤ threshold`, repair lifts
effective supply to `baseInflow + adaptiveGain`; above `threshold`, load hits `stress` directly against
saturated supply `baseInflow + repairMax`. -/
def hormeticStep (baseInflow baseDrain threshold adaptiveGain repairMax stress r : Nat) : Nat :=
  if stress ≤ threshold then rateStep (baseInflow + adaptiveGain) baseDrain r
  else rateStep (baseInflow + repairMax) stress r

/-- **Low-Dose Hormetic Viability (`low_dose_hormetic_window_viability`):**
Whenever `stress ≤ threshold` triggers adaptive repair enough to meet baseline draw
(`baseDrain ≤ baseInflow + adaptiveGain`), `{r | floor ≤ r}` is `Modal.Closed`, `Modal.Gfp`-viable,
and preserves `floor ≤ r` at all steps `t`. -/
theorem low_dose_hormetic_window_viability
    (baseInflow baseDrain threshold adaptiveGain repairMax stress floor r0 : Nat)
    (hBand : stress ≤ threshold)
    (hAdapt : baseDrain ≤ baseInflow + adaptiveGain)
    (hInit : floor ≤ r0) :
    Closed (rateStepRel (baseInflow + adaptiveGain) baseDrain) (fun r => floor ≤ r) ∧
    (∀ r : Nat, hormeticStep baseInflow baseDrain threshold adaptiveGain repairMax stress r =
      rateStep (baseInflow + adaptiveGain) baseDrain r) ∧
    (∀ t : Nat, floor ≤ rateOrbit (baseInflow + adaptiveGain) baseDrain r0 t) := by
  have hInv := (rate_race_stability_invariant (baseInflow + adaptiveGain) baseDrain floor).1 hAdapt
  refine ⟨hInv.1, fun r => if_pos hBand, (hInv.2 r0 hInit).2⟩

/-- **High-Dose Overload Exhaustion (`high_dose_overload_exhausts_reserve`):**
When dose `stress` exceeds both threshold and saturated supply (`baseInflow + repairMax < stress`),
the overload orbit reaches `≤ floor` within `ceilSteps (r0 - floor) (stress - (baseInflow + repairMax))`
steps and refutes eternal strict viability whenever `floor < r0`. -/
theorem high_dose_overload_exhausts_reserve
    (baseInflow baseDrain threshold adaptiveGain repairMax stress r0 floor : Nat)
    (hAbove : threshold < stress)
    (hOverload : baseInflow + repairMax < stress) (hFloor : floor < r0) :
    (∀ r : Nat, hormeticStep baseInflow baseDrain threshold adaptiveGain repairMax stress r =
      rateStep (baseInflow + repairMax) stress r) ∧
    rateOrbit (baseInflow + repairMax) stress r0
      (ceilSteps (r0 - floor) (stress - (baseInflow + repairMax))) ≤ floor ∧
    ¬ ∀ t : Nat, floor < rateOrbit (baseInflow + repairMax) stress r0 t :=
  ⟨fun _ => if_neg (Nat.not_le_of_lt hAbove),
   (rate_race_exhaustion_bound (baseInflow + repairMax) stress r0 floor hOverload).1,
   (rate_race_overshoot_wall (baseInflow + repairMax) stress r0 floor hOverload).2 hFloor⟩

/-! ## §2. Two-Sided Measure Window (Lute-String / Effort Balance) -/

/-- **Two-Sided Measure Separation (`lute_window_viable_vs_under_and_over_failure`):**
For effort `e` in `[lo, hi]`:
(1) Inside the window (`lo ≤ e ∧ e ≤ hi`) with balanced flow (`midDrain ≤ midInflow`), reserve stays
    `Modal.Closed` above `floor`;
(2) Under-effort (`e < lo`) violates minimum activation `lo ≤ e`;
(3) Over-effort (`hi < e`) under saturated supply (`overInflow < overDrain`) exhausts reserve to
    `≤ floor` within `ceilSteps (r0 - floor) (overDrain - overInflow)`. -/
theorem lute_window_viable_vs_under_and_over_failure
    (lo hi midInflow midDrain overInflow overDrain r0 floor : Nat)
    (hMid : midDrain ≤ midInflow) (hOver : overInflow < overDrain) :
    (∀ e : Nat, lo ≤ e → e ≤ hi → floor ≤ r0 →
      Closed (rateStepRel midInflow midDrain) (fun r => floor ≤ r) ∧
      ∀ t : Nat, floor ≤ rateOrbit midInflow midDrain r0 t) ∧
    (∀ e : Nat, e < lo → ¬ (lo ≤ e)) ∧
    rateOrbit overInflow overDrain r0 (ceilSteps (r0 - floor) (overDrain - overInflow)) ≤ floor := by
  have hInv := (rate_race_stability_invariant midInflow midDrain floor).1 hMid
  refine ⟨fun _ _ _ hInit => ⟨hInv.1, (hInv.2 r0 hInit).2⟩, fun e hLt hLe => Nat.not_le_of_lt hLt hLe, ?_⟩
  exact (rate_race_exhaustion_bound overInflow overDrain r0 floor hOver).1

/-! ## §3. Additive Desire Escalation vs. Bounded Satiation -/

/-- Linear desire/habituation escalation target `d0 + t * inc`. -/
def habitTarget (d0 inc t : Nat) : Nat := d0 + t * inc

/-- **Unbounded Desire Escalation Gap (`desire_escalation_widens_gap_unboundedly`):**
When positive feeding raises next-step target demand (`0 < inc`) against static baseline supply
`supply ≤ d0`, for every finite bound `cap`, step `t := cap + 1` leaves `cap < habitTarget d0 inc t - supply`.
Conversely, with zero escalation (`inc = 0`), `habitTarget d0 0 t ≤ supply` stays permanently satisfied
whenever `d0 ≤ supply`. -/
theorem desire_escalation_widens_gap_unboundedly
    (d0 inc supply : Nat) :
    (0 < inc → supply ≤ d0 → ∀ cap : Nat, cap < habitTarget d0 inc (cap + 1) - supply) ∧
    (d0 ≤ supply → ∀ t : Nat, habitTarget d0 0 t ≤ supply) := by
  refine ⟨fun hInc hBase cap => ?_, fun hSat t => ?_⟩
  · have hMul : cap + 1 ≤ (cap + 1) * inc :=
      Nat.le_trans (Nat.le_of_eq (Nat.mul_one (cap + 1)).symm)
        (Nat.mul_le_mul_left (cap + 1) hInc)
    have hAdd : supply + (cap + 1) ≤ d0 + (cap + 1) * inc := Nat.add_le_add hBase hMul
    exact Naturals.le_sub_of_add_le hAdd
  · show d0 + t * 0 ≤ supply
    rw [Nat.mul_zero, Nat.add_zero]
    exact hSat

/-! ## §4. Non-Entailment Boundaries: `验 ⊭` and `独 ⊭` -/

/-- **Non-Entailment 1 (`验 ⊭`, `m3_prefix_never_certifies`):**
A finite hormetic prefix up to horizon `T` agrees word-for-word with an overload trajectory whose
stress jumps past repair saturation at step `T`; no sound finite-prefix monitor can certify
eternal viability on the overload continuation. -/
theorem m3_prefix_never_certifies
    (baseInflow hormeticDrain overloadDrain T r0 floor : Nat)
    (hMild : hormeticDrain ≤ baseInflow) (hOver : baseInflow < overloadDrain) (hFloor : floor < r0)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr : Nat → Nat, (∀ t, floor < tr t) → refutes (ratePrefix T tr) = false) :
    refutes (ratePrefix T (khaldunTrace baseInflow hormeticDrain overloadDrain T r0)) = false ∧
    ¬ (∀ t, floor < khaldunTrace baseInflow hormeticDrain overloadDrain T r0 t) :=
  generational_finite_prefix_never_certifies baseInflow hormeticDrain overloadDrain T r0 floor
    hMild hOver hFloor refutes hSound

/-- Configuration for `M3MechanicsLaw` (`独 ⊭`). -/
structure HormesisCfg where
  baseInflow : Nat
  repairMax : Nat
  stress : Nat
  r0 : Nat
  floor : Nat

/-- Evaluative policy preference over austerity vs. indulgence (`独 ⊭`). -/
structure HormesisValue where
  preferRestraint : Bool
  preferExpansion : Bool

/-- Hormetic overload exhaustion law (independent of `HormesisValue`). -/
def M3MechanicsLaw (cfg : HormesisCfg) (_ : HormesisValue) : Prop :=
  cfg.baseInflow + cfg.repairMax < cfg.stress ∧
  cfg.floor < cfg.r0 ∧
  rateOrbit (cfg.baseInflow + cfg.repairMax) cfg.stress cfg.r0
    (ceilSteps (cfg.r0 - cfg.floor) (cfg.stress - (cfg.baseInflow + cfg.repairMax))) ≤ cfg.floor

/-- Normative prescription requiring restraint preference. -/
def M3NormativeTarget (_ : HormesisCfg) (v : HormesisValue) : Prop :=
  v.preferRestraint = true ∧ v.preferExpansion = false

def m3WitnessCfg : HormesisCfg :=
  { baseInflow := 2, repairMax := 1, stress := 5, r0 := 9, floor := 1 }

theorem m3WitnessCfg_satisfies (v : HormesisValue) : M3MechanicsLaw m3WitnessCfg v := by
  have hOver : m3WitnessCfg.baseInflow + m3WitnessCfg.repairMax < m3WitnessCfg.stress :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))))
  have hFloor : m3WitnessCfg.floor < m3WitnessCfg.r0 :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 7))
  exact ⟨hOver, hFloor,
    (rate_race_exhaustion_bound (m3WitnessCfg.baseInflow + m3WitnessCfg.repairMax)
      m3WitnessCfg.stress m3WitnessCfg.r0 m3WitnessCfg.floor hOver).1⟩

/-- **Non-Entailment 2 (`独 ⊭`, `m3_mechanics_never_entails_value`):**
`M3MechanicsLaw` is `EvaluativeIndependence.Independent` of `HormesisValue`, is constructively
satisfiable, and therefore never entails `M3NormativeTarget`. -/
theorem m3_mechanics_never_entails_value :
    EvaluativeIndependence.Independent M3MechanicsLaw ∧
    ¬ (∀ cfg v, M3MechanicsLaw cfg v → M3NormativeTarget cfg v) := by
  have hInd : EvaluativeIndependence.Independent M3MechanicsLaw := fun _ _ _ h => h
  have hSat : M3MechanicsLaw m3WitnessCfg ⟨false, true⟩ := m3WitnessCfg_satisfies ⟨false, true⟩
  have hNot : ¬ (∀ cfg v, M3MechanicsLaw cfg v → M3NormativeTarget cfg v) :=
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := M3NormativeTarget) hSat (v₀ := ⟨false, true⟩)
      (fun h => Bool.noConfusion h.1)
  exact ⟨hInd, hNot⟩

end HabituationAndHormesis

end InstitutionalDynamics
