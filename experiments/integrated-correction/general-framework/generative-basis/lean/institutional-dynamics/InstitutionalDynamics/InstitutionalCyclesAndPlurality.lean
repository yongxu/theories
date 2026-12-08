import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import InstitutionalDynamics.GenerationalRateRace

/-!
# Institutional Cycles, Periodic Remission, and Reciprocity Buffering (`InstitutionalDynamics.InstitutionalCyclesAndPlurality`)

Row `FM3` Wave 2 (`0`-axiom `[]`, `Init`-only L1, zero `Mathlib`, zero `Classical.*`), formalizing
irreducible dynamical core `M5`:
1. Un-reset compounding obligation runaway vs. periodic remission boundedness vs. institutional bypass
   (`unreset_debt_exceeds_any_cap`, `periodic_remission_keeps_debt_bounded`,
   `remission_bypass_restores_debt_runaway`: `s-abrahamic-deut-remission`,
   `s-abrahamic-sheviit-prozbul`).
2. Delayed-reciprocity (`hxaro` / gift economy) alternating shock buffering vs. isolated depletion
   (`delayed_reciprocity_buffers_alternating_shocks`: `s-african-wiessner-hxaro`,
   `s-indigenous-kimmerer-gift-strawberries`, `s-indigenous-kimmerer-serviceberry-book`).
3. Polybius/complacency onset-shift transition (`complacency_drift_triggers_regime_transition`:
   `s-greek-polybius-internal-decay`, `s-greek-plato-democracy-liberty`, `s-chinese-return`,
   `s-economics-wamo-self-reproducing-automation`).
4. Non-entailment walls (`m5_prefix_never_certifies`, `m5_mechanics_never_entails_value`).

## Limitations & Failure Walls
What is not proved: empirical historical periodicity of real polyarchies, sabbatical debt laws, or
Ju/'hoansi hxaro networks is outside this discrete model; delayed reciprocity buffers shocks only when
shocks are staggered (one partner holds surplus while the other suffers a deficit) — if both partners
suffer simultaneous aggregate drought, reciprocal transfer fails (`WALL_M5_synchronized_dual_drought`);
finite prefixes never certify eternal cycle balance (`验 ⊭`); mechanics never entail normative commitments
(`独 ⊭`).
-/

namespace InstitutionalDynamics

namespace InstitutionalCyclesAndPlurality

open Becoming
open Becoming.CoreHelpers
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open InstitutionalDynamics.GenerationalRateRace

/-! ## §1. Compounding Debt, Periodic Remission, and Institutional Bypass (`Prozbul`) -/

/-- Accumulated obligation schedule with remission period `period` and institutional bypass flag:
when `bypass = false`, obligation resets cleanly at every multiple of `period` (`(t % period) * delta`);
when `bypass = true`, compounding continues unbroken (`d0 + t * delta`). -/
def remitDebt (d0 delta period : Nat) (bypass : Bool) (t : Nat) : Nat :=
  if bypass then d0 + t * delta else (t % period) * delta

/-- **Un-Reset Compounding Runaway (`unreset_debt_exceeds_any_cap`):**
With zero remission (`bypass = true`) and positive increment `0 < delta`, obligation strictly
exceeds every finite bound `cap` by step `cap + 1`. -/
theorem unreset_debt_exceeds_any_cap (d0 delta period cap : Nat) (hDelta : 0 < delta) :
    cap < remitDebt d0 delta period true (cap + 1) := by
  show cap < d0 + (cap + 1) * delta
  have hMul : cap + 1 ≤ (cap + 1) * delta :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one (cap + 1)).symm)
      (Nat.mul_le_mul_left (cap + 1) hDelta)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self cap)
    (Nat.le_trans hMul (Nat.le_add_left ((cap + 1) * delta) d0))

/-- **Periodic Remission Boundedness (`periodic_remission_keeps_debt_bounded`):**
When remission operates without bypass (`bypass = false`, `0 < period`), accumulated obligation is
bounded above by `period * delta` at every time `t : Nat`. -/
theorem periodic_remission_keeps_debt_bounded
    (d0 delta period : Nat) (hPeriod : 0 < period) :
    ∀ t : Nat, remitDebt d0 delta period false t ≤ period * delta := by
  intro t
  show (t % period) * delta ≤ period * delta
  exact Nat.mul_le_mul_right delta (Nat.le_of_lt (CoreHelpers.div_mod_decomp hPeriod t).2)

/-- **Remission Bypass Restores Runaway (`remission_bypass_restores_debt_runaway`):**
Flipping institutional bypass (`false → true`) destroys the remission ceiling `period * delta`: even
though `false` stays `≤ period * delta` at all steps, `true` breaches `period * delta` by step
`period * delta + 1`. -/
theorem remission_bypass_restores_debt_runaway
    (d0 delta period : Nat) (hDelta : 0 < delta) (hPeriod : 0 < period) :
    (∀ t : Nat, remitDebt d0 delta period false t ≤ period * delta) ∧
    period * delta < remitDebt d0 delta period true (period * delta + 1) :=
  ⟨periodic_remission_keeps_debt_bounded d0 delta period hPeriod,
   unreset_debt_exceeds_any_cap d0 delta period (period * delta) hDelta⟩

/-! ## §2. Delayed Reciprocity (`Hxaro`) Shock Buffering vs. Isolated Depletion -/

/-- **Delayed Reciprocity Shock Buffering (`delayed_reciprocity_buffers_alternating_shocks`):**
Compare an isolated agent against a two-agent reciprocal pair under staggered shock `inA < drainA`:
(1) Isolated (`grant = 0`), agent A's reserve depletes to `≤ floor` within
    `ceilSteps (rA - floor) (drainA - inA)`.
(2) Under staggered reciprocity, if partner B grants `grant` covering A's net shock (`drainA ≤ inA + grant`)
    while maintaining B's own buffer (`floor ≤ rB - grant`), BOTH partners stay `≥ floor` post-transfer. -/
theorem delayed_reciprocity_buffers_alternating_shocks
    (inA drainA grant rA rB floor : Nat)
    (hShock : inA < drainA)
    (hCover : drainA ≤ inA + grant) (hInitA : floor ≤ rA) (hPartnerSafe : floor + grant ≤ rB) :
    rateOrbit inA drainA rA (ceilSteps (rA - floor) (drainA - inA)) ≤ floor ∧
    (floor ≤ rateStep (inA + grant) drainA rA ∧ floor ≤ rB - grant) := by
  refine ⟨(rate_race_exhaustion_bound inA drainA rA floor hShock).1, ?_, ?_⟩
  · exact Nat.le_trans hInitA (rateStep_ge_of_le hCover rA)
  · exact Naturals.le_sub_of_add_le (Nat.add_comm grant floor ▸ hPartnerSafe)

/-! ## §3. Polybius / Complacency Onset-Shift Regime Transition -/

/-- **Complacency Drift Transition (`complacency_drift_triggers_regime_transition`):**
Starting from an arbitrary stable constitutional phase of `onset` steps (`drainBalanced ≤ inflow`),
once elite extraction / complacency shifts drain past inflow (`inflow < drainExtracted`), reserve
remains `≥ r0` up to `onset` yet collapses to `≤ floor` within
`onset + ceilSteps (r_onset - floor) (drainExtracted - inflow)` steps. -/
theorem complacency_drift_triggers_regime_transition
    (inflow drainBalanced drainExtracted onset r0 floor : Nat)
    (hBal : drainBalanced ≤ inflow) (hExt : inflow < drainExtracted) :
    (∀ t : Nat, t ≤ onset → r0 ≤ khaldunTrace inflow drainBalanced drainExtracted onset r0 t) ∧
    khaldunTrace inflow drainBalanced drainExtracted onset r0
      (onset + ceilSteps (khaldunTrace inflow drainBalanced drainExtracted onset r0 onset - floor)
        (drainExtracted - inflow)) ≤ floor :=
  khaldun_erosion_breaches_within_bound inflow drainBalanced drainExtracted onset r0 floor hBal hExt

/-! ## §4. Non-Entailment Boundaries: `验 ⊭` and `独 ⊭` -/

/-- **Non-Entailment 1 (`验 ⊭`, `m5_prefix_never_certifies`):**
Finite peaceful prefixes of horizon `T` match a regime trajectory switching into extractive decline at
step `T`; no sound finite-prefix monitor can certify eternal institutional stability on finite logs. -/
theorem m5_prefix_never_certifies
    (inflow drainBal drainExt T r0 floor : Nat)
    (hBal : drainBal ≤ inflow) (hExt : inflow < drainExt) (hFloor : floor < r0)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr : Nat → Nat, (∀ t, floor < tr t) → refutes (ratePrefix T tr) = false) :
    refutes (ratePrefix T (khaldunTrace inflow drainBal drainExt T r0)) = false ∧
    ¬ (∀ t, floor < khaldunTrace inflow drainBal drainExt T r0 t) :=
  generational_finite_prefix_never_certifies inflow drainBal drainExt T r0 floor
    hBal hExt hFloor refutes hSound

/-- Configuration for `M5MechanicsLaw` (`独 ⊭`). -/
structure CycleCfg where
  d0 : Nat
  delta : Nat
  period : Nat

/-- Evaluative policy preference for sabbatical remission vs. continuous accumulation (`独 ⊭`). -/
structure CycleValue where
  preferBypass : Bool
  preferRemission : Bool

/-- Cycle/remission separation law (independent of `CycleValue`). -/
def M5MechanicsLaw (cfg : CycleCfg) (_ : CycleValue) : Prop :=
  0 < cfg.delta ∧
  0 < cfg.period ∧
  (∀ t : Nat, remitDebt cfg.d0 cfg.delta cfg.period false t ≤ cfg.period * cfg.delta) ∧
  cfg.period * cfg.delta < remitDebt cfg.d0 cfg.delta cfg.period true (cfg.period * cfg.delta + 1)

/-- Normative preference prescribing sabbatical remission. -/
def M5NormativeTarget (_ : CycleCfg) (v : CycleValue) : Prop :=
  v.preferRemission = true ∧ v.preferBypass = false

def m5WitnessCfg : CycleCfg :=
  { d0 := 0, delta := 2, period := 7 }

theorem m5WitnessCfg_satisfies (v : CycleValue) : M5MechanicsLaw m5WitnessCfg v := by
  have hD : 0 < m5WitnessCfg.delta := Nat.zero_lt_succ 1
  have hP : 0 < m5WitnessCfg.period := Nat.zero_lt_succ 6
  have hPair := remission_bypass_restores_debt_runaway m5WitnessCfg.d0 m5WitnessCfg.delta
    m5WitnessCfg.period hD hP
  exact ⟨hD, hP, hPair.1, hPair.2⟩

/-- **Non-Entailment 2 (`独 ⊭`, `m5_mechanics_never_entails_value`):**
`M5MechanicsLaw` is `EvaluativeIndependence.Independent` of `CycleValue`, constructively satisfiable,
and never entails `M5NormativeTarget`. -/
theorem m5_mechanics_never_entails_value :
    EvaluativeIndependence.Independent M5MechanicsLaw ∧
    ¬ (∀ cfg v, M5MechanicsLaw cfg v → M5NormativeTarget cfg v) := by
  have hInd : EvaluativeIndependence.Independent M5MechanicsLaw := fun _ _ _ h => h
  have hSat : M5MechanicsLaw m5WitnessCfg ⟨true, false⟩ := m5WitnessCfg_satisfies ⟨true, false⟩
  have hNot : ¬ (∀ cfg v, M5MechanicsLaw cfg v → M5NormativeTarget cfg v) :=
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := M5NormativeTarget) hSat (v₀ := ⟨true, false⟩)
      (fun h => Bool.noConfusion h.1)
  exact ⟨hInd, hNot⟩

end InstitutionalCyclesAndPlurality

end InstitutionalDynamics
