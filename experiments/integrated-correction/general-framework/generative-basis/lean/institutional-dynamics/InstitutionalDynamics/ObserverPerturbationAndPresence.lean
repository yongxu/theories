import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import InstitutionalDynamics.GenerationalRateRace

/-!
# Observer Perturbation, Attention Budgets, and Presence (`InstitutionalDynamics.ObserverPerturbationAndPresence`)

Row `FM3` Wave 2 (`0`-axiom `[]`, `Init`-only L1, zero `Mathlib`, zero `Classical.*`), formalizing
irreducible dynamical core `M4`:
1. Observation/regulation overhead eroding viable headroom (`probe_overhead_erodes_reserve_when_exceeding_margin`:
   `s-chinese-huang-yuanfa-denser-laws`).
2. Finite attention/maintenance budget bounding deep ties (`attention_budget_caps_full_depth_ties`:
   `s-greek-aristotle-few-friends`, `s-greek-aristotle-friend-existing`).
3. Extractive overlay unwinding (`overlay_unwinding_restores_viable_headroom`:
   `s-chinese-wangbi-laozi-48`).
4. Volatile presence erasure vs. durable append continuity (`volatile_reset_erases_vs_durable_handoff_preserves`:
   `s-cybernetics-sty-private-repair-volatile-presence`, `s-indian-nyaya-lamp`,
   `s-abrahamic-rushd-causation`).
5. Non-entailment walls (`m4_prefix_never_certifies`, `m4_mechanics_never_entails_value`).

## Limitations & Failure Walls
What is not proved: empirical cognitive attention spans, statutory enforcement costs, or distributed
logging latency parameters are outside this discrete model; zero-probe viability still fails if
underlying net drift turns negative (`inflow < marginDrain`) or goes unobserved past irreversible
depletion (`WALL_M4_ambient_zero_margin_drift`); finite prefixes never certify eternal headroom
(`验 ⊭`); mechanics never entail normative commitments (`独 ⊭`).
-/

namespace InstitutionalDynamics

namespace ObserverPerturbationAndPresence

open Becoming
open Becoming.CoreHelpers
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open InstitutionalDynamics.GenerationalRateRace

/-! ## §1. Probe / Regulation Overhead Eroding Reserve Margin -/

/-- **Probe Overhead Margins (`probe_overhead_erodes_reserve_when_exceeding_margin`):**
With zero probe/regulation levy (`probeCost = 0`), baseline balance `baseDrain ≤ inflow` keeps
`{r | floor ≤ r}` `Modal.Closed` and `floor ≤ r` for all `t`. Once probe overhead `probeCost` pushes
total drain past inflow (`inflow < baseDrain + probeCost`), reserve depletes to `≤ floor` within
`ceilSteps (r0 - floor) (baseDrain + probeCost - inflow)` steps and cannot stay strictly above `floor`. -/
theorem probe_overhead_erodes_reserve_when_exceeding_margin
    (inflow baseDrain probeCost r0 floor : Nat)
    (hBaseSafe : baseDrain ≤ inflow)
    (hProbeBreach : inflow < baseDrain + probeCost) (hInit : floor ≤ r0) :
    (Closed (rateStepRel inflow baseDrain) (fun r => floor ≤ r) ∧
      ∀ t : Nat, floor ≤ rateOrbit inflow baseDrain r0 t) ∧
    rateOrbit inflow (baseDrain + probeCost) r0
      (ceilSteps (r0 - floor) (baseDrain + probeCost - inflow)) ≤ floor := by
  have hInv := (rate_race_stability_invariant inflow baseDrain floor).1 hBaseSafe
  refine ⟨⟨hInv.1, (hInv.2 r0 hInit).2⟩, ?_⟩
  exact (rate_race_exhaustion_bound inflow (baseDrain + probeCost) r0 floor hProbeBreach).1

/-! ## §2. Finite Attention Budget Bounds Full-Depth Ties -/

/-- **Attention Budget Capacity Bound (`attention_budget_caps_full_depth_ties`):**
If each deep relationship consumes at least `minCost > 0` from finite budget `budget`, then any tie
count `k` satisfying `k * minCost ≤ budget` necessarily satisfies `k ≤ budget / minCost`; conversely,
strictly more than `budget / minCost` ties (`budget / minCost < k`) forces budget exhaustion
(`budget < k * minCost`). -/
theorem attention_budget_caps_full_depth_ties
    (budget minCost : Nat) (hMinPos : 0 < minCost) :
    ∀ k : Nat, k * minCost ≤ budget → k ≤ budget / minCost := by
  intro k hLe
  have hDecomp := CoreHelpers.div_mod_decomp hMinPos budget
  match Nat.lt_or_ge (budget / minCost) k with
  | .inl hGt =>
    have hSuccLe : budget / minCost + 1 ≤ k := hGt
    have hMul : (budget / minCost + 1) * minCost ≤ k * minCost :=
      Nat.mul_le_mul_right minCost hSuccLe
    have hBgt : budget < (budget / minCost) * minCost + minCost := by
      have hModLt : budget % minCost < minCost := hDecomp.2
      calc budget = (budget / minCost) * minCost + budget % minCost := hDecomp.1
        _ < (budget / minCost) * minCost + minCost :=
          Nat.add_lt_add_left hModLt ((budget / minCost) * minCost)
    have hSumEq : (budget / minCost + 1) * minCost = (budget / minCost) * minCost + minCost :=
      Nat.succ_mul (budget / minCost) minCost
    exact absurd (Nat.le_trans hBgt (hSumEq ▸ hMul)) (Nat.not_lt_of_le hLe)
  | .inr hOk => exact hOk

/-! ## §3. Unwinding Extractive Overlays (`Laozi 48`) -/

/-- Remaining policy/extractive overlay after `t` subtraction steps (`over0 - t * stepUnwind`). -/
def unwindOverlay (over0 stepUnwind t : Nat) : Nat :=
  over0 - t * stepUnwind

/-- **Overlay Unwinding Restores Viable Headroom (`overlay_unwinding_restores_viable_headroom`):**
When sequential subtraction removes `stepUnwind > 0` per step, residual overlay reaches `0` by
`tZero := ceilSteps over0 stepUnwind`, and whenever baseline balance `baseDrain ≤ inflow` holds at
zero overlay, `{r | floor ≤ r}` stays `Modal.Closed` thereafter. -/
theorem overlay_unwinding_restores_viable_headroom
    (over0 stepUnwind inflow baseDrain floor r0 : Nat)
    (hStepPos : 0 < stepUnwind) (hBaseSafe : baseDrain ≤ inflow) (hInit : floor ≤ r0) :
    unwindOverlay over0 stepUnwind (ceilSteps over0 stepUnwind) = 0 ∧
    (Closed (rateStepRel inflow (baseDrain + unwindOverlay over0 stepUnwind (ceilSteps over0 stepUnwind)))
        (fun r => floor ≤ r) ∧
      ∀ t : Nat, floor ≤ rateOrbit inflow
        (baseDrain + unwindOverlay over0 stepUnwind (ceilSteps over0 stepUnwind)) r0 t) := by
  have hNotLt : ¬ ceilSteps over0 stepUnwind * stepUnwind < over0 := fun hLt =>
    Nat.lt_irrefl (ceilSteps over0 stepUnwind)
      ((CoreHelpers.lt_ceil_div_iff hStepPos (ceilSteps over0 stepUnwind) over0).mp hLt)
  have hZero : unwindOverlay over0 stepUnwind (ceilSteps over0 stepUnwind) = 0 :=
    sub_eq_zero_of_le (Nat.ge_of_not_lt hNotLt)
  have hInv := (rate_race_stability_invariant inflow baseDrain floor).1 hBaseSafe
  refine ⟨hZero, ?_⟩
  rw [hZero, Nat.add_zero]
  exact ⟨hInv.1, (hInv.2 r0 hInit).2⟩

/-! ## §4. Volatile Presence Reset Erasure vs. Durable Append Continuity -/

/-- Ephemeral volatile summary projection collapsing any state log to `[]`. -/
def volatileReset (_ : List Nat) : List Nat := []

/-- Structural non-emptiness predicate without `List.length` equation lemmas. -/
def isCons : List Nat → Bool
  | _ :: _ => true
  | [] => false

/-- **Volatile Reset Erasure vs. Durable Handoff (`volatile_reset_erases_vs_durable_handoff_preserves`):**
(1) Volatile reset merges every non-empty lineage `entry :: hist` with `[]`, refuting any observer
    trying to recover history through `volatileReset` (`Becoming.Kernel.Modal.merged_refutes_judge`).
(2) Durable prepending `entry :: hist` never collapses onto `[]` and preserves distinctions between
    distinct entries (`e₁ ≠ e₂`) or distinct prior histories (`h₁ ≠ h₂`). -/
theorem volatile_reset_erases_vs_durable_handoff_preserves
    {W V : Type} {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w x y, reads w x → reads w y → same x y)
    {val : List Nat → V} (entry : Nat) (hist : List Nat) :
    (¬ same (val (entry :: hist)) (val []) →
      ¬ ∃ observer : List Nat → W,
        ∀ u, (u = entry :: hist ∨ u = []) → reads (observer (volatileReset u)) (val u)) ∧
    entry :: hist ≠ [] ∧
    (∀ e₁ e₂ : Nat, ∀ h₁ h₂ : List Nat, (e₁ ≠ e₂ ∨ h₁ ≠ h₂) → e₁ :: h₁ ≠ e₂ :: h₂) := by
  have hMerge : volatileReset (entry :: hist) = volatileReset [] := rfl
  refine ⟨fun hApart => merged_refutes_judge (D := fun u => u = entry :: hist ∨ u = [])
      hOne (Or.inl rfl) (Or.inr rfl) hMerge hApart,
    fun hNil => Bool.noConfusion (congrArg isCons hNil),
    fun e₁ e₂ h₁ h₂ hDiff hEq => ?_⟩
  have hHead : e₁ = e₂ := congrArg (fun xs => match xs with | x :: _ => x | [] => e₁) hEq
  have hTail : h₁ = h₂ := congrArg List.tail hEq
  exact hDiff.elim (fun he => he hHead) (fun hh => hh hTail)

/-! ## §5. Non-Entailment Boundaries: `验 ⊭` and `独 ⊭` -/

/-- **Non-Entailment 1 (`验 ⊭`, `m4_prefix_never_certifies`):**
Finite quiet prefixes up to horizon `T` agree with a trace where accumulating probe/regulation
overhead exceeds remaining inflow at step `T`; no sound finite-prefix monitor certifies eternal
viability on finite logs. -/
theorem m4_prefix_never_certifies
    (inflow drainSafe drainOver T r0 floor : Nat)
    (hSafe : drainSafe ≤ inflow) (hOver : inflow < drainOver) (hFloor : floor < r0)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr : Nat → Nat, (∀ t, floor < tr t) → refutes (ratePrefix T tr) = false) :
    refutes (ratePrefix T (khaldunTrace inflow drainSafe drainOver T r0)) = false ∧
    ¬ (∀ t, floor < khaldunTrace inflow drainSafe drainOver T r0 t) :=
  generational_finite_prefix_never_certifies inflow drainSafe drainOver T r0 floor
    hSafe hOver hFloor refutes hSound

/-- Configuration for `M4MechanicsLaw` (`独 ⊭`). -/
structure ObserverCfg where
  inflow : Nat
  baseDrain : Nat
  probeCost : Nat
  r0 : Nat
  floor : Nat

/-- Evaluative policy preference over oversight density (`独 ⊭`). -/
structure ObserverValue where
  preferDenseProbing : Bool
  preferMinimalProbing : Bool

/-- Probe-overhead depletion law (independent of `ObserverValue`). -/
def M4MechanicsLaw (cfg : ObserverCfg) (_ : ObserverValue) : Prop :=
  cfg.baseDrain ≤ cfg.inflow ∧
  cfg.inflow < cfg.baseDrain + cfg.probeCost ∧
  cfg.floor < cfg.r0 ∧
  rateOrbit cfg.inflow (cfg.baseDrain + cfg.probeCost) cfg.r0
    (ceilSteps (cfg.r0 - cfg.floor) (cfg.baseDrain + cfg.probeCost - cfg.inflow)) ≤ cfg.floor

/-- Normative preference requiring dense probing. -/
def M4NormativeTarget (_ : ObserverCfg) (v : ObserverValue) : Prop :=
  v.preferDenseProbing = true ∧ v.preferMinimalProbing = false

def m4WitnessCfg : ObserverCfg :=
  { inflow := 4, baseDrain := 3, probeCost := 3, r0 := 8, floor := 1 }

theorem m4WitnessCfg_satisfies (v : ObserverValue) : M4MechanicsLaw m4WitnessCfg v := by
  have hBase : m4WitnessCfg.baseDrain ≤ m4WitnessCfg.inflow :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))
  have hProbe : m4WitnessCfg.inflow < m4WitnessCfg.baseDrain + m4WitnessCfg.probeCost :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))))
  have hFloor : m4WitnessCfg.floor < m4WitnessCfg.r0 :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 6))
  exact ⟨hBase, hProbe, hFloor,
    (rate_race_exhaustion_bound m4WitnessCfg.inflow
      (m4WitnessCfg.baseDrain + m4WitnessCfg.probeCost)
      m4WitnessCfg.r0 m4WitnessCfg.floor hProbe).1⟩

/-- **Non-Entailment 2 (`独 ⊭`, `m4_mechanics_never_entails_value`):**
`M4MechanicsLaw` is `EvaluativeIndependence.Independent` of `ObserverValue`, constructively
satisfiable, and never entails `M4NormativeTarget`. -/
theorem m4_mechanics_never_entails_value :
    EvaluativeIndependence.Independent M4MechanicsLaw ∧
    ¬ (∀ cfg v, M4MechanicsLaw cfg v → M4NormativeTarget cfg v) := by
  have hInd : EvaluativeIndependence.Independent M4MechanicsLaw := fun _ _ _ h => h
  have hSat : M4MechanicsLaw m4WitnessCfg ⟨false, true⟩ := m4WitnessCfg_satisfies ⟨false, true⟩
  have hNot : ¬ (∀ cfg v, M4MechanicsLaw cfg v → M4NormativeTarget cfg v) :=
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := M4NormativeTarget) hSat (v₀ := ⟨false, true⟩)
      (fun h => Bool.noConfusion h.1)
  exact ⟨hInd, hNot⟩

end ObserverPerturbationAndPresence

end InstitutionalDynamics
