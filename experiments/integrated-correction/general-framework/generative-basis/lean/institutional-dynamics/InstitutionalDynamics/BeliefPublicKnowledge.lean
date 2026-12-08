import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import InstitutionalDynamics.GenerationalRateRace

/-!
# Reflexive Self-Fulfilling Beliefs, Trust Traps, and Open Repair (`InstitutionalDynamics.BeliefPublicKnowledge`)

Row `FM3` Wave 2 (`0`-axiom `[]`, `Init`-only L1, zero `Mathlib`, zero `Classical.*`), formalizing
irreducible dynamical core `M2`:
1. Coarse belief-projection blindness (`belief_projection_blind_to_cooperative_capacity`): merging
   intact and degraded latent cooperative capacities behind the same observed suspicion/trust level
   refutes any gauge reading solely through belief (`Becoming.Kernel.Modal`).
2. Self-fulfilling suspicion trap (`reflexive_suspicion_trap_closed`): when `trust < trustFloor`,
   defensive non-cooperation keeps `{s | s.1 < trustFloor}` `Modal.Closed` and drives reserve drain
   below `floor` within `ceilSteps (r0 - floor) (defectDrain - inflow)`
   (`s-ai-alignment-ma-selfishness-prophecy`, `s-ai-alignment-zhishan-belief-manufactures-trap`,
   `s-philosophy-sspiral-belief-makes-trap`).
3. Verifiable repair & forgiveness recovery (`verifiable_repair_exits_trap_within_bound`): verifiable
   incremental trust gain `repairGain > 0` lifts trust across `trustFloor` within
   `ceilSteps (trustFloor - t0) repairGain` steps (`s-chinese-forgiveness-sought`,
   `s-ai-alignment-ma-positive-recursion`).
4. Blind unverified trust vulnerability (`unverified_trust_drains_under_hidden_defector`): extending
   trust without verification against a net-extracting defector drains reserve to `≤ floor` in finite
   steps (`s-philosophy-kpso-trust-before-verification`, `s-philosophy-sspiral-trust-output`).
5. Non-entailment walls (`m2_prefix_never_certifies`, `m2_mechanics_never_entails_value`).

## Limitations & Failure Walls
What is not proved: empirical psychological or multi-agent LLM parameters are outside this model;
repair recovery assumes honest verifiable repair steps (`0 < repairGain`) — if adversarial noise or
deceptive signals masquerade as repair, recovery fails (tested in `experiments/wisdom-dynamics-frontier-lab/`
as `WALL_M2_deceptive_repair_signal`); finite logs never certify eternal trust (`验 ⊭`); mechanics
never entail normative commitments (`独 ⊭`).
-/

namespace InstitutionalDynamics

namespace BeliefPublicKnowledge

open Becoming
open Becoming.CoreHelpers
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open InstitutionalDynamics.GenerationalRateRace

/-! ## §1. Coarse Belief Projection vs. Latent Cooperative Capacity -/

/-- Coarse observer reading solely the current observed belief/trust score `(trust, latentCap) ↦ trust`. -/
def beliefObs (p : Nat × Nat) : Nat := p.1

/-- **Belief Projection Blindness (`belief_projection_blind_to_cooperative_capacity`):**
Whenever an intact latent-cooperator `(t0, capHi)` and a genuinely degraded partner `(t0, capLo)`
share observed belief `t0`, every judge reading only `beliefObs` must assign `same` to their true
assessments and fails whenever `¬ same (val (t0, capHi)) (val (t0, capLo))`. -/
theorem belief_projection_blind_to_cooperative_capacity
    {W V : Type} {reads : W → V → Prop} {same : V → V → Prop}
    (hOne : ∀ w x y, reads w x → reads w y → same x y)
    {val : Nat × Nat → V} (t0 capHi capLo : Nat) :
    (∀ judge : Nat → W,
      reads (judge (beliefObs (t0, capHi))) (val (t0, capHi)) →
      reads (judge (beliefObs (t0, capLo))) (val (t0, capLo)) →
      same (val (t0, capHi)) (val (t0, capLo))) ∧
    (¬ same (val (t0, capHi)) (val (t0, capLo)) →
      ¬ ∃ judge : Nat → W,
        ∀ u, (u = (t0, capHi) ∨ u = (t0, capLo)) → reads (judge (beliefObs u)) (val u)) := by
  have hMerge : beliefObs (t0, capHi) = beliefObs (t0, capLo) := rfl
  refine ⟨fun judge h1 h2 => merged_reads_alike hOne hMerge h1 h2, ?_⟩
  intro hApart
  exact merged_refutes_judge (D := fun u => u = (t0, capHi) ∨ u = (t0, capLo))
    hOne (Or.inl rfl) (Or.inr rfl) hMerge hApart

/-! ## §2. Self-Fulfilling Suspicion Trap -/

/-- Coupled `(trust, reserve)` step: if `trust < trustFloor`, mutual suspicion locks non-cooperation
(trust capped non-increasing by `suspicionDecay`, reserve subject to `defectDrain`); above threshold,
cooperation restores `coopTrust` and flows at `coopDrain`. -/
def beliefStep (trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay : Nat)
    (s : Nat × Nat) : Nat × Nat :=
  if s.1 < trustFloor then (s.1 - suspicionDecay, rateStep inflow defectDrain s.2)
  else (s.1 + coopTrust, rateStep inflow coopDrain s.2)

/-- Deterministic orbit of coupled `(trust, reserve)` state. -/
def beliefOrbit (trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay : Nat)
    (s : Nat × Nat) : Nat → Nat × Nat
  | 0 => s
  | t + 1 => beliefStep trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay
      (beliefOrbit trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay s t)

/-- Single-step relation of `beliefStep`. -/
def beliefStepRel (trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay : Nat)
    (s s' : Nat × Nat) : Prop :=
  s' = beliefStep trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay s

theorem beliefOrbit_low_eq_rateOrbit
    (trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay : Nat)
    (s : Nat × Nat) (hs : s.1 < trustFloor) :
    ∀ t : Nat,
      (beliefOrbit trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay s t).1 < trustFloor ∧
      (beliefOrbit trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay s t).2 =
        rateOrbit inflow defectDrain s.2 t
  | 0 => ⟨hs, rfl⟩
  | k + 1 => by
    have ih := beliefOrbit_low_eq_rateOrbit trustFloor inflow coopDrain defectDrain
      coopTrust suspicionDecay s hs k
    have hPos : beliefStep trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay
        (beliefOrbit trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay s k) =
        ((beliefOrbit trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay s k).1 -
          suspicionDecay,
         rateStep inflow defectDrain
          (beliefOrbit trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay s k).2) :=
      if_pos ih.1
    show (beliefStep trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay
        (beliefOrbit trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay s k)).1 < trustFloor ∧
      (beliefStep trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay
        (beliefOrbit trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay s k)).2 =
        rateStep inflow defectDrain (rateOrbit inflow defectDrain s.2 k)
    rw [hPos, ih.2]
    exact ⟨Nat.lt_of_le_of_lt (Nat.sub_le _ _) ih.1, rfl⟩

/-- **Reflexive Suspicion Trap (`reflexive_suspicion_trap_closed`):**
(1) The defensive-suspicion region `{s | s.1 < trustFloor}` is `Modal.Closed`.
(2) Starting below `trustFloor`, reserve matches `rateOrbit inflow defectDrain` at every step, and
    whenever defensive non-cooperation induces net drain (`inflow < defectDrain`), reserve reaches
    `≤ floor` within `ceilSteps (s.2 - floor) (defectDrain - inflow)` steps while trust stays trapped
    strictly below `trustFloor`. -/
theorem reflexive_suspicion_trap_closed
    (trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay floor : Nat)
    (hNet : inflow < defectDrain) :
    Closed (beliefStepRel trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay)
      (fun s => s.1 < trustFloor) ∧
    (∀ s : Nat × Nat, s.1 < trustFloor →
      (∀ t : Nat,
        (beliefOrbit trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay s t).1 < trustFloor) ∧
      (beliefOrbit trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay s
        (ceilSteps (s.2 - floor) (defectDrain - inflow))).2 ≤ floor) := by
  have hClosed : Closed (beliefStepRel trustFloor inflow coopDrain defectDrain coopTrust suspicionDecay)
      (fun s => s.1 < trustFloor) := by
    intro s hs s' hEq
    rw [hEq]
    show (if s.1 < trustFloor then (s.1 - suspicionDecay, rateStep inflow defectDrain s.2)
      else (s.1 + coopTrust, rateStep inflow coopDrain s.2)).1 < trustFloor
    rw [if_pos hs]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hs
  refine ⟨hClosed, fun s hs => ?_⟩
  have hLow := beliefOrbit_low_eq_rateOrbit trustFloor inflow coopDrain defectDrain
    coopTrust suspicionDecay s hs
  refine ⟨fun t => (hLow t).1, ?_⟩
  rw [(hLow _).2]
  exact (rate_race_exhaustion_bound inflow defectDrain s.2 floor hNet).1

/-! ## §3. Verifiable Repair & Blind Trust Drain Wall -/

/-- Additive verifiable trust-repair schedule (`t0 + t * repairGain`). -/
def repairTrustOrbit (t0 repairGain t : Nat) : Nat :=
  t0 + t * repairGain

/-- **Verifiable Repair Recovery (`verifiable_repair_exits_trap_within_bound`):**
For any initial trust `t0` and strictly positive verified repair step `0 < repairGain`, verified
repair crosses `trustFloor` by `N := ceilSteps (trustFloor - t0) repairGain` and preserves
`trustFloor ≤ repairTrustOrbit t0 repairGain t` for all `t ≥ N`. -/
theorem verifiable_repair_exits_trap_within_bound
    (t0 repairGain trustFloor : Nat) (hGain : 0 < repairGain) :
    let tExit := ceilSteps (trustFloor - t0) repairGain
    trustFloor ≤ repairTrustOrbit t0 repairGain tExit ∧
    ∀ t : Nat, tExit ≤ t → trustFloor ≤ repairTrustOrbit t0 repairGain t := by
  intro tExit
  have hNotLt : ¬ tExit * repairGain < trustFloor - t0 := fun hLt =>
    Nat.lt_irrefl tExit ((CoreHelpers.lt_ceil_div_iff hGain tExit (trustFloor - t0)).mp hLt)
  have hGe : trustFloor - t0 ≤ tExit * repairGain := Nat.ge_of_not_lt hNotLt
  have hAtExit : trustFloor ≤ repairTrustOrbit t0 repairGain tExit :=
    Nat.le_trans (CoreHelpers.le_add_sub_self_nat trustFloor t0)
      (Nat.add_le_add_left hGe t0)
  have hAfter : ∀ t : Nat, tExit ≤ t → trustFloor ≤ repairTrustOrbit t0 repairGain t := by
    intro t ht
    exact Nat.le_trans hAtExit (Nat.add_le_add_left (Nat.mul_le_mul_right repairGain ht) t0)
  exact ⟨hAtExit, hAfter⟩

/-- **Unverified Trust Drain Wall (`unverified_trust_drains_under_hidden_defector`):**
Extending unilateral trust against a hidden defector draining `defectExtract > inflow` depletes
reserve `r0` to `≤ floor` within `ceilSteps (r0 - floor) (defectExtract - inflow)` steps. -/
theorem unverified_trust_drains_under_hidden_defector
    (inflow defectExtract r0 floor : Nat) (hExtract : inflow < defectExtract) (hFloor : floor < r0) :
    rateOrbit inflow defectExtract r0 (ceilSteps (r0 - floor) (defectExtract - inflow)) ≤ floor ∧
    ¬ ∀ t : Nat, floor < rateOrbit inflow defectExtract r0 t :=
  ⟨(rate_race_exhaustion_bound inflow defectExtract r0 floor hExtract).1,
   (rate_race_overshoot_wall inflow defectExtract r0 floor hExtract).2 hFloor⟩

/-! ## §4. Non-Entailment Boundaries: `验 ⊭` and `独 ⊭` -/

/-- **Non-Entailment 1 (`验 ⊭`, `m2_prefix_never_certifies`):**
Finite peaceful prefixes of any horizon `T` match a hidden-defection onset trajectory switching to
net drain `defectLate > inflow` at step `T`; no sound finite-prefix monitor can certify eternal
viability on the post-onset collapse trace. -/
theorem m2_prefix_never_certifies
    (inflow coopDrain defectLate T r0 floor : Nat)
    (hCoop : coopDrain ≤ inflow) (hDef : inflow < defectLate) (hFloor : floor < r0)
    (refutes : List Nat → Bool)
    (hSound : ∀ tr : Nat → Nat, (∀ t, floor < tr t) → refutes (ratePrefix T tr) = false) :
    refutes (ratePrefix T (khaldunTrace inflow coopDrain defectLate T r0)) = false ∧
    ¬ (∀ t, floor < khaldunTrace inflow coopDrain defectLate T r0 t) :=
  generational_finite_prefix_never_certifies inflow coopDrain defectLate T r0 floor
    hCoop hDef hFloor refutes hSound

/-- Configuration for `M2MechanicsLaw` (`独 ⊭`). -/
structure BeliefCfg where
  inflow : Nat
  defectDrain : Nat
  r0 : Nat
  floor : Nat

/-- Evaluative policy preference for forgiveness vs. punitive sanction (`独 ⊭`). -/
structure BeliefValue where
  preferUnconditionalTrust : Bool
  preferPunitiveSanction : Bool

/-- Reflexive trust/drain structural law (independent of `BeliefValue`). -/
def M2MechanicsLaw (cfg : BeliefCfg) (_ : BeliefValue) : Prop :=
  cfg.inflow < cfg.defectDrain ∧
  cfg.floor < cfg.r0 ∧
  rateOrbit cfg.inflow cfg.defectDrain cfg.r0
    (ceilSteps (cfg.r0 - cfg.floor) (cfg.defectDrain - cfg.inflow)) ≤ cfg.floor

/-- Normative policy target prescribing unconditional trust. -/
def M2NormativeTarget (_ : BeliefCfg) (v : BeliefValue) : Prop :=
  v.preferUnconditionalTrust = true ∧ v.preferPunitiveSanction = false

def m2WitnessCfg : BeliefCfg :=
  { inflow := 1, defectDrain := 3, r0 := 7, floor := 1 }

theorem m2WitnessCfg_satisfies (v : BeliefValue) : M2MechanicsLaw m2WitnessCfg v := by
  have hNet : m2WitnessCfg.inflow < m2WitnessCfg.defectDrain :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))
  have hFloor : m2WitnessCfg.floor < m2WitnessCfg.r0 :=
    Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 5))
  exact ⟨hNet, hFloor,
    (rate_race_exhaustion_bound m2WitnessCfg.inflow m2WitnessCfg.defectDrain
      m2WitnessCfg.r0 m2WitnessCfg.floor hNet).1⟩

/-- **Non-Entailment 2 (`独 ⊭`, `m2_mechanics_never_entails_value`):**
`M2MechanicsLaw` is `EvaluativeIndependence.Independent` of `BeliefValue`, is constructively
satisfiable, and therefore never entails `M2NormativeTarget`. -/
theorem m2_mechanics_never_entails_value :
    EvaluativeIndependence.Independent M2MechanicsLaw ∧
    ¬ (∀ cfg v, M2MechanicsLaw cfg v → M2NormativeTarget cfg v) := by
  have hInd : EvaluativeIndependence.Independent M2MechanicsLaw := fun _ _ _ h => h
  have hSat : M2MechanicsLaw m2WitnessCfg ⟨false, true⟩ := m2WitnessCfg_satisfies ⟨false, true⟩
  have hNot : ¬ (∀ cfg v, M2MechanicsLaw cfg v → M2NormativeTarget cfg v) :=
    EvaluativeIndependence.Independent.cannot_entail_dep hInd
      (Target := M2NormativeTarget) hSat (v₀ := ⟨false, true⟩)
      (fun h => Bool.noConfusion h.1)
  exact ⟨hInd, hNot⟩

end BeliefPublicKnowledge

end InstitutionalDynamics
