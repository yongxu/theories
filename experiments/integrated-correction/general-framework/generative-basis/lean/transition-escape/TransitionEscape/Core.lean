import Becoming.Kernel.Modal
import Becoming.CoreHelpers
import Becoming.ClosedCapture
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.Significance
import GenerativeViability.NonPossessiveSupport
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture
import OverlappingBoundaries.StoppingConflictCore

/-!
# Meta-Attractor Transition Dynamics — Zero-Axiom Relational Core (`TransitionEscape.Core`)

`FPC6` Deep-Water 2 (`L1` layer): strictly `0`-axiom `[]` (`Init` + `Becoming.*` +
`GenerativeViability.NonPossessiveSupport` + `ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture` +
`OverlappingBoundaries.StoppingConflictCore` only; zero Mathlib, zero `propext`, zero
`Classical.choice`, zero `Quot.sound`, zero `sorry`, zero `private`/`lemma`/`class`/unnamed
`instance`, zero market words).

Proves four relational foundations of meta-attractor escape:

1. **Unilateral / Sub-Threshold Exit Impossibility Wall ("Eaten While Leaving") & One-Shot
   Switching Headroom Wall (`subthreshold_exit_drains_below_floor_wall`,
   `oneshot_switch_breaches_headroom_wall`, `unilateral_exit_eaten_witness`):**
   - Below critical coalition mass `k < kCrit`, unbuffered exploitation drain `netDrain > 0`
     drives per-member reserve strictly below `floor` in at most `(r₀ - floor) / netDrain + 1`
     steps, refuting `Becoming.Viability.Kernel`.
   - Even at `k ≥ kCrit`, a one-shot transition whose upfront switching shock exceeds available
     headroom (`r₀ - floor < totalOutlay`) crashes below `floor` in one step.
2. **Staged Conditional Commitment Step-Ladder (`StepCommitInterface`, `staged_ladder_viability_and_reach`,
   `staged_ladder_preserves_openFuture`):**
   - Defines the minimal `0`-axiom commitment interface (`StepCommitInterface`, `PerfectBinding`,
     aligned structurally with `FPC3`'s `CommitScheme`) proving binding blocks retroactive or fake
     stage openings (`binding_blocks_stage_equivocation`).
   - Splitting `totalOutlay = stages * stepOutlay` (`1 < stages`) with per-stage recovery
     `stepOutlay ≤ recovery` strictly lowers required headroom (`stepOutlay < totalOutlay`), keeps every
     reachable state and pre-recovery nadir inside `Becoming.Viability.Kernel`, reaches the target
     cooperative stage `stages`, and preserves `ConstructiveSynthesis.ReflectiveCapture.OpenFuture`
     via revocable abort/release paths back to safe anchor `0`.
3. **Anti-Recapture / Non-Totalization Guard (`closed_coalition_recapture_wall`,
   `external_loss_port_breaks_recapture`, `anti_recapture_concrete_separation_witness`):**
   - Joins `Becoming.ClosedCapture.{lock_outlives_loss, turned_by_loss, reads_beyond_of_apart}`,
     `ConstructiveSynthesis.ReflectiveCapture.self_blinding_trap_persists`, and
     `OverlappingBoundaries.{grimTriggerWar_loses_openFuture, zhigeReopening_preserves_openFuture}`:
     a transition coalition that seals its rule reading to internal share recaptures into a new
     meta-attractor whose external loss grows past every bound, whereas an external loss port
     breaks `ClosedCapture.Unread`, turns the favouring rule once loss reaches `N`, and paired with
     reopening `止戈` preserves `OpenFuture`.
4. **Firewall 1 & Firewall 2 (`transition_firewall1_finite_prefix_wall`,
   `transition_firewall2_not_entails_l1`):**
   - Finite passing prefix observations never certify eternal non-recapture
     (`Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`).
   - Existence of a viable, open-future, non-recapturing transition bridge is
     `Becoming.EvaluativeIndependence.Independent` (`ParamIndep`) and NEVER entails that agents
     *must* take the transition or adopt `Becoming.Unrestricted`.

Rule 2 boundary: every theorem holds of whatever concrete system meets its stated premises
(coalition size vs. threshold, stage recovery, binding verification, external loss port coupling);
recognizing that an actual institution or multi-agent system meets them is empirical and outside
the proof.
-/

namespace TransitionEscape

open Becoming
open Becoming.ClosedCapture
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open Generative
open ConstructiveSynthesis.ReflectiveCapture
open OverlappingBoundaries

universe u v w

/-! ## Section 1: Sub-Threshold Exit Impossibility Wall & One-Shot Headroom Wall -/

/-- Discrete `Nat` reserve parameters for a coalition attempting to leave a locked meta-attractor:
- `floor`: minimum viable reserve (`0 < floor`),
- `yCoop`: per-step cooperative sustenance yield,
- `dBase`: per-step baseline upkeep draw,
- `predLoss`: additional exploitation/predation draw suffered whenever coalition mass `k < kCrit`,
- `kCrit`: critical coalition mass shielding members from external predation. -/
structure CoalitionExitParams where
  floor : Nat
  yCoop : Nat
  dBase : Nat
  predLoss : Nat
  kCrit : Nat

/-- One-step reserve update for an exiting coalition of size `k`. -/
def exitStep (p : CoalitionExitParams) (k r : Nat) : Nat :=
  match Nat.blt k p.kCrit with
  | true => (r + p.yCoop) - (p.dBase + p.predLoss)
  | false => (r + p.yCoop) - p.dBase

/-- `t`-step reserve orbit of an exiting coalition of size `k` starting from reserve `r₀`. -/
def exitOrbit (p : CoalitionExitParams) (k r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => exitStep p k (exitOrbit p k r₀ t)

/-- Single-action deterministic `Generative.Process` for `exitStep p k`. -/
def exitProcess (p : CoalitionExitParams) (k : Nat) : Process Nat Unit :=
  ⟨fun r _ r' => r' = exitStep p k r⟩

theorem exitOrbit_reach (p : CoalitionExitParams) (k r₀ : Nat) :
    ∀ t : Nat, Reach (exitProcess p k) r₀ (exitOrbit p k r₀ t)
  | 0 => Reach.refl (exitProcess p k) r₀
  | t + 1 =>
    (exitOrbit_reach p k r₀ t).trans (Reach.of_step (a := ()) rfl)

theorem nat_blt_eq_true_of_lt {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  unfold Nat.blt
  exact Nat.ble_eq_true_of_le h

theorem nat_blt_eq_false_of_le {a b : Nat} (h : b ≤ a) : Nat.blt a b = false := by
  unfold Nat.blt
  cases hb : Nat.ble (a + 1) b with
  | false => rfl
  | true =>
    have hlt : a + 1 ≤ b := Nat.le_of_ble_eq_true hb
    exact False.elim (Nat.not_lt_of_ge h hlt)

theorem exitStep_subthreshold (p : CoalitionExitParams) {k : Nat} (hk : k < p.kCrit) (r : Nat) :
    exitStep p k r = (r + p.yCoop) - (p.dBase + p.predLoss) := by
  unfold exitStep
  rw [nat_blt_eq_true_of_lt hk]

theorem exitStep_superthreshold (p : CoalitionExitParams) {k : Nat} (hk : p.kCrit ≤ k) (r : Nat) :
    exitStep p k r = (r + p.yCoop) - p.dBase := by
  unfold exitStep
  rw [nat_blt_eq_false_of_le hk]

/-- Algebraic helper: `(r + y) - (y + d) = r - d` in `Nat` (`0` axioms). -/
theorem nat_add_sub_add_cancel (r y d : Nat) : (r + y) - (y + d) = r - d := by
  rw [← Naturals.sub_sub, Naturals.add_sub_cancel]

/-- Under sub-threshold net drain `netDrain = (dBase + predLoss) - yCoop`, one step reduces
reserve to `r - netDrain`. -/
theorem exitStep_subthreshold_eq_sub (p : CoalitionExitParams) {k : Nat} (hk : k < p.kCrit)
    (hDrain : p.yCoop ≤ p.dBase + p.predLoss) (r : Nat) :
    exitStep p k r = r - ((p.dBase + p.predLoss) - p.yCoop) := by
  rw [exitStep_subthreshold p hk r]
  have hEq : p.dBase + p.predLoss = p.yCoop + ((p.dBase + p.predLoss) - p.yCoop) :=
    (Naturals.add_sub_of_le hDrain).symm
  exact (congrArg (fun n => (r + p.yCoop) - n) hEq).trans
    (nat_add_sub_add_cancel r p.yCoop ((p.dBase + p.predLoss) - p.yCoop))

/-- Exact `t`-step reserve drawdown along a sub-threshold exit orbit. -/
theorem exitOrbit_subthreshold_eq (p : CoalitionExitParams) {k : Nat} (hk : k < p.kCrit)
    (hDrain : p.yCoop ≤ p.dBase + p.predLoss) (r₀ : Nat) :
    ∀ t : Nat, exitOrbit p k r₀ t = r₀ - t * ((p.dBase + p.predLoss) - p.yCoop)
  | 0 => by
    change r₀ = r₀ - 0 * ((p.dBase + p.predLoss) - p.yCoop)
    rw [Nat.zero_mul, Nat.sub_zero]
  | t + 1 => by
    have ih := exitOrbit_subthreshold_eq p hk hDrain r₀ t
    change exitStep p k (exitOrbit p k r₀ t) = r₀ - (t + 1) * ((p.dBase + p.predLoss) - p.yCoop)
    rw [exitStep_subthreshold_eq_sub p hk hDrain, ih, Naturals.sub_sub, Nat.succ_mul]

/-- Arithmetic helper: for any `a, d : Nat` with `0 < d`, `a < (a / d + 1) * d` (`0` axioms). -/
theorem nat_lt_succ_div_mul {a d : Nat} (hd : 0 < d) : a < (a / d + 1) * d := by
  have hDecomp := CoreHelpers.div_mod_decomp hd a
  rw [Nat.succ_mul]
  have hLt : (a / d) * d + a % d < (a / d) * d + d := Nat.add_lt_add_left hDecomp.2 ((a / d) * d)
  exact Eq.subst (motive := fun n => n < (a / d) * d + d) hDecomp.1.symm hLt

/-- **Wall 1A — Unilateral / Sub-Threshold Exit Impossibility ("Eaten While Leaving"):**
Whenever an exiting coalition has mass `k < p.kCrit` and suffers strictly positive net exploitation
drain `p.yCoop < p.dBase + p.predLoss` with `0 < p.floor`, its reserve strictly breaches `p.floor`
within `t ≤ (r₀ - p.floor) / netDrain + 1` steps, refuting `Becoming.Viability.Kernel`. -/
theorem subthreshold_exit_drains_below_floor_wall
    (p : CoalitionExitParams) {k r₀ : Nat}
    (hFloorPos : 0 < p.floor)
    (hk : k < p.kCrit)
    (hNet : p.yCoop < p.dBase + p.predLoss) :
    let netDrain := (p.dBase + p.predLoss) - p.yCoop
    (∃ t : Nat, t ≤ (r₀ - p.floor) / netDrain + 1 ∧ exitOrbit p k r₀ t < p.floor) ∧
    ¬ Viability.Kernel (exitProcess p k) (fun r => p.floor ≤ r) r₀ := by
  intro netDrain
  have hDrainLe : p.yCoop ≤ p.dBase + p.predLoss := Nat.le_of_lt hNet
  have hNetPos : 0 < netDrain :=
    Nat.lt_of_add_lt_add_left
      (Eq.subst (motive := fun n => p.yCoop + 0 < n) (Naturals.add_sub_of_le hDrainLe).symm hNet)
  let tStar : Nat := (r₀ - p.floor) / netDrain + 1
  have hProdGt : r₀ - p.floor < tStar * netDrain := nat_lt_succ_div_mul hNetPos
  have hOrbEq : exitOrbit p k r₀ tStar = r₀ - tStar * netDrain :=
    exitOrbit_subthreshold_eq p hk hDrainLe r₀ tStar
  have hBreach : exitOrbit p k r₀ tStar < p.floor := by
    rw [hOrbEq]
    cases Nat.le_total r₀ (tStar * netDrain) with
    | inl hZero =>
      have hEq0 : r₀ - tStar * netDrain = 0 := Becoming.sub_eq_zero_of_le hZero
      rw [hEq0]
      exact hFloorPos
    | inr hGe =>
      have hSumLt : r₀ < tStar * netDrain + p.floor := by
        cases Nat.le_total p.floor r₀ with
        | inl hFl =>
          have hAdd := Nat.add_lt_add_right hProdGt p.floor
          have hSubAdd : (r₀ - p.floor) + p.floor = r₀ := Naturals.sub_add_cancel hFl
          exact Eq.subst (motive := fun n => n < tStar * netDrain + p.floor) hSubAdd hAdd
        | inr hFl =>
          have hPos : 0 < tStar * netDrain :=
            Nat.lt_of_le_of_lt (Nat.zero_le (r₀ - p.floor)) hProdGt
          have h1 : r₀ ≤ p.floor := hFl
          have h2 : p.floor < tStar * netDrain + p.floor := by
            have h0 := Nat.add_lt_add_right hPos p.floor
            exact Eq.subst (motive := fun n => n < tStar * netDrain + p.floor) (Nat.zero_add p.floor) h0
          exact Nat.lt_of_le_of_lt h1 h2
      have hSubAdd2 : (r₀ - tStar * netDrain) + tStar * netDrain = r₀ := Naturals.sub_add_cancel hGe
      have hAddLt : (r₀ - tStar * netDrain) + tStar * netDrain < p.floor + tStar * netDrain := by
        rw [hSubAdd2, Nat.add_comm p.floor (tStar * netDrain)]
        exact hSumLt
      exact Nat.lt_of_add_lt_add_right hAddLt
  refine ⟨⟨tStar, Nat.le_refl tStar, hBreach⟩, fun hKern => ?_⟩
  have hLe : p.floor ≤ exitOrbit p k r₀ tStar :=
    hKern (exitOrbit p k r₀ tStar) (exitOrbit_reach p k r₀ tStar)
  exact Nat.not_lt_of_ge hLe hBreach

/-- **Super-Threshold Coalition Viability:** At or above critical mass `p.kCrit ≤ k` with
sustainable internal yield `p.dBase ≤ p.yCoop`, the exiting coalition never loses reserve and
remains inside `Becoming.Viability.Kernel` forever. -/
theorem superthreshold_exit_viability_kernel
    (p : CoalitionExitParams) {k r₀ : Nat}
    (hk : p.kCrit ≤ k) (hInit : p.floor ≤ r₀) (hSust : p.dBase ≤ p.yCoop) :
    Viability.Kernel (exitProcess p k) (fun r => p.floor ≤ r) r₀ := by
  have hCert : Viability.Certificate (exitProcess p k) (fun r => p.floor ≤ r) (fun r => p.floor ≤ r) := by
    refine ⟨fun _ h => h, fun r _ r' hstep hr => ?_⟩
    rw [hstep, exitStep_superthreshold p hk r]
    have hNonDec : r ≤ (r + p.yCoop) - p.dBase :=
      Naturals.le_sub_of_add_le (Nat.add_comm p.dBase r ▸ Nat.add_le_add_left hSust r)
    exact Nat.le_trans hr hNonDec
  exact hCert.kernel hInit

/-- Concrete witness parameters (`floor = 4, yCoop = 2, dBase = 2, predLoss = 3, kCrit = 3`). -/
def concreteExitParams : CoalitionExitParams where
  floor := 4
  yCoop := 2
  dBase := 2
  predLoss := 3
  kCrit := 3

/-- **Concrete Unilateral Exit Counterexample ("Eaten While Leaving"):**
At `r₀ = 10, floor = 4, kCrit = 3`, a unilateral exit (`k = 1 < 3`) drops to reserve `1 < 4` by
step `3` and fails `Viability.Kernel`, whereas a critical coalition (`k = 3`) stays in
`Viability.Kernel` eternally. -/
theorem unilateral_exit_eaten_witness :
    exitOrbit concreteExitParams 1 10 3 = 1 ∧
    exitOrbit concreteExitParams 1 10 3 < concreteExitParams.floor ∧
    ¬ Viability.Kernel (exitProcess concreteExitParams 1) (fun r => concreteExitParams.floor ≤ r) 10 ∧
    Viability.Kernel (exitProcess concreteExitParams 3) (fun r => concreteExitParams.floor ≤ r) 10 := by
  have hWall := subthreshold_exit_drains_below_floor_wall concreteExitParams (k := 1) (r₀ := 10)
    (Nat.zero_lt_succ 3)
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1)))
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))))
  have hKern := superthreshold_exit_viability_kernel concreteExitParams (k := 3) (r₀ := 10)
    (Nat.le_refl 3)
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 6)))))
    (Nat.le_refl 2)
  exact ⟨rfl, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), hWall.2, hKern⟩

/-- Single-step one-shot transition process applying full switching shock `totalOutlay` at once. -/
def oneShotSwitchProcess (totalOutlay : Nat) : Process Nat Unit :=
  ⟨fun r _ r' => r' = r - totalOutlay⟩

/-- **Wall 1B — One-Shot Switching Headroom Impossibility:**
Even at critical mass, if upfront switching shock `totalOutlay` exceeds available headroom
`r₀ - floor < totalOutlay` (with `0 < floor`), one-shot switching breaches `floor` in one step and
fails `Viability.Kernel`. -/
theorem oneshot_switch_breaches_headroom_wall (floor r₀ totalOutlay : Nat)
    (hFloorPos : 0 < floor) (hExceed : r₀ - floor < totalOutlay) :
    r₀ - totalOutlay < floor ∧
    ¬ Viability.Kernel (oneShotSwitchProcess totalOutlay) (fun r => floor ≤ r) r₀ := by
  have hLt : r₀ - totalOutlay < floor := by
    cases Nat.le_total r₀ totalOutlay with
    | inl hZero =>
      rw [Becoming.sub_eq_zero_of_le hZero]
      exact hFloorPos
    | inr hGe =>
      have hSumLt : r₀ < totalOutlay + floor := by
        cases Nat.le_total floor r₀ with
        | inl hFl =>
          have hAdd := Nat.add_lt_add_right hExceed floor
          exact Eq.subst (motive := fun n => n < totalOutlay + floor) (Naturals.sub_add_cancel hFl) hAdd
        | inr hFl =>
          have hPos : 0 < totalOutlay := Nat.lt_of_le_of_lt (Nat.zero_le (r₀ - floor)) hExceed
          have h2 : floor < totalOutlay + floor :=
            Eq.subst (motive := fun n => n < totalOutlay + floor) (Nat.zero_add floor)
              (Nat.add_lt_add_right hPos floor)
          exact Nat.lt_of_le_of_lt hFl h2
      have hAddLt : (r₀ - totalOutlay) + totalOutlay < floor + totalOutlay := by
        rw [Naturals.sub_add_cancel hGe, Nat.add_comm floor totalOutlay]
        exact hSumLt
      exact Nat.lt_of_add_lt_add_right hAddLt
  refine ⟨hLt, fun hKern => ?_⟩
  have hLe : floor ≤ r₀ - totalOutlay :=
    hKern (r₀ - totalOutlay) (Reach.of_step (a := ()) rfl)
  exact Nat.not_lt_of_ge hLe hLt

/-! ## Section 2: Staged Conditional Commitment Step-Ladder (`FPC3` + `OpenFuture` Interface) -/

/-- Minimal `0`-axiom commitment verification interface for staged reciprocal transitions
(aligned structurally with `FPC3` `CryptoClosure.CommitScheme` without cross-worktree imports). -/
structure StepCommitInterface (M : Type u) (R : Type v) (C : Type w) where
  commit : M → R → C
  verify : C → M → R → Bool
  correct : ∀ m r, verify (commit m r) m r = true

/-- **Perfect Binding:** a commitment `c` cannot open validly to two distinct stage receipts. -/
def StepCommitPerfectBinding {M : Type u} {R : Type v} {C : Type w}
    (S : StepCommitInterface M R C) : Prop :=
  ∀ c m₁ r₁ m₂ r₂, S.verify c m₁ r₁ = true → S.verify c m₂ r₂ = true → m₁ = m₂

/-- Under `StepCommitPerfectBinding`, a counterparty that committed to stage receipt `m₁` cannot
equivocate a fake receipt `m₂ ≠ m₁`: verification returns `false`, triggering safe revocation. -/
theorem binding_blocks_stage_equivocation {M : Type u} {R : Type v} {C : Type w}
    {S : StepCommitInterface M R C} (hBind : StepCommitPerfectBinding S)
    {m₁ m₂ : M} (r₁ r₂ : R) (hNe : m₁ ≠ m₂) :
    S.verify (S.commit m₁ r₁) m₂ r₂ = false := by
  cases hV : S.verify (S.commit m₁ r₁) m₂ r₂ with
  | false => rfl
  | true =>
    exact False.elim (hNe (hBind (S.commit m₁ r₁) m₁ r₁ m₂ r₂ (S.correct m₁ r₁) hV))

/-- Parameters for an `m`-stage conditional reciprocal transition ladder. -/
structure StagedLadderParams where
  floor : Nat
  r₀ : Nat
  stages : Nat
  stepOutlay : Nat
  recovery : Nat

/-- Configuration `(stage, reserve)` along the staged transition ladder. -/
structure LadderState where
  stage : Nat
  res : Nat

/-- Actions available at every rung of the staged transition ladder:
- `advance`: execute one verified reciprocal step (paying `stepOutlay`, then recovering `recovery`),
- `revoke`: abort/release back to safe anchor `stage = 0` without paying additional shock. -/
inductive LadderAct where
  | advance
  | revoke

/-- Transition relation for the staged conditional commitment step-ladder. -/
def stagedLadderStep (L : StagedLadderParams) (st : LadderState) (act : LadderAct)
    (st' : LadderState) : Prop :=
  match act with
  | .advance =>
    match Nat.blt st.stage L.stages with
    | true => st' = ⟨st.stage + 1, (st.res - L.stepOutlay) + L.recovery⟩
    | false => st' = st
  | .revoke => st' = ⟨0, st.res⟩

/-- Staged conditional commitment ladder process. -/
def stagedLadderProcess (L : StagedLadderParams) : Process LadderState LadderAct :=
  ⟨stagedLadderStep L⟩

/-- Initial anchor state `⟨0, L.r₀⟩` of the staged ladder. -/
def ladderInit (L : StagedLadderParams) : LadderState :=
  ⟨0, L.r₀⟩

/-- Open-future target family on the staged ladder: BOTH returning to safe anchor (`stage = 0`)
AND reaching full cooperative completion (`stage = L.stages`) must remain reachable forever. -/
def ladderTargets (L : StagedLadderParams) (g : LadderState → Prop) : Prop :=
  g = (fun st => st.stage = 0) ∨ g = (fun st => st.stage = L.stages)

theorem stagedLadder_res_nondec (L : StagedLadderParams)
    (hFloorHead : L.floor + L.stepOutlay ≤ L.r₀)
    (hRec : L.stepOutlay ≤ L.recovery) :
    Invariant (stagedLadderProcess L) (fun st => L.r₀ ≤ st.res ∧ st.stage ≤ L.stages) := by
  intro st act st' hstep ⟨hRes, hStg⟩
  cases act with
  | revoke =>
    rw [hstep]
    exact ⟨hRes, Nat.zero_le L.stages⟩
  | advance =>
    dsimp only [stagedLadderProcess, stagedLadderStep] at hstep
    cases hlt : Nat.blt st.stage L.stages with
    | false =>
      rw [hlt] at hstep
      rw [hstep]
      exact ⟨hRes, hStg⟩
    | true =>
      rw [hlt] at hstep
      rw [hstep]
      have hStageLt : st.stage < L.stages := by
        unfold Nat.blt at hlt
        exact Nat.le_of_ble_eq_true hlt
      have hStepLeRes : L.stepOutlay ≤ st.res :=
        Nat.le_trans (Nat.le_trans (Nat.le_add_left L.stepOutlay L.floor) hFloorHead) hRes
      have hResKeep : st.res ≤ (st.res - L.stepOutlay) + L.recovery := by
        have h1 : st.res = (st.res - L.stepOutlay) + L.stepOutlay := (Naturals.sub_add_cancel hStepLeRes).symm
        exact Eq.subst (motive := fun n => n ≤ (st.res - L.stepOutlay) + L.recovery) h1.symm
          (Nat.add_le_add_left hRec (st.res - L.stepOutlay))
      exact ⟨Nat.le_trans hRes hResKeep, hStageLt⟩

/-- Advancing `k` steps from `⟨0, r⟩` reaches `⟨k, r'⟩` for every `k ≤ L.stages`. -/
theorem stagedLadder_reach_stage (L : StagedLadderParams) (r : Nat) :
    ∀ k : Nat, k ≤ L.stages →
      ∃ r' : Nat, Reach (stagedLadderProcess L) ⟨0, r⟩ ⟨k, r'⟩
  | 0, _ => ⟨r, Reach.refl (stagedLadderProcess L) ⟨0, r⟩⟩
  | k + 1, hk =>
    match stagedLadder_reach_stage L r k (Nat.le_trans (Nat.le_succ k) hk) with
    | ⟨rk, hReachK⟩ =>
      have hStep : (stagedLadderProcess L).step ⟨k, rk⟩ .advance ⟨k + 1, (rk - L.stepOutlay) + L.recovery⟩ := by
        dsimp only [stagedLadderProcess, stagedLadderStep]
        rw [nat_blt_eq_true_of_lt hk]
      ⟨(rk - L.stepOutlay) + L.recovery, hReachK.trans (Reach.of_step hStep)⟩

/-- **Constructive Staged Commitment Ladder Theorem (`staged_ladder_viability_and_openFuture`):**
Whenever `L.floor + L.stepOutlay ≤ L.r₀` and `L.stepOutlay ≤ L.recovery`:
1. *Viability & pre-recovery nadir safety:* every reachable state stays inside
   `Viability.Kernel` for `fun st => L.floor ≤ st.res ∧ L.floor ≤ st.res - L.stepOutlay` (even the
   pre-recovery nadir stays `≥ L.floor`!).
2. *Goal reachability:* the full cooperative stage `L.stages` is reachable from `ladderInit L`.
3. *Strict headroom reduction vs. one-shot switching:* whenever `1 < L.stages`, `0 < L.stepOutlay`,
   `0 < L.floor`, and `L.r₀ - L.floor < L.stages * L.stepOutlay`, `L.stepOutlay < L.stages * L.stepOutlay`
   and one-shot switching crashes below `L.floor` while the staged ladder stays viable!
4. *Revocable `OpenFuture`:* `OpenFuture (stagedLadderProcess L) (ladderTargets L) (ladderInit L)`
   holds eternally — from every reachable rung, both safe anchor `0` and full cooperative stage
   `L.stages` remain reachable. -/
theorem staged_ladder_viability_and_openFuture (L : StagedLadderParams)
    (hFloorHead : L.floor + L.stepOutlay ≤ L.r₀)
    (hRec : L.stepOutlay ≤ L.recovery) :
    Viability.Kernel (stagedLadderProcess L)
      (fun st => L.floor ≤ st.res ∧ L.floor ≤ st.res - L.stepOutlay) (ladderInit L) ∧
    (∃ rFin : Nat, Reach (stagedLadderProcess L) (ladderInit L) ⟨L.stages, rFin⟩) ∧
    OpenFuture (stagedLadderProcess L) (ladderTargets L) (ladderInit L) ∧
    (1 < L.stages → 0 < L.stepOutlay → 0 < L.floor → L.r₀ - L.floor < L.stages * L.stepOutlay →
      L.stepOutlay < L.stages * L.stepOutlay ∧
      ¬ Viability.Kernel (oneShotSwitchProcess (L.stages * L.stepOutlay)) (fun r => L.floor ≤ r) L.r₀) := by
  have hInv := stagedLadder_res_nondec L hFloorHead hRec
  have hInitInv : L.r₀ ≤ (ladderInit L).res ∧ (ladderInit L).stage ≤ L.stages :=
    ⟨Nat.le_refl L.r₀, Nat.zero_le L.stages⟩
  have hKern : Viability.Kernel (stagedLadderProcess L)
      (fun st => L.floor ≤ st.res ∧ L.floor ≤ st.res - L.stepOutlay) (ladderInit L) := by
    intro st hReach
    have hst := hInv.reach hReach hInitInv
    have hFlRes : L.floor + L.stepOutlay ≤ st.res := Nat.le_trans hFloorHead hst.1
    have hNadir : L.floor ≤ st.res - L.stepOutlay :=
      Naturals.le_sub_of_add_le (Nat.add_comm L.stepOutlay L.floor ▸ hFlRes)
    exact ⟨Nat.le_trans (Nat.le_add_right L.floor L.stepOutlay) hFlRes, hNadir⟩
  have hGoal : ∃ rFin : Nat, Reach (stagedLadderProcess L) (ladderInit L) ⟨L.stages, rFin⟩ :=
    stagedLadder_reach_stage L L.r₀ L.stages (Nat.le_refl L.stages)
  have hOpen : OpenFuture (stagedLadderProcess L) (ladderTargets L) (ladderInit L) := by
    intro st _ g hg
    have hRev : Reach (stagedLadderProcess L) st ⟨0, st.res⟩ :=
      Reach.of_step (a := .revoke) rfl
    cases hg with
    | inl hZero =>
      rw [hZero]
      exact ⟨⟨0, st.res⟩, hRev, rfl⟩
    | inr hFull =>
      rw [hFull]
      match stagedLadder_reach_stage L st.res L.stages (Nat.le_refl L.stages) with
      | ⟨rFin, hUp⟩ => exact ⟨⟨L.stages, rFin⟩, hRev.trans hUp, rfl⟩
  refine ⟨hKern, hGoal, hOpen, fun hGt1 hCostPos hFlPos hExceed => ?_⟩
  have hStrict : L.stepOutlay < L.stages * L.stepOutlay := by
    have hMul : 2 * L.stepOutlay ≤ L.stages * L.stepOutlay := Nat.mul_le_mul_right L.stepOutlay hGt1
    have hLt2 : L.stepOutlay < 2 * L.stepOutlay := by
      have hEq : 2 * L.stepOutlay = L.stepOutlay + L.stepOutlay := by
        rw [Nat.succ_mul, Nat.one_mul]
      rw [hEq]
      have h0 := Nat.add_lt_add_left hCostPos L.stepOutlay
      exact Eq.subst (motive := fun n => n < L.stepOutlay + L.stepOutlay) (Nat.add_zero L.stepOutlay) h0
    exact Nat.lt_of_lt_of_le hLt2 hMul
  exact ⟨hStrict, (oneshot_switch_breaches_headroom_wall L.floor L.r₀ (L.stages * L.stepOutlay)
    hFlPos hExceed).2⟩

/-- Concrete L1 staged-ladder witness (`floor = 4, r₀ = 7, stages = 4, stepOutlay = 2, recovery = 2`):
headroom `3 < 8 = totalOutlay` crashes one-shot switching, while the 4-stage ladder stays viable
(nadir `≥ 5 ≥ 4`), reaches stage `4`, and preserves `OpenFuture`. -/
def concreteStagedLadder : StagedLadderParams where
  floor := 4
  r₀ := 7
  stages := 4
  stepOutlay := 2
  recovery := 2

theorem staged_ladder_concrete_separation_witness :
    Viability.Kernel (stagedLadderProcess concreteStagedLadder)
      (fun st => concreteStagedLadder.floor ≤ st.res ∧
        concreteStagedLadder.floor ≤ st.res - concreteStagedLadder.stepOutlay)
      (ladderInit concreteStagedLadder) ∧
    (∃ rFin : Nat, Reach (stagedLadderProcess concreteStagedLadder)
      (ladderInit concreteStagedLadder) ⟨4, rFin⟩) ∧
    OpenFuture (stagedLadderProcess concreteStagedLadder)
      (ladderTargets concreteStagedLadder) (ladderInit concreteStagedLadder) ∧
    ¬ Viability.Kernel (oneShotSwitchProcess 8) (fun r => 4 ≤ r) 7 := by
  have h6le7 : 6 ≤ 7 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))))))
  have hAll := staged_ladder_viability_and_openFuture concreteStagedLadder h6le7 (Nat.le_refl 2)
  have h1lt4 : 1 < 4 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))
  have h3lt8 : 3 < 8 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 4))))
  exact ⟨hAll.1, hAll.2.1, hAll.2.2.1, (hAll.2.2.2 h1lt4 (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) h3lt8).2⟩

/-! ## Section 3: Anti-Recapture / Non-Totalization Guard (`ClosedCapture` Broken by External Ports) -/

/-- **Wall 1C — Closed Coalition Recapture Wall (`closed_coalition_recapture_wall`):**
If a transition coalition seals its rule update to read only internal coalition share
(`ClosedCapture.join fA fB` + `ClosedCapture.joinRead hA`) and locks under a favouring rule while
external loss accrues (`Accrues fB`), then at EVERY future step `t`, external loss grows past
`b + t` while the coalition stays locked forever (`ClosedCapture.lock_outlives_loss`) — forming a
new self-sealing meta-attractor. -/
theorem closed_coalition_recapture_wall
    {A : Type u} {R : Type w}
    {P : Ideals.Preorder A} {M : Ideals.Preorder R} {favours : R → Prop}
    {fA : A → R → A} {fB : A × Nat → R → Nat} {hA : A → R → R} {reads : Nat → Bool}
    (raises : RuleCapture.Raises P favours fA)
    (monotone : RuleCapture.ReadsShare P M hA)
    (upper : ∀ {g g'}, M.le g g' → favours g → favours g')
    (accrues : ClosedCapture.Accrues fB)
    {a : A} {b : Nat} {g : R}
    (locked : RuleCapture.Locked M favours hA (a, g)) (t : Nat) :
    ClosedCapture.Unread (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) ∧
    b + t ≤ (Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) t).1.2 ∧
    RuleCapture.Locked M favours hA
      ((Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) t).1.1,
       (Pace.paced (ClosedCapture.join fA fB) (ClosedCapture.joinRead hA) reads ((a, b), g) t).2) := by
  have hOut := ClosedCapture.lock_outlives_loss (reads := reads) (b := b) raises monotone upper accrues locked t
  exact ⟨ClosedCapture.join_unread fA fB hA, hOut.1, hOut.2.1⟩

/-- **Constructive Anti-Recapture / Non-Totalization Guard (`external_loss_port_breaks_recapture`):**
Equipping the coalition with an external loss port `hPort : A × Nat → R → R` that stops favouring
whenever external loss reaches `N` (`∀ p g, N ≤ p.2 → ¬ favours (hPort p g)`):
1. Breaks internal-share closure (`¬ ClosedCapture.Unread`) whenever differing external losses
   separate the rule read (`hApart`);
2. Forces the favouring lock to turn at `r + 1` for every reading step `r` with `N ≤ b + r`
   (`ClosedCapture.turned_by_loss`);
3. Paired with `zhigeReopeningProcess`, preserves `OpenFuture` back to `.peace`, contrasting with
   `grimTriggerWarProcess` which permanently loses `OpenFuture`. -/
theorem external_loss_port_breaks_recapture
    {A : Type u} {R : Type w}
    {fA : A → R → A} {fB : A × Nat → R → Nat} {hPort : A × Nat → R → R}
    {reads : Nat → Bool} {favours : R → Prop}
    (accrues : ClosedCapture.Accrues fB)
    {N : Nat} (turns : ∀ p g, N ≤ p.2 → ¬ favours (hPort p g))
    {a : A} {b b' : Nat} {g : R} {r : Nat}
    (at_r : reads r = true) (past : N ≤ b + r)
    (hApart : hPort (a, b) g ≠ hPort (a, b') g) :
    ¬ ClosedCapture.Unread (ClosedCapture.join fA fB) hPort ∧
    ¬ favours (Pace.paced (ClosedCapture.join fA fB) hPort reads ((a, b), g) (r + 1)).2 ∧
    OpenFuture zhigeReopeningProcess peaceTarget .peace ∧
    ¬ OpenFuture grimTriggerWarProcess peaceTarget .peace := by
  have hNotUnread : ¬ ClosedCapture.Unread (ClosedCapture.join fA fB) hPort :=
    fun hU => hApart (hU.2 a b b' g)
  have hTurned : ¬ favours (Pace.paced (ClosedCapture.join fA fB) hPort reads ((a, b), g) (r + 1)).2 :=
    ClosedCapture.turned_by_loss accrues turns at_r past
  exact ⟨hNotUnread, hTurned, zhigeReopening_preserves_openFuture, grimTriggerWar_loses_openFuture.2⟩

/-- **Concrete Anti-Recapture Separation Witness:**
On `ClosedCapture.Beyond`, reading only internal share stays locked forever as external loss grows
unboundedly (`Beyond.closed_locked`), whereas opening the external loss port `Beyond.lossRead`
breaks `Unread` (`Beyond.open_reads`), turns the favouring rule from step `2` onward
(`Beyond.open_turned`), and lowers the dominant share at step `3` (`Beyond.open_falls`) — joined
with `zhigeReopening_preserves_openFuture` vs. `grimTriggerWar_loses_openFuture`. -/
theorem anti_recapture_concrete_separation_witness :
    (∀ t, t ≤ (ClosedCapture.Beyond.closed t).1.2 ∧
      RuleCapture.Locked RuleCapture.CarrierCounts.order RuleCapture.CarrierCounts.favours
        ClosedCapture.Beyond.closedRead
        ((ClosedCapture.Beyond.closed t).1.1, (ClosedCapture.Beyond.closed t).2)) ∧
    (¬ ClosedCapture.Unread
      (ClosedCapture.join RuleCapture.CarrierCounts.select ClosedCapture.Beyond.lossStep)
      ClosedCapture.Beyond.lossRead) ∧
    (∀ r, 1 ≤ r → ¬ RuleCapture.CarrierCounts.favours (ClosedCapture.Beyond.opened (r + 1)).2) ∧
    (¬ RuleCapture.CarrierCounts.order.le (ClosedCapture.Beyond.opened 2).1.1
      (ClosedCapture.Beyond.opened 3).1.1) ∧
    OpenFuture zhigeReopeningProcess peaceTarget .peace ∧
    ¬ OpenFuture grimTriggerWarProcess peaceTarget .peace :=
  ⟨fun t => ⟨(ClosedCapture.Beyond.closed_locked t).1, (ClosedCapture.Beyond.closed_locked t).2.1⟩,
   ClosedCapture.Beyond.open_reads,
   fun _ hr => ClosedCapture.Beyond.open_turned hr,
   ClosedCapture.Beyond.open_falls.2.2,
   zhigeReopening_preserves_openFuture,
   grimTriggerWar_loses_openFuture.2⟩

/-! ## Section 4: Firewall 1 (Finite Prefix) & Firewall 2 (`ParamIndep` / `not_entails`) -/

/-- **Firewall 1 — Finite Transition Logs Never Certify Eternal Non-Recapture:**
Directly specializes `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad` and
`agree_refutes_exact_classifier`: any sound finite-horizon monitor `refutes` passing an eternally
non-recapturing trajectory `tGood` must also pass a recapturing trajectory `tBad` sharing its
`T`-step prefix, and no `T`-prefix-closed classifier is both sound and complete. -/
theorem transition_firewall1_finite_prefix_wall
    {Tr : Type u} {Q : Type v}
    (prefixOf : Nat → Tr → Q) (T : Nat)
    {EternalNonRecapture : Tr → Prop}
    {tGood tBad : Tr}
    (hAgree : prefixOf T tGood = prefixOf T tBad)
    (hGood : EternalNonRecapture tGood)
    (hBad : ¬ EternalNonRecapture tBad)
    (refutes : Q → Bool)
    (hSound : ∀ t, EternalNonRecapture t → refutes (prefixOf T t) = false)
    (cert : Tr → Prop)
    (hClosed : Kernel.Modal.Closed (fun a b => prefixOf T a = prefixOf T b) cert) :
    refutes (prefixOf T tBad) = false ∧
    ¬ ((∀ t, EternalNonRecapture t → cert t) ∧ (∀ t, cert t → EternalNonRecapture t)) :=
  ⟨FinitePrefixFirewall.sound_prefix_monitor_passes_bad prefixOf T hAgree hGood refutes hSound,
   (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => prefixOf T a = prefixOf T b) hAgree hGood hBad cert hClosed).2.2⟩

/-- Concrete prefix extraction for boolean non-recapture streams (`0` axioms). -/
def streamPrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | n + 1, s => s n :: streamPrefix n s

theorem streamPrefix_eq_of_agree {s₁ s₂ : Nat → Bool} :
    ∀ T : Nat, (∀ t, t < T → s₁ t = s₂ t) → streamPrefix T s₁ = streamPrefix T s₂
  | 0, _ => rfl
  | n + 1, h => by
    unfold streamPrefix
    have hHead : s₁ n = s₂ n := h n (Nat.lt_succ_self n)
    have hTail : streamPrefix n s₁ = streamPrefix n s₂ :=
      streamPrefix_eq_of_agree n (fun t ht => h t (Nat.lt_trans ht (Nat.lt_succ_self n)))
    rw [hHead, hTail]

/-- Concrete Firewall-1 witness: for ANY horizon `T`, the eternally open stream `fun _ => true`
and the delayed-recapture stream `fun t => Nat.blt t T` share identical `T`-step prefixes yet split
eternal non-recapture (`∀ t, s t = true`). -/
theorem transition_firewall1_concrete_witness (T : Nat) (refutes : List Bool → Bool)
    (hSound : ∀ s : Nat → Bool, (∀ t, s t = true) → refutes (streamPrefix T s) = false) :
    let tGood : Nat → Bool := fun _ => true
    let tBad : Nat → Bool := fun t => Nat.blt t T
    streamPrefix T tGood = streamPrefix T tBad ∧
    (∀ t, tGood t = true) ∧
    ¬ (∀ t, tBad t = true) ∧
    refutes (streamPrefix T tBad) = false := by
  intro tGood tBad
  have hAgree : streamPrefix T tGood = streamPrefix T tBad :=
    streamPrefix_eq_of_agree T (fun t ht => (nat_blt_eq_true_of_lt ht).symm)
  have hGood : ∀ t, tGood t = true := fun _ => rfl
  have hNotBad : ¬ (∀ t, tBad t = true) := fun hall => by
    have hT : Nat.blt T T = true := hall T
    have hF : Nat.blt T T = false := nat_blt_eq_false_of_le (Nat.le_refl T)
    exact Bool.noConfusion (hF.symm.trans hT)
  exact ⟨hAgree, hGood, hNotBad,
    FinitePrefixFirewall.sound_prefix_monitor_passes_bad streamPrefix T hAgree hGood refutes hSound⟩

/-- Bundled L1 dynamical bridge configuration `(exitParams, ladderParams, k)` for Firewall 2. -/
structure TransitionBridgeL1Spec where
  exitP : CoalitionExitParams
  ladderP : StagedLadderParams
  coalitionSize : Nat

/-- Purely dynamical viability predicate on `TransitionBridgeL1Spec` (reads no evaluative parameter):
super-threshold viability + staged ladder viability & reach + revocable `OpenFuture`. -/
def ViableTransitionBridgeL1 (d : TransitionBridgeL1Spec) : Prop :=
  Viability.Kernel (exitProcess d.exitP d.coalitionSize)
    (fun r => d.exitP.floor ≤ r) d.ladderP.r₀ ∧
  Viability.Kernel (stagedLadderProcess d.ladderP)
    (fun st => d.ladderP.floor ≤ st.res ∧ d.ladderP.floor ≤ st.res - d.ladderP.stepOutlay)
    (ladderInit d.ladderP) ∧
  (∃ rFin : Nat, Reach (stagedLadderProcess d.ladderP)
    (ladderInit d.ladderP) ⟨d.ladderP.stages, rFin⟩) ∧
  OpenFuture (stagedLadderProcess d.ladderP) (ladderTargets d.ladderP) (ladderInit d.ladderP)

/-- Concrete witness inhabiting `ViableTransitionBridgeL1`. -/
def concreteViableBridgeL1 : TransitionBridgeL1Spec where
  exitP := concreteExitParams
  ladderP := concreteStagedLadder
  coalitionSize := 3

theorem concreteViableBridgeL1_holds : ViableTransitionBridgeL1 concreteViableBridgeL1 := by
  have h4le7 : 4 ≤ 7 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 3))))
  have h6le7 : 6 ≤ 7 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))))))
  have hExit := superthreshold_exit_viability_kernel concreteExitParams (k := 3) (r₀ := 7)
    (Nat.le_refl 3) h4le7 (Nat.le_refl 2)
  have hLad := staged_ladder_viability_and_openFuture concreteStagedLadder h6le7 (Nat.le_refl 2)
  exact ⟨hExit, hLad.1, hLad.2.1, hLad.2.2.1⟩

/-- **Firewall 2 (L1 `0`-Axiom `ParamIndep` / `not_entails`):**
The dynamical viability of a transition bridge (`ViableTransitionBridgeL1`) is
`EvaluativeIndependence.Independent` (`Becoming.Kernel.Modal.ParamIndep`) of ANY external
normative/choice parameter `v : V`. Consequently:
1. It NEVER entails any normative requirement `MustTake d v` that some counter-parameter `v₀`
   declines at a viable bridge `d`;
2. It NEVER entails `Becoming.Unrestricted sig`;
3. Concrete non-vacuous witness: at `concreteViableBridgeL1`, both taking (`true`) and declining
   (`false`) the transition remain consistent with the viable bridge dynamics. -/
theorem transition_firewall2_not_entails_l1 {V : Type v}
    (MustTake : TransitionBridgeL1Spec → V → Prop)
    {d : TransitionBridgeL1Spec} (hViable : ViableTransitionBridgeL1 d)
    {v₀ : V} (hDecline : ¬ MustTake d v₀) :
    let law : TransitionBridgeL1Spec → V → Prop := fun d' _ => ViableTransitionBridgeL1 d'
    EvaluativeIndependence.Independent law ∧
    ¬ (∀ d' v, law d' v → MustTake d' v) ∧
    (¬ ∀ sig : Unit → Nat → Unit → Prop, ViableTransitionBridgeL1 concreteViableBridgeL1 →
        Becoming.Unrestricted sig) := by
  intro law
  have hInd : EvaluativeIndependence.Independent law :=
    EvaluativeIndependence.independent_of_dynamics ViableTransitionBridgeL1
  have hNotMust : ¬ (∀ d' v, law d' v → MustTake d' v) :=
    hInd.cannot_entail_dep (d := d) (v := v₀) hViable hDecline
  have hIndSig : EvaluativeIndependence.Independent
      (fun (d' : TransitionBridgeL1Spec) (_ : Unit → Nat → Unit → Prop) =>
        ViableTransitionBridgeL1 d') :=
    EvaluativeIndependence.independent_of_dynamics ViableTransitionBridgeL1
  have hNotUnr : ¬ ∀ sig : Unit → Nat → Unit → Prop,
      ViableTransitionBridgeL1 concreteViableBridgeL1 → Becoming.Unrestricted sig := fun hAll =>
    (hIndSig.entails_iff_universal_at_dep
      (Target := fun _ sig => Becoming.Unrestricted sig)
      (d := concreteViableBridgeL1) (v := fun _ _ _ => False)
      concreteViableBridgeL1_holds).mp hAll (fun _ _ _ => False) ((), 0, ())
  exact ⟨hInd, hNotMust, hNotUnr⟩

end TransitionEscape
