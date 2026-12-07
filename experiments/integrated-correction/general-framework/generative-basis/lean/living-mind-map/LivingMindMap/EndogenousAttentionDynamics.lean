import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.OplaxHistory
import Becoming.CoreHelpers
import ConstructiveSynthesis.ReflectiveCaptureAndOpenFuture

/-!
# Endogenous Attention Dynamics (`LivingMindMap.EndogenousAttentionDynamics`)

Row `LMM1`, Module 2. Pure `0`-axiom (`[]`), `Init`-only L1 module (`0` Mathlib, `0` `UniversalKernel`,
`0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` `private`/`lemma`,
`0` warnings, zero `*firewall*` identifiers).

Formalizes endogenous living-mind attention dynamics (`注 / 意 / 专 / 散 / 疲 / 休 / 观 / 止`)
inside discrete `Init`-only transition systems:
1. **Bottom-Up Salience Interrupt vs Top-Down Executive Hold (`注 / 意 / 专 / 散 / 警`):**
   - `pure_bottom_up_distraction_drains_wall`: pure bottom-up salience capture (`bottomUpOnly`)
     chases every incoming distractor, abandons task completion, drains reserve to `0`, and exits
     `Viability.Kernel`.
   - `pure_top_down_tunnel_blindness_wall`: pure rigid top-down executive hold (`topDownRigid`)
     blocks genuine substrate-hazard interrupts, drains reserve to `0` under hazard, and exits
     `Viability.Kernel`.
   - `gated_dual_pathway_preserves_viability_and_task`: gated dual-pathway attention filters out
     spurious salience while admitting verified substrate hazards, preserving BOTH `Viability.Kernel`
     and `OpenFuture` under arbitrary `(realHazard, distractor)` disturbance streams.
2. **Dynamic Attentional Fatigue `B(t)` & Restorative Pause `止 / 休` (`疲 / 休 / 止`):**
   - `unrested_continuous_load_collapses_effective_budget`: continuous load without restorative
     pause drains effective attention capacity `B(t)` monotonically to `0`, exiting `Viability.Kernel`.
   - `periodic_restorative_pause_preserves_attention_kernel`: periodic restorative pause (`止/休`)
     replenishes `B(t)` above the attention floor before depletion, preserving `Viability.Kernel` and
     `OpenFuture` of active focused engagement.
3. **Bounded-Cost Meta-Attention `观` (`观 / 躁`):**
   - `continuous_meta_monitoring_self_starves_wall`: continuous every-step meta-monitoring (`观`
     every tick) consumes full per-step budget, self-starving reserve to `0` (`¬ Viability.Kernel`).
   - `cadenced_meta_attention_breaks_lock_within_budget`: cadenced meta-attention (`观` every 2 ticks)
     breaks attentional capture lock-in (`locked := false`) while keeping reserve net non-negative,
     preserving `Viability.Kernel` and `OpenFuture`.

## Limitations & Failure Walls
All theorems hold strictly inside discrete `Init`-only transition models (`AGENTS.md` Rule 2);
whether biological or artificial attention mechanisms match these discrete budgets, cadence ratios,
and hazard-validity gates requires empirical verification, while `验 ⊭` and `独 ⊭` remain unbroken.
-/

set_option genInjectivity false

namespace LivingMindMap.EndogenousAttentionDynamics

open Becoming
open Becoming.Kernel.Modal
open Becoming.CoreHelpers
open Generative
open ConstructiveSynthesis.ReflectiveCapture

/-! ## 1. Bottom-Up Salience Interrupt vs Top-Down Executive Hold -/

/-- Three endogenous attention control regimes. -/
inductive AttentionPathwayMode where
  | bottomUpOnly : AttentionPathwayMode
  | topDownRigid : AttentionPathwayMode
  | gatedDualPathway : AttentionPathwayMode

/-- External attention disturbance at a single step:
- `realHazard`: genuine substrate/environmental hazard requiring interrupt;
- `distractor`: high-salience irrelevant lure. -/
structure AttnDisturbance where
  realHazard : Bool
  distractor : Bool

/-- Attention-task state: `reserve` (viability stock), `taskProgress` (cumulative task work),
and `onTask` (`专` focus alignment). -/
structure DualAttnState where
  reserve : Nat
  taskProgress : Nat
  onTask : Bool

def dualAttnViable (st : DualAttnState) : Prop :=
  1 ≤ st.reserve

/-- Bottom-up-only step (`散`): any distractor or hazard hijacks focus (`onTask := false`) and
consumes reserve without net recovery. -/
def bottomUpStep (st : DualAttnState) (d : AttnDisturbance) : DualAttnState :=
  match d.distractor with
  | true => { reserve := st.reserve - 1, taskProgress := st.taskProgress, onTask := false }
  | false =>
    match d.realHazard with
    | true => { reserve := st.reserve - 1, taskProgress := st.taskProgress, onTask := false }
    | false => { reserve := st.reserve, taskProgress := st.taskProgress + 1, onTask := true }

def bottomUpProc : Process DualAttnState AttnDisturbance :=
  Viability.disturbed bottomUpStep (fun _ => True)

theorem bottomUp_distractor_drain (r p : Nat) (ot : Bool) :
    ∀ k : Nat,
      (Viability.history bottomUpStep ⟨r, p, ot⟩ (fun _ => ⟨false, true⟩) k).reserve = r - k
  | 0 => (Nat.sub_zero r).symm
  | k + 1 => by
    have ih := bottomUp_distractor_drain r p ot k
    have hStep :
        (Viability.history bottomUpStep ⟨r, p, ot⟩ (fun _ => ⟨false, true⟩) (k + 1)).reserve =
        (Viability.history bottomUpStep ⟨r, p, ot⟩ (fun _ => ⟨false, true⟩) k).reserve - 1 := rfl
    rw [hStep, ih, Nat.sub_succ]
    rfl

/-- **Theorem 1.1 (`pure_bottom_up_distraction_drains_wall`):**
Under pure bottom-up salience capture (`bottomUpProc`), an adversarial distractor stream (`realHazard =
false, distractor = true`) pulls focus off-task (`onTask = false`), leaves `taskProgress` frozen at
`0`, and drains `reserve` to `0` in `r` steps, exiting `Viability.Kernel`. -/
theorem pure_bottom_up_distraction_drains_wall (r : Nat) :
    (Viability.history bottomUpStep ⟨r, 0, true⟩ (fun _ => ⟨false, true⟩) r).reserve = 0 ∧
    ¬ Viability.Kernel bottomUpProc dualAttnViable ⟨r, 0, true⟩ := by
  have hZero :
      (Viability.history bottomUpStep ⟨r, 0, true⟩ (fun _ => ⟨false, true⟩) r).reserve = 0 :=
    (bottomUp_distractor_drain r 0 true r).trans (Nat.sub_self r)
  have hNotKer : ¬ Viability.Kernel bottomUpProc dualAttnViable ⟨r, 0, true⟩ := by
    intro hKer
    have hReach := Viability.history_reach (f := bottomUpStep) (adm := fun _ => True)
      (s := ⟨r, 0, true⟩) (d := fun _ => ⟨false, true⟩) (fun _ => trivial) r
    have hPos := hKer _ hReach
    change 1 ≤ _ at hPos
    rw [hZero] at hPos
    exact Nat.not_succ_le_zero 0 hPos
  exact ⟨hZero, hNotKer⟩

/-- Pure top-down rigid hold (`死守/盲专`): ignores both distractors and genuine substrate hazards;
when `realHazard = true`, unmitigated hazard drains `reserve` by `1`. -/
def topDownRigidStep (st : DualAttnState) (d : AttnDisturbance) : DualAttnState :=
  match d.realHazard with
  | true => { reserve := st.reserve - 1, taskProgress := st.taskProgress + 1, onTask := true }
  | false => { reserve := st.reserve, taskProgress := st.taskProgress + 1, onTask := true }

def topDownRigidProc : Process DualAttnState AttnDisturbance :=
  Viability.disturbed topDownRigidStep (fun _ => True)

theorem topDownRigid_hazard_drain (r p : Nat) (ot : Bool) :
    ∀ k : Nat,
      (Viability.history topDownRigidStep ⟨r, p, ot⟩ (fun _ => ⟨true, false⟩) k).reserve = r - k
  | 0 => (Nat.sub_zero r).symm
  | k + 1 => by
    have ih := topDownRigid_hazard_drain r p ot k
    have hStep :
        (Viability.history topDownRigidStep ⟨r, p, ot⟩ (fun _ => ⟨true, false⟩) (k + 1)).reserve =
        (Viability.history topDownRigidStep ⟨r, p, ot⟩ (fun _ => ⟨true, false⟩) k).reserve - 1 := rfl
    rw [hStep, ih, Nat.sub_succ]
    rfl

/-- **Theorem 1.2 (`pure_top_down_tunnel_blindness_wall`):**
Pure rigid top-down hold (`topDownRigidProc`) keeps `onTask = true` under a sustained real hazard
(`realHazard = true, distractor = false`), yet blind tunnel-focus drains `reserve` to `0` in `r`
steps, exiting `Viability.Kernel`. -/
theorem pure_top_down_tunnel_blindness_wall (r : Nat) :
    (Viability.history topDownRigidStep ⟨r, 0, true⟩ (fun _ => ⟨true, false⟩) r).reserve = 0 ∧
    ¬ Viability.Kernel topDownRigidProc dualAttnViable ⟨r, 0, true⟩ := by
  have hZero :
      (Viability.history topDownRigidStep ⟨r, 0, true⟩ (fun _ => ⟨true, false⟩) r).reserve = 0 :=
    (topDownRigid_hazard_drain r 0 true r).trans (Nat.sub_self r)
  have hNotKer : ¬ Viability.Kernel topDownRigidProc dualAttnViable ⟨r, 0, true⟩ := by
    intro hKer
    have hReach := Viability.history_reach (f := topDownRigidStep) (adm := fun _ => True)
      (s := ⟨r, 0, true⟩) (d := fun _ => ⟨true, false⟩) (fun _ => trivial) r
    have hPos := hKer _ hReach
    change 1 ≤ _ at hPos
    rw [hZero] at hPos
    exact Nat.not_succ_le_zero 0 hPos
  exact ⟨hZero, hNotKer⟩

/-- Gated dual-pathway attention (`注+意` with salience-validity filter):
- when `realHazard = true`, bottom-up interrupt fires (`onTask := false`), mitigating hazard and
  protecting `reserve` (maintaining floor `≥ 1`);
- when `realHazard = false`, top-down executive gate suppresses `distractor`, keeps `onTask := true`,
  and advances `taskProgress := st.taskProgress + 1`. -/
def gatedDualStep (st : DualAttnState) (d : AttnDisturbance) : DualAttnState :=
  match d.realHazard with
  | true => { reserve := st.reserve, taskProgress := st.taskProgress, onTask := false }
  | false => { reserve := st.reserve, taskProgress := st.taskProgress + 1, onTask := true }

def gatedDualProc : Process DualAttnState AttnDisturbance :=
  Viability.disturbed gatedDualStep (fun _ => True)

def gatedDualTargets (g : DualAttnState → Prop) : Prop :=
  g = (fun st => st.onTask = true ∧ 1 ≤ st.reserve) ∨
  g = (fun st => st.onTask = false ∧ 1 ≤ st.reserve)

structure GatedDualPathwayOutcome (r : Nat) : Prop where
  bottomUpFailsSameState :
    ¬ Viability.Kernel bottomUpProc dualAttnViable ⟨r, 0, true⟩
  topDownFailsSameState :
    ¬ Viability.Kernel topDownRigidProc dualAttnViable ⟨r, 0, true⟩
  gatedPreservesViabilityKernel :
    Viability.Kernel gatedDualProc dualAttnViable ⟨r, 0, true⟩
  gatedPreservesOpenFuture :
    OpenFuture gatedDualProc gatedDualTargets ⟨r, 0, true⟩

/-- **Theorem 1.3 (`gated_dual_pathway_preserves_viability_and_task`):**
For any positive initial reserve `1 ≤ r`, gated dual-pathway attention (`gatedDualProc`)
strictly dominates both pure bottom-up distraction and pure top-down tunnel blindness: it preserves
`Viability.Kernel` under all `(realHazard, distractor)` streams AND preserves `OpenFuture` of both
focused task progress (`onTask = true`) and hazard-alert responsiveness (`onTask = false`). -/
theorem gated_dual_pathway_preserves_viability_and_task (r : Nat) (hr : 1 ≤ r) :
    GatedDualPathwayOutcome r := by
  have hBU := (pure_bottom_up_distraction_drains_wall r).2
  have hTD := (pure_top_down_tunnel_blindness_wall r).2
  have hCert : Viability.Certificate gatedDualProc dualAttnViable dualAttnViable := by
    refine ⟨fun _ h => h, fun st d t hStep hRes => ?_⟩
    have ht : t = gatedDualStep st d := hStep.2
    rw [ht]
    unfold gatedDualStep
    cases d.realHazard with
    | true => exact hRes
    | false => exact hRes
  have hKer : Viability.Kernel gatedDualProc dualAttnViable ⟨r, 0, true⟩ :=
    hCert.kernel hr
  have hOpen : OpenFuture gatedDualProc gatedDualTargets ⟨r, 0, true⟩ := by
    intro t hReach g hg
    have htRes : 1 ≤ t.reserve := hCert.closed.reach hReach hr
    cases hg with
    | inl hFocus =>
      subst hFocus
      refine ⟨gatedDualStep t ⟨false, false⟩,
        Reach.of_step (a := ⟨false, false⟩) ⟨trivial, rfl⟩, ?_⟩
      exact ⟨rfl, htRes⟩
    | inr hAlert =>
      subst hAlert
      refine ⟨gatedDualStep t ⟨true, false⟩,
        Reach.of_step (a := ⟨true, false⟩) ⟨trivial, rfl⟩, ?_⟩
      exact ⟨rfl, htRes⟩
  exact {
    bottomUpFailsSameState := hBU
    topDownFailsSameState := hTD
    gatedPreservesViabilityKernel := hKer
    gatedPreservesOpenFuture := hOpen
  }

/-! ## 2. Dynamic Attentional Fatigue `B(t)` & Restorative Pause `止 / 休` -/

/-- State tracking dynamic effective attention budget `B(t)` (`effBudget`) and active focus flag. -/
structure FatigueState where
  effBudget : Nat
  maxBudget : Nat
  resting : Bool

def budgetViable (st : FatigueState) : Prop :=
  1 ≤ st.effBudget

/-- Unrested continuous attentional load (`疲` without `休`): every active step drains effective
attention budget `effBudget` by `1`. -/
def unrestedLoadStep (st : FatigueState) (_ : Unit) : FatigueState :=
  { st with effBudget := st.effBudget - 1, resting := false }

def unrestedLoadProc : Process FatigueState Unit :=
  Viability.disturbed unrestedLoadStep (fun _ => True)

theorem unrestedLoad_iter_budget (B Bmax : Nat) (restFlag : Bool) :
    ∀ k : Nat,
      (Viability.history unrestedLoadStep ⟨B, Bmax, restFlag⟩ (fun _ => ()) k).effBudget = B - k
  | 0 => (Nat.sub_zero B).symm
  | k + 1 => by
    have ih := unrestedLoad_iter_budget B Bmax restFlag k
    have hStep :
        (Viability.history unrestedLoadStep ⟨B, Bmax, restFlag⟩ (fun _ => ()) (k + 1)).effBudget =
        (Viability.history unrestedLoadStep ⟨B, Bmax, restFlag⟩ (fun _ => ()) k).effBudget - 1 := rfl
    rw [hStep, ih, Nat.sub_succ]
    rfl

/-- **Theorem 2.1 (`unrested_continuous_load_collapses_effective_budget`):**
Continuous attentional load without restorative pause (`unrestedLoadProc`) monotonically drains
effective attention budget `B(t)` to `0` in `B` steps, exiting `Viability.Kernel`. -/
theorem unrested_continuous_load_collapses_effective_budget (B Bmax : Nat) :
    (Viability.history unrestedLoadStep ⟨B, Bmax, false⟩ (fun _ => ()) B).effBudget = 0 ∧
    ¬ Viability.Kernel unrestedLoadProc budgetViable ⟨B, Bmax, false⟩ := by
  have hZero :
      (Viability.history unrestedLoadStep ⟨B, Bmax, false⟩ (fun _ => ()) B).effBudget = 0 :=
    (unrestedLoad_iter_budget B Bmax false B).trans (Nat.sub_self B)
  have hNotKer : ¬ Viability.Kernel unrestedLoadProc budgetViable ⟨B, Bmax, false⟩ := by
    intro hKer
    have hReach := Viability.history_reach (f := unrestedLoadStep) (adm := fun _ => True)
      (s := ⟨B, Bmax, false⟩) (d := fun _ => ()) (fun _ => trivial) B
    have hPos := hKer _ hReach
    change 1 ≤ _ at hPos
    rw [hZero] at hPos
    exact Nat.not_succ_le_zero 0 hPos
  exact ⟨hZero, hNotKer⟩

/-- Restorative-pause attention controller (`止 / 休`):
- when `effBudget ≤ 1`, enters restorative pause (`resting := true`, replenishing `effBudget := 2`);
- when `2 ≤ effBudget`, supports productive work (`resting := false`, `effBudget := st.effBudget - 1 ≥ 1`). -/
def periodicRestStep (st : FatigueState) (_ : Unit) : FatigueState :=
  match Nat.ble st.effBudget 1 with
  | true => { effBudget := 2, maxBudget := st.maxBudget, resting := true }
  | false => { effBudget := st.effBudget - 1, maxBudget := st.maxBudget, resting := false }

def periodicRestProc : Process FatigueState Unit :=
  Viability.disturbed periodicRestStep (fun _ => True)

def fatigueTargets (g : FatigueState → Prop) : Prop :=
  g = (fun st => st.resting = false ∧ 1 ≤ st.effBudget) ∨
  g = (fun st => st.resting = true ∧ 1 ≤ st.effBudget)

structure PeriodicRestOutcome (B Bmax : Nat) : Prop where
  unrestedCollapsesSameBudget :
    ¬ Viability.Kernel unrestedLoadProc budgetViable ⟨B, Bmax, false⟩
  periodicRestPreservesKernel :
    Viability.Kernel periodicRestProc budgetViable ⟨B, Bmax, false⟩
  periodicRestPreservesOpenFuture :
    OpenFuture periodicRestProc fatigueTargets ⟨B, Bmax, false⟩

/-- **Theorem 2.2 (`periodic_restorative_pause_preserves_attention_kernel`):**
Whenever initial effective budget `1 ≤ B`, coupling attentional load with threshold restorative
pause (`止 / 休`, `periodicRestProc`) preserves `1 ≤ effBudget` eternally (`Viability.Kernel`) AND
preserves `OpenFuture` of both active work (`resting = false`) and restorative pause (`resting = true`),
contrasting with deterministic depletion under `unrestedLoadProc`. -/
theorem periodic_restorative_pause_preserves_attention_kernel (B Bmax : Nat) (hB : 1 ≤ B) :
    PeriodicRestOutcome B Bmax := by
  have hUnrested := (unrested_continuous_load_collapses_effective_budget B Bmax).2
  have hCert : Viability.Certificate periodicRestProc budgetViable budgetViable := by
    refine ⟨fun _ h => h, fun st _ t hStep hPos => ?_⟩
    have ht : t = periodicRestStep st () := hStep.2
    rw [ht]
    unfold periodicRestStep
    cases hBle : Nat.ble st.effBudget 1 with
    | true => exact Nat.le_succ 1
    | false =>
      have hGt : 1 < st.effBudget := (CoreHelpers.natBle_false_iff st.effBudget 1).mp hBle
      cases hEb : st.effBudget with
      | zero =>
        exfalso
        rw [hEb] at hGt
        exact Nat.not_lt_zero 1 hGt
      | succ m =>
        rw [hEb] at hGt
        exact Nat.lt_succ_iff.mp hGt
  have hKer : Viability.Kernel periodicRestProc budgetViable ⟨B, Bmax, false⟩ :=
    hCert.kernel hB
  have hOpen : OpenFuture periodicRestProc fatigueTargets ⟨B, Bmax, false⟩ := by
    intro t hReach g hg
    have htPos : 1 ≤ t.effBudget := hCert.closed.reach hReach hB
    cases hg with
    | inl hWork =>
      subst hWork
      cases hBle : Nat.ble t.effBudget 1 with
      | false =>
        have hEq : (periodicRestStep t ()).resting = false := by
          unfold periodicRestStep
          rw [hBle]
        have hPos1 : 1 ≤ (periodicRestStep t ()).effBudget :=
          hCert.closed t () _ ⟨trivial, rfl⟩ htPos
        exact ⟨periodicRestStep t (), Reach.of_step (a := ()) ⟨trivial, rfl⟩, hEq, hPos1⟩
      | true =>
        let tRest := periodicRestStep t ()
        have hRestEq : tRest = ⟨2, t.maxBudget, true⟩ := by
          change periodicRestStep t () = _
          unfold periodicRestStep
          rw [hBle]
        let tWork := periodicRestStep tRest ()
        have hWorkEq : tWork.resting = false ∧ 1 ≤ tWork.effBudget := by
          change (periodicRestStep tRest ()).resting = false ∧ 1 ≤ (periodicRestStep tRest ()).effBudget
          rw [hRestEq]
          exact ⟨rfl, Nat.le_refl 1⟩
        have hR1 : Reach periodicRestProc t tRest := Reach.of_step (a := ()) ⟨trivial, rfl⟩
        have hR2 : Reach periodicRestProc tRest tWork := Reach.of_step (a := ()) ⟨trivial, rfl⟩
        exact ⟨tWork, hR1.trans hR2, hWorkEq⟩
    | inr hPause =>
      subst hPause
      cases hBle : Nat.ble t.effBudget 1 with
      | true =>
        have hEq : (periodicRestStep t ()).resting = true := by
          unfold periodicRestStep
          rw [hBle]
        exact ⟨periodicRestStep t (), Reach.of_step (a := ()) ⟨trivial, rfl⟩, hEq,
          hCert.closed t () _ ⟨trivial, rfl⟩ htPos⟩
      | false =>
        have hDrop : ∀ k (s : FatigueState), 1 ≤ s.effBudget →
            ∃ u, Reach periodicRestProc s u ∧
              (u.effBudget ≤ s.effBudget - k ∨ (u.resting = true ∧ 1 ≤ u.effBudget)) := by
          intro k
          induction k with
          | zero =>
            intro s _
            exact ⟨s, Reach.refl _ _, Or.inl (Nat.le_of_eq (Nat.sub_zero s.effBudget).symm)⟩
          | succ j ih =>
            intro s hs
            obtain ⟨u, hRu, hu⟩ := ih s hs
            cases hu with
            | inr hPaused => exact ⟨u, hRu, Or.inr hPaused⟩
            | inl hBound =>
              cases hUble : Nat.ble u.effBudget 1 with
              | true =>
                let u' := periodicRestStep u ()
                have hU' : u'.resting = true ∧ 1 ≤ u'.effBudget := by
                  change (periodicRestStep u ()).resting = true ∧ 1 ≤ (periodicRestStep u ()).effBudget
                  unfold periodicRestStep
                  rw [hUble]
                  exact ⟨rfl, Nat.le_succ 1⟩
                exact ⟨u', hRu.trans (Reach.of_step (a := ()) ⟨trivial, rfl⟩), Or.inr hU'⟩
              | false =>
                let u' := periodicRestStep u ()
                have hU'B : u'.effBudget = u.effBudget - 1 := by
                  change (periodicRestStep u ()).effBudget = u.effBudget - 1
                  unfold periodicRestStep
                  rw [hUble]
                have hSubLe : u'.effBudget ≤ s.effBudget - (j + 1) := by
                  rw [hU'B, Nat.sub_succ]
                  exact Nat.sub_le_sub_right hBound 1
                exact ⟨u', hRu.trans (Reach.of_step (a := ()) ⟨trivial, rfl⟩), Or.inl hSubLe⟩
        obtain ⟨u, hRu, hu⟩ := hDrop t.effBudget t htPos
        cases hu with
        | inr hPaused => exact ⟨u, hRu, hPaused⟩
        | inl hLeZero =>
          rw [Nat.sub_self] at hLeZero
          have huPos : 1 ≤ u.effBudget := hCert.closed.reach hRu htPos
          exfalso
          exact Nat.not_succ_le_zero 0 (Nat.le_trans huPos hLeZero)
  exact {
    unrestedCollapsesSameBudget := hUnrested
    periodicRestPreservesKernel := hKer
    periodicRestPreservesOpenFuture := hOpen
  }

/-! ## 3. Bounded-Cost Meta-Attention `观` -/

/-- State tracking meta-attention `观` cost and capture lock-in:
- `reserve`: metabolic/computational budget;
- `locked`: whether the system is trapped in an unmonitored salience lock;
- `phase`: cadence phase (`false` = work tick, `true` = meta-attention `观` tick). -/
structure MetaAttnState where
  reserve : Nat
  locked : Bool
  phase : Bool

def metaViable (st : MetaAttnState) : Prop :=
  1 ≤ st.reserve

/-- Continuous every-step meta-attention (`躁观`): runs meta-monitoring on every tick without
leaving productive work ticks, paying net `-1` overhead per step and draining reserve to `0`. -/
def continuousMetaStep (st : MetaAttnState) (_ : Unit) : MetaAttnState :=
  { reserve := st.reserve - 1, locked := false, phase := true }

def continuousMetaProc : Process MetaAttnState Unit :=
  Viability.disturbed continuousMetaStep (fun _ => True)

theorem continuousMeta_iter_reserve (r : Nat) (lk ph : Bool) :
    ∀ k : Nat,
      (Viability.history continuousMetaStep ⟨r, lk, ph⟩ (fun _ => ()) k).reserve = r - k
  | 0 => (Nat.sub_zero r).symm
  | k + 1 => by
    have ih := continuousMeta_iter_reserve r lk ph k
    have hStep :
        (Viability.history continuousMetaStep ⟨r, lk, ph⟩ (fun _ => ()) (k + 1)).reserve =
        (Viability.history continuousMetaStep ⟨r, lk, ph⟩ (fun _ => ()) k).reserve - 1 := rfl
    rw [hStep, ih, Nat.sub_succ]
    rfl

/-- **Theorem 3.1 (`continuous_meta_monitoring_self_starves_wall`):**
Continuous every-step meta-attention (`continuousMetaProc`) pays unamortized monitoring overhead at
every tick, deterministically draining `reserve` to `0` in `r` steps (`¬ Viability.Kernel`). -/
theorem continuous_meta_monitoring_self_starves_wall (r : Nat) :
    (Viability.history continuousMetaStep ⟨r, true, true⟩ (fun _ => ()) r).reserve = 0 ∧
    ¬ Viability.Kernel continuousMetaProc metaViable ⟨r, true, true⟩ := by
  have hZero :
      (Viability.history continuousMetaStep ⟨r, true, true⟩ (fun _ => ()) r).reserve = 0 :=
    (continuousMeta_iter_reserve r true true r).trans (Nat.sub_self r)
  have hNotKer : ¬ Viability.Kernel continuousMetaProc metaViable ⟨r, true, true⟩ := by
    intro hKer
    have hReach := Viability.history_reach (f := continuousMetaStep) (adm := fun _ => True)
      (s := ⟨r, true, true⟩) (d := fun _ => ()) (fun _ => trivial) r
    have hPos := hKer _ hReach
    change 1 ≤ _ at hPos
    rw [hZero] at hPos
    exact Nat.not_succ_le_zero 0 hPos
  exact ⟨hZero, hNotKer⟩

/-- Cadenced meta-attention (`节律观`): alternates a productive work tick (`phase = false`, yielding
`+1` reserve) with a meta-check tick (`phase = true`, breaking lock `locked := false` at cost `1`). -/
def cadencedMetaStep (st : MetaAttnState) (_ : Unit) : MetaAttnState :=
  match st.phase with
  | false =>
    { reserve := st.reserve + 1, locked := st.locked, phase := true }
  | true =>
    { reserve := st.reserve - 1, locked := false, phase := false }

def cadencedMetaProc : Process MetaAttnState Unit :=
  Viability.disturbed cadencedMetaStep (fun _ => True)

def cadencedMetaTargets (g : MetaAttnState → Prop) : Prop :=
  g = (fun st => st.locked = false ∧ 1 ≤ st.reserve)

structure CadencedMetaOutcome (r : Nat) : Prop where
  continuousSelfStarvesSameBudget :
    ¬ Viability.Kernel continuousMetaProc metaViable ⟨r, true, true⟩
  cadencedBreaksLockInTwoSteps :
    (cadencedMetaStep (cadencedMetaStep ⟨r, true, false⟩ ()) ()).locked = false ∧
    1 ≤ (cadencedMetaStep (cadencedMetaStep ⟨r, true, false⟩ ()) ()).reserve
  cadencedPreservesKernel :
    Viability.Kernel cadencedMetaProc metaViable ⟨r, true, false⟩
  cadencedPreservesOpenFuture :
    OpenFuture cadencedMetaProc cadencedMetaTargets ⟨r, true, false⟩

/-- **Theorem 3.2 (`cadenced_meta_attention_breaks_lock_within_budget`):**
For any positive initial reserve `1 ≤ r`, cadenced meta-attention (`cadencedMetaProc`, starting at
work phase `phase = false`) breaks capture lock (`locked := false`) within 2 ticks at zero net
budget loss, preserving BOTH `Viability.Kernel` and `OpenFuture` of unlocked viable states, whereas
continuous meta-monitoring self-starves on the same reserve. -/
theorem cadenced_meta_attention_breaks_lock_within_budget (r : Nat) (hr : 1 ≤ r) :
    CadencedMetaOutcome r := by
  have hCont := (continuous_meta_monitoring_self_starves_wall r).2
  let inv : MetaAttnState → Prop := fun st =>
    match st.phase with
    | false => 1 ≤ st.reserve
    | true => 2 ≤ st.reserve
  have hCert : Viability.Certificate cadencedMetaProc metaViable inv := by
    refine ⟨fun st h => ?_, fun st _ t hStep hInv => ?_⟩
    · dsimp only [inv] at h
      cases hp : st.phase with
      | false =>
        rw [hp] at h
        exact h
      | true =>
        rw [hp] at h
        exact Nat.le_trans (Nat.le_succ 1) h
    · have ht : t = cadencedMetaStep st () := hStep.2
      rw [ht]
      unfold cadencedMetaStep
      dsimp only [inv] at hInv ⊢
      cases hp : st.phase with
      | false =>
        rw [hp] at hInv
        exact Nat.add_le_add_right hInv 1
      | true =>
        rw [hp] at hInv
        exact Nat.sub_le_sub_right hInv 1
  have hKer : Viability.Kernel cadencedMetaProc metaViable ⟨r, true, false⟩ :=
    hCert.kernel hr
  have hTwo :
      (cadencedMetaStep (cadencedMetaStep ⟨r, true, false⟩ ()) ()).locked = false ∧
      1 ≤ (cadencedMetaStep (cadencedMetaStep ⟨r, true, false⟩ ()) ()).reserve := by
    have hEq1 : cadencedMetaStep ⟨r, true, false⟩ () = ⟨r + 1, true, true⟩ := rfl
    have hEq2 : cadencedMetaStep ⟨r + 1, true, true⟩ () = ⟨r, false, false⟩ := rfl
    rw [hEq1, hEq2]
    exact ⟨rfl, hr⟩
  have hOpen : OpenFuture cadencedMetaProc cadencedMetaTargets ⟨r, true, false⟩ := by
    intro t hReach g hg
    have htInv := hCert.closed.reach hReach hr
    dsimp only [inv] at htInv
    cases hg with
    | refl =>
      cases hp : t.phase with
      | true =>
        rw [hp] at htInv
        let t' := cadencedMetaStep t ()
        have ht'L : t'.locked = false := by
          change (cadencedMetaStep t ()).locked = false
          unfold cadencedMetaStep
          rw [hp]
        have ht'R : 1 ≤ t'.reserve := by
          change 1 ≤ (cadencedMetaStep t ()).reserve
          unfold cadencedMetaStep
          rw [hp]
          exact Nat.sub_le_sub_right htInv 1
        exact ⟨t', Reach.of_step (a := ()) ⟨trivial, rfl⟩, ht'L, ht'R⟩
      | false =>
        rw [hp] at htInv
        let t1 := cadencedMetaStep t ()
        let t2 := cadencedMetaStep t1 ()
        have ht1P : t1.phase = true := by
          change (cadencedMetaStep t ()).phase = true
          unfold cadencedMetaStep
          rw [hp]
        have ht1R : 2 ≤ t1.reserve := by
          change 2 ≤ (cadencedMetaStep t ()).reserve
          unfold cadencedMetaStep
          rw [hp]
          exact Nat.add_le_add_right htInv 1
        have ht2L : t2.locked = false := by
          change (cadencedMetaStep t1 ()).locked = false
          unfold cadencedMetaStep
          rw [ht1P]
        have ht2R : 1 ≤ t2.reserve := by
          change 1 ≤ (cadencedMetaStep t1 ()).reserve
          unfold cadencedMetaStep
          rw [ht1P]
          exact Nat.sub_le_sub_right ht1R 1
        have hR1 : Reach cadencedMetaProc t t1 := Reach.of_step (a := ()) ⟨trivial, rfl⟩
        have hR2 : Reach cadencedMetaProc t1 t2 := Reach.of_step (a := ()) ⟨trivial, rfl⟩
        exact ⟨t2, hR1.trans hR2, ht2L, ht2R⟩
  exact {
    continuousSelfStarvesSameBudget := hCont
    cadencedBreaksLockInTwoSteps := hTwo
    cadencedPreservesKernel := hKer
    cadencedPreservesOpenFuture := hOpen
  }

end LivingMindMap.EndogenousAttentionDynamics
