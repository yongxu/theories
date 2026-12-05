import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall
import Becoming.Irreversibility
import Becoming.Viability

/-!
# Truth (`真`) Against Closed Illusions, Path-Dependent Time, and Mortality (`TruthAndTimeCore`)

Zero-axiom (`[]`, `Init`-only) L1 formalization covering:
- `Gap 3` (`真` anti-illusion separation: internal `Xie ∧ He ∧ Hao ∧ Mei` with `portOpen = false`
  fails external truth & finite refutability, degrading `美→幻`, `和→粉饰`, `善→盲善`);
- `Gap 4` (irreversible time & path-dependent cadence quotient separation via
  `Becoming.Kernel.Modal.merged_reads_alike` and `Becoming.Irreversibility.deadEnd_no_return` /
  `same_change_different_return`).
-/

namespace HarmonyAesthetics

open Becoming Generative
open Becoming.Kernel.Modal
open Becoming.Irreversibility

/-! ## §1. `真` Anti-Illusion Firewall (`Gap 3`) -/

/-- Two-world system distinguishing a grounded real world (`wReal`) from a sealed internal
illusion (`wIllusion`). Both emit identical internal harmony/pleasure/beauty readouts, yet
`wIllusion` has `portOpen = false` and secretly drains an unread external reserve to `0`. -/
structure IllusionWorld where
  internalScore : Nat
  diversity : Nat
  portOpen : Bool
  externalReserve : Nat
  deriving DecidableEq

def wReal : IllusionWorld := ⟨10, 2, true, 5⟩
def wIllusion : IllusionWorld := ⟨10, 2, false, 0⟩

def InternalObs (w : IllusionWorld) : Nat × Nat :=
  (w.internalScore, w.diversity)

def InternalHarmonyFour (w : IllusionWorld) : Prop :=
  1 ≤ w.internalScore ∧ 2 ≤ w.diversity

def ZhenGrounded (w : IllusionWorld) : Prop :=
  w.portOpen = true ∧ 1 ≤ w.externalReserve

/-- **Second Hard Cut (`closed_illusion_meets_internal_four_yet_fails_truth`):**
`wReal` and `wIllusion` agree identically on all internal readouts (`InternalObs`) and both
satisfy `InternalHarmonyFour`; yet `wIllusion` locks `portOpen = false` with exhausted external
reserve (`¬ ZhenGrounded wIllusion`), and every internal-only classifier fails to separate them
(`agree_refutes_closed_cert`). -/
theorem closed_illusion_meets_internal_four_yet_fails_truth :
    InternalObs wReal = InternalObs wIllusion ∧
    InternalHarmonyFour wReal ∧
    InternalHarmonyFour wIllusion ∧
    ZhenGrounded wReal ∧
    ¬ ZhenGrounded wIllusion ∧
    (∀ cert : IllusionWorld → Prop,
      Kernel.Modal.Closed (fun a b => InternalObs a = InternalObs b) cert →
      ¬ ((∀ w, ZhenGrounded w → cert w) ∧ (∀ w, cert w → ZhenGrounded w))) := by
  have h1_10 : 1 ≤ 10 :=
    Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step
      (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 1)))))))))
  have h2_2 : 2 ≤ 2 := Nat.le_refl 2
  have h1_5 : 1 ≤ 5 := Nat.le.step (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl 1))))
  refine ⟨rfl, ⟨h1_10, h2_2⟩, ⟨h1_10, h2_2⟩, ⟨rfl, h1_5⟩,
    fun h => Bool.noConfusion h.1, ?_⟩
  intro cert hClosed hBoth
  have h1 : cert wReal := hBoth.1 wReal ⟨rfl, h1_5⟩
  have h2 : cert wIllusion := hClosed wReal h1 wIllusion rfl
  have hZ : ZhenGrounded wIllusion := hBoth.2 wIllusion h2
  exact Bool.noConfusion hZ.1

/-- **Firewall 1 Integration (`zhen_requires_open_port_and_finite_refutability`):**
Instantiates `Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad`: any sound finite-prefix
monitor over `T` steps must let a bad tail trace pass if it matches a good trace on `prefixOf T`;
hence `真` demands open residual pass-through (`portOpen = true`) plus ongoing refutability rather
than finite certification. -/
theorem zhen_requires_open_port_and_finite_refutability
    {Tr Q : Type} (prefixOf : Nat → Tr → Q) (T : Nat)
    {TailProp : Tr → Prop} {tGood tBad : Tr}
    (hAgree : prefixOf T tGood = prefixOf T tBad) (hGood : TailProp tGood)
    (refutes : Q → Bool) (hSound : ∀ t, TailProp t → refutes (prefixOf T t) = false) :
    refutes (prefixOf T tBad) = false :=
  FinitePrefixFirewall.sound_prefix_monitor_passes_bad prefixOf T hAgree hGood refutes hSound

/-! ## §2. Irreversible Time, Path Dependence & Mortality Weight (`Gap 4`) -/

/-- Two musical courses ending on the exact same final chord `.tonic`:
- `flatStart`: begins and stays statically on `.tonic`;
- `resolvedCadence`: moves through tension/dissonance before resolving back to `.tonic`. -/
inductive ChordState where
  | tonic
  | tension
  deriving DecidableEq

structure MusicalTrajectory where
  steps : List ChordState
  finalState : ChordState
  deriving DecidableEq

def flatStart : MusicalTrajectory := ⟨[.tonic], .tonic⟩
def resolvedCadence : MusicalTrajectory := ⟨[.tonic, .tension, .tonic], .tonic⟩

/-- **Memoryless Quotient Blindness (`memoryless_quotient_confuses_resolved_cadence_and_flat_start`):**
Directly calls `Becoming.Kernel.Modal.merged_reads_alike`: any evaluator reading only
`finalState` MUST assign the identical aesthetic score to `flatStart` and `resolvedCadence`. -/
theorem memoryless_quotient_confuses_resolved_cadence_and_flat_start
    {V : Type} (scorer : ChordState → V) :
    scorer flatStart.finalState = scorer resolvedCadence.finalState :=
  Kernel.Modal.merged_reads_alike (reads := fun (w v : V) => w = v) (same := Eq)
    (fun _ _ _ ha hb => ha.symm.trans hb) (judge := scorer) rfl rfl rfl

/-- **Path-Dependent Trajectory Quotient (`history_sensitive_observer_separates_cadence`):**
A history-aware observer tracking trajectory length/dissonance visits separates
`resolvedCadence` from `flatStart` (`1 ≠ 3`). -/
theorem history_sensitive_observer_separates_cadence :
    let depth : MusicalTrajectory → Nat := fun tr => tr.steps.length
    flatStart.finalState = resolvedCadence.finalState ∧
    depth flatStart ≠ depth resolvedCadence := by
  dsimp [flatStart, resolvedCadence]
  exact ⟨rfl, fun h => Nat.noConfusion (Nat.succ.inj h)⟩

/-- **Irreversible Mortality Weight vs. Free Reversible Replay (`irreversible_finite_window_vs_free_replay`):**
Instantiates `Becoming.Irreversibility.same_change_different_return`: the exact same single-step
change (`false → true`) permits zero-cost return under `flip` (`Reach flip true false`), yet is
strictly one-way under `DeadEnd.law` (`¬ Reach DeadEnd.law true false`), separating reversible
infinite replay from irreversible finite-window existence (物哀 / tragedy). -/
theorem irreversible_finite_window_vs_free_replay :
    Trace DeadEnd.law false [()] true ∧
    Trace Irreversibility.flip false [()] true ∧
    ¬ Reach DeadEnd.law true false ∧
    Reach Irreversibility.flip true false :=
  Irreversibility.same_change_different_return

end HarmonyAesthetics
