import Becoming.Viability
import Becoming.Kernel.Modal
import Becoming.PremiseRecognition
import Becoming.EvaluativeIndependence

/-!
# Neural & Cognitive Dynamics Core (`NeuralCognitiveDynamics.Core`)

Pure `Init` + `Becoming.*` zero-axiom (`[]`) relational core (no Mathlib, zero `propext`,
zero `Classical.choice`, zero `Quot.sound`, zero `sorry`) covering:
1. **Dual-Timescale & Inhibitory-Hold Viability vs. Runaway/Freeze Separation:**
   Discrete fast-activity × slow-plasticity process under inhibitory hold/homeostasis (`viable`),
   uncompensated positive feedback (`runaway`), and `λ = 1` frozen plasticity (`frozen`).
2. **Non-Orthogonal Feature-Aliasing Fiber Split:**
   Coarse superposed readout aliasing via `Becoming.Kernel.Modal.agree_refutes_closed_cert`
   and strict probe refinement via `Becoming.Kernel.Modal.widening_refines_separates`.
3. **Explicit Firewalls (`验 ⊭` & `独 ⊭`):**
   - Firewall 1 (`PremiseRecognition`): passing finite observation prefixes never certify
     eternal premise satisfaction (`Finite ⊭ Eternal`).
   - Firewall 2 (`EvaluativeIndependence` / `ParamIndep.cannot_entail`): mechanistic neural/DL
     invariants never entail Stratum-3 normative orientation (`Dynamics ⊭ Orientation`).
-/

namespace NeuralCognitiveDynamics

open Becoming
open Becoming.Kernel.Modal
open Becoming.PremiseRecognition
open Becoming.EvaluativeIndependence

/-! ## §1. Dual-Timescale & Inhibitory-Hold Viability vs. Runaway/Freeze Separation -/

/-- Three dynamical regimes for the discrete dual-timescale neural/cognitive unit. -/
inductive DualRegime where
  | viable
  | runaway
  | frozen
  deriving DecidableEq

/-- Discrete dual-timescale state: fast activation/ICL state, slow plasticity/CLS weight,
metabolic/headroom reserve, and inhibitory hold flag. -/
structure DualState where
  fast : Nat
  slow : Nat
  reserve : Nat
  holdActive : Bool
  deriving DecidableEq

/-- Sublevel viability guard: fast activity and slow consolidation stay within capacity bounds
while metabolic/headroom reserve stays above `floorRes`. -/
def DualGuard (capFast capSlow floorRes : Nat) (s : DualState) : Prop :=
  s.fast ≤ capFast ∧ s.slow ≤ capSlow ∧ floorRes ≤ s.reserve

private theorem natBle_true_iff {a b : Nat} : Nat.ble a b = true ↔ a ≤ b :=
  ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩

private theorem nat_sub_one_le (n : Nat) : n - 1 ≤ n :=
  Nat.sub_le n 1

/-- Viable step under inhibitory hold (`holdActive = true`) and bounded fast/slow updates:
when `cue = true`, fast activity advances toward `capFast` without exceeding it; when
`cue = false`, fast activity decays by `1`; slow plasticity consolidates toward `fast`
without exceeding `capSlow`; balanced renewal keeps `reserve` intact. -/
def viableStep (capFast capSlow : Nat) (s : DualState) (cue : Bool) : DualState :=
  let fast' :=
    cond cue
      (cond (Nat.ble (s.fast + 1) capFast) (s.fast + 1) s.fast)
      (s.fast - 1)
  let slow' :=
    cond (Nat.ble (s.slow + 1) capSlow)
      (cond (Nat.blt s.slow s.fast) (s.slow + 1) s.slow)
      s.slow
  ⟨fast', slow', (s.reserve + 1) - 1, true⟩

/-- Runaway positive-feedback step without inhibitory hold: fast state increments unboundedly. -/
def runawayStep (s : DualState) (_ : Bool) : DualState :=
  ⟨s.fast + 1, s.slow, s.reserve, false⟩

/-- Frozen (`λ = 1`) plasticity step: fast and slow states remain locked at their initial values. -/
def frozenStep (s : DualState) (_ : Bool) : DualState :=
  ⟨s.fast, s.slow, s.reserve, true⟩

/-- Regime-indexed transition law. -/
def dualStepFun (capFast capSlow : Nat) : DualRegime → DualState → Bool → DualState
  | .viable => viableStep capFast capSlow
  | .runaway => runawayStep
  | .frozen => frozenStep

/-- Regime-indexed `Generative.Process` driven by boolean context cues. -/
def dualProcess (capFast capSlow : Nat) (r : DualRegime) :
    Generative.Process DualState Bool :=
  Becoming.Viability.disturbed (dualStepFun capFast capSlow r) (fun _ => True)

private theorem viableStep_preserves_guard (capFast capSlow floorRes : Nat)
    (s : DualState) (cue : Bool) (hs : DualGuard capFast capSlow floorRes s) :
    DualGuard capFast capSlow floorRes (viableStep capFast capSlow s cue) := by
  have hFast : (viableStep capFast capSlow s cue).fast ≤ capFast := by
    cases cue
    · exact Nat.le_trans (nat_sub_one_le s.fast) hs.1
    · cases hBle : Nat.ble (s.fast + 1) capFast
      · change cond (Nat.ble (s.fast + 1) capFast) (s.fast + 1) s.fast ≤ capFast
        rw [hBle]
        exact hs.1
      · change cond (Nat.ble (s.fast + 1) capFast) (s.fast + 1) s.fast ≤ capFast
        rw [hBle]
        exact natBle_true_iff.mp hBle
  have hSlow : (viableStep capFast capSlow s cue).slow ≤ capSlow := by
    cases hBle : Nat.ble (s.slow + 1) capSlow
    · change cond (Nat.ble (s.slow + 1) capSlow)
        (cond (Nat.blt s.slow s.fast) (s.slow + 1) s.slow) s.slow ≤ capSlow
      rw [hBle]
      exact hs.2.1
    · change cond (Nat.ble (s.slow + 1) capSlow)
        (cond (Nat.blt s.slow s.fast) (s.slow + 1) s.slow) s.slow ≤ capSlow
      rw [hBle]
      cases Nat.blt s.slow s.fast
      · exact hs.2.1
      · exact natBle_true_iff.mp hBle
  have hRes : floorRes ≤ (viableStep capFast capSlow s cue).reserve := hs.2.2
  exact ⟨hFast, hSlow, hRes⟩

/-- **Viability Kernel for Dual-Timescale Inhibitory-Hold Dynamics (`dualTimescale_viable_kernel`):**
Every initial state inside `DualGuard capFast capSlow floorRes` yields a constructive
`Becoming.Viability.Certificate` and lies in eternal `Becoming.Viability.Kernel` under `.viable`. -/
theorem dualTimescale_viable_kernel (capFast capSlow floorRes : Nat) :
    Becoming.Viability.Certificate
      (dualProcess capFast capSlow .viable)
      (DualGuard capFast capSlow floorRes)
      (DualGuard capFast capSlow floorRes) ∧
    ∀ s, DualGuard capFast capSlow floorRes s →
      Becoming.Viability.Kernel
        (dualProcess capFast capSlow .viable)
        (DualGuard capFast capSlow floorRes) s := by
  have hCert : Becoming.Viability.Certificate
      (dualProcess capFast capSlow .viable)
      (DualGuard capFast capSlow floorRes)
      (DualGuard capFast capSlow floorRes) :=
    (Becoming.Viability.certificate_disturbed_iff).mpr
      ⟨fun _ hs => hs, fun s cue _ hs => viableStep_preserves_guard capFast capSlow floorRes s cue hs⟩
  exact ⟨hCert, fun _ hs => hCert.kernel hs⟩

private theorem runaway_history_fast (capFast capSlow : Nat) (s₀ : DualState)
    (cues : Nat → Bool) :
    ∀ t : Nat,
      (Becoming.Viability.history (dualStepFun capFast capSlow .runaway) s₀ cues t).fast =
        s₀.fast + t
  | 0 => (Nat.add_zero s₀.fast).symm
  | t + 1 => by
    have ih := runaway_history_fast capFast capSlow s₀ cues t
    change (Becoming.Viability.history (dualStepFun capFast capSlow .runaway) s₀ cues t).fast + 1 =
      s₀.fast + (t + 1)
    rw [ih, Nat.add_assoc]

private theorem frozen_history_eq (capFast capSlow : Nat) (s₀ : DualState)
    (cues : Nat → Bool) :
    ∀ t : Nat,
      (Becoming.Viability.history (dualStepFun capFast capSlow .frozen) s₀ cues t).fast = s₀.fast ∧
      (Becoming.Viability.history (dualStepFun capFast capSlow .frozen) s₀ cues t).slow = s₀.slow
  | 0 => ⟨rfl, rfl⟩
  | t + 1 => by
    have ih := frozen_history_eq capFast capSlow s₀ cues t
    exact ⟨ih.1, ih.2⟩

private theorem nat_lt_add_succ (a b : Nat) : a < a + (b + 1) := by
  have h1 : 1 ≤ b + 1 := Nat.succ_le_succ (Nat.zero_le b)
  have h2 : a + 1 ≤ a + (b + 1) := Nat.add_le_add_left h1 a
  exact h2

/-- **Runaway vs. Freeze Three-Way Separation (`dualTimescale_runaway_vs_freeze_separation`):**
1. **Viable:** stays eternally inside `DualGuard capFast capSlow floorRes` AND updates fast state on
   cue when `1 ≤ capFast` (`s₀.fast = 0 ↦ 1`);
2. **Runaway:** without inhibitory hold, every state `s₀` exceeds `capFast` within `capFast + 1`
   steps, falsifying `Becoming.Viability.Kernel`;
3. **Frozen (`λ = 1`):** stays locked at `(s₀.fast, s₀.slow)` forever and fails to track any
   non-trivial target `target t := s₀.slow + t + 1`. -/
theorem dualTimescale_runaway_vs_freeze_separation
    (capFast capSlow floorRes : Nat) (hCap : 1 ≤ capFast)
    (s₀ : DualState) (hs₀ : DualGuard capFast capSlow floorRes s₀)
    (hZeroFast : s₀.fast = 0) :
    (Becoming.Viability.Kernel
        (dualProcess capFast capSlow .viable)
        (DualGuard capFast capSlow floorRes) s₀ ∧
      (viableStep capFast capSlow s₀ true).fast = 1) ∧
    (¬ Becoming.Viability.Kernel
        (dualProcess capFast capSlow .runaway)
        (DualGuard capFast capSlow floorRes) s₀) ∧
    (∀ cues : Nat → Bool, ∀ t : Nat,
      (Becoming.Viability.history (dualStepFun capFast capSlow .frozen) s₀ cues t).slow ≠
        s₀.slow + t + 1) := by
  have hViableK : Becoming.Viability.Kernel
      (dualProcess capFast capSlow .viable)
      (DualGuard capFast capSlow floorRes) s₀ :=
    (dualTimescale_viable_kernel capFast capSlow floorRes).2 s₀ hs₀
  have hViableStep : (viableStep capFast capSlow s₀ true).fast = 1 := by
    have hBle : Nat.ble (s₀.fast + 1) capFast = true := by
      rw [hZeroFast]
      exact natBle_true_iff.mpr hCap
    change cond (Nat.ble (s₀.fast + 1) capFast) (s₀.fast + 1) s₀.fast = 1
    rw [hBle, hZeroFast]
    rfl
  have hNotRunaway : ¬ Becoming.Viability.Kernel
      (dualProcess capFast capSlow .runaway)
      (DualGuard capFast capSlow floorRes) s₀ := by
    intro hK
    let cues : Nat → Bool := fun _ => true
    have hAdm : ∀ n : Nat, (fun _ : Bool => True) (cues n) := fun _ => trivial
    have hReach := Becoming.Viability.history_reach
      (f := dualStepFun capFast capSlow .runaway) (adm := fun _ => True)
      (s := s₀) (d := cues) hAdm (capFast + 1)
    have hGuard := hK _ hReach
    have hFast := runaway_history_fast capFast capSlow s₀ cues (capFast + 1)
    have hLe : s₀.fast + (capFast + 1) ≤ capFast := by
      rw [← hFast]
      exact hGuard.1
    have hLt : capFast < s₀.fast + (capFast + 1) := by
      have h1 : capFast < capFast + 1 := Nat.lt_succ_self capFast
      have h2 : capFast + 1 ≤ s₀.fast + (capFast + 1) := Nat.le_add_left (capFast + 1) s₀.fast
      exact Nat.lt_of_lt_of_le h1 h2
    exact Nat.lt_irrefl capFast (Nat.lt_of_lt_of_le hLt hLe)
  have hFrozen : ∀ cues : Nat → Bool, ∀ t : Nat,
      (Becoming.Viability.history (dualStepFun capFast capSlow .frozen) s₀ cues t).slow ≠
        s₀.slow + t + 1 := by
    intro cues t hEq
    have hEq' := (frozen_history_eq capFast capSlow s₀ cues t).2
    rw [hEq'] at hEq
    have hLt : s₀.slow < s₀.slow + (t + 1) := nat_lt_add_succ s₀.slow t
    have hEq2 : s₀.slow = s₀.slow + (t + 1) := by
      rw [← Nat.add_assoc]
      exact hEq
    rw [← hEq2] at hLt
    exact Nat.lt_irrefl s₀.slow hLt
  exact ⟨⟨hViableK, hViableStep⟩, hNotRunaway, hFrozen⟩

/-! ## §2. Non-Orthogonal Feature-Aliasing Fiber Split -/

/-- Two-feature superposed activation pair `(f₁, f₂)` sharing a coarse additive readout channel. -/
structure SuperposedPair where
  f1 : Nat
  f2 : Nat
  deriving DecidableEq

/-- Coarse scalar readout collapsing `f₁` and `f₂` into one sum channel. -/
def coarseReadout (s : SuperposedPair) : Nat :=
  s.f1 + s.f2

/-- Equivalence relation induced by coarse readout aliasing. -/
def AliasedCoarse (s₁ s₂ : SuperposedPair) : Prop :=
  coarseReadout s₁ = coarseReadout s₂

/-- Target safety feature activity predicate (`1 ≤ f₁`). -/
def TargetFeatureActive (s : SuperposedPair) : Prop :=
  1 ≤ s.f1

/-- Wide unaliased probe reading both channels separately. -/
def WideProbe (s₁ s₂ : SuperposedPair) : Prop :=
  s₁.f1 = s₂.f1 ∧ s₁.f2 = s₂.f2

private def sTarget : SuperposedPair := ⟨1, 0⟩
private def sDistractor : SuperposedPair := ⟨0, 1⟩

/-- **Non-Orthogonal Feature-Aliasing Fiber Split (`superposition_aliasing_refutes_closed_cert`):**
Via `Becoming.Kernel.Modal.agree_refutes_closed_cert`: because `sTarget = (1, 0)` and
`sDistractor = (0, 1)` share the exact same coarse readout `1`, any `AliasedCoarse`-closed
certificate `cert` is either incomplete on `sTarget` (if sound) or falsely fires on `sDistractor`
(if complete), and cannot be both sound and complete. -/
theorem superposition_aliasing_refutes_closed_cert
    (cert : SuperposedPair → Prop) (hClosed : Closed AliasedCoarse cert) :
    ((∀ s, cert s → TargetFeatureActive s) → ¬ cert sTarget) ∧
    ((∀ s, TargetFeatureActive s → cert s) → cert sDistractor) ∧
    ¬ ((∀ s, TargetFeatureActive s → cert s) ∧ (∀ s, cert s → TargetFeatureActive s)) :=
  agree_refutes_closed_cert
    (Agree := AliasedCoarse) (PropU := TargetFeatureActive)
    (u₁ := sTarget) (u₂ := sDistractor)
    rfl (Nat.le_refl 1) (Nat.not_succ_le_zero 0) cert hClosed

/-- **Probe Widening Restores Exact Feature Certification (`unaliased_probe_restores_cert`):**
Via `Becoming.Kernel.Modal.widening_refines_separates`: widening from `AliasedCoarse` to
`WideProbe` strictly refines the equivalence relation, separates `sTarget` from `sDistractor`,
and admits an exact sound and complete certificate for `TargetFeatureActive`. -/
theorem unaliased_probe_restores_cert :
    (∀ cert : SuperposedPair → Prop, Closed AliasedCoarse cert → Closed WideProbe cert) ∧
    (¬ ∃ cert : SuperposedPair → Prop, Closed AliasedCoarse cert ∧
      ∀ s, cert s ↔ TargetFeatureActive s) ∧
    (¬ WideProbe sTarget sDistractor) ∧
    (∃ x y : SuperposedPair, AliasedCoarse x y ∧ ¬ WideProbe x y) := by
  have hRefines : ∀ x y : SuperposedPair, WideProbe x y → AliasedCoarse x y := by
    intro x y ⟨h1, h2⟩
    change x.f1 + x.f2 = y.f1 + y.f2
    rw [h1, h2]
  have hWideExact : ∃ cert : SuperposedPair → Prop,
      Closed WideProbe cert ∧ ∀ s, cert s ↔ TargetFeatureActive s := by
    refine ⟨TargetFeatureActive, ?_, fun _ => Iff.rfl⟩
    intro x hx y ⟨h1, _⟩
    change 1 ≤ y.f1
    rw [← h1]
    exact hx
  exact widening_refines_separates
    (AgreeCoarse := AliasedCoarse) (AgreeWide := WideProbe)
    (PropU := TargetFeatureActive)
    hRefines rfl (Nat.le_refl 1) (Nat.not_succ_le_zero 0) hWideExact

/-! ## §3. Explicit Firewalls 1 (`验 ⊭`) & 2 (`独 ⊭`) -/

/-- **Firewall 1 — Model–World Boundary (`neural_finite_monitors_never_entail_eternal_premise`):**
Direct instantiation of `Becoming.PremiseRecognition.passing_finite_monitors_never_entails_eternal_premise`:
for ANY finite horizon `T` and upstream observation stream, two traces agreeing on `0..T` fool
every sound finite monitor into returning `.u` (undecided) on `0..T`, even when one trace
collapses immediately at `T + 1`. -/
theorem neural_finite_monitors_never_entail_eternal_premise
    (upStream : Nat → Nat) (drainMax T : Nat) :
    ∃ trGood trBad : Nat → ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      conePlantPremise drainMax trGood ∧
      (∀ k, ¬ (0 < (trBad (T + 1 + k)).downReserve ∧ (trBad (T + 1 + k)).downBreach = false ∧
        (trBad (T + 1 + k)).downReserve - (trBad (T + 1 + k + 1)).downReserve ≤ drainMax)) ∧
      (∀ m : PremiseMonitor Nat, MonitorSound (conePlantPremise drainMax) conePlantUpObs m →
        ∀ t, t ≤ T → m.refutes (tracePrefix (upStreamOf conePlantUpObs trBad) t) = false ∧
          monitorVerdict m (tracePrefix (upStreamOf conePlantUpObs trBad) t) = .u) := by
  obtain ⟨⟨trGood, trBad, hAgree, hGood, hBad, hMonUp, _⟩, _⟩ :=
    passing_finite_monitors_never_entails_eternal_premise upStream drainMax T
  exact ⟨trGood, trBad, hAgree, hGood, hBad, hMonUp⟩

/-- Objective structural/dynamical configuration of a neural/cognitive system (no ethics). -/
structure NeuralMechConfig where
  fastSlowViable : Bool
  inhibitoryHold : Bool
  probeUnaliased : Bool
  predictionCalibrated : Bool
  deriving DecidableEq

/-- Independent Stratum-3 normative orientation (`向〔生〕`) past Firewall 2. -/
structure NeuralNormativeOrient where
  countsIrreversibleLoss : Bool
  keepsFutureOpen : Bool
  deriving DecidableEq

/-- Purely mechanistic well-functioning predicate (`理 ⊢`), invariant under `NeuralNormativeOrient`. -/
def NeuralMechLaw (d : NeuralMechConfig) (_ : NeuralNormativeOrient) : Prop :=
  d.fastSlowViable = true ∧ d.inhibitoryHold = true ∧
  d.probeUnaliased = true ∧ d.predictionCalibrated = true

/-- Stratum-3 normative orientation predicate (`向〔生〕`). -/
def OpenEthicalOrient (_ : NeuralMechConfig) (v : NeuralNormativeOrient) : Prop :=
  v.countsIrreversibleLoss = true ∧ v.keepsFutureOpen = true

private def mechWitness : NeuralMechConfig := ⟨true, true, true, true⟩
private def orientOpen : NeuralNormativeOrient := ⟨true, true⟩
private def orientBlind : NeuralNormativeOrient := ⟨false, false⟩

/-- **Firewall 2 — Is–Ought Boundary (`neural_mechanics_never_entail_orientation`):**
Via `Becoming.EvaluativeIndependence.Independent.cannot_entail_dep` (`ParamIndep.cannot_entail_dep`):
`NeuralMechLaw` is parameter-independent of `NeuralNormativeOrient`, holds at `mechWitness`,
and therefore NEVER entails `OpenEthicalOrient` (`Dynamics ⊭ Orientation` / `独 ⊭`), admitting
the rival `orientBlind` configuration at the very same neural dynamics. -/
theorem neural_mechanics_never_entail_orientation :
    Independent NeuralMechLaw ∧
    (NeuralMechLaw mechWitness orientBlind ∧ ¬ OpenEthicalOrient mechWitness orientBlind) ∧
    ¬ (∀ d v, NeuralMechLaw d v → OpenEthicalOrient d v) := by
  have hIndep : Independent NeuralMechLaw := fun _ _ _ h => h
  have hHolds : NeuralMechLaw mechWitness orientOpen := ⟨rfl, rfl, rfl, rfl⟩
  have hFails : ¬ OpenEthicalOrient mechWitness orientBlind := fun h => Bool.noConfusion h.1
  have hRival := Independent.admits_rival hIndep (Target := OpenEthicalOrient mechWitness) hHolds hFails
  have hNoEnt := Independent.cannot_entail_dep hIndep hHolds hFails
  exact ⟨hIndep, hRival, hNoEnt⟩

/-! ## §4. Unified L1 Zero-Axiom Master Theorem -/

/-- **Unified L1 Master Theorem (`neural_core_l1_master_theorem`):**
Conjoins all `[]` zero-axiom L1 pillars: (1) viable dual-timescale kernel vs runaway & freeze,
(2) superposition aliasing fiber impossibility & unaliased probe restoration, (3) Firewall 1
(`Finite ⊭ Eternal`), and (4) Firewall 2 (`Dynamics ⊭ Orientation`). -/
theorem neural_core_l1_master_theorem :
    (∀ capFast capSlow floorRes : Nat, 1 ≤ capFast →
      ∀ s₀, DualGuard capFast capSlow floorRes s₀ → s₀.fast = 0 →
        Becoming.Viability.Kernel (dualProcess capFast capSlow .viable)
          (DualGuard capFast capSlow floorRes) s₀ ∧
        ¬ Becoming.Viability.Kernel (dualProcess capFast capSlow .runaway)
          (DualGuard capFast capSlow floorRes) s₀ ∧
        (∀ cues t, (Becoming.Viability.history (dualStepFun capFast capSlow .frozen) s₀ cues t).slow ≠
          s₀.slow + t + 1)) ∧
    (∀ cert : SuperposedPair → Prop, Closed AliasedCoarse cert →
      ¬ ((∀ s, TargetFeatureActive s → cert s) ∧ (∀ s, cert s → TargetFeatureActive s))) ∧
    (¬ WideProbe sTarget sDistractor) ∧
    (∀ (drainMax T : Nat), ∃ trGood trBad : Nat → ConePlantState,
      (∀ t, t ≤ T → trGood t = trBad t) ∧
      conePlantPremise drainMax trGood ∧
      (∀ m : PremiseMonitor Nat, MonitorSound (conePlantPremise drainMax) conePlantUpObs m →
        ∀ t, t ≤ T → m.refutes (tracePrefix (upStreamOf conePlantUpObs trBad) t) = false ∧
          monitorVerdict m (tracePrefix (upStreamOf conePlantUpObs trBad) t) = .u)) ∧
    ¬ (∀ d v, NeuralMechLaw d v → OpenEthicalOrient d v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro capFast capSlow floorRes hCap s₀ hs₀ hZero
    have hSep := dualTimescale_runaway_vs_freeze_separation capFast capSlow floorRes hCap s₀ hs₀ hZero
    exact ⟨hSep.1.1, hSep.2.1, hSep.2.2⟩
  · intro cert hClosed
    exact (superposition_aliasing_refutes_closed_cert cert hClosed).2.2
  · exact unaliased_probe_restores_cert.2.2.1
  · intro drainMax T
    obtain ⟨trGood, trBad, hAgree, hGood, _, hMonUp⟩ :=
      neural_finite_monitors_never_entail_eternal_premise (fun _ => 0) drainMax T
    exact ⟨trGood, trBad, hAgree, hGood, hMonUp⟩
  · exact neural_mechanics_never_entail_orientation.2.2

end NeuralCognitiveDynamics
