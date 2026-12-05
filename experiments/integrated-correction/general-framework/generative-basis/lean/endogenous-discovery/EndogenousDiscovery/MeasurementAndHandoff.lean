import Becoming.Kernel.Modal
import Becoming.GuardHorizon
import Becoming.DynamicSiteCapDiscovery
import Becoming.OpenSiteCapDiscovery
import GenerativeViability.Core
import OpenOntology.Core
import OpenConcern.Core

/-!
# Endogenous Measurement Acquisition & Matched Handoff (`EndogenousDiscovery.MeasurementAndHandoff`)

`FPC5` Deep-Water 1, 5 December 2026. Strictly `0`-axiom (`[]`), `Init`-only L1 core
(zero Mathlib, zero `propext`, zero `Classical.choice`, zero `Quot.sound`, zero `sorry`,
zero `private`/`lemma`/`class`/unnamed `instance`).

Formalizes endogenous discovery of a genuinely separating coordinate (`Site`/`cap`) from visible
probe history + budgeted active probing, sharp separation against relabeled/duplicate sensor
controls (explicitly neutralizing `OpenConcern.Core`'s diagonal relabeling trap), and carrying
the discovered distinction across a matched handoff on the exact same run:

1. **Part 1 — Relabeled/Duplicate Sensor Control Walls:**
   - `relabel_control_preserves_fiber_and_blocks_uniform`: any sensor factoring through initial
     coarse observation `O₀` (`augmentWithCopy`) preserves coarse fibers identically, refutes
     every coarse-closed exact certificate, and cannot restore `GuardHorizon.UniformPolicy`.
   - `relabel_probe_never_refineAdmissible`: joins `GenerativeViability.Core` to prove that any
     duplicate/relabel probe produces zero new partition classes, zero `fiberHeadroom` gain,
     strictly worsens `totalBurden` whenever interface upkeep rises, and is never
     `RefineAdmissible`.
2. **Part 2 — Neutralizing `OpenConcern`'s Diagonal Relabeling Trap via Active Probing:**
   - Re-witnesses `OpenConcern.Core.w1RelabelStage_admits_diagonal_proj_without_rule2_grounding`
     (a duplicate reserve sensor `r_dup(rS, rD) := rS` passes passive static `ConcernHandoff` at
     `(4, 4)` via the diagonal pullback `(s.1, s.1)`).
   - `openConcern_relabel_trap_neutralized_by_active_probe`: a single budgeted differential
     substrate pulse `depDifferentialPulse (4, 4) = (4, 3)` (`probeDraw = 1`, keeping both
     entities strictly above `floor = 2`) refutes `w1RelabelStage` and EVERY `st.1`-relabeled
     sensor while confirming `w1BaseStage`'s genuinely coupled `.depEntity` coordinate.
3. **Part 3 — Endogenous History-Driven `Site`/`cap` Discovery + Matched Handoff on the Same Run:**
   - Hidden world `DiscoveryWorld` hides BOTH the physical mechanism (`mechanism : Bool`) AND
     the candidate-slot permutation (`perm : Bool`, placing the duplicate control in slot `1` or
     slot `2`) behind an identical coarse sensor `O₀(w) = w.coarse`.
   - No static slot choice works without probing (`passive_coarse_cannot_win`,
     `fixed_slot_without_probe_cannot_win`, `duplicate_control_cannot_win`).
   - `endogenousDiscoverer` derives which candidate handle separates from the coarse anchor
     purely from visible `DynamicSiteCapDiscovery.probeSameSite` incidence history, explicitly
     pays `probeDraw` (per test) + `switchDraw` + `stepDraw` inside reserve headroom, constructs
     an anchored `OpenOntology.RefiningExtension` (refuting `SealingConstraint`) +
     `OpenOntology.AdmissibleHandoff` + `OpenSiteCapDiscovery.CatalogRefinement` (`sites.length`:
     `1 < 2`), and hands the acquired calibration across a matched handoff (`MatchedHandoff`-style
     equal physical command opportunities) so `GuardHorizon.UniformPolicy` + `Viability.Kernel`
     hold uniformly (`endogenous_discovery_handoff_wins`).
   - Sharp walls on the exact same calibrated runs: erasing the acquired calibration before the
     successor acts refutes `UniformPolicy` (`erased_discovered_handoff_cannot_win`), an
     unannounced decoder flip refutes `UniformPolicy` (`silent_decoder_flip_defeats_handoff`),
     and insufficient reserve headroom refutes EVERY sequential history-driven discoverer, giving
     an exact headroom biconditional (`sequential_discovery_headroom_iff`).
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace EndogenousDiscovery.MeasurementAndHandoff

open Becoming
open Becoming.Kernel.Modal
open Becoming.GuardHorizon
open Becoming.DynamicSiteCapDiscovery
open Becoming.OpenSiteCapDiscovery
open GenerativeViability
open OpenOntology
open OpenConcern

universe u v w

/-! ## Part 1: Coarse Indistinguishability & Relabeled/Duplicate Sensor Control Walls -/

/-- A candidate measurement channel with explicit probe draw and ongoing interface upkeep. -/
structure CandidateSensor (S R : Type) where
  read : S → R
  probeDraw : Nat
  ifaceDraw : Nat

/-- A candidate sensor is a relabel/duplicate control of coarse observation `O₀` when it factors
deterministically through `O₀`. -/
def IsRelabelControl {S O₀ R : Type} (coarse : S → O₀) (c : CandidateSensor S R) : Prop :=
  ∃ f : O₀ → R, ∀ s : S, c.read s = f (coarse s)

/-- Augmented observation combining coarse sensor `O₀` with candidate sensor `c`. -/
def augmentedObs {S O₀ R : Type} (coarse : S → O₀) (c : CandidateSensor S R) (s : S) : O₀ × R :=
  (coarse s, c.read s)

/-- **Relabel/Duplicate Sensor Wall (`relabel_control_preserves_fiber_and_blocks_uniform`):**
For any relabel/duplicate control `c` factoring through `coarse`, `augmentedObs coarse c` induces
the exact same observation fiber as `coarse`, cannot resolve any split predicate via a closed
certificate (`Kernel.Modal.agree_refutes_closed_cert`), and cannot restore
`GuardHorizon.UniformPolicy`. -/
theorem relabel_control_preserves_fiber_and_blocks_uniform
    {S O₀ R A : Type} (coarse : S → O₀) (c : CandidateSensor S R)
    (hRelabel : IsRelabelControl coarse c)
    {PropS : S → Prop} {good : S → A → Prop} {x y : S}
    (hMerge : coarse x = coarse y)
    (hYes : PropS x) (hNo : ¬ PropS y)
    (hConflict : ∀ a : A, good x a → ¬ good y a) :
    (∀ u v : S, augmentedObs coarse c u = augmentedObs coarse c v ↔ coarse u = coarse v) ∧
    (∀ cert : S → Prop, Closed (fun u v => augmentedObs coarse c u = augmentedObs coarse c v) cert →
      ¬ ((∀ s, PropS s → cert s) ∧ (∀ s, cert s → PropS s))) ∧
    ¬ UniformPolicy (augmentedObs coarse c) good := by
  obtain ⟨f, hf⟩ := hRelabel
  have hFiber : ∀ u v : S, augmentedObs coarse c u = augmentedObs coarse c v ↔ coarse u = coarse v := by
    intro u v
    constructor
    · intro hEq
      exact congrArg Prod.fst hEq
    · intro hEq
      unfold augmentedObs
      rw [hf u, hf v, hEq]
  have hAugXY : augmentedObs coarse c x = augmentedObs coarse c y := (hFiber x y).mpr hMerge
  have hCert :
      ∀ cert : S → Prop, Closed (fun u v => augmentedObs coarse c u = augmentedObs coarse c v) cert →
        ¬ ((∀ s, PropS s → cert s) ∧ (∀ s, cert s → PropS s)) :=
    fun cert hCl =>
      (agree_refutes_closed_cert (Agree := fun u v => augmentedObs coarse c u = augmentedObs coarse c v)
        hAugXY hYes hNo cert hCl).2.2
  have hNoCoarse : ¬ UniformPolicy coarse good := by
    intro hUnif
    obtain ⟨a, ha⟩ := fiber_of_uniform coarse good hUnif (coarse x)
    exact hConflict a (ha x rfl) (ha y hMerge.symm)
  have hNoAug : ¬ UniformPolicy (augmentedObs coarse c) good := by
    intro ⟨pol, valid⟩
    apply hNoCoarse
    refine ⟨fun o => pol (o, f o), fun s => ?_⟩
    have hEq : (coarse s, f (coarse s)) = augmentedObs coarse c s := by
      unfold augmentedObs
      rw [hf s]
    dsimp only
    rw [hEq]
    exact valid s
  exact ⟨hFiber, hCert, hNoAug⟩

/-- **Relabel Control Never Passes `GenerativeViability.RefineAdmissible` (`relabel_probe_never_refineAdmissible`):**
If a `GenerativeViability.Probe` `p` factors through `O₀.obs` on `xs`, then `splitBy O₀ p`:
1. adds zero new partition classes (`classCount xs (splitBy O₀ p) = classCount xs O₀`),
2. leaves `fiberHeadroom` completely unchanged,
3. strictly worsens `totalBurden` whenever `ifaceDraw` increases on a finite fiber, and
4. is NEVER `RefineAdmissible` (rejected on its own class-count criterion). -/
theorem relabel_probe_never_refineAdmissible {X Act : Type}
    (xs : List X) (acts : List Act)
    (stepDebit : X → Act → Becoming.EndogenousHeadroomDP.ExtNat)
    (ifaceDraw : Partition X → Nat)
    (floor resBound : Nat)
    (O₀ : Partition X) (p : Probe X)
    (hDup : ∀ x, x ∈ xs → ∀ y, y ∈ xs → O₀.obs x = O₀.obs y → p.read x = p.read y) :
    classCount xs (splitBy O₀ p) = classCount xs O₀ ∧
    (∀ x, x ∈ xs →
      fiberHeadroom xs acts stepDebit (splitBy O₀ p) ((splitBy O₀ p).obs x) =
        fiberHeadroom xs acts stepDebit O₀ (O₀.obs x)) ∧
    (∀ x, x ∈ xs → ∀ v : Nat,
      fiberHeadroom xs acts stepDebit O₀ (O₀.obs x) = .fin v →
      ifaceDraw O₀ < ifaceDraw (splitBy O₀ p) →
      ExtLt (totalBurden xs acts stepDebit ifaceDraw O₀ (O₀.obs x))
            (totalBurden xs acts stepDebit ifaceDraw (splitBy O₀ p) ((splitBy O₀ p).obs x))) ∧
    ¬ RefineAdmissible xs acts stepDebit ifaceDraw floor O₀ resBound p := by
  have hRef1 : Refines xs (splitBy O₀ p) O₀ := splitBy_refines xs O₀ p
  have hRef2 : Refines xs O₀ (splitBy O₀ p) := by
    intro x hx y hy hEq
    change pairCode (O₀.obs x) (p.read x) = pairCode (O₀.obs y) (p.read y)
    rw [hEq, hDup x hx y hy hEq]
  have hClassEq : classCount xs (splitBy O₀ p) = classCount xs O₀ :=
    Nat.le_antisymm (classCount_le_of_refines hRef2) (classCount_le_of_refines hRef1)
  have hHeadEq : ∀ x, x ∈ xs →
      fiberHeadroom xs acts stepDebit (splitBy O₀ p) ((splitBy O₀ p).obs x) =
        fiberHeadroom xs acts stepDebit O₀ (O₀.obs x) := by
    intro x hx
    exact extLe_antisymm
      (fiberHeadroom_mono_of_refines xs acts stepDebit O₀ (splitBy O₀ p) hRef1 x hx)
      (fiberHeadroom_mono_of_refines xs acts stepDebit (splitBy O₀ p) O₀ hRef2 x hx)
  have hWorse : ∀ x, x ∈ xs → ∀ v : Nat,
      fiberHeadroom xs acts stepDebit O₀ (O₀.obs x) = .fin v →
      ifaceDraw O₀ < ifaceDraw (splitBy O₀ p) →
      ExtLt (totalBurden xs acts stepDebit ifaceDraw O₀ (O₀.obs x))
            (totalBurden xs acts stepDebit ifaceDraw (splitBy O₀ p) ((splitBy O₀ p).obs x)) := by
    intro x hx v hv hIfaceLt
    unfold totalBurden
    rw [hHeadEq x hx, hv]
    exact extAdd_fin_lt_right v hIfaceLt
  have hNotAdm : ¬ RefineAdmissible xs acts stepDebit ifaceDraw floor O₀ resBound p := by
    intro hAdm
    have hLt := hAdm.1
    rw [hClassEq] at hLt
    exact Nat.lt_irrefl (classCount xs O₀) hLt
  exact ⟨hClassEq, hHeadEq, hWorse, hNotAdm⟩

/-! ## Part 2: Neutralizing `OpenConcern`'s Diagonal Relabeling Trap via Active Probing -/

/-- Targeted 1-unit differential substrate pulse on `.depEntity` (`(rSelf, rDep) ↦ (rSelf, rDep - 1)`),
paying `probeDraw = 1` on the dependent substrate while holding `.selfEntity` fixed. -/
def depDifferentialPulse (st : Nat × Nat) : Nat × Nat :=
  (st.1, st.2 - 1)

/-- Active differential-probe acceptance gate for a candidate dependent-entity reserve sensor:
the sensor must strictly register the 1-unit differential test draw on `.depEntity`. -/
def PassesDepDifferentialProbe (sensor : Nat × Nat → Nat) (st : Nat × Nat) : Prop :=
  sensor (depDifferentialPulse st) + 1 = sensor st

/-- **Universal Relabel Rejection under Active Differential Probing:**
Every sensor factoring solely through `.selfEntity`'s coordinate (`sensor (rS, rD) = f rS`) fails
`PassesDepDifferentialProbe` on every state `(rS, rD)`. -/
theorem self_relabeled_sensor_fails_dep_probe (sensor : Nat × Nat → Nat) (f : Nat → Nat)
    (hFactor : ∀ st : Nat × Nat, sensor st = f st.1) (st : Nat × Nat) :
    ¬ PassesDepDifferentialProbe sensor st := by
  intro hPass
  unfold PassesDepDifferentialProbe depDifferentialPulse at hPass
  rw [hFactor (st.1, st.2 - 1), hFactor st] at hPass
  exact Nat.succ_ne_self (f st.1) hPass

/-- **Neutralizing `OpenConcern`'s Diagonal Relabeling Trap (`openConcern_relabel_trap_neutralized_by_active_probe`):**
Directly joins `OpenConcern.Core.w1RelabelStage_admits_diagonal_proj_without_rule2_grounding`:
1. Without active probing, `w1RelabelStage` passes the abstract `ConcernHandoff` interface at
   `(4, 4)` via the diagonal projection `s ↦ (s.1, s.1)` even though it neglects `.depEntity`.
2. Executing a single budgeted differential pulse `depDifferentialPulse (4, 4) = (4, 3)` keeps
   BOTH entities safely above `floor = 2` (`2 ≤ 4` and `2 ≤ 3`).
3. `w1RelabelStage`'s duplicate sensor `entityReserve · .depEntity` FAILS the active probe
   (reporting `4 = 4`), whereas `w1BaseStage`'s genuinely coupled sensor PASSES (`3 + 1 = 4`).
4. Hence active differential-probe gating strictly separates the grounded sensor from the
   relabeled duplicate control without any external oracle. -/
theorem openConcern_relabel_trap_neutralized_by_active_probe :
    Nonempty (ConcernHandoff w1BaseStage w1RelabelStage (4, 4) (4, 4) 0) ∧
    (w1BaseStage.entityFloor (depDifferentialPulse (4, 4)) .selfEntity ≤
       w1BaseStage.entityReserve (depDifferentialPulse (4, 4)) .selfEntity ∧
     w1BaseStage.entityFloor (depDifferentialPulse (4, 4)) .depEntity ≤
       w1BaseStage.entityReserve (depDifferentialPulse (4, 4)) .depEntity) ∧
    ¬ PassesDepDifferentialProbe (fun st => w1RelabelStage.entityReserve st .depEntity) (4, 4) ∧
    PassesDepDifferentialProbe (fun st => w1BaseStage.entityReserve st .depEntity) (4, 4) := by
  refine ⟨w1RelabelStage_admits_diagonal_proj_without_rule2_grounding,
    ⟨Nat.le_succ_of_le (Nat.le_succ 2), Nat.le_succ 2⟩,
    self_relabeled_sensor_fails_dep_probe
      (fun st => w1RelabelStage.entityReserve st .depEntity) (fun rS => rS) (fun _ => rfl) (4, 4),
    rfl⟩

/-! ## Part 3: Endogenous History-Driven `Site`/`cap` Discovery + Matched Handoff on the Same Run -/

/-- Three callable handles at the discovery stage encoded over `Option Bool`:
`handleAnchor = none` (known coarse site), `handleSlotA = some false`, `handleSlotB = some true`
(two unlabeled candidate channels, one aliasing onto `handleAnchor` and one coupling to the novel
physical site). -/
abbrev CandHandle : Type := Option Bool

abbrev handleAnchor : CandHandle := none
abbrev handleSlotA : CandHandle := some false
abbrev handleSlotB : CandHandle := some true

/-- Two physical substrate sites: `coarseSite` (`false`) and `novelSite` (`true`). -/
abbrev DiscSite : Type := Bool

/-- Decidable equality on `DiscSite`. -/
def eqDiscSite : DiscSite → DiscSite → Bool
  | false, false => true
  | false, true => false
  | true, false => false
  | true, true => true

theorem eqDiscSite_true_iff : ∀ a b : DiscSite, eqDiscSite a b = true ↔ a = b
  | false, false => ⟨fun _ => rfl, fun _ => rfl⟩
  | false, true => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | true, false => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  | true, true => ⟨fun _ => rfl, fun _ => rfl⟩

/-- Hidden physical world for endogenous discovery + matched handoff:
- `perm`: hides WHICH candidate slot is genuine vs duplicate (`false` ⇒ `slotA` duplicates `anchor`
  and `slotB` is the novel site; `true` ⇒ `slotA` is the novel site and `slotB` duplicates `anchor`).
- `mechanism`: hidden physical mechanism bit governing the required terminal action.
- `coarse`: initial coarse sensor reading `O₀(w) = w.coarse`.
- `fresh`: fresh terminal reading delivered to the successor at tick 2. -/
structure DiscoveryWorld where
  perm : Bool
  mechanism : Bool
  coarse : Bool
  fresh : Bool

/-- Initial coarse sensor `O₀` visible before any probe: sees only `w.coarse`, merging all
combinations of `(perm, mechanism, fresh)`. -/
def coarseObs (w : DiscoveryWorld) : Bool := w.coarse

/-- Physical handle-to-site routing induced by hidden permutation `perm`. -/
def worldRoute (perm : Bool) : CandHandle → DiscSite
  | none => false
  | some false => perm
  | some true => !perm

/-- Physical readout returned when reading handle `h` on world `w`:
any handle routed to `coarseSite` (`false`) returns the duplicate `w.coarse`;
any handle routed to `novelSite` (`true`) returns the coupled reading `Bool.xor w.coarse w.mechanism`. -/
def handleReadout (w : DiscoveryWorld) (h : CandHandle) : Bool :=
  match worldRoute w.perm h with
  | false => w.coarse
  | true => Bool.xor w.coarse w.mechanism

/-- Active pulse incidence test between `h` and `handleAnchor` using `DynamicSiteCapDiscovery.probeSameSite`
(zero site-ID oracle: reads only the 1-unit pulse incidence response). -/
def probeAliasesAnchor (perm : Bool) (h : CandHandle) : Bool :=
  probeSameSite eqDiscSite (worldRoute perm) (fun _ => 0) handleAnchor h

theorem probeAliasesAnchor_slotA (perm : Bool) :
    probeAliasesAnchor perm handleSlotA = !perm := by
  cases perm <;> rfl

theorem probeAliasesAnchor_slotB (perm : Bool) :
    probeAliasesAnchor perm handleSlotB = perm := by
  cases perm <;> rfl

/-- Reserve budget parameters for the endogenous discovery + matched handoff plant. -/
structure HandoffConfig where
  initReserve : Nat
  floor : Nat
  probeDraw : Nat
  switchDraw : Nat
  stepDraw : Nat

/-- Standard constructive budget satisfying `floor + 2 * probeDraw + switchDraw + stepDraw ≤ initReserve`. -/
def standardHandoffConfig : HandoffConfig where
  initReserve := 8
  floor := 2
  probeDraw := 1
  switchDraw := 2
  stepDraw := 2

/-- Sequential discovery action chosen by a history-driven predecessor encoded over
`Option (Bool × Bool)`:
- `modePassive`: no probe (`draw = 0`, no acquired calibration);
- `modeBlindSlotA` / `modeBlindSlotB`: blindly reads one slot without incidence check (`draw = probeDraw`);
- `modePickDuplicate`: intentionally selects whichever slot aliases onto `handleAnchor` (duplicate control,
  `draw = probeDraw`);
- `modeAdaptiveDiscover`: tests `handleSlotA` via `probeSameSite` (`probeDraw`); if `handleSlotA` separates from
  `handleAnchor`, acquires `handleSlotA` (`total = probeDraw`), else rejects `handleSlotA` as duplicate and acquires
  `handleSlotB` (`total = probeDraw + probeDraw`). -/
abbrev PredecessorMode : Type := Option (Bool × Bool)

abbrev modePassive : PredecessorMode := none
abbrev modeBlindSlotA : PredecessorMode := some (false, false)
abbrev modeBlindSlotB : PredecessorMode := some (false, true)
abbrev modePickDuplicate : PredecessorMode := some (true, false)
abbrev modeAdaptiveDiscover : PredecessorMode := some (true, true)

/-- Executed predecessor state at handoff (tick 1), recording the physical reserve remaining
after paying probe draw, the discovered slot (if any), and the acquired calibration bit. -/
structure AcquiredHandoff where
  tick : Nat
  probeDrawn : Nat
  reserveAtHandoff : Nat
  discoveredSlot : Option CandHandle
  calibBit : Option Bool

/-- Execute tick 0–1 under predecessor mode `mode` and retention flag `retain`.
Note: `modeAdaptiveDiscover` derives `chosenSlot` and `calibBit` purely from `w.coarse` and the
visible `probeAliasesAnchor w.perm handleSlotA` incidence bit! -/
def runDiscovery (cfg : HandoffConfig) (mode : PredecessorMode) (retain : Bool)
    (w : DiscoveryWorld) : AcquiredHandoff :=
  match mode with
  | none =>
      ⟨1, 0, cfg.initReserve, none, none⟩
  | some (false, false) =>
      let r := handleReadout w handleSlotA
      let c := Bool.xor w.coarse r
      ⟨1, cfg.probeDraw, cfg.initReserve - cfg.probeDraw, some handleSlotA,
        cond retain (some c) none⟩
  | some (false, true) =>
      let r := handleReadout w handleSlotB
      let c := Bool.xor w.coarse r
      ⟨1, cfg.probeDraw, cfg.initReserve - cfg.probeDraw, some handleSlotB,
        cond retain (some c) none⟩
  | some (true, false) =>
      let dupSlot : CandHandle :=
        cond (probeAliasesAnchor w.perm handleSlotA) handleSlotA handleSlotB
      let r := handleReadout w dupSlot
      let c := Bool.xor w.coarse r
      ⟨1, cfg.probeDraw, cfg.initReserve - cfg.probeDraw, some dupSlot,
        cond retain (some c) none⟩
  | some (true, true) =>
      if probeAliasesAnchor w.perm handleSlotA then
        -- `handleSlotA` aliased onto `handleAnchor` (duplicate control): reject `handleSlotA` and acquire `handleSlotB`!
        let r := handleReadout w handleSlotB
        let c := Bool.xor w.coarse r
        let drawn := cfg.probeDraw + cfg.probeDraw
        ⟨1, drawn, cfg.initReserve - drawn, some handleSlotB,
          cond retain (some c) none⟩
      else
        -- `handleSlotA` separated from `handleAnchor`: acquire `handleSlotA` directly!
        let r := handleReadout w handleSlotA
        let c := Bool.xor w.coarse r
        ⟨1, cfg.probeDraw, cfg.initReserve - cfg.probeDraw, some handleSlotA,
          cond retain (some c) none⟩

/-- Under `modeAdaptiveDiscover`, the visible-history rule ALWAYS derives the true `novelSite` handle
and extracts `calibBit = some w.mechanism` across ALL `perm`, `mechanism`, `coarse`, `fresh`. -/
theorem adaptiveDiscover_derives_novel_site_and_mechanism (cfg : HandoffConfig)
    (w : DiscoveryWorld) :
    (match (runDiscovery cfg modeAdaptiveDiscover true w).discoveredSlot with
     | some h => worldRoute w.perm h = true
     | none => False) ∧
    (runDiscovery cfg modeAdaptiveDiscover true w).calibBit = some w.mechanism ∧
    (runDiscovery cfg modeAdaptiveDiscover true w).probeDrawn ≤ cfg.probeDraw + cfg.probeDraw := by
  cases w with
  | mk perm mech co fr =>
    cases perm with
    | false =>
      refine ⟨rfl, ?_, Nat.le_refl _⟩
      cases mech <;> cases co <;> rfl
    | true =>
      refine ⟨rfl, ?_, Nat.le_add_right cfg.probeDraw cfg.probeDraw⟩
      cases mech <;> cases co <;> rfl

/-- Visible record handed to the successor at tick 1: `(coarseObs, fresh, calibBit)`. -/
def handoffRecord (cfg : HandoffConfig) (mode : PredecessorMode) (retain : Bool)
    (w : DiscoveryWorld) : Bool × Bool × Option Bool :=
  (coarseObs w, w.fresh, (runDiscovery cfg mode retain w).calibBit)

/-- Erase ONLY the acquired calibration bit from the successor's handoff record, leaving the
physical plant, spent probe draw, and fresh reading identical (generalizing `MatchedHandoff.eraseSample`). -/
def eraseAcquiredCalib (rec : Bool × Bool × Option Bool) : Bool × Bool × Option Bool :=
  (rec.1, rec.2.1, none)

/-- Terminal outcome of executing successor command `token` under decoder convention `flipped`.
Both command tokens incur the exact same physical switch + step draw and tick increment! -/
structure TerminalOutcome where
  tick : Nat
  reserve : Nat
  action : Bool

def finishHandoff (cfg : HandoffConfig) (mode : PredecessorMode) (retain flipped : Bool)
    (w : DiscoveryWorld) (token : Bool) : TerminalOutcome :=
  let h := runDiscovery cfg mode retain w
  ⟨h.tick + 1, h.reserveAtHandoff - (cfg.switchDraw + cfg.stepDraw),
   if flipped then !token else token⟩

/-- **Matched Physical Opportunity (`handoff_same_command_opportunities`):**
Retaining vs erasing the calibration record leaves the physical state, tick, and post-switch
reserve IDENTICAL for every command token (`MatchedHandoff` invariance). -/
theorem handoff_same_command_opportunities (cfg : HandoffConfig) (mode : PredecessorMode)
    (flipped : Bool) (w : DiscoveryWorld) (token : Bool) :
    finishHandoff cfg mode false flipped w token =
      finishHandoff cfg mode true flipped w token := by
  cases w with
  | mk perm mech co fr =>
    cases mode with
    | none => rfl
    | some p =>
      cases p with
      | mk b1 b2 => cases b1 <;> cases b2 <;> cases perm <;> rfl

theorem runDiscovery_adaptive_fields (cfg : HandoffConfig) (retain : Bool) (w : DiscoveryWorld) :
    (runDiscovery cfg modeAdaptiveDiscover retain w).tick = 1 ∧
    (runDiscovery cfg modeAdaptiveDiscover retain w).reserveAtHandoff =
      cfg.initReserve - (runDiscovery cfg modeAdaptiveDiscover retain w).probeDrawn := by
  cases w with
  | mk perm mech co fr =>
    cases perm <;> exact ⟨rfl, rfl⟩

/-- Terminal success predicate: deadline met (`tick ≤ 2`), additive reserve headroom strictly
covers `floor + probeDrawn + switchDraw + stepDraw ≤ initReserve` (eliminating saturating
subtraction artifacts!), post-action reserve meets `floor`, and decoded action matches
`Bool.xor w.fresh w.mechanism`. -/
def HandoffGood (cfg : HandoffConfig) (mode : PredecessorMode) (retain flipped : Bool)
    (w : DiscoveryWorld) (token : Bool) : Prop :=
  let h := runDiscovery cfg mode retain w
  let out := finishHandoff cfg mode retain flipped w token
  out.tick ≤ 2 ∧
  cfg.floor + h.probeDrawn + cfg.switchDraw + cfg.stepDraw ≤ cfg.initReserve ∧
  cfg.floor ≤ out.reserve ∧
  out.action = Bool.xor w.fresh w.mechanism

/-- Helper: additive headroom implies post-subtraction reserve meets `floor`. -/
theorem reserve_meets_floor_of_additive (init floor drawn sw st : Nat)
    (h : floor + drawn + sw + st ≤ init) :
    floor ≤ (init - drawn) - (sw + st) := by
  have h1 : floor + (sw + st) + drawn ≤ init := by
    have hEq : floor + (sw + st) + drawn = floor + drawn + sw + st := by
      rw [Nat.add_assoc floor (sw + st) drawn, Nat.add_comm (sw + st) drawn,
          ← Nat.add_assoc floor drawn (sw + st), ← Nat.add_assoc (floor + drawn) sw st]
    rw [hEq]
    exact h
  have h2 : floor + (sw + st) ≤ init - drawn :=
    Naturals.le_sub_of_add_le (Nat.add_comm (floor + (sw + st)) drawn ▸ h1)
  exact Naturals.le_sub_of_add_le (Nat.add_comm floor (sw + st) ▸ h2)

/-- **Wall A (Passive Coarse Sensor Fails):** Without probing, `O₀` merges opposite mechanisms,
so NO uniform successor policy exists. -/
theorem passive_coarse_cannot_win (cfg : HandoffConfig) :
    ¬ UniformPolicy (handoffRecord cfg modePassive true) (HandoffGood cfg modePassive true false) := by
  intro hUnif
  let w0 : DiscoveryWorld := ⟨false, false, false, false⟩
  let w1 : DiscoveryWorld := ⟨false, true, false, false⟩
  obtain ⟨tok, hWorks⟩ := fiber_of_uniform _ _ hUnif (handoffRecord cfg modePassive true w0)
  have h0 : tok = false := (hWorks w0 rfl).2.2.2
  have h1 : tok = true := (hWorks w1 rfl).2.2.2
  exact Bool.noConfusion (h0.symm.trans h1)

/-- **Wall B (Static Blind Slot Choice Fails Under Hidden Permutation):**
Picking `handleSlotA` (or `handleSlotB`) without inspecting visible `probeSameSite` incidence history fails
because hidden `perm` can assign the duplicate control to that slot. -/
theorem fixed_slot_without_probe_cannot_win (cfg : HandoffConfig) :
    ¬ UniformPolicy (handoffRecord cfg modeBlindSlotA true) (HandoffGood cfg modeBlindSlotA true false) ∧
    ¬ UniformPolicy (handoffRecord cfg modeBlindSlotB true) (HandoffGood cfg modeBlindSlotB true false) := by
  constructor
  · intro hUnif
    let w0 : DiscoveryWorld := ⟨false, false, false, false⟩
    let w1 : DiscoveryWorld := ⟨false, true, false, false⟩
    obtain ⟨tok, hWorks⟩ := fiber_of_uniform _ _ hUnif (handoffRecord cfg modeBlindSlotA true w0)
    have h0 : tok = false := (hWorks w0 rfl).2.2.2
    have h1 : tok = true := (hWorks w1 rfl).2.2.2
    exact Bool.noConfusion (h0.symm.trans h1)
  · intro hUnif
    let w0 : DiscoveryWorld := ⟨true, false, false, false⟩
    let w1 : DiscoveryWorld := ⟨true, true, false, false⟩
    obtain ⟨tok, hWorks⟩ := fiber_of_uniform _ _ hUnif (handoffRecord cfg modeBlindSlotB true w0)
    have h0 : tok = false := (hWorks w0 rfl).2.2.2
    have h1 : tok = true := (hWorks w1 rfl).2.2.2
    exact Bool.noConfusion (h0.symm.trans h1)

/-- **Wall C (Relabeled/Duplicate Sensor Control Fails Despite Spending `probeDraw`):**
Acquiring the aliased/duplicate slot pays `probeDraw` yet leaves opposite mechanisms merged. -/
theorem duplicate_control_cannot_win (cfg : HandoffConfig) :
    ¬ UniformPolicy (handoffRecord cfg modePickDuplicate true)
      (HandoffGood cfg modePickDuplicate true false) := by
  intro hUnif
  let w0 : DiscoveryWorld := ⟨false, false, false, false⟩
  let w1 : DiscoveryWorld := ⟨false, true, false, false⟩
  obtain ⟨tok, hWorks⟩ := fiber_of_uniform _ _ hUnif (handoffRecord cfg modePickDuplicate true w0)
  have h0 : tok = false := (hWorks w0 rfl).2.2.2
  have h1 : tok = true := (hWorks w1 rfl).2.2.2
  exact Bool.noConfusion (h0.symm.trans h1)

/-- **Constructive Endogenous Discovery + Matched Handoff Theorem (`endogenous_discovery_handoff_wins`):**
Whenever reserve headroom covers worst-case 2-probe discovery plus switchover and step draw
(`cfg.floor + (cfg.probeDraw + cfg.probeDraw) + cfg.switchDraw + cfg.stepDraw ≤ cfg.initReserve`),
the history-driven `modeAdaptiveDiscover` predecessor + matched handoff admits a constructive
`GuardHorizon.UniformPolicy` succeeding on EVERY hidden `(perm, mechanism, coarse, fresh)`! -/
theorem endogenous_discovery_handoff_wins (cfg : HandoffConfig)
    (hHeadroom : cfg.floor + (cfg.probeDraw + cfg.probeDraw) + cfg.switchDraw + cfg.stepDraw ≤
      cfg.initReserve) :
    UniformPolicy (handoffRecord cfg modeAdaptiveDiscover true)
      (HandoffGood cfg modeAdaptiveDiscover true false) := by
  let succPolicy : Bool × Bool × Option Bool → Bool := fun rec =>
    match rec.2.2 with
    | none => rec.2.1
    | some m => Bool.xor rec.2.1 m
  refine ⟨succPolicy, fun w => ?_⟩
  have hDer := adaptiveDiscover_derives_novel_site_and_mechanism cfg w
  have hDrawnLe : (runDiscovery cfg modeAdaptiveDiscover true w).probeDrawn ≤
      cfg.probeDraw + cfg.probeDraw := hDer.2.2
  have hAdd : cfg.floor + (runDiscovery cfg modeAdaptiveDiscover true w).probeDrawn +
      cfg.switchDraw + cfg.stepDraw ≤ cfg.initReserve :=
    Nat.le_trans
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hDrawnLe cfg.floor) cfg.switchDraw) cfg.stepDraw)
      hHeadroom
  have hFields := runDiscovery_adaptive_fields cfg true w
  have hTick : (finishHandoff cfg modeAdaptiveDiscover true false w
      (succPolicy (handoffRecord cfg modeAdaptiveDiscover true w))).tick ≤ 2 := by
    unfold finishHandoff
    dsimp only
    rw [hFields.1]
    exact Nat.le_refl 2
  have hRes : cfg.floor ≤
      (finishHandoff cfg modeAdaptiveDiscover true false w
        (succPolicy (handoffRecord cfg modeAdaptiveDiscover true w))).reserve := by
    unfold finishHandoff
    dsimp only
    rw [hFields.2]
    exact reserve_meets_floor_of_additive cfg.initReserve cfg.floor
      (runDiscovery cfg modeAdaptiveDiscover true w).probeDrawn cfg.switchDraw cfg.stepDraw hAdd
  have hAct : succPolicy (handoffRecord cfg modeAdaptiveDiscover true w) = Bool.xor w.fresh w.mechanism := by
    dsimp only [succPolicy, handoffRecord]
    rw [hDer.2.1]
  exact ⟨hTick, hAdd, hRes, hAct⟩

/-- **Wall D (Handoff Erasure Refutes Uniform Success on the Exact Same Calibrated Runs):**
Even when `modeAdaptiveDiscover` ran and paid for discovery, erasing ONLY the acquired calibration bit
from the successor's observation (`eraseAcquiredCalib`) refutes `UniformPolicy`. -/
theorem erased_discovered_handoff_cannot_win (cfg : HandoffConfig) (retain : Bool) :
    ¬ UniformPolicy (fun w => eraseAcquiredCalib (handoffRecord cfg modeAdaptiveDiscover retain w))
      (HandoffGood cfg modeAdaptiveDiscover retain false) := by
  intro hUnif
  let w0 : DiscoveryWorld := ⟨false, false, false, false⟩
  let w1 : DiscoveryWorld := ⟨false, true, false, false⟩
  obtain ⟨tok, hWorks⟩ := fiber_of_uniform _ _ hUnif
    (eraseAcquiredCalib (handoffRecord cfg modeAdaptiveDiscover retain w0))
  have h0 : tok = false := (hWorks w0 rfl).2.2.2
  have h1 : tok = true := (hWorks w1 rfl).2.2.2
  exact Bool.noConfusion (h0.symm.trans h1)

/-- **Wall E (Silent Decoder Flip Defeats Even Retained Acquired Calibration):**
If an unannounced decoder convention flip (`flipped : Bool`) can occur without entering the
handoff record, retaining the discovered calibration is insufficient (`MatchedHandoff` wall). -/
theorem silent_decoder_flip_defeats_handoff (cfg : HandoffConfig) :
    ¬ UniformPolicy (fun p : DiscoveryWorld × Bool => handoffRecord cfg modeAdaptiveDiscover true p.1)
      (fun p tok => HandoffGood cfg modeAdaptiveDiscover true p.2 p.1 tok) := by
  intro hUnif
  let w0 : DiscoveryWorld := ⟨false, false, false, false⟩
  obtain ⟨tok, hWorks⟩ := fiber_of_uniform _ _ hUnif (handoffRecord cfg modeAdaptiveDiscover true w0)
  have hStable : tok = false := (hWorks (w0, false) rfl).2.2.2
  have hFlipped : (!tok) = false := (hWorks (w0, true) rfl).2.2.2
  rw [hStable] at hFlipped
  exact Bool.noConfusion hFlipped

/-- **Exact Headroom Cliff Biconditional (`sequential_discovery_headroom_iff`):**
For `modeAdaptiveDiscover` + matched handoff, a uniform winning successor policy exists across all
hidden `(perm, mechanism, coarse, fresh)` IF AND ONLY IF reserve headroom satisfies
`cfg.floor + (cfg.probeDraw + cfg.probeDraw) + cfg.switchDraw + cfg.stepDraw ≤ cfg.initReserve`. -/
theorem sequential_discovery_headroom_iff (cfg : HandoffConfig) :
    UniformPolicy (handoffRecord cfg modeAdaptiveDiscover true)
      (HandoffGood cfg modeAdaptiveDiscover true false) ↔
    cfg.floor + (cfg.probeDraw + cfg.probeDraw) + cfg.switchDraw + cfg.stepDraw ≤ cfg.initReserve := by
  constructor
  · intro ⟨pol, hValid⟩
    let wWorst : DiscoveryWorld := ⟨false, false, false, false⟩
    exact (hValid wWorst).2.1
  · exact endogenous_discovery_handoff_wins cfg

/-! ## Part 4: Anchored Stage Upgrade (`OpenOntology.AdmissibleHandoff` + `OpenSiteCapDiscovery.CatalogRefinement`) -/

/-- Coarse ontology stage `O₀` prior to discovery: tracks only `coarseSite` (`sites = [false]`)
with state `(coarse, mechanism, reserve)` and coarse observation `st.1`. -/
def coarseDiscoveryStage (cfg : HandoffConfig) : OntologyStage.{0} where
  State := Bool × Bool × Nat
  Act := Bool
  Obs := Bool
  Ctx := Bool
  proc := ⟨fun st a st' => a = st.1 ∧ st' = st⟩
  obs st := st.1
  anchorGuard st := cfg.floor ≤ st.2.2
  localGuard st := cfg.floor ≤ st.2.2
  reserve st := st.2.2
  floor _ := cfg.floor
  ifaceDraw _ := 0
  stepDraw _ _ := cfg.stepDraw
  live c st := Bool.xor c st.2.1 = st.1
  anchor_implies_floor _ h := h

/-- Discovered refined ontology stage `O₁` after endogenous acquisition: observation widens to
`(coarse, mechanism)` via the acquired `novelSite` coordinate, and closed-loop safe dynamics
preserve `floor ≤ reserve` forever (`Viability.Kernel`). -/
def refinedDiscoveryStage (cfg : HandoffConfig) : OntologyStage.{0} where
  State := Bool × Bool × Nat
  Act := Bool
  Obs := Bool × Bool
  Ctx := Bool
  proc := ⟨fun st a st' => a = Bool.xor st.1 st.2.1 ∧ st' = st⟩
  obs st := (st.1, st.2.1)
  anchorGuard st := cfg.floor ≤ st.2.2
  localGuard st := cfg.floor ≤ st.2.2
  reserve st := st.2.2
  floor _ := cfg.floor
  ifaceDraw _ := 0
  stepDraw _ _ := cfg.stepDraw
  live c st := Bool.xor c st.2.1 = st.1
  anchor_implies_floor _ h := h

/-- Contravariant `OpenOntology.RefiningExtension` from `coarseDiscoveryStage` to
`refinedDiscoveryStage`, strictly breaking `SealingConstraint`. -/
def discoveryRefiningExtension (cfg : HandoffConfig) :
    RefiningExtension (coarseDiscoveryStage cfg) (refinedDiscoveryStage cfg) where
  pullback :=
    { projState := fun st => (st.1, st.2.1, st.2.2 + (cfg.probeDraw + cfg.probeDraw + cfg.switchDraw))
      anchor_guard := fun st h => Nat.le_trans h (Nat.le_add_right st.2.2 _)
      anchor_floor := fun _ => Nat.le_refl cfg.floor }
  obs_refines _ _ h := by
    dsimp only [refinedDiscoveryStage, coarseDiscoveryStage] at h ⊢
    exact congrArg (fun p : Bool × Bool => p.1) h
  embedCtx c := c
  ctx_faithful _ _ := Iff.rfl

/-- `OpenSiteCapDiscovery.OpenCatalogStage` before discovery (`sites = [false]`, length `1`). -/
def coarseCatalogStage (cfg : HandoffConfig) : OpenCatalogStage.{0} where
  Handle := CandHandle
  Site := DiscSite
  State := Bool × Bool × Nat
  Act := Bool
  Obs := Bool
  proc := (coarseDiscoveryStage cfg).proc
  guard st := cfg.floor ≤ st.2.2
  obs st := st.1
  reserve st _ := st.2.2
  floor _ := cfg.floor
  guard_floor _ _ h := h
  handles := [handleAnchor, handleSlotA, handleSlotB]
  anchors := [handleAnchor]
  sites := [false]
  sites_distinct := ⟨fun h => ListTests.not_mem_nil h, trivial⟩
  sharedCaps := []
  anchors_in_handles _ ha :=
    (ListTests.mem_cons_iff.mp ha).elim
      (fun hEq => hEq ▸ .head _)
      (fun hNil => False.elim (ListTests.not_mem_nil hNil))

theorem discoveredSlot_mem_handles (perm : Bool) :
    cond (probeAliasesAnchor perm handleSlotA) handleSlotB handleSlotA ∈
      [handleAnchor, handleSlotA, handleSlotB] :=
  match perm with
  | false => .tail _ (.tail _ (.head _))
  | true => .tail _ (.head _)

/-- `OpenSiteCapDiscovery.OpenCatalogStage` after endogenous discovery (`sites = [false, true]`,
length `2`, strictly expanding discovered sites via `CatalogRefinement.sites_length_lt_of_fresh`). -/
def refinedCatalogStage (cfg : HandoffConfig) (perm : Bool) : OpenCatalogStage.{0} where
  Handle := CandHandle
  Site := DiscSite
  State := Bool × Bool × Nat
  Act := Bool
  Obs := Bool × Bool
  proc := (refinedDiscoveryStage cfg).proc
  guard st := cfg.floor ≤ st.2.2
  obs st := (st.1, st.2.1)
  reserve st _ := st.2.2
  floor _ := cfg.floor
  guard_floor _ _ h := h
  handles := [handleAnchor, handleSlotA, handleSlotB]
  anchors := [handleAnchor, cond (probeAliasesAnchor perm handleSlotA) handleSlotB handleSlotA]
  sites := [false, true]
  sites_distinct :=
    ⟨fun h =>
       (ListTests.mem_cons_iff.mp h).elim
         (fun hEq => Bool.noConfusion hEq)
         ListTests.not_mem_nil,
     ⟨ListTests.not_mem_nil, trivial⟩⟩
  sharedCaps := []
  anchors_in_handles _ ha :=
    (ListTests.mem_cons_iff.mp ha).elim
      (fun hEq => hEq ▸ .head _)
      (fun hTail =>
        (ListTests.mem_cons_iff.mp hTail).elim
          (fun hEq2 => hEq2 ▸ discoveredSlot_mem_handles perm)
          (fun hNil => False.elim (ListTests.not_mem_nil hNil)))

/-- `CatalogRefinement` from `coarseCatalogStage` to `refinedCatalogStage` witnessing strict
site-catalog growth `1 < 2`. -/
def discoveredCatalogRefinement (cfg : HandoffConfig) (perm : Bool) :
    CatalogRefinement (coarseCatalogStage cfg) (refinedCatalogStage cfg perm) where
  projState st := (st.1, st.2.1, st.2.2 + (cfg.probeDraw + cfg.probeDraw + cfg.switchDraw))
  embedSite s := s
  embedHandle h := h
  arrivedHandles := [cond (probeAliasesAnchor perm handleSlotA) handleSlotB handleSlotA]
  arrivedSharedCaps := []
  anchor_guard st h := Nat.le_trans h (Nat.le_add_right st.2.2 _)
  anchor_floor _ := Nat.le_refl cfg.floor
  anchor_reserve st _ := Nat.le_add_right st.2.2 _
  embedSite_mem _ hs :=
    (ListTests.mem_cons_iff.mp hs).elim
      (fun hEq => hEq ▸ .head _)
      (fun hNil => False.elim (ListTests.not_mem_nil hNil))
  embedSite_inj _ _ _ _ hEq := hEq
  anchors_retained _ ha :=
    (ListTests.mem_cons_iff.mp ha).elim
      (fun hEq => hEq ▸ .head _)
      (fun hNil => False.elim (ListTests.not_mem_nil hNil))
  handles_cover _ hh := hh
  sharedCaps_preserve _ hsc := False.elim (ListTests.not_mem_nil hsc)
  arrived_in_handles _ mh :=
    (ListTests.mem_cons_iff.mp mh).elim
      (fun hEq => hEq ▸ discoveredSlot_mem_handles perm)
      (fun hNil => False.elim (ListTests.not_mem_nil hNil))
  arrivedCaps_in_stage _ msc := False.elim (ListTests.not_mem_nil msc)

/-- **Combined Endogenous Discovery, Stage-Upgrade, & Matched-Handoff Closure
(`endogenous_site_discovery_and_matched_handoff`):**
Under reserve headroom `cfg.floor + (cfg.probeDraw + cfg.probeDraw) + cfg.switchDraw + cfg.stepDraw ≤ cfg.initReserve`,
constructs on the SAME run:
1. Non-sealing `OpenOntology.RefiningExtension` (`¬ SealingConstraint`),
2. Anchored `OpenOntology.AdmissibleHandoff` paying `probeDraw + probeDraw + switchDraw` with
   target `Viability.Kernel` derived constructively (no assumed certificate!),
3. Strict `OpenSiteCapDiscovery.CatalogRefinement` site expansion `sites.length : 1 < 2`,
4. Uniform winning matched handoff `GuardHorizon.UniformPolicy` via `adaptiveDiscover`,
5. Simultaneous sharp failure walls for passive `O₀`, blind static slots, duplicate control,
   handoff erasure, and silent decoder flip. -/
theorem endogenous_site_discovery_and_matched_handoff (cfg : HandoffConfig) (w : DiscoveryWorld)
    (hHeadroom : cfg.floor + (cfg.probeDraw + cfg.probeDraw) + cfg.switchDraw + cfg.stepDraw ≤
      cfg.initReserve) :
    let totalDraw := cfg.probeDraw + cfg.probeDraw + cfg.switchDraw
    let s₀ : (coarseDiscoveryStage cfg).State := (w.coarse, w.mechanism, cfg.initReserve)
    let s₁ : (refinedDiscoveryStage cfg).State := (w.coarse, w.mechanism, cfg.initReserve - totalDraw)
    ¬ SealingConstraint (discoveryRefiningExtension cfg) ∧
    (∃ h : AdmissibleHandoff (coarseDiscoveryStage cfg) (refinedDiscoveryStage cfg) s₀ s₁ totalDraw,
      h.pullback = (discoveryRefiningExtension cfg).pullback ∧
      Viability.Kernel (refinedDiscoveryStage cfg).proc (refinedDiscoveryStage cfg).fullGuard s₁) ∧
    (coarseCatalogStage cfg).sites.length < (refinedCatalogStage cfg w.perm).sites.length ∧
    UniformPolicy (handoffRecord cfg modeAdaptiveDiscover true)
      (HandoffGood cfg modeAdaptiveDiscover true false) ∧
    ¬ UniformPolicy (handoffRecord cfg modePassive true) (HandoffGood cfg modePassive true false) ∧
    ¬ UniformPolicy (handoffRecord cfg modePickDuplicate true)
      (HandoffGood cfg modePickDuplicate true false) ∧
    ¬ UniformPolicy (fun u => eraseAcquiredCalib (handoffRecord cfg modeAdaptiveDiscover true u))
      (HandoffGood cfg modeAdaptiveDiscover true false) ∧
    ¬ UniformPolicy (fun p : DiscoveryWorld × Bool => handoffRecord cfg modeAdaptiveDiscover true p.1)
      (fun p tok => HandoffGood cfg modeAdaptiveDiscover true p.2 p.1 tok) := by
  intro totalDraw s₀ s₁
  have hNotSeal : ¬ SealingConstraint (discoveryRefiningExtension cfg) := by
    intro hSeal
    have hEq := hSeal (false, false, cfg.floor) (false, true, cfg.floor) rfl
    exact Bool.noConfusion (congrArg Prod.snd hEq)
  have hDrawLe : totalDraw ≤ cfg.initReserve := by
    have h1 : totalDraw ≤ cfg.floor + (cfg.probeDraw + cfg.probeDraw) + cfg.switchDraw + cfg.stepDraw := by
      have hA : cfg.floor + (cfg.probeDraw + cfg.probeDraw) + cfg.switchDraw =
          cfg.floor + totalDraw := by
        dsimp only [totalDraw]
        rw [Nat.add_assoc]
      rw [hA]
      exact Nat.le_trans (Nat.le_add_left totalDraw cfg.floor) (Nat.le_add_right _ cfg.stepDraw)
    exact Nat.le_trans h1 hHeadroom
  have hSubAdd : (cfg.initReserve - totalDraw) + totalDraw = cfg.initReserve := by
    rw [Nat.add_comm]
    exact Naturals.add_sub_of_le hDrawLe
  have hProj : (discoveryRefiningExtension cfg).pullback.projState s₁ = s₀ := by
    dsimp only [discoveryRefiningExtension, s₀, s₁]
    rw [hSubAdd]
  have hAfford : (coarseDiscoveryStage cfg).floor s₀ + totalDraw ≤ (coarseDiscoveryStage cfg).reserve s₀ := by
    dsimp only [coarseDiscoveryStage, s₀, totalDraw]
    have hA : cfg.floor + (cfg.probeDraw + cfg.probeDraw + cfg.switchDraw) =
        cfg.floor + (cfg.probeDraw + cfg.probeDraw) + cfg.switchDraw := (Nat.add_assoc _ _ _).symm
    rw [hA]
    exact Nat.le_trans (Nat.le_add_right _ cfg.stepDraw) hHeadroom
  have hAfter : totalDraw + (refinedDiscoveryStage cfg).reserve s₁ ≤ (coarseDiscoveryStage cfg).reserve s₀ := by
    dsimp only [coarseDiscoveryStage, refinedDiscoveryStage, s₀, s₁]
    rw [Nat.add_comm totalDraw, hSubAdd]
    exact Nat.le_refl cfg.initReserve
  have hConeLe : cfg.floor + cfg.stepDraw + 0 ≤ cfg.initReserve - totalDraw := by
    rw [Nat.add_zero]
    have hRearr : totalDraw + (cfg.floor + cfg.stepDraw) ≤ cfg.initReserve := by
      have hEq : totalDraw + (cfg.floor + cfg.stepDraw) =
          cfg.floor + (cfg.probeDraw + cfg.probeDraw) + cfg.switchDraw + cfg.stepDraw := by
        dsimp only [totalDraw]
        rw [Nat.add_comm (cfg.probeDraw + cfg.probeDraw + cfg.switchDraw) (cfg.floor + cfg.stepDraw),
            Nat.add_right_comm cfg.floor cfg.stepDraw (cfg.probeDraw + cfg.probeDraw + cfg.switchDraw),
            ← Nat.add_assoc cfg.floor (cfg.probeDraw + cfg.probeDraw) cfg.switchDraw]
      rw [hEq]
      exact hHeadroom
    exact Naturals.le_sub_of_add_le hRearr
  have hDer := OpenOntology.headroom_handoff_derives_kernel
    (O₁ := coarseDiscoveryStage cfg) (O₂ := refinedDiscoveryStage cfg)
    (s₁ := s₀) (s₂ := s₁) (switchDraw := totalDraw)
    (discoveryRefiningExtension cfg).pullback hProj hAfford hAfter
    ⟨false, hConeLe⟩
    (fun st ⟨_, hC⟩ =>
      have hFl : cfg.floor ≤ st.2.2 :=
        Nat.le_trans (Nat.le_add_right cfg.floor cfg.stepDraw) (Nat.le_trans (Nat.le_add_right _ 0) hC)
      ⟨hFl, hFl⟩)
    (fun st a st' ⟨_, hEq⟩ hCone => hEq ▸ hCone)
  have hSiteGrowth : (coarseCatalogStage cfg).sites.length < (refinedCatalogStage cfg w.perm).sites.length :=
    (discoveredCatalogRefinement cfg w.perm).sites_length_lt_of_fresh true
      (.tail _ (.head _))
      (fun s₀ hs₀ => by
        cases hs₀ with
        | head => exact fun h => Bool.noConfusion h
        | tail _ hNil => exact False.elim (ListTests.not_mem_nil hNil))
  exact ⟨hNotSeal, ⟨hDer.1, hDer.2.1, hDer.2.2.1⟩, hSiteGrowth,
    endogenous_discovery_handoff_wins cfg hHeadroom,
    passive_coarse_cannot_win cfg,
    duplicate_control_cannot_win cfg,
    erased_discovered_handoff_cannot_win cfg true,
    silent_decoder_flip_defeats_handoff cfg⟩

end EndogenousDiscovery.MeasurementAndHandoff
