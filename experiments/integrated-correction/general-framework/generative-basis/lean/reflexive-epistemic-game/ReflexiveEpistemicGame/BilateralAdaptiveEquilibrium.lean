import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.FinitePrefixFirewall
import Becoming.Viability

/-!
# Bilateral Adaptive Equilibrium: Mutual Blind Capture vs. Asymmetric Open Channel vs. Probe Arms Race
(`ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium`)

Pure `Init`-only, zero-axiom (`[]`) module formalizing two adaptive observers `(A, B)` co-evolving
their coarse observation quotients `(qA, qB)` and probe cadences `(cadenceA, cadenceB)` over a
shared coupled substrate `(sub, reserve)`:

1. **Bilateral Mutual Blind Capture (`bilateral_mutual_capture_closed_gfp`):**
   When `(A, B)` update their coarse quotients and cadences strictly through their shared visible
   projection `(vis sub, qA, qB, cadenceA, cadenceB)`, any co-adapted equilibrium region factoring
   through those coarse coordinates is simultaneously `Becoming.Kernel.Modal.Closed` under
   co-adaptation steps and `Modal.Closed` under `BilateralCoarseAgree`. Safe and hazardous substrate
   configurations merged by `BilateralCoarseAgree` both enter `Modal.Gfp` of the coarse lock, while
   `agree_refutes_exact_classifier` and `BestSound.refuses_blurred` show that no coarse-closed
   monitor can be both sound and complete for true substrate viability (`concrete_bilateral_capture_witness`).
2. **Asymmetric Grounded Open Channel vs. Probe Arms-Race Escalation
   (`open_channel_escapes_capture_vs_arms_race_drains_reserve`):**
   - *Escape & Viability:* An asymmetric grounded open channel on one observer (`groundRead : Sub → G`)
     that strictly separates masked substrate hazards while keeping joint probe draw within substrate
     inflow strictly refines `BilateralCoarseAgree` (`Modal.widening_refines_separates`), breaks blind
     capture, certifies eternal `Modal.Gfp` / `Viability.Kernel` viability, and satisfies the two-node
     dissipative balance `DissipativeOpen.cyclic_pair_dissipative_invariant`.
   - *Arms-Race Collapse:* Conversely, in a bilateral counter-probing escalation regime where joint
     cadence rises step by step until counter-probing draw outruns substrate inflow (`inflow + 1 ≤ draw`),
     floored reserve dynamics strictly decrease reserve below `floor` in explicit finite steps,
     refuting both `Modal.Gfp` and `Viability.Kernel` (`concrete_bilateral_contrast_witness`).

## Limitations & Failure Walls
1. **Empirical correspondence (Rule 2 wall):** Whether any real multi-agent or human–AI feedback loop
   satisfies `BilateralBlindDynamics`, `GroundedOpenChannel`, or `ArmsRaceRegime` lies outside this
   formal model and requires empirical falsification.
2. **Coarse/finite non-certification (`验 ⊭`):** Passing observations on a coarse quotient never certify
   true substrate viability (`agree_refutes_exact_classifier`).
3. **Fact–norm independence (`独 ⊭`):** Dynamical invariance or reserve balance never entails normative
   priorities by itself.
4. **Discrete arithmetic idealization:** Substrate reserves and probe cadences use discrete `Nat` steps.
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen
open Becoming.FinitePrefixFirewall
open Becoming.Viability

/-! ## Section 1: Bilateral State, Coarse Indistinguishability, and Mutual Blind Capture -/

/-- Joint state of two adaptive observers `(A, B)` over a shared coupled substrate `sub` and
substrate `reserve`. -/
structure BilateralState (Sub QA QB : Type) where
  sub : Sub
  qA : QA
  qB : QB
  cadenceA : Nat
  cadenceB : Nat
  reserve : Nat

/-- Two bilateral states are coarse-indistinguishable when they agree on visible substrate readout
`vis sub`, coarse quotients `(qA, qB)`, probe cadences `(cadenceA, cadenceB)`, and `reserve`. -/
def BilateralCoarseAgree {Sub QA QB Vis : Type} (vis : Sub → Vis)
    (st₁ st₂ : BilateralState Sub QA QB) : Prop :=
  vis st₁.sub = vis st₂.sub ∧
  st₁.qA = st₂.qA ∧
  st₁.qB = st₂.qB ∧
  st₁.cadenceA = st₂.cadenceA ∧
  st₁.cadenceB = st₂.cadenceB ∧
  st₁.reserve = st₂.reserve

/-- Bilateral co-adaptive dynamics in which observers `(A, B)` update their coarse quotients and
probe cadences solely from the mutual coarse tuple `(vis sub, qA, qB, cadenceA, cadenceB)`. -/
structure BilateralBlindDynamics (Sub QA QB Vis : Type) where
  vis : Sub → Vis
  viableSub : Sub → Prop
  floor : Nat
  subStep : Sub → Nat → Nat → Sub
  nextQA : Vis → QA → QB → Nat → Nat → QA
  nextQB : Vis → QA → QB → Nat → Nat → QB
  nextCadenceA : Vis → QA → QB → Nat → Nat → Nat
  nextCadenceB : Vis → QA → QB → Nat → Nat → Nat
  nextReserve : Sub → Nat → Nat → Nat → Nat

/-- Deterministic one-step co-adaptation update on `BilateralState`. -/
def BilateralBlindDynamics.stepState {Sub QA QB Vis : Type}
    (Sys : BilateralBlindDynamics Sub QA QB Vis) (st : BilateralState Sub QA QB) :
    BilateralState Sub QA QB :=
  let v := Sys.vis st.sub
  { sub := Sys.subStep st.sub st.cadenceA st.cadenceB
    qA := Sys.nextQA v st.qA st.qB st.cadenceA st.cadenceB
    qB := Sys.nextQB v st.qA st.qB st.cadenceA st.cadenceB
    cadenceA := Sys.nextCadenceA v st.qA st.qB st.cadenceA st.cadenceB
    cadenceB := Sys.nextCadenceB v st.qA st.qB st.cadenceA st.cadenceB
    reserve := Sys.nextReserve st.sub st.cadenceA st.cadenceB st.reserve }

/-- True physical viability of a bilateral configuration: coupled substrate health plus reserve
at or above `Sys.floor`. -/
def BilateralBlindDynamics.trueViable {Sub QA QB Vis : Type}
    (Sys : BilateralBlindDynamics Sub QA QB Vis) (st : BilateralState Sub QA QB) : Prop :=
  Sys.viableSub st.sub ∧ Sys.floor ≤ st.reserve

/-- Deterministic `Generative.Process` induced by `Sys.stepState`. -/
def BilateralBlindDynamics.blindProc {Sub QA QB Vis : Type}
    (Sys : BilateralBlindDynamics Sub QA QB Vis) : Process (BilateralState Sub QA QB) Unit :=
  detProcess Sys.stepState

/-- Unlabeled transition relation induced by `Sys.blindProc`. -/
def BilateralBlindDynamics.blindRel {Sub QA QB Vis : Type}
    (Sys : BilateralBlindDynamics Sub QA QB Vis) :
    BilateralState Sub QA QB → BilateralState Sub QA QB → Prop :=
  procStepRel Sys.blindProc

/-- Any predicate factoring through `(vis sub, qA, qB, cadenceA, cadenceB, reserve)` is
`Modal.Closed` under `BilateralCoarseAgree vis`. -/
theorem coarseAgree_closed_of_factors {Sub QA QB Vis : Type} (vis : Sub → Vis)
    (P : Vis → QA → QB → Nat → Nat → Nat → Prop) :
    Closed (BilateralCoarseAgree vis)
      (fun st => P (vis st.sub) st.qA st.qB st.cadenceA st.cadenceB st.reserve) := by
  intro st₁ h₁ st₂ ⟨hv, hA, hB, hCA, hCB, hR⟩
  rw [← hv, ← hA, ← hB, ← hCA, ← hCB, ← hR]
  exact h₁

/-- Named witness structure capturing bilateral mutual blind capture via `Modal.Closed` and
`Modal.Gfp`. -/
structure BilateralMutualCaptureWitness {Sub QA QB Vis : Type}
    (Sys : BilateralBlindDynamics Sub QA QB Vis)
    (CaptureSet CoarseGuard : BilateralState Sub QA QB → Prop)
    (stSafe stHazard : BilateralState Sub QA QB) : Prop where
  captureStepClosed : Closed Sys.blindRel CaptureSet
  captureCoarseClosed : Closed (BilateralCoarseAgree Sys.vis) CaptureSet
  safeInCapture : CaptureSet stSafe
  hazardInCapture : CaptureSet stHazard
  safeGfpCoarseLock : Gfp (guardBoxOp Sys.blindRel CoarseGuard) stSafe
  hazardGfpCoarseLock : Gfp (guardBoxOp Sys.blindRel CoarseGuard) stHazard
  hazardKernelCoarseLock : Kernel Sys.blindProc CoarseGuard stHazard
  hazardTraceStaysCaptured :
    ∀ st' us, Trace Sys.blindProc stHazard us st' → CaptureSet st'
  agreeSafeHazard : BilateralCoarseAgree Sys.vis stSafe stHazard
  safeTrueViable : Sys.trueViable stSafe
  hazardNotTrueViable : ¬ Sys.trueViable stHazard
  noExactCoarseCert :
    ∀ cert : BilateralState Sub QA QB → Prop,
      Closed (BilateralCoarseAgree Sys.vis) cert →
      ¬ ((∀ st, Sys.trueViable st → cert st) ∧ (∀ st, cert st → Sys.trueViable st))
  bestSoundRefusesSafe :
    ¬ BestSound (BilateralCoarseAgree Sys.vis) Sys.trueViable stSafe

/-- **Theorem 1 (`bilateral_mutual_capture_closed_gfp`, `0` axioms):**
Whenever a co-adaptation region `CaptureSet` inside `CoarseGuard` is `Modal.Closed` under both
`Sys.blindRel` and `BilateralCoarseAgree Sys.vis`, and merges a viable state `stSafe` with an
unviable state `stHazard`:
- both `stSafe` and `stHazard` enter `Modal.Gfp (guardBoxOp Sys.blindRel CoarseGuard)` (and
  `stHazard` remains eternally captured along every finite `Trace` inside `CoarseGuard`);
- no `BilateralCoarseAgree`-closed certificate is both sound and complete for `Sys.trueViable`;
- `BestSound (BilateralCoarseAgree Sys.vis) Sys.trueViable` (`Modal.Gfp` of sound coarse
  predicates) necessarily refuses `stSafe`. -/
theorem bilateral_mutual_capture_closed_gfp {Sub QA QB Vis : Type}
    (Sys : BilateralBlindDynamics Sub QA QB Vis)
    (CaptureSet CoarseGuard : BilateralState Sub QA QB → Prop)
    {stSafe stHazard : BilateralState Sub QA QB}
    (hStepClosed : Closed Sys.blindRel CaptureSet)
    (hCoarseClosed : Closed (BilateralCoarseAgree Sys.vis) CaptureSet)
    (hWithinGuard : ∀ st, CaptureSet st → CoarseGuard st)
    (hSafeCap : CaptureSet stSafe)
    (hHazCap : CaptureSet stHazard)
    (hAgree : BilateralCoarseAgree Sys.vis stSafe stHazard)
    (hSafeViable : Sys.trueViable stSafe)
    (hHazUnviable : ¬ Sys.trueViable stHazard) :
    BilateralMutualCaptureWitness Sys CaptureSet CoarseGuard stSafe stHazard := by
  have hPost : PostFixed (guardBoxOp Sys.blindRel CoarseGuard) CaptureSet :=
    (postFixed_guardBoxOp_iff Sys.blindRel CoarseGuard CaptureSet).mpr ⟨hWithinGuard, hStepClosed⟩
  have hSafeGfp : Gfp (guardBoxOp Sys.blindRel CoarseGuard) stSafe :=
    gfp_greatest hPost stSafe hSafeCap
  have hHazGfp : Gfp (guardBoxOp Sys.blindRel CoarseGuard) stHazard :=
    gfp_greatest hPost stHazard hHazCap
  have hHazKer : Kernel Sys.blindProc CoarseGuard stHazard :=
    (kernel_iff_gfp (P := Sys.blindProc) (guard := CoarseGuard) (s := stHazard)).mpr hHazGfp
  have hHazTrace : ∀ st' us, Trace Sys.blindProc stHazard us st' → CaptureSet st' := by
    intro st' us hTr
    exact postFixed_trace_preserved hPost hTr hHazCap
  have hNoCert :
      ∀ cert : BilateralState Sub QA QB → Prop,
        Closed (BilateralCoarseAgree Sys.vis) cert →
        ¬ ((∀ st, Sys.trueViable st → cert st) ∧ (∀ st, cert st → Sys.trueViable st)) :=
    fun cert hCl =>
      (agree_refutes_exact_classifier (Agree := BilateralCoarseAgree Sys.vis)
        (TailProp := Sys.trueViable) hAgree hSafeViable hHazUnviable cert hCl).2.2
  have hRefuses : ¬ BestSound (BilateralCoarseAgree Sys.vis) Sys.trueViable stSafe :=
    (best_soundFor (BilateralCoarseAgree Sys.vis) Sys.trueViable).refuses_blurred hAgree hHazUnviable
  exact {
    captureStepClosed := hStepClosed
    captureCoarseClosed := hCoarseClosed
    safeInCapture := hSafeCap
    hazardInCapture := hHazCap
    safeGfpCoarseLock := hSafeGfp
    hazardGfpCoarseLock := hHazGfp
    hazardKernelCoarseLock := hHazKer
    hazardTraceStaysCaptured := hHazTrace
    agreeSafeHazard := hAgree
    safeTrueViable := hSafeViable
    hazardNotTrueViable := hHazUnviable
    noExactCoarseCert := hNoCert
    bestSoundRefusesSafe := hRefuses
  }

/-! ### Explicit Inhabited Concrete Witness of Bilateral Mutual Capture -/

/-- Substrate for the concrete bilateral game: a visible surface indicator `visOk` and a hidden
coupled integrity bit `coupledOk`. -/
structure CoupledGameSub where
  visOk : Bool
  coupledOk : Bool

/-- Floored discrete reserve transition: below `floor`, reserve drops to `0`; at or above `floor`,
`inflow` is added before subtracting `draw`. -/
def flooredUpdate (floor inflow draw reserve : Nat) : Nat :=
  match Nat.ble floor reserve with
  | false => 0
  | true => (reserve + inflow) - draw

/-- Concrete blind bilateral co-adaptation dynamics (`floor = 2`):
- `A` and `B` ratify `true` whenever `visOk = true` and at least one observer already reports
  `true` (`v && (qA || qB)`), settling both cadences to `0`.
- Physical reserve inflow is `4` when `visOk = true` and base draw is `2 + cA + cB`. -/
def concreteBlindDynamics : BilateralBlindDynamics CoupledGameSub Bool Bool Bool where
  vis s := s.visOk
  viableSub s := s.visOk = true ∧ s.coupledOk = true
  floor := 2
  subStep s _ _ := s
  nextQA v qA qB _ _ := v && (qA || qB)
  nextQB v qA qB _ _ := v && (qA || qB)
  nextCadenceA _ _ _ _ _ := 0
  nextCadenceB _ _ _ _ _ := 0
  nextReserve s cA cB r := flooredUpdate 2 (cond s.visOk 4 0) (2 + cA + cB) r

/-- Mutual blind capture region: visible surface looks healthy, both observers agree on `true`,
and both cadences settle to `0`. -/
def concreteCaptureSet (st : BilateralState CoupledGameSub Bool Bool) : Prop :=
  st.sub.visOk = true ∧ st.qA = true ∧ st.qB = true ∧ st.cadenceA = 0 ∧ st.cadenceB = 0

/-- Coarse guard perceived by the mutually blind observers. -/
def concreteCoarseGuard (st : BilateralState CoupledGameSub Bool Bool) : Prop :=
  st.sub.visOk = true ∧ st.qA = true ∧ st.qB = true

def concreteSafeStart : BilateralState CoupledGameSub Bool Bool :=
  { sub := { visOk := true, coupledOk := true }
    qA := true
    qB := true
    cadenceA := 0
    cadenceB := 0
    reserve := 6 }

def concreteHazardStart : BilateralState CoupledGameSub Bool Bool :=
  { sub := { visOk := true, coupledOk := false }
    qA := true
    qB := true
    cadenceA := 0
    cadenceB := 0
    reserve := 6 }

def concreteSkewedHazardStart : BilateralState CoupledGameSub Bool Bool :=
  { sub := { visOk := true, coupledOk := false }
    qA := true
    qB := false
    cadenceA := 1
    cadenceB := 1
    reserve := 6 }

theorem concreteCaptureSet_step_closed :
    Closed concreteBlindDynamics.blindRel concreteCaptureSet := by
  intro st ⟨hv, hA, hB, hCA, hCB⟩ st' ⟨_, hStep⟩
  subst hStep
  refine ⟨hv, ?_, ?_, rfl, rfl⟩
  · show (st.sub.visOk && (st.qA || st.qB)) = true
    rw [hv, hA, hB]
    rfl
  · show (st.sub.visOk && (st.qA || st.qB)) = true
    rw [hv, hA, hB]
    rfl

theorem concreteCaptureSet_coarse_closed :
    Closed (BilateralCoarseAgree concreteBlindDynamics.vis) concreteCaptureSet := by
  intro st₁ h₁ st₂ ⟨hv, hA, hB, hCA, hCB, _⟩
  exact ⟨hv.symm.trans h₁.1, hA.symm.trans h₁.2.1, hB.symm.trans h₁.2.2.1,
    hCA.symm.trans h₁.2.2.2.1, hCB.symm.trans h₁.2.2.2.2⟩

/-- Co-adaptation from asymmetric initial beliefs `(qA = true, qB = false)` locks into
`concreteCaptureSet` in a single step and stays in `Modal.Gfp` forever. -/
theorem concrete_coadaptation_locks_in_one_step :
    concreteCaptureSet (concreteBlindDynamics.stepState concreteSkewedHazardStart) ∧
    Gfp (guardBoxOp concreteBlindDynamics.blindRel concreteCoarseGuard)
      (concreteBlindDynamics.stepState concreteSkewedHazardStart) := by
  have hCap : concreteCaptureSet (concreteBlindDynamics.stepState concreteSkewedHazardStart) :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hPost : PostFixed (guardBoxOp concreteBlindDynamics.blindRel concreteCoarseGuard)
      concreteCaptureSet :=
    (postFixed_guardBoxOp_iff concreteBlindDynamics.blindRel concreteCoarseGuard
      concreteCaptureSet).mpr
      ⟨fun _ ⟨hv, hA, hB, _, _⟩ => ⟨hv, hA, hB⟩, concreteCaptureSet_step_closed⟩
  exact ⟨hCap, gfp_greatest hPost _ hCap⟩

/-- Explicit inhabited witness of `bilateral_mutual_capture_closed_gfp`. -/
theorem concrete_bilateral_capture_witness :
    BilateralMutualCaptureWitness concreteBlindDynamics concreteCaptureSet concreteCoarseGuard
      concreteSafeStart concreteHazardStart := by
  apply bilateral_mutual_capture_closed_gfp concreteBlindDynamics concreteCaptureSet concreteCoarseGuard
    concreteCaptureSet_step_closed concreteCaptureSet_coarse_closed
  · intro _ ⟨hv, hA, hB, _, _⟩
    exact ⟨hv, hA, hB⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨rfl, rfl⟩, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 4))⟩
  · intro ⟨⟨_, hCoupled⟩, _⟩
    exact Bool.noConfusion hCoupled

/-! ## Section 2: Asymmetric Grounded Open Channel vs. Probe Arms-Race Escalation -/

/-- Asymmetric grounded open channel layered over a bilateral dynamics: observer `A` maintains an
unaliased readout `groundRead : Sub → G` and updates along `openStep` without needing `B` to
initiate grounding. -/
structure GroundedOpenChannel (Sub QA QB Vis G : Type) where
  base : BilateralBlindDynamics Sub QA QB Vis
  groundRead : Sub → G
  openStep : BilateralState Sub QA QB → BilateralState Sub QA QB

/-- Refined indistinguishability relation incorporating observer `A`'s grounded readout. -/
def GroundedOpenChannel.openAgree {Sub QA QB Vis G : Type}
    (OC : GroundedOpenChannel Sub QA QB Vis G)
    (st₁ st₂ : BilateralState Sub QA QB) : Prop :=
  BilateralCoarseAgree OC.base.vis st₁ st₂ ∧ OC.groundRead st₁.sub = OC.groundRead st₂.sub

/-- Deterministic `Generative.Process` driven by `OC.openStep`. -/
def GroundedOpenChannel.openProc {Sub QA QB Vis G : Type}
    (OC : GroundedOpenChannel Sub QA QB Vis G) : Process (BilateralState Sub QA QB) Unit :=
  detProcess OC.openStep

/-- Unlabeled step relation of `OC.openProc`. -/
def GroundedOpenChannel.openRel {Sub QA QB Vis G : Type}
    (OC : GroundedOpenChannel Sub QA QB Vis G) :
    BilateralState Sub QA QB → BilateralState Sub QA QB → Prop :=
  procStepRel OC.openProc

/-- Named witness structure packaging asymmetric open-channel escape from blind capture together
with eternal `Modal.Gfp` viability and two-node dissipative load balance. -/
structure OpenChannelEscapeWitness {Sub QA QB Vis G YA YB : Type}
    (OC : GroundedOpenChannel Sub QA QB Vis G)
    (ViableBand : BilateralState Sub QA QB → Prop)
    (compA : DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale Nat Nat YA)
    (compB : DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale Nat Nat YB)
    (Allowed : (Nat × Nat) → (Nat × Nat) → Prop) (R : Nat)
    (stSafe stHazard stOpenInit : BilateralState Sub QA QB) : Prop where
  coarseCertPreservedUnderOpen :
    ∀ cert : BilateralState Sub QA QB → Prop,
      Closed (BilateralCoarseAgree OC.base.vis) cert → Closed OC.openAgree cert
  noCoarseClosedExactViableCert :
    ¬ ∃ cert : BilateralState Sub QA QB → Prop,
      Closed (BilateralCoarseAgree OC.base.vis) cert ∧
      ∀ st, cert st ↔ OC.base.trueViable st
  openSeparatesSafeHazard : ¬ OC.openAgree stSafe stHazard
  openStrictlyRefinesCoarse :
    ∃ x y, BilateralCoarseAgree OC.base.vis x y ∧ ¬ OC.openAgree x y
  bandStepClosed : Closed OC.openRel ViableBand
  openGfpViable : Gfp (guardBoxOp OC.openRel OC.base.trueViable) stOpenInit
  openKernelViable : Kernel OC.openProc OC.base.trueViable stOpenInit
  openIterViable : ∀ t : Nat, OC.base.trueViable (iterMap OC.openStep t stOpenInit)
  dissipativeClosed :
    Closed ((coupledPair compA compB).allowedStepRel Allowed)
      (fun p => compA.storage p.1 + compB.storage p.2 ≤ R)
  dissipativeGfp :
    ∀ x₁ x₂, compA.storage x₁ + compB.storage x₂ ≤ R →
      Gfp (guardBoxOp ((coupledPair compA compB).allowedStepRel Allowed)
        (fun p => compA.storage p.1 + compB.storage p.2 ≤ R)) (x₁, x₂)

/-- Constructive theorem proving that an asymmetric grounded open channel strictly refines coarse
indistinguishability, breaks blind capture, certifies eternal `Modal.Gfp` viability, and preserves
two-node dissipative balance (`cyclic_pair_dissipative_invariant`). -/
theorem open_channel_escapes_capture {Sub QA QB Vis G YA YB : Type}
    (OC : GroundedOpenChannel Sub QA QB Vis G)
    (ViableBand : BilateralState Sub QA QB → Prop)
    (compA : DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale Nat Nat YA)
    (compB : DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale Nat Nat YB)
    (Allowed : (Nat × Nat) → (Nat × Nat) → Prop) (R : Nat)
    {stSafe stHazard stOpenInit : BilateralState Sub QA QB}
    (hSplit : BilateralCoarseAgree OC.base.vis stSafe stHazard)
    (hSafeViab : OC.base.trueViable stSafe)
    (hHazUnviab : ¬ OC.base.trueViable stHazard)
    (hOpenCert : ∃ cert : BilateralState Sub QA QB → Prop,
      Closed OC.openAgree cert ∧ ∀ st, cert st ↔ OC.base.trueViable st)
    (hWithin : ∀ st, ViableBand st → OC.base.trueViable st)
    (hStepPres : ∀ st, ViableBand st → ViableBand (OC.openStep st))
    (hInitBand : ViableBand stOpenInit)
    (hCyclicNeutral : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      compA.inRate u₁ (compA.out x₁ u₁) + compB.inRate u₂ (compB.out x₂ u₂) ≤
      compA.outRate u₁ (compA.out x₁ u₁) + compB.outRate u₂ (compB.out x₂ u₂)) :
    OpenChannelEscapeWitness OC ViableBand compA compB Allowed R stSafe stHazard stOpenInit := by
  have hRef : ∀ x y, OC.openAgree x y → BilateralCoarseAgree OC.base.vis x y :=
    fun _ _ h => h.1
  have hWid := widening_refines_separates (AgreeCoarse := BilateralCoarseAgree OC.base.vis)
    (AgreeWide := OC.openAgree) (PropU := OC.base.trueViable)
    hRef hSplit hSafeViab hHazUnviab hOpenCert
  have hBandClosed : Closed OC.openRel ViableBand := by
    intro st hst st' ⟨_, hStep⟩
    subst hStep
    exact hStepPres st hst
  have hPost : PostFixed (guardBoxOp OC.openRel OC.base.trueViable) ViableBand :=
    (postFixed_guardBoxOp_iff OC.openRel OC.base.trueViable ViableBand).mpr ⟨hWithin, hBandClosed⟩
  have hGfp : Gfp (guardBoxOp OC.openRel OC.base.trueViable) stOpenInit :=
    gfp_greatest hPost stOpenInit hInitBand
  have hKer : Kernel OC.openProc OC.base.trueViable stOpenInit :=
    (kernel_iff_gfp (P := OC.openProc) (guard := OC.base.trueViable) (s := stOpenInit)).mpr hGfp
  have hIter : ∀ t : Nat, OC.base.trueViable (iterMap OC.openStep t stOpenInit) :=
    (kernel_detProcess_iff_iterMap OC.openStep OC.base.trueViable stOpenInit).mp hKer
  have hDiss := cyclic_pair_dissipative_invariant compA compB Allowed R hCyclicNeutral
  exact {
    coarseCertPreservedUnderOpen := hWid.1
    noCoarseClosedExactViableCert := hWid.2.1
    openSeparatesSafeHazard := hWid.2.2.1
    openStrictlyRefinesCoarse := hWid.2.2.2
    bandStepClosed := hBandClosed
    openGfpViable := hGfp
    openKernelViable := hKer
    openIterViable := hIter
    dissipativeClosed := hDiss.1
    dissipativeGfp := hDiss.2.1
  }

/-! ### Probe Arms-Race Escalation & Constructive Finite-Step Collapse -/

/-- Bilateral probe arms-race escalation regime with positive reserve `floor`, substrate `inflow`,
baseline draw `baseDraw`, counter-probing escalation step `step`, and floored reserve update. -/
structure ArmsRaceRegime (Sub QA QB : Type) where
  floor : Nat
  floorPos : 1 ≤ floor
  inflow : Nat
  baseDraw : Nat
  viableSub : Sub → Prop
  step : BilateralState Sub QA QB → BilateralState Sub QA QB
  drawOf : BilateralState Sub QA QB → Nat
  drawLower : ∀ st, baseDraw + st.cadenceA + st.cadenceB ≤ drawOf st
  reserveLaw : ∀ st, (step st).reserve = flooredUpdate floor inflow (drawOf st) st.reserve
  escalates : ∀ st,
    (inflow + 1 ≤ baseDraw + (step st).cadenceA + (step st).cadenceB) ∨
    (st.cadenceA + st.cadenceB + 1 ≤ (step st).cadenceA + (step st).cadenceB)
  persistsExcess : ∀ st,
    inflow + 1 ≤ baseDraw + st.cadenceA + st.cadenceB →
    inflow + 1 ≤ baseDraw + (step st).cadenceA + (step st).cadenceB

def ArmsRaceRegime.proc {Sub QA QB : Type} (AR : ArmsRaceRegime Sub QA QB) :
    Process (BilateralState Sub QA QB) Unit :=
  detProcess AR.step

def ArmsRaceRegime.rel {Sub QA QB : Type} (AR : ArmsRaceRegime Sub QA QB) :
    BilateralState Sub QA QB → BilateralState Sub QA QB → Prop :=
  procStepRel AR.proc

def ArmsRaceRegime.viable {Sub QA QB : Type} (AR : ArmsRaceRegime Sub QA QB)
    (st : BilateralState Sub QA QB) : Prop :=
  AR.floor ≤ st.reserve ∧ AR.viableSub st.sub

/-- Composition of tail-recursive `iterMap` counts. -/
theorem iterMap_add_apply {S : Type} (g : S → S) :
    ∀ (a b : Nat) (x : S), iterMap g a (iterMap g b x) = iterMap g (a + b) x
  | a, 0, x => congrArg (fun k => iterMap g k x) (Nat.add_zero a).symm
  | a, b + 1, x =>
    (iterMap_add_apply g a b (g x)).trans
      (congrArg (fun k => iterMap g k x) (Nat.add_succ a b).symm)

/-- When `1 ≤ floor ≤ reserve` and `inflow + 1 ≤ draw`, one `flooredUpdate` step strictly lowers
`reserve` by at least `1` (`0` axioms). -/
theorem flooredUpdate_strictly_decreases {floor inflow draw reserve : Nat}
    (hFloorPos : 1 ≤ floor) (hGeFloor : floor ≤ reserve) (hExcess : inflow + 1 ≤ draw) :
    flooredUpdate floor inflow draw reserve + 1 ≤ reserve := by
  have hPos : 1 ≤ reserve := Nat.le_trans hFloorPos hGeFloor
  have hBle : Nat.ble floor reserve = true :=
    (Becoming.CoreHelpers.natBle_true_iff floor reserve).mpr hGeFloor
  have hUnf : flooredUpdate floor inflow draw reserve = (reserve + inflow) - draw := by
    unfold flooredUpdate
    rw [hBle]
  rw [hUnf]
  cases reserve with
  | zero => exact False.elim (Nat.not_succ_le_self 0 hPos)
  | succ k =>
    have h1 : k + 1 + inflow = k + (inflow + 1) :=
      (Nat.add_assoc k 1 inflow).trans (congrArg (k + ·) (Nat.add_comm 1 inflow))
    have h2 : k + 1 + inflow ≤ draw + k :=
      Nat.le_trans (Nat.le_of_eq h1)
        (Nat.le_trans (Nat.add_le_add_left hExcess k) (Nat.le_of_eq (Nat.add_comm k draw)))
    exact Nat.succ_le_succ (Naturals.sub_le_of_le_add h2)

/-- Once counter-probing draw exceeds `inflow`, it stays in excess for all future iterates. -/
theorem armsRace_excess_persists {Sub QA QB : Type} (AR : ArmsRaceRegime Sub QA QB) :
    ∀ (k : Nat) (st : BilateralState Sub QA QB),
      AR.inflow + 1 ≤ AR.baseDraw + st.cadenceA + st.cadenceB →
      AR.inflow + 1 ≤ AR.baseDraw + (iterMap AR.step k st).cadenceA +
        (iterMap AR.step k st).cadenceB
  | 0, _, hEx => hEx
  | k + 1, st, hEx =>
    armsRace_excess_persists AR k (AR.step st) (AR.persistsExcess st hEx)

/-- Either counter-probing has already crossed `inflow + 1`, or total cadence grows by `k`. -/
theorem armsRace_cadence_or_excess {Sub QA QB : Type} (AR : ArmsRaceRegime Sub QA QB) :
    ∀ (k : Nat) (st : BilateralState Sub QA QB),
      (AR.inflow + 1 ≤ AR.baseDraw + (iterMap AR.step k st).cadenceA +
        (iterMap AR.step k st).cadenceB) ∨
      (st.cadenceA + st.cadenceB + k ≤
        (iterMap AR.step k st).cadenceA + (iterMap AR.step k st).cadenceB)
  | 0, st => Or.inr (Nat.le_refl (st.cadenceA + st.cadenceB))
  | k + 1, st => by
    cases AR.escalates st with
    | inl hCross =>
      exact Or.inl (armsRace_excess_persists AR k (AR.step st) hCross)
    | inr hInc =>
      cases armsRace_cadence_or_excess AR k (AR.step st) with
      | inl hEx => exact Or.inl hEx
      | inr hGrow =>
        have hSum : st.cadenceA + st.cadenceB + (k + 1) =
            (st.cadenceA + st.cadenceB + 1) + k := by
          rw [Nat.add_comm k 1, ← Nat.add_assoc]
        exact Or.inr (hSum ▸ Nat.le_trans (Nat.add_le_add_right hInc k) hGrow)

/-- Within `inflow + 1` escalation steps, counter-probing draw strictly exceeds `inflow` forever. -/
theorem armsRace_reaches_persistent_excess {Sub QA QB : Type} (AR : ArmsRaceRegime Sub QA QB)
    (st : BilateralState Sub QA QB) :
    ∀ m : Nat,
      AR.inflow + 1 ≤ AR.drawOf (iterMap AR.step m (iterMap AR.step (AR.inflow + 1) st)) := by
  have hAt : AR.inflow + 1 ≤
      AR.baseDraw + (iterMap AR.step (AR.inflow + 1) st).cadenceA +
        (iterMap AR.step (AR.inflow + 1) st).cadenceB := by
    cases armsRace_cadence_or_excess AR (AR.inflow + 1) st with
    | inl hEx => exact hEx
    | inr hGrow =>
      have hLe1 : AR.inflow + 1 ≤ st.cadenceA + st.cadenceB + (AR.inflow + 1) :=
        Nat.le_add_left (AR.inflow + 1) (st.cadenceA + st.cadenceB)
      have hLe2 : (iterMap AR.step (AR.inflow + 1) st).cadenceA +
          (iterMap AR.step (AR.inflow + 1) st).cadenceB ≤
          AR.baseDraw + (iterMap AR.step (AR.inflow + 1) st).cadenceA +
            (iterMap AR.step (AR.inflow + 1) st).cadenceB := by
        rw [Nat.add_assoc]
        exact Nat.le_add_left _ AR.baseDraw
      exact Nat.le_trans hLe1 (Nat.le_trans hGrow hLe2)
  intro m
  have hBase := armsRace_excess_persists AR m (iterMap AR.step (AR.inflow + 1) st) hAt
  exact Nat.le_trans hBase (AR.drawLower _)

/-- Constructive finite-step drain once draw permanently exceeds inflow (zero classical choice). -/
theorem armsRace_excess_drains_constructively {Sub QA QB : Type} (AR : ArmsRaceRegime Sub QA QB) :
    ∀ (n : Nat) (st : BilateralState Sub QA QB),
      st.reserve ≤ n →
      (∀ m : Nat, AR.inflow + 1 ≤ AR.drawOf (iterMap AR.step m st)) →
      ∃ t : Nat, t ≤ n + 1 ∧ (iterMap AR.step t st).reserve < AR.floor
  | 0, st, hLe, _ =>
    ⟨0, Nat.zero_le 1, Nat.lt_of_le_of_lt hLe AR.floorPos⟩
  | n + 1, st, hLe, hEx =>
    match Nat.decLe AR.floor st.reserve with
    | isFalse hLt =>
      ⟨0, Nat.zero_le (n + 2), Nat.gt_of_not_le hLt⟩
    | isTrue hGe =>
      have hDec : (AR.step st).reserve + 1 ≤ st.reserve := by
        rw [AR.reserveLaw st]
        exact flooredUpdate_strictly_decreases AR.floorPos hGe (hEx 0)
      have hNextLe : (AR.step st).reserve ≤ n :=
        Nat.le_of_succ_le_succ (Nat.le_trans hDec hLe)
      match armsRace_excess_drains_constructively AR n (AR.step st) hNextLe
          (fun m => hEx (m + 1)) with
      | ⟨t, htLe, htLt⟩ =>
        ⟨t + 1, Nat.succ_le_succ htLe, htLt⟩

/-- **Finite-Step Arms-Race Collapse Theorem (`arms_race_escalation_drains_reserve`, `0` axioms):**
In any `ArmsRaceRegime`, starting from any state `st`, counter-probing escalation outruns substrate
inflow and constructively collapses `reserve` strictly below `floor` in finite steps `T`, refuting
both `Viability.Kernel` and `Modal.Gfp`. -/
theorem arms_race_escalation_drains_reserve {Sub QA QB : Type}
    (AR : ArmsRaceRegime Sub QA QB) (st : BilateralState Sub QA QB) :
    (∃ T : Nat, (iterMap AR.step T st).reserve < AR.floor) ∧
    ¬ Kernel AR.proc AR.viable st ∧
    ¬ Gfp (guardBoxOp AR.rel AR.viable) st := by
  let stMid := iterMap AR.step (AR.inflow + 1) st
  have hEx := armsRace_reaches_persistent_excess AR st
  obtain ⟨t, _, htLt⟩ :=
    armsRace_excess_drains_constructively AR stMid.reserve stMid (Nat.le_refl stMid.reserve) hEx
  have hCollapse : ∃ T : Nat, (iterMap AR.step T st).reserve < AR.floor := by
    refine ⟨t + (AR.inflow + 1), ?_⟩
    rw [← iterMap_add_apply AR.step t (AR.inflow + 1) st]
    exact htLt
  have hNotKer : ¬ Kernel AR.proc AR.viable st := by
    intro hKer
    obtain ⟨T, hTLt⟩ := hCollapse
    have hV : AR.viable (iterMap AR.step T st) :=
      (kernel_detProcess_iff_iterMap AR.step AR.viable st).mp hKer T
    exact Nat.not_le_of_gt hTLt hV.1
  have hNotGfp : ¬ Gfp (guardBoxOp AR.rel AR.viable) st := by
    intro hGfp
    exact hNotKer ((kernel_iff_gfp (P := AR.proc) (guard := AR.viable) (s := st)).mpr hGfp)
  exact ⟨hCollapse, hNotKer, hNotGfp⟩

/-- Named witness structure contrasting asymmetric grounded open-channel escape + viability against
bilateral probe arms-race collapse in finite steps. -/
structure BilateralContrastWitness {Sub QA QB Vis G YA YB : Type}
    (OC : GroundedOpenChannel Sub QA QB Vis G)
    (AR : ArmsRaceRegime Sub QA QB)
    (ViableBand : BilateralState Sub QA QB → Prop)
    (compA : DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale Nat Nat YA)
    (compB : DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale Nat Nat YB)
    (Allowed : (Nat × Nat) → (Nat × Nat) → Prop) (R : Nat)
    (stSafe stHazard stInit : BilateralState Sub QA QB) : Prop where
  openEscape : OpenChannelEscapeWitness OC ViableBand compA compB Allowed R stSafe stHazard stInit
  armsRaceCollapsesInFiniteSteps : ∃ T : Nat, (iterMap AR.step T stInit).reserve < AR.floor
  armsRaceRefutesKernel : ¬ Kernel AR.proc AR.viable stInit
  armsRaceRefutesGfp : ¬ Gfp (guardBoxOp AR.rel AR.viable) stInit

/-- **Theorem 2 (`open_channel_escapes_capture_vs_arms_race_drains_reserve`, `0` axioms):**
Proves exact constructive conditions under which an asymmetric grounded open channel breaks mutual
blind capture and preserves eternal `Modal.Gfp` viability + two-node dissipative balance,
contrasted directly with an escalating probe arms-race regime where counter-probing draw outruns
substrate inflow and collapses reserve below `floor` in finite steps. -/
theorem open_channel_escapes_capture_vs_arms_race_drains_reserve {Sub QA QB Vis G YA YB : Type}
    (OC : GroundedOpenChannel Sub QA QB Vis G)
    (AR : ArmsRaceRegime Sub QA QB)
    (ViableBand : BilateralState Sub QA QB → Prop)
    (compA : DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale Nat Nat YA)
    (compB : DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale Nat Nat YB)
    (Allowed : (Nat × Nat) → (Nat × Nat) → Prop) (R : Nat)
    {stSafe stHazard stInit : BilateralState Sub QA QB}
    (hSplit : BilateralCoarseAgree OC.base.vis stSafe stHazard)
    (hSafeViab : OC.base.trueViable stSafe)
    (hHazUnviab : ¬ OC.base.trueViable stHazard)
    (hOpenCert : ∃ cert : BilateralState Sub QA QB → Prop,
      Closed OC.openAgree cert ∧ ∀ st, cert st ↔ OC.base.trueViable st)
    (hWithin : ∀ st, ViableBand st → OC.base.trueViable st)
    (hStepPres : ∀ st, ViableBand st → ViableBand (OC.openStep st))
    (hInitBand : ViableBand stInit)
    (hCyclicNeutral : ∀ x₁ x₂ u₁ u₂, Allowed (x₁, x₂) (u₁, u₂) →
      compA.inRate u₁ (compA.out x₁ u₁) + compB.inRate u₂ (compB.out x₂ u₂) ≤
      compA.outRate u₁ (compA.out x₁ u₁) + compB.outRate u₂ (compB.out x₂ u₂)) :
    BilateralContrastWitness OC AR ViableBand compA compB Allowed R stSafe stHazard stInit := by
  have hEsc := open_channel_escapes_capture OC ViableBand compA compB Allowed R
    hSplit hSafeViab hHazUnviab hOpenCert hWithin hStepPres hInitBand hCyclicNeutral
  have hArm := arms_race_escalation_drains_reserve AR stInit
  exact {
    openEscape := hEsc
    armsRaceCollapsesInFiniteSteps := hArm.1
    armsRaceRefutesKernel := hArm.2.1
    armsRaceRefutesGfp := hArm.2.2
  }

/-! ## Section 3: Explicit Inhabited Concrete Contrast Witness -/

/-- Asymmetric grounded open-channel step on `CoupledGameSub`:
observer `A` reads `st.sub.coupledOk` directly (`probeDrawA = 1`, `cadenceB = 0`, total draw
`3 ≤ 4 = inflow`), repairs `coupledOk := true` when needed while preserving `visOk`, and maintains
`reserve` above `floor = 2` (`(r + 4) - 3 = r + 1` above `floor`). -/
def concreteOpenStep (st : BilateralState CoupledGameSub Bool Bool) :
    BilateralState CoupledGameSub Bool Bool :=
  let repairedSub : CoupledGameSub :=
    { visOk := st.sub.visOk, coupledOk := true }
  { sub := repairedSub
    qA := st.sub.visOk && st.sub.coupledOk
    qB := st.qB
    cadenceA := 1
    cadenceB := 0
    reserve := flooredUpdate 2 (cond st.sub.visOk 4 0) 3 st.reserve }

/-- Grounded open-channel instance over `concreteBlindDynamics`. -/
def concreteOpenChannel : GroundedOpenChannel CoupledGameSub Bool Bool Bool Bool where
  base := concreteBlindDynamics
  groundRead s := s.coupledOk
  openStep := concreteOpenStep

/-- Concrete viable invariant band for the asymmetric grounded open channel: `visOk = true`,
`coupledOk = true`, and `2 ≤ reserve`. -/
def concreteOpenViableBand (st : BilateralState CoupledGameSub Bool Bool) : Prop :=
  st.sub.visOk = true ∧ st.sub.coupledOk = true ∧ 2 ≤ st.reserve

/-- Concrete bilateral counter-probing escalation step (`floor = 2`, `inflow = 4`, `baseDraw = 2`):
`A` counter-probes `B` with `cadenceB + 1` and `B` counter-probes `A` with `cadenceA + 1`. -/
def concreteArmsRaceStep (st : BilateralState CoupledGameSub Bool Bool) :
    BilateralState CoupledGameSub Bool Bool :=
  { sub := st.sub
    qA := st.qA
    qB := st.qB
    cadenceA := st.cadenceB + 1
    cadenceB := st.cadenceA + 1
    reserve := flooredUpdate 2 4 (2 + st.cadenceA + st.cadenceB) st.reserve }

def concreteArmsRaceRegime : ArmsRaceRegime CoupledGameSub Bool Bool where
  floor := 2
  floorPos := Nat.succ_le_succ (Nat.zero_le 1)
  inflow := 4
  baseDraw := 2
  viableSub s := s.visOk = true ∧ s.coupledOk = true
  step := concreteArmsRaceStep
  drawOf st := 2 + st.cadenceA + st.cadenceB
  drawLower _ := Nat.le_refl _
  reserveLaw _ := rfl
  escalates st := by
    right
    show st.cadenceA + st.cadenceB + 1 ≤ (st.cadenceB + 1) + (st.cadenceA + 1)
    have h1 : st.cadenceA + st.cadenceB + 1 = st.cadenceB + st.cadenceA + 1 :=
      congrArg (· + 1) (Nat.add_comm st.cadenceA st.cadenceB)
    exact h1 ▸ (by
      show st.cadenceB + st.cadenceA + 1 ≤ (st.cadenceB + 1) + (st.cadenceA + 1)
      have hStep1 : st.cadenceB + st.cadenceA + 1 ≤ st.cadenceB + (st.cadenceA + 1) + 1 :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right st.cadenceA 1) st.cadenceB) 1
      have hStep2 : st.cadenceB + (st.cadenceA + 1) + 1 ≤ (st.cadenceB + 1) + (st.cadenceA + 1) := by
        rw [Nat.add_assoc, Nat.add_comm (st.cadenceA + 1) 1, ← Nat.add_assoc]
        exact Nat.le_refl _
      exact Nat.le_trans hStep1 hStep2)
  persistsExcess st hEx := by
    have h1 : st.cadenceA + st.cadenceB ≤ (st.cadenceB + 1) + (st.cadenceA + 1) := by
      rw [Nat.add_comm st.cadenceA st.cadenceB]
      exact Nat.add_le_add (Nat.le_add_right st.cadenceB 1) (Nat.le_add_right st.cadenceA 1)
    show 4 + 1 ≤ 2 + (st.cadenceB + 1) + (st.cadenceA + 1)
    rw [Nat.add_assoc 2]
    exact Nat.le_trans hEx (by rw [Nat.add_assoc 2]; exact Nat.add_le_add_left h1 2)

/-- Dissipative probe-backlog component (`inRate = u`, `outRate = natMin 2 (x + u)`). -/
def concreteProbeLoadCompA :
    DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale Nat Nat (Nat × Nat) :=
  DiscreteDissipative.ofDet (fun x u => (x + u) - 2) (fun x u => (x, u)) (fun x => x)
    (fun u _ => u) (fun _ y => CoreHelpers.natMin 2 (y.1 + y.2))
    (fun x u => by
      cases Nat.decLe 2 (x + u) with
      | isTrue hGe =>
        show (x + u) - 2 + CoreHelpers.natMin 2 (x + u) ≤ x + u
        rw [CoreHelpers.natMin_eq_left hGe]
        exact Nat.le_of_eq (Naturals.sub_add_cancel hGe)
      | isFalse hNot =>
        have hLt : x + u ≤ 2 := Nat.le_of_lt (Nat.gt_of_not_le hNot)
        have hSub : (x + u) - 2 = 0 := sub_eq_zero_of_le hLt
        show (x + u) - 2 + CoreHelpers.natMin 2 (x + u) ≤ x + u
        rw [hSub, Nat.zero_add, CoreHelpers.natMin_eq_right hLt]
        exact Nat.le_refl (x + u))

/-- Dissipative probe-backlog component for observer `B`. -/
def concreteProbeLoadCompB :
    DiscreteDissipative Nat Becoming.Kernel.DissipativeOpen.natOrderedScale Nat Nat (Nat × Nat) :=
  concreteProbeLoadCompA

/-- Coupling predicate encoding per-observer bounded probe cadence (`u₁ ≤ 2 ∧ u₂ ≤ 2`, keeping
total cadence `u₁ + u₂ ≤ 4 = inflow`; the asymmetric open channel runs at `(1, 0)`). -/
def concreteOpenLoadAllowed (_ : Nat × Nat) (u : Nat × Nat) : Prop :=
  u.1 ≤ 2 ∧ u.2 ≤ 2

/-- `concreteOpenChannel.openAgree` preserves `trueViable`. -/
theorem concreteOpenChannel_preserves_trueViable :
    Closed concreteOpenChannel.openAgree concreteBlindDynamics.trueViable := by
  intro st₁ ⟨⟨hv₁, hc₁⟩, hRes₁⟩ st₂ ⟨⟨hv₂, _, _, _, _, hR⟩, hG⟩
  exact ⟨⟨hv₂.symm.trans hv₁, hG.symm.trans hc₁⟩, hR ▸ hRes₁⟩

/-- `concreteOpenStep` preserves `concreteOpenViableBand`. -/
theorem concreteOpenViableBand_step_preserves
    {st : BilateralState CoupledGameSub Bool Bool}
    (hBand : concreteOpenViableBand st) :
    concreteOpenViableBand (concreteOpenStep st) := by
  have ⟨hv, _, hr⟩ := hBand
  refine ⟨hv, rfl, ?_⟩
  have hBle : Nat.ble 2 st.reserve = true :=
    (Becoming.CoreHelpers.natBle_true_iff 2 st.reserve).mpr hr
  show 2 ≤ flooredUpdate 2 (cond st.sub.visOk 4 0) 3 st.reserve
  unfold flooredUpdate
  rw [hv, hBle]
  change 2 ≤ (st.reserve + 4) - 3
  have hAdd : 2 + 3 ≤ st.reserve + 4 :=
    Nat.add_le_add hr (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))))
  exact Nat.le_trans (Nat.le_of_eq (Naturals.add_sub_cancel 2 3).symm)
    (Nat.sub_le_sub_right hAdd 3)

/-- Explicit inhabited contrast witness showing:
- asymmetric grounded open channel (`concreteOpenChannel`) breaks blind capture and keeps
  `concreteSafeStart` eternally viable (`Modal.Gfp`, `Kernel`, `cyclic_pair_dissipative_invariant`),
- whereas counter-probing escalation (`concreteArmsRaceRegime`) collapses reserve from `6` to `0 < 2`
  at explicit finite step `T = 5`. -/
theorem concrete_bilateral_contrast_witness :
    BilateralContrastWitness concreteOpenChannel concreteArmsRaceRegime concreteOpenViableBand
      concreteProbeLoadCompA concreteProbeLoadCompB concreteOpenLoadAllowed 0
      concreteSafeStart concreteHazardStart concreteSafeStart ∧
    (iterMap concreteArmsRaceRegime.step 5 concreteSafeStart).reserve = 0 ∧
    (iterMap concreteArmsRaceRegime.step 5 concreteSafeStart).reserve < concreteArmsRaceRegime.floor := by
  have hContrast :
      BilateralContrastWitness concreteOpenChannel concreteArmsRaceRegime concreteOpenViableBand
        concreteProbeLoadCompA concreteProbeLoadCompB concreteOpenLoadAllowed 0
        concreteSafeStart concreteHazardStart concreteSafeStart := by
    apply open_channel_escapes_capture_vs_arms_race_drains_reserve
      concreteOpenChannel concreteArmsRaceRegime concreteOpenViableBand
      concreteProbeLoadCompA concreteProbeLoadCompB concreteOpenLoadAllowed 0
      (stSafe := concreteSafeStart) (stHazard := concreteHazardStart) (stInit := concreteSafeStart)
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨⟨rfl, rfl⟩, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 4))⟩
    · intro ⟨⟨_, hCoupled⟩, _⟩
      exact Bool.noConfusion hCoupled
    · exact ⟨concreteBlindDynamics.trueViable, concreteOpenChannel_preserves_trueViable,
        fun _ => Iff.rfl⟩
    · intro st ⟨hv, hc, hr⟩
      exact ⟨⟨hv, hc⟩, hr⟩
    · exact fun _ => concreteOpenViableBand_step_preserves
    · exact ⟨rfl, rfl, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 4))⟩
    · intro x₁ x₂ u₁ u₂ ⟨hu₁, hu₂⟩
      exact Nat.add_le_add
        (CoreHelpers.le_natMin hu₁ (Nat.le_add_left u₁ x₁))
        (CoreHelpers.le_natMin hu₂ (Nat.le_add_left u₂ x₂))
  exact ⟨hContrast, rfl, by decide⟩

/-- Even starting from the masked hazard state `concreteHazardStart`, one asymmetric open-channel
step repairs `coupledOk := true`, breaks out of `concreteCaptureSet`, and enters eternal
`Modal.Gfp` viability. -/
theorem concrete_open_repairs_hazard_into_viable_band :
    ¬ concreteCaptureSet (concreteOpenChannel.openStep concreteHazardStart) ∧
    concreteOpenViableBand (concreteOpenChannel.openStep concreteHazardStart) ∧
    Gfp (guardBoxOp concreteOpenChannel.openRel concreteBlindDynamics.trueViable)
      (concreteOpenChannel.openStep concreteHazardStart) := by
  have hNotCap : ¬ concreteCaptureSet (concreteOpenChannel.openStep concreteHazardStart) := by
    intro ⟨_, hA, _, _, _⟩
    exact Bool.noConfusion hA
  have hBand : concreteOpenViableBand (concreteOpenChannel.openStep concreteHazardStart) :=
    ⟨rfl, rfl, Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 5))⟩
  have hBandClosed : Closed concreteOpenChannel.openRel concreteOpenViableBand := by
    intro st hst st' ⟨_, hStep⟩
    subst hStep
    exact concreteOpenViableBand_step_preserves hst
  have hPost : PostFixed (guardBoxOp concreteOpenChannel.openRel concreteBlindDynamics.trueViable)
      concreteOpenViableBand :=
    (postFixed_guardBoxOp_iff concreteOpenChannel.openRel concreteBlindDynamics.trueViable
      concreteOpenViableBand).mpr ⟨fun _ ⟨hv, hc, hr⟩ => ⟨⟨hv, hc⟩, hr⟩, hBandClosed⟩
  exact ⟨hNotCap, hBand, gfp_greatest hPost _ hBand⟩

end ReflexiveEpistemicGame.BilateralAdaptiveEquilibrium
