import Dao.Core.Communication.CrossModelTransfer
import Dao.Core.Dissipation.TimeEnvelope
import Dao.Core.Dissipation.MarginTransfer

set_option genInjectivity false

/-!
# Cross-Model Resource/Time Dominance & Pre-Outcome Control-Policy Transport (`Dao.Core.Communication.CrossModelResourceControl`)

Strict `#[]` zero-axiom (`Init` + `Dao.Core.*` ONLY, zero `.injEq` `propext`, zero `Classical`,
zero `sorry`) formalization closing the two cross-model obligations from the V5 blueprint
(`docs/design/nature-of-wen/26-blueprint-v5-final.zh.md` §2.3):

## Part I — Class 1 (`□ Safe`) Cross-System Resource & Time Dominance
* `durationTimedProcess` & `unitDurationTimedKernelIff` (bridging `TimeEnvelope.timedProcess`
  to variable step durations),
* `TimedEnvelopeBackwardSim` & `crossModelTimeEnvelopeTransfersBoxSafe`,
* `MarginDominanceBackwardSim` & `crossModelMarginDominanceTransfersBoxSafe` (plus
  `crossModelMarginFloorTransfersBoxSafe`, `crossModelMarginPostDrainTransfersBoxSafe`,
  and `crossModelMarginPostDrainSubTransfersBoxSafe` via `Arithmetic.leSubOfAddLe` and
  `MarginTransfer.blindSafetyLeavesOffset`),
* Sharp tightness counterexamples `stepDurationDominanceFailureBreaksTimedBoxSafe` and
  `marginDominanceFailureBreaksResourceBoxSafe`.

## Part II — Class 2a & 2b Pre-Outcome Control-Policy Transport
* `StrategyReach` and `StrategySafeReach`: forced reachability trees where an action `a` is
  committed BEFORE non-deterministic outcomes resolve,
* `PreOutcomeControlTransport`: action-level control transport preserving all world outcomes,
* `preOutcomeControlTransportTransfersStrategyReach`,
  `preOutcomeControlTransportTransfersStrategySafeReach`, and
  `twoWayControlPreservesStrategyOpenFuture`,
* Sharp separation counterexample `twoWayExistentialTransferFailsStrategyReach` proving that
  two-way existential transfer (`BackwardSim` + `ForwardTransport` + `RecoverPullback`) does
  NOT suffice for `StrategyReach`.
-/

namespace Dao.Core.Communication.CrossModelResourceControl

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Communication.CrossModelTransfer

universe u v w z

/-! ## Shared Domain-Guarded Backward Simulation -/

section BackwardCover

variable {S : Type u} {X : Type v} {ActM : Type w} {ActW : Type z}

/-- Domain invariance on `P`: every admissible step preserves `D` (matches `Invariant`). -/
abbrev DomainInvariant (P : Process X ActW) (D : X → Prop) : Prop :=
  Invariant P D

/-- Domain-guarded non-alternating backward simulation from reality/wrapper `W` (restricted
to `D`) back to abstract model `M` across possibly distinct action types `ActM`, `ActW`. -/
def DomainProcessBackwardSim (M : Process S ActM) (W : Process X ActW)
    (D : X → Prop) (R : S → X → Prop) : Prop :=
  ∀ x a x', D x → W.step x a x' → ∀ s, R s x → ∃ b s', M.step s b s' ∧ R s' x'

theorem domainProcessBackwardSimTrueIff {ActM : Type w} {ActW : Type w}
    (M : Process S ActM) (W : Process X ActW) (R : S → X → Prop) :
    DomainProcessBackwardSim M W (fun _ => True) R ↔ BackwardSim W M R :=
  ⟨fun h x a x' step s rel => h x a x' trivial step s rel,
   fun h x a x' _ step s rel => h x a x' step s rel⟩

private theorem domainProcessBackwardSimTraceRelated
    {M : Process S ActM} {W : Process X ActW} {D : X → Prop} {R : S → X → Prop}
    (hInv : DomainInvariant W D) (hSim : DomainProcessBackwardSim M W D R)
    {x₀ x : X} {as : List ActW} (tr : Trace W x₀ as x) :
    D x₀ → ∀ {s₀ : S}, R s₀ x₀ → ∃ s, Reach M s₀ s ∧ R s x ∧ D x := by
  induction tr with
  | nil =>
    intro hD0 s₀ hR0
    exact ⟨s₀, Reach.refl M s₀, hR0, hD0⟩
  | @cons y mid _ a _ hStep _ ih =>
    intro hDy s₀ hR0
    have hDmid : D mid := hInv y a mid hStep hDy
    obtain ⟨b, s₁, hMStep, hR1⟩ := hSim y a mid hDy hStep s₀ hR0
    obtain ⟨s, hReachM, hRs, hDx⟩ := ih hDmid hR1
    exact ⟨s, Reach.trans (Reach.ofStep hMStep) hReachM, hRs, hDx⟩

theorem domainProcessBackwardSimReachRelated
    {M : Process S ActM} {W : Process X ActW} {D : X → Prop} {R : S → X → Prop}
    (hInv : DomainInvariant W D) (hSim : DomainProcessBackwardSim M W D R)
    {x₀ x : X} (hReach : Reach W x₀ x)
    (hD0 : D x₀) {s₀ : S} (hR0 : R s₀ x₀) :
    ∃ s, Reach M s₀ s ∧ R s x ∧ D x := by
  obtain ⟨as, tr⟩ := hReach
  exact domainProcessBackwardSimTraceRelated hInv hSim tr hD0 hR0

end BackwardCover

/-! ## Part I — Class 1 Cross-System Resource & Time Dominance -/

section TimeDominance

variable {S : Type u} {X : Type v} {ActM : Type w} {ActW : Type z}

/-- Clock-augmented process with state- and action-dependent step duration `stepTime`. -/
def durationTimedProcess (P : Process S ActM) (stepTime : S → ActM → Nat) :
    Process (S × Nat) ActM where
  step x a y := P.step x.1 a y.1 ∧ y.2 = x.2 + stepTime x.1 a

private theorem unitDurationTimedTraceToTimeEnvelope
    {P : Process S ActM} {p₀ p : S × Nat} {as : List ActM}
    (tr : Trace (durationTimedProcess P (fun _ _ => 1)) p₀ as p) :
    Trace (Dao.Core.Dissipation.TimeEnvelope.timedProcess (fun _ => P)) (p₀.2, p₀.1) as (p.2, p.1) := by
  induction tr with
  | nil => exact Trace.nil _
  | cons hStep _ ih =>
    exact Trace.cons ⟨hStep.2, hStep.1⟩ ih

private theorem timeEnvelopeTraceToUnitDurationTimed
    {P : Process S ActM} {q₀ q : Nat × S} {as : List ActM}
    (tr : Trace (Dao.Core.Dissipation.TimeEnvelope.timedProcess (fun _ => P)) q₀ as q) :
    Trace (durationTimedProcess P (fun _ _ => 1)) (q₀.2, q₀.1) as (q.2, q.1) := by
  induction tr with
  | nil => exact Trace.nil _
  | cons hStep _ ih =>
    exact Trace.cons ⟨hStep.2, hStep.1⟩ ih

/-- Unit-step `durationTimedProcess` matches `Dao.Core.Dissipation.TimeEnvelope.timedProcess`. -/
theorem unitDurationTimedReachIff {P : Process S ActM} {s₀ s : S} {t₀ t : Nat} :
    Reach (durationTimedProcess P (fun _ _ => 1)) (s₀, t₀) (s, t) ↔
    Reach (Dao.Core.Dissipation.TimeEnvelope.timedProcess (fun _ => P)) (t₀, s₀) (t, s) :=
  ⟨fun ⟨as, tr⟩ => ⟨as, unitDurationTimedTraceToTimeEnvelope tr⟩,
   fun ⟨as, tr⟩ => ⟨as, timeEnvelopeTraceToUnitDurationTimed tr⟩⟩

/-- Kernel equivalence between unit-step `durationTimedProcess` and `TimeEnvelope.timedProcess`. -/
theorem unitDurationTimedKernelIff {P : Process S ActM} {Safe : S → Prop} {horizon : Nat}
    {s₀ : S} {t₀ : Nat} :
    ViabilityKernel (durationTimedProcess P (fun _ _ => 1))
      (fun p => Safe p.1 ∧ p.2 ≤ horizon) (s₀, t₀) ↔
    ViabilityKernel (Dao.Core.Dissipation.TimeEnvelope.timedProcess (fun _ => P))
      (fun p => Safe p.2 ∧ p.1 ≤ horizon) (t₀, s₀) :=
  ⟨fun hKern ⟨t, s⟩ hReach => hKern (s, t) (unitDurationTimedReachIff.mpr hReach),
   fun hKern ⟨s, t⟩ hReach => hKern (t, s) (unitDurationTimedReachIff.mp hReach)⟩

/-- Backward simulation with step-duration dominance (`stepTimeW ≤ stepTimeM`) and safety
pullback (`SafeM → SafeW`) under domain invariance `D`. -/
structure TimedEnvelopeBackwardSim
    (M : Process S ActM) (W : Process X ActW)
    (stepTimeM : S → ActM → Nat) (stepTimeW : X → ActW → Nat)
    (D : X → Prop) (R : S → X → Prop)
    (SafeM : S → Prop) (SafeW : X → Prop) : Prop where
  domainInv : DomainInvariant W D
  stepCover : ∀ x a x', D x → W.step x a x' → ∀ s, R s x →
    ∃ b s', M.step s b s' ∧ R s' x' ∧ stepTimeW x a ≤ stepTimeM s b
  safePull : SafePullback R SafeM SafeW

/-- Build `TimedEnvelopeBackwardSim` from a topological `DomainProcessBackwardSim` and a
pointwise step-duration dominance bound `stepTimeW x a ≤ stepTimeM s b`. -/
theorem TimedEnvelopeBackwardSim.ofDominated
    {M : Process S ActM} {W : Process X ActW}
    {stepTimeM : S → ActM → Nat} {stepTimeW : X → ActW → Nat}
    {D : X → Prop} {R : S → X → Prop}
    {SafeM : S → Prop} {SafeW : X → Prop}
    (hInv : DomainInvariant W D)
    (hBack : DomainProcessBackwardSim M W D R)
    (hDom : ∀ x a s b, D x → R s x → stepTimeW x a ≤ stepTimeM s b)
    (hSafe : SafePullback R SafeM SafeW) :
    TimedEnvelopeBackwardSim M W stepTimeM stepTimeW D R SafeM SafeW where
  domainInv := hInv
  stepCover := fun x a x' hDx hStep s hRel =>
    match hBack x a x' hDx hStep s hRel with
    | ⟨b, s', hMStep, hRel'⟩ => ⟨b, s', hMStep, hRel', hDom x a s b hDx hRel⟩
  safePull := hSafe

private theorem timedEnvelopeTraceRelated
    {M : Process S ActM} {W : Process X ActW}
    {stepTimeM : S → ActM → Nat} {stepTimeW : X → ActW → Nat}
    {D : X → Prop} {R : S → X → Prop}
    {SafeM : S → Prop} {SafeW : X → Prop}
    (sim : TimedEnvelopeBackwardSim M W stepTimeM stepTimeW D R SafeM SafeW)
    {p₀ p : X × Nat} {as : List ActW}
    (tr : Trace (durationTimedProcess W stepTimeW) p₀ as p) :
    D p₀.1 → ∀ {s₀ : S} {tM₀ : Nat}, R s₀ p₀.1 → p₀.2 ≤ tM₀ →
      ∃ s tM, Reach (durationTimedProcess M stepTimeM) (s₀, tM₀) (s, tM) ∧
        R s p.1 ∧ p.2 ≤ tM := by
  induction tr with
  | nil =>
    intro _ s₀ tM₀ hR0 hTime0
    exact ⟨s₀, tM₀, Reach.refl _ _, hR0, hTime0⟩
  | @cons y mid _ a _ hStep _ ih =>
    intro hDy s₀ tM₀ hR0 hTime0
    have hDmid : D mid.1 := sim.domainInv y.1 a mid.1 hStep.1 hDy
    obtain ⟨b, s₁, hMStep, hR1, hDurLe⟩ := sim.stepCover y.1 a mid.1 hDy hStep.1 s₀ hR0
    have hStepM : (durationTimedProcess M stepTimeM).step (s₀, tM₀) b (s₁, tM₀ + stepTimeM s₀ b) :=
      ⟨hMStep, rfl⟩
    have hTime1 : mid.2 ≤ tM₀ + stepTimeM s₀ b :=
      Eq.subst (motive := fun z => z ≤ tM₀ + stepTimeM s₀ b) hStep.2.symm
        (Nat.add_le_add hTime0 hDurLe)
    obtain ⟨s, tM, hReachM, hRs, hTimeEnd⟩ := ih hDmid hR1 hTime1
    exact ⟨s, tM, Reach.trans (Reach.ofStep hStepM) hReachM, hRs, hTimeEnd⟩

/-- **Class 1 Cross-System Time-Envelope Transfer:**
`TimedEnvelopeBackwardSim` lifts timed `□ (Safe ∧ t ≤ horizon)` from model `M` at `(s₀, tM₀)`
to world `W` at `(x₀, tW₀)` whenever `D x₀`, `R s₀ x₀`, and `tW₀ ≤ tM₀`. -/
theorem crossModelTimeEnvelopeTransfersBoxSafe
    {M : Process S ActM} {W : Process X ActW}
    {stepTimeM : S → ActM → Nat} {stepTimeW : X → ActW → Nat}
    {D : X → Prop} {R : S → X → Prop}
    {SafeM : S → Prop} {SafeW : X → Prop}
    (sim : TimedEnvelopeBackwardSim M W stepTimeM stepTimeW D R SafeM SafeW)
    {horizon : Nat} {s₀ : S} {x₀ : X} {tM₀ tW₀ : Nat}
    (hDx₀ : D x₀) (hRel₀ : R s₀ x₀) (hTime₀ : tW₀ ≤ tM₀)
    (hKernM : ViabilityKernel (durationTimedProcess M stepTimeM)
      (fun p => SafeM p.1 ∧ p.2 ≤ horizon) (s₀, tM₀)) :
    ViabilityKernel (durationTimedProcess W stepTimeW)
      (fun p => SafeW p.1 ∧ p.2 ≤ horizon) (x₀, tW₀) := by
  rintro ⟨x, tW⟩ ⟨as, tr⟩
  obtain ⟨s, tM, hReachM, hRsx, hTimeLe⟩ := timedEnvelopeTraceRelated sim tr hDx₀ hRel₀ hTime₀
  obtain ⟨hSafeM, hHorizM⟩ := hKernM (s, tM) hReachM
  exact ⟨sim.safePull s x hRsx hSafeM, Nat.le_trans hTimeLe hHorizM⟩

end TimeDominance

section MarginDominance

variable {S : Type u} {X : Type v} {ActM : Type w} {ActW : Type z}

/-- Backward simulation with cross-system resource dominance (`resM s ≤ resW x`) and drain
dominance (`drainW ≤ drainM`) under domain invariance `D`. -/
structure MarginDominanceBackwardSim
    (M : Process S ActM) (W : Process X ActW)
    (D : X → Prop) (R : S → X → Prop)
    (resM : S → Nat) (resW : X → Nat)
    (drainM drainW : Nat) : Prop where
  domainInv : DomainInvariant W D
  stepCover : DomainProcessBackwardSim M W D R
  resDom : ∀ s x, R s x → resM s ≤ resW x
  drainDom : drainW ≤ drainM

/-- Base safety floor transfer (`marginFloor ≤ resM` → `marginFloor ≤ resW`). -/
theorem crossModelMarginFloorTransfersBoxSafe
    {M : Process S ActM} {W : Process X ActW}
    {D : X → Prop} {R : S → X → Prop}
    {resM : S → Nat} {resW : X → Nat}
    {drainM drainW marginFloor : Nat}
    (sim : MarginDominanceBackwardSim M W D R resM resW drainM drainW)
    {s₀ : S} {x₀ : X} (hDx₀ : D x₀) (hRel₀ : R s₀ x₀)
    (hKernM : ViabilityKernel M (fun s => marginFloor ≤ resM s) s₀) :
    ViabilityKernel W (fun x => marginFloor ≤ resW x) x₀ := by
  intro x hReachW
  obtain ⟨s, hReachM, hRsx, _⟩ :=
    domainProcessBackwardSimReachRelated sim.domainInv sim.stepCover hReachW hDx₀ hRel₀
  exact Nat.le_trans (hKernM s hReachM) (sim.resDom s x hRsx)

/-- Post-drain safety floor transfer (`marginFloor + drainM ≤ resM` → `marginFloor + drainW ≤ resW`). -/
theorem crossModelMarginPostDrainTransfersBoxSafe
    {M : Process S ActM} {W : Process X ActW}
    {D : X → Prop} {R : S → X → Prop}
    {resM : S → Nat} {resW : X → Nat}
    {drainM drainW marginFloor : Nat}
    (sim : MarginDominanceBackwardSim M W D R resM resW drainM drainW)
    {s₀ : S} {x₀ : X} (hDx₀ : D x₀) (hRel₀ : R s₀ x₀)
    (hKernM : ViabilityKernel M (fun s => marginFloor + drainM ≤ resM s) s₀) :
    ViabilityKernel W (fun x => marginFloor + drainW ≤ resW x) x₀ := by
  intro x hReachW
  obtain ⟨s, hReachM, hRsx, _⟩ :=
    domainProcessBackwardSimReachRelated sim.domainInv sim.stepCover hReachW hDx₀ hRel₀
  have hDrainBound : marginFloor + drainW ≤ marginFloor + drainM :=
    Nat.add_le_add_left sim.drainDom marginFloor
  exact Nat.le_trans hDrainBound (Nat.le_trans (hKernM s hReachM) (sim.resDom s x hRsx))

/-- Saturating post-drain floor corollary (`marginFloor ≤ resW x - drainW`). -/
theorem crossModelMarginPostDrainSubTransfersBoxSafe
    {M : Process S ActM} {W : Process X ActW}
    {D : X → Prop} {R : S → X → Prop}
    {resM : S → Nat} {resW : X → Nat}
    {drainM drainW marginFloor : Nat}
    (sim : MarginDominanceBackwardSim M W D R resM resW drainM drainW)
    {s₀ : S} {x₀ : X} (hDx₀ : D x₀) (hRel₀ : R s₀ x₀)
    (hKernM : ViabilityKernel M (fun s => marginFloor + drainM ≤ resM s) s₀) :
    ViabilityKernel W (fun x => marginFloor ≤ resW x - drainW) x₀ := by
  intro x hReachW
  have hAdd := crossModelMarginPostDrainTransfersBoxSafe sim hDx₀ hRel₀ hKernM x hReachW
  exact leSubOfAddLe (Nat.add_comm marginFloor drainW ▸ hAdd)

/-- **Class 1 Cross-System Margin Dominance Transfer:**
Lifts both base floor (`marginFloor ≤ res`) and post-drain (`marginFloor + drain ≤ res`)
`ViabilityKernel` from model `M` to world `W`. -/
theorem crossModelMarginDominanceTransfersBoxSafe
    {M : Process S ActM} {W : Process X ActW}
    {D : X → Prop} {R : S → X → Prop}
    {resM : S → Nat} {resW : X → Nat}
    {drainM drainW marginFloor : Nat}
    (sim : MarginDominanceBackwardSim M W D R resM resW drainM drainW)
    {s₀ : S} {x₀ : X} (hDx₀ : D x₀) (hRel₀ : R s₀ x₀) :
    (ViabilityKernel M (fun s => marginFloor ≤ resM s) s₀ →
      ViabilityKernel W (fun x => marginFloor ≤ resW x) x₀) ∧
    (ViabilityKernel M (fun s => marginFloor + drainM ≤ resM s) s₀ →
      ViabilityKernel W (fun x => marginFloor + drainW ≤ resW x) x₀) :=
  ⟨crossModelMarginFloorTransfersBoxSafe sim hDx₀ hRel₀,
   crossModelMarginPostDrainTransfersBoxSafe sim hDx₀ hRel₀⟩

/-- Coupling `MarginTransfer.blindSafetyLeavesOffset` with `MarginDominanceBackwardSim`:
a thin-state kernel (`marginFloor ≤ resM`) on `M` lifts via `ReachLift` + `PaidFromMargin`
to a thick-state offset kernel (`marginFloor + drainM ≤ resM`), which then transfers to
`W` (`marginFloor + drainW ≤ resW`). -/
theorem crossModelBlindMarginDominanceTransfersBoxSafe
    {O : Type u} {M : Process S ActM} {W : Process X ActW}
    {D : X → Prop} {R : S → X → Prop}
    {q : S → O} {u : O → Nat} {resM : S → Nat} {resW : X → Nat}
    {drainM drainW marginFloor : Nat}
    (sim : MarginDominanceBackwardSim M W D R resM resW drainM drainW)
    (hLift : Dao.Core.Kernel.JointKernel.ReachLift M q)
    (hPay : Dao.Core.Dissipation.MarginTransfer.PaidFromMargin M q u resM marginFloor)
    {sThin sThick : S} {x₀ : X}
    (hq : q sThin = q sThick) (hOffset : resM sThin + drainM = resM sThick)
    (hDx₀ : D x₀) (hRel₀ : R sThick x₀)
    (hThin : ViabilityKernel M (fun s => marginFloor ≤ resM s) sThin) :
    ViabilityKernel W (fun x => marginFloor + drainW ≤ resW x) x₀ :=
  crossModelMarginPostDrainTransfersBoxSafe sim hDx₀ hRel₀
    (Dao.Core.Dissipation.MarginTransfer.blindSafetyLeavesOffset hLift hPay hq hOffset hThin)

end MarginDominance

/-! ### Sharp Counterexamples for Part I -/

section DominanceCounterexamples

inductive TimeDomModelSt where
  | start | good

inductive TimeDomWrapSt where
  | wStart | wGood

def tdModelProc : Process TimeDomModelSt Unit where
  step s _ s' := s = .start ∧ s' = .good

def tdWrapProc : Process TimeDomWrapSt Unit where
  step x _ x' := x = .wStart ∧ x' = .wGood

def tdRel : TimeDomModelSt → TimeDomWrapSt → Prop
  | .start, .wStart => True
  | .start, .wGood => False
  | .good, .wStart => False
  | .good, .wGood => True

def tdStepTimeM (_ : TimeDomModelSt) (_ : Unit) : Nat := 1

def tdStepTimeW (_ : TimeDomWrapSt) (_ : Unit) : Nat := 2

theorem tdTopologicalBackwardSim :
    DomainProcessBackwardSim tdModelProc tdWrapProc (fun _ => True) tdRel := by
  intro x _ x' _ hW s hRel
  cases s <;> cases x <;> cases hRel
  · exact ⟨(), .good, ⟨rfl, rfl⟩, by
      have hG : x' = .wGood := hW.2
      rw [hG]
      exact trivial⟩
  · exact False.elim (TimeDomWrapSt.noConfusion hW.1)

/-- **Sharp Counterexample (`stepDurationDominanceFailureBreaksTimedBoxSafe`):**
Topological `BackwardSim` (`tdModelProc` vs `tdWrapProc`) holds and `tdModelProc` satisfies timed
`□ (t ≤ 1)` from `(.start, 0)` with `stepTimeM = 1`, YET `stepTimeW = 2 > 1 = stepTimeM` breaks
`tdWrapProc`'s timed `□ (t ≤ 1)` in one step. -/
theorem stepDurationDominanceFailureBreaksTimedBoxSafe :
    DomainProcessBackwardSim tdModelProc tdWrapProc (fun _ => True) tdRel ∧
    BackwardSim tdWrapProc tdModelProc tdRel ∧
    tdRel .start .wStart ∧
    tdStepTimeW .wStart () > tdStepTimeM .start () ∧
    ViabilityKernel (durationTimedProcess tdModelProc tdStepTimeM)
      (fun p => p.2 ≤ 1) (.start, 0) ∧
    ¬ ViabilityKernel (durationTimedProcess tdWrapProc tdStepTimeW)
      (fun p => p.2 ≤ 1) (.wStart, 0) := by
  refine ⟨tdTopologicalBackwardSim,
    (domainProcessBackwardSimTrueIff tdModelProc tdWrapProc tdRel).mp tdTopologicalBackwardSim,
    trivial, Nat.lt_succ_self 1, ?_, ?_⟩
  · refine ViabilityCert.kernel
      (K := fun p : TimeDomModelSt × Nat =>
        (p.1 = .start ∧ p.2 = 0) ∨ (p.1 = .good ∧ p.2 = 1))
      ⟨?_, ?_⟩ (.inl ⟨rfl, rfl⟩)
    · intro p hp
      cases hp with
      | inl h => exact Nat.le_of_lt (Eq.subst (motive := fun z => z < 1) h.2.symm Nat.zero_lt_one)
      | inr h => exact Nat.le_of_eq h.2
    · intro p _ q hStep hp
      cases hp with
      | inl h =>
        exact .inr ⟨hStep.1.2, hStep.2.trans (congrArg (· + 1) h.2)⟩
      | inr h =>
        exact False.elim (TimeDomModelSt.noConfusion (h.1.symm.trans hStep.1.1))
  · intro hKern
    have hBad : (2 : Nat) ≤ 1 :=
      hKern (.wGood, 2) (Reach.ofStep (a := ()) ⟨⟨rfl, rfl⟩, rfl⟩)
    exact Nat.not_le_of_gt (Nat.lt_succ_self 1) hBad

def tdResM : TimeDomModelSt → Nat
  | .start => 3
  | .good => 2

def tdResW : TimeDomWrapSt → Nat
  | .wStart => 3
  | .wGood => 1

/-- **Sharp Counterexample (`marginDominanceFailureBreaksResourceBoxSafe`):**
Topological `BackwardSim` (`tdModelProc` vs `tdWrapProc`) holds and `tdModelProc` preserves
`2 ≤ tdResM s` globally from `.start`, YET `tdResW .wGood = 1 < 2 = tdResM .good` breaks
`tdWrapProc`'s resource `□ (2 ≤ tdResW x)`. -/
theorem marginDominanceFailureBreaksResourceBoxSafe :
    DomainProcessBackwardSim tdModelProc tdWrapProc (fun _ => True) tdRel ∧
    BackwardSim tdWrapProc tdModelProc tdRel ∧
    tdRel .start .wStart ∧
    tdResW .wGood < tdResM .good ∧
    ViabilityKernel tdModelProc (fun s => 2 ≤ tdResM s) .start ∧
    ¬ ViabilityKernel tdWrapProc (fun x => 2 ≤ tdResW x) .wStart := by
  refine ⟨tdTopologicalBackwardSim,
    (domainProcessBackwardSimTrueIff tdModelProc tdWrapProc tdRel).mp tdTopologicalBackwardSim,
    trivial, Nat.lt_succ_self 1, ?_, ?_⟩
  · intro s _
    cases s
    · exact Nat.le_succ 2
    · exact Nat.le_refl 2
  · intro hKern
    have hBad : (2 : Nat) ≤ 1 :=
      hKern .wGood (Reach.ofStep (a := ()) ⟨rfl, rfl⟩)
    exact Nat.not_le_of_gt (Nat.lt_succ_self 1) hBad

end DominanceCounterexamples

/-! ## Part II — Class 2a & 2b Pre-Outcome Control-Policy Transport -/

section PreOutcomeControl

variable {S : Type u} {X : Type v} {ActM : Type w} {ActW : Type z}

/-- Forced reachability (`StrategyReach`): at each non-terminal node `s`, an enabled action `a`
is committed BEFORE non-deterministic outcomes `s'` resolve, and every admissible outcome `s'`
must continue to `Target`. -/
inductive StrategyReach (P : Process S ActM) (Target : S → Prop) : S → Prop where
  | done {s : S} : Target s → StrategyReach P Target s
  | step {s : S} (a : ActM) :
      (∃ s', P.step s a s') →
      (∀ s', P.step s a s' → StrategyReach P Target s') →
      StrategyReach P Target s

/-- Safe forced reachability (`StrategySafeReach`): `Safe` holds at every node (internal and
terminal) along the forced strategy tree to `Target`. -/
inductive StrategySafeReach (P : Process S ActM) (Safe Target : S → Prop) : S → Prop where
  | done {s : S} : Safe s → Target s → StrategySafeReach P Safe Target s
  | step {s : S} (a : ActM) :
      Safe s →
      (∃ s', P.step s a s') →
      (∀ s', P.step s a s' → StrategySafeReach P Safe Target s') →
      StrategySafeReach P Safe Target s

theorem StrategySafeReach.safeHere {P : Process S ActM} {Safe Target : S → Prop} {s : S} :
    StrategySafeReach P Safe Target s → Safe s
  | .done hSafe _ => hSafe
  | .step _ hSafe _ _ => hSafe

theorem StrategySafeReach.toStrategyReach {P : Process S ActM} {Safe Target : S → Prop} :
    ∀ {s : S}, StrategySafeReach P Safe Target s → StrategyReach P Target s
  | _, .done _ hTarget => StrategyReach.done hTarget
  | _, .step a _ hEn hNext =>
    StrategyReach.step a hEn (fun s' hStep => StrategySafeReach.toStrategyReach (hNext s' hStep))

/-- Every `StrategyReach` witness yields an existential `Reach` witness to `Target`. -/
theorem StrategyReach.toExistentialReach {P : Process S ActM} {Target : S → Prop} :
    ∀ {s : S}, StrategyReach P Target s → ∃ u, Reach P s u ∧ Target u
  | s, .done hTarget => ⟨s, Reach.refl P s, hTarget⟩
  | _, .step _ ⟨s', hStep⟩ hNext =>
    match StrategyReach.toExistentialReach (hNext s' hStep) with
    | ⟨u, hReach, hTarget⟩ => ⟨u, Reach.trans (Reach.ofStep hStep) hReach, hTarget⟩

/-- Pre-outcome control-policy transport (`M → W` under domain `D` and relation `R`):
for any related pair `R s x` with `D x` and any enabled model action `a` at `s`, there exists
a single world action `b` enabled at `x` BEFORE outcomes resolve, such that EVERY outcome `x'`
of `W.step x b x'` matches some outcome `s'` of `M.step s a s'` preserving `R s' x'`. -/
def PreOutcomeControlTransport (M : Process S ActM) (W : Process X ActW)
    (D : X → Prop) (R : S → X → Prop) : Prop :=
  ∀ s x a, D x → R s x → (∃ s', M.step s a s') →
    ∃ b, (∃ x', W.step x b x') ∧ ∀ x', W.step x b x' → ∃ s', M.step s a s' ∧ R s' x'

/-- **Class 2a Pre-Outcome Control Transfer (`StrategyReach`):**
Transfers forced strategy reachability from `M` at `s₀` to `W` at `x₀` using `DomainInvariant`,
`PreOutcomeControlTransport`, and `RecoverPullback`. -/
theorem preOutcomeControlTransportTransfersStrategyReach
    {M : Process S ActM} {W : Process X ActW}
    {D : X → Prop} {R : S → X → Prop}
    {RecoverM : S → Prop} {RecoverW : X → Prop}
    (hInv : DomainInvariant W D)
    (hCtrl : PreOutcomeControlTransport M W D R)
    (hRec : RecoverPullback R RecoverM RecoverW)
    {s₀ : S} {x₀ : X} (hDx₀ : D x₀) (hRel₀ : R s₀ x₀)
    (hStrat : StrategyReach M RecoverM s₀) :
    StrategyReach W RecoverW x₀ := by
  induction hStrat generalizing x₀ with
  | @done s hTarget =>
    exact StrategyReach.done (hRec s x₀ hRel₀ hTarget)
  | @step s a hEn _ ih =>
    obtain ⟨b, hEnW, hPost⟩ := hCtrl s x₀ a hDx₀ hRel₀ hEn
    refine StrategyReach.step b hEnW ?_
    intro x' hStepW
    obtain ⟨s', hStepM, hRel'⟩ := hPost x' hStepW
    exact ih s' hStepM (hInv x₀ b x' hStepW hDx₀) hRel'

/-- **Class 2a Pre-Outcome Safe Control Transfer (`StrategySafeReach`):**
Transfers safe forced strategy reachability from `M` at `s₀` to `W` at `x₀` using
`DomainInvariant`, `PreOutcomeControlTransport`, `SafePullback`, and `RecoverPullback`. -/
theorem preOutcomeControlTransportTransfersStrategySafeReach
    {M : Process S ActM} {W : Process X ActW}
    {D : X → Prop} {R : S → X → Prop}
    {SafeM RecoverM : S → Prop} {SafeW RecoverW : X → Prop}
    (hInv : DomainInvariant W D)
    (hCtrl : PreOutcomeControlTransport M W D R)
    (hSafe : SafePullback R SafeM SafeW)
    (hRec : RecoverPullback R RecoverM RecoverW)
    {s₀ : S} {x₀ : X} (hDx₀ : D x₀) (hRel₀ : R s₀ x₀)
    (hStrat : StrategySafeReach M SafeM RecoverM s₀) :
    StrategySafeReach W SafeW RecoverW x₀ := by
  induction hStrat generalizing x₀ with
  | @done s hSafeM hTarget =>
    exact StrategySafeReach.done (hSafe s x₀ hRel₀ hSafeM) (hRec s x₀ hRel₀ hTarget)
  | @step s a hSafeM hEn _ ih =>
    obtain ⟨b, hEnW, hPost⟩ := hCtrl s x₀ a hDx₀ hRel₀ hEn
    refine StrategySafeReach.step b (hSafe s x₀ hRel₀ hSafeM) hEnW ?_
    intro x' hStepW
    obtain ⟨s', hStepM, hRel'⟩ := hPost x' hStepW
    exact ih s' hStepM (hInv x₀ b x' hStepW hDx₀) hRel'

/-- Every `StrategyReach`-based open-future kernel yields `Persistence.OpenFuture`. -/
theorem strategyOpenFutureToOpenFuture
    {P : Process S ActM} {Safe Recover : S → Prop} {s₀ : S}
    (hStratOpen : ViabilityKernel P (fun s => Safe s ∧ StrategyReach P Recover s) s₀) :
    OpenFuture P Safe Recover s₀ := by
  intro t hReach
  obtain ⟨hSafe, hStrat⟩ := hStratOpen t hReach
  exact ⟨hSafe, hStrat.toExistentialReach⟩

/-- **Class 2b Strategy-OpenFuture Transfer (`StrategyReach` variant):**
Combines `DomainInvariant`, `DomainProcessBackwardSim`, `PreOutcomeControlTransport`,
`SafePullback`, and `RecoverPullback` to lift `□ (Safe ∧ StrategyReach Recover)` from `M` to `W`. -/
theorem twoWayControlPreservesStrategyReachOpenFuture
    {M : Process S ActM} {W : Process X ActW}
    {D : X → Prop} {R : S → X → Prop}
    {SafeM RecoverM : S → Prop} {SafeW RecoverW : X → Prop}
    (hInv : DomainInvariant W D)
    (hBwd : DomainProcessBackwardSim M W D R)
    (hCtrl : PreOutcomeControlTransport M W D R)
    (hSafe : SafePullback R SafeM SafeW)
    (hRec : RecoverPullback R RecoverM RecoverW)
    {s₀ : S} {x₀ : X} (hDx₀ : D x₀) (hRel₀ : R s₀ x₀)
    (hOpenM : ViabilityKernel M (fun s => SafeM s ∧ StrategyReach M RecoverM s) s₀) :
    ViabilityKernel W (fun x => SafeW x ∧ StrategyReach W RecoverW x) x₀ := by
  intro x hReachW
  obtain ⟨s, hReachM, hRsx, hDx⟩ :=
    domainProcessBackwardSimReachRelated hInv hBwd hReachW hDx₀ hRel₀
  obtain ⟨hSafeM, hStratM⟩ := hOpenM s hReachM
  exact ⟨hSafe s x hRsx hSafeM,
    preOutcomeControlTransportTransfersStrategyReach hInv hCtrl hRec hDx hRsx hStratM⟩

/-- **Class 2b Strategy-OpenFuture Transfer (`StrategySafeReach` variant):**
Combines `DomainInvariant`, `DomainProcessBackwardSim`, `PreOutcomeControlTransport`,
`SafePullback`, and `RecoverPullback` to lift `□ (StrategySafeReach Safe Recover)` from `M` to `W`. -/
theorem twoWayControlPreservesStrategySafeReachOpenFuture
    {M : Process S ActM} {W : Process X ActW}
    {D : X → Prop} {R : S → X → Prop}
    {SafeM RecoverM : S → Prop} {SafeW RecoverW : X → Prop}
    (hInv : DomainInvariant W D)
    (hBwd : DomainProcessBackwardSim M W D R)
    (hCtrl : PreOutcomeControlTransport M W D R)
    (hSafe : SafePullback R SafeM SafeW)
    (hRec : RecoverPullback R RecoverM RecoverW)
    {s₀ : S} {x₀ : X} (hDx₀ : D x₀) (hRel₀ : R s₀ x₀)
    (hOpenM : ViabilityKernel M (fun s => StrategySafeReach M SafeM RecoverM s) s₀) :
    ViabilityKernel W (fun x => StrategySafeReach W SafeW RecoverW x) x₀ := by
  intro x hReachW
  obtain ⟨s, hReachM, hRsx, hDx⟩ :=
    domainProcessBackwardSimReachRelated hInv hBwd hReachW hDx₀ hRel₀
  exact preOutcomeControlTransportTransfersStrategySafeReach
    hInv hCtrl hSafe hRec hDx hRsx (hOpenM s hReachM)

/-- **Class 2b Combined Strategy-OpenFuture Transfer:**
Jointly lifts both `ViabilityKernel M (fun s => SafeM s ∧ StrategyReach M RecoverM s) s₀` and
`ViabilityKernel M (fun s => StrategySafeReach M SafeM RecoverM s) s₀` from `M` to `W`. -/
theorem twoWayControlPreservesStrategyOpenFuture
    {M : Process S ActM} {W : Process X ActW}
    {D : X → Prop} {R : S → X → Prop}
    {SafeM RecoverM : S → Prop} {SafeW RecoverW : X → Prop}
    (hInv : DomainInvariant W D)
    (hBwd : DomainProcessBackwardSim M W D R)
    (hCtrl : PreOutcomeControlTransport M W D R)
    (hSafe : SafePullback R SafeM SafeW)
    (hRec : RecoverPullback R RecoverM RecoverW)
    {s₀ : S} {x₀ : X} (hDx₀ : D x₀) (hRel₀ : R s₀ x₀) :
    (ViabilityKernel M (fun s => SafeM s ∧ StrategyReach M RecoverM s) s₀ →
      ViabilityKernel W (fun x => SafeW x ∧ StrategyReach W RecoverW x) x₀) ∧
    (ViabilityKernel M (fun s => StrategySafeReach M SafeM RecoverM s) s₀ →
      ViabilityKernel W (fun x => StrategySafeReach W SafeW RecoverW x) x₀) :=
  ⟨twoWayControlPreservesStrategyReachOpenFuture hInv hBwd hCtrl hSafe hRec hDx₀ hRel₀,
   twoWayControlPreservesStrategySafeReachOpenFuture hInv hBwd hCtrl hSafe hRec hDx₀ hRel₀⟩

end PreOutcomeControl

/-! ### Sharp Separation Counterexample for Part II -/

section ControlCounterexample

inductive CtrlForkSt where
  | start | win | trap

/-- Model with controllable binary action: `true` forces `.win`, `false` forces `.trap`. -/
def ctrlModelProc : Process CtrlForkSt Bool where
  step s a s' :=
    (s = .start ∧ a = true ∧ s' = .win) ∨
    (s = .start ∧ a = false ∧ s' = .trap) ∨
    (s = .win ∧ s' = .win) ∨
    (s = .trap ∧ s' = .trap)

/-- World wrapper collapsing the choice into a single action `()` with non-deterministic
outcomes `.win` and `.trap`. -/
def ctrlWrapProc : Process CtrlForkSt Unit where
  step x _ x' :=
    (x = .start ∧ (x' = .win ∨ x' = .trap)) ∨
    (x = .win ∧ x' = .win) ∨
    (x = .trap ∧ x' = .trap)

def ctrlRel (s x : CtrlForkSt) : Prop :=
  s = x

def ctrlRecover (s : CtrlForkSt) : Prop :=
  s = .win

private theorem ctrlWrapTrapNoStrategy :
    ∀ {s : CtrlForkSt}, StrategyReach ctrlWrapProc ctrlRecover s → s = .trap → False := by
  intro s hStrat
  induction hStrat with
  | @done s hRec =>
    intro hTrap
    rw [hTrap] at hRec
    exact CtrlForkSt.noConfusion hRec
  | @step s _ _ hNext ih =>
    intro hTrap
    subst hTrap
    exact ih .trap (Or.inr (Or.inr ⟨rfl, rfl⟩)) rfl

/-- **Sharp Separation Counterexample (`twoWayExistentialTransferFailsStrategyReach`):**
On identical state spaces (`ctrlRel := Eq`) and identical recovery predicate (`ctrlRecover`),
BOTH `DomainProcessBackwardSim` / `BackwardSim` (`W → M`) AND `ForwardTransport` (`M → W`) hold,
and `StrategyReach ctrlModelProc ctrlRecover .start` holds (by choosing action `true` before
outcomes), YET `¬ StrategyReach ctrlWrapProc ctrlRecover .start` because `ctrlWrapProc` conflates
`.win` and `.trap` under a single non-deterministic action `()`. -/
theorem twoWayExistentialTransferFailsStrategyReach :
    DomainProcessBackwardSim ctrlModelProc ctrlWrapProc (fun _ => True) ctrlRel ∧
    BackwardSim ctrlWrapProc ctrlModelProc ctrlRel ∧
    ForwardTransport ctrlModelProc ctrlWrapProc ctrlRel ∧
    RecoverPullback ctrlRel ctrlRecover ctrlRecover ∧
    ctrlRel .start .start ∧
    StrategyReach ctrlModelProc ctrlRecover .start ∧
    ¬ StrategyReach ctrlWrapProc ctrlRecover .start := by
  have hBwd : DomainProcessBackwardSim ctrlModelProc ctrlWrapProc (fun _ => True) ctrlRel := by
    intro x _ x' _ hW s hRel
    subst hRel
    rcases hW with ⟨rfl, hBr⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hBr with
      | inl hWin => exact ⟨true, .win, Or.inl ⟨rfl, rfl, rfl⟩, hWin.symm⟩
      | inr hTrap => exact ⟨false, .trap, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), hTrap.symm⟩
    · exact ⟨true, .win, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl⟩
    · exact ⟨true, .trap, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl⟩
  refine ⟨hBwd, (domainProcessBackwardSimTrueIff ctrlModelProc ctrlWrapProc ctrlRel).mp hBwd,
    ?_, ?_, rfl, ?_, ?_⟩
  · intro s x hRel a s' hM
    subst hRel
    rcases hM with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(), .win, Or.inl ⟨rfl, Or.inl rfl⟩, rfl⟩
    · exact ⟨(), .trap, Or.inl ⟨rfl, Or.inr rfl⟩, rfl⟩
    · exact ⟨(), .win, Or.inr (Or.inl ⟨rfl, rfl⟩), rfl⟩
    · exact ⟨(), .trap, Or.inr (Or.inr ⟨rfl, rfl⟩), rfl⟩
  · intro s x hRel hRec
    subst hRel
    exact hRec
  · refine StrategyReach.step true ⟨.win, Or.inl ⟨rfl, rfl, rfl⟩⟩ ?_
    intro s' hStep
    rcases hStep with ⟨_, _, rfl⟩ | ⟨_, hF, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩
    · exact StrategyReach.done rfl
    · exact False.elim (Bool.noConfusion hF)
    · exact False.elim (CtrlForkSt.noConfusion hS)
    · exact False.elim (CtrlForkSt.noConfusion hS)
  · intro hStrat
    cases hStrat with
    | done hRec => exact CtrlForkSt.noConfusion hRec
    | step _ _ hNext =>
      exact ctrlWrapTrapNoStrategy (hNext .trap (Or.inl ⟨rfl, Or.inr rfl⟩)) rfl

end ControlCounterexample

end Dao.Core.Communication.CrossModelResourceControl
