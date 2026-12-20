import Dao.Core.Kernel.Guarantee
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Kernel.Handoff

set_option genInjectivity false

/-!
# Cross-Model Claim Transfer, Lossy Face Seals & Non-Vacuous Resets (`Dao.Core.Communication.CrossModelTransfer`)

Strict `#[]` zero-axiom (`Init` + `Dao.Core.*` ONLY, zero `.injEq` `propext` exemption,
zero `Mathlib`, zero `sorry`) formalization of the cross-model obligations from the V5 spec:

1. **Class 1 (`□ Safe`) via Non-Alternating Backward Simulation (`W → M`):**
   `backwardSimTransfersBoxSafe`, `dGuidedBackwardSimTransfersBoxSafe`, and the sharp
   counterexample `alternatingSimFailsBoxSafe` proving why `Guarantee.Simulation`
   (alternating quantifiers / forward-matching ask-polarity) does NOT transfer `□ Safe`.
2. **Class 2a (`Reach`) vs. Class 2b (`OpenFuture`):**
   `forwardTransportTransfersReach` (forward witness transport transfers existential `Reach`)
   and `twoWayTransferPreservesOpenFuture` (combining backward `W → M` invariance coverage,
   forward `M → W` witness transport, and both pullbacks preserves `OpenFuture`), plus the
   sharp counterexample `forwardOnlyFailsOpenFuture`.
3. **`lossyFaceSeal` Rules 1–3 with Bidirectional `SameTimed`:**
   `TimedState`, `SameTimed`, `sameTimedIffContinuationSame`, Rules 1–3 (`FaceEmbedSection`,
   `lossySealRule2Transfers`, `lossySealRule3CrossSpaceSim`), plus sharp counterexample
   `selfRefEmbedFailsOuterSwap` showing self-referential `embed ∘ face` passes R1 yet fails
   bidirectional `SameTimed` against an independent lossless reference under outer `.swap`.
4. **`NonVacResetsOn` (All-Prefix Non-Dead-Branch Reset):**
   `AllPrefixesSafeAndEnabled`, `NonVacResetsOn`, constructive witness extraction
   `nonVacResetsOnReachesTarget`, and `deadBranchVacuousResetCounterexample`.
-/

namespace Dao.Core.Communication.CrossModelTransfer

open Dao.Core.Kernel
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Continuation
open Dao.Core.Kernel.Guarantee
open Dao.Core.Dissipation.Deadlines

universe u v w

/-! ## 1. Class 1 (`□ Safe`) via Non-Alternating Backward Simulation -/

section ProcessTransfer

variable {S : Type u} {X : Type v} {ActM : Type w} {ActW : Type w}

/-- Non-alternating backward simulation from reality/wrapper `W` into abstract model `M`:
every real step of `W` from `x`, together with any related model state `s`, has a matching
step in `M` preserving the state relation `R`. -/
def BackwardSim (W : Process X ActW) (M : Process S ActM) (R : S → X → Prop) : Prop :=
  ∀ x a x', W.step x a x' → ∀ s, R s x → ∃ b s', M.step s b s' ∧ R s' x'

/-- Pullback of a safety predicate along relation `R`. -/
def SafePullback (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop) : Prop :=
  ∀ s x, R s x → SafeM s → SafeW x

/-- Forward witness transport from abstract model `M` into reality/wrapper `W`. -/
def ForwardTransport (M : Process S ActM) (W : Process X ActW) (R : S → X → Prop) : Prop :=
  ∀ s x, R s x → ∀ a s', M.step s a s' → ∃ b x', W.step x b x' ∧ R s' x'

/-- Pullback of a recovery predicate along relation `R`. -/
def RecoverPullback (R : S → X → Prop) (RecoverM : S → Prop) (RecoverW : X → Prop) : Prop :=
  ∀ s x, R s x → RecoverM s → RecoverW x

private theorem backwardSimTraceRelated {W : Process X ActW} {M : Process S ActM}
    {R : S → X → Prop} (hSim : BackwardSim W M R)
    {x₀ x : X} {as : List ActW} (tr : Trace W x₀ as x) :
    ∀ {s₀ : S}, R s₀ x₀ → ∃ s, Reach M s₀ s ∧ R s x := by
  induction tr with
  | nil =>
    intro s₀ hR0
    exact ⟨s₀, Reach.refl M s₀, hR0⟩
  | @cons _ mid _ a _ hStep _ ih =>
    intro s₀ hR0
    obtain ⟨b, s₁, hMStep, hR1⟩ := hSim _ a mid hStep s₀ hR0
    obtain ⟨s, hReachM, hRs⟩ := ih hR1
    exact ⟨s, Reach.trans (Reach.ofStep hMStep) hReachM, hRs⟩

theorem backwardSimReachRelated {W : Process X ActW} {M : Process S ActM} {R : S → X → Prop}
    (hSim : BackwardSim W M R) {x₀ x : X} (hReach : Reach W x₀ x) :
    ∀ {s₀ : S}, R s₀ x₀ → ∃ s, Reach M s₀ s ∧ R s x := by
  obtain ⟨as, tr⟩ := hReach
  exact backwardSimTraceRelated hSim tr

/-- **Class 1 (`□ Safe`) Transfer Theorem:**
Non-alternating backward simulation `W → M` together with `SafePullback` transfers
`ViabilityKernel` (`□ Safe`) from `M` at `s₀` to `W` at `x₀`. -/
theorem backwardSimTransfersBoxSafe {W : Process X ActW} {M : Process S ActM}
    {R : S → X → Prop} {SafeM : S → Prop} {SafeW : X → Prop}
    (hSim : BackwardSim W M R) (hSafe : SafePullback R SafeM SafeW)
    {s₀ : S} {x₀ : X} (hRel : R s₀ x₀) (hKernM : ViabilityKernel M SafeM s₀) :
    ViabilityKernel W SafeW x₀ := by
  intro x hReachW
  obtain ⟨s, hReachM, hRsx⟩ := backwardSimReachRelated hSim hReachW hRel
  exact hSafe s x hRsx (hKernM s hReachM)

private theorem forwardTransportTraceRelated {M : Process S ActM} {W : Process X ActW}
    {R : S → X → Prop} (hFwd : ForwardTransport M W R)
    {s₀ t : S} {as : List ActM} (tr : Trace M s₀ as t) :
    ∀ {x₀ : X}, R s₀ x₀ → ∃ u, Reach W x₀ u ∧ R t u := by
  induction tr with
  | nil =>
    intro x₀ hR0
    exact ⟨x₀, Reach.refl W x₀, hR0⟩
  | @cons _ mid _ a _ hStep _ ih =>
    intro x₀ hR0
    obtain ⟨b, x₁, hWStep, hR1⟩ := hFwd _ x₀ hR0 a mid hStep
    obtain ⟨u, hReachW, hRu⟩ := ih hR1
    exact ⟨u, Reach.trans (Reach.ofStep hWStep) hReachW, hRu⟩

/-- **Class 2a (`Reach`) Transfer Theorem:**
Forward witness transport `M → W` pushes every finite reachability path in `M`
into a matching reachability path in `W`. -/
theorem forwardTransportTransfersReach {M : Process S ActM} {W : Process X ActW}
    {R : S → X → Prop} (hFwd : ForwardTransport M W R)
    {s₀ t : S} (hReachM : Reach M s₀ t) :
    ∀ {x₀ : X}, R s₀ x₀ → ∃ u, Reach W x₀ u ∧ R t u := by
  obtain ⟨as, tr⟩ := hReachM
  exact forwardTransportTraceRelated hFwd tr

theorem forwardTransportTransfersRecover {M : Process S ActM} {W : Process X ActW}
    {R : S → X → Prop} {RecoverM : S → Prop} {RecoverW : X → Prop}
    (hFwd : ForwardTransport M W R) (hRec : RecoverPullback R RecoverM RecoverW)
    {s₀ t : S} (hReachM : Reach M s₀ t) (hRecM : RecoverM t)
    {x₀ : X} (hRel : R s₀ x₀) :
    ∃ u, Reach W x₀ u ∧ RecoverW u := by
  obtain ⟨u, hReachW, hRtu⟩ := forwardTransportTransfersReach hFwd hReachM hRel
  exact ⟨u, hReachW, hRec t u hRtu hRecM⟩

/-- **Class 2b (`OpenFuture`) Bidirectional Transfer Theorem:**
The following conditions jointly suffice to preserve `OpenFuture P Safe Recover` from model `M`
to wrapper `W` (joint sufficiency; not claimed as a general necessary condition):
(1) `BackwardSim W M R` (universal coverage of `W`-branches back to `M`), AND
(2) `ForwardTransport M W R` (pushing `M`-recovery witnesses forward into `W`),
together with both `SafePullback` and `RecoverPullback`. -/
theorem twoWayTransferPreservesOpenFuture {M : Process S ActM} {W : Process X ActW}
    {R : S → X → Prop} {SafeM RecoverM : S → Prop} {SafeW RecoverW : X → Prop}
    (hBwd : BackwardSim W M R) (hFwd : ForwardTransport M W R)
    (hSafe : SafePullback R SafeM SafeW) (hRec : RecoverPullback R RecoverM RecoverW)
    {s₀ : S} {x₀ : X} (hRel : R s₀ x₀)
    (hOpenM : OpenFuture M SafeM RecoverM s₀) :
    OpenFuture W SafeW RecoverW x₀ := by
  intro x hReachW
  obtain ⟨s, hReachM, hRsx⟩ := backwardSimReachRelated hBwd hReachW hRel
  obtain ⟨hSafeS, t, hReachMT, hRecT⟩ := hOpenM s hReachM
  obtain ⟨u, hReachWU, hRtu⟩ := forwardTransportTransfersReach hFwd hReachMT hRsx
  exact ⟨hSafe s x hRsx hSafeS, u, hReachWU, hRec t u hRtu hRecT⟩

end ProcessTransfer

section DomainSystemTransfer

variable {S X ActM ActW D C : Type u}

/-- Flattens an indexed `Guarantee.System` into a single `Process` over `(D × A)`. -/
def systemFlatProcess (sys : Guarantee.System S ActM D C) : Process S (D × ActM) where
  step s da t := (sys.move da.1).step s da.2 t

/-- Domain-guarded backward simulation between two `Guarantee.System`s over shared domain `Dom`. -/
def DomainBackwardSim (W : Guarantee.System X ActW D C) (M : Guarantee.System S ActM D C)
    (Dom : X → Prop) (R : S → X → Prop) : Prop :=
  ∀ x d a x', Dom x → (W.move d).step x a x' → ∀ s, R s x →
    ∃ b s', (M.move d).step s b s' ∧ R s' x'

private theorem domainBackwardSimTraceRelated {W : Guarantee.System X ActW D C}
    {M : Guarantee.System S ActM D C} {Dom : X → Prop} {R : S → X → Prop}
    (hInv : Invariant (systemFlatProcess W) Dom)
    (hSim : DomainBackwardSim W M Dom R)
    {x₀ x : X} {as : List (D × ActW)} (tr : Trace (systemFlatProcess W) x₀ as x) :
    Dom x₀ → ∀ {s₀ : S}, R s₀ x₀ →
      ∃ s, Reach (systemFlatProcess M) s₀ s ∧ R s x := by
  induction tr with
  | nil =>
    intro _ s₀ hR0
    exact ⟨s₀, Reach.refl (systemFlatProcess M) s₀, hR0⟩
  | @cons y mid _ da _ hStep _ ih =>
    intro hDomY s₀ hR0
    obtain ⟨b, s₁, hMStep, hR1⟩ := hSim y da.1 da.2 mid hDomY hStep s₀ hR0
    have hDomMid : Dom mid := hInv y da mid hStep hDomY
    obtain ⟨s, hReachM, hRs⟩ := ih hDomMid hR1
    exact ⟨s, Reach.trans (Reach.ofStep (a := (da.1, b)) hMStep) hReachM, hRs⟩

theorem domainBackwardSimReachRelated {W : Guarantee.System X ActW D C}
    {M : Guarantee.System S ActM D C} {Dom : X → Prop} {R : S → X → Prop}
    (hInv : Invariant (systemFlatProcess W) Dom)
    (hSim : DomainBackwardSim W M Dom R)
    {x₀ x : X} (hReach : Reach (systemFlatProcess W) x₀ x) :
    Dom x₀ → ∀ {s₀ : S}, R s₀ x₀ →
      ∃ s, Reach (systemFlatProcess M) s₀ s ∧ R s x := by
  obtain ⟨as, tr⟩ := hReach
  exact domainBackwardSimTraceRelated hInv hSim tr

/-- **Domain-Guarded Class 1 (`□ Safe`) Transfer (`actualInD` / `Invariant_W D`):**
When `Dom` is invariant under `systemFlatProcess W` and `DomainBackwardSim W M Dom R` holds,
`ViabilityKernel (systemFlatProcess M) SafeM s₀` transfers to `W` whenever `Dom x₀`. -/
theorem dGuidedBackwardSimTransfersBoxSafe {W : Guarantee.System X ActW D C}
    {M : Guarantee.System S ActM D C} {Dom : X → Prop} {R : S → X → Prop}
    {SafeM : S → Prop} {SafeW : X → Prop}
    (hInv : Invariant (systemFlatProcess W) Dom)
    (hSim : DomainBackwardSim W M Dom R)
    (hSafe : SafePullback R SafeM SafeW)
    {s₀ : S} {x₀ : X} (hDom0 : Dom x₀) (hRel : R s₀ x₀)
    (hKernM : ViabilityKernel (systemFlatProcess M) SafeM s₀) :
    ViabilityKernel (systemFlatProcess W) SafeW x₀ := by
  intro x hReachW
  obtain ⟨s, hReachM, hRsx⟩ := domainBackwardSimReachRelated hInv hSim hReachW hDom0 hRel
  exact hSafe s x hRsx (hKernM s hReachM)

/-- Domain grounding: every state in the handoff range `B` satisfies the domain invariant `Dom`. -/
abbrev Grounds {X : Type u} (B : Handoff.Range X) (Dom : X → Prop) : Prop :=
  ∀ x, B.mem x → Dom x

/-- Certificate for `M₁`-level domain-guarded `□ Safe` transfer from `M` at `s₀` to `W`. -/
def M1DomTransferCert
    (W : Guarantee.System X ActW D C) (M : Guarantee.System S ActM D C)
    (Dom : X → Prop) (R : S → X → Prop)
    (SafeM : S → Prop) (SafeW : X → Prop) (s₀ : S) : Prop :=
  Invariant (systemFlatProcess W) Dom ∧
  DomainBackwardSim W M Dom R ∧
  SafePullback R SafeM SafeW ∧
  ViabilityKernel (systemFlatProcess M) SafeM s₀

/-- Soundness of domain-grounded transfer: any `M1DomTransferCert` paired with `Grounds B Dom`
transfers `ViabilityKernel` (`□ Safe`) from `M` to every `B`-admissible initial state `x₀` related
to `s₀`. -/
theorem groundedTransferSound {W : Guarantee.System X ActW D C}
    {M : Guarantee.System S ActM D C} {Dom : X → Prop} {R : S → X → Prop}
    {SafeM : S → Prop} {SafeW : X → Prop} {s₀ : S} {B : Handoff.Range X}
    (hCert : M1DomTransferCert W M Dom R SafeM SafeW s₀)
    (hGrounds : Grounds B Dom) :
    ∀ x₀, B.mem x₀ → R s₀ x₀ → ViabilityKernel (systemFlatProcess W) SafeW x₀ := by
  intro x₀ hx₀ hRel
  exact dGuidedBackwardSimTransfersBoxSafe hCert.1 hCert.2.1 hCert.2.2.1
    (hGrounds x₀ hx₀) hRel hCert.2.2.2

/-- Exact `↔` characterization of `Grounds B Dom` (`ΔΦ_min` domain grounding):
under non-triviality (`∀ x : X, ∃ y : X, y ≠ x`) and constructive double-negation stability
(`∀ x, ¬ ¬ Dom x → Dom x`), `Grounds B Dom` holds if and only if every `M1DomTransferCert`
universally transfers `ViabilityKernel` to every `B`-mem state `x₀` related to `s₀`. -/
theorem groundingIffUniversalTransfer {X : Type u}
    (B : Handoff.Range X) (Dom : X → Prop)
    (hNonTriv : ∀ x : X, ∃ y : X, y ≠ x)
    (hStable : ∀ x, ¬ ¬ Dom x → Dom x) :
    Grounds B Dom ↔
      ∀ {S ActM ActW D C : Type u}
        (W : Guarantee.System X ActW D C) (M : Guarantee.System S ActM D C)
        (R : S → X → Prop) (SafeM : S → Prop) (SafeW : X → Prop) (s₀ : S),
        M1DomTransferCert W M Dom R SafeM SafeW s₀ →
        ∀ x₀, B.mem x₀ → R s₀ x₀ → ViabilityKernel (systemFlatProcess W) SafeW x₀ := by
  constructor
  · intro hGrounds S ActM ActW D C W M R SafeM SafeW s₀ hCert
    exact groundedTransferSound hCert hGrounds
  · intro hUniv xAct hxAct
    obtain ⟨xBad, hxBad⟩ := hNonTriv xAct
    let W : Guarantee.System X PUnit.{u + 1} PUnit.{u + 1} PUnit.{u + 1} :=
      ⟨fun _ => ⟨fun x _ y => ¬ Dom x ∧ x = xAct ∧ y = xBad⟩, fun _ _ => True⟩
    let M : Guarantee.System PUnit.{u + 1} PUnit.{u + 1} PUnit.{u + 1} PUnit.{u + 1} :=
      ⟨fun _ => ⟨fun _ _ _ => False⟩, fun _ _ => True⟩
    let SafeM : PUnit.{u + 1} → Prop := fun _ => True
    let SafeW : X → Prop := fun x => x = xAct
    let R : PUnit.{u + 1} → X → Prop := fun _ x => x = xAct
    have hInv : Invariant (systemFlatProcess W) Dom := by
      intro x _ _ hStep hDom
      exact False.elim (hStep.1 hDom)
    have hSim : DomainBackwardSim W M Dom R := by
      intro x _ _ _ hDom hStep _ _
      exact False.elim (hStep.1 hDom)
    have hSafe : SafePullback R SafeM SafeW := fun _ _ hR _ => hR
    have hKernM : ViabilityKernel (systemFlatProcess M) SafeM PUnit.unit := fun _ _ => trivial
    have hViab : ViabilityKernel (systemFlatProcess W) SafeW xAct :=
      hUniv W M R SafeM SafeW PUnit.unit ⟨hInv, hSim, hSafe, hKernM⟩ xAct hxAct rfl
    apply hStable xAct
    intro hNotDom
    have hStep : (systemFlatProcess W).step xAct (PUnit.unit, PUnit.unit) xBad :=
      ⟨hNotDom, rfl, rfl⟩
    exact hxBad (hViab xBad (Reach.ofStep hStep))

end DomainSystemTransfer

/-! ### Sharp Counterexamples for Class 1 and Class 2 -/

inductive ModelSt where
  | start | good

inductive WrapSt where
  | wStart | wGood | wBad

inductive WrapAct where
  | stay | crash

def ceModelSys : Guarantee.System ModelSt Unit Unit Unit where
  move _ := ⟨fun s _ t => (s = .start ∨ s = .good) ∧ t = .good⟩
  ask _ _ := True

def ceWrapSys : Guarantee.System WrapSt WrapAct Unit Unit where
  move _ :=
    ⟨fun w a w' =>
      (w = .wStart ∧ a = .stay ∧ w' = .wGood) ∨
      (w = .wStart ∧ a = .crash ∧ w' = .wBad) ∨
      (w = .wGood ∧ a = .stay ∧ w' = .wGood)⟩
  ask _ _ := True

def ceRel : ModelSt → WrapSt → Prop
  | .start, .wStart => True
  | .start, .wGood => False
  | .start, .wBad => False
  | .good, .wStart => False
  | .good, .wGood => True
  | .good, .wBad => False

def ceSafeM (_ : ModelSt) : Prop := True

def ceSafeW : WrapSt → Prop
  | .wStart => True
  | .wGood => True
  | .wBad => False

/-- **Sharp Counterexample 1 (`alternatingSimFailsBoxSafe`):**
`Guarantee.Simulation ceModelSys ceWrapSys ceRel` holds (`ceRel .start .wStart` transfers
all `Guarantee.Can` properties forward), `ceSafeM` holds globally (and `OpenFuture` holds on `M`),
`SafePullback ceRel ceSafeM ceSafeW` holds, YET `□ Safe` (`ViabilityKernel`) FAILS on
`systemFlatProcess ceWrapSys` at `.wStart` because `ceWrapSys` has an extra `.crash` transition
to `.wBad`! -/
theorem alternatingSimFailsBoxSafe :
    Guarantee.Simulation ceModelSys ceWrapSys ceRel ∧
    ceRel .start .wStart ∧
    SafePullback ceRel ceSafeM ceSafeW ∧
    ViabilityKernel (systemFlatProcess ceModelSys) ceSafeM .start ∧
    ¬ ViabilityKernel (systemFlatProcess ceWrapSys) ceSafeW .wStart := by
  refine ⟨?_, trivial, ?_, ?_, ?_⟩
  · intro s w hRel
    refine ⟨fun _ h => h, fun _ a _ => ?_⟩
    cases s <;> cases w <;> cases hRel
    · refine ⟨WrapAct.stay, ⟨WrapSt.wGood, Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      intro w' hW
      rcases hW with ⟨_, _, rfl⟩ | ⟨_, hCr, _⟩ | ⟨hWg, _, _⟩
      · exact ⟨ModelSt.good, ⟨Or.inl rfl, rfl⟩, trivial⟩
      · cases hCr
      · cases hWg
    · refine ⟨WrapAct.stay, ⟨WrapSt.wGood, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩, ?_⟩
      intro w' hW
      rcases hW with ⟨hWs, _, _⟩ | ⟨hWs, _, _⟩ | ⟨_, _, rfl⟩
      · cases hWs
      · cases hWs
      · exact ⟨ModelSt.good, ⟨Or.inr rfl, rfl⟩, trivial⟩
  · intro s w hRel _
    cases s <;> cases w <;> first | exact trivial | exact False.elim hRel
  · intro _ _
    exact trivial
  · intro hKern
    have hBad : ceSafeW .wBad :=
      hKern .wBad (Reach.ofStep (a := ((), WrapAct.crash)) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    exact hBad

/-- **Sharp Counterexample 2 (`forwardOnlyFailsOpenFuture`):**
`ForwardTransport` holds from `systemFlatProcess ceModelSys` to `systemFlatProcess ceWrapSys`
(preserving existential `Reach`), `ceSafeM` and `RecoverPullback ceRel ceSafeM ceSafeW` hold,
and `OpenFuture` holds on `ceModelSys` at `.start` — YET `OpenFuture` FAILS on
`systemFlatProcess ceWrapSys` at `.wStart` because `.crash` reaches `.wBad`! -/
theorem forwardOnlyFailsOpenFuture :
    ForwardTransport (systemFlatProcess ceModelSys) (systemFlatProcess ceWrapSys) ceRel ∧
    SafePullback ceRel ceSafeM ceSafeW ∧
    RecoverPullback ceRel ceSafeM ceSafeW ∧
    ceRel .start .wStart ∧
    OpenFuture (systemFlatProcess ceModelSys) ceSafeM ceSafeM .start ∧
    ¬ OpenFuture (systemFlatProcess ceWrapSys) ceSafeW ceSafeW .wStart := by
  have hSafePull : SafePullback ceRel ceSafeM ceSafeW := by
    intro s w hRel _
    cases s <;> cases w <;> first | exact trivial | exact False.elim hRel
  refine ⟨?_, hSafePull, hSafePull, trivial, ?_, ?_⟩
  · intro s w hRel _ s' hStep
    cases s <;> cases w <;> cases hRel
    · rcases hStep with ⟨_, rfl⟩
      exact ⟨((), WrapAct.stay), WrapSt.wGood, Or.inl ⟨rfl, rfl, rfl⟩, trivial⟩
    · rcases hStep with ⟨_, rfl⟩
      exact ⟨((), WrapAct.stay), WrapSt.wGood, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩), trivial⟩
  · intro t _
    cases t
    · exact ⟨trivial, ModelSt.good, Reach.ofStep (a := ((), ())) ⟨Or.inl rfl, rfl⟩, trivial⟩
    · exact ⟨trivial, ModelSt.good, Reach.ofStep (a := ((), ())) ⟨Or.inr rfl, rfl⟩, trivial⟩
  · intro hOpen
    have hBad : ceSafeW .wBad :=
      (hOpen .wBad (Reach.ofStep (a := ((), WrapAct.crash)) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))).1
    exact hBad

/-- Wrapper state space separating safety from recovery: `.rwTrap` is globally safe yet absorbing. -/
inductive RecWrapSt where
  | rwStart | rwRecover | rwTrap

inductive RecWrapAct where
  | stay | trap

def recModelSys : Guarantee.System ModelSt Unit Unit Unit where
  move _ := ⟨fun s _ t => (s = .start ∨ s = .good) ∧ t = .good⟩
  ask _ _ := True

def recWrapSys : Guarantee.System RecWrapSt RecWrapAct Unit Unit where
  move _ :=
    ⟨fun w a w' =>
      (w = .rwStart ∧ a = .stay ∧ w' = .rwRecover) ∨
      (w = .rwStart ∧ a = .trap ∧ w' = .rwTrap) ∨
      (w = .rwRecover ∧ a = .stay ∧ w' = .rwRecover) ∨
      (w = .rwTrap ∧ a = .trap ∧ w' = .rwTrap)⟩
  ask _ _ := True

def recRel : ModelSt → RecWrapSt → Prop
  | .start, .rwStart => True
  | .start, .rwRecover => False
  | .start, .rwTrap => False
  | .good, .rwStart => False
  | .good, .rwRecover => True
  | .good, .rwTrap => False

def recRecoverM : ModelSt → Prop
  | .start => False
  | .good => True

def recSafeW (_ : RecWrapSt) : Prop := True

def recRecoverW : RecWrapSt → Prop
  | .rwStart => False
  | .rwRecover => True
  | .rwTrap => False

/-- **Safe Dead-End Recovery Counterexample (`forwardOnlyFailsSafeRecoveryOpenFuture`):**
Strict separation of `OpenFuture` recovery from global safety (`ViabilityKernel`):
`recWrapSys` is globally safe (`ViabilityKernel` holds at `.rwStart`), satisfies
`ForwardTransport` + `SafePullback` + `RecoverPullback`, and `recModelSys` satisfies
`OpenFuture` with strict recovery `recRecoverM` — YET `OpenFuture` STILL FAILS on `recWrapSys`
because `.trap` enters the safe absorbing trap `.rwTrap` from which `recRecoverW` is unreachable. -/
theorem forwardOnlyFailsSafeRecoveryOpenFuture :
    ForwardTransport (systemFlatProcess recModelSys) (systemFlatProcess recWrapSys) recRel ∧
    SafePullback recRel ceSafeM recSafeW ∧
    RecoverPullback recRel recRecoverM recRecoverW ∧
    recRel .start .rwStart ∧
    ViabilityKernel (systemFlatProcess recWrapSys) recSafeW .rwStart ∧
    OpenFuture (systemFlatProcess recModelSys) ceSafeM recRecoverM .start ∧
    ¬ OpenFuture (systemFlatProcess recWrapSys) recSafeW recRecoverW .rwStart := by
  have hSafePull : SafePullback recRel ceSafeM recSafeW := fun _ _ _ _ => trivial
  have hRecPull : RecoverPullback recRel recRecoverM recRecoverW := by
    intro s w hRel hRec
    cases s <;> cases w <;> first | exact trivial | exact False.elim hRel | exact hRec
  refine ⟨?_, hSafePull, hRecPull, trivial, fun _ _ => trivial, ?_, ?_⟩
  · intro s w hRel _ s' hStep
    cases s <;> cases w <;> cases hRel
    · rcases hStep with ⟨_, rfl⟩
      exact ⟨((), RecWrapAct.stay), RecWrapSt.rwRecover, Or.inl ⟨rfl, rfl, rfl⟩, trivial⟩
    · rcases hStep with ⟨_, rfl⟩
      exact ⟨((), RecWrapAct.stay), RecWrapSt.rwRecover, Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)), trivial⟩
  · intro t _
    cases t
    · exact ⟨trivial, ModelSt.good, Reach.ofStep (a := ((), ())) ⟨Or.inl rfl, rfl⟩, trivial⟩
    · exact ⟨trivial, ModelSt.good, Reach.ofStep (a := ((), ())) ⟨Or.inr rfl, rfl⟩, trivial⟩
  · intro hOpen
    obtain ⟨_, u, hReachTrap, hRecU⟩ :=
      hOpen .rwTrap (Reach.ofStep (a := ((), RecWrapAct.trap)) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    have hStayTrap : ∀ {a b : RecWrapSt}, Reach (systemFlatProcess recWrapSys) a b →
        a = .rwTrap → b = .rwTrap := by
      intro a b hR
      obtain ⟨as, tr⟩ := hR
      induction tr with
      | nil => exact fun h => h
      | @cons x y z act _ hSt _ ih =>
        intro hX
        subst hX
        rcases hSt with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, hZ⟩
        · cases h0
        · cases h0
        · cases h0
        · exact ih hZ
    rw [hStayTrap hReachTrap rfl] at hRecU
    exact hRecU

/-! ## 2. `lossyFaceSeal` Rules 1–3 with Bidirectional `SameTimed` -/

/-- Explicit timed state `(clock, budget, state)` tracking irreversible clock and budget. -/
abbrev TimedState (S : Type u) : Type u := Nat × Nat × S

/-- Bidirectional observational equivalence on `TimedState` under deterministic outer actions
via two-way `Guarantee.Transfers` (equivalent to `Continuation.Same`). -/
def SameTimed {S D C : Type u}
    (step : TimedState S → D → TimedState S) (ask : C → TimedState S → Prop)
    (x y : TimedState S) : Prop :=
  let M := Guarantee.deterministic step ask
  Guarantee.Transfers M M x y ∧ Guarantee.Transfers M M y x

theorem sameTimedIffContinuationSame {S D C : Type u}
    (step : TimedState S → D → TimedState S) (ask : C → TimedState S → Prop)
    (x y : TimedState S) :
    SameTimed step ask x y ↔ Continuation.Same step ask x y :=
  (Guarantee.sameIff step ask x y).symm

/-- Rule 1 precheck: `embed` is a right-inverse of `face` on `Range`. -/
def FaceEmbedSection {S_in Z : Type u} (face : S_in → Z) (embed : Z → S_in) : Prop :=
  ∀ z, face (embed z) = z

/-- Rule 2 (outer lossless equivalence against an independent reference `idealUnseal`):
on reachable `(f, s_in)`, sealing agrees two-way in `SameTimed` with `idealUnseal f s_in`,
so outer atomic queries and outer `Guarantee.Test` / finite-word runs are preserved both ways. -/
theorem lossySealRule2Transfers {S_in S_out F D C : Type u}
    (stepOut : TimedState S_out → D → TimedState S_out)
    (askOut : C → TimedState S_out → Prop)
    (sealFn : F → TimedState S_in → TimedState S_out)
    (idealUnseal : F → TimedState S_in → TimedState S_out)
    {f : F} {s_in : TimedState S_in}
    (hEq : SameTimed stepOut askOut (sealFn f s_in) (idealUnseal f s_in)) :
    (∀ (w : List D) (c : C),
      askOut c (w.foldl stepOut (sealFn f s_in)) ↔
      askOut c (w.foldl stepOut (idealUnseal f s_in))) ∧
    (∀ (V : Type u) (e : V → Guarantee.Test D C V) (v : V),
      Gfp (Guarantee.unfoldTest (Guarantee.deterministic stepOut askOut) e)
        (v, sealFn f s_in) ↔
      Gfp (Guarantee.unfoldTest (Guarantee.deterministic stepOut askOut) e)
        (v, idealUnseal f s_in)) := by
  have hSame : Continuation.Same stepOut askOut (sealFn f s_in) (idealUnseal f s_in) :=
    (sameTimedIffContinuationSame stepOut askOut _ _).mp hEq
  refine ⟨fun w c => hSame (w, c), fun V e v => ?_⟩
  constructor
  · exact Guarantee.greatestTransfer _ _ hEq.1 e v
  · exact Guarantee.greatestTransfer _ _ hEq.2 e v

/-- Rule 3 (cross-space `S_in ≠ S_out`): any `Guarantee.Simulation` witness `K` populated on
reachable inputs by `sealFn` transfers every positive `Guarantee.Test` to the sealed outer state. -/
theorem lossySealRule3CrossSpaceSim {S_in S_out F A B D C : Type u}
    (sysIn : Guarantee.System S_in A D C) (sysOut : Guarantee.System S_out B D C)
    (sealFn : F → S_in → S_out) (ReachIn : S_in → Prop) (K : S_in → S_out → Prop)
    (hSim : Guarantee.Simulation sysIn sysOut K)
    (hCov : ∀ f s_in, ReachIn s_in → K s_in (sealFn f s_in))
    {f : F} {s_in : S_in} (hReach : ReachIn s_in)
    (V : Type u) (e : V → Guarantee.Test D C V) (v : V) :
    Gfp (Guarantee.unfoldTest sysIn e) (v, s_in) →
    Gfp (Guarantee.unfoldTest sysOut e) (v, sealFn f s_in) :=
  Guarantee.greatestTransfer sysIn sysOut ⟨K, hSim, hCov f s_in hReach⟩ e v

inductive SwapOp where
  | swap

def swapInnerStep (st : TimedState (Bool × Bool)) : SwapOp → TimedState (Bool × Bool)
  | .swap => (st.1 + 1, st.2.1, (st.2.2.2, st.2.2.1))

def swapInnerAsk (_ : Unit) (st : TimedState (Bool × Bool)) : Prop :=
  st.2.2.1 = true

def ceFace (p : Bool × Bool) : Bool := p.1
def ceEmbed (b : Bool) : Bool × Bool := (b, false)
def ceTimedSeal (_ : Unit) (st : TimedState (Bool × Bool)) : TimedState (Bool × Bool) :=
  (st.1, st.2.1, ceEmbed (ceFace st.2.2))
def ceIdealUnseal (_ : Unit) (st : TimedState (Bool × Bool)) : TimedState (Bool × Bool) := st

/-- **Sharp Counterexample 3 (`selfRefEmbedFailsOuterSwap`):**
Self-referential `embed ∘ face` satisfies Rule 1 (`ceFace (ceEmbed b) = b` and even
`ceTimedSeal () (ceTimedSeal () s) = ceTimedSeal () s`), YET at `s_in = (0, 1, (false, true))`
it FAILS bidirectional `SameTimed` against `ceIdealUnseal` under one `.swap` operation! -/
theorem selfRefEmbedFailsOuterSwap :
    FaceEmbedSection ceFace ceEmbed ∧
    (∀ st : TimedState (Bool × Bool), ceTimedSeal () (ceTimedSeal () st) = ceTimedSeal () st) ∧
    ¬ SameTimed swapInnerStep swapInnerAsk
        (ceTimedSeal () (0, 1, (false, true)))
        (ceIdealUnseal () (0, 1, (false, true))) := by
  refine ⟨fun b => rfl, fun st => rfl, ?_⟩
  intro hSame
  have hCont := (sameTimedIffContinuationSame swapInnerStep swapInnerAsk _ _).mp hSame
  have hAtSwap := (hCont ([.swap], ())).mpr rfl
  exact Bool.noConfusion hAtSwap

/-! ## 3. `NonVacResetsOn`: All-Prefix Non-Dead-Branch Reset -/

/-- All prefixes of action word `ws` remain inside `guard` and preserve `Enabled` everywhere along
every reachable branching path starting from `s`. -/
def AllPrefixesSafeAndEnabled {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) : S → List A → Prop
  | s, [] => guard s
  | s, a :: ws =>
    guard s ∧ Enabled P s a ∧ ∀ t, P.step s a t → AllPrefixesSafeAndEnabled P guard t ws

/-- Non-vacuous reset criterion: `Ad` is inhabited, every admitted state respects `guard`,
every prefix of `ws` is enabled and guard-safe on all reachable branches, and every terminal state
after `ws` reads `z` under `q`. -/
def NonVacResetsOn {S : Type u} {A : Type v} {O : Type w}
    (P : Process S A) (Ad : S → Prop) (guard : S → Prop) (q : S → O)
    (ws : List A) (z : O) : Prop :=
  (∃ s, Ad s) ∧
  ∀ s, Ad s → guard s ∧ AllPrefixesSafeAndEnabled P guard s ws ∧
    ∀ t, Trace P s ws t → q t = z

theorem allPrefixesProducesWitness {S : Type u} {A : Type v}
    (P : Process S A) (guard : S → Prop) (ws : List A) :
    ∀ s, AllPrefixesSafeAndEnabled P guard s ws → ∃ t, Trace P s ws t ∧ guard t := by
  induction ws with
  | nil =>
    intro s hSafe
    exact ⟨s, Trace.nil s, hSafe⟩
  | cons a ws ih =>
    intro s ⟨_, ⟨m, hStep⟩, hNext⟩
    obtain ⟨t, hTr, hGt⟩ := ih m (hNext m hStep)
    exact ⟨t, Trace.cons hStep hTr, hGt⟩

/-- **`NonVacResetsOn` Non-Vacuity Theorem:**
Every `NonVacResetsOn` witness genuinely reaches a terminal `guard`-safe state with `q t = z`. -/
theorem nonVacResetsOnReachesTarget {S : Type u} {A : Type v} {O : Type w}
    {P : Process S A} {Ad : S → Prop} {guard : S → Prop} {q : S → O}
    {ws : List A} {z : O} (hReset : NonVacResetsOn P Ad guard q ws z) :
    ∃ s t, Ad s ∧ Trace P s ws t ∧ guard t ∧ q t = z := by
  obtain ⟨⟨s, hs⟩, hAll⟩ := hReset
  obtain ⟨_, hPref, hRead⟩ := hAll s hs
  obtain ⟨t, hTr, hGt⟩ := allPrefixesProducesWitness P guard ws s hPref
  exact ⟨s, t, hs, hTr, hGt, hRead t hTr⟩

def deadResetProc : Process Bool Unit where
  step _ _ _ := False

/-- **Sharp Counterexample 4 (`deadBranchVacuousResetCounterexample`):**
Dropping the all-prefix `Enabled` clause allows a dead-branch process to vacuously satisfy
"all `ws`-terminal states satisfy `q t = true`", while `NonVacResetsOn` strictly rejects it. -/
theorem deadBranchVacuousResetCounterexample :
    (∀ s t, (s = false) → Trace deadResetProc s [()] t → t = true) ∧
    (∀ s t, (s = false) → ¬ Trace deadResetProc s [()] t) ∧
    ¬ NonVacResetsOn deadResetProc (fun s => s = false) (fun _ => True) id [()] true := by
  refine ⟨?_, ?_, ?_⟩
  · intro s t _ hTr
    cases hTr with
    | cons hStep _ => exact False.elim hStep
  · intro s t _ hTr
    cases hTr with
    | cons hStep _ => exact False.elim hStep
  · rintro ⟨⟨s, hs⟩, hAll⟩
    have hEn := (hAll s hs).2.1.2.1
    obtain ⟨t, hFalse⟩ := hEn
    exact hFalse

end Dao.Core.Communication.CrossModelTransfer
