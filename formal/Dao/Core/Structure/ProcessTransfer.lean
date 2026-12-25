import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines

set_option autoImplicit false
set_option genInjectivity false

/-!
# Process simulation and transfer across models

**Main theorem.** `backwardSimTransfersBoxSafe`: a non-alternating backward simulation from a
wrapper process `W` into a model process `M`, together with a safety pullback along the state
relation, transfers the viability kernel of `M` back to `W`.

**Main theorem.** `twoWayTransferPreservesOpenFuture`: combining backward simulation `W → M`
with forward witness transport `M → W`, safety pullback, and recovery pullback transfers
`OpenFuture` from `M` to `W`.

These nine process-level transfer definitions and theorems were factored out of
`Dao.Core.Communication.CrossModelTransfer` into the structural layer so that
`TransformDynamicsBridge` and `UnifiedDynamicsBus` depend only on `Kernel`, `Dissipation`, and
`Structure`, keeping the `Core` folder dependency graph acyclic. `CrossModelTransfer` re-exports
every name definitionally for compatibility.
-/

namespace Dao.Core.Structure.ProcessTransfer

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines

universe u v w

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

theorem backwardSimReachRelated {W : Process X ActW} {M : Process S ActM} {R : S → X → Prop}
    (hSim : BackwardSim W M R) {x₀ x : X} (hReach : Reach W x₀ x) :
    ∀ {s₀ : S}, R s₀ x₀ → ∃ s, Reach M s₀ s ∧ R s x := by
  intro s₀ hR0
  have inv : Invariant W (fun y => ∃ s, Reach M s₀ s ∧ R s y) := by
    rintro y a z hStep ⟨s, hReachM, hRel⟩
    obtain ⟨b, s', hMStep, hRel'⟩ := hSim y a z hStep s hRel
    exact ⟨s', hReachM.trans (Reach.ofStep hMStep), hRel'⟩
  exact inv.reach hReach ⟨s₀, Reach.refl M s₀, hR0⟩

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

/-- **Class 2a (`Reach`) Transfer Theorem:**
Forward witness transport `M → W` pushes every finite reachability path in `M`
into a matching reachability path in `W`. -/
theorem forwardTransportTransfersReach {M : Process S ActM} {W : Process X ActW}
    {R : S → X → Prop} (hFwd : ForwardTransport M W R)
    {s₀ t : S} (hReachM : Reach M s₀ t) :
    ∀ {x₀ : X}, R s₀ x₀ → ∃ u, Reach W x₀ u ∧ R t u := by
  have hSim : BackwardSim M W (fun x s => R s x) :=
    fun s a t hStep x hRel => hFwd s x hRel a t hStep
  intro x₀ hRel
  exact backwardSimReachRelated hSim hReachM hRel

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

end Dao.Core.Structure.ProcessTransfer
