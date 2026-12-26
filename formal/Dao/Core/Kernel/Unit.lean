prelude
import Dao.Core.Kernel.JointKernel

set_option genInjectivity false

/-!
# A Unit as a Triple with an Inhabited Body

**Main theorem.** `Triple.outerExactIff`: for a guard read through the window, the outer live kernel recovers the body exactly when every state it accepts can actually step.

A `Triple` is a process, a window and a guard. Its `body` is the joint kernel
(`Dao.Core.Kernel.JointKernel`) of "guard and can still step", with `CanStep` taken in the triple's own
process: the largest set inside that live guard closed under the triple's steps and under the
fibres of its window. A `ZiCore` is a triple together with one state in its body. `Triple.AsWhole`
is the separate condition that states with equal reading have, under each action, steps to equal
readings. For a guard read through the window, the outer live kernel recovers the body exactly
when each state it accepts can actually step (`Triple.outerExactIff`). Matching every labelled
step suffices for this (`Triple.bodyIffOuter`).

These are definitions over the standard theory of knowledge and time on a transition system;
no new mathematics is claimed. The body speaks only of
persisting without a split under the window. It does not say that an exact process on readings
exists (an inhabited body does not give `AsWhole`), and it says nothing about channels or ledgers
(see `ofZi` in `Dao.Core.Structure.CoupledWeb`).
-/

namespace Dao.Core.Kernel.Unit

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.JointKernel

universe u v w x y z q

/-! ## 1. Triple, body, `ZiCore`, `AsWhole` -/

section Core

variable {S : Type u} {A : Type v} {O : Type w}

/-- A process on `S` with actions `A`, a window from `S` to readings `O`, and a guard on `S`. -/
structure Triple (S : Type u) (A : Type v) (O : Type w) where
  proc : Process S A
  window : S → O
  guard : S → Prop

/-- The guard holds and some step of the triple's own process leaves the state. -/
def Triple.liveGuard (T : Triple S A O) (a : S) : Prop :=
  T.guard a ∧ CanStep T.proc a

/-- The joint kernel of the live guard: the states from which every state reachable by steps of
`T.proc` and by jumps inside the fibres of `T.window` satisfies `T.liveGuard`. -/
def Triple.body (T : Triple S A O) : S → Prop :=
  JointKernel T.proc T.window T.liveGuard

/-- The process on readings observed through the triple's window. -/
def Triple.outer (T : Triple S A O) : Process O A :=
  observedProcess T.proc T.window

/-- A triple together with a state in its body. -/
structure ZiCore (S : Type u) (A : Type v) (O : Type w) extends Triple S A O where
  seed : S
  alive : toTriple.body seed

/-- States with equal reading have, under each action, steps to equal readings. -/
def Triple.AsWhole (T : Triple S A O) : Prop :=
  FiberLift T.proc T.window

/-- `FiberLift P q` holds if and only if the steps of the observed process from `q s` under `a` are
exactly the readings of the steps of `P` from `s` under `a`, for every `s` and `a`. -/
theorem liftIffExactStep (P : Process S A) (q : S → O) :
    FiberLift P q ↔
      ∀ s a z, (observedProcess P q).step (q s) a z ↔ Exists fun t => P.step s a t ∧ q t = z :=
  ⟨fun hL s a _ =>
     ⟨fun ⟨r, t, hr, hStep, hz⟩ =>
        match hL s r hr.symm a t hStep with
        | ⟨s', hs', e⟩ => ⟨s', hs', e.trans hz⟩,
      fun ⟨t, hStep, hz⟩ => ⟨s, t, rfl, hStep, hz⟩⟩,
   fun h s t e a t' hStep => (h s a (q t')).mp ⟨t, t', e.symm, hStep, rfl⟩⟩

/-- The body lies in the live guard, is preserved by the steps of `T.proc`, and is closed under
the fibres of `T.window`. -/
theorem Triple.bodyCert (T : Triple S A O) :
    ViabilityCert T.proc T.liveGuard T.body ∧ Closed (fun a b => T.window a = T.window b) T.body :=
  jointKernelCert T.proc T.window T.liveGuard

/-- Every `K` inside the live guard that is preserved by the steps of `T.proc` and closed under
the fibres of `T.window` lies in the body. -/
theorem Triple.bodyLargest (T : Triple S A O) {K : S → Prop}
    (cert : ViabilityCert T.proc T.liveGuard K)
    (hCl : Closed (fun a b => T.window a = T.window b) K) : ∀ s, K s → T.body s :=
  jointKernelLargest cert hCl

/-- Readings from which every reachable reading satisfies the displayed guard and can step. -/
abbrev Triple.outerLive (T : Triple S A O) (g : O → Prop) : O → Prop :=
  ViabilityKernel T.outer (fun r => g r ∧ CanStep T.outer r)

/-- Going out needs only the forward implication for the guard. -/
theorem Triple.bodyToOuter (T : Triple S A O) (g : O → Prop)
    (hG : ∀ a, T.guard a → g (T.window a)) (s : S) :
    T.body s → T.outerLive g (T.window s) :=
  fun h => jointLiveToObservedLive T.proc T.window g s
    (ViabilityKernel.mono (guard := T.liveGuard) (fun a ha => ⟨hG a ha.1, ha.2⟩) h)

/-- With a readable guard, check progress only where the outer live kernel accepts.
No condition is needed on the other fibres. -/
theorem Triple.outerExactIff (T : Triple S A O) (g : O → Prop)
    (hG : ∀ a, T.guard a ↔ g (T.window a)) :
    (∀ s, T.body s ↔ T.outerLive g (T.window s)) ↔
      ∀ s, T.outerLive g (T.window s) → CanStep T.proc s :=
  ⟨fun agree s live => (T.bodyCert.1.within s ((agree s).mpr live)).2,
   fun progress s =>
     have cert := kernelCert T.outer (fun r => g r ∧ CanStep T.outer r)
     ⟨T.bodyToOuter g (fun t => (hG t).mp) s,
      T.bodyLargest (K := fun t => T.outerLive g (T.window t))
        ⟨fun t h => ⟨(hG t).mpr (cert.within _ h).1, progress t h⟩,
         fun t a u step h => cert.closed _ a _ ⟨t, u, rfl, step, rfl⟩ h⟩
        (fun _ h _ e => Eq.subst (motive := T.outerLive g) e h) s⟩⟩

/-- If `T.AsWhole` holds and the guard is `g` read through the window, then `s` is in the body if
and only if `T.window s` is in the invariance kernel of "`g` and can step" for `T.outer`. -/
theorem Triple.bodyIffOuter (T : Triple S A O) (g : O → Prop)
    (hG : ∀ a, T.guard a ↔ g (T.window a)) (hI : T.AsWhole) (s : S) :
    T.body s ↔
      ViabilityKernel T.outer (fun r => g r ∧ CanStep T.outer r) (T.window s) :=
  (T.outerExactIff g hG).mpr (fun t h =>
    (canStepObservedIff T.proc T.window (canStepClosedOfFiberLift hI) t).mpr
      (h _ (Reach.refl _ _)).2) s

end Core

/-- The second half of `Fixpoint.kernelLargest` is `jointKernelLargest` at the identity
window. -/
example {S : Type u} {A : Type v} (P : Process S A) (G K : S → Prop)
    (cert : ViabilityCert P G K) (s : S) (h : K s) : ViabilityKernel P G s :=
  jointKernelSubKernel P (fun a : S => a) G s
    (jointKernelLargest cert (fun _ ha _ e => Eq.subst (motive := K) e ha) s h)

end Dao.Core.Kernel.Unit
