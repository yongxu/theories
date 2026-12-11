import Dao.Core.JointKernel
import Dao.Core.ScaleUnit

/-!
# A Unit as a Triple with an Inhabited Body (`Dao.Core.Unit`)

A `Triple` is a process, a window and a guard. Its `body` is the joint kernel
(`Dao.Core.JointKernel`) of "guard and can still step", with `CanStep` taken in the triple's own
process: the largest set inside that live guard closed under the triple's steps and under the
fibres of its window. A `ZiCore` is a triple together with one state in its body. `Triple.AsWhole`
is the separate condition that states with equal reading have, under each action, steps to equal
readings; under it and a guard read through the window, the body is the pull-back of the live
kernel of the observed process (`Triple.bodyIffOuter`).

These are definitions over the standard theory of knowledge and time on a transition system,
formalised with strictly `#[]` axioms; no new mathematics is claimed. The body speaks only of
persisting without a split under the window. It does not say that an exact process on readings
exists (an inhabited body does not give `AsWhole`), and it says nothing about channels or
ledgers: `ofZi` forgets nine of the twelve fields of `ScaleUnit.Zi`, and
`Zi.ViableBasin` does not mention the window at all. The closing `example`s record which existing
statements are instances of the two certificate lemmas; each is as short when proved directly.
-/

namespace Dao.Core.Unit

open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.JointKernel
open Dao.Core.ScaleUnit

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

/-- If `T.AsWhole` holds and the guard is `g` read through the window, then `s` is in the body if
and only if `T.window s` is in the invariance kernel of "`g` and can step" for `T.outer`. -/
theorem Triple.bodyIffOuter (T : Triple S A O) (g : O → Prop)
    (hG : ∀ a, T.guard a ↔ g (T.window a)) (hI : T.AsWhole) (s : S) :
    T.body s ↔
      ViabilityKernel T.outer (fun r => g r ∧ CanStep T.outer r) (T.window s) :=
  (jointKernelCongr T.proc T.window
     (G := T.liveGuard) (G' := fun a => g (T.window a) ∧ CanStep T.proc a)
     (fun a => ⟨fun ha => ⟨(hG a).mp ha.1, ha.2⟩, fun ha => ⟨(hG a).mpr ha.1, ha.2⟩⟩) s).trans
    (jointLiveIffObservedLive T.proc T.window g (canStepClosedOfFiberLift hI) s)

end Core

/-! ## 2. The triple of a `ScaleUnit.Zi`, and existing statements as instances -/

section OfZi

variable {State : Type u} {Outer : Type y} {Act : Type w}
variable {Chan : Type v} {ChanVal : Type x} {V : Type q}

/-- The process, horizon and guard of a `Zi`; the other nine fields are forgotten. -/
def ofZi (Z : Zi State Outer Act Chan ChanVal V) : Triple State Act Outer :=
  ⟨Z.toProcess, Z.horizon, Z.guard⟩

/-- `Zi.ViableBasin` is `BestSound` at the step relation, by definition; the horizon does not
occur in it. -/
example (Z : Zi State Outer Act Chan ChanVal V) (s : State) :
    Z.ViableBasin s = BestSound Z.stepRel Z.guard s :=
  rfl

/-- `Zi.ViableBasin` is the invariance kernel of the guard of `ofZi Z`. -/
example (Z : Zi State Outer Act Chan ChanVal V) (s : State) :
    Z.ViableBasin s ↔ ViabilityKernel (ofZi Z).proc (ofZi Z).guard s :=
  kernelIffGfp.symm

/-- The last clause of `ScaleUnit.yunSplitBreaksMacroZi` (a sound certificate on readings rejects
a reading shared with a state outside the basin) is `knowsAlwaysLargest` at that reading. -/
example (Z : Zi State Outer Act Chan ChanVal V) {b : Outer} {sSafe sDrained : State}
    (hSafeYun : YunPreimage Z.horizon b sSafe) (hDrainYun : YunPreimage Z.horizon b sDrained)
    (hDrainDead : ¬ Z.ViableBasin sDrained) :
    ∀ cert : Outer → Prop, (∀ s : State, cert (Z.horizon s) → Z.ViableBasin s) → ¬ cert b :=
  fun cert hSound hb =>
    hDrainDead (kernelIffGfp.mp
      (knowsAlwaysLargest (P := Z.toProcess) (q := Z.horizon) (G := Z.guard)
        (K := fun a => cert (Z.horizon a))
        (fun _ ha _ e => Eq.subst (motive := cert) e ha)
        (fun a ha => kernelIffGfp.mpr (hSound a ha))
        sSafe (Eq.subst (motive := cert) hSafeYun.symm hb)
        sDrained (hSafeYun.trans hDrainYun.symm)))

/-- On `ScaleUnit.hiddenDrainDemoZi` the basin is inhabited (`hiddenDrainSplitsYunWitness`) and
the joint kernel of the guard through the horizon is empty. -/
example : ∀ s, ¬ JointKernel hiddenDrainDemoZi.toProcess hiddenDrainDemoZi.horizon
    hiddenDrainDemoZi.guard s :=
  fun s h =>
    have j : (withJumps hiddenDrainDemoZi.toProcess hiddenDrainDemoZi.horizon).step
        s none (s.1, 0) := rfl
    Nat.not_succ_le_zero 0 (h (s.1, 0) (Reach.ofStep j))

end OfZi

/-- The second half of `Persistence.kernelLargest` is `jointKernelLargest` at the identity
window. -/
example {S : Type u} {A : Type v} (P : Process S A) (G K : S → Prop)
    (cert : ViabilityCert P G K) (s : S) (h : K s) : ViabilityKernel P G s :=
  jointKernelSubKernel P (fun a : S => a) G s
    (jointKernelLargest cert (fun _ ha _ e => Eq.subst (motive := K) e ha) s h)

end Dao.Core.Unit
