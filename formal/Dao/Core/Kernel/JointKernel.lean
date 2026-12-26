prelude
import Dao.Core.Kernel.Fixpoint

set_option genInjectivity false

/-!
# Kernels of a Process Read Through a Window

**Main theorem.** `fourLevels`: `JointKernel P q G` implies `ViabilityKernel P (KnowsAlways P q G)`, which implies `KnowsAlways P q G`, which implies `ViabilityKernel P G`.

For a process `P`, a window `q : S → O` and a guard `G`, this module places four nested sets of
states, `JointKernel P q G ⊆ ViabilityKernel P (KnowsAlways P q G) ⊆ KnowsAlways P q G ⊆
ViabilityKernel P G`: the largest part of the guard closed under the steps and under the fibres of
the window, the states whose reader knows persistence at every reachable moment, the states whose
reader knows it now, and the states that persist. Each is the existing `Fixpoint.BestSound`
(`Gfp` of `guardBoxOp`) at the step relation, at the fibre relation, at their composites or at
their union. It gives the exact condition under which the invariance kernel of every guard on
readings is closed under the fibres (`ReachLift`), the exact condition under which `KnowsAlways`
lies in the joint kernel for every guard (`RecallLift`), the versions with progress (`CanStep`),
a four-state and a six-state model that separate the levels, and two small transfer lemmas.

This is the standard theory of knowledge and time over a transition system (the box of a union of
two relations against the composites of their boxes, with the frame conditions known as no
learning and perfect recall), formalised here on the library's own objects; no new mathematics is
claimed. It does not say that any given system satisfies either
lifting condition. The reader is memoryless: `KnowsAlways` quantifies over the states with the
current reading, not over histories, and nothing here speaks of policies. `JointKernel` is the
largest readable invariant, not the best one-time certificate through the window (that is
`KnowsAlways`). With progress the kernel of the observed process only bounds the joint kernel
from above (`observedLiveNotJointLive`).
-/

namespace Dao.Core.Kernel.JointKernel

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint

universe u v w x

/-! ## 1. Definitions -/

section Definitions

variable {S : Type u} {A : Type v} {O : Type w}

/-- The process `P` with one extra letter `none`, whose steps are the pairs of states with equal
reading under `q`. -/
def withJumps (P : Process S A) (q : S → O) : Process S (Option A) where
  step s o t := match o with
    | some a => P.step s a t
    | none => q s = q t

/-- The states from which every state reachable by steps of `P` and by jumps inside the fibres of
`q` satisfies `G`. -/
def JointKernel (P : Process S A) (q : S → O) (G : S → Prop) : S → Prop :=
  ViabilityKernel (withJumps P q) G

/-- The states `s` such that every state with the same reading under `q` is in the invariance
kernel of `G`. -/
def KnowsAlways (P : Process S A) (q : S → O) (G : S → Prop) (s : S) : Prop :=
  ∀ t, q s = q t → ViabilityKernel P G t

/-- The process on readings: `z` steps to `z'` under `a` when some state read as `z` steps under
`a` to some state read as `z'`. -/
def observedProcess (P : Process S A) (q : S → O) : Process O A where
  step z a z' := Exists fun s => Exists fun t => q s = z ∧ P.step s a t ∧ q t = z'

/-- Some step of `P` leaves `s`. -/
def CanStep (P : Process S A) (s : S) : Prop :=
  Exists fun a => Exists fun t => P.step s a t

/-- States with equal reading reach the same readings: whatever `t` reaches, `s` reaches a state
with the same reading. -/
def ReachLift (P : Process S A) (q : S → O) : Prop :=
  ∀ s t, q s = q t → ∀ t', Reach P t t' → Exists fun s' => Reach P s s' ∧ q s' = q t'

/-- A path followed by a jump can be replaced by a jump followed by a path: if `s` reaches `s'`
and `t'` has the reading of `s'`, some state with the reading of `s` reaches `t'`. -/
def RecallLift (P : Process S A) (q : S → O) : Prop :=
  ∀ s s' t', Reach P s s' → q s' = q t' → Exists fun t => q s = q t ∧ Reach P t t'

/-- States with equal reading have, under each action, steps to equal readings. -/
def FiberLift (P : Process S A) (q : S → O) : Prop :=
  ∀ s t, q s = q t → ∀ a t', P.step t a t' → Exists fun s' => P.step s a s' ∧ q s' = q t'

end Definitions

/-! ## 2. The joint kernel: certificate, largest, and `BestSound` at the union relation -/

section Joint

variable {S : Type u} {A : Type v} {O : Type w}

/-- `JointKernel P q G` lies in `G`, is preserved by every step of `P`, and is closed under the
fibres of `q`. -/
theorem jointKernelCert (P : Process S A) (q : S → O) (G : S → Prop) :
    ViabilityCert P G (JointKernel P q G) ∧
      Closed (fun a b => q a = q b) (JointKernel P q G) :=
  have c := kernelCert (withJumps P q) G
  ⟨⟨c.within, fun s a t h hs => c.closed s (some a) t h hs⟩,
   fun s hs t hEq => c.closed s none t hEq hs⟩

/-- Every `K` inside `G` that is preserved by the steps of `P` and closed under the fibres of `q`
lies in `JointKernel P q G`. -/
theorem jointKernelLargest {P : Process S A} {q : S → O} {G K : S → Prop}
    (cert : ViabilityCert P G K) (hCl : Closed (fun a b => q a = q b) K) :
    ∀ s, K s → JointKernel P q G s :=
  fun _ hs =>
    ViabilityCert.kernel (P := withJumps P q) (guard := G) (K := K)
      ⟨cert.within, fun s o t => match o with
        | some a => fun h hk => cert.closed s a t h hk
        | none => fun h hk => hCl s hk t h⟩ hs

/-- `JointKernel P q G` is `BestSound` for `G` at the union of the step relation of `P` and the
fibre relation of `q`. -/
theorem jointKernelIffBestSound (P : Process S A) (q : S → O) (G : S → Prop) (s : S) :
    JointKernel P q G s ↔ BestSound (fun a b => stepRel P a b ∨ q a = q b) G s :=
  ⟨SoundFor.withinBest (S := JointKernel P q G)
      ⟨fun a ha b hab => hab.elim
          (fun hStep => hStep.elim fun act st => (jointKernelCert P q G).1.closed a act b st ha)
          (fun e => (jointKernelCert P q G).2 a ha b e),
       (jointKernelCert P q G).1.within⟩ s,
   jointKernelLargest
     ⟨(bestSoundFor (fun a b => stepRel P a b ∨ q a = q b) G).2,
      fun a act b st ha =>
        (bestSoundFor (fun a b => stepRel P a b ∨ q a = q b) G).1 a ha b (Or.inl ⟨act, st⟩)⟩
     (fun a ha b e =>
        (bestSoundFor (fun a b => stepRel P a b ∨ q a = q b) G).1 a ha b (Or.inr e)) s⟩

/-- `JointKernel P q G` lies in `ViabilityKernel P G`. -/
theorem jointKernelSubKernel (P : Process S A) (q : S → O) (G : S → Prop) :
    ∀ s, JointKernel P q G s → ViabilityKernel P G s :=
  fun _ hs => (jointKernelCert P q G).1.kernel hs

/-- `ViabilityKernel P G` lies in `JointKernel P q G` if and only if `ViabilityKernel P G` is
closed under the fibres of `q`. -/
theorem jointKernelExactIff (P : Process S A) (q : S → O) (G : S → Prop) :
    (∀ s, ViabilityKernel P G s → JointKernel P q G s) ↔
      Closed (fun a b => q a = q b) (ViabilityKernel P G) :=
  ⟨fun h s hs t hEq =>
     jointKernelSubKernel P q G t ((jointKernelCert P q G).2 s (h s hs) t hEq),
   fun hCl => jointKernelLargest (kernelCert P G) hCl⟩

/-- Pointwise equivalent guards have the same joint kernel. -/
theorem jointKernelCongr (P : Process S A) (q : S → O) {G G' : S → Prop}
    (h : ∀ a, G a ↔ G' a) (s : S) : JointKernel P q G s ↔ JointKernel P q G' s :=
  ⟨ViabilityKernel.mono (fun a => (h a).mp), ViabilityKernel.mono (fun a => (h a).mpr)⟩

end Joint

/-! ## 3. `KnowsAlways` and the four levels -/

section Levels

variable {S : Type u} {A : Type v} {O : Type w}

/-- `KnowsAlways P q G` lies in `ViabilityKernel P G` and is closed under the fibres of `q`. -/
theorem knowsAlwaysCert (P : Process S A) (q : S → O) (G : S → Prop) :
    (∀ s, KnowsAlways P q G s → ViabilityKernel P G s) ∧
      Closed (fun a b => q a = q b) (KnowsAlways P q G) :=
  ⟨fun s h => h s rfl, fun _ hs _ hEq u hu => hs u (hEq.trans hu)⟩

/-- Every `K` inside `ViabilityKernel P G` that is closed under the fibres of `q` lies in
`KnowsAlways P q G`. -/
theorem knowsAlwaysLargest {P : Process S A} {q : S → O} {G K : S → Prop}
    (hCl : Closed (fun a b => q a = q b) K) (hSound : ∀ a, K a → ViabilityKernel P G a) :
    ∀ s, K s → KnowsAlways P q G s :=
  fun s hs t hEq => hSound t (hCl s hs t hEq)

/-- `KnowsAlways P q G` is `BestSound` for `ViabilityKernel P G` at the fibre relation of `q`. -/
theorem knowsAlwaysIffBestSound (P : Process S A) (q : S → O) (G : S → Prop) (s : S) :
    KnowsAlways P q G s ↔ BestSound (fun a b => q a = q b) (ViabilityKernel P G) s :=
  ⟨SoundFor.withinBest (S := KnowsAlways P q G)
      ⟨(knowsAlwaysCert P q G).2, (knowsAlwaysCert P q G).1⟩ s,
   knowsAlwaysLargest (bestSoundFor (fun a b => q a = q b) (ViabilityKernel P G)).1
     (bestSoundFor (fun a b => q a = q b) (ViabilityKernel P G)).2 s⟩

/-- For every state: the joint kernel implies the invariance kernel of `KnowsAlways`, which
implies `KnowsAlways`, which implies the invariance kernel of `G`. -/
theorem fourLevels (P : Process S A) (q : S → O) (G : S → Prop) (s : S) :
    (JointKernel P q G s → ViabilityKernel P (KnowsAlways P q G) s) ∧
    (ViabilityKernel P (KnowsAlways P q G) s → KnowsAlways P q G s) ∧
    (KnowsAlways P q G s → ViabilityKernel P G s) :=
  ⟨fun h t hr u hEq =>
     jointKernelSubKernel P q G u
       ((jointKernelCert P q G).2 t ((jointKernelCert P q G).1.closed.reach hr h) u hEq),
   fun h => h s (Reach.refl P s),
   fun h => h s rfl⟩

end Levels

/-! ## 4. The joint kernel is the kernel of the observed process -/

section Observed

variable {S : Type u} {A : Type v} {O : Type w}

theorem obsReachOfJumpTrace {P : Process S A} {q : S → O} {s t : S} {l : List (Option A)}
    (h : Trace (withJumps P q) s l t) : Reach (observedProcess P q) (q s) (q t) := by
  induction h with
  | nil s => exact Reach.refl (observedProcess P q) (q s)
  | @cons s m t o l hStep _ ih =>
    cases o with
    | some a =>
      have e : (observedProcess P q).step (q s) a (q m) := ⟨s, m, rfl, hStep, rfl⟩
      exact Reach.trans (Reach.ofStep e) ih
    | none =>
      have e : q s = q m := hStep
      rw [e]
      exact ih

theorem jumpReachOfObsTrace {P : Process S A} {q : S → O} {z z' : O} {l : List A}
    (h : Trace (observedProcess P q) z l z') :
    ∀ s, q s = z → Exists fun t => Reach (withJumps P q) s t ∧ q t = z' := by
  induction h with
  | nil z => exact fun s hs => ⟨s, Reach.refl (withJumps P q) s, hs⟩
  | @cons z m z' a l hStep _ ih =>
    intro s hs
    cases hStep with
    | intro s₁ rest1 => cases rest1 with
      | intro t₁ h1 =>
        cases ih t₁ h1.2.2 with
        | intro t ht =>
          have j : (withJumps P q).step s none s₁ := hs.trans h1.1.symm
          have k : (withJumps P q).step s₁ (some a) t₁ := h1.2.1
          exact ⟨t, Reach.trans (Reach.ofStep j) (Reach.trans (Reach.ofStep k) ht.1), ht.2⟩

/-- For a guard `g` on readings, with no premise on `P` or `q`: `s` is in the joint kernel of
`g ∘ q` if and only if `q s` is in the invariance kernel of `g` for the observed process. -/
theorem jointKernelIffObservedKernel (P : Process S A) (q : S → O) (g : O → Prop) (s : S) :
    JointKernel P q (fun a => g (q a)) s ↔ ViabilityKernel (observedProcess P q) g (q s) :=
  ⟨fun h _ hr => hr.elim fun _ tr =>
     match jumpReachOfObsTrace tr s rfl with
     | ⟨t, hrt, ht⟩ => Eq.subst (motive := g) ht (h t hrt),
   fun h t hr => hr.elim fun _ tr => h (q t) (obsReachOfJumpTrace tr)⟩

end Observed

/-! ## 5. When a gap vanishes for every guard -/

section Lifts

variable {S : Type u} {A : Type v} {O : Type w}

/-- Under `ReachLift`, a guard closed under the fibres of `q` has an invariance kernel closed
under the fibres of `q`. -/
theorem kernelClosedOfReachLift {P : Process S A} {q : S → O} {G : S → Prop}
    (hL : ReachLift P q) (hG : Closed (fun a b => q a = q b) G) :
    Closed (fun a b => q a = q b) (ViabilityKernel P G) :=
  fun s hs t hEq t' hReach =>
    match hL s t hEq t' hReach with
    | ⟨s', hs', hq⟩ => hG s' (hs s' hs') t' hq

/-- `ReachLift P q` holds if and only if, for every guard `g` on readings, the invariance kernel
of `g ∘ q` is closed under the fibres of `q`. -/
theorem reachLiftIffReadableKernelsClosed (P : Process S A) (q : S → O) :
    ReachLift P q ↔
      ∀ g : O → Prop, Closed (fun a b => q a = q b) (ViabilityKernel P (fun s => g (q s))) :=
  ⟨fun hRL g => kernelClosedOfReachLift hRL
      (fun _ hs _ hEq => Eq.subst (motive := g) hEq hs),
   fun hAll s t hEq t' hReach =>
     hAll (fun z => Exists fun s' => Reach P s s' ∧ q s' = z) s
       (fun u hu => ⟨u, hu, rfl⟩) t hEq t' hReach⟩

/-- `RecallLift P q` holds if and only if, for every guard `G`, `KnowsAlways P q G` lies in
`JointKernel P q G`. -/
theorem knowsAlwaysIsJointIff (P : Process S A) (q : S → O) :
    RecallLift P q ↔
      ∀ (G : S → Prop) (s : S), KnowsAlways P q G s → JointKernel P q G s :=
  ⟨fun hRL G =>
     jointKernelLargest (P := P) (q := q) (G := G) (K := KnowsAlways P q G)
       ⟨fun s hs => hs s rfl s (Reach.refl P s),
        fun s _ s' hStep hs t' hEq =>
          match hRL s s' t' (Reach.ofStep hStep) hEq with
          | ⟨t, hst, hR⟩ => fun u hu => hs t hst u (Reach.trans hR hu)⟩
       (knowsAlwaysCert P q G).2,
   fun hAll s s' t' hR hEq =>
     have hJ : JointKernel P q (fun u => Exists fun t => q s = q t ∧ Reach P t u) s :=
       hAll _ s (fun t ht _ hu => ⟨t, ht, hu⟩)
     have c := jointKernelCert P q (fun u => Exists fun t => q s = q t ∧ Reach P t u)
     c.1.within t' (c.2 s' (c.1.closed.reach hR hJ) t' hEq)⟩

theorem fiberLiftTrace {P : Process S A} {q : S → O} (hL : FiberLift P q)
    {t t' : S} {l : List A} (h : Trace P t l t') :
    ∀ s, q s = q t → Exists fun s' => Trace P s l s' ∧ q s' = q t' := by
  induction h with
  | nil t => exact fun s e => ⟨s, .nil s, e⟩
  | @cons t m t' a l hStep _ ih =>
    intro s e
    cases hL s t e a m hStep with
    | intro m' hm =>
      cases ih m' hm.2 with
      | intro s' hs' => exact ⟨s', .cons hm.1 hs'.1, hs'.2⟩

/-- `FiberLift P q` implies `ReachLift P q`. -/
theorem reachLiftOfFiberLift {P : Process S A} {q : S → O} (hL : FiberLift P q) :
    ReachLift P q :=
  fun s _ hEq _ hr => hr.elim fun _ htr =>
    match fiberLiftTrace hL htr s hEq with
    | ⟨s', htr', hq⟩ => ⟨s', ⟨_, htr'⟩, hq⟩

/-- Under `FiberLift P q`, `CanStep P` is closed under the fibres of `q`. -/
theorem canStepClosedOfFiberLift {P : Process S A} {q : S → O} (hL : FiberLift P q) :
    Closed (fun a b => q a = q b) (CanStep P) :=
  fun s hs t hEq => hs.elim fun a hs' => hs'.elim fun s' hStep =>
    match hL t s hEq.symm a s' hStep with
    | ⟨t', ht, _⟩ => ⟨a, t', ht⟩

end Lifts

/-! ## 6. With progress: the guard together with `CanStep` -/

section Progress

variable {S : Type u} {A : Type v} {O : Type w}

/-- A state that can step in `P` has a reading that can step in the observed process. -/
theorem canStepObserved (P : Process S A) (q : S → O) (a : S) :
    CanStep P a → CanStep (observedProcess P q) (q a) :=
  fun h => h.elim fun act h' => h'.elim fun t hStep => ⟨act, q t, a, t, rfl, hStep, rfl⟩

/-- If `CanStep P` is closed under the fibres of `q`, a state can step in `P` if and only if its
reading can step in the observed process. -/
theorem canStepObservedIff (P : Process S A) (q : S → O)
    (hC : Closed (fun a b => q a = q b) (CanStep P)) (a : S) :
    CanStep P a ↔ CanStep (observedProcess P q) (q a) :=
  ⟨canStepObserved P q a,
   fun h => h.elim fun act h₁ => h₁.elim fun _ h₂ => h₂.elim fun s h₃ => h₃.elim fun t h₄ =>
     hC s ⟨act, t, h₄.2.1⟩ a h₄.1⟩

/-- With no premise: the joint kernel of "`g ∘ q` and can step in `P`" at `s` implies the
invariance kernel of "`g` and can step" for the observed process at `q s`. -/
theorem jointLiveToObservedLive (P : Process S A) (q : S → O) (g : O → Prop) (s : S) :
    JointKernel P q (fun a => g (q a) ∧ CanStep P a) s →
      ViabilityKernel (observedProcess P q)
        (fun z => g z ∧ CanStep (observedProcess P q) z) (q s) :=
  fun h =>
    (jointKernelIffObservedKernel P q
      (fun z => g z ∧ CanStep (observedProcess P q) z) s).mp
      (ViabilityKernel.mono (fun a ha => ⟨ha.1, canStepObserved P q a ha.2⟩) h)

/-- If `CanStep P` is closed under the fibres of `q`, the two kernels of
`jointLiveToObservedLive` are equivalent. -/
theorem jointLiveIffObservedLive (P : Process S A) (q : S → O) (g : O → Prop)
    (hC : Closed (fun a b => q a = q b) (CanStep P)) (s : S) :
    JointKernel P q (fun a => g (q a) ∧ CanStep P a) s ↔
      ViabilityKernel (observedProcess P q)
        (fun z => g z ∧ CanStep (observedProcess P q) z) (q s) :=
  (jointKernelCongr P q
    (G := fun a => g (q a) ∧ CanStep P a)
    (G' := fun a => g (q a) ∧ CanStep (observedProcess P q) (q a))
    (fun a => ⟨fun ha => ⟨ha.1, (canStepObservedIff P q hC a).mp ha.2⟩,
               fun ha => ⟨ha.1, (canStepObservedIff P q hC a).mpr ha.2⟩⟩) s).trans
    (jointKernelIffObservedKernel P q
      (fun z => g z ∧ CanStep (observedProcess P q) z) s)

/-- For every guard `g` on readings the invariance kernel of "`g ∘ q` and can step" is closed
under the fibres of `q`, if and only if: for `s`, `t` with equal reading, if every state reachable
from `s` can step, then every state reachable from `t` can step and has a reading reached from
`s`. -/
theorem readableLiveKernelsIff (P : Process S A) (q : S → O) :
    (∀ g : O → Prop, Closed (fun s t => q s = q t)
      (ViabilityKernel P (fun a => g (q a) ∧ CanStep P a))) ↔
    (∀ s t, q s = q t → ViabilityKernel P (CanStep P) s →
      ∀ v, Reach P t v → CanStep P v ∧ Exists fun u => Reach P s u ∧ q u = q v) :=
  ⟨fun h s t e live v tr =>
     have kv := h (fun z => Exists fun u => Reach P s u ∧ q u = z) s
       (fun a path => ⟨⟨a, path, rfl⟩, live a path⟩) t e v tr
     ⟨kv.2, kv.1⟩,
   fun h g s ks t e v tr =>
     match h s t e (fun a p => (ks a p).2) v tr with
     | ⟨can, u, path, eu⟩ => ⟨Eq.subst (motive := g) eu (ks u path).1, can⟩⟩

/-- On `Bool`, with one action: `true` steps to `true`, and `false` has no step. -/
def loopOrDead : Process Bool Unit :=
  ⟨fun s _ t => s = true ∧ t = true⟩

/-- For `loopOrDead` read through the constant window: the single reading is in the invariance
kernel of "can step" for the observed process, and no state is in the joint kernel of "can
step". -/
theorem observedLiveNotJointLive :
    ViabilityKernel (observedProcess loopOrDead (fun _ : Bool => ()))
      (fun z => True ∧ CanStep (observedProcess loopOrDead (fun _ : Bool => ())) z) () ∧
    ∀ s, ¬ JointKernel loopOrDead (fun _ : Bool => ()) (fun a => True ∧ CanStep loopOrDead a) s :=
  ⟨fun _ _ => ⟨trivial, (), (), true, true, rfl, ⟨rfl, rfl⟩, rfl⟩,
   fun s h =>
     have j : (withJumps loopOrDead (fun _ : Bool => ())).step s none false := rfl
     (h false (Reach.ofStep j)).2.elim fun _ h' => h'.elim fun _ hs => Bool.noConfusion hs.1⟩

end Progress

/-! ## 7. Two finite models that separate the levels -/

/-- Readings for the two models below. -/
inductive Mark where
  | r0 | r1 | r2 | r3

/-- Four states. -/
inductive Four where
  | x | m1 | m2 | bad

/-- Readings `r0, r1, r1, r2`. -/
def fourObs : Four → Mark
  | .x => .r0
  | .m1 => .r1
  | .m2 => .r1
  | .bad => .r2

/-- Steps `x → m1`, `m1 → m1`, `m2 → bad`. -/
inductive FourStep : Four → Four → Prop where
  | xm : FourStep .x .m1
  | mm : FourStep .m1 .m1
  | mb : FourStep .m2 .bad

def fourProc : Process Four Unit :=
  ⟨fun a _ c => FourStep a c⟩

/-- Every state but `bad`. -/
def fourGuard : Four → Prop
  | .x => True
  | .m1 => True
  | .m2 => True
  | .bad => False

/-- `{x, m1}`. -/
def fourSafe : Four → Prop
  | .x => True
  | .m1 => True
  | .m2 => False
  | .bad => False

/-- In the four-state model, at `x`: `KnowsAlways` holds, the invariance kernel of `KnowsAlways`
fails, and the joint kernel fails. -/
theorem fourSeparates :
    KnowsAlways fourProc fourObs fourGuard Four.x ∧
    ¬ ViabilityKernel fourProc (KnowsAlways fourProc fourObs fourGuard) Four.x ∧
    ¬ JointKernel fourProc fourObs fourGuard Four.x := by
  have hNot : ¬ ViabilityKernel fourProc (KnowsAlways fourProc fourObs fourGuard) Four.x := by
    intro h
    have st : fourProc.step Four.x () Four.m1 := FourStep.xm
    have hm2 : ViabilityKernel fourProc fourGuard Four.m2 := h Four.m1 (Reach.ofStep st) Four.m2 rfl
    have st2 : fourProc.step Four.m2 () Four.bad := FourStep.mb
    exact hm2 Four.bad (Reach.ofStep st2)
  refine ⟨?_, hNot, fun h => hNot ((fourLevels fourProc fourObs fourGuard Four.x).1 h)⟩
  intro t e
  cases t with
  | x =>
    exact ViabilityCert.kernel (K := fourSafe)
      ⟨fun c hc => match c with
        | .x => trivial | .m1 => trivial | .m2 => False.elim hc | .bad => False.elim hc,
       fun c _ d h hk => match (h : FourStep c d) with
        | .xm => trivial | .mm => trivial | .mb => False.elim hk⟩
      trivial
  | m1 => exact Mark.noConfusion e
  | m2 => exact Mark.noConfusion e
  | bad => exact Mark.noConfusion e

/-- Six states. -/
inductive Six where
  | s | s' | u | u' | v | bad

/-- Readings `r0, r1, r1, r2, r2, r3`. -/
def sixObs : Six → Mark
  | .s => .r0
  | .s' => .r1
  | .u => .r1
  | .u' => .r2
  | .v => .r2
  | .bad => .r3

/-- Steps `s → s'`, `s' → s'`, `u → u'`, `u' → u'`, `v → bad`. -/
inductive SixStep : Six → Six → Prop where
  | ss' : SixStep .s .s'
  | s's' : SixStep .s' .s'
  | uu' : SixStep .u .u'
  | u'u' : SixStep .u' .u'
  | vbad : SixStep .v .bad

def sixProc : Process Six Unit :=
  ⟨fun a _ c => SixStep a c⟩

/-- Every state but `bad`. -/
def sixGuard : Six → Prop
  | .s => True
  | .s' => True
  | .u => True
  | .u' => True
  | .v => True
  | .bad => False

/-- `{s, s', u, u'}`. -/
def sixSafe : Six → Prop
  | .s => True
  | .s' => True
  | .u => True
  | .u' => True
  | .v => False
  | .bad => False

/-- `{s, s'}`. -/
def sixFirst : Six → Prop
  | .s => True
  | .s' => True
  | .u => False
  | .u' => False
  | .v => False
  | .bad => False

theorem sixSafeKernel : ∀ a, sixSafe a → ViabilityKernel sixProc sixGuard a :=
  fun _ ha => ViabilityCert.kernel (K := sixSafe)
    ⟨fun c hc => match c with
      | .s => trivial | .s' => trivial | .u => trivial | .u' => trivial
      | .v => False.elim hc | .bad => False.elim hc,
     fun c _ d h hk => match (h : SixStep c d) with
      | .ss' => trivial | .s's' => trivial | .uu' => trivial | .u'u' => trivial
      | .vbad => False.elim hk⟩
    ha

/-- In the six-state model all three inclusions of `fourLevels` are strict: `u'` is in the
invariance kernel and not in `KnowsAlways`; `u` is in `KnowsAlways` and not in its invariance
kernel; `s` is in the invariance kernel of `KnowsAlways` and not in the joint kernel. -/
theorem sixSeparates :
    (ViabilityKernel sixProc sixGuard Six.u' ∧ ¬ KnowsAlways sixProc sixObs sixGuard Six.u') ∧
    (KnowsAlways sixProc sixObs sixGuard Six.u ∧
      ¬ ViabilityKernel sixProc (KnowsAlways sixProc sixObs sixGuard) Six.u) ∧
    (ViabilityKernel sixProc (KnowsAlways sixProc sixObs sixGuard) Six.s ∧
      ¬ JointKernel sixProc sixObs sixGuard Six.s) :=
  have hNotU' : ¬ KnowsAlways sixProc sixObs sixGuard Six.u' := fun h =>
    h Six.v rfl Six.bad (Reach.ofStep (show sixProc.step Six.v () Six.bad from SixStep.vbad))
  have hKs : KnowsAlways sixProc sixObs sixGuard Six.s := fun t e => match t with
    | .s => sixSafeKernel Six.s trivial
    | .s' => Mark.noConfusion e
    | .u => Mark.noConfusion e
    | .u' => Mark.noConfusion e
    | .v => Mark.noConfusion e
    | .bad => Mark.noConfusion e
  have hMid : ∀ t, sixObs Six.s' = sixObs t → ViabilityKernel sixProc sixGuard t := fun t e =>
    match t with
    | .s => Mark.noConfusion e
    | .s' => sixSafeKernel Six.s' trivial
    | .u => sixSafeKernel Six.u trivial
    | .u' => Mark.noConfusion e
    | .v => Mark.noConfusion e
    | .bad => Mark.noConfusion e
  ⟨⟨sixSafeKernel Six.u' trivial, hNotU'⟩,
   ⟨hMid, fun h => hNotU' (h Six.u' (Reach.ofStep (show sixProc.step Six.u () Six.u' from SixStep.uu')))⟩,
   fun t hr =>
     have hInv : Invariant sixProc sixFirst := fun c _ d h hk =>
       match (h : SixStep c d) with
       | .ss' => trivial | .s's' => trivial
       | .uu' => False.elim hk | .u'u' => False.elim hk | .vbad => False.elim hk
     have hA : sixFirst t := hInv.reach hr trivial
     match t with
     | .s => hKs | .s' => hMid
     | .u => False.elim hA | .u' => False.elim hA | .v => False.elim hA | .bad => False.elim hA,
   fun h =>
     have j1 : (withJumps sixProc sixObs).step Six.s (some ()) Six.s' := SixStep.ss'
     have j2 : (withJumps sixProc sixObs).step Six.s' none Six.u := rfl
     have j3 : (withJumps sixProc sixObs).step Six.u (some ()) Six.u' := SixStep.uu'
     have j4 : (withJumps sixProc sixObs).step Six.u' none Six.v := rfl
     have j5 : (withJumps sixProc sixObs).step Six.v (some ()) Six.bad := SixStep.vbad
     h Six.bad
       (Reach.trans (Reach.ofStep j1) (Reach.trans (Reach.ofStep j2)
         (Reach.trans (Reach.ofStep j3) (Reach.trans (Reach.ofStep j4) (Reach.ofStep j5)))))⟩

/-! ## 8. Two transfer lemmas -/

section Transfer

variable {S : Type u} {A : Type v} {O : Type w}

/-- For a process, the relational closure of its step relation is reachability. -/
theorem closureStepIffReach (P : Process S A) (s t : S) :
    relClosure (stepRel P) s t ↔ Reach P s t :=
  ⟨fun h => h (Reach P s)
      (fun _ path _ hStep => hStep.elim fun _ edge => Reach.trans path (Reach.ofStep edge))
      (Reach.refl P s),
   fun path _ hc hs => (closedIffProcessInvariant.mp hc).reach path hs⟩

/-- If `Q` is the exact labelled image of `P` under `q` (the premise of
`Unfolding.localExactIffTraceExact`), then `s` is in the invariance kernel of `G ∘ q` for `P` if
and only if `q s` is in the invariance kernel of `G` for `Q`. A corollary of
`Unfolding.localExactIffTraceExact` and the definition of `ViabilityKernel`. -/
theorem localExactKernelIff (P : Process S A) (Q : Process O A) (q : S → O)
    (h : ∀ s a z, Q.step (q s) a z ↔ Exists fun t => P.step s a t ∧ q t = z)
    (G : O → Prop) (s : S) :
    ViabilityKernel P (fun a => G (q a)) s ↔ ViabilityKernel Q G (q s) :=
  ⟨fun safe z hr => hr.elim fun as path =>
     match ((localExactIffTraceExact (P := P) (Q := Q) (q := q)).mp h s as z).mp path with
     | ⟨t, lifted, eq⟩ => Eq.subst (motive := G) eq (safe t ⟨as, lifted⟩),
   fun safe t hr => hr.elim fun as path =>
     safe (q t) ⟨as,
       ((localExactIffTraceExact (P := P) (Q := Q) (q := q)).mp h s as (q t)).mpr
         ⟨t, path, rfl⟩⟩⟩

end Transfer

end Dao.Core.Kernel.JointKernel
