import Dao.Core.ScaleUnit

/-!
Round 3 scratch: what exactly is the relation between a `Zi` (`子`) and the joint kernel?

Checked against the real `Dao.Core.ScaleUnit.Zi`, `Zi.ViableBasin`, `StaticXiang`, `YunSplitAt`,
`ZiMacroCoherent`, `CoupledZiWeb.toMacroZi` and `Dao.Core.Persistence.{Gfp, guardBoxOp,
ViabilityKernel, BestSound}`.

Style: term proofs plus `induction` / `cases` / `obtain` / `subst` / `rw` / `exact`.
No `simp`, `omega`, `decide`, `funext`, `propext`. `#print axioms` for everything at the end.
-/

namespace ZiScratch

open Dao.Core.Arithmetic Dao.Core.Unfolding Dao.Core.Observation Dao.Core.Persistence
open Dao.Core.ScaleUnit

universe u v w x y z q

/-! ## 0. The operator on a triple (process, window, guard) -/

section Operator

variable {S : Type u} {A : Type v} {O : Type w}

/-- `P` with one extra letter `none`: a jump inside a fibre of the window `q`. -/
def withJumps (P : Process S A) (q : S → O) : Process S (Option A) where
  step s o t := match o with
    | some a => P.step s a t
    | none => q s = q t

/-- The joint kernel: everything reachable by steps and fibre jumps satisfies the guard. -/
def JointKernel (P : Process S A) (q : S → O) (G : S → Prop) : S → Prop :=
  ViabilityKernel (withJumps P q) G

/-- Being able to step, in the original process. -/
def CanStep (P : Process S A) (s : S) : Prop := ∃ a t, P.step s a t

/-- The process as seen through the window (the quotient of `P` by the fibres of `q`). -/
def observedProcess (P : Process S A) (q : S → O) : Process O A where
  step z a z' := ∃ s t, q s = z ∧ P.step s a t ∧ q t = z'

/-- Labelled one-step lifting on fibres: same reading, same action, same next readings. -/
def FiberLift (P : Process S A) (q : S → O) : Prop :=
  ∀ s t, q s = q t → ∀ a t', P.step t a t' → ∃ s', P.step s a s' ∧ q s' = q t'

/-- Same reading, same set of reachable readings. -/
def ReachLift (P : Process S A) (q : S → O) : Prop :=
  ∀ s t, q s = q t → ∀ t', Reach P t t' → ∃ s', Reach P s s' ∧ q s' = q t'

theorem jointKernelCert (P : Process S A) (q : S → O) (G : S → Prop) :
    ViabilityCert P G (JointKernel P q G) ∧ StaticXiang q (JointKernel P q G) :=
  have c := kernelCert (withJumps P q) G
  ⟨⟨c.within, fun s a t h hs => c.closed s (some a) t h hs⟩,
   fun s hs t hEq => c.closed s none t hEq hs⟩

theorem jointKernelLargest {P : Process S A} {q : S → O} {G K : S → Prop}
    (cert : ViabilityCert P G K) (hCl : StaticXiang q K) :
    ∀ s, K s → JointKernel P q G s :=
  fun _ hs =>
    ViabilityCert.kernel (P := withJumps P q) (guard := G) (K := K)
      ⟨cert.within, fun s o t => match o with
        | some a => fun h hk => cert.closed s a t h hk
        | none => fun h hk => hCl s hk t h⟩ hs

theorem jointKernelSubKernel (P : Process S A) (q : S → O) (G : S → Prop) :
    ∀ s, JointKernel P q G s → ViabilityKernel P G s :=
  fun _ hs => (jointKernelCert P q G).1.kernel hs

/-- The joint kernel lies inside the *interior* of the kernel (whole fibre in the kernel). -/
theorem jointKernelSubInterior (P : Process S A) (q : S → O) (G : S → Prop) (s : S)
    (h : JointKernel P q G s) : ∀ t, q s = q t → ViabilityKernel P G t :=
  fun t hEq => jointKernelSubKernel P q G t ((jointKernelCert P q G).2 s h t hEq)

/-- Kernel = joint kernel iff the kernel is closed on the fibres of the window. -/
theorem jointKernelExactIff (P : Process S A) (q : S → O) (G : S → Prop) :
    (∀ s, ViabilityKernel P G s → JointKernel P q G s) ↔ StaticXiang q (ViabilityKernel P G) :=
  ⟨fun h s hs t hEq => jointKernelSubInterior P q G s (h s hs) t hEq,
   fun hCl => jointKernelLargest (kernelCert P G) hCl⟩

theorem jointKernelCongr (P : Process S A) (q : S → O) {G G' : S → Prop}
    (h : ∀ x, G x ↔ G' x) (s : S) : JointKernel P q G s ↔ JointKernel P q G' s :=
  ⟨ViabilityKernel.mono (fun x => (h x).mp), ViabilityKernel.mono (fun x => (h x).mpr)⟩

/-- A finer window has a larger joint kernel. -/
theorem jointKernelFinerWindow {O' : Type x} (P : Process S A) (q : S → O) (q' : S → O')
    (G : S → Prop) (hRef : ∀ s t, q' s = q' t → q s = q t) :
    ∀ s, JointKernel P q G s → JointKernel P q' G s :=
  jointKernelLargest (jointKernelCert P q G).1
    (fun s hs t hEq => (jointKernelCert P q G).2 s hs t (hRef s t hEq))

/-- At the identity window the joint kernel is the kernel. -/
theorem jointKernelIdWindow (P : Process S A) (G : S → Prop) (s : S) :
    JointKernel P (fun a : S => a) G s ↔ ViabilityKernel P G s :=
  ⟨jointKernelSubKernel P _ G s,
   jointKernelLargest (kernelCert P G)
     (fun a ha b hEq => Eq.subst (motive := ViabilityKernel P G) hEq ha) s⟩

/-! ### Four nested sets (the middle one is the round-two adversary's `KnowsAlways`) -/

/-- "The reader knows it persists": every state with the same reading is in the kernel. -/
def KnowsAlways (P : Process S A) (q : S → O) (G : S → Prop) (s : S) : Prop :=
  ∀ t, q s = q t → ViabilityKernel P G t

/-- `KnowsAlways` is the library's `BestSound` at the fibre relation, applied to the kernel. -/
theorem knowsAlwaysIffBestSound (P : Process S A) (q : S → O) (G : S → Prop) (s : S) :
    KnowsAlways P q G s ↔ BestSound (fun a b => q a = q b) (ViabilityKernel P G) s :=
  ⟨fun h => gfpGreatest
      (F := guardBoxOp (fun a b => q a = q b) (ViabilityKernel P G)) (K := KnowsAlways P q G)
      (fun a ha => ⟨ha a rfl, fun b hab t hbt => ha t (Eq.trans hab hbt)⟩) s h,
   fun h t e =>
     (bestSoundFor (fun a b => q a = q b) (ViabilityKernel P G)).2 t
       ((bestSoundFor (fun a b => q a = q b) (ViabilityKernel P G)).1 s h t e)⟩

/-- joint kernel ⊆ "known at every reachable moment" ⊆ "known now" ⊆ kernel. -/
theorem fourLevels (P : Process S A) (q : S → O) (G : S → Prop) (s : S) :
    (JointKernel P q G s → ViabilityKernel P (KnowsAlways P q G) s) ∧
    (ViabilityKernel P (KnowsAlways P q G) s → KnowsAlways P q G s) ∧
    (KnowsAlways P q G s → ViabilityKernel P G s) :=
  ⟨fun h t hr =>
     jointKernelSubInterior P q G t ((jointKernelCert P q G).1.closed.reach hr h),
   fun h => h s (Reach.refl P s),
   fun h => h s rfl⟩

/-- The joint kernel is "known now, and at every state reachable by steps and by jumps". -/
theorem jointIffKnowsAlwaysAlong (P : Process S A) (q : S → O) (G : S → Prop) (s : S) :
    JointKernel P q G s ↔ ∀ t, Reach (withJumps P q) s t → KnowsAlways P q G t :=
  ⟨fun h t hr =>
     jointKernelSubInterior P q G t ((kernelCert (withJumps P q) G).closed.reach hr h),
   fun h t hr => h t hr t rfl t (Reach.refl P t)⟩

/-- A closed kernel collapses all four. -/
theorem closedKernelCollapses (P : Process S A) (q : S → O) (G : S → Prop)
    (hCl : StaticXiang q (ViabilityKernel P G)) (s : S) :
    ViabilityKernel P G s → JointKernel P q G s :=
  (jointKernelExactIff P q G).mpr hCl s

/-! ### The joint kernel is the pull-back of the kernel of the observed process — always -/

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
    ∀ s, q s = z → ∃ t, Reach (withJumps P q) s t ∧ q t = z' := by
  induction h with
  | nil z => exact fun s hs => ⟨s, Reach.refl (withJumps P q) s, hs⟩
  | @cons z m z' a l hStep _ ih =>
    intro s hs
    obtain ⟨s₁, t₁, hq1, hst, hq2⟩ := hStep
    obtain ⟨t, hr, ht⟩ := ih t₁ hq2
    have j : (withJumps P q).step s none s₁ := hs.trans hq1.symm
    have k : (withJumps P q).step s₁ (some a) t₁ := hst
    exact ⟨t, Reach.trans (Reach.ofStep j) (Reach.trans (Reach.ofStep k) hr), ht⟩

/-- **Inside = outside.** For a guard read through the window, the joint kernel is exactly the
pull-back of the kernel of the observed process. No hypothesis on `P` or `q`. -/
theorem jointKernelIffObservedKernel (P : Process S A) (q : S → O) (g : O → Prop) (s : S) :
    JointKernel P q (fun a => g (q a)) s ↔ ViabilityKernel (observedProcess P q) g (q s) :=
  ⟨fun h z ⟨_, tr⟩ =>
     match jumpReachOfObsTrace tr s rfl with
     | ⟨t, hr, ht⟩ => Eq.subst (motive := g) ht (h t hr),
   fun h t ⟨_, tr⟩ => h (q t) (obsReachOfJumpTrace tr)⟩

/-- Replacing a guard by its interior (whole fibre inside the guard) does not change the joint
kernel. -/
theorem jointKernelInteriorGuard (P : Process S A) (q : S → O) (G : S → Prop) (s : S) :
    JointKernel P q G s ↔ JointKernel P q (fun a => ∀ t, q t = q a → G t) s :=
  ⟨jointKernelLargest
      ⟨fun a ha t hEq =>
         (jointKernelCert P q G).1.within t ((jointKernelCert P q G).2 a ha t hEq.symm),
       (jointKernelCert P q G).1.closed⟩
      (jointKernelCert P q G).2 s,
   ViabilityKernel.mono (fun a ha => ha a rfl)⟩

/-- The general form, any guard: push the guard down as "every state under this reading is in
the guard". -/
theorem jointKernelIffObservedKernelGen (P : Process S A) (q : S → O) (G : S → Prop) (s : S) :
    JointKernel P q G s ↔
      ViabilityKernel (observedProcess P q) (fun z => ∀ t, q t = z → G t) (q s) :=
  (jointKernelInteriorGuard P q G s).trans
    (jointKernelIffObservedKernel P q (fun z => ∀ t, q t = z → G t) s)

/-! ### Vertical nesting: the operator commutes with stacking windows -/

theorem kernelStepCongr {P P' : Process S A} (h : ∀ s a t, P.step s a t ↔ P'.step s a t)
    (G : S → Prop) (s : S) : ViabilityKernel P G s ↔ ViabilityKernel P' G s :=
  ⟨fun k t hr => k t (Reach.map (f := fun a => a) (fun s a t => (h s a t).mpr) hr),
   fun k t hr => k t (Reach.map (f := fun a => a) (fun s a t => (h s a t).mp) hr)⟩

/-- Observing the observed process through an upper window is observing the process through
the composite window. -/
theorem observedTwice {O₂ : Type x} (P : Process S A) (q : S → O) (q₂ : O → O₂)
    (z : O₂) (a : A) (z' : O₂) :
    (observedProcess (observedProcess P q) q₂).step z a z' ↔
      (observedProcess P (fun s => q₂ (q s))).step z a z' :=
  ⟨fun ⟨_, _, hy, ⟨s, t, hs, hst, ht⟩, hy'⟩ =>
     ⟨s, t, (congrArg q₂ hs).trans hy, hst, (congrArg q₂ ht).trans hy'⟩,
   fun ⟨s, t, hs, hst, ht⟩ => ⟨q s, q t, hs, ⟨s, t, rfl, hst, rfl⟩, ht⟩⟩

/-- **Nesting.** The joint kernel through a composite window is the pull-back, through the lower
window, of the joint kernel of the *observed* unit through the upper window. No hypothesis. -/
theorem jointKernelVertical {O₂ : Type x} (P : Process S A) (q : S → O) (q₂ : O → O₂)
    (h : O₂ → Prop) (s : S) :
    JointKernel P (fun a => q₂ (q a)) (fun a => h (q₂ (q a))) s ↔
      JointKernel (observedProcess P q) q₂ (fun z => h (q₂ z)) (q s) :=
  (jointKernelIffObservedKernel P (fun a => q₂ (q a)) h s).trans
    ((kernelStepCongr (observedTwice P q q₂) h (q₂ (q s))).symm.trans
      (jointKernelIffObservedKernel (observedProcess P q) q₂ h (q s)).symm)

/-! ### When the dynamics descends -/

theorem fiberLiftTrace {P : Process S A} {q : S → O} (hL : FiberLift P q)
    {t t' : S} {l : List A} (h : Trace P t l t') :
    ∀ s, q s = q t → ∃ s', Trace P s l s' ∧ q s' = q t' := by
  induction h with
  | nil t => exact fun s e => ⟨s, .nil s, e⟩
  | @cons t m t' a l hStep _ ih =>
    intro s e
    obtain ⟨m', hm, hqm⟩ := hL s t e a m hStep
    obtain ⟨s', htr, hq⟩ := ih m' hqm
    exact ⟨s', .cons hm htr, hq⟩

theorem reachLiftOfFiberLift {P : Process S A} {q : S → O} (hL : FiberLift P q) :
    ReachLift P q :=
  fun s _ hEq _ ⟨_, htr⟩ =>
    match fiberLiftTrace hL htr s hEq with
    | ⟨s', htr', hq⟩ => ⟨s', ⟨_, htr'⟩, hq⟩

/-- `ReachLift` and a readable guard give a readable kernel. -/
theorem kernelClosedOfReachLift {P : Process S A} {q : S → O} {G : S → Prop}
    (hL : ReachLift P q) (hG : StaticXiang q G) : StaticXiang q (ViabilityKernel P G) :=
  fun s hs t hEq t' hReach =>
    match hL s t hEq t' hReach with
    | ⟨s', hs', hq⟩ => hG s' (hs s' hs') t' hq

theorem kernelClosedOfFiberLift {P : Process S A} {q : S → O} {G : S → Prop}
    (hL : FiberLift P q) (hG : StaticXiang q G) : StaticXiang q (ViabilityKernel P G) :=
  kernelClosedOfReachLift (reachLiftOfFiberLift hL) hG

theorem reachLiftIffReadableKernelsClosed (P : Process S A) (q : S → O) :
    ReachLift P q ↔ ∀ g : O → Prop, StaticXiang q (ViabilityKernel P (fun s => g (q s))) :=
  ⟨fun hRL g => kernelClosedOfReachLift hRL
      (fun _ hs _ hEq => Eq.subst (motive := g) hEq hs),
   fun hAll s t hEq t' hReach =>
     hAll (fun z => ∃ s', Reach P s s' ∧ q s' = z) s
       (fun u hu => ⟨u, hu, rfl⟩) t hEq t' hReach⟩

theorem canStepClosedOfFiberLift {P : Process S A} {q : S → O} (hL : FiberLift P q) :
    StaticXiang q (CanStep P) :=
  fun s ⟨a, s', hs⟩ t hEq =>
    match hL t s hEq.symm a s' hs with
    | ⟨t', ht, _⟩ => ⟨a, t', ht⟩

/-- `FiberLift` is exactly labelled exactness (the premise of M5) for the observed process. -/
theorem fiberLiftIffObservedExact (P : Process S A) (q : S → O) :
    FiberLift P q ↔
      ∀ s a z, (observedProcess P q).step (q s) a z ↔ ∃ t, P.step s a t ∧ q t = z :=
  ⟨fun hL s a z =>
     ⟨fun ⟨r, t, hr, hst, hz⟩ =>
        match hL s r hr.symm a t hst with
        | ⟨s', hs', hq⟩ => ⟨s', hs', hq.trans hz⟩,
      fun ⟨t, hst, hz⟩ => ⟨s, t, rfl, hst, hz⟩⟩,
   fun hEx s t hEq a t' ht =>
     (hEx s a (q t')).mp ⟨t, t', hEq.symm, ht, rfl⟩⟩

/-- ... and for *some* macro process: an exact macro process exists iff `FiberLift`. -/
theorem fiberLiftIffSomeExact (P : Process S A) (q : S → O) :
    FiberLift P q ↔
      ∃ Qp : Process O A, ∀ s a z, Qp.step (q s) a z ↔ ∃ t, P.step s a t ∧ q t = z :=
  ⟨fun hL => ⟨observedProcess P q, (fiberLiftIffObservedExact P q).mp hL⟩,
   fun ⟨Qp, hEx⟩ s t hEq a t' ht =>
     (hEx s a (q t')).mp
       (Eq.subst (motive := fun z => Qp.step z a (q t')) hEq.symm
         ((hEx t a (q t')).mpr ⟨t', ht, rfl⟩))⟩

/-- For a deterministic total process, `FiberLift` is the `象` equation on fibres. -/
theorem fiberLiftDetIff (next : S → A → S) (q : S → O) :
    FiberLift (⟨fun s a t => t = next s a⟩ : Process S A) q ↔
      ∀ s t, q s = q t → ∀ a, q (next s a) = q (next t a) := by
  constructor
  · intro h s t e a
    obtain ⟨s', hs', hq⟩ := h s t e a (next t a) rfl
    subst hs'
    exact hq
  · intro h s t e a t' ht
    subst ht
    exact ⟨next s a, rfl, h s t e a⟩

/-! ### Continued operation -/

theorem canStepObserved (P : Process S A) (q : S → O) (a : S) :
    CanStep P a → CanStep (observedProcess P q) (q a) :=
  fun ⟨act, t, h⟩ => ⟨act, q t, a, t, rfl, h, rfl⟩

theorem canStepObservedIff (P : Process S A) (q : S → O) (hC : StaticXiang q (CanStep P))
    (a : S) : CanStep P a ↔ CanStep (observedProcess P q) (q a) :=
  ⟨canStepObserved P q a, fun ⟨act, _, s, t, hs, hst, _⟩ => hC s ⟨act, t, hst⟩ a hs⟩

/-- Always: the joint live kernel lies under the live kernel of the observed process. -/
theorem jointLiveToObservedLive (P : Process S A) (q : S → O) (g : O → Prop) (s : S) :
    JointKernel P q (fun a => g (q a) ∧ CanStep P a) s →
      ViabilityKernel (observedProcess P q)
        (fun z => g z ∧ CanStep (observedProcess P q) z) (q s) :=
  fun h =>
    (jointKernelIffObservedKernel P q
      (fun z => g z ∧ CanStep (observedProcess P q) z) s).mp
      (ViabilityKernel.mono (fun a ha => ⟨ha.1, canStepObserved P q a ha.2⟩) h)

/-- With enabledness readable through the window, they coincide. -/
theorem jointLiveIffObservedLive (P : Process S A) (q : S → O) (g : O → Prop)
    (hC : StaticXiang q (CanStep P)) (s : S) :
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

/-- A self-loop and a dead state under one reading. -/
def loopOrDead : Process Bool Unit := ⟨fun s _ t => s = true ∧ t = true⟩

/-- `ReachLift` does not give `FiberLift`. -/
theorem reachLiftNotFiberLift :
    ReachLift loopOrDead (fun _ : Bool => ()) ∧ ¬ FiberLift loopOrDead (fun _ : Bool => ()) :=
  ⟨fun s _ _ _ _ => ⟨s, Reach.refl loopOrDead s, rfl⟩,
   fun h => match h false true rfl () true ⟨rfl, rfl⟩ with
     | ⟨_, hs, _⟩ => Bool.noConfusion hs.1⟩

/-- The observed unit runs for ever while no micro state has a joint live certificate. -/
theorem observedLiveNotJointLive :
    ViabilityKernel (observedProcess loopOrDead (fun _ : Bool => ()))
      (fun z => True ∧ CanStep (observedProcess loopOrDead (fun _ : Bool => ())) z) () ∧
    ∀ s, ¬ JointKernel loopOrDead (fun _ : Bool => ()) (fun a => True ∧ CanStep loopOrDead a) s :=
  ⟨fun _ _ => ⟨trivial, (), (), true, true, rfl, ⟨rfl, rfl⟩, rfl⟩,
   fun s h =>
     have j : (withJumps loopOrDead (fun _ : Bool => ())).step s none false := rfl
     match (h false (Reach.ofStep j)).2 with
     | ⟨_, _, hs⟩ => Bool.noConfusion hs.1⟩

end Operator

/-! ## 1. `Zi` in kernel terms -/

section ZiSec

variable {State : Type u} {Outer : Type y} {Act : Type w}
variable {Chan : Type v} {ChanVal : Type x} {V : Type q}

theorem staticXiangCongr {qq : State → Outer} {F F' : State → Prop} (h : ∀ s, F s ↔ F' s) :
    StaticXiang qq F ↔ StaticXiang qq F' :=
  ⟨fun c s hs t e => (h t).mp (c s ((h s).mpr hs) t e),
   fun c s hs t e => (h t).mpr (c s ((h s).mp hs) t e)⟩

/-- **2(i).** The basin is the step kernel of the guard. -/
theorem ziBasinIffKernel (Z : Zi State Outer Act Chan ChanVal V) (s : State) :
    Z.ViableBasin s ↔ ViabilityKernel Z.toProcess Z.guard s :=
  kernelIffGfp.symm

/-- **2(ii), inclusion.** -/
theorem ziJointSubBasin (Z : Zi State Outer Act Chan ChanVal V) (s : State)
    (h : JointKernel Z.toProcess Z.horizon Z.guard s) : Z.ViableBasin s :=
  (ziBasinIffKernel Z s).mpr (jointKernelSubKernel Z.toProcess Z.horizon Z.guard s h)

/-- **2(ii), equality.** The basin is the joint kernel iff the basin is a `StaticXiang` of the
horizon (the file's own `闭蕴`, with the fate taken to be the basin). -/
theorem ziBasinIsJointIff (Z : Zi State Outer Act Chan ChanVal V) :
    (∀ s, Z.ViableBasin s ↔ JointKernel Z.toProcess Z.horizon Z.guard s) ↔
      StaticXiang Z.horizon Z.ViableBasin :=
  ⟨fun h => (staticXiangCongr (ziBasinIffKernel Z)).mpr
      ((jointKernelExactIff Z.toProcess Z.horizon Z.guard).mp
        (fun s hs => (h s).mp ((ziBasinIffKernel Z s).mpr hs))),
   fun hCl s =>
     ⟨fun hs => (jointKernelExactIff Z.toProcess Z.horizon Z.guard).mpr
        ((staticXiangCongr (ziBasinIffKernel Z)).mp hCl) s ((ziBasinIffKernel Z s).mp hs),
      ziJointSubBasin Z s⟩⟩

/-- The joint kernel is the largest part of the guard closed under steps and under the window. -/
theorem ziJointLargest (Z : Zi State Outer Act Chan ChanVal V) {K : State → Prop}
    (hIn : ∀ s, K s → Z.guard s) (hStep : ∀ s a t, Z.step s a t → K s → K t)
    (hWin : StaticXiang Z.horizon K) :
    ∀ s, K s → JointKernel Z.toProcess Z.horizon Z.guard s :=
  jointKernelLargest ⟨hIn, hStep⟩ hWin

/-- Three levels: joint kernel ⊆ best sound reading of the basin ⊆ basin. -/
theorem ziJointSubBestSound (Z : Zi State Outer Act Chan ChanVal V) (s : State)
    (h : JointKernel Z.toProcess Z.horizon Z.guard s) :
    BestSound (fun a b => Z.horizon a = Z.horizon b) Z.ViableBasin s :=
  SoundFor.withinBest
    (S := JointKernel Z.toProcess Z.horizon Z.guard)
    ⟨(jointKernelCert Z.toProcess Z.horizon Z.guard).2, ziJointSubBasin Z⟩ s h

/-- `StaticXiang` forbids every `裂蕴`; no decidability needed for this direction. -/
theorem staticXiangNoSplit {qq : State → Outer} {F : State → Prop} (h : StaticXiang qq F) :
    ∀ b, ¬ YunSplitAt qq F b :=
  fun _ ⟨⟨s₁, h1, hp1⟩, ⟨s₂, h2, hnp2⟩⟩ => hnp2 (h s₁ hp1 s₂ (h1.trans h2.symm))

/-- Without decidability, "no `裂蕴`" is the doubly negated closure. -/
theorem noSplitIffStable (qq : State → Outer) (F : State → Prop) :
    (∀ b, ¬ YunSplitAt qq F b) ↔ ∀ s t, qq s = qq t → F s → ¬ ¬ F t :=
  ⟨fun h s t e hs hnt => h (qq s) ⟨⟨s, rfl, hs⟩, ⟨t, e.symm, hnt⟩⟩,
   fun h _ ⟨⟨s₁, h1, hp1⟩, ⟨s₂, h2, hnp2⟩⟩ => h s₁ s₂ (h1.trans h2.symm) hp1 hnp2⟩

/-- "One operator" is the library's own definition: the basin is `BestSound` at the step
relation, by `rfl`. -/
theorem ziBasinIsBestSound (Z : Zi State Outer Act Chan ChanVal V) (s : State) :
    Z.ViableBasin s = BestSound Z.stepRel Z.guard s :=
  rfl

/-- The reader of the horizon knows the unit persists. -/
def ziKnows (Z : Zi State Outer Act Chan ChanVal V) : State → Prop :=
  KnowsAlways Z.toProcess Z.horizon Z.guard

/-- The four levels for a `Zi`. -/
theorem ziFourLevels (Z : Zi State Outer Act Chan ChanVal V) (s : State) :
    (JointKernel Z.toProcess Z.horizon Z.guard s → ViabilityKernel Z.toProcess (ziKnows Z) s) ∧
    (ViabilityKernel Z.toProcess (ziKnows Z) s → ziKnows Z s) ∧
    (ziKnows Z s → Z.ViableBasin s) :=
  ⟨(fourLevels Z.toProcess Z.horizon Z.guard s).1,
   (fourLevels Z.toProcess Z.horizon Z.guard s).2.1,
   fun h => (ziBasinIffKernel Z s).mpr ((fourLevels Z.toProcess Z.horizon Z.guard s).2.2 h)⟩

/-- `ziKnows` is the largest sound certificate read through the horizon: any `cert : Outer → Prop`
that is sound for the basin lies inside it. (`yunSplitBreaksMacroZi`'s fourth clause is the
contrapositive at a split reading.) -/
theorem ziSoundCertSubKnows (Z : Zi State Outer Act Chan ChanVal V) (cert : Outer → Prop)
    (hSound : ∀ a, cert (Z.horizon a) → Z.ViableBasin a) (s : State)
    (h : cert (Z.horizon s)) : ziKnows Z s :=
  fun t e => (ziBasinIffKernel Z t).mp (hSound t (Eq.subst (motive := cert) e h))

/-- ... and it is itself such a certificate. -/
theorem ziKnowsIsCert (Z : Zi State Outer Act Chan ChanVal V) :
    ∃ cert : Outer → Prop, (∀ a, cert (Z.horizon a) → Z.ViableBasin a) ∧
      ∀ s, cert (Z.horizon s) ↔ ziKnows Z s :=
  ⟨fun b => ∀ t, Z.horizon t = b → Z.ViableBasin t,
   fun a h => h a rfl,
   fun s => ⟨fun h t e => (ziBasinIffKernel Z t).mp (h t e.symm),
            fun h t e => (ziBasinIffKernel Z t).mpr (h t e.symm)⟩⟩

/-- The file's local `裂蕴` at the reading of a basin state is the (doubly negated) failure of
`ziKnows` there: "no split at my reading" is the *one-time* notion. -/
theorem ziNoSplitAtIff (Z : Zi State Outer Act Chan ChanVal V) (s : State)
    (hs : Z.ViableBasin s) :
    ¬ YunSplitAt Z.horizon Z.ViableBasin (Z.horizon s) ↔
      ∀ t, Z.horizon s = Z.horizon t → ¬ ¬ Z.ViableBasin t :=
  ⟨fun h t e hnt => h ⟨⟨s, rfl, hs⟩, ⟨t, e.symm, hnt⟩⟩,
   fun h ⟨_, ⟨t, ht, hnt⟩⟩ => h t (Eq.symm ht) hnt⟩

/-- The global `StaticXiang` of the basin makes basin, `ziKnows` and joint kernel one set. -/
theorem ziStaticXiangAllEqual (Z : Zi State Outer Act Chan ChanVal V)
    (hCl : StaticXiang Z.horizon Z.ViableBasin) (s : State) :
    (Z.ViableBasin s ↔ ziKnows Z s) ∧
    (ziKnows Z s ↔ JointKernel Z.toProcess Z.horizon Z.guard s) :=
  have hJ := (ziBasinIsJointIff Z).mpr hCl
  ⟨⟨fun h t e => (ziBasinIffKernel Z t).mp (hCl s h t e), (ziFourLevels Z s).2.2⟩,
   ⟨fun h => (hJ s).mp ((ziFourLevels Z s).2.2 h),
    fun h => (ziFourLevels Z s).2.1 ((ziFourLevels Z s).1 h)⟩⟩

/-- **Inside = outside for a `Zi`.** With a guard read through the horizon, the basin is the
pull-back of the observed unit's kernel iff the basin is a `StaticXiang`. -/
theorem ziBasinDescendsIff (Z : Zi State Outer Act Chan ChanVal V) (g : Outer → Prop)
    (hG : ∀ a, Z.guard a ↔ g (Z.horizon a)) :
    (∀ s, Z.ViableBasin s ↔
      ViabilityKernel (observedProcess Z.toProcess Z.horizon) g (Z.horizon s)) ↔
      StaticXiang Z.horizon Z.ViableBasin :=
  have hJ : ∀ s, JointKernel Z.toProcess Z.horizon Z.guard s ↔
      ViabilityKernel (observedProcess Z.toProcess Z.horizon) g (Z.horizon s) :=
    fun s => (jointKernelCongr Z.toProcess Z.horizon hG s).trans
      (jointKernelIffObservedKernel Z.toProcess Z.horizon g s)
  ⟨fun h => (ziBasinIsJointIff Z).mp (fun s => (h s).trans (hJ s).symm),
   fun hCl s => ((ziBasinIsJointIff Z).mpr hCl s).trans (hJ s)⟩

/-! ### 2(iii). What `ZiMacroCoherent` adds -/

/-- The step relation of `Z` follows the function `next`. -/
def StepFollows (Z : Zi State Outer Act Chan ChanVal V) (next : State → Act → State) : Prop :=
  ∀ s a s', Z.step s a s' → s' = next s a

/-- Which actions are enabled is read through the window. -/
def EnabledReadable {S : Type u} {A : Type v} {O : Type w} (P : Process S A) (qq : S → O) :
    Prop :=
  ∀ s t, qq s = qq t → ∀ a, (∃ t', P.step t a t') → ∃ s', P.step s a s'

theorem dynamicXiangFibreEquivariant (Z : Zi State Outer Act Chan ChanVal V)
    {next : State → Act → State}
    (h : ∃ dx : DynamicXiang State Outer Act, dx.proj = Z.horizon ∧ dx.microNext = next) :
    ∀ s t, Z.horizon s = Z.horizon t → ∀ a, Z.horizon (next s a) = Z.horizon (next t a) := by
  obtain ⟨dx, hp, hn⟩ := h
  subst hn
  intro s t hEq a
  have hs : dx.proj s = dx.proj t := (congrFun hp s).trans (hEq.trans (congrFun hp t).symm)
  have e := dynamicXiangPreservesYun dx hs a
  exact (congrFun hp _).symm.trans (e.trans (congrFun hp _))

/-- The dynamic half of `ZiMacroCoherent` gives `FiberLift` of the unit's *own* process only
together with two ties the definition does not contain. -/
theorem fiberLiftOfDynamicXiang (Z : Zi State Outer Act Chan ChanVal V)
    (next : State → Act → State)
    (hDyn : ∃ dx : DynamicXiang State Outer Act, dx.proj = Z.horizon ∧ dx.microNext = next)
    (hF : StepFollows Z next) (hE : EnabledReadable Z.toProcess Z.horizon) :
    FiberLift Z.toProcess Z.horizon := by
  intro s t hEq a t' ht
  obtain ⟨s', hs'⟩ := hE s t hEq a ⟨t', ht⟩
  have e1 : s' = next s a := hF s a s' hs'
  have e2 : t' = next t a := hF t a t' ht
  refine ⟨s', hs', ?_⟩
  rw [e1, e2]
  exact dynamicXiangFibreEquivariant Z hDyn s t hEq a

/-- With those two ties, `ZiMacroCoherent` at the guard makes the basin the joint kernel. -/
theorem ziCoherentBasinIsJoint (Z : Zi State Outer Act Chan ChanVal V)
    (next : State → Act → State) (hCoh : ZiMacroCoherent Z next Z.guard)
    (hF : StepFollows Z next) (hE : EnabledReadable Z.toProcess Z.horizon) :
    StaticXiang Z.horizon Z.ViableBasin :=
  (staticXiangCongr (ziBasinIffKernel Z)).mpr
    (kernelClosedOfFiberLift (fiberLiftOfDynamicXiang Z next hCoh.2 hF hE) hCoh.1)

/-! ### 2(iv). Continued operation -/

def ziLiveGuard (Z : Zi State Outer Act Chan ChanVal V) (a : State) : Prop :=
  Z.guard a ∧ CanStep Z.toProcess a

/-- The live basin: every reachable state is in the guard and can step. -/
def ziLiveBasin (Z : Zi State Outer Act Chan ChanVal V) : State → Prop :=
  ViabilityKernel Z.toProcess (ziLiveGuard Z)

/-- The body: the joint kernel of "guard and can step" (`CanStep` in the unit's own process). -/
def ziBody (Z : Zi State Outer Act Chan ChanVal V) : State → Prop :=
  JointKernel Z.toProcess Z.horizon (ziLiveGuard Z)

theorem ziLiveBasinIff (Z : Zi State Outer Act Chan ChanVal V) (s : State) :
    ziLiveBasin Z s ↔
      Z.ViableBasin s ∧ ViabilityKernel Z.toProcess (CanStep Z.toProcess) s :=
  ⟨fun h => ⟨(ziBasinIffKernel Z s).mpr (fun t r => (h t r).1), fun t r => (h t r).2⟩,
   fun ⟨hb, hl⟩ t r => ⟨(ziBasinIffKernel Z s).mp hb t r, hl t r⟩⟩

theorem ziBodySubLive (Z : Zi State Outer Act Chan ChanVal V) (s : State) :
    ziBody Z s → ziLiveBasin Z s :=
  jointKernelSubKernel Z.toProcess Z.horizon (ziLiveGuard Z) s

theorem ziBodySubJoint (Z : Zi State Outer Act Chan ChanVal V) (s : State) :
    ziBody Z s → JointKernel Z.toProcess Z.horizon Z.guard s :=
  ViabilityKernel.mono (fun _ h => h.1)

theorem ziBodyIsLiveIff (Z : Zi State Outer Act Chan ChanVal V) :
    (∀ s, ziLiveBasin Z s → ziBody Z s) ↔ StaticXiang Z.horizon (ziLiveBasin Z) :=
  jointKernelExactIff Z.toProcess Z.horizon (ziLiveGuard Z)

/-- In the body, every state under the same reading can step. -/
theorem ziBodyFibreCanStep (Z : Zi State Outer Act Chan ChanVal V) (s : State)
    (h : ziBody Z s) : ∀ t, Z.horizon s = Z.horizon t → CanStep Z.toProcess t :=
  fun t e =>
    have j : (withJumps Z.toProcess Z.horizon).step s none t := e
    (h t (Reach.ofStep j)).2

theorem ziLiveCoherent (Z : Zi State Outer Act Chan ChanVal V)
    (hL : FiberLift Z.toProcess Z.horizon) (hG : StaticXiang Z.horizon Z.guard) :
    StaticXiang Z.horizon (ziLiveBasin Z) :=
  kernelClosedOfFiberLift hL
    (fun s hs t e => ⟨hG s hs.1 t e, canStepClosedOfFiberLift hL s hs.2 t e⟩)

/-- Under `FiberLift` and a readable guard: live basin = body = pull-back of the observed
unit's live kernel. -/
theorem ziLiveBasinDescends (Z : Zi State Outer Act Chan ChanVal V) (g : Outer → Prop)
    (hG : ∀ a, Z.guard a ↔ g (Z.horizon a)) (hL : FiberLift Z.toProcess Z.horizon) (s : State) :
    (ziLiveBasin Z s ↔ ziBody Z s) ∧
    (ziBody Z s ↔
      ViabilityKernel (observedProcess Z.toProcess Z.horizon)
        (fun z => g z ∧ CanStep (observedProcess Z.toProcess Z.horizon) z) (Z.horizon s)) :=
  have hGs : StaticXiang Z.horizon Z.guard :=
    fun a ha b e => (hG b).mpr (Eq.subst (motive := g) e ((hG a).mp ha))
  ⟨⟨(ziBodyIsLiveIff Z).mpr (ziLiveCoherent Z hL hGs) s, ziBodySubLive Z s⟩,
   (jointKernelCongr Z.toProcess Z.horizon
      (G := ziLiveGuard Z) (G' := fun a => g (Z.horizon a) ∧ CanStep Z.toProcess a)
      (fun a => ⟨fun ha => ⟨(hG a).mp ha.1, ha.2⟩, fun ha => ⟨(hG a).mpr ha.1, ha.2⟩⟩) s).trans
     (jointLiveIffObservedLive Z.toProcess Z.horizon g (canStepClosedOfFiberLift hL) s)⟩

/-! ### 3. What the ledger does -/

/-- (a) The ledger as a certificate: with the lower retention law (not a field of `Zi`),
cancellation, and draw within supply on every step, the floor sublevel is a `ViabilityCert`. -/
theorem ziLedgerCert (Z : Zi State Outer Act Chan ChanVal V)
    (hCancel : RightCancellative Z.scale) (hRet : ZiRetentive Z)
    (hNet : ∀ s a s', Z.step s a s' → Z.scale.le (Z.draw s a) (Z.supply s a)) :
    ViabilityCert Z.toProcess (fun s => Z.scale.le Z.floor (Z.storage s))
      (fun s => Z.scale.le Z.floor (Z.storage s)) :=
  ⟨fun _ h => h,
   fun s a s' hStep hF =>
     ziRetentiveReplenishPreservesFloor Z hCancel hRet hF (hNet s a s' hStep) hStep⟩

/-- ... so if the guard *is* the floor condition, the basin is the guard. -/
theorem ziLedgerBasin (Z : Zi State Outer Act Chan ChanVal V)
    (hCancel : RightCancellative Z.scale) (hRet : ZiRetentive Z)
    (hNet : ∀ s a s', Z.step s a s' → Z.scale.le (Z.draw s a) (Z.supply s a))
    (hGuard : ∀ s, Z.scale.le Z.floor (Z.storage s) → Z.guard s) (s : State) :
    Z.ViableBasin s ↔ Z.scale.le Z.floor (Z.storage s) :=
  ⟨fun h => ziViableBasinKeepsFloor Z h (Reach.refl Z.toProcess s),
   fun h => (ziBasinIffKernel Z s).mpr
     (ViabilityCert.kernel (K := fun a => Z.scale.le Z.floor (Z.storage a))
       ⟨hGuard, (ziLedgerCert Z hCancel hRet hNet).closed⟩ h)⟩

/-- ... and if the floor condition is also read through the horizon, it is the joint kernel. -/
theorem ziLedgerJoint (Z : Zi State Outer Act Chan ChanVal V)
    (hCancel : RightCancellative Z.scale) (hRet : ZiRetentive Z)
    (hNet : ∀ s a s', Z.step s a s' → Z.scale.le (Z.draw s a) (Z.supply s a))
    (hGuard : ∀ s, Z.scale.le Z.floor (Z.storage s) → Z.guard s)
    (hRead : StaticXiang Z.horizon (fun s => Z.scale.le Z.floor (Z.storage s))) (s : State) :
    JointKernel Z.toProcess Z.horizon Z.guard s ↔ Z.scale.le Z.floor (Z.storage s) :=
  ⟨fun h => (ziLedgerBasin Z hCancel hRet hNet hGuard s).mp (ziJointSubBasin Z s h),
   jointKernelLargest ⟨hGuard, (ziLedgerCert Z hCancel hRet hNet).closed⟩ hRead s⟩

theorem unfedStepDrops (Z : Zi State Outer Act Chan ChanVal Nat)
    (hScale : Z.scale = natOrderedScale)
    (hZeroSup : ∀ s a, Z.supply s a = 0) (hUnitDraw : ∀ s a, 1 ≤ Z.draw s a)
    {s s' : State} {a : Act} (hStep : Z.step s a s') : Z.storage s' + 1 ≤ Z.storage s := by
  have hDiss := Z.dissipativeUpper s a s' hStep
  rw [hScale] at hDiss
  change Z.storage s' + Z.draw s a ≤ Z.storage s + Z.supply s a at hDiss
  rw [hZeroSup s a, Nat.add_zero] at hDiss
  exact Nat.le_trans (Nat.add_le_add_left (hUnitDraw s a) (Z.storage s')) hDiss

theorem unfedLiveBasinEmptyAux (Z : Zi State Outer Act Chan ChanVal Nat)
    (hScale : Z.scale = natOrderedScale)
    (hZeroSup : ∀ s a, Z.supply s a = 0) (hUnitDraw : ∀ s a, 1 ≤ Z.draw s a) :
    ∀ (n : Nat) (s : State), Z.storage s ≤ n → ¬ ziLiveBasin Z s
  | 0, s, hle, hk =>
    match (hk s (Reach.refl Z.toProcess s)).2 with
    | ⟨_, _, hStep⟩ =>
      Nat.not_succ_le_zero _
        (Nat.le_trans (unfedStepDrops Z hScale hZeroSup hUnitDraw hStep) hle)
  | n + 1, s, hle, hk =>
    match (hk s (Reach.refl Z.toProcess s)).2 with
    | ⟨a, t, hStep⟩ =>
      unfedLiveBasinEmptyAux Z hScale hZeroSup hUnitDraw n t
        (Nat.le_of_succ_le_succ
          (Nat.le_trans (unfedStepDrops Z hScale hZeroSup hUnitDraw hStep) hle))
        ((kernelStepIff.mp hk).2 a t hStep)

/-- (a′) The one ledger law that *is* a field, `dissipativeUpper`, is a certificate of
emptiness for the live basin: a discrete unfed unit has no state in its live basin.
No run is constructed, so no choice is needed. -/
theorem unfedLiveBasinEmpty (Z : Zi State Outer Act Chan ChanVal Nat)
    (hScale : Z.scale = natOrderedScale)
    (hZeroSup : ∀ s a, Z.supply s a = 0) (hUnitDraw : ∀ s a, 1 ≤ Z.draw s a) (s : State) :
    ¬ ziLiveBasin Z s :=
  unfedLiveBasinEmptyAux Z hScale hZeroSup hUnitDraw (Z.storage s) s (Nat.le_refl _)

end ZiSec

/-! ### Every triple is the triple of a `Zi` -/

section OfTriple

variable {S : Type u} {A : Type v} {O : Type w}

/-- Any (process, window, guard) is a `Zi` with a trivial ledger and trivial channels. -/
def ofTriple (P : Process S A) (qq : S → O) (G : S → Prop) : Zi S O A Unit Unit Nat where
  stratum := 0
  step := P.step
  channels :=
    { readChan := fun _ _ => ()
      intervene := fun _ _ s => s
      causalScope := fun _ _ => True
      scopeRefl := fun _ => trivial }
  horizon := qq
  scale := natOrderedScale
  storage := fun _ => 0
  supply := fun _ _ => 0
  draw := fun _ _ => 0
  floor := 0
  guard := G
  guardFloor := fun _ _ => Nat.le_refl 0
  dissipativeUpper := fun _ _ _ _ => Nat.le_refl 0

theorem ofTripleFaithful (P : Process S A) (qq : S → O) (G : S → Prop) :
    (ofTriple P qq G).toProcess = P ∧ (ofTriple P qq G).horizon = qq ∧
    (ofTriple P qq G).guard = G ∧ ZiRetentive (ofTriple P qq G) ∧
    ZiWriteIsolated (ofTriple P qq G).channels :=
  ⟨rfl, rfl, rfl, fun _ _ _ _ => Nat.le_refl 0, fun _ _ _ _ _ => rfl⟩

end OfTriple

/-! ## 2. A six-state unit on which all four levels differ -/

inductive Six where
  | s | s' | u | u' | v | bad

inductive Obs4 where
  | o0 | o1 | o2 | o3

def sixObs : Six → Obs4
  | .s => .o0
  | .s' => .o1
  | .u => .o1
  | .u' => .o2
  | .v => .o2
  | .bad => .o3

/-- `s → s' ⟲`, `u → u' ⟲`, `v → bad`. -/
inductive SixStep : Six → Six → Prop where
  | ss' : SixStep .s .s'
  | s's' : SixStep .s' .s'
  | uu' : SixStep .u .u'
  | u'u' : SixStep .u' .u'
  | vbad : SixStep .v .bad

def sixProc : Process Six Unit := ⟨fun a _ c => SixStep a c⟩

def sixGuard : Six → Prop
  | .s => True
  | .s' => True
  | .u => True
  | .u' => True
  | .v => True
  | .bad => False

/-- `{s, s', u, u'}`. -/
def sixOK : Six → Prop
  | .s => True
  | .s' => True
  | .u => True
  | .u' => True
  | .v => False
  | .bad => False

/-- `{s, s'}`. -/
def sixA : Six → Prop
  | .s => True
  | .s' => True
  | .u => False
  | .u' => False
  | .v => False
  | .bad => False

def sixZi : Zi Six Obs4 Unit Unit Unit Nat := ofTriple sixProc sixObs sixGuard

theorem sixBasin : ∀ a, sixOK a → sixZi.ViableBasin a := by
  intro a ha
  refine (ziBasinIffKernel sixZi a).mpr (ViabilityCert.kernel (K := sixOK) ⟨?_, ?_⟩ ha)
  · intro c hc
    cases c
    · exact trivial
    · exact trivial
    · exact trivial
    · exact trivial
    · exact trivial
    · exact False.elim hc
  · intro c _ d h hk
    have h' : SixStep c d := h
    cases h'
    · exact trivial
    · exact trivial
    · exact trivial
    · exact trivial
    · exact False.elim hk

theorem sixKnowsS : ziKnows sixZi Six.s := by
  intro t e
  refine (ziBasinIffKernel sixZi t).mp ?_
  cases t
  · exact sixBasin Six.s trivial
  · exact Obs4.noConfusion e
  · exact Obs4.noConfusion e
  · exact Obs4.noConfusion e
  · exact Obs4.noConfusion e
  · exact Obs4.noConfusion e

theorem sixKnowsS' : ∀ t, sixObs Six.s' = sixObs t → sixZi.ViableBasin t := by
  intro t e
  cases t
  · exact Obs4.noConfusion e
  · exact sixBasin Six.s' trivial
  · exact sixBasin Six.u trivial
  · exact Obs4.noConfusion e
  · exact Obs4.noConfusion e
  · exact Obs4.noConfusion e

theorem sixNotKnowsU' : ¬ ziKnows sixZi Six.u' := by
  intro h
  have hv : ViabilityKernel sixZi.toProcess sixZi.guard Six.v := h Six.v rfl
  have st : sixZi.toProcess.step Six.v () Six.bad := SixStep.vbad
  exact hv Six.bad (Reach.ofStep st)

/-- One unit, four different answers.
* `u'` persists, and the reader at `u'` does not know it (`裂蕴` at reading `o2`): blindness.
* `u`: the reader knows it persists now, and one step later no longer knows.
* `s`: at every moment of its real future the reader knows it persists; and still no readable
  set containing `s` is kept by the steps, because `s → s' ~ u → u' ~ v → bad`. -/
theorem sixSeparates :
    (sixZi.ViableBasin Six.u' ∧ ¬ ziKnows sixZi Six.u') ∧
    (ziKnows sixZi Six.u ∧ ¬ ViabilityKernel sixZi.toProcess (ziKnows sixZi) Six.u) ∧
    (ViabilityKernel sixZi.toProcess (ziKnows sixZi) Six.s ∧
      ¬ YunSplitAt sixZi.horizon sixZi.ViableBasin (sixZi.horizon Six.s) ∧
      ¬ JointKernel sixZi.toProcess sixZi.horizon sixZi.guard Six.s) := by
  have hKs' : ziKnows sixZi Six.s' := fun t e => (ziBasinIffKernel sixZi t).mp (sixKnowsS' t e)
  have hKu : ziKnows sixZi Six.u := fun t e => (ziBasinIffKernel sixZi t).mp (sixKnowsS' t e)
  refine ⟨⟨sixBasin Six.u' trivial, sixNotKnowsU'⟩, ⟨hKu, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    have st : sixZi.toProcess.step Six.u () Six.u' := SixStep.uu'
    exact sixNotKnowsU' (h Six.u' (Reach.ofStep st))
  · intro t hr
    have hInv : Invariant sixZi.toProcess sixA := by
      intro c _ d h hk
      have h' : SixStep c d := h
      cases h'
      · exact trivial
      · exact trivial
      · exact False.elim hk
      · exact False.elim hk
      · exact False.elim hk
    have hA : sixA t := hInv.reach hr trivial
    cases t
    · exact sixKnowsS
    · exact hKs'
    · exact False.elim hA
    · exact False.elim hA
    · exact False.elim hA
    · exact False.elim hA
  · exact fun ⟨_, ⟨t, ht, hnt⟩⟩ =>
      hnt ((ziBasinIffKernel sixZi t).mpr (sixKnowsS t (Eq.symm ht)))
  · intro h
    have j1 : (withJumps sixZi.toProcess sixZi.horizon).step Six.s (some ()) Six.s' :=
      SixStep.ss'
    have j2 : (withJumps sixZi.toProcess sixZi.horizon).step Six.s' none Six.u := rfl
    have j3 : (withJumps sixZi.toProcess sixZi.horizon).step Six.u (some ()) Six.u' :=
      SixStep.uu'
    have j4 : (withJumps sixZi.toProcess sixZi.horizon).step Six.u' none Six.v := rfl
    have j5 : (withJumps sixZi.toProcess sixZi.horizon).step Six.v (some ()) Six.bad :=
      SixStep.vbad
    exact h Six.bad
      (Reach.trans (Reach.ofStep j1) (Reach.trans (Reach.ofStep j2)
        (Reach.trans (Reach.ofStep j3) (Reach.trans (Reach.ofStep j4) (Reach.ofStep j5)))))

/-! ## 3. Library units, with their kernels -/

/-- **E1.** `stageOneWeb.toMacroZi`: the body is the whole carrier, and the unit's own process
lifts on the fibres of its horizon. (The guard is constantly true there.) -/
theorem stageOneBodyAll :
    (∀ s, ziBody stageOneWeb.toMacroZi s) ∧
    FiberLift stageOneWeb.toMacroZi.toProcess stageOneWeb.toMacroZi.horizon := by
  have hGlue : GlobalSection stageOneWeb.atlas := ⟨fun _ => true, fun _ => trivial⟩
  refine ⟨fun s t _ => ⟨⟨Nat.le_refl 2, hGlue⟩, true, stageOneWeb.jointNext t true,
    trivial, hGlue, rfl⟩, ?_⟩
  intro s t hEq a t' ht
  refine ⟨stageOneWeb.jointNext s a, ⟨trivial, hGlue, rfl⟩, ?_⟩
  rw [ht.2.2]
  exact congrArg (fun c => cond a (!c) c) hEq

/-- **E2.** `hiddenDrainDemoZi`: the basin is inhabited and the joint kernel is empty. -/
theorem hiddenDrainJointEmpty :
    hiddenDrainDemoZi.ViableBasin (true, 2) ∧
    ∀ s, ¬ JointKernel hiddenDrainDemoZi.toProcess hiddenDrainDemoZi.horizon
      hiddenDrainDemoZi.guard s := by
  refine ⟨?_, ?_⟩
  · exact (gfpStepViabilityIffCert hiddenDrainDemoZi.toProcess hiddenDrainDemoZi.guard
      (true, 2)).mpr
      ⟨fun s => s = (true, 2), rfl,
       fun a ha => by rw [ha]; exact Nat.le_succ 1,
       fun a _ _ hStep ha => by rw [ha] at hStep; exact hStep.2⟩
  · intro s h
    have j : (withJumps hiddenDrainDemoZi.toProcess hiddenDrainDemoZi.horizon).step
        s none (s.1, 0) := rfl
    exact Nat.not_succ_le_zero 0 (h (s.1, 0) (Reach.ofStep j))

/-- **E2′.** The library's inhabited host of `临` has the same shape: basin inhabited, joint
kernel empty, because its horizon `Prod.fst` hides the reserve. -/
theorem inhabitedHostJointEmpty :
    inhabitedHostMacroZi.ViableBasin (true, 5) ∧
    ∀ s, ¬ JointKernel inhabitedHostMacroZi.toProcess inhabitedHostMacroZi.horizon
      inhabitedHostMacroZi.guard s := by
  refine ⟨?_, ?_⟩
  · exact (gfpStepViabilityIffCert inhabitedHostMacroZi.toProcess inhabitedHostMacroZi.guard
      (true, 5)).mpr
      ⟨fun s => 2 ≤ s.2, Nat.le_of_ble_eq_true rfl, fun _ ha => ha,
       fun a _ c hStep ha => by rw [hStep.2]; exact ha⟩
  · intro s h
    have j : (withJumps inhabitedHostMacroZi.toProcess inhabitedHostMacroZi.horizon).step
        s none (s.1, 0) := rfl
    exact Nat.not_succ_le_zero 1 (h (s.1, 0) (Reach.ofStep j))

/-- The same host with a horizon that also shows whether the reserve is above the floor. -/
def legibleHost : Zi (Bool × Nat) (Bool × Bool) Bool Unit Bool Nat :=
  { inhabitedHostMacroZi with horizon := fun s => (s.1, Nat.ble 2 s.2) }

/-- **E6.** One field changed, and the body is exactly the floor sublevel: a lossy window, a
guard that is not constant, and a body that is neither empty nor everything. -/
theorem legibleHostBody (s : Bool × Nat) : ziBody legibleHost s ↔ 2 ≤ s.2 := by
  constructor
  · intro h
    exact (h s (Reach.refl _ s)).1
  · refine jointKernelLargest (P := legibleHost.toProcess) (q := legibleHost.horizon)
      (G := ziLiveGuard legibleHost) (K := fun a => 2 ≤ a.2) ⟨?_, ?_⟩ ?_ s
    · intro a ha
      exact ⟨ha, true, (cond true (!a.1) a.1, a.2), ha, rfl⟩
    · intro a _ c hStep ha
      rw [hStep.2]
      exact ha
    · intro a ha c hEq
      have e : Nat.ble 2 a.2 = Nat.ble 2 c.2 := congrArg Prod.snd hEq
      exact Nat.le_of_ble_eq_true (e ▸ Nat.ble_eq_true_of_le ha)

/-- **E3.** `brokenPillarTwoWeb.toMacroZi` (horizon `id`): the basin is the joint kernel, it
contains `(1, 3)`, and the live basin — hence the body — is empty. -/
theorem brokenTwoBasinNotLive :
    (∀ s, brokenPillarTwoWeb.toMacroZi.ViableBasin s ↔
      JointKernel brokenPillarTwoWeb.toMacroZi.toProcess brokenPillarTwoWeb.toMacroZi.horizon
        brokenPillarTwoWeb.toMacroZi.guard s) ∧
    brokenPillarTwoWeb.toMacroZi.ViableBasin (1, 3) ∧
    (∀ s, ¬ ziLiveBasin brokenPillarTwoWeb.toMacroZi s) ∧
    (∀ s, ¬ ziBody brokenPillarTwoWeb.toMacroZi s) := by
  have hGlue : GlobalSection brokenPillarTwoWeb.atlas := pillarTwoDrainDefeatsMacroZi.2.1
  have hEmpty : ∀ s, ¬ ziLiveBasin brokenPillarTwoWeb.toMacroZi s :=
    unfedLiveBasinEmpty brokenPillarTwoWeb.toMacroZi rfl (fun _ _ => rfl)
      (fun _ _ => Nat.le_succ 1)
  refine ⟨?_, ?_, hEmpty, fun s h => hEmpty s (ziBodySubLive _ s h)⟩
  · refine (ziBasinIsJointIff brokenPillarTwoWeb.toMacroZi).mpr ?_
    intro a ha c hEq
    have e : a = c := hEq
    rw [← e]
    exact ha
  · refine (gfpStepViabilityIffCert brokenPillarTwoWeb.toMacroZi.toProcess
      brokenPillarTwoWeb.toMacroZi.guard (1, 3)).mpr
      ⟨fun a => a = (1, 3) ∨ a = (0, 2), Or.inl rfl, ?_, ?_⟩
    · intro a ha
      cases ha with
      | inl e => rw [e]; exact ⟨Nat.le_of_ble_eq_true rfl, hGlue⟩
      | inr e => rw [e]; exact ⟨Nat.le_of_ble_eq_true rfl, hGlue⟩
    · intro a _ c hStep ha
      cases ha with
      | inl e => rw [e] at hStep; exact Or.inr hStep.2.2
      | inr e =>
        rw [e] at hStep
        exact False.elim (Nat.not_succ_le_zero 0 hStep.1.1)

/-- **E5.** `brokenPillarOneWeb.toMacroZi`, the library's "P1 split defeats the macro `子`":
its body is the *whole carrier*, and yet its process does not lift on fibres, not even at the
level of reachable readings. The joint kernel does not see `成象`. -/
theorem brokenOneBodyAllNoLift :
    (∀ s, ziBody brokenPillarOneWeb.toMacroZi s) ∧
    ¬ ReachLift brokenPillarOneWeb.toMacroZi.toProcess brokenPillarOneWeb.toMacroZi.horizon ∧
    ¬ FiberLift brokenPillarOneWeb.toMacroZi.toProcess brokenPillarOneWeb.toMacroZi.horizon := by
  have hGlue : GlobalSection brokenPillarOneWeb.atlas := pillarOneSplitDefeatsMacroZi.2.1
  have hNoReach :
      ¬ ReachLift brokenPillarOneWeb.toMacroZi.toProcess brokenPillarOneWeb.toMacroZi.horizon := by
    intro h
    have st : brokenPillarOneWeb.toMacroZi.toProcess.step (true, false) () (false, true) :=
      ⟨trivial, hGlue, rfl⟩
    obtain ⟨s', hr, hq⟩ := h (true, true) (true, false) rfl (false, true) (Reach.ofStep st)
    have hInv : Invariant brokenPillarOneWeb.toMacroZi.toProcess (fun a => a = (true, true)) := by
      intro a _ c hStep ha
      rw [ha] at hStep
      exact hStep.2.2
    have e : s' = (true, true) := hInv.reach hr rfl
    rw [e] at hq
    exact Bool.noConfusion hq
  exact ⟨fun s t _ => ⟨⟨Nat.le_refl 2, hGlue⟩, (), tornPairNext t (), trivial, hGlue, rfl⟩,
    hNoReach, fun hL => hNoReach (reachLiftOfFiberLift hL)⟩

/-! ### The gated web: `ZiMacroCoherent` holds, the unit's own process does not lift -/

def gatedWeb : CoupledZiWeb Bool Bool Bool (Bool × Bool) Bool Bool Nat Bool Unit Unit Bool Nat :=
  { stageOneWeb with
    allowed := fun s _ => s.2 = true
    siteStepConsistent := fun i hi s a _ glue =>
      stageOneWeb.siteStepConsistent i hi s a True.intro glue }

theorem gatedCoherentNoLift :
    ZiMacroCoherent gatedWeb.toMacroZi gatedWeb.jointNext gatedWeb.toMacroZi.guard ∧
    StepFollows gatedWeb.toMacroZi gatedWeb.jointNext ∧
    ¬ EnabledReadable gatedWeb.toMacroZi.toProcess gatedWeb.toMacroZi.horizon ∧
    ¬ FiberLift gatedWeb.toMacroZi.toProcess gatedWeb.toMacroZi.horizon := by
  have hGlue : GlobalSection gatedWeb.atlas := ⟨fun _ => true, fun _ => trivial⟩
  have composed := ziComposeEmergesMacroZi gatedWeb
    (fun c => (c, false)) (fun _ => rfl)
    (fun _ _ e a => congrArg (fun c => cond a (!c) c) e)
    (fun _ hs _ _ => hs) (fun _ _ _ => Nat.le_refl 2)
    hGlue Nat.zero_lt_one (s₀ := (false, true)) (Nat.le_refl 2)
  have st : gatedWeb.toMacroZi.toProcess.step (false, true) false
      (gatedWeb.jointNext (false, true) false) := ⟨rfl, hGlue, rfl⟩
  refine ⟨composed.2.2.1, fun _ _ _ h => h.2.2, ?_, ?_⟩
  · intro h
    obtain ⟨_, hs⟩ := h (false, false) (false, true) rfl false ⟨_, st⟩
    exact Bool.noConfusion hs.1
  · intro h
    obtain ⟨_, hs, _⟩ := h (false, false) (false, true) rfl false _ st
    exact Bool.noConfusion hs.1

/-! ## 4. Composition: the micro basins pull back into the macro basin -/

section Web

variable {Idx : Type u} {MicroS MicroOut : Type z} {JointS : Type v} {MacroOut : Type y}
variable {Act : Type w} {Chan ChanVal : Type x} {Patch : Type u} {Claim : Type v}
variable {AtlasVal : Type w} {V : Type q}

/-- If the atlas glues, a joint state all of whose sites are in their own basins is in the macro
basin. (The macro guard is the pooled floor, so the converse fails; see `brokenTwoStrict`.) -/
theorem microBasinsPullBack
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (hGlue : GlobalSection W.atlas) (s : JointS)
    (h : ∀ i, i ∈ W.sites → (W.microUnits i).ViableBasin (W.projSite i s)) :
    W.toMacroZi.ViableBasin s := by
  refine (gfpStepViabilityIffCert W.toMacroZi.toProcess W.toMacroZi.guard s).mpr
    ⟨fun t => ∀ i, i ∈ W.sites → (W.microUnits i).ViableBasin (W.projSite i t), h, ?_, ?_⟩
  · intro t ht
    refine ⟨W.scale.sumLe (fun i => (W.microUnits i).floor)
      (fun i => (W.microUnits i).storage (W.projSite i t)) W.sites ?_, hGlue⟩
    intro i hi
    have hF := ziViableBasinKeepsFloor (W.microUnits i) (ht i hi)
      (Reach.refl (W.microUnits i).toProcess (W.projSite i t))
    rw [W.scaleSync i] at hF
    exact hF
  · intro t a t' hStep ht i hi
    obtain ⟨hAllow, hG, hEq⟩ := hStep
    rw [hEq]
    have hk : ViabilityKernel (W.microUnits i).toProcess (W.microUnits i).guard (W.projSite i t) :=
      (ziBasinIffKernel (W.microUnits i) (W.projSite i t)).mp (ht i hi)
    exact (ziBasinIffKernel (W.microUnits i) (W.projSite i (W.jointNext t a))).mpr
      ((kernelStepIff.mp hk).2 (W.localAct i t a) (W.projSite i (W.jointNext t a))
        (W.siteStepConsistent i hi t a hAllow hG))

end Web

/-- The inclusion is strict: `(1, 3)` is in the macro basin of `brokenPillarTwoWeb` while its
first site, at `1`, is outside its own basin. -/
theorem brokenTwoStrict :
    brokenPillarTwoWeb.toMacroZi.ViableBasin (1, 3) ∧
    ¬ (brokenPillarTwoWeb.microUnits false).ViableBasin (brokenPillarTwoWeb.projSite false (1, 3)) := by
  refine ⟨brokenTwoBasinNotLive.2.1, ?_⟩
  intro h
  have st : (brokenPillarTwoWeb.microUnits false).toProcess.step 1 () 0 := ⟨Nat.le_refl 1, rfl⟩
  have hk := (ziBasinIffKernel (brokenPillarTwoWeb.microUnits false) 1).mp h
  exact Nat.not_succ_le_zero 0 (hk 0 (Reach.ofStep st))

/-! ## 5. A candidate definition: a triple, its body, an interface -/

section Candidate

variable {S : Type u} {A : Type v} {O : Type w}

/-- The triple the operator acts on. -/
structure Triple (S : Type u) (A : Type v) (O : Type w) where
  proc : Process S A
  window : S → O
  guard : S → Prop

def Triple.liveGuard (T : Triple S A O) (a : S) : Prop := T.guard a ∧ CanStep T.proc a

/-- Where the triple is a `子`: guard and able to step, for ever, on every state the window
cannot tell apart from a reachable one. -/
def Triple.body (T : Triple S A O) : S → Prop := JointKernel T.proc T.window T.liveGuard

/-- The same unit seen from outside. -/
def Triple.outer (T : Triple S A O) : Process O A := observedProcess T.proc T.window

/-- A `子` in the smallest sense: a triple with a point in its body. -/
structure ZiCore (S : Type u) (A : Type v) (O : Type w) extends Triple S A O where
  seed : S
  alive : toTriple.body seed

/-- The interface: every action meets the unit as a whole. -/
def Triple.AsWhole (T : Triple S A O) : Prop := FiberLift T.proc T.window

/-- With the interface and a guard read through the window, the body is the pull-back of the
outer unit's live kernel: what the outside can run is what is true inside. -/
theorem Triple.bodyIffOuter (T : Triple S A O) (g : O → Prop)
    (hG : ∀ a, T.guard a ↔ g (T.window a)) (hI : T.AsWhole) (s : S) :
    T.body s ↔
      ViabilityKernel T.outer (fun z => g z ∧ CanStep T.outer z) (T.window s) :=
  (jointKernelCongr T.proc T.window
     (G := T.liveGuard) (G' := fun a => g (T.window a) ∧ CanStep T.proc a)
     (fun a => ⟨fun ha => ⟨(hG a).mp ha.1, ha.2⟩, fun ha => ⟨(hG a).mpr ha.1, ha.2⟩⟩) s).trans
    (jointLiveIffObservedLive T.proc T.window g (canStepClosedOfFiberLift hI) s)

end Candidate

def Zi.toTriple {State : Type u} {Outer : Type y} {Act : Type w}
    {Chan : Type v} {ChanVal : Type x} {V : Type q}
    (Z : Zi State Outer Act Chan ChanVal V) : Triple State Act Outer :=
  ⟨Z.toProcess, Z.horizon, Z.guard⟩

/-- The library's stage-one macro unit as a `ZiCore`, with its interface. -/
def stageOneCore : ZiCore (Bool × Bool) Bool Bool where
  toTriple := Zi.toTriple stageOneWeb.toMacroZi
  seed := (true, false)
  alive := stageOneBodyAll.1 (true, false)

theorem stageOneAsWhole : stageOneCore.toTriple.AsWhole := stageOneBodyAll.2

end ZiScratch

#print axioms ZiScratch.jointKernelCert
#print axioms ZiScratch.jointKernelLargest
#print axioms ZiScratch.jointKernelExactIff
#print axioms ZiScratch.jointKernelFinerWindow
#print axioms ZiScratch.jointKernelIdWindow
#print axioms ZiScratch.jointKernelIffObservedKernel
#print axioms ZiScratch.jointKernelIffObservedKernelGen
#print axioms ZiScratch.jointKernelVertical
#print axioms ZiScratch.reachLiftIffReadableKernelsClosed
#print axioms ZiScratch.fiberLiftIffObservedExact
#print axioms ZiScratch.fiberLiftIffSomeExact
#print axioms ZiScratch.fiberLiftDetIff
#print axioms ZiScratch.jointLiveToObservedLive
#print axioms ZiScratch.jointLiveIffObservedLive
#print axioms ZiScratch.reachLiftNotFiberLift
#print axioms ZiScratch.observedLiveNotJointLive
#print axioms ZiScratch.ziBasinIffKernel
#print axioms ZiScratch.ziJointSubBasin
#print axioms ZiScratch.ziBasinIsJointIff
#print axioms ZiScratch.ziJointLargest
#print axioms ZiScratch.ziJointSubBestSound
#print axioms ZiScratch.staticXiangNoSplit
#print axioms ZiScratch.noSplitIffStable
#print axioms ZiScratch.ziBasinDescendsIff
#print axioms ZiScratch.dynamicXiangFibreEquivariant
#print axioms ZiScratch.fiberLiftOfDynamicXiang
#print axioms ZiScratch.ziCoherentBasinIsJoint
#print axioms ZiScratch.ziLiveBasinIff
#print axioms ZiScratch.ziBodyIsLiveIff
#print axioms ZiScratch.ziBodyFibreCanStep
#print axioms ZiScratch.ziLiveCoherent
#print axioms ZiScratch.ziLiveBasinDescends
#print axioms ZiScratch.ziLedgerCert
#print axioms ZiScratch.ziLedgerBasin
#print axioms ZiScratch.ziLedgerJoint
#print axioms ZiScratch.unfedLiveBasinEmpty
#print axioms ZiScratch.ofTripleFaithful
#print axioms ZiScratch.sixSeparates
#print axioms ZiScratch.knowsAlwaysIffBestSound
#print axioms ZiScratch.fourLevels
#print axioms ZiScratch.jointIffKnowsAlwaysAlong
#print axioms ZiScratch.ziBasinIsBestSound
#print axioms ZiScratch.ziFourLevels
#print axioms ZiScratch.ziSoundCertSubKnows
#print axioms ZiScratch.ziKnowsIsCert
#print axioms ZiScratch.ziNoSplitAtIff
#print axioms ZiScratch.ziStaticXiangAllEqual
#print axioms ZiScratch.stageOneBodyAll
#print axioms ZiScratch.hiddenDrainJointEmpty
#print axioms ZiScratch.inhabitedHostJointEmpty
#print axioms ZiScratch.legibleHostBody
#print axioms ZiScratch.brokenTwoBasinNotLive
#print axioms ZiScratch.brokenOneBodyAllNoLift
#print axioms ZiScratch.gatedCoherentNoLift
#print axioms ZiScratch.microBasinsPullBack
#print axioms ZiScratch.brokenTwoStrict
#print axioms ZiScratch.Triple.bodyIffOuter
#print axioms ZiScratch.stageOneCore
#print axioms ZiScratch.stageOneAsWhole
