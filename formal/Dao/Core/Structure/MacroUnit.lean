import Dao.Core.Kernel.Unit
import Dao.Core.Structure.ZiOperator
import Dao.Core.Structure.HorizonAtlas
import Dao.Core.Structure.CoupledWeb

set_option genInjectivity false

/-!
# The Macro Unit of a Coupled Web, with a Frame

**Main theorem.** `webMacroKernel`: under `ExactHorizon`, `PooledBudget`, and `LocalStepsGlue`,
the live viability kernel of a reading guard on `macroProcess W` coincides with the live viability
kernel on `gluedProcess W` above the floor.
**Main theorem.** `webMacroBody`: under the same three premises, `(triple W g).AsWhole` holds and
its body is the set of states above the floor in the viability kernel of `g ∘ macroHorizon`.

`CoupledWeb.CoupledZiWeb` has no field that ties its atlas to its moves: `toMacroZi` steps when a
move is allowed and the atlas has *some* global section, a statement that mentions neither the
state nor the move. So the atlas cannot select moves, and `CoupledWeb.ziComposeEmergesMacroZi` can
hold on a web where no exact process on readings exists (`gatedComposesWithoutLift`: the available
moves are not constant on the fibres of the horizon). A `FramedWeb` is a `CoupledZiWeb` together
with one more datum, `frame s a : Claim → AtlasVal`, the section that the move `(s, a)` writes. On
it the glued process steps by `a` when `a` is allowed and every patch admits `frame s a`.

Three premises, each a property of the framed web:
- P1 `ExactHorizon`: on one fibre of the horizon, the offered moves, their observed effect and
  being above the pooled floor are the same. Its first two fields are, exactly, `FiberLift` of the
  glued process through the horizon (`exactHorizonIffFiberLift`).
- P2 `PooledBudget`: at each offered move pooled draw is at most pooled supply. Floor invariance
  follows from the existing `CoupledWeb.coupledZiWebMacroRetentive` and
  `ZiOperator.ziRetentiveReplenishPreservesFloor`; nothing is re-proved.
- P3 `LocalStepsGlue`: admissibility is local to a patch, moves glue over the atlas, and above the
  floor every patch has an admitted move, the moves agreeing where patches overlap. Under its two
  structural fields the third is equivalent to one-step progress (`localMovesAgreeIffCanStep`);
  it is checked patch by patch and pair by pair, but in general it is not easier than progress.

`webMacroKernel`: under P1, P2, P3, for every guard `g` on readings, the reading of `s` is in the
kernel of "macro floor, `g`, can step" for the observed process iff `s` is in the kernel of "above
the floor, `g` of the reading, can step" for the glued process, iff `s` is above the floor and in
the kernel of `g` of the reading. `webMacroBody` says the same set is the body
(`Unit.Triple.body`) of the framed web's triple. Each premise has a real web that satisfies the
other two and on which the end-to-end statement fails (`steeredWeb` for P1, `leakWeb` for P2,
`twistedRingWeb` for P3; `tornWeb`, on the existing `brokenPillarOneWeb`, for the second field of
P1). `exchangeWeb` (two token stores, the horizon their total) satisfies all three with a lossy
window, a guard that is not constant and an inhabited body (`exchangeNontrivial`); the budget holds
only after pooling and the atlas removes a move that `toMacroZi` takes below the floor
(`exchangeAtlasPrunes`).

What is not claimed. The macro object is a process with a floor predicate, not a `ZiOperator.Zi`
on readings; there is no ledger on the quotient. P4 is not a premise and channels are not used;
nothing here says "emergence". Progress is not derived from the sites' own `step` relations
(`CoupledZiWeb` gives only "allowed ⇒ each site steps"). The fields `floor` of P1 and `atlasLocal`
and `merge` of P3 have no countermodel of their own here. A condition easier to check than progress
(no holonomy on the overlap graph) is not proved. This is the standard theory of exact labelled
projections and invariance kernels, used to repair one construction of the library; no new
mathematics is claimed.
-/

namespace Dao.Core.Structure.MacroUnit

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale
open Dao.Core.Structure.ZiOperator
open Dao.Core.Structure.HorizonAtlas
open Dao.Core.Structure.CoupledWeb
open Dao.Core.Kernel.JointKernel
open Dao.Core.Kernel.Unit

universe u v w x y z q

/-! ## 1. Four lemmas on a process read through a window -/

section Window

variable {S : Type u} {A : Type v} {O : Type w}

/-- `FiberLift P q` holds if and only if the steps of the observed process from `q s` under `a` are
exactly the readings of the steps of `P` from `s` under `a`, for every `s` and `a`. -/
theorem fiberLiftIffObservedExact (P : Process S A) (q : S → O) :
    FiberLift P q ↔
      ∀ s a z, (observedProcess P q).step (q s) a z ↔ ∃ t, P.step s a t ∧ q t = z :=
  liftIffExactStep P q

/-- Under `FiberLift P q`, for a guard closed under the fibres of `q`, the invariance kernel and
the joint kernel are equivalent. -/
theorem kernelIffJointOfFiberLift {P : Process S A} {q : S → O} (hL : FiberLift P q)
    {G : S → Prop} (hG : Closed (fun a b => q a = q b) G) (s : S) :
    ViabilityKernel P G s ↔ JointKernel P q G s :=
  ⟨(jointKernelExactIff P q G).mpr (kernelClosedOfReachLift (reachLiftOfFiberLift hL) hG) s,
   jointKernelSubKernel P q G s⟩

/-- Under `FiberLift P q`, for a guard `g` on readings: `s` is in the invariance kernel of
"`g ∘ q` and can step" if and only if `q s` is in the invariance kernel of "`g` and can step" for
the observed process. -/
theorem liveKernelIffObserved {P : Process S A} {q : S → O} (hL : FiberLift P q)
    (g : O → Prop) (s : S) :
    ViabilityKernel P (fun x => g (q x) ∧ CanStep P x) s ↔
      ViabilityKernel (observedProcess P q) (fun z => g z ∧ CanStep (observedProcess P q) z)
        (q s) :=
  have hC := canStepClosedOfFiberLift hL
  (kernelIffJointOfFiberLift hL
      (G := fun x => g (q x) ∧ CanStep P x)
      (fun a ha b e => ⟨Eq.subst (motive := g) e ha.1, hC a ha.2 b e⟩) s).trans
    (jointLiveIffObservedLive P q g hC s)

/-- For a predicate `F` kept by every step of `P`, at each of whose states some step leaves, and
any guard `g`: `s` is in the invariance kernel of "`F`, `g`, and can step" if and only if `F s` and
`s` is in the invariance kernel of `g`. -/
theorem floorLiveKernelIff {P : Process S A} {F : S → Prop} (hInv : Invariant P F)
    (hLive : ∀ s, F s → CanStep P s) (g : S → Prop) (s : S) :
    ViabilityKernel P (fun x => (F x ∧ g x) ∧ CanStep P x) s ↔ F s ∧ ViabilityKernel P g s :=
  ⟨fun h => ⟨(h s (Reach.refl P s)).1.1, ViabilityKernel.mono (fun _ hx => hx.1.2) h⟩,
   fun ⟨h0, hg⟩ t hr => ⟨⟨hInv.reach hr h0, hg t hr⟩, hLive t (hInv.reach hr h0)⟩⟩

end Window

/-! ## 2. A web with a frame, and its glued process -/

/-- A `CoupledZiWeb` together with `frame s a`, the section over the atlas's claims that the move
`(s, a)` writes. -/
structure FramedWeb (Idx : Type u) (MicroS : Type z) (MicroOut : Type z)
    (JointS : Type v) (MacroOut : Type y) (Act : Type w)
    (Chan : Type x) (ChanVal : Type x)
    (Patch : Type u) (Claim : Type v) (AtlasVal : Type w) (V : Type q)
    extends CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V
    where
  frame : JointS → Act → Claim → AtlasVal

section Web

variable {Idx : Type u} {MicroS MicroOut : Type z} {JointS : Type v} {MacroOut : Type y}
  {Act : Type w} {Chan ChanVal : Type x} {Patch : Type u} {Claim : Type v} {AtlasVal : Type w}
  {V : Type q}
  (W : FramedWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)

/-- The move `(s, a)` is offered: `W` allows it and every patch of the atlas admits
`W.frame s a`. -/
def Offers (s : JointS) (a : Act) : Prop :=
  W.allowed s a ∧ ∀ k, W.atlas.admissible k (W.frame s a)

/-- The glued process of `W`: from `s`, label `a` leads to `W.jointNext s a` when the move is
offered. -/
def gluedProcess : Process JointS Act where
  step s a s' := Offers W s a ∧ s' = W.jointNext s a

/-- Pooled storage at `s` is at or above the pooled floor. -/
def AboveFloor (s : JointS) : Prop :=
  W.scale.le W.pooledFloor (W.pooledStorage s)

/-- Every step of the glued process is a step of `W.toMacroZi`. -/
theorem gluedStepIsMacroStep {s s' : JointS} {a : Act}
    (h : (gluedProcess W).step s a s') : W.toMacroZi.step s a s' :=
  ⟨h.1.1, ⟨W.frame s a, h.1.2⟩, h.2⟩

/-- Some step of the glued process leaves `s` if and only if some move is offered at `s`. -/
theorem canStepIffOffers (s : JointS) :
    CanStep (gluedProcess W) s ↔ ∃ a, Offers W s a :=
  ⟨fun ⟨a, _, h⟩ => ⟨a, h.1⟩, fun ⟨a, h⟩ => ⟨a, W.jointNext s a, h, rfl⟩⟩

/-- `toMacroZi` with `step` replaced by the glued step and `guard` by "above the floor and can
step"; every other field is that of `toMacroZi`. -/
def gluedZi : Zi JointS MacroOut Act Chan ChanVal V where
  stratum := W.macroStratum
  step := (gluedProcess W).step
  channels := W.macroChannels
  horizon := W.macroHorizon
  scale := W.scale
  storage := W.pooledStorage
  supply := W.pooledSupply
  draw := W.pooledDraw
  floor := W.pooledFloor
  guard := fun s => AboveFloor W s ∧ CanStep (gluedProcess W) s
  guardFloor := fun _ h => h.1
  dissipativeUpper := fun s a s' h =>
    W.toMacroZi.dissipativeUpper s a s' (gluedStepIsMacroStep W h)

/-- `s` is in the `ViableBasin` of `gluedZi W` if and only if `s` is in the invariance kernel of
"above the floor and can step" for the glued process. -/
theorem gluedBasinIffLiveKernel (s : JointS) :
    (gluedZi W).ViableBasin s ↔
      ViabilityKernel (gluedProcess W) (fun x => AboveFloor W x ∧ CanStep (gluedProcess W) x) s :=
  (kernelIffGfp (P := gluedProcess W)).symm

/-- The process on readings: the glued process observed through the horizon. -/
def macroProcess : Process MacroOut Act :=
  observedProcess (gluedProcess W) W.macroHorizon

/-- The readings of states above the floor. -/
def macroFloor : MacroOut → Prop :=
  fiberDecode W.macroHorizon (AboveFloor W)

/-- The triple of `W` at a guard `g` on readings: the glued process, the horizon, and "above the
floor and `g` of the reading". -/
def triple (g : MacroOut → Prop) : Triple JointS Act MacroOut :=
  ⟨gluedProcess W, W.macroHorizon, fun x => AboveFloor W x ∧ g (W.macroHorizon x)⟩

end Web

/-- For a web and every `s a s'`: `W.toMacroZi` steps from `s` by `a` to `s'` if and only if, for
some section `g`, the glued process of `W` with the constant frame `g` does. -/
theorem macroStepIffConstFrame {Idx : Type u} {MicroS MicroOut : Type z} {JointS : Type v}
    {MacroOut : Type y} {Act : Type w} {Chan ChanVal : Type x} {Patch : Type u} {Claim : Type v}
    {AtlasVal : Type w} {V : Type q}
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (s s' : JointS) (a : Act) :
    W.toMacroZi.step s a s' ↔
      ∃ g : Claim → AtlasVal,
        (gluedProcess (FramedWeb.mk W (fun _ _ => g))).step s a s' :=
  ⟨fun ⟨hA, ⟨g, hg⟩, hEq⟩ => ⟨g, ⟨hA, hg⟩, hEq⟩,
   fun ⟨g, ⟨hA, hg⟩, hEq⟩ => ⟨hA, ⟨g, hg⟩, hEq⟩⟩

/-! ## 3. The three premises -/

section Premises

variable {Idx : Type u} {MicroS MicroOut : Type z} {JointS : Type v} {MacroOut : Type y}
  {Act : Type w} {Chan ChanVal : Type x} {Patch : Type u} {Claim : Type v} {AtlasVal : Type w}
  {V : Type q}
  (W : FramedWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)

/-- P1: on two states with one reading, every move offered at the first is offered at the second,
an offered move leads to one reading, and being above the floor is the same. -/
structure ExactHorizon : Prop where
  offer : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, Offers W x a → Offers W y a
  next : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, Offers W x a →
    W.macroHorizon (W.jointNext x a) = W.macroHorizon (W.jointNext y a)
  floor : ∀ x y, W.macroHorizon x = W.macroHorizon y → AboveFloor W x → AboveFloor W y

/-- P2: at every offered move, pooled draw is at most pooled supply. -/
def PooledBudget : Prop :=
  ∀ s a, Offers W s a → W.scale.le (W.pooledDraw s a) (W.pooledSupply s a)

/-- At every state, any family of allowed moves, one per patch, whose frames agree wherever two
patches cover one claim, has an allowed move whose frame agrees with each member on the claims of
its patch. -/
def MovesGlue : Prop :=
  ∀ (s : JointS) (σ : Patch → Act), (∀ k, W.allowed s (σ k)) →
    (∀ k₁ k₂ c, W.atlas.covers k₁ c → W.atlas.covers k₂ c →
      W.frame s (σ k₁) c = W.frame s (σ k₂) c) →
    ∃ a, W.allowed s a ∧ ∀ k c, W.atlas.covers k c → W.frame s a c = W.frame s (σ k) c

/-- At `s` every patch has an allowed move whose frame it admits, and the frames of these moves
agree wherever two patches cover one claim. -/
def LocalMovesAgree (s : JointS) : Prop :=
  ∃ σ : Patch → Act, (∀ k, W.allowed s (σ k) ∧ W.atlas.admissible k (W.frame s (σ k))) ∧
    ∀ k₁ k₂ c, W.atlas.covers k₁ c → W.atlas.covers k₂ c →
      W.frame s (σ k₁) c = W.frame s (σ k₂) c

/-- P3: admissibility on a patch depends only on the claims it covers, moves glue, and above the
floor the patches have agreeing local moves. -/
structure LocalStepsGlue : Prop where
  atlasLocal : AtlasLocal W.atlas
  merge : MovesGlue W
  moves : ∀ s, AboveFloor W s → LocalMovesAgree W s

/-- The first two fields of P1 hold if and only if `FiberLift` holds for the glued process through
the horizon. -/
theorem exactHorizonIffFiberLift :
    ((∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, Offers W x a → Offers W y a) ∧
      (∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, Offers W x a →
        W.macroHorizon (W.jointNext x a) = W.macroHorizon (W.jointNext y a))) ↔
      FiberLift (gluedProcess W) W.macroHorizon :=
  ⟨fun ⟨hOffer, hNext⟩ s t e a _ hStep =>
     ⟨W.jointNext s a, ⟨hOffer t s e.symm a hStep.1, rfl⟩,
      (hNext t s e.symm a hStep.1).symm.trans (congrArg W.macroHorizon hStep.2).symm⟩,
   fun hL =>
     ⟨fun x y e a hOff =>
        match hL y x e.symm a (W.jointNext x a) ⟨hOff, rfl⟩ with
        | ⟨_, hy, _⟩ => hy.1,
      fun x y e a hOff =>
        match hL y x e.symm a (W.jointNext x a) ⟨hOff, rfl⟩ with
        | ⟨_, hy, hq⟩ => hq.symm.trans (congrArg W.macroHorizon hy.2)⟩⟩

/-- P1 gives `FiberLift` for the glued process through the horizon. -/
theorem ExactHorizon.fiberLift {W : FramedWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal
    Patch Claim AtlasVal V} (hP1 : ExactHorizon W) :
    FiberLift (gluedProcess W) W.macroHorizon :=
  (exactHorizonIffFiberLift W).mp ⟨hP1.offer, hP1.next⟩

/-- Under P2, every step of the glued process from a state above the floor ends above the floor.
The proof is `ZiOperator.ziRetentiveReplenishPreservesFloor` on `W.toMacroZi`, which is retentive
by `CoupledWeb.coupledZiWebMacroRetentive`. -/
theorem gluedFloorInvariant (hP2 : PooledBudget W) : Invariant (gluedProcess W) (AboveFloor W) :=
  fun s a _ hStep hFloor =>
    ziRetentiveReplenishPreservesFloor W.toMacroZi W.cancellative
      (coupledZiWebMacroRetentive W.toCoupledZiWeb) hFloor (hP2 s a hStep.1)
      (gluedStepIsMacroStep W hStep)

/-- With a local atlas and gluing moves, agreeing local moves at `s` give an offered move at
`s`. -/
theorem offersOfLocalMoves (hLocal : AtlasLocal W.atlas) (hMerge : MovesGlue W) {s : JointS}
    (h : LocalMovesAgree W s) : ∃ a, Offers W s a :=
  match h with
  | ⟨σ, hσ, hAgree⟩ =>
    match hMerge s σ (fun k => (hσ k).1) hAgree with
    | ⟨a, hA, hRestr⟩ =>
      ⟨a, hA, fun k =>
        hLocal k (W.frame s (σ k)) (W.frame s a) (fun c hc => (hRestr k c hc).symm) (hσ k).2⟩

/-- With a local atlas and gluing moves: `s` has agreeing local moves if and only if some step of
the glued process leaves `s`. -/
theorem localMovesAgreeIffCanStep (hLocal : AtlasLocal W.atlas) (hMerge : MovesGlue W)
    (s : JointS) : LocalMovesAgree W s ↔ CanStep (gluedProcess W) s :=
  ⟨fun h => (canStepIffOffers W s).mpr (offersOfLocalMoves W hLocal hMerge h),
   fun h =>
     match (canStepIffOffers W s).mp h with
     | ⟨a, hOff⟩ => ⟨fun _ => a, fun k => ⟨hOff.1, hOff.2 k⟩, fun _ _ _ _ _ => rfl⟩⟩

/-- Under P3 every state above the floor has a step of the glued process. -/
theorem gluedCanStepAboveFloor (hP3 : LocalStepsGlue W) (s : JointS) (hs : AboveFloor W s) :
    CanStep (gluedProcess W) s :=
  (canStepIffOffers W s).mpr (offersOfLocalMoves W hP3.atlasLocal hP3.merge (hP3.moves s hs))

end Premises

/-! ## 4. The repaired macro unit -/

section Theorem

variable {Idx : Type u} {MicroS MicroOut : Type z} {JointS : Type v} {MacroOut : Type y}
  {Act : Type w} {Chan ChanVal : Type x} {Patch : Type u} {Claim : Type v} {AtlasVal : Type w}
  {V : Type q}

/-- **The repaired macro unit.** For a framed web with P1, P2 and P3, every guard `g` on readings
and every joint state `s`: the reading of `s` is in the kernel of "macro floor, `g`, and can step"
for the process on readings iff `s` is in the kernel of "above the floor, `g` of the reading, and
can step" for the glued process; and that holds iff `s` is above the floor and in the kernel of
"`g` of the reading". -/
theorem webMacroKernel
    (W : FramedWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (hP1 : ExactHorizon W) (hP2 : PooledBudget W) (hP3 : LocalStepsGlue W)
    (g : MacroOut → Prop) (s : JointS) :
    (ViabilityKernel (macroProcess W)
        (fun z => (macroFloor W z ∧ g z) ∧ CanStep (macroProcess W) z) (W.macroHorizon s) ↔
      ViabilityKernel (gluedProcess W)
        (fun x => (AboveFloor W x ∧ g (W.macroHorizon x)) ∧ CanStep (gluedProcess W) x) s) ∧
    (ViabilityKernel (gluedProcess W)
        (fun x => (AboveFloor W x ∧ g (W.macroHorizon x)) ∧ CanStep (gluedProcess W) x) s ↔
      AboveFloor W s ∧ ViabilityKernel (gluedProcess W) (fun x => g (W.macroHorizon x)) s) :=
  have hRead : ∀ x, macroFloor W (W.macroHorizon x) ↔ AboveFloor W x :=
    (fiberDecodeExactIff W.macroHorizon (AboveFloor W)).mpr hP1.floor
  ⟨(liveKernelIffObserved hP1.fiberLift (fun z => macroFloor W z ∧ g z) s).symm.trans
     ⟨ViabilityKernel.mono (fun x hx => ⟨⟨(hRead x).mp hx.1.1, hx.1.2⟩, hx.2⟩),
      ViabilityKernel.mono (fun x hx => ⟨⟨(hRead x).mpr hx.1.1, hx.1.2⟩, hx.2⟩)⟩,
   floorLiveKernelIff (gluedFloorInvariant W hP2) (gluedCanStepAboveFloor W hP3)
     (fun x => g (W.macroHorizon x)) s⟩

/-- The end-to-end conclusion of `webMacroKernel` at a guard and a state: the reading of `s` is in
the kernel of "macro floor, `g`, and can step" iff `s` is above the floor and in the kernel of
"`g` of the reading". -/
def MacroKernelExact
    (W : FramedWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (g : MacroOut → Prop) (s : JointS) : Prop :=
  ViabilityKernel (macroProcess W)
      (fun z => (macroFloor W z ∧ g z) ∧ CanStep (macroProcess W) z) (W.macroHorizon s) ↔
    AboveFloor W s ∧ ViabilityKernel (gluedProcess W) (fun x => g (W.macroHorizon x)) s

/-- Under P1, P2 and P3, `MacroKernelExact W g s` for every `g` and `s`. -/
theorem webMacroKernelExact
    (W : FramedWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (hP1 : ExactHorizon W) (hP2 : PooledBudget W) (hP3 : LocalStepsGlue W)
    (g : MacroOut → Prop) (s : JointS) : MacroKernelExact W g s :=
  (webMacroKernel W hP1 hP2 hP3 g s).1.trans (webMacroKernel W hP1 hP2 hP3 g s).2

/-- Under P1, P2 and P3, for every guard `g` on readings: the triple of `W` at `g` is `AsWhole`,
and `s` is in its body (`Unit.Triple.body`) iff `s` is above the floor and in the kernel of "`g` of
the reading" for the glued process. -/
theorem webMacroBody
    (W : FramedWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (hP1 : ExactHorizon W) (hP2 : PooledBudget W) (hP3 : LocalStepsGlue W)
    (g : MacroOut → Prop) (s : JointS) :
    (triple W g).AsWhole ∧
    ((triple W g).body s ↔
      AboveFloor W s ∧ ViabilityKernel (gluedProcess W) (fun x => g (W.macroHorizon x)) s) :=
  have hL := hP1.fiberLift
  ⟨hL,
   (kernelIffJointOfFiberLift hL
      (G := fun x => (AboveFloor W x ∧ g (W.macroHorizon x)) ∧ CanStep (gluedProcess W) x)
      (fun a ha b e =>
        ⟨⟨hP1.floor a b e ha.1.1, Eq.subst (motive := g) e ha.1.2⟩,
         canStepClosedOfFiberLift hL a ha.2 b e⟩) s).symm.trans
     (webMacroKernel W hP1 hP2 hP3 g s).2⟩

/-- Without the dynamical half of P1: under P2, P3 and a floor constant on the fibres of the
horizon, the reading of `s` is in the kernel of "macro floor and can step" for the process on
readings iff `s` is in the kernel of "above the floor and can step" for the glued process, iff `s`
is above the floor. Exactness does work only for a further guard `g`. -/
theorem webFloorKernel
    (W : FramedWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (hFloor : ∀ x y, W.macroHorizon x = W.macroHorizon y → AboveFloor W x → AboveFloor W y)
    (hP2 : PooledBudget W) (hP3 : LocalStepsGlue W) (s : JointS) :
    (ViabilityKernel (macroProcess W)
        (fun z => macroFloor W z ∧ CanStep (macroProcess W) z) (W.macroHorizon s) ↔
      ViabilityKernel (gluedProcess W)
        (fun x => AboveFloor W x ∧ CanStep (gluedProcess W) x) s) ∧
    (ViabilityKernel (gluedProcess W)
        (fun x => AboveFloor W x ∧ CanStep (gluedProcess W) x) s ↔ AboveFloor W s) :=
  have hJoint : ViabilityKernel (gluedProcess W)
      (fun x => AboveFloor W x ∧ CanStep (gluedProcess W) x) s ↔ AboveFloor W s :=
    ⟨fun h => (h s (Reach.refl _ s)).1,
     fun h0 =>
       ViabilityCert.kernel (P := gluedProcess W)
         (guard := fun x => AboveFloor W x ∧ CanStep (gluedProcess W) x) (K := AboveFloor W)
         ⟨fun x hx => ⟨hx, gluedCanStepAboveFloor W hP3 x hx⟩, gluedFloorInvariant W hP2⟩ h0⟩
  have hMacro : ViabilityKernel (macroProcess W)
      (fun z => macroFloor W z ∧ CanStep (macroProcess W) z) (W.macroHorizon s) ↔
      macroFloor W (W.macroHorizon s) :=
    ⟨fun h => (h _ (Reach.refl _ _)).1,
     fun hz =>
       ViabilityCert.kernel (P := macroProcess W)
         (guard := fun z => macroFloor W z ∧ CanStep (macroProcess W) z) (K := macroFloor W)
         ⟨fun _ ⟨r, hq, hF⟩ =>
            ⟨⟨r, hq, hF⟩,
             match gluedCanStepAboveFloor W hP3 r hF with
             | ⟨a, t, hStep⟩ => ⟨a, W.macroHorizon t, r, t, hq, hStep, rfl⟩⟩,
          fun _ a _ ⟨s₁, t₁, hq₁, hStep, hq'⟩ ⟨r, hq, hF⟩ =>
            ⟨t₁, hq',
             gluedFloorInvariant W hP2 s₁ a t₁ hStep (hFloor r s₁ (hq.trans hq₁.symm) hF)⟩⟩
         hz⟩
  ⟨hMacro.trans
     (((fiberDecodeExactIff W.macroHorizon (AboveFloor W)).mpr hFloor s).trans hJoint.symm),
   hJoint⟩

end Theorem

/-! ## 5. How `CoupledWeb.ziComposeEmergesMacroZi` relates -/

section Existing

variable {Idx : Type u} {MicroS MicroOut : Type z} {JointS : Type v} {MacroOut : Type y}
  {Act : Type w} {Chan ChanVal : Type x} {Patch : Type u} {Claim : Type v} {AtlasVal : Type w}
  {V : Type q}

theorem siteUpperAtScale {S : Type z} {O : Type z} {A : Type w} {C CV : Type x}
    (U : Zi S O A C CV V) (sc : OrderedScale V) (hSync : U.scale = sc)
    {m m' : S} {a : A} (hStep : U.step m a m') :
    sc.le (sc.add (U.storage m') (U.draw m a)) (sc.add (U.storage m) (U.supply m a)) :=
  Eq.subst
    (motive := fun t : OrderedScale V =>
      t.le (t.add (U.storage m') (U.draw m a)) (t.add (U.storage m) (U.supply m a)))
    hSync (U.dissipativeUpper m a m' hStep)

/-- The site ledgers of a web over the steps of `W.toMacroZi`, as an `OrderedScale.Network` on
`W.scale` (the upper law of each site). -/
def siteNetwork
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V) :
    Network V W.scale Idx JointS Act where
  nodes := W.sites
  step := W.toMacroZi.step
  storage := fun i s => (W.microUnits i).storage (W.projSite i s)
  inRate := fun i s a => (W.microUnits i).supply (W.projSite i s) (W.localAct i s a)
  outRate := fun i s a => (W.microUnits i).draw (W.projSite i s) (W.localAct i s a)
  dissipative := fun i hi s a _ hStep =>
    Eq.subst
      (motive := fun t : JointS =>
        W.scale.le
          (W.scale.add ((W.microUnits i).storage (W.projSite i t))
            ((W.microUnits i).draw (W.projSite i s) (W.localAct i s a)))
          (W.scale.add ((W.microUnits i).storage (W.projSite i s))
            ((W.microUnits i).supply (W.projSite i s) (W.localAct i s a))))
      hStep.2.2.symm
      (siteUpperAtScale (W.microUnits i) W.scale (W.scaleSync i)
        (W.siteStepConsistent i hi s a hStep.1 hStep.2.1))

/-- The ledger of `W.toMacroZi` is `OrderedScale.Network.pooled` of the site network: one step
relation, and pooled storage, supply and draw are its storage and rates. -/
theorem macroLedgerIsPooled
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V) :
    ((siteNetwork W).pooled W.interchange).step = W.toMacroZi.step ∧
    (∀ s, ((siteNetwork W).pooled W.interchange).storage s = W.toMacroZi.storage s) ∧
    (∀ s a, ((siteNetwork W).pooled W.interchange).inRate a s = W.toMacroZi.supply s a) ∧
    (∀ s a, ((siteNetwork W).pooled W.interchange).outRate a s = W.toMacroZi.draw s a) :=
  ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Under the dynamical premise of `ziComposeEmergesMacroZi` (`jointNext` respects the fibres of
the horizon) and its gluing premise: `W.toMacroZi` has an exact process on readings (`FiberLift`)
if and only if the allowed moves are constant on the fibres of the horizon — the premise that
`ziComposeEmergesMacroZi` lacks. -/
theorem macroZiFiberLiftIff
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (hNext : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a,
      W.macroHorizon (W.jointNext x a) = W.macroHorizon (W.jointNext y a))
    (hGlue : GlobalSection W.atlas) :
    FiberLift W.toMacroZi.toProcess W.macroHorizon ↔
      ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, W.allowed y a → W.allowed x a :=
  ⟨fun hL x y e a hA =>
     match hL x y e a (W.jointNext y a) ⟨hA, hGlue, rfl⟩ with
     | ⟨_, hx, _⟩ => hx.1,
   fun hAllow s t e a _ hStep =>
     ⟨W.jointNext s a, ⟨hAllow s t e a hStep.1, hStep.2.1, rfl⟩,
      (hNext s t e a).trans (congrArg W.macroHorizon hStep.2.2).symm⟩⟩

/-- With the dynamical premise of `ziComposeEmergesMacroZi` and the missing premise "allowed moves
are constant on the fibres of the horizon", and a guard read through the horizon: `s` is in
`W.toMacroZi.ViableBasin` iff its reading is in the invariance kernel of `G` for the observed
process. This is `JointKernel.localExactKernelIff` (the transfer along an exact labelled
projection) applied to `toMacroZi`. -/
theorem macroZiBasinDescends
    (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
    (hNext : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a,
      W.macroHorizon (W.jointNext x a) = W.macroHorizon (W.jointNext y a))
    (hAllow : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, W.allowed y a → W.allowed x a)
    (G : MacroOut → Prop) (hG : ∀ x, W.toMacroZi.guard x ↔ G (W.macroHorizon x)) (s : JointS) :
    W.toMacroZi.ViableBasin s ↔
      ViabilityKernel (observedProcess W.toMacroZi.toProcess W.macroHorizon) G
        (W.macroHorizon s) :=
  have hL : FiberLift W.toMacroZi.toProcess W.macroHorizon :=
    fun s t e a _ hStep =>
      ⟨W.jointNext s a, ⟨hAllow s t e a hStep.1, hStep.2.1, rfl⟩,
       (hNext s t e a).trans (congrArg W.macroHorizon hStep.2.2).symm⟩
  (kernelIffGfp (P := W.toMacroZi.toProcess)).symm.trans
    ((Iff.intro (ViabilityKernel.mono (fun x hx => (hG x).mp hx))
        (ViabilityKernel.mono (fun x hx => (hG x).mpr hx))).trans
      (localExactKernelIff W.toMacroZi.toProcess
        (observedProcess W.toMacroZi.toProcess W.macroHorizon) W.macroHorizon
        ((fiberLiftIffObservedExact _ _).mp hL) G s))

end Existing

/-- `CoupledWeb.stageOneWeb` with every move allowed only where the hidden second coordinate is
`true`. -/
def gatedWeb : CoupledZiWeb Bool Bool Bool (Bool × Bool) Bool Bool Nat Bool Unit Unit Bool Nat :=
  { stageOneWeb with
    allowed := fun s _ => s.2 = true
    siteStepConsistent := fun i hi s a _ hGlue =>
      stageOneWeb.siteStepConsistent i hi s a True.intro hGlue }

/-- On `gatedWeb`, `CoupledWeb.ziComposeEmergesMacroZi` applies (its conclusion is stated here at
every initial state above the floor), while `W.toMacroZi` has no exact process on readings and the
allowed moves are not constant on the fibres of the horizon: `(false, true)` and `(false, false)`
have one reading and only the first allows a move. -/
theorem gatedComposesWithoutLift :
    (∀ s₀ : Bool × Bool,
      ZiMacroCoherent gatedWeb.toMacroZi gatedWeb.jointNext gatedWeb.toMacroZi.guard ∧
      gatedWeb.toMacroZi.ViableBasin s₀) ∧
    ¬ FiberLift gatedWeb.toMacroZi.toProcess gatedWeb.macroHorizon ∧
    (gatedWeb.macroHorizon (false, true) = gatedWeb.macroHorizon (false, false) ∧
      gatedWeb.allowed (false, true) false ∧ ¬ gatedWeb.allowed (false, false) false) :=
  ⟨fun s₀ =>
     (ziComposeEmergesMacroZi gatedWeb
        (fun b => (b, false)) (fun _ => rfl)
        (fun _ _ hEq a => congrArg (fun b => cond a (!b) b) hEq)
        (fun _ hs _ _ => hs) (fun _ _ _ => Nat.le_refl 2)
        ⟨fun _ => true, fun _ => True.intro⟩ Nat.zero_lt_one
        (s₀ := s₀) (Nat.le_refl 2)).2.2,
   fun hL =>
     match hL (false, false) (false, true) rfl false
        (gatedWeb.jointNext (false, true) false) ⟨rfl, ⟨fun _ => true, fun _ => True.intro⟩, rfl⟩
     with
     | ⟨_, hStep, _⟩ => Bool.noConfusion hStep.1,
   rfl, rfl, fun h => Bool.noConfusion h⟩

/-! ## 6. A web on which the theorem applies: two token stores and one link -/

/-- Channels that read nothing and write nothing. -/
def idleChannels (S : Type u) (A : Type w) : ZiModularChannels S Unit Unit A where
  readChan _ _ := ()
  intervene _ _ s := s
  causalScope _ _ := True
  scopeRefl _ := trivial

/-- The step of a token store: `true` gives one token away (needs one), `false` takes one in. -/
def tokenStep (b : Bool) (m m' : Nat) : Prop :=
  match b with
  | true => m' + 1 = m
  | false => m' = m + 1

/-- The supply of a token store: 1 when it takes, 0 when it gives. -/
def tokenSupply (b : Bool) : Nat :=
  match b with
  | true => 0
  | false => 1

/-- The draw of a token store: 1 when it gives, 0 when it takes. -/
def tokenDraw (b : Bool) : Nat :=
  match b with
  | true => 1
  | false => 0

/-- For every token step `m —b→ m'`: `m' + draw ≤ m + supply`. -/
theorem tokenUpper : ∀ (b : Bool) (m m' : Nat), tokenStep b m m' →
    m' + tokenDraw b ≤ m + tokenSupply b
  | true, _, _, h => Nat.le_of_eq h
  | false, _, _, h => Nat.le_of_eq h

/-- For every token step `m —b→ m'`: `m + supply ≤ m' + draw`. -/
theorem tokenLower : ∀ (b : Bool) (m m' : Nat), tokenStep b m m' →
    m + tokenSupply b ≤ m' + tokenDraw b
  | true, _, _, h => Nat.le_of_eq h.symm
  | false, _, _, h => Nat.le_of_eq h.symm

/-- A token store on `Nat` driven by actions read as give (`true`) or take (`false`); its own floor
is 1. -/
def tokenUnitVia {A : Type} (reads : A → Bool) : Zi Nat Nat A Unit Unit Nat where
  stratum := 0
  step := fun m a m' => tokenStep (reads a) m m'
  channels := idleChannels Nat A
  horizon := id
  scale := natOrderedScale
  storage := id
  supply := fun _ a => tokenSupply (reads a)
  draw := fun _ a => tokenDraw (reads a)
  floor := 1
  guard := fun m => 1 ≤ m
  guardFloor := fun _ h => h
  dissipativeUpper := fun m a m' h => tokenUpper (reads a) m m' h

/-- Every step of `tokenUnitVia` keeps `storage + supply ≤ storage' + draw`. -/
theorem tokenViaRetentive {A : Type} (reads : A → Bool) : ZiRetentive (tokenUnitVia reads) :=
  fun m a m' h => tokenLower (reads a) m m' h

/-- The token store driven directly by `Bool` actions. -/
def tokenUnit : Zi Nat Nat Bool Unit Unit Nat :=
  tokenUnitVia (fun b : Bool => b)

/-- In an exchange the left store gives iff it is not empty. -/
def leftGives : Nat × Nat → Bool
  | (0, _) => false
  | (_ + 1, _) => true

/-- One token moves from the left store if it has one, otherwise from the right store. -/
def exchangeNext : Nat × Nat → Nat × Nat
  | (0, 0) => (0, 0)
  | (0, m + 1) => (1, m)
  | (k + 1, m) => (k, m + 1)

/-- The store of site `false` (left) or `true` (right). -/
def exchangeProj (i : Bool) (s : Nat × Nat) : Nat :=
  match i with
  | false => s.1
  | true => s.2

/-- Joint action `true` (exchange) tells one site to give and the other to take, by `leftGives`;
joint action `false` (dump) tells both sites to give. -/
def exchangeAct (i : Bool) (s : Nat × Nat) (a : Bool) : Bool :=
  match a, i with
  | true, false => leftGives s
  | true, true => !leftGives s
  | false, _ => true

/-- Exchange moves one token; dump removes one token from each store. -/
def exchangeJointNext (s : Nat × Nat) (a : Bool) : Nat × Nat :=
  match a with
  | true => exchangeNext s
  | false => (s.1 - 1, s.2 - 1)

/-- What the two stores can do: exchange needs one token somewhere, dump needs one in each. -/
def exchangeAllowed (s : Nat × Nat) (a : Bool) : Prop :=
  match a with
  | true => 1 ≤ s.1 + s.2
  | false => 1 ≤ s.1 ∧ 1 ≤ s.2

/-- One patch over the two port ends: one end gives iff the other takes. -/
def linkAtlas : HorizonAtlas Unit Bool Bool where
  covers _ _ := True
  admissible _ g := g false = !(g true)

/-- For every site, joint state and allowed joint action of the exchange, the site's store takes
its `tokenUnit` step. -/
theorem exchangeSiteStep : ∀ (i : Bool) (s : Nat × Nat) (a : Bool), exchangeAllowed s a →
    tokenUnit.step (exchangeProj i s) (exchangeAct i s a) (exchangeProj i (exchangeJointNext s a))
  | _, (0, 0), true, h => absurd h (Nat.not_succ_le_zero 0)
  | false, (0, _ + 1), true, _ => rfl
  | true, (0, _ + 1), true, _ => rfl
  | false, (_ + 1, _), true, _ => rfl
  | true, (_ + 1, _), true, _ => rfl
  | false, (_, _), false, h => subAddCancel h.1
  | true, (_, _), false, h => subAddCancel h.2

/-- Two `tokenUnit` stores, the horizon their total, the atlas the one link between them, and the
frame "each port end carries the local action of its site"; both sites have floor 1, so the pooled
floor is 2. -/
def exchangeWeb :
    FramedWeb Bool Nat Nat (Nat × Nat) Nat Bool Unit Unit Unit Bool Bool Nat where
  microStratum := 0
  macroStratum := 1
  sites := [false, true]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  microUnits := fun _ => tokenUnit
  projSite := exchangeProj
  localAct := exchangeAct
  scaleSync := fun _ => rfl
  stratumSync := fun _ => rfl
  jointNext := exchangeJointNext
  allowed := exchangeAllowed
  macroChannels := idleChannels (Nat × Nat) Bool
  macroHorizon := fun s => s.1 + s.2
  atlas := linkAtlas
  siteStepConsistent := fun i _ s a hAllow _ => exchangeSiteStep i s a hAllow
  siteRetentive := fun _ _ => tokenViaRetentive _
  frame := fun s a i => exchangeAct i s a

theorem boolNotNot : ∀ b : Bool, b = !(!b)
  | true => rfl
  | false => rfl

/-- `exchangeNext` keeps the total. -/
theorem exchangeNextSum : ∀ s : Nat × Nat, (exchangeNext s).1 + (exchangeNext s).2 = s.1 + s.2
  | (0, 0) => rfl
  | (0, m + 1) => (Nat.add_comm 1 m).trans (Nat.zero_add (m + 1)).symm
  | (k + 1, m) => (Nat.succ_add k m).symm

/-- On `exchangeWeb` a move is offered iff it is the exchange and the total is at least 1. -/
theorem exchangeOffersIff (s : Nat × Nat) (a : Bool) :
    Offers exchangeWeb s a ↔ a = true ∧ 1 ≤ s.1 + s.2 :=
  ⟨fun h =>
     match a, h with
     | true, h => ⟨rfl, h.1⟩
     | false, h => Bool.noConfusion (show true = false from h.2 ()),
   fun ⟨ha, hs⟩ =>
     match a, ha with
     | _, rfl => ⟨hs, fun _ => boolNotNot (leftGives s)⟩⟩

/-- At the exchange move pooled draw is at most pooled supply. -/
theorem exchangeBalance :
    ∀ s : Nat × Nat, exchangeWeb.pooledDraw s true ≤ exchangeWeb.pooledSupply s true
  | (0, _) => Nat.le_refl 1
  | (_ + 1, _) => Nat.le_refl 1

/-- `exchangeWeb` satisfies P1. -/
theorem exchangeExactHorizon : ExactHorizon exchangeWeb where
  offer := fun x y hEq a h =>
    match (exchangeOffersIff x a).mp h with
    | ⟨ha, hx⟩ =>
      (exchangeOffersIff y a).mpr ⟨ha, Eq.subst (motive := fun n : Nat => 1 ≤ n) hEq hx⟩
  next := fun x y hEq a h =>
    match a, (exchangeOffersIff x a).mp h with
    | _, ⟨rfl, _⟩ => (exchangeNextSum x).trans (hEq.trans (exchangeNextSum y).symm)
  floor := fun _ _ hEq hx => Eq.subst (motive := fun n : Nat => 2 ≤ n) hEq hx

/-- `exchangeWeb` satisfies P2. -/
theorem exchangePooledBudget : PooledBudget exchangeWeb :=
  fun s a h =>
    match a, (exchangeOffersIff s a).mp h with
    | _, ⟨rfl, _⟩ => exchangeBalance s

/-- `exchangeWeb` satisfies P3. -/
theorem exchangeLocalStepsGlue : LocalStepsGlue exchangeWeb where
  atlasLocal := fun _ _ _ hSame hAdm =>
    (hSame false trivial).symm.trans (hAdm.trans (congrArg Bool.not (hSame true trivial)))
  merge := fun _ σ hA _ => ⟨σ (), hA (), fun _ _ _ => rfl⟩
  moves := fun s hs =>
    have hOff : Offers exchangeWeb s true :=
      (exchangeOffersIff s true).mpr ⟨rfl, Nat.le_trans (Nat.le_succ 1) hs⟩
    ⟨fun _ => true, fun k => ⟨hOff.1, hOff.2 k⟩, fun _ _ _ _ _ => rfl⟩

/-- On `exchangeWeb`, for every guard `g` on totals and every joint state: `MacroKernelExact`. -/
theorem exchangeMacroKernel (g : Nat → Prop) (s : Nat × Nat) :
    MacroKernelExact exchangeWeb g s :=
  webMacroKernelExact exchangeWeb exchangeExactHorizon exchangePooledBudget
    exchangeLocalStepsGlue g s

/-- `exchangeWeb` is not trivial for its triple at the guard "above the floor": the window is lossy
(`(2,1)` and `(1,2)` have one total); the guard is not constant (`(1,1)` is above the floor and
`(1,0)` is not); the body is inhabited (`(1,1)` is in it, and so is every state above the floor);
and the triple is `AsWhole`. -/
theorem exchangeNontrivial :
    (exchangeWeb.macroHorizon (2, 1) = exchangeWeb.macroHorizon (1, 2) ∧
      ((2, 1) : Nat × Nat) ≠ (1, 2)) ∧
    ((triple exchangeWeb (fun _ => True)).guard (1, 1) ∧
      ¬ (triple exchangeWeb (fun _ => True)).guard (1, 0)) ∧
    ((triple exchangeWeb (fun _ => True)).body (1, 1) ∧
      ∀ s, AboveFloor exchangeWeb s → (triple exchangeWeb (fun _ => True)).body s) ∧
    (triple exchangeWeb (fun _ => True)).AsWhole :=
  have hBody := webMacroBody exchangeWeb exchangeExactHorizon exchangePooledBudget
    exchangeLocalStepsGlue (fun _ => True)
  ⟨⟨rfl, fun h => Nat.succ_ne_self 1 (congrArg Prod.fst h)⟩,
   ⟨⟨Nat.le_refl 2, trivial⟩, fun h => Nat.not_succ_le_self 1 h.1⟩,
   ⟨((hBody (1, 1)).2).mpr ⟨Nat.le_refl 2, fun _ _ => trivial⟩,
    fun s hs => ((hBody s).2).mpr ⟨hs, fun _ _ => trivial⟩⟩,
   (hBody (1, 1)).1⟩

/-- On `exchangeWeb` the floor holds only after pooling and the frame does work: the glued process
moves `(1,1)` to `(0,2)`, where the left store is under its own floor and the pool is not; at that
move the left store alone has draw above supply; the dump move at `(1,1)` is allowed and not
offered, and it is a step of `toMacroZi` to `(0,0)`, below the pooled floor, so `(1,1)` is outside
`toMacroZi.ViableBasin`, while `(1,1)` is in the `ViableBasin` of `gluedZi`. -/
theorem exchangeAtlasPrunes :
    ((gluedProcess exchangeWeb).step (1, 1) true (0, 2) ∧
      ¬ tokenUnit.guard (exchangeWeb.projSite false (0, 2)) ∧ AboveFloor exchangeWeb (0, 2)) ∧
    (¬ tokenUnit.draw 1 (exchangeWeb.localAct false (1, 1) true) ≤
        tokenUnit.supply 1 (exchangeWeb.localAct false (1, 1) true)) ∧
    (exchangeWeb.allowed (1, 1) false ∧ ¬ Offers exchangeWeb (1, 1) false ∧
      exchangeWeb.toMacroZi.step (1, 1) false (0, 0) ∧ ¬ AboveFloor exchangeWeb (0, 0) ∧
      ¬ exchangeWeb.toMacroZi.ViableBasin (1, 1)) ∧
    (gluedZi exchangeWeb).ViableBasin (1, 1) :=
  have hDump : exchangeWeb.toMacroZi.step (1, 1) false (0, 0) :=
    ⟨⟨Nat.le_refl 1, Nat.le_refl 1⟩, ⟨fun i => !i, fun _ => rfl⟩, rfl⟩
  have hLow : ¬ AboveFloor exchangeWeb (0, 0) := Nat.not_succ_le_zero 1
  ⟨⟨⟨(exchangeOffersIff (1, 1) true).mpr ⟨rfl, Nat.le_succ 1⟩, rfl⟩,
    Nat.not_succ_le_zero 0, Nat.le_refl 2⟩,
   Nat.not_succ_le_zero 0,
   ⟨⟨Nat.le_refl 1, Nat.le_refl 1⟩,
    fun h => Bool.noConfusion ((exchangeOffersIff (1, 1) false).mp h).1,
    hDump, hLow,
    fun hV => hLow (ziViableBasinKeepsFloor exchangeWeb.toMacroZi hV (Reach.ofStep hDump))⟩,
   (gluedBasinIffLiveKernel exchangeWeb (1, 1)).mpr
     ((webFloorKernel exchangeWeb exchangeExactHorizon.floor exchangePooledBudget
        exchangeLocalStepsGlue (1, 1)).2.mpr (Nat.le_refl 2))⟩

/-- A seed of the exchange: the triple at "above the floor" with `(1,1)` in its body. -/
def exchangeCore : ZiCore (Nat × Nat) Bool Nat where
  toTriple := triple exchangeWeb (fun _ => True)
  seed := (1, 1)
  alive := exchangeNontrivial.2.2.1.1

/-! ## 7. One web per premise -/

/-- `stageOneWeb` with each state allowing exactly the move equal to its hidden second coordinate,
framed by the move itself at the one claim. -/
def steeredWeb : FramedWeb Bool Bool Bool (Bool × Bool) Bool Bool Nat Bool Unit Unit Bool Nat :=
  { stageOneWeb with
    allowed := fun s a => a = s.2
    siteStepConsistent := fun i hi s a _ hGlue =>
      stageOneWeb.siteStepConsistent i hi s a True.intro hGlue
    frame := fun _ a _ => a }

/-- P1 fails on `steeredWeb` through its first field: P2 and P3 hold, `jointNext` and the floor
respect the fibres of the horizon, `(false, true)` and `(false, false)` have one reading and only
the first offers move `true`, and `MacroKernelExact` fails at the guard "reading is `false`" and
`(false, false)`. -/
theorem steeredWebRefutesWithoutOffer :
    PooledBudget steeredWeb ∧ LocalStepsGlue steeredWeb ∧
    (∀ x y, steeredWeb.macroHorizon x = steeredWeb.macroHorizon y → ∀ a,
      steeredWeb.macroHorizon (steeredWeb.jointNext x a) =
        steeredWeb.macroHorizon (steeredWeb.jointNext y a)) ∧
    (∀ x y, steeredWeb.macroHorizon x = steeredWeb.macroHorizon y →
      AboveFloor steeredWeb x → AboveFloor steeredWeb y) ∧
    (steeredWeb.macroHorizon (false, true) = steeredWeb.macroHorizon (false, false) ∧
      Offers steeredWeb (false, true) true ∧ ¬ Offers steeredWeb (false, false) true) ∧
    ¬ MacroKernelExact steeredWeb (fun z => z = false) (false, false) :=
  have hStay : ViabilityKernel (gluedProcess steeredWeb)
      (fun x => steeredWeb.macroHorizon x = false) (false, false) :=
    ViabilityCert.kernel (P := gluedProcess steeredWeb)
      (guard := fun x => steeredWeb.macroHorizon x = false) (K := fun x => x = (false, false))
      ⟨fun _ hx => congrArg Prod.fst hx,
       fun s a t hStep hs => by
         subst hs
         have ha : a = false := hStep.1.1
         subst ha
         exact hStep.2⟩
      rfl
  ⟨fun _ _ _ => Nat.le_refl 2,
   ⟨fun _ _ _ _ _ => True.intro,
    fun _ σ hA _ => ⟨σ (), hA (), fun _ _ _ => rfl⟩,
    fun s _ => ⟨fun _ => s.2, fun _ => ⟨rfl, True.intro⟩, fun _ _ _ _ _ => rfl⟩⟩,
   fun _ _ hEq a => congrArg (fun b => cond a (!b) b) hEq,
   fun _ _ _ _ => Nat.le_refl 2,
   ⟨rfl, ⟨rfl, fun _ => True.intro⟩, fun h => Bool.noConfusion h.1⟩,
   fun hIff =>
     have hK := hIff.mpr ⟨Nat.le_refl 2, hStay⟩
     Bool.noConfusion
       (hK true (Reach.ofStep (a := true)
         ⟨(false, true), (true, false), rfl, ⟨⟨rfl, fun _ => True.intro⟩, rfl⟩, rfl⟩)).1.2⟩

/-- `CoupledWeb.brokenPillarOneWeb` with the constant frame. -/
def tornWeb : FramedWeb Bool Bool Bool (Bool × Bool) Bool Unit Unit Unit Unit Unit Bool Nat :=
  ⟨brokenPillarOneWeb, fun _ _ _ => true⟩

/-- P1 fails on `tornWeb` through its second field: P2 and P3 hold, offered moves and the floor
respect the fibres of the horizon, `(false, true)` and `(false, false)` have one reading and the one
move sends them to different readings, and `MacroKernelExact` fails at the guard "reading is
`false`" and `(false, false)`. -/
theorem tornWebRefutesWithoutNext :
    PooledBudget tornWeb ∧ LocalStepsGlue tornWeb ∧
    (∀ x y, tornWeb.macroHorizon x = tornWeb.macroHorizon y → ∀ a,
      Offers tornWeb x a → Offers tornWeb y a) ∧
    (∀ x y, tornWeb.macroHorizon x = tornWeb.macroHorizon y →
      AboveFloor tornWeb x → AboveFloor tornWeb y) ∧
    (tornWeb.macroHorizon (false, true) = tornWeb.macroHorizon (false, false) ∧
      tornWeb.macroHorizon (tornWeb.jointNext (false, true) ()) ≠
        tornWeb.macroHorizon (tornWeb.jointNext (false, false) ())) ∧
    ¬ MacroKernelExact tornWeb (fun z => z = false) (false, false) :=
  have hStay : ViabilityKernel (gluedProcess tornWeb)
      (fun x => tornWeb.macroHorizon x = false) (false, false) :=
    ViabilityCert.kernel (P := gluedProcess tornWeb)
      (guard := fun x => tornWeb.macroHorizon x = false)
      (K := fun x => x = (false, false))
      ⟨fun _ hx => congrArg Prod.fst hx,
       fun s _ t hStep hs => by
         subst hs
         exact hStep.2⟩
      rfl
  ⟨fun _ _ _ => Nat.le_refl 2,
   ⟨fun _ _ _ _ _ => True.intro,
    fun _ σ hA _ => ⟨σ (), hA (), fun _ _ _ => rfl⟩,
    fun _ _ => ⟨fun _ => (), fun _ => ⟨trivial, True.intro⟩, fun _ _ _ _ _ => rfl⟩⟩,
   fun _ _ _ _ _ => ⟨trivial, fun _ => True.intro⟩,
   fun _ _ _ _ => Nat.le_refl 2,
   ⟨rfl, fun h => Bool.noConfusion h⟩,
   fun hIff =>
     have hK := hIff.mpr ⟨Nat.le_refl 2, hStay⟩
     Bool.noConfusion
       (hK true (Reach.ofStep (a := ())
         ⟨(false, true), (true, false), rfl, ⟨⟨trivial, fun _ => True.intro⟩, rfl⟩, rfl⟩)).1.2⟩

/-- The atlas with one patch that admits every section. -/
def openAtlas : HorizonAtlas Unit Unit Bool where
  covers _ _ := True
  admissible _ _ := True

/-- One `tokenUnit` store that gives a token away at every step and is never fed. -/
def leakWeb : FramedWeb Unit Nat Nat Nat Nat Bool Unit Unit Unit Unit Bool Nat where
  microStratum := 0
  macroStratum := 1
  sites := [()]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  microUnits := fun _ => tokenUnit
  projSite := fun _ s => s
  localAct := fun _ _ _ => true
  scaleSync := fun _ => rfl
  stratumSync := fun _ => rfl
  jointNext := fun s _ => s - 1
  allowed := fun s _ => 1 ≤ s
  macroChannels := idleChannels Nat Bool
  macroHorizon := id
  atlas := openAtlas
  siteStepConsistent := fun _ _ _ _ hAllow _ => subAddCancel hAllow
  siteRetentive := fun _ _ => tokenViaRetentive _
  frame := fun _ a _ => a

/-- P2 fails on `leakWeb`: P1 and P3 hold, the budget fails at `1`, and `MacroKernelExact` fails at
the trivial guard and `1`. -/
theorem leakWebRefutesWithoutBudget :
    ExactHorizon leakWeb ∧ LocalStepsGlue leakWeb ∧ ¬ PooledBudget leakWeb ∧
    ¬ MacroKernelExact leakWeb (fun _ => True) 1 :=
  have hOff : Offers leakWeb 1 true := ⟨Nat.le_refl 1, fun _ => True.intro⟩
  ⟨⟨fun _ _ hEq a h => Eq.subst (motive := fun t : Nat => Offers leakWeb t a) hEq h,
    fun _ _ hEq _ _ => congrArg (fun t : Nat => t - 1) hEq,
    fun _ _ hEq h => Eq.subst (motive := fun t : Nat => AboveFloor leakWeb t) hEq h⟩,
   ⟨fun _ _ _ _ _ => True.intro,
    fun _ σ hA _ => ⟨σ (), hA (), fun _ _ _ => rfl⟩,
    fun _ hs => ⟨fun _ => true, fun _ => ⟨hs, True.intro⟩, fun _ _ _ _ _ => rfl⟩⟩,
   fun h => Nat.not_succ_le_zero 0 (h 1 true hOff),
   fun hIff =>
     have hK := hIff.mpr ⟨Nat.le_refl 1, fun _ _ => trivial⟩
     match (hK 0 (Reach.ofStep (a := true) ⟨1, 0, rfl, ⟨hOff, rfl⟩, rfl⟩)).1.1 with
     | ⟨_, hq, hF⟩ => Nat.not_succ_le_zero 0 (Eq.subst (motive := fun n : Nat => 1 ≤ n) hq hF)⟩

/-- A unit on `S` with every step permitted and a ledger that is 1 everywhere. -/
def freeUnit (S : Type) (A : Type) : Zi S S A Unit Unit Nat where
  stratum := 0
  step := fun _ _ _ => True
  channels := idleChannels S A
  horizon := id
  scale := natOrderedScale
  storage := fun _ => 1
  supply := fun _ _ => 1
  draw := fun _ _ => 1
  floor := 1
  guard := fun _ => True
  guardFloor := fun _ _ => Nat.le_refl 1
  dissipativeUpper := fun _ _ _ _ => Nat.le_refl 2

/-- Three `freeUnit` sites whose joint move is a section of `HorizonAtlas.mobiusAtlas`, framed by
the move itself; every move is allowed and the joint state does not change. -/
def twistedRingWeb :
    FramedWeb TriPatch Bool Bool Bool Bool (TriClaim → Bool) Unit Unit TriPatch TriClaim Bool
      Nat where
  microStratum := 0
  macroStratum := 1
  sites := [.p0, .p1, .p2]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  microUnits := fun _ => freeUnit Bool (TriClaim → Bool)
  projSite := fun _ s => s
  localAct := fun _ _ a => a
  scaleSync := fun _ => rfl
  stratumSync := fun _ => rfl
  jointNext := fun s _ => s
  allowed := fun _ _ => True
  macroChannels := idleChannels Bool (TriClaim → Bool)
  macroHorizon := id
  atlas := mobiusAtlas
  siteStepConsistent := fun _ _ _ _ _ _ => trivial
  siteRetentive := fun _ _ _ _ _ _ => Nat.le_refl 2
  frame := fun _ a => a

/-- P3 fails on `twistedRingWeb` through its third field: P1 and P2 hold, the atlas is local, moves
glue, every patch has an allowed move it admits, every two patches have admitted moves that agree
where both cover, every state is above the floor and has no agreeing family of local moves, and
`MacroKernelExact` fails at the trivial guard and every state. -/
theorem twistedRingRefutesWithoutGlue :
    ExactHorizon twistedRingWeb ∧ PooledBudget twistedRingWeb ∧
    AtlasLocal twistedRingWeb.atlas ∧ MovesGlue twistedRingWeb ∧
    (∀ (s : Bool) (k : TriPatch), ∃ a, twistedRingWeb.allowed s a ∧
        twistedRingWeb.atlas.admissible k (twistedRingWeb.frame s a)) ∧
    (∀ (s : Bool) (k₁ k₂ : TriPatch), ∃ a₁ a₂,
        twistedRingWeb.atlas.admissible k₁ (twistedRingWeb.frame s a₁) ∧
        twistedRingWeb.atlas.admissible k₂ (twistedRingWeb.frame s a₂) ∧
        ∀ c, twistedRingWeb.atlas.covers k₁ c → twistedRingWeb.atlas.covers k₂ c →
          twistedRingWeb.frame s a₁ c = twistedRingWeb.frame s a₂ c) ∧
    (∀ s : Bool, AboveFloor twistedRingWeb s ∧ ¬ LocalMovesAgree twistedRingWeb s) ∧
    (∀ s : Bool, ¬ MacroKernelExact twistedRingWeb (fun _ => True) s) :=
  have hNo : ¬ GlobalSection mobiusAtlas := mobiusTricycleLocallyValidNoGlobal.2.2.1
  have hMerge : MovesGlue twistedRingWeb :=
    fun _ σ _ hAgree =>
      ⟨fun c => σ (mobiusHome c) c, trivial,
       fun k c hc => hAgree (mobiusHome c) k c (mobiusHomeCovers c) hc⟩
  ⟨⟨fun _ _ hEq a h =>
      Eq.subst (motive := fun t : Bool => Offers twistedRingWeb t a) hEq h,
    fun _ _ hEq _ _ => hEq,
    fun _ _ _ _ => Nat.le_refl 3⟩,
   fun _ _ _ => Nat.le_refl 3,
   mobiusAtlasLocal,
   hMerge,
   fun _ k => match mobiusLocalTriviality.1 k with
     | ⟨⟨sec, hSec⟩⟩ => ⟨sec, trivial, hSec⟩,
   fun _ k₁ k₂ => match mobiusPairwiseOverlapConsistent k₁ k₂ with
     | ⟨s₁, s₂, h⟩ => ⟨s₁.sec, s₂.sec, s₁.valid, s₂.valid, h⟩,
   fun _ => ⟨Nat.le_refl 3, fun h =>
     match offersOfLocalMoves twistedRingWeb mobiusAtlasLocal hMerge h with
     | ⟨a, hOff⟩ => hNo ⟨a, hOff.2⟩⟩,
   fun s hIff =>
     have hK := hIff.mpr ⟨Nat.le_refl 3, fun _ _ => trivial⟩
     match (hK s (Reach.refl _ s)).2 with
     | ⟨a, _, s₁, _, _, hStep, _⟩ => hNo ⟨twistedRingWeb.frame s₁ a, hStep.1.2⟩⟩

end Dao.Core.Structure.MacroUnit
