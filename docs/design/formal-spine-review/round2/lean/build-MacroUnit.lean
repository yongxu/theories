import Dao.Core.ScaleUnit
import Dao.Core.Kernel

/-!
# The macro unit of a coupled web, repaired (`Dao.Core.MacroUnit`)

Landing candidate (round two of the spine review). Not in the repository; checked as a scratch file
against the built `Dao.Core` together with `Kernel.lean`.

The carrier is the existing `ScaleUnit.CoupledZiWeb`, unchanged. What changes is the process read
off it. `CoupledZiWeb.toMacroZi` takes a step when the move is allowed and the atlas has *some* global
section, and keeps `GlobalSection` in its guard. Here a move `(s, a)` writes a section
`frame s a : Claim → AtlasVal`, and the step is taken when the move is allowed and *that* section is
admissible on every patch (`Offers`, `gluedProcess`). The guard is "pooled storage at or above the
pooled floor, and some step exists".

Sections
1. The glued process and its relation to `toMacroZi`.
2. P2: floor invariance from the pooled ledger.
3. P3: a step above the floor from gluing of local moves.
4. P1: the observed process is an exact labelled projection.
5. `webMacroKernel`; what holds without the dynamical half of P1 (`webFloorKernel`); and
   `webBasinDescends` for the existing `toMacroZi`.
6. A web on which the theorem applies (`exchangeWeb`): the pooled budget does work, the horizon
   merges joint states, the atlas removes an allowed move.
7. One web per premise on which that premise fails, the others hold, and the conclusion fails
   (`steeredWeb`, `brokenPillarOneWeb`, `leakWeb`, `twistedRingWeb`).
8. A web on which all three premises do work at once (`exchangeRingWeb`).
9. Facts about the existing `toMacroZi` (`gatedWeb`, `brokenPillarTwoWeb`).

Every theorem here has an empty `#print axioms` (listed at the end of the file).
-/

namespace Dao.Core.MacroUnit

open Dao.Core.Arithmetic
open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.Openness
open Dao.Core.ScaleUnit
open Dao.Core.Kernel

universe u v w x y z q

section Web

variable {Idx : Type u} {MicroS MicroOut : Type z} {JointS : Type v} {MacroOut : Type y}
  {Act : Type w} {Chan ChanVal : Type x} {Patch : Type u} {Claim : Type v} {AtlasVal : Type w}
  {V : Type q}
  (W : CoupledZiWeb Idx MicroS MicroOut JointS MacroOut Act Chan ChanVal Patch Claim AtlasVal V)
  (frame : JointS → Act → Claim → AtlasVal)

/-! ## 1. The glued process -/

/-- On a web `W` with a frame, the move `(s, a)` is offered: `W` allows it and every patch of
`W.atlas` admits the section `frame s a`. -/
def Offers (s : JointS) (a : Act) : Prop :=
  W.allowed s a ∧ ∀ k, W.atlas.admissible k (frame s a)

/-- The joint process of `W` under a frame: from `s`, label `a` leads to `W.jointNext s a` when the
move is offered. -/
def gluedProcess : Process JointS Act where
  step s a s' := Offers W frame s a ∧ s' = W.jointNext s a

/-- Pooled storage at `s` is at or above the pooled floor. -/
def AboveFloor (s : JointS) : Prop :=
  W.scale.le W.pooledFloor (W.pooledStorage s)

/-- For every web `W`, frame and `s a s'`: a step of `gluedProcess W frame` is a step of
`W.toMacroZi`. -/
theorem gluedStepIsMacroStep {s s' : JointS} {a : Act}
    (h : (gluedProcess W frame).step s a s') : W.toMacroZi.step s a s' :=
  ⟨h.1.1, ⟨frame s a, h.1.2⟩, h.2⟩

/-- For every web `W` and `s a s'`: `W.toMacroZi` steps from `s` by `a` to `s'` iff for some
section `g` the glued process with the constant frame `g` does. -/
theorem macroStepIffConstFrame (s s' : JointS) (a : Act) :
    W.toMacroZi.step s a s' ↔
      ∃ g : Claim → AtlasVal, (gluedProcess W (fun _ _ => g)).step s a s' :=
  ⟨fun ⟨hA, ⟨g, hg⟩, hEq⟩ => ⟨g, ⟨hA, hg⟩, hEq⟩,
   fun ⟨g, ⟨hA, hg⟩, hEq⟩ => ⟨hA, ⟨g, hg⟩, hEq⟩⟩

/-- For every web `W`, frame and state `s`: some step of `gluedProcess W frame` leaves `s` iff some
move is offered at `s`. -/
theorem liveIffOffers (s : JointS) :
    Live (gluedProcess W frame) s ↔ ∃ a, Offers W frame s a :=
  ⟨fun ⟨a, _, h⟩ => ⟨a, h.1⟩, fun ⟨a, h⟩ => ⟨a, W.jointNext s a, h, rfl⟩⟩

/-- The glued process as a `Zi` on the joint states: `toMacroZi` with `step` replaced by the glued
step and `guard` replaced by "above the floor and can step"; all other fields are those of
`toMacroZi`. -/
def gluedZi : Zi JointS MacroOut Act Chan ChanVal V where
  stratum := W.macroStratum
  step := (gluedProcess W frame).step
  channels := W.macroChannels
  horizon := W.macroHorizon
  scale := W.scale
  storage := W.pooledStorage
  supply := W.pooledSupply
  draw := W.pooledDraw
  floor := W.pooledFloor
  guard := fun s => AboveFloor W s ∧ Live (gluedProcess W frame) s
  guardFloor := fun _ h => h.1
  dissipativeUpper := fun s a s' h =>
    W.toMacroZi.dissipativeUpper s a s' (gluedStepIsMacroStep W frame h)

/-- For every web `W`, frame and `s`: `s` is in the `ViableBasin` of `gluedZi W frame` iff `s` is in
the viability kernel of "above the floor and can step" under `gluedProcess W frame`. -/
theorem gluedBasinIffLiveKernel (s : JointS) :
    (gluedZi W frame).ViableBasin s ↔
      ViabilityKernel (gluedProcess W frame)
        (fun x => AboveFloor W x ∧ Live (gluedProcess W frame) x) s :=
  (kernelIffGfp (P := gluedProcess W frame)).symm

/-! ## 2. P2: floor invariance from the pooled ledger -/

/-- For a `Zi` unit `U` whose scale is `sc`: each step keeps `storage' + draw ≤ storage + supply`
on `sc`. -/
theorem upperAtScale {S : Type z} {O : Type z} {A : Type w} {C CV : Type x} {V : Type q}
    (U : Zi S O A C CV V) (sc : OrderedScale V) (hSync : U.scale = sc)
    {m m' : S} {a : A} (hStep : U.step m a m') :
    sc.le (sc.add (U.storage m') (U.draw m a)) (sc.add (U.storage m) (U.supply m a)) :=
  Eq.subst
    (motive := fun t : OrderedScale V =>
      t.le (t.add (U.storage m') (U.draw m a)) (t.add (U.storage m) (U.supply m a)))
    hSync (U.dissipativeUpper m a m' hStep)

/-- For a retentive `Zi` unit `U` whose scale is `sc`: each step keeps
`storage + supply ≤ storage' + draw` on `sc`. -/
theorem lowerAtScale {S : Type z} {O : Type z} {A : Type w} {C CV : Type x} {V : Type q}
    (U : Zi S O A C CV V) (sc : OrderedScale V) (hSync : U.scale = sc) (hRet : ZiRetentive U)
    {m m' : S} {a : A} (hStep : U.step m a m') :
    sc.le (sc.add (U.storage m) (U.supply m a)) (sc.add (U.storage m') (U.draw m a)) :=
  Eq.subst
    (motive := fun t : OrderedScale V =>
      t.le (t.add (U.storage m) (U.supply m a)) (t.add (U.storage m') (U.draw m a)))
    hSync (hRet m a m' hStep)

/-- The site ledgers of `W` over the steps of `W.toMacroZi`, as a `Persistence.Network` on
`W.scale` (the upper law of each site). -/
def siteNetwork : Network V W.scale Idx JointS Act where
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
      (upperAtScale (W.microUnits i) W.scale (W.scaleSync i)
        (W.siteStepConsistent i hi s a hStep.1 hStep.2.1))

/-- The same site ledgers as a `Persistence.Network` on the reversed order (the retention law of
each site). -/
def siteNetworkDual : Network V (dualScale W.scale) Idx JointS Act where
  nodes := W.sites
  step := W.toMacroZi.step
  storage := fun i s => (W.microUnits i).storage (W.projSite i s)
  inRate := fun i s a => (W.microUnits i).supply (W.projSite i s) (W.localAct i s a)
  outRate := fun i s a => (W.microUnits i).draw (W.projSite i s) (W.localAct i s a)
  dissipative := fun i hi s a _ hStep =>
    Eq.subst
      (motive := fun t : JointS =>
        W.scale.le
          (W.scale.add ((W.microUnits i).storage (W.projSite i s))
            ((W.microUnits i).supply (W.projSite i s) (W.localAct i s a)))
          (W.scale.add ((W.microUnits i).storage (W.projSite i t))
            ((W.microUnits i).draw (W.projSite i s) (W.localAct i s a))))
      hStep.2.2.symm
      (lowerAtScale (W.microUnits i) W.scale (W.scaleSync i) (W.siteRetentive i hi)
        (W.siteStepConsistent i hi s a hStep.1 hStep.2.1))

/-- `toMacroZi.dissipativeUpper` is `Persistence.Network.pooledLe` on the site network. -/
example {s s' : JointS} {a : Act} (h : W.toMacroZi.step s a s') :
    W.scale.le (W.scale.add (W.pooledStorage s') (W.pooledDraw s a))
      (W.scale.add (W.pooledStorage s) (W.pooledSupply s a)) :=
  (siteNetwork W).pooledLe W.interchange h

/-- `ScaleUnit.coupledZiWebMacroRetentive` is `pooledLeDual` on the site network. -/
example : ZiRetentive W.toMacroZi :=
  fun _ _ _ h => pooledLeDual (siteNetworkDual W) W.interchange h

/-- P2 for a web `W` and a frame: at every offered move, pooled draw is at most pooled supply. -/
def PooledBudget : Prop :=
  ∀ s a, Offers W frame s a → W.scale.le (W.pooledDraw s a) (W.pooledSupply s a)

/-- For every web `W` and frame with `PooledBudget`: every step of `gluedProcess W frame` from a
state above the floor ends above the floor. -/
theorem gluedFloorInvariant (hP2 : PooledBudget W frame) :
    Invariant (gluedProcess W frame) (AboveFloor W) :=
  fun s a s' hStep hFloor =>
    floorInvariantByDual (M := W.scale) (gluedProcess W frame).step (fun x _ => x) W.pooledStorage
      (fun u x => W.pooledSupply x u) (fun u x => W.pooledDraw x u)
      (fun x u y h => coupledZiWebMacroRetentive W x u y (gluedStepIsMacroStep W frame h))
      W.cancellative (Allowed := Offers W frame) hP2 W.pooledFloor s hFloor s' ⟨a, hStep.1, hStep⟩

/-! ## 3. P3: a step above the floor, from gluing of local moves -/

/-- The moves of `W` glue over its atlas: at every state, any family of allowed moves, one per
patch, whose frames agree wherever two patches cover the same claim, has an allowed move whose frame
agrees with each member on the claims its patch covers. -/
def MovesGlue : Prop :=
  ∀ (s : JointS) (σ : Patch → Act), (∀ k, W.allowed s (σ k)) →
    (∀ k₁ k₂ c, W.atlas.covers k₁ c → W.atlas.covers k₂ c → frame s (σ k₁) c = frame s (σ k₂) c) →
    ∃ a, W.allowed s a ∧ ∀ k c, W.atlas.covers k c → frame s a c = frame s (σ k) c

/-- At `s` every patch has an allowed move whose frame it admits, and the frames of these moves
agree wherever two patches cover the same claim. -/
def LocalMovesAgree (s : JointS) : Prop :=
  ∃ σ : Patch → Act, (∀ k, W.allowed s (σ k) ∧ W.atlas.admissible k (frame s (σ k))) ∧
    ∀ k₁ k₂ c, W.atlas.covers k₁ c → W.atlas.covers k₂ c → frame s (σ k₁) c = frame s (σ k₂) c

/-- P3 for a web `W` and a frame: admissibility on a patch depends only on the claims it covers,
moves glue, and above the floor the patches have agreeing local moves. -/
structure LocalStepsGlue : Prop where
  atlasLocal : AtlasLocal W.atlas
  merge : MovesGlue W frame
  moves : ∀ s, AboveFloor W s → LocalMovesAgree W frame s

/-- For every web `W` and frame with a local atlas and gluing moves, and every state `s` with
agreeing local moves: some move is offered at `s`. -/
theorem offersOfLocalMoves (hLocal : AtlasLocal W.atlas) (hMerge : MovesGlue W frame) {s : JointS}
    (h : LocalMovesAgree W frame s) : ∃ a, Offers W frame s a :=
  match h with
  | ⟨σ, hσ, hAgree⟩ =>
    match hMerge s σ (fun k => (hσ k).1) hAgree with
    | ⟨a, hA, hRestr⟩ =>
      ⟨a, hA, fun k =>
        hLocal k (frame s (σ k)) (frame s a) (fun c hc => (hRestr k c hc).symm) (hσ k).2⟩

/-- For every web `W`, frame and state `s`: an offered move at `s` gives agreeing local moves at
`s`. -/
theorem localMovesOfOffers {s : JointS} {a : Act} (h : Offers W frame s a) :
    LocalMovesAgree W frame s :=
  ⟨fun _ => a, fun k => ⟨h.1, h.2 k⟩, fun _ _ _ _ _ => rfl⟩

/-- For every web `W` and frame with a local atlas and gluing moves, and every state `s`: `s` has
agreeing local moves iff some step of `gluedProcess W frame` leaves `s`. -/
theorem localMovesAgreeIffLive (hLocal : AtlasLocal W.atlas) (hMerge : MovesGlue W frame)
    (s : JointS) : LocalMovesAgree W frame s ↔ Live (gluedProcess W frame) s :=
  ⟨fun h => (liveIffOffers W frame s).mpr (offersOfLocalMoves W frame hLocal hMerge h),
   fun h =>
     match (liveIffOffers W frame s).mp h with
     | ⟨_, hOff⟩ => localMovesOfOffers W frame hOff⟩

/-- For every web `W` and frame with `LocalStepsGlue`: every state above the floor has a step of
`gluedProcess W frame`. -/
theorem gluedLiveAboveFloor (hP3 : LocalStepsGlue W frame) (s : JointS) (hs : AboveFloor W s) :
    Live (gluedProcess W frame) s :=
  (liveIffOffers W frame s).mpr
    (offersOfLocalMoves W frame hP3.atlasLocal hP3.merge (hP3.moves s hs))

/-! ## 4. P1: the observed process is an exact labelled projection -/

/-- The macro process of `W` under a frame: the glued process observed through `W.macroHorizon`. -/
def macroProcess : Process MacroOut Act :=
  observedProcess (gluedProcess W frame) W.macroHorizon

/-- The macro floor: the observations of states above the floor. -/
def macroFloor : MacroOut → Prop :=
  fiberDecode W.macroHorizon (AboveFloor W)

/-- P1 for a web `W` and a frame: on any two states with one observation, the offered moves are the
same, an offered move leads to one observation, and being above the floor is the same. -/
structure ExactHorizon : Prop where
  offer : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, Offers W frame x a → Offers W frame y a
  next : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, Offers W frame x a →
    W.macroHorizon (W.jointNext x a) = W.macroHorizon (W.jointNext y a)
  floor : ∀ x y, W.macroHorizon x = W.macroHorizon y → AboveFloor W x → AboveFloor W y

/-- For every web `W` and frame: the steps of `macroProcess W frame` from the observation of `s`
are exactly the observed steps of the glued process from `s`, for all `s` and labels, iff on any
two states with one observation every move offered at the first is offered at the second and leads
to one observation. -/
theorem gluedExactIff :
    (∀ s a z, (macroProcess W frame).step (W.macroHorizon s) a z ↔
        ∃ t, (gluedProcess W frame).step s a t ∧ W.macroHorizon t = z) ↔
    (∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, Offers W frame x a →
        Offers W frame y a ∧
          W.macroHorizon (W.jointNext x a) = W.macroHorizon (W.jointNext y a)) :=
  ⟨fun h x y hEq a hOff =>
     match ((exactObservedIff (gluedProcess W frame) W.macroHorizon).mp h x y hEq a
         (W.macroHorizon (W.jointNext x a))).mp ⟨W.jointNext x a, ⟨hOff, rfl⟩, rfl⟩ with
     | ⟨_, ⟨hOffY, hT⟩, hq⟩ => ⟨hOffY, ((congrArg W.macroHorizon hT).symm.trans hq).symm⟩,
   fun h =>
     have move : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a z,
         (∃ t, (gluedProcess W frame).step x a t ∧ W.macroHorizon t = z) →
         ∃ t, (gluedProcess W frame).step y a t ∧ W.macroHorizon t = z :=
       fun x y hEq a _ ⟨_, ⟨hOff, hT⟩, hz⟩ =>
         ⟨W.jointNext y a, ⟨(h x y hEq a hOff).1, rfl⟩,
          (h x y hEq a hOff).2.symm.trans ((congrArg W.macroHorizon hT).symm.trans hz)⟩
     (exactObservedIff (gluedProcess W frame) W.macroHorizon).mpr
       (fun x y hEq a z => ⟨move x y hEq a z, move y x hEq.symm a z⟩)⟩

/-! ## 5. The macro unit -/

/-- For a web `W` and frame with `ExactHorizon` (P1), `PooledBudget` (P2) and `LocalStepsGlue`
(P3), every guard `g` on observations and every joint state `s`: the observation of `s` is in the
macro kernel of "macro floor, `g`, and can step" iff `s` is in the joint kernel of "above the floor,
`g` of the observation, and can step", and that holds iff `s` is above the floor and in the joint
kernel of "`g` of the observation". -/
theorem webMacroKernel (hP1 : ExactHorizon W frame) (hP2 : PooledBudget W frame)
    (hP3 : LocalStepsGlue W frame) (g : MacroOut → Prop) (s : JointS) :
    (ViabilityKernel (macroProcess W frame)
        (fun z => (macroFloor W z ∧ g z) ∧ Live (macroProcess W frame) z) (W.macroHorizon s) ↔
      ViabilityKernel (gluedProcess W frame)
        (fun x => (AboveFloor W x ∧ g (W.macroHorizon x)) ∧ Live (gluedProcess W frame) x) s) ∧
    (ViabilityKernel (gluedProcess W frame)
        (fun x => (AboveFloor W x ∧ g (W.macroHorizon x)) ∧ Live (gluedProcess W frame) x) s ↔
      AboveFloor W s ∧
        ViabilityKernel (gluedProcess W frame) (fun x => g (W.macroHorizon x)) s) :=
  have hExact := (gluedExactIff W frame).mpr
    (fun x y hEq a hOff => ⟨hP1.offer x y hEq a hOff, hP1.next x y hEq a hOff⟩)
  have hRead : ∀ x, macroFloor W (W.macroHorizon x) ↔ AboveFloor W x :=
    (fiberDecodeExactIff W.macroHorizon (AboveFloor W)).mpr hP1.floor
  ⟨(liveKernelDescends hExact (fun z => macroFloor W z ∧ g z) s).symm.trans
     ⟨ViabilityKernel.mono (fun x hx => ⟨⟨(hRead x).mp hx.1.1, hx.1.2⟩, hx.2⟩),
      ViabilityKernel.mono (fun x hx => ⟨⟨(hRead x).mpr hx.1.1, hx.1.2⟩, hx.2⟩)⟩,
   liveFloorKernelIff (gluedFloorInvariant W frame hP2) (gluedLiveAboveFloor W frame hP3)
     (fun x => g (W.macroHorizon x)) s⟩

/-- The conclusion of `webMacroKernel` at a guard and a state, end to end: the macro kernel of
"macro floor, `g`, and can step" at the observation of `s` iff `s` is above the floor and in the
joint kernel of "`g` of the observation". -/
def MacroKernelExact (g : MacroOut → Prop) (s : JointS) : Prop :=
  ViabilityKernel (macroProcess W frame)
      (fun z => (macroFloor W z ∧ g z) ∧ Live (macroProcess W frame) z) (W.macroHorizon s) ↔
    AboveFloor W s ∧ ViabilityKernel (gluedProcess W frame) (fun x => g (W.macroHorizon x)) s

/-- For a web `W` and frame with P1, P2 and P3, every guard `g` on observations and every joint
state `s`: `MacroKernelExact W frame g s`. -/
theorem webMacroKernelExact (hP1 : ExactHorizon W frame) (hP2 : PooledBudget W frame)
    (hP3 : LocalStepsGlue W frame) (g : MacroOut → Prop) (s : JointS) :
    MacroKernelExact W frame g s :=
  (webMacroKernel W frame hP1 hP2 hP3 g s).1.trans (webMacroKernel W frame hP1 hP2 hP3 g s).2

/-- For a web `W` and frame with P2, P3 and a floor that is constant on the fibres of the horizon
(no condition on offered moves or on their observed effect): for every observation `z`, `z` is in
the macro kernel of "macro floor and can step" iff `z` is in the macro floor. -/
theorem macroFloorKernelIff
    (hFloor : ∀ x y, W.macroHorizon x = W.macroHorizon y → AboveFloor W x → AboveFloor W y)
    (hP2 : PooledBudget W frame) (hP3 : LocalStepsGlue W frame) (z : MacroOut) :
    ViabilityKernel (macroProcess W frame)
        (fun z => macroFloor W z ∧ Live (macroProcess W frame) z) z ↔ macroFloor W z :=
  ⟨fun h => (h z (Reach.refl _ z)).1,
   fun hz =>
     ViabilityCert.kernel (P := macroProcess W frame)
       (guard := fun z => macroFloor W z ∧ Live (macroProcess W frame) z) (K := macroFloor W)
       ⟨fun _ ⟨s, hq, hF⟩ =>
          ⟨⟨s, hq, hF⟩,
           match gluedLiveAboveFloor W frame hP3 s hF with
           | ⟨a, t, hStep⟩ => ⟨a, W.macroHorizon t, s, t, hq, hStep, rfl⟩⟩,
        fun _ a _ ⟨s₁, t₁, hq₁, hStep, hq'⟩ ⟨s, hq, hF⟩ =>
          ⟨t₁, hq',
           gluedFloorInvariant W frame hP2 s₁ a t₁ hStep (hFloor s s₁ (hq.trans hq₁.symm) hF)⟩⟩
       hz⟩

/-- For a web `W` and frame with P2, P3 and a floor that is constant on the fibres of the horizon:
for every joint state `s`, the observation of `s` is in the macro kernel of "macro floor and can
step" iff `s` is in the joint kernel of "above the floor and can step", and that holds iff `s` is
above the floor. -/
theorem webFloorKernel
    (hFloor : ∀ x y, W.macroHorizon x = W.macroHorizon y → AboveFloor W x → AboveFloor W y)
    (hP2 : PooledBudget W frame) (hP3 : LocalStepsGlue W frame) (s : JointS) :
    (ViabilityKernel (macroProcess W frame)
        (fun z => macroFloor W z ∧ Live (macroProcess W frame) z) (W.macroHorizon s) ↔
      ViabilityKernel (gluedProcess W frame)
        (fun x => AboveFloor W x ∧ Live (gluedProcess W frame) x) s) ∧
    (ViabilityKernel (gluedProcess W frame)
        (fun x => AboveFloor W x ∧ Live (gluedProcess W frame) x) s ↔ AboveFloor W s) :=
  have hJoint : ViabilityKernel (gluedProcess W frame)
      (fun x => AboveFloor W x ∧ Live (gluedProcess W frame) x) s ↔ AboveFloor W s :=
    ⟨fun h => (h s (Reach.refl _ s)).1,
     fun h0 =>
       ViabilityCert.kernel (P := gluedProcess W frame)
         (guard := fun x => AboveFloor W x ∧ Live (gluedProcess W frame) x) (K := AboveFloor W)
         ⟨fun x hx => ⟨hx, gluedLiveAboveFloor W frame hP3 x hx⟩,
          gluedFloorInvariant W frame hP2⟩ h0⟩
  ⟨(macroFloorKernelIff W frame hFloor hP2 hP3 (W.macroHorizon s)).trans
     (((fiberDecodeExactIff W.macroHorizon (AboveFloor W)).mpr hFloor s).trans hJoint.symm),
   hJoint⟩

/-- For a web `W`, a map `G`-reading of the guard of `W.toMacroZi` through the horizon, and
`jointNext` and `allowed` constant on the fibres of the horizon: for every `s`, `s` is in
`W.toMacroZi.ViableBasin` iff the observation of `s` is in the kernel of `G` under the observed
process of `W.toMacroZi`. -/
theorem webBasinDescends
    (hNext : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a,
      W.macroHorizon (W.jointNext x a) = W.macroHorizon (W.jointNext y a))
    (hAllow : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a, W.allowed x a → W.allowed y a)
    (G : MacroOut → Prop) (hG : ∀ x, W.toMacroZi.guard x ↔ G (W.macroHorizon x)) (s : JointS) :
    W.toMacroZi.ViableBasin s ↔
      ViabilityKernel (observedProcess W.toMacroZi.toProcess W.macroHorizon) G (W.macroHorizon s) :=
  have move : ∀ x y, W.macroHorizon x = W.macroHorizon y → ∀ a z,
      (∃ t, W.toMacroZi.toProcess.step x a t ∧ W.macroHorizon t = z) →
      ∃ t, W.toMacroZi.toProcess.step y a t ∧ W.macroHorizon t = z :=
    fun x y hEq a _ ⟨_, ⟨hA, hGlue, hT⟩, hz⟩ =>
      ⟨W.jointNext y a, ⟨hAllow x y hEq a hA, hGlue, rfl⟩,
       (hNext x y hEq a).symm.trans ((congrArg W.macroHorizon hT).symm.trans hz)⟩
  have hExact := (exactObservedIff W.toMacroZi.toProcess W.macroHorizon).mpr
    (fun x y hEq a z => ⟨move x y hEq a z, move y x hEq.symm a z⟩)
  (kernelIffGfp (P := W.toMacroZi.toProcess)).symm.trans
    (Iff.trans
      ⟨ViabilityKernel.mono (fun x hx => (hG x).mp hx),
       ViabilityKernel.mono (fun x hx => (hG x).mpr hx)⟩
      (kernelDescends hExact G s))

end Web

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

/-- A token store on `Nat` driven by actions of type `A` read as give (`true`) or take (`false`);
its own floor is 1. -/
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

/-- For every reading of actions, every step of `tokenUnitVia` keeps
`storage + supply ≤ storage' + draw`. -/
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

/-- Two `tokenUnit` stores, the horizon their total, the atlas the one link between them; both
sites have floor 1, so the pooled floor is 2. -/
def exchangeWeb :
    CoupledZiWeb Bool Nat Nat (Nat × Nat) Nat Bool Unit Unit Unit Bool Bool Nat where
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

/-- The frame of the exchange: each port end carries the local action of its site. -/
def exchangeFrame (s : Nat × Nat) (a : Bool) : Bool → Bool :=
  fun i => exchangeAct i s a

/-- For every `b : Bool`, `b = !!b`. -/
theorem boolNotNot : ∀ b : Bool, b = !(!b)
  | true => rfl
  | false => rfl

/-- For every joint state `s`, `exchangeNext` keeps the total `s.1 + s.2`. -/
theorem exchangeNextSum : ∀ s : Nat × Nat, (exchangeNext s).1 + (exchangeNext s).2 = s.1 + s.2
  | (0, 0) => rfl
  | (0, m + 1) => (Nat.add_comm 1 m).trans (Nat.zero_add (m + 1)).symm
  | (k + 1, m) => (Nat.succ_add k m).symm

/-- For every joint state `s` and action `a` of the exchange: the move is offered iff `a` is the
exchange and the total is at least 1. -/
theorem exchangeOffersIff (s : Nat × Nat) (a : Bool) :
    Offers exchangeWeb exchangeFrame s a ↔ a = true ∧ 1 ≤ s.1 + s.2 :=
  ⟨fun h =>
     match a, h with
     | true, h => ⟨rfl, h.1⟩
     | false, h => Bool.noConfusion (show true = false from h.2 ()),
   fun ⟨ha, hs⟩ =>
     match a, ha with
     | _, rfl => ⟨hs, fun _ => boolNotNot (leftGives s)⟩⟩

/-- For every joint state `s` of the exchange, at the exchange move pooled draw is at most pooled
supply. -/
theorem exchangeBalance :
    ∀ s : Nat × Nat, exchangeWeb.pooledDraw s true ≤ exchangeWeb.pooledSupply s true
  | (0, _) => Nat.le_refl 1
  | (_ + 1, _) => Nat.le_refl 1

/-- `exchangeWeb` with `exchangeFrame` satisfies P1. -/
theorem exchangeExactHorizon : ExactHorizon exchangeWeb exchangeFrame where
  offer := fun x y hEq a h =>
    match (exchangeOffersIff x a).mp h with
    | ⟨ha, hx⟩ =>
      (exchangeOffersIff y a).mpr ⟨ha, Eq.subst (motive := fun n : Nat => 1 ≤ n) hEq hx⟩
  next := fun x y hEq a h =>
    match a, (exchangeOffersIff x a).mp h with
    | _, ⟨rfl, _⟩ => (exchangeNextSum x).trans (hEq.trans (exchangeNextSum y).symm)
  floor := fun _ _ hEq hx => Eq.subst (motive := fun n : Nat => 2 ≤ n) hEq hx

/-- `exchangeWeb` with `exchangeFrame` satisfies P2. -/
theorem exchangePooledBudget : PooledBudget exchangeWeb exchangeFrame :=
  fun s a h =>
    match a, (exchangeOffersIff s a).mp h with
    | _, ⟨rfl, _⟩ => exchangeBalance s

/-- `exchangeWeb` with `exchangeFrame` satisfies P3. -/
theorem exchangeLocalStepsGlue : LocalStepsGlue exchangeWeb exchangeFrame where
  atlasLocal := fun _ _ _ hSame hAdm =>
    (hSame false trivial).symm.trans (hAdm.trans (congrArg Bool.not (hSame true trivial)))
  merge := fun _ σ hA _ => ⟨σ (), hA (), fun _ _ _ => rfl⟩
  moves := fun s hs =>
    have hOff : Offers exchangeWeb exchangeFrame s true :=
      (exchangeOffersIff s true).mpr ⟨rfl, Nat.le_trans (Nat.le_succ 1) hs⟩
    ⟨fun _ => true, fun k => ⟨hOff.1, hOff.2 k⟩, fun _ _ _ _ _ => rfl⟩

/-- On `exchangeWeb` with `exchangeFrame`, for every guard `g` on totals and every joint state `s`:
the total of `s` is in the macro kernel of "total at least 2, `g`, and can step" iff the total of
`s` is at least 2 and `s` is in the joint kernel of "`g` of the total". -/
theorem exchangeMacroKernel (g : Nat → Prop) (s : Nat × Nat) :
    MacroKernelExact exchangeWeb exchangeFrame g s :=
  webMacroKernelExact exchangeWeb exchangeFrame exchangeExactHorizon exchangePooledBudget
    exchangeLocalStepsGlue g s

/-- On `exchangeWeb`: the horizon merges two different joint states; the glued process moves
`(1,1)` to `(0,2)`, where the left store is under its own floor and the pool is not; at that move
the left store alone has draw above supply; the dump move at `(1,1)` is allowed, is not offered, is
a step of `toMacroZi` to a state under the pooled floor, so `(1,1)` is outside
`toMacroZi.ViableBasin`; and `(1,1)` is in the `ViableBasin` of the glued unit. -/
theorem exchangeWebNontrivial :
    (exchangeWeb.macroHorizon (2, 1) = exchangeWeb.macroHorizon (1, 2) ∧
      ((2, 1) : Nat × Nat) ≠ (1, 2)) ∧
    ((gluedProcess exchangeWeb exchangeFrame).step (1, 1) true (0, 2) ∧
      ¬ tokenUnit.guard (exchangeWeb.projSite false (0, 2)) ∧ AboveFloor exchangeWeb (0, 2)) ∧
    (¬ tokenUnit.draw 1 (exchangeWeb.localAct false (1, 1) true) ≤
        tokenUnit.supply 1 (exchangeWeb.localAct false (1, 1) true)) ∧
    (exchangeWeb.allowed (1, 1) false ∧ ¬ Offers exchangeWeb exchangeFrame (1, 1) false ∧
      exchangeWeb.toMacroZi.step (1, 1) false (0, 0) ∧ ¬ AboveFloor exchangeWeb (0, 0) ∧
      ¬ exchangeWeb.toMacroZi.ViableBasin (1, 1)) ∧
    (gluedZi exchangeWeb exchangeFrame).ViableBasin (1, 1) :=
  have hDump : exchangeWeb.toMacroZi.step (1, 1) false (0, 0) :=
    ⟨⟨Nat.le_refl 1, Nat.le_refl 1⟩, ⟨fun i => !i, fun _ => rfl⟩, rfl⟩
  have hLow : ¬ AboveFloor exchangeWeb (0, 0) := Nat.not_succ_le_zero 1
  ⟨⟨rfl, fun h => Nat.succ_ne_self 1 (congrArg Prod.fst h)⟩,
   ⟨⟨(exchangeOffersIff (1, 1) true).mpr ⟨rfl, Nat.le_succ 1⟩, rfl⟩,
    Nat.not_succ_le_zero 0, Nat.le_refl 2⟩,
   Nat.not_succ_le_zero 0,
   ⟨⟨Nat.le_refl 1, Nat.le_refl 1⟩,
    fun h => Bool.noConfusion ((exchangeOffersIff (1, 1) false).mp h).1,
    hDump, hLow,
    fun hV => hLow (ziViableBasinKeepsFloor exchangeWeb.toMacroZi hV (Reach.ofStep hDump))⟩,
   (gluedBasinIffLiveKernel exchangeWeb exchangeFrame (1, 1)).mpr
     (ViabilityKernel.mono (fun _ hx => ⟨hx.1.1, hx.2⟩)
       ((liveFloorKernelIff (gluedFloorInvariant exchangeWeb exchangeFrame exchangePooledBudget)
           (gluedLiveAboveFloor exchangeWeb exchangeFrame exchangeLocalStepsGlue)
           (fun _ => True) (1, 1)).mpr ⟨Nat.le_refl 2, fun _ _ => trivial⟩))⟩

/-! ## 7. One web per premise -/

/-- `stageOneWeb` with each state allowing exactly the action equal to its hidden second
coordinate. -/
def steeredWeb : CoupledZiWeb Bool Bool Bool (Bool × Bool) Bool Bool Nat Bool Unit Unit Bool Nat :=
  { stageOneWeb with
    allowed := fun s a => a = s.2
    siteStepConsistent := fun i hi s a _ hGlue =>
      stageOneWeb.siteStepConsistent i hi s a True.intro hGlue }

/-- The frame of `steeredWeb`: the action itself at the one claim. -/
def steeredFrame : Bool × Bool → Bool → Unit → Bool := fun _ a _ => a

/-- On `steeredWeb` with `steeredFrame`: P2 and P3 hold, `jointNext` and the floor respect the
fibres of the horizon, two states with one observation differ in whether action `true` is offered,
and `MacroKernelExact` fails at the guard "observation is `false`" and the state
`(false, false)`. -/
theorem steeredWebRefutesWithoutOffer :
    PooledBudget steeredWeb steeredFrame ∧ LocalStepsGlue steeredWeb steeredFrame ∧
    (∀ x y, steeredWeb.macroHorizon x = steeredWeb.macroHorizon y → ∀ a,
      steeredWeb.macroHorizon (steeredWeb.jointNext x a) =
        steeredWeb.macroHorizon (steeredWeb.jointNext y a)) ∧
    (∀ x y, steeredWeb.macroHorizon x = steeredWeb.macroHorizon y →
      AboveFloor steeredWeb x → AboveFloor steeredWeb y) ∧
    (steeredWeb.macroHorizon (false, true) = steeredWeb.macroHorizon (false, false) ∧
      Offers steeredWeb steeredFrame (false, true) true ∧
      ¬ Offers steeredWeb steeredFrame (false, false) true) ∧
    ¬ MacroKernelExact steeredWeb steeredFrame (fun z => z = false) (false, false) :=
  have hStay : ViabilityKernel (gluedProcess steeredWeb steeredFrame)
      (fun x => steeredWeb.macroHorizon x = false) (false, false) :=
    ViabilityCert.kernel (P := gluedProcess steeredWeb steeredFrame)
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

/-- The constant frame on `ScaleUnit.brokenPillarOneWeb`. -/
def tornFrame : Bool × Bool → Unit → Unit → Bool := fun _ _ _ => true

/-- On `ScaleUnit.brokenPillarOneWeb` with `tornFrame`: P2 and P3 hold, offered moves and the floor
respect the fibres of the horizon, two states with one observation are sent by the one move to
different observations, and `MacroKernelExact` fails at the guard "observation is `false`" and the
state `(false, false)`. -/
theorem tornWebRefutesWithoutNext :
    PooledBudget brokenPillarOneWeb tornFrame ∧ LocalStepsGlue brokenPillarOneWeb tornFrame ∧
    (∀ x y, brokenPillarOneWeb.macroHorizon x = brokenPillarOneWeb.macroHorizon y → ∀ a,
      Offers brokenPillarOneWeb tornFrame x a → Offers brokenPillarOneWeb tornFrame y a) ∧
    (∀ x y, brokenPillarOneWeb.macroHorizon x = brokenPillarOneWeb.macroHorizon y →
      AboveFloor brokenPillarOneWeb x → AboveFloor brokenPillarOneWeb y) ∧
    (brokenPillarOneWeb.macroHorizon (false, true) =
        brokenPillarOneWeb.macroHorizon (false, false) ∧
      brokenPillarOneWeb.macroHorizon (brokenPillarOneWeb.jointNext (false, true) ()) ≠
        brokenPillarOneWeb.macroHorizon (brokenPillarOneWeb.jointNext (false, false) ())) ∧
    ¬ MacroKernelExact brokenPillarOneWeb tornFrame (fun z => z = false) (false, false) :=
  have hStay : ViabilityKernel (gluedProcess brokenPillarOneWeb tornFrame)
      (fun x => brokenPillarOneWeb.macroHorizon x = false) (false, false) :=
    ViabilityCert.kernel (P := gluedProcess brokenPillarOneWeb tornFrame)
      (guard := fun x => brokenPillarOneWeb.macroHorizon x = false)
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
def leakWeb : CoupledZiWeb Unit Nat Nat Nat Nat Bool Unit Unit Unit Unit Bool Nat where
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

/-- The frame of `leakWeb`: the action itself at the one claim. -/
def leakFrame : Nat → Bool → Unit → Bool := fun _ a _ => a

/-- On `leakWeb` with `leakFrame`: P1 and P3 hold, P2 fails, and `MacroKernelExact` fails at the
trivial guard and the state `1`. -/
theorem leakWebRefutesWithoutBudget :
    ExactHorizon leakWeb leakFrame ∧ LocalStepsGlue leakWeb leakFrame ∧
    ¬ PooledBudget leakWeb leakFrame ∧
    ¬ MacroKernelExact leakWeb leakFrame (fun _ => True) 1 :=
  have hOff : Offers leakWeb leakFrame 1 true := ⟨Nat.le_refl 1, fun _ => True.intro⟩
  ⟨⟨fun _ _ hEq a h => Eq.subst (motive := fun t : Nat => Offers leakWeb leakFrame t a) hEq h,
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

/-- Three `freeUnit` sites whose joint action is a section of `ScaleUnit.mobiusAtlas`; every action
is allowed and the joint state does not change. -/
def twistedRingWeb :
    CoupledZiWeb TriPatch Bool Bool Bool Bool (TriClaim → Bool) Unit Unit TriPatch TriClaim Bool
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

/-- The frame of `twistedRingWeb`: the action is the section. -/
def twistedRingFrame : Bool → (TriClaim → Bool) → TriClaim → Bool := fun _ a => a

/-- On `twistedRingWeb` with `twistedRingFrame`: P1 and P2 hold, the atlas is local, moves glue,
every patch has an allowed move it admits, every two patches have admitted moves that agree where
both cover, every state is above the floor and has no agreeing family of local moves, and
`MacroKernelExact` fails at the trivial guard and every state. -/
theorem twistedRingRefutesWithoutGlue :
    ExactHorizon twistedRingWeb twistedRingFrame ∧ PooledBudget twistedRingWeb twistedRingFrame ∧
    AtlasLocal twistedRingWeb.atlas ∧ MovesGlue twistedRingWeb twistedRingFrame ∧
    (∀ (s : Bool) (k : TriPatch), ∃ a, twistedRingWeb.allowed s a ∧
        twistedRingWeb.atlas.admissible k (twistedRingFrame s a)) ∧
    (∀ (s : Bool) (k₁ k₂ : TriPatch), ∃ a₁ a₂,
        twistedRingWeb.atlas.admissible k₁ (twistedRingFrame s a₁) ∧
        twistedRingWeb.atlas.admissible k₂ (twistedRingFrame s a₂) ∧
        ∀ c, twistedRingWeb.atlas.covers k₁ c → twistedRingWeb.atlas.covers k₂ c →
          twistedRingFrame s a₁ c = twistedRingFrame s a₂ c) ∧
    (∀ s : Bool, AboveFloor twistedRingWeb s ∧
        ¬ LocalMovesAgree twistedRingWeb twistedRingFrame s) ∧
    (∀ s : Bool, ¬ MacroKernelExact twistedRingWeb twistedRingFrame (fun _ => True) s) :=
  have hNo : ¬ GlobalSection mobiusAtlas := mobiusTricycleLocallyValidNoGlobal.2.2.1
  have hMerge : MovesGlue twistedRingWeb twistedRingFrame :=
    fun _ σ _ hAgree =>
      ⟨fun c => σ (mobiusHome c) c, trivial,
       fun k c hc => hAgree (mobiusHome c) k c (mobiusHomeCovers c) hc⟩
  ⟨⟨fun _ _ hEq a h =>
      Eq.subst (motive := fun t : Bool => Offers twistedRingWeb twistedRingFrame t a) hEq h,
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
     match offersOfLocalMoves twistedRingWeb twistedRingFrame mobiusAtlasLocal hMerge h with
     | ⟨a, hOff⟩ => hNo ⟨a, hOff.2⟩⟩,
   fun s hIff =>
     have hK := hIff.mpr ⟨Nat.le_refl 3, fun _ _ => trivial⟩
     match (hK s (Reach.refl _ s)).2 with
     | ⟨a, _, s₁, _, _, hStep, _⟩ => hNo ⟨twistedRingFrame s₁ a, hStep.1.2⟩⟩

/-! ## 8. A web on which all three premises do work at once -/

/-- The three-patch ring without the twist: each patch asks its two claims to be equal. -/
def ringAtlas : HorizonAtlas TriPatch TriClaim Bool where
  covers := mobiusCovers
  admissible := fun k g =>
    match k with
    | .p0 => g .v0 = g .v1
    | .p1 => g .v1 = g .v2
    | .p2 => g .v2 = g .v0

/-- For every patch of `ringAtlas`, admissibility depends only on the claims the patch covers. -/
theorem ringAtlasLocal : AtlasLocal ringAtlas :=
  fun k _ _ hSame hAdm =>
    match k, hSame, hAdm with
    | .p0, hSame, hAdm => (hSame .v0 (.inl rfl)).symm.trans (hAdm.trans (hSame .v1 (.inr rfl)))
    | .p1, hSame, hAdm => (hSame .v1 (.inl rfl)).symm.trans (hAdm.trans (hSame .v2 (.inr rfl)))
    | .p2, hSame, hAdm => (hSame .v2 (.inl rfl)).symm.trans (hAdm.trans (hSame .v0 (.inr rfl)))

/-- The two token stores of `exchangeWeb` with the joint action a section over `ringAtlas`: every
action asks for the exchange, which the stores can make when one token exists; the atlas admits the
action when the section is constant. -/
def exchangeRingWeb :
    CoupledZiWeb Bool Nat Nat (Nat × Nat) Nat (TriClaim → Bool) Unit Unit TriPatch TriClaim Bool
      Nat where
  microStratum := 0
  macroStratum := 1
  sites := [false, true]
  scale := natOrderedScale
  interchange := natOrderedScaleInterchange
  cancellative := natOrderedScaleRightCancellative
  microUnits := fun _ => tokenUnitVia (fun g : TriClaim → Bool => g .v0)
  projSite := exchangeProj
  localAct := fun i s _ => fun _ => exchangeAct i s true
  scaleSync := fun _ => rfl
  stratumSync := fun _ => rfl
  jointNext := fun s _ => exchangeNext s
  allowed := fun s _ => 1 ≤ s.1 + s.2
  macroChannels := idleChannels (Nat × Nat) (TriClaim → Bool)
  macroHorizon := fun s => s.1 + s.2
  atlas := ringAtlas
  siteStepConsistent := fun i _ s _ hAllow _ => exchangeSiteStep i s true hAllow
  siteRetentive := fun _ _ => tokenViaRetentive _

/-- The frame of `exchangeRingWeb`: the action is the section. -/
def exchangeRingFrame : Nat × Nat → (TriClaim → Bool) → TriClaim → Bool := fun _ a => a

/-- One section per patch: each is `false` on the two claims its patch covers and `true` on the
third. -/
def ringLocalMove (k : TriPatch) (c : TriClaim) : Bool :=
  match k with
  | .p0 =>
    match c with
    | .v0 => false
    | .v1 => false
    | .v2 => true
  | .p1 =>
    match c with
    | .v0 => true
    | .v1 => false
    | .v2 => false
  | .p2 =>
    match c with
    | .v0 => false
    | .v1 => true
    | .v2 => false

/-- For every two patches and every claim both cover, their `ringLocalMove` sections agree there. -/
theorem ringLocalMoveAgree : ∀ (k₁ k₂ : TriPatch) (c : TriClaim),
    mobiusCovers k₁ c → mobiusCovers k₂ c → ringLocalMove k₁ c = ringLocalMove k₂ c
  | .p0, .p0, _, _, _ => rfl
  | .p1, .p1, _, _, _ => rfl
  | .p2, .p2, _, _, _ => rfl
  | .p0, .p1, .v1, _, _ => rfl
  | .p0, .p1, .v0, _, h => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .p0, .p1, .v2, h, _ => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .p1, .p0, .v1, _, _ => rfl
  | .p1, .p0, .v0, h, _ => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .p1, .p0, .v2, _, h => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .p1, .p2, .v2, _, _ => rfl
  | .p1, .p2, .v0, h, _ => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .p1, .p2, .v1, _, h => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .p2, .p1, .v2, _, _ => rfl
  | .p2, .p1, .v0, _, h => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .p2, .p1, .v1, h, _ => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .p2, .p0, .v0, _, _ => rfl
  | .p2, .p0, .v1, h, _ => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .p2, .p0, .v2, _, h => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .p0, .p2, .v0, _, _ => rfl
  | .p0, .p2, .v1, _, h => Or.elim h (fun e => nomatch e) (fun e => nomatch e)
  | .p0, .p2, .v2, h, _ => Or.elim h (fun e => nomatch e) (fun e => nomatch e)

/-- For every joint state `s` and action `a` of `exchangeRingWeb`, pooled draw is at most pooled
supply. -/
theorem exchangeRingBalance : ∀ (s : Nat × Nat) (a : TriClaim → Bool),
    exchangeRingWeb.pooledDraw s a ≤ exchangeRingWeb.pooledSupply s a
  | (0, _), _ => Nat.le_refl 1
  | (_ + 1, _), _ => Nat.le_refl 1

/-- On `exchangeRingWeb` with `exchangeRingFrame`: P1, P2 and P3 hold, with P3's local moves the
family `ringLocalMove`, no member of which is offered at any state; the horizon merges two
different joint states; at `(1,1)` the left store alone has draw above supply; and
`MacroKernelExact` holds at every guard and state. -/
theorem exchangeRingMacroKernel :
    ExactHorizon exchangeRingWeb exchangeRingFrame ∧
    PooledBudget exchangeRingWeb exchangeRingFrame ∧
    LocalStepsGlue exchangeRingWeb exchangeRingFrame ∧
    (∀ (s : Nat × Nat) (k : TriPatch),
      ¬ Offers exchangeRingWeb exchangeRingFrame s (ringLocalMove k)) ∧
    (exchangeRingWeb.macroHorizon (2, 1) = exchangeRingWeb.macroHorizon (1, 2) ∧
      ((2, 1) : Nat × Nat) ≠ (1, 2)) ∧
    (∀ a : TriClaim → Bool,
      ¬ (exchangeRingWeb.microUnits false).draw 1 (exchangeRingWeb.localAct false (1, 1) a) ≤
        (exchangeRingWeb.microUnits false).supply 1 (exchangeRingWeb.localAct false (1, 1) a)) ∧
    (∀ (g : Nat → Prop) (s : Nat × Nat),
      MacroKernelExact exchangeRingWeb exchangeRingFrame g s) :=
  have hP1 : ExactHorizon exchangeRingWeb exchangeRingFrame :=
    ⟨fun _ _ hEq _ h => ⟨Eq.subst (motive := fun n : Nat => 1 ≤ n) hEq h.1, h.2⟩,
     fun x y hEq _ _ => (exchangeNextSum x).trans (hEq.trans (exchangeNextSum y).symm),
     fun _ _ hEq hx => Eq.subst (motive := fun n : Nat => 2 ≤ n) hEq hx⟩
  have hP2 : PooledBudget exchangeRingWeb exchangeRingFrame :=
    fun s a _ => exchangeRingBalance s a
  have hP3 : LocalStepsGlue exchangeRingWeb exchangeRingFrame :=
    ⟨ringAtlasLocal,
     fun _ σ hA hAgree =>
       ⟨fun c => σ (mobiusHome c) c, hA .p0,
        fun k c hc => hAgree (mobiusHome c) k c (mobiusHomeCovers c) hc⟩,
     fun _ hs =>
       ⟨ringLocalMove,
        fun k => ⟨Nat.le_trans (Nat.le_succ 1) hs, match k with
          | .p0 => rfl
          | .p1 => rfl
          | .p2 => rfl⟩,
        ringLocalMoveAgree⟩⟩
  ⟨hP1, hP2, hP3,
   fun _ k hOff =>
     match k, hOff with
     | .p0, h => Bool.noConfusion (h.2 .p1)
     | .p1, h => Bool.noConfusion (h.2 .p0)
     | .p2, h => Bool.noConfusion (h.2 .p0),
   ⟨rfl, fun h => Nat.succ_ne_self 1 (congrArg Prod.fst h)⟩,
   fun _ => Nat.not_succ_le_zero 0,
   fun g s => webMacroKernelExact exchangeRingWeb exchangeRingFrame hP1 hP2 hP3 g s⟩

/-! ## 9. Facts about the existing `toMacroZi` -/

/-- `stageOneWeb` with every action allowed only where the hidden second coordinate is `true`. -/
def gatedWeb : CoupledZiWeb Bool Bool Bool (Bool × Bool) Bool Bool Nat Bool Unit Unit Bool Nat :=
  { stageOneWeb with
    allowed := fun s _ => s.2 = true
    siteStepConsistent := fun i hi s a _ hGlue =>
      stageOneWeb.siteStepConsistent i hi s a True.intro hGlue }

/-- On `gatedWeb`: `(false, true)` and `(false, false)` have one observation, action `false` is
enabled at the first and not at the second. -/
theorem gatedSeparate :
    gatedWeb.macroHorizon (false, true) = gatedWeb.macroHorizon (false, false) ∧
    Enabled gatedWeb.toMacroZi.toProcess (false, true) false ∧
    ¬ Enabled gatedWeb.toMacroZi.toProcess (false, false) false :=
  ⟨rfl, ⟨_, rfl, ⟨fun _ => true, fun _ => True.intro⟩, rfl⟩,
   fun ⟨_, hStep⟩ => Bool.noConfusion hStep.1⟩

/-- On `gatedWeb`: the conclusion of `ScaleUnit.ziComposeEmergesMacroZi` holds, `(false, true)`
and `(false, false)` are in `toMacroZi.ViableBasin`, and no step of `toMacroZi` leaves
`(false, false)`. -/
theorem gatedStillComposes :
    ZiMacroCoherent gatedWeb.toMacroZi gatedWeb.jointNext gatedWeb.toMacroZi.guard ∧
    gatedWeb.toMacroZi.ViableBasin (false, true) ∧
    gatedWeb.toMacroZi.ViableBasin (false, false) ∧
    (∀ a t, ¬ gatedWeb.toMacroZi.step (false, false) a t) :=
  have hAt : ∀ s₀ : Bool × Bool,
      ZiMacroCoherent gatedWeb.toMacroZi gatedWeb.jointNext gatedWeb.toMacroZi.guard ∧
      gatedWeb.toMacroZi.ViableBasin s₀ :=
    fun s₀ =>
      (ziComposeEmergesMacroZi gatedWeb
        (fun b => (b, false)) (fun _ => rfl)
        (fun _ _ hEq a => congrArg (fun b => cond a (!b) b) hEq)
        (fun _ hs _ _ => hs) (fun _ _ _ => Nat.le_refl 2)
        ⟨fun _ => true, fun _ => True.intro⟩ Nat.zero_lt_one
        (s₀ := s₀) (Nat.le_refl 2)).2.2
  ⟨(hAt (false, true)).1, (hAt (false, true)).2, (hAt (false, false)).2,
   fun _ _ hStep => Bool.noConfusion hStep.1⟩

/-- On `ScaleUnit.brokenPillarTwoWeb`: `(1, 3)` is in `toMacroZi.ViableBasin`, pooled draw exceeds
pooled supply there, `toMacroZi` steps from `(1, 3)` to `(0, 2)`, and no step leaves `(0, 2)`. -/
theorem brokenPillarTwoSafeDeadlock :
    brokenPillarTwoWeb.toMacroZi.ViableBasin (1, 3) ∧
    ¬ (brokenPillarTwoWeb.pooledDraw (1, 3) () ≤ brokenPillarTwoWeb.pooledSupply (1, 3) ()) ∧
    brokenPillarTwoWeb.toMacroZi.step (1, 3) () (0, 2) ∧
    (∀ a t, ¬ brokenPillarTwoWeb.toMacroZi.step (0, 2) a t) :=
  have hGlue : GlobalSection brokenPillarTwoWeb.atlas := pillarTwoDrainDefeatsMacroZi.2.1
  ⟨(gfpStepViabilityIffCert brokenPillarTwoWeb.toMacroZi.toProcess
      brokenPillarTwoWeb.toMacroZi.guard (1, 3)).mpr
      ⟨fun x => x = (1, 3) ∨ x = (0, 2), Or.inl rfl,
       fun x hx => by
         cases hx with
         | inl h => subst h; exact ⟨Nat.le.step (Nat.le.step (Nat.le_refl 2)), hGlue⟩
         | inr h => subst h; exact ⟨Nat.le_refl 2, hGlue⟩,
       fun x _ y hStep hx => by
         cases hx with
         | inl h => subst h; exact Or.inr hStep.2.2
         | inr h => subst h; exact absurd hStep.1.1 (Nat.not_succ_le_zero 0)⟩,
   Nat.not_succ_le_zero 1,
   ⟨⟨Nat.le_refl 1, Nat.le.step (Nat.le.step (Nat.le_refl 1))⟩, hGlue, rfl⟩,
   fun _ _ hStep => Nat.not_succ_le_zero 0 hStep.1.1⟩

end Dao.Core.MacroUnit

#print axioms Dao.Core.MacroUnit.gluedStepIsMacroStep
#print axioms Dao.Core.MacroUnit.macroStepIffConstFrame
#print axioms Dao.Core.MacroUnit.liveIffOffers
#print axioms Dao.Core.MacroUnit.gluedBasinIffLiveKernel
#print axioms Dao.Core.MacroUnit.upperAtScale
#print axioms Dao.Core.MacroUnit.lowerAtScale
#print axioms Dao.Core.MacroUnit.gluedFloorInvariant
#print axioms Dao.Core.MacroUnit.offersOfLocalMoves
#print axioms Dao.Core.MacroUnit.localMovesOfOffers
#print axioms Dao.Core.MacroUnit.localMovesAgreeIffLive
#print axioms Dao.Core.MacroUnit.gluedLiveAboveFloor
#print axioms Dao.Core.MacroUnit.gluedExactIff
#print axioms Dao.Core.MacroUnit.webMacroKernel
#print axioms Dao.Core.MacroUnit.webMacroKernelExact
#print axioms Dao.Core.MacroUnit.macroFloorKernelIff
#print axioms Dao.Core.MacroUnit.webFloorKernel
#print axioms Dao.Core.MacroUnit.webBasinDescends
#print axioms Dao.Core.MacroUnit.tokenUpper
#print axioms Dao.Core.MacroUnit.tokenLower
#print axioms Dao.Core.MacroUnit.tokenViaRetentive
#print axioms Dao.Core.MacroUnit.exchangeSiteStep
#print axioms Dao.Core.MacroUnit.boolNotNot
#print axioms Dao.Core.MacroUnit.exchangeNextSum
#print axioms Dao.Core.MacroUnit.exchangeOffersIff
#print axioms Dao.Core.MacroUnit.exchangeBalance
#print axioms Dao.Core.MacroUnit.exchangeExactHorizon
#print axioms Dao.Core.MacroUnit.exchangePooledBudget
#print axioms Dao.Core.MacroUnit.exchangeLocalStepsGlue
#print axioms Dao.Core.MacroUnit.exchangeMacroKernel
#print axioms Dao.Core.MacroUnit.exchangeWebNontrivial
#print axioms Dao.Core.MacroUnit.steeredWebRefutesWithoutOffer
#print axioms Dao.Core.MacroUnit.tornWebRefutesWithoutNext
#print axioms Dao.Core.MacroUnit.leakWebRefutesWithoutBudget
#print axioms Dao.Core.MacroUnit.twistedRingRefutesWithoutGlue
#print axioms Dao.Core.MacroUnit.ringLocalMoveAgree
#print axioms Dao.Core.MacroUnit.ringAtlasLocal
#print axioms Dao.Core.MacroUnit.exchangeRingBalance
#print axioms Dao.Core.MacroUnit.exchangeRingMacroKernel
#print axioms Dao.Core.MacroUnit.gatedSeparate
#print axioms Dao.Core.MacroUnit.gatedStillComposes
#print axioms Dao.Core.MacroUnit.brokenPillarTwoSafeDeadlock
