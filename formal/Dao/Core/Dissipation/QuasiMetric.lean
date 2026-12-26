import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.OrderedScale

set_option genInjectivity false

/-!
# Ordered-Scale Quasi-Metrics, DPI & Lax Simulations

**Main theorem.** `VSimulation.absorbingRadiusTransfer`: under a lax simulation whose error gain absorbs a radius, greatest-fixpoint viability transfers from the target process to the simulated process across states within that radius.

**Proved inside this model:** `QuasiDist`, `IsScaleDPI`, `ContractiveSublevel`, `ScaleTube`, `VSimulation`, and `VSimulation.absorbingRadiusTransfer`.

**External assumptions & scope:** Directed scale-valued inequalities without symmetry or real-valued topology.
-/

namespace Dao.Core.Dissipation.QuasiMetric

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.OrderedScale

universe u v w z q v₂ w₂ x

/-! ## 1. Quasi-Metrics, DPI, `ContractiveSublevel`, `ScaleTube` & `VSimulation` -/

/-- Directed quasi-pseudometric over an `OrderedScale V` (symmetry not assumed). -/
structure QuasiDist {V : Type u} (M : OrderedScale V) (S : Type v) where
  d : S → S → V
  refl : ∀ x, d x x = M.zero
  tri : ∀ x y z, M.le (d x z) (M.add (d x y) (d y z))

/-- Non-expansive Data Processing Inequality (`coeff ≤ 1`) over any `OrderedScale`. -/
def IsScaleDPI {V : Type u} {M : OrderedScale V} {S : Type v} {T : Type w}
    (dS : QuasiDist M S) (dT : QuasiDist M T) (f : S → T) : Prop :=
  ∀ x y, M.le (dT.d (f x) (f y)) (dS.d x y)

/-- Tail-recursive `n`-step self-map iteration (`Init`-only). -/
def iterMap {S : Type u} (g : S → S) : Nat → S → S
  | 0, x => x
  | n + 1, x => iterMap g n (g x)

theorem iterMapSuccApply {S : Type u} (g : S → S) :
    ∀ (n : Nat) (x : S), iterMap g (n + 1) x = g (iterMap g n x)
  | 0, _ => rfl
  | n + 1, x => iterMapSuccApply g n (g x)

theorem OrderedScale.iterMapMono {V : Type u} (M : OrderedScale V) {g : V → V}
    (hMono : ∀ {a b : V}, M.le a b → M.le (g a) (g b)) :
    ∀ (n : Nat) {x y : V}, M.le x y → M.le (iterMap g n x) (iterMap g n y)
  | 0, _, _, h => h
  | n + 1, _, _, h => OrderedScale.iterMapMono M hMono n (hMono h)

theorem OrderedScale.iterMapLeOfAbsorb {V : Type u} (M : OrderedScale V) {g : V → V} {Δ : V}
    (hAbsorb : ∀ {a : V}, M.le a Δ → M.le (g a) Δ) :
    ∀ (n : Nat) {r : V}, M.le r Δ → M.le (iterMap g n r) Δ
  | 0, _, hr => hr
  | n + 1, _, hr => OrderedScale.iterMapLeOfAbsorb M hAbsorb n (hAbsorb hr)

theorem dpiScaleId {V : Type u} {M : OrderedScale V} {S : Type v} (dS : QuasiDist M S) :
    IsScaleDPI dS dS id :=
  fun x y => M.leRefl (dS.d x y)

theorem dpiScaleComp {V : Type u} {M : OrderedScale V}
    {S : Type v} {T : Type w} {W : Type z}
    {dS : QuasiDist M S} {dT : QuasiDist M T} {dW : QuasiDist M W}
    {g : T → W} {f : S → T}
    (hg : IsScaleDPI dT dW g) (hf : IsScaleDPI dS dT f) :
    IsScaleDPI dS dW (g ∘ f) :=
  fun x y => M.leTrans (hg (f x) (f y)) (hf x y)

theorem dpiScaleIter {V : Type u} {M : OrderedScale V} {S : Type v}
    {dS : QuasiDist M S} {f : S → S} (hf : IsScaleDPI dS dS f) :
    ∀ (n : Nat) (x y : S), M.le (dS.d (iterMap f n x) (iterMap f n y)) (dS.d x y)
  | 0, x, y => M.leRefl (dS.d x y)
  | n + 1, x, y => M.leTrans (dpiScaleIter hf n (f x) (f y)) (hf x y)

/-- Relational contractive sublevel over a `Process S A` and `QuasiDist M S`. -/
structure ContractiveSublevel {V : Type u} (M : OrderedScale V) (S : Type v) (A : Type w) where
  proc : Process S A
  metric : QuasiDist M S
  ref : S → S
  viable : S → Prop
  gain : V → V
  ε : V
  radius : V
  gainMono : ∀ {r₁ r₂ : V}, M.le r₁ r₂ → M.le (gain r₁) (gain r₂)
  radiusClosed : M.le (M.add (gain radius) ε) radius
  stepContract : ∀ s a t, proc.step s a t →
    M.le (metric.d t (ref t)) (M.add (gain (metric.d s (ref s))) ε)
  coneSound : ∀ s, M.le (metric.d s (ref s)) radius → viable s

def ContractiveSublevel.coneSet {V : Type u} {M : OrderedScale V} {S : Type v} {A : Type w}
    (B : ContractiveSublevel M S A) (s : S) : Prop :=
  M.le (B.metric.d s (B.ref s)) B.radius

theorem ContractiveSublevel.closed {V : Type u} {M : OrderedScale V} {S : Type v} {A : Type w}
    (B : ContractiveSublevel M S A) :
    Closed (stepRel B.proc) B.coneSet :=
  fun s hs t ⟨a, hStep⟩ =>
    M.leTrans (B.stepContract s a t hStep)
      (M.leTrans (M.addLeAdd (B.gainMono hs) (M.leRefl B.ε)) B.radiusClosed)

theorem ContractiveSublevel.postFixed {V : Type u} {M : OrderedScale V} {S : Type v} {A : Type w}
    (B : ContractiveSublevel M S A) :
    PostFixed (guardBoxOp (stepRel B.proc) B.viable) B.coneSet :=
  (postFixedGuardBoxOpIff (stepRel B.proc) B.viable B.coneSet).mpr
    ⟨B.coneSound, B.closed⟩

theorem ContractiveSublevel.certifiesGfp {V : Type u} {M : OrderedScale V} {S : Type v} {A : Type w}
    (B : ContractiveSublevel M S A) {s : S} (hs : B.coneSet s) :
    Gfp (guardBoxOp (stepRel B.proc) B.viable) s :=
  gfpGreatest B.postFixed s hs

/-- Deterministic contractive tube around `ref : S → S`. -/
structure ScaleTube {V : Type u} (M : OrderedScale V) (S : Type v) where
  metric : QuasiDist M S
  step : S → S
  ref : S → S
  viable : S → Prop
  gain : V → V
  ε : V
  radius : V
  gainMono : ∀ {r₁ r₂ : V}, M.le r₁ r₂ → M.le (gain r₁) (gain r₂)
  radiusClosed : M.le (M.add (gain radius) ε) radius
  stepContract : ∀ s, M.le (metric.d (step s) (ref (step s))) (M.add (gain (metric.d s (ref s))) ε)
  tubeSound : ∀ s, M.le (metric.d s (ref s)) radius → viable s

def ScaleTube.tubeSet {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) (s : S) : Prop :=
  M.le (T.metric.d s (T.ref s)) T.radius

def ScaleTube.toContractiveSublevel {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) : ContractiveSublevel M S Unit where
  proc := detProcess T.step
  metric := T.metric
  ref := T.ref
  viable := T.viable
  gain := T.gain
  ε := T.ε
  radius := T.radius
  gainMono := T.gainMono
  radiusClosed := T.radiusClosed
  stepContract := fun s _ t hStep => by
    subst hStep
    exact T.stepContract s
  coneSound := T.tubeSound

theorem ScaleTube.closed {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) :
    Closed (stepRel (detProcess T.step)) T.tubeSet :=
  T.toContractiveSublevel.closed

theorem ScaleTube.certifiesGfp {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) {s : S} (hs : T.tubeSet s) :
    Gfp (guardBoxOp (stepRel (detProcess T.step)) T.viable) s :=
  T.toContractiveSublevel.certifiesGfp hs

theorem ScaleTube.certifiesKernel {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) {s : S} (hs : T.tubeSet s) :
    ViabilityKernel (detProcess T.step) T.viable s :=
  kernelIffGfp.mpr (T.certifiesGfp hs)

theorem ScaleTube.iterStaysInTube {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) :
    ∀ (n : Nat) {s : S}, T.tubeSet s → T.tubeSet (iterMap T.step n s)
  | 0, _, hs => hs
  | n + 1, s, hs =>
    T.iterStaysInTube n (T.closed s hs (T.step s) ⟨(), rfl⟩)

theorem ScaleTube.iterViable {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) (n : Nat) {s : S} (hs : T.tubeSet s) :
    T.viable (iterMap T.step n s) :=
  T.tubeSound _ (T.iterStaysInTube n hs)

/-- `V`-enriched lax simulation from concrete process `P` to abstract process `R`. -/
structure VSimulation {V : Type u} (M : OrderedScale V)
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    (P : Process S A) (R : Process Q B) where
  near : S → Q → V → Prop
  gain : V → V
  nearMono : ∀ {s q r₁ r₂}, M.le r₁ r₂ → near s q r₁ → near s q r₂
  gainMono : ∀ {r₁ r₂}, M.le r₁ r₂ → M.le (gain r₁) (gain r₂)
  stepSim : ∀ {s a s' q r}, P.step s a s' → near s q r →
    ∃ b q', R.step q b q' ∧ near s' q' (gain r)

theorem VSimulation.traceSim {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : VSimulation M P R) :
    ∀ {s s' : S} {as : List A} {q : Q} {r : V},
      Trace P s as s' → sim.near s q r →
      ∃ (bs : List B) (q' : Q), bs.length = as.length ∧ Trace R q bs q' ∧
        sim.near s' q' (iterMap sim.gain as.length r)
  | _, _, [], q, _, .nil _, hNear => ⟨[], q, rfl, .nil q, hNear⟩
  | _, _, _ :: _, _, _, .cons hStep rest, hNear =>
    match sim.stepSim hStep hNear with
    | ⟨b, _, hStepR, hNear₁⟩ =>
      match sim.traceSim rest hNear₁ with
      | ⟨bs, q', hLen, hTrR, hNear'⟩ =>
        ⟨b :: bs, q', congrArg Nat.succ hLen, .cons hStepR hTrR, hNear'⟩

theorem VSimulation.absorbStep {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : VSimulation M P R) {radius : V}
    (hAbsorb : ∀ {r : V}, M.le r radius → M.le (sim.gain r) radius)
    {s a s' q} (hStep : P.step s a s') (hNear : sim.near s q radius) :
    ∃ b q', R.step q b q' ∧ sim.near s' q' radius :=
  match sim.stepSim hStep hNear with
  | ⟨b, q', hStepR, hNear'⟩ =>
    ⟨b, q', hStepR, sim.nearMono (hAbsorb (M.leRefl radius)) hNear'⟩

theorem VSimulation.absorbingClosed {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : VSimulation M P R) {radius : V}
    (hAbsorb : ∀ {r : V}, M.le r radius → M.le (sim.gain r) radius)
    {K : Q → Prop} (hClosedR : Closed (stepRel R) K) :
    Closed (stepRel P) (fun s => ∃ q, K q ∧ sim.near s q radius) :=
  fun _ ⟨q, hKq, hNear⟩ _ ⟨_, hStepP⟩ =>
    match sim.absorbStep hAbsorb hStepP hNear with
    | ⟨b, q', hStepR, hNear'⟩ => ⟨q', hClosedR q hKq q' ⟨b, hStepR⟩, hNear'⟩

/-- **Absorbing Radius Viability Transfer (P3 construction, `0` axioms):**
lifts eternal `Gfp` viability from abstract `R` to concrete `P` across an absorbing radius. -/
@[pillar P3 construction]
theorem VSimulation.absorbingRadiusTransfer {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : VSimulation M P R) {radius : V}
    (hAbsorb : ∀ {r : V}, M.le r radius → M.le (sim.gain r) radius)
    {guardS : S → Prop} {guardQ : Q → Prop}
    (hGuardTransfer : ∀ s q, guardQ q → sim.near s q radius → guardS s)
    {s : S} {q : Q} {r₀ : V}
    (hq : Gfp (guardBoxOp (stepRel R) guardQ) q)
    (hNear : sim.near s q r₀) (hr₀ : M.le r₀ radius) :
    Gfp (guardBoxOp (stepRel P) guardS) s ∧
    (∀ s', (∃ as, Trace P s as s') → guardS s') :=
  have hPostR : PostFixed (guardBoxOp (stepRel R) guardQ)
      (Gfp (guardBoxOp (stepRel R) guardQ)) :=
    gfpPostfixed (guardBoxOpMono (stepRel R) guardQ)
  have hLiftClosed : Closed (stepRel P)
      (fun u => ∃ q', Gfp (guardBoxOp (stepRel R) guardQ) q' ∧ sim.near u q' radius) :=
    sim.absorbingClosed hAbsorb (fun u hu => (hPostR u hu).2)
  have hPostP : PostFixed (guardBoxOp (stepRel P) guardS)
      (fun u => ∃ q', Gfp (guardBoxOp (stepRel R) guardQ) q' ∧ sim.near u q' radius) :=
    (postFixedGuardBoxOpIff (stepRel P) guardS _).mpr
      ⟨fun u ⟨q', hq', hN⟩ => hGuardTransfer u q' (hPostR q' hq').1 hN, hLiftClosed⟩
  have hGfp : Gfp (guardBoxOp (stepRel P) guardS) s :=
    gfpGreatest hPostP s ⟨q, hq, sim.nearMono hr₀ hNear⟩
  ⟨hGfp, (gfpStepViability P guardS s).mp hGfp⟩

def VSimulation.refl {V : Type u} (M : OrderedScale V)
    {S : Type v} {A : Type w} (P : Process S A) : VSimulation M P P where
  near s q _ := s = q
  gain := id
  nearMono _ h := h
  gainMono h := h
  stepSim hStep hEq := ⟨_, _, hEq ▸ hStep, rfl⟩

def VSimulation.compOfDom {V : Type u} {M : OrderedScale V}
    {S₁ : Type v} {A₁ : Type w} {S₂ : Type z} {A₂ : Type q} {S₃ : Type v₂} {A₃ : Type w₂}
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂} {P₃ : Process S₃ A₃}
    (sim₁ : VSimulation M P₁ P₂) (sim₂ : VSimulation M P₂ P₃)
    (g : V → V) (hgMono : ∀ {r₁ r₂}, M.le r₁ r₂ → M.le (g r₁) (g r₂))
    (hDom₁ : ∀ r, M.le (sim₁.gain r) (g r))
    (hDom₂ : ∀ r, M.le (sim₂.gain r) (g r)) :
    VSimulation M P₁ P₃ where
  near s₁ s₃ r := ∃ s₂, sim₁.near s₁ s₂ r ∧ sim₂.near s₂ s₃ r
  gain := g
  nearMono hLe hNear :=
    match hNear with
    | ⟨s₂, h1, h2⟩ => ⟨s₂, sim₁.nearMono hLe h1, sim₂.nearMono hLe h2⟩
  gainMono hLe := hgMono hLe
  stepSim hStep hNear :=
    match hNear with
    | ⟨_, h1, h2⟩ =>
      match sim₁.stepSim hStep h1 with
      | ⟨_, s₂', hStep₂, h1'⟩ =>
        match sim₂.stepSim hStep₂ h2 with
        | ⟨b₃, s₃', hStep₃, h2'⟩ =>
          ⟨b₃, s₃', hStep₃, ⟨s₂', sim₁.nearMono (hDom₁ _) h1', sim₂.nearMono (hDom₂ _) h2'⟩⟩

def VSimulation.compSameGain {V : Type u} {M : OrderedScale V}
    {S₁ : Type v} {A₁ : Type w} {S₂ : Type z} {A₂ : Type q} {S₃ : Type v₂} {A₃ : Type w₂}
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂} {P₃ : Process S₃ A₃}
    (sim₁ : VSimulation M P₁ P₂) (sim₂ : VSimulation M P₂ P₃)
    (hEq : ∀ r, sim₁.gain r = sim₂.gain r) :
    VSimulation M P₁ P₃ :=
  VSimulation.compOfDom sim₁ sim₂ sim₂.gain
    (fun h => sim₂.gainMono h)
    (fun r => M.leOfEq (hEq r))
    (fun r => M.leRefl (sim₂.gain r))

def VSimulation.compAdd {V : Type u} {M : OrderedScale V}
    {S₁ : Type v} {A₁ : Type w} {S₂ : Type z} {A₂ : Type q} {S₃ : Type v₂} {A₃ : Type w₂}
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂} {P₃ : Process S₃ A₃}
    (sim₁ : VSimulation M P₁ P₂) (sim₂ : VSimulation M P₂ P₃)
    (hNonneg₁ : ∀ r, M.le M.zero (sim₁.gain r))
    (hNonneg₂ : ∀ r, M.le M.zero (sim₂.gain r)) :
    VSimulation M P₁ P₃ :=
  VSimulation.compOfDom sim₁ sim₂ (fun r => M.add (sim₁.gain r) (sim₂.gain r))
    (fun h => M.addLeAdd (sim₁.gainMono h) (sim₂.gainMono h))
    (fun r => M.leTrans (M.leOfEq (M.addZero (sim₁.gain r)).symm)
      (M.addLeAdd (M.leRefl _) (hNonneg₂ r)))
    (fun r => M.leTrans (M.leOfEq (M.zeroAdd (sim₂.gain r)).symm)
      (M.addLeAdd (hNonneg₁ r) (M.leRefl _)))

end Dao.Core.Dissipation.QuasiMetric
