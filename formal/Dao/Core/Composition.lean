import Dao.Core.Meta
import Dao.Core.Arithmetic
import Dao.Core.Unfolding
import Dao.Core.Observation
import Dao.Core.Persistence

/-!
# Composition, Enriched Simulation, Anti-Ranking, Phase Packing & Linear Gluing (`Dao.Core.Composition`, P3 合与阻)

Distilled from:
- `Becoming.Kernel.Enriched` (`4a69483bf8`)
- `Becoming.Kernel.FiniteCounting` (`fd3b1e5c66`)
- `Becoming.PinwheelTwoThree` (`44324d61e0`)
- `Becoming.LinearGluing` (`6009464fcd`)

Formalizes `OrderedScale`-enriched quasi-metrics and data-processing inequalities (`QuasiDist`,
`IsScaleDPI`, `ScaleTube`), relational lax simulation and absorbing-radius viability transfer
(`VSimulation`, `VSimulation.absorbingRadiusTransfer`), the 4-line universal anti-ranking mother
theorem (`totalRefutesCrossedRelations`, `totalSafeIffNested`, `monotoneScalarCollapse`),
bounded-rank stabilization (`BoundedRankChain.stabilizes`), finite pigeonhole and cycle closure
(`stockUnheld`, `natPigeonholeBounded`, `hasPredecessorsIffReachedFromCycle`), coprime `(2, 3)`
phase collision (`coprimePhaseHit`, `noTwoThreeCollision`, `noDisjointPeriodicTwoThree`),
separable linear gluing (`CommMonoid`, `AdditiveHom`, `LinearSystem`), and the concurrent-vs-serial
reserve drain dichotomy (`ReservePool`, `concurrentDrainBreachesFloor`,
`serialSchedulePreservesFloor`) with strictly `#[]` axioms (`Init`-only).
-/

namespace Dao.Core.Composition

open Dao.Core.Arithmetic
open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence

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

/-! ## 2. 4-Line Universal Anti-Ranking Mother Theorem -/

/-- Preorder on a carrier `S`. -/
structure Preorder (S : Type u) where
  le : S → S → Prop
  refl : ∀ s, le s s
  trans : ∀ {a b c}, le a b → le b c → le a c

/-- Total preorder on a carrier `S`. -/
structure TotalPreorder (S : Type u) where
  le : S → S → Prop
  refl : ∀ s, le s s
  trans : ∀ {a b c}, le a b → le b c → le a c
  total : ∀ s t, le s t ∨ le t s

/-- `le` is safe for `live` when moving up in `le` preserves liveness in every context. -/
def SafeOrder {C : Type u} {S : Type v} (live : C → S → Prop) (le : S → S → Prop) : Prop :=
  ∀ x y, le x y → ∀ ctx, live ctx x → live ctx y

/-- All contextual liveness profiles are linearly nested under `ContextDominates`. -/
def NestedProfiles {C : Type u} {S : Type v} (live : C → S → Prop) : Prop :=
  ∀ s t, ContextDominates live s t ∨ ContextDominates live t s

/-- **4-Line Universal Anti-Ranking Mother Theorem (P3 obstruction, `0` axioms):**
whenever two contexts `c, d` cross on states `a, b`, NO total relation `le` preserves liveness
uniformly across contexts. -/
@[pillar P3 obstruction]
theorem totalRefutesCrossedRelations {C : Type u} {S : Type v}
    (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : ∀ x y, le x y ∨ le y x)
    {c d : C} {a b : S}
    (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    ¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y) :=
  fun hSafe => match hTotal a b with
    | .inl hAB => hCnB (hSafe a b hAB c hCA)
    | .inr hBA => hDnA (hSafe b a hBA d hDB)

theorem totalSafeIffNested {C : Type u} {S : Type v} (live : C → S → Prop) :
    (∃ P : TotalPreorder S, SafeOrder live P.le) ↔ NestedProfiles live :=
  ⟨fun ⟨P, hSafe⟩ s t => match P.total s t with
     | .inl hST => .inl (fun c hc => hSafe s t hST c hc)
     | .inr hTS => .inr (fun c hc => hSafe t s hTS c hc),
   fun hNest =>
     ⟨{ le := ContextDominates live
        refl := fun _ _ h => h
        trans := fun h1 h2 c hc => h2 c (h1 c hc)
        total := hNest },
      fun _ _ hDom ctx hs => hDom ctx hs⟩⟩

def UpwardClosed {V : Type u} (P : TotalPreorder V) (Cert : V → V → Prop) : Prop :=
  ∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Cert x1 y1 → Cert x2 y2

/-- Monotone scalar collapse (`0` axioms): derived directly from `totalRefutesCrossedRelations`. -/
theorem monotoneScalarCollapse {α : Type u} {V : Type v}
    (P : TotalPreorder V) (Viab : α → α → Prop)
    {a b : α} (hComp : Viab a b) (hCloneA : ¬ Viab a a) (hCloneB : ¬ Viab b b)
    (J : α → V) (Cert : V → V → Prop) (hUp : UpwardClosed P Cert) :
    ¬ ((∀ x y, Viab x y → Cert (J x) (J y)) ∧ (∀ x y, Cert (J x) (J y) → Viab x y)) :=
  fun ⟨hCompC, hSoundC⟩ =>
    totalRefutesCrossedRelations
      (C := α ⊕ α) (S := α)
      (fun ctx x => Sum.elim (fun y => Viab x y) (fun y => Viab y x) ctx)
      (fun x y => P.le (J x) (J y))
      (fun x y => P.total (J x) (J y))
      (c := Sum.inl b) (d := Sum.inr a) (a := a) (b := b)
      hComp hCloneB hComp hCloneA
      (fun x y hxy ctx => match ctx with
        | .inl z => fun hxz =>
            hSoundC y z (hUp (J x) (J y) (J z) (J z) hxy (P.refl (J z)) (hCompC x z hxz))
        | .inr z => fun hzx =>
            hSoundC z y (hUp (J z) (J z) (J x) (J y) (P.refl (J z)) hxy (hCompC z x hzx)))

theorem monotoneAggregatorCloneDominates {α : Type u} {V : Type v} {W : Type w}
    (P : TotalPreorder V) (Q : Preorder W) (G : V → V → W)
    (hMono : ∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Q.le (G x1 y1) (G x2 y2))
    (J : α → V) (a b : α) :
    Q.le (G (J a) (J b)) (G (J a) (J a)) ∨ Q.le (G (J a) (J b)) (G (J b) (J b)) :=
  match P.total (J a) (J b) with
  | .inl hAB => .inr (hMono (J a) (J b) (J b) (J b) hAB (P.refl (J b)))
  | .inr hBA => .inl (hMono (J a) (J a) (J b) (J a) (P.refl (J a)) hBA)

/-! ## 3. Universal Bounded-Rank Stabilization (`BoundedRankChain.stabilizes`) -/

/-- A weakly ascending `Nat`-valued chain bounded above by `N`. -/
structure BoundedRankChain (N : Nat) where
  rank : Nat → Nat
  mono : ∀ k, rank k ≤ rank (k + 1)
  bound : ∀ k, rank k ≤ N

theorem witnessedRankSteadyOrGrown {G : Nat → Nat → Prop} {Steady : Nat → Prop} {N : Nat}
    (hBound : ∀ j m, G j m → m ≤ N)
    (hStep : ∀ j m, G j m → Steady j ∨ G (j + 1) (m + 1))
    {c : Nat} (hStart : G 0 c) :
    ∀ j : Nat, (∃ k, k + c ≤ N ∧ Steady k) ∨ G j (c + j)
  | 0 => .inr hStart
  | j + 1 =>
    match witnessedRankSteadyOrGrown hBound hStep hStart j with
    | .inl hFound => .inl hFound
    | .inr hG =>
      match hStep j (c + j) hG with
      | .inl hSteady =>
        .inl ⟨j, Nat.le_trans (Nat.le_of_eq (Nat.add_comm j c)) (hBound j (c + j) hG), hSteady⟩
      | .inr hNext => .inr hNext

theorem witnessedRankStabilizes {G : Nat → Nat → Prop} {Steady : Nat → Prop} {N : Nat}
    (hBound : ∀ j m, G j m → m ≤ N)
    (hStep : ∀ j m, G j m → Steady j ∨ G (j + 1) (m + 1))
    {c : Nat} (hStart : G 0 c) :
    ∃ k, k + c ≤ N ∧ Steady k :=
  match witnessedRankSteadyOrGrown hBound hStep hStart (N + 1) with
  | .inl hFound => hFound
  | .inr hG =>
    absurd (Nat.le_trans (Nat.le_add_left (N + 1) c) (hBound (N + 1) (c + (N + 1)) hG))
      (Nat.not_succ_le_self N)

theorem monotoneChainStabilizesWithin (f : Nat → Nat) (N : Nat)
    (hMono : ∀ k, f k ≤ f (k + 1)) (hBound : ∀ k, f k ≤ N) :
    ∀ (s j : Nat), N - f j ≤ s → ∃ k, k ≤ j + s ∧ f k = f (k + 1) :=
  fun _ j hs =>
    match witnessedRankStabilizes (G := fun i m => m ≤ f (j + i))
        (Steady := fun i => f (j + i) = f (j + i + 1)) (N := N)
        (fun i _ hLe => Nat.le_trans hLe (hBound (j + i)))
        (fun i _ hLe => match Nat.eq_or_lt_of_le (hMono (j + i)) with
          | .inl hEq => .inl hEq
          | .inr hLt => .inr (Nat.lt_of_le_of_lt hLe hLt))
        (Nat.le_refl (f j)) with
    | ⟨d, hdLe, hdEq⟩ =>
      have hSlack : d ≤ N - f j :=
        leSubOfAddLe (Nat.le_trans (Nat.le_of_eq (Nat.add_comm (f j) d)) hdLe)
      ⟨j + d, Nat.add_le_add_left (Nat.le_trans hSlack hs) j, hdEq⟩

theorem BoundedRankChain.stabilizesWithinSlack {N : Nat} (C : BoundedRankChain N) :
    ∃ k, k ≤ N - C.rank 0 ∧ C.rank k = C.rank (k + 1) :=
  match monotoneChainStabilizesWithin C.rank N C.mono C.bound (N - C.rank 0) 0 (Nat.le_refl _) with
  | ⟨k, hkLe, hkEq⟩ => ⟨k, Nat.zero_add (N - C.rank 0) ▸ hkLe, hkEq⟩

theorem BoundedRankChain.stabilizes {N : Nat} (C : BoundedRankChain N) :
    ∃ k, k ≤ N ∧ C.rank k = C.rank (k + 1) :=
  match C.stabilizesWithinSlack with
  | ⟨k, hkLe, hkEq⟩ => ⟨k, Nat.le_trans hkLe (Nat.sub_le N (C.rank 0)), hkEq⟩

theorem BoundedRankChain.stabilizesPred {N : Nat} (C : BoundedRankChain N)
    (hPos : 1 ≤ C.rank 0) :
    ∃ k, k ≤ N - 1 ∧ C.rank k = C.rank (k + 1) :=
  match C.stabilizesWithinSlack with
  | ⟨k, hkLe, hkEq⟩ => ⟨k, Nat.le_trans hkLe (subAntitone N hPos), hkEq⟩

theorem BoundedRankChain.strictAscentLowerBound {N : Nat} (C : BoundedRankChain N) :
    ∀ L : Nat, (∀ k, k < L → C.rank k < C.rank (k + 1)) → C.rank 0 + L ≤ C.rank L
  | 0, _ => Nat.le_refl (C.rank 0)
  | L + 1, hStrict =>
    have ih := C.strictAscentLowerBound L
      (fun k hk => hStrict k (Nat.lt_trans hk (Nat.lt_succ_self L)))
    Nat.le_trans (Nat.succ_le_succ ih) (hStrict L (Nat.lt_succ_self L))

theorem BoundedRankChain.strictAscentLengthLe {N : Nat} (C : BoundedRankChain N)
    {L : Nat} (hStrict : ∀ k, k < L → C.rank k < C.rank (k + 1)) :
    L ≤ N :=
  Nat.le_trans (Nat.le_add_left L (C.rank 0))
    (Nat.le_trans (C.strictAscentLowerBound L hStrict) (C.bound L))

theorem antitoneLeZero (f : Nat → Nat) (hAnti : ∀ k, f (k + 1) ≤ f k) :
    ∀ k : Nat, f k ≤ f 0
  | 0 => Nat.le_refl (f 0)
  | k + 1 => Nat.le_trans (hAnti k) (antitoneLeZero f hAnti k)

theorem antitoneChainStabilizes (f : Nat → Nat) (hAnti : ∀ k, f (k + 1) ≤ f k) :
    ∃ k, k ≤ f 0 ∧ f (k + 1) = f k :=
  let C : BoundedRankChain (f 0) :=
    { rank := fun k => f 0 - f k
      mono := fun k => subAntitone (f 0) (hAnti k)
      bound := fun k => Nat.sub_le (f 0) (f k) }
  match C.stabilizes with
  | ⟨k, hkLe, hkEq⟩ =>
    have hLeK : f k ≤ f 0 := antitoneLeZero f hAnti k
    have hLeNext : f (k + 1) ≤ f 0 := antitoneLeZero f hAnti (k + 1)
    have hSum : f (k + 1) + (f 0 - f k) = f k + (f 0 - f k) :=
      calc f (k + 1) + (f 0 - f k)
          = f (k + 1) + (f 0 - f (k + 1)) := congrArg (f (k + 1) + ·) hkEq
        _ = f 0 := addSubOfLe hLeNext
        _ = f k + (f 0 - f k) := (addSubOfLe hLeK).symm
    ⟨k, hkLe, addRightCancel (f 0 - f k) hSum⟩

/-! ## 4. Finite Pigeonhole, Cycles & Coprime `(2, 3)` Phase Collision -/

/-- Pairwise non-alike `Nat`-indexed readings cannot all match elements of a finite list `stock`. -/
theorem stockUnheld {B : Type u} {same : B → B → Prop}
    (hSymm : ∀ b b', same b b' → same b' b)
    (hTrans : ∀ b b' b'', same b b' → same b' b'' → same b b'') :
    ∀ (stock : List B) (d : Nat → B),
      (∀ m n, m < n → ¬ same (d m) (d n)) →
      ¬ ∀ n, ∃ b, b ∈ stock ∧ same b (d n)
  | [], _, _, hCov => match hCov 0 with | ⟨_, hb, _⟩ => nomatch hb
  | a :: rest, d, hDiff, hCov =>
    have notBoth : ¬ ((∃ k, same a (d (k + k))) ∧ (∃ m, same a (d (m + m + 1)))) :=
      fun ⟨⟨k, hk⟩, ⟨m, hm⟩⟩ =>
        have hAlike : same (d (k + k)) (d (m + m + 1)) :=
          hTrans _ _ _ (hSymm _ _ hk) hm
        match Nat.lt_or_gt_of_ne (twoNeOdd k m) with
        | .inl hlt => hDiff _ _ hlt hAlike
        | .inr hgt => hDiff _ _ hgt (hSymm _ _ hAlike)
    have evens : ¬ (∃ k, same a (d (k + k))) → False := fun hNone =>
      stockUnheld hSymm hTrans rest (fun n => d (n + n))
        (fun _ _ hlt => hDiff _ _ (Nat.add_lt_add hlt hlt))
        (fun n => match hCov (n + n) with
          | ⟨b, hb, hSame⟩ => match memConsCases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hSame⟩)
            | .inr hMem => ⟨b, hMem, hSame⟩)
    have odds : ¬ (∃ m, same a (d (m + m + 1))) → False := fun hNone =>
      stockUnheld hSymm hTrans rest (fun n => d (n + n + 1))
        (fun _ _ hlt => hDiff _ _ (Nat.succ_lt_succ (Nat.add_lt_add hlt hlt)))
        (fun n => match hCov (n + n + 1) with
          | ⟨b, hb, hSame⟩ => match memConsCases hb with
            | .inl hEq => False.elim (hNone ⟨n, hEq ▸ hSame⟩)
            | .inr hMem => ⟨b, hMem, hSame⟩)
    evens (fun e => odds (fun o => notBoth ⟨e, o⟩))

theorem indexedStockUnheld {A : Type u} {B : Type v} {same : B → B → Prop}
    (hSymm : ∀ b b', same b b' → same b' b)
    (hTrans : ∀ b b' b'', same b b' → same b' b'' → same b b'')
    (L : Nat) (r : Nat → A → B) (d : Nat → A → B)
    (hDiff : ∀ m n, m < n → ¬ ∀ x, same (d m x) (d n x)) :
    ¬ ∀ n, ∃ i, i < L ∧ ∀ x, same (r i x) (d n x) :=
  fun hCov =>
    stockUnheld (B := A → B) (same := fun g h => ∀ x, same (g x) (h x))
      (fun _ _ h x => hSymm _ _ (h x))
      (fun _ _ _ h1 h2 x => hTrans _ _ _ (h1 x) (h2 x))
      ((upto L).map r) d hDiff
      (fun n => match hCov n with
        | ⟨i, hi, hr⟩ => ⟨r i, memMapOf (memUpto hi), hr⟩)

theorem noInjectiveIntoShorterList {α : Type u} {β : Type v}
    {xs : List α} {ys : List β} (hDist : Distinct xs) (f : α → β)
    (hCover : ∀ x, x ∈ xs → f x ∈ ys)
    (hInj : ∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y)
    (hShort : ys.length < xs.length) : False :=
  Nat.not_le_of_gt hShort
    (lengthLeOfMatched (S := fun x b => f x = b) hDist
      (fun x hx => ⟨f x, hCover x hx, rfl⟩)
      (fun x y _ hx hy hfx hfy => hInj x y hx hy (hfx.trans hfy.symm)))

theorem cardLowerBoundOfPairwiseSep {α : Type u} {β : Type v} {R : α → α → Prop}
    (hRefl : ∀ x, R x x) (hSymm : ∀ {x y}, R x y → R y x)
    {xs : List α} {ys : List β} (hSep : DistinctUnder R xs) (q : α → β)
    (hCover : ∀ x, x ∈ xs → q x ∈ ys)
    (hSound : ∀ x y, x ∈ xs → y ∈ xs → q x = q y → R x y) :
    xs.length ≤ ys.length :=
  lengthLeOfMatched (S := fun x b => q x = b)
    (distinctOfDistinctUnder hRefl hSep)
    (fun x hx => ⟨q x, hCover x hx, rfl⟩)
    (fun x y _ hx hy hqx hqy =>
      eqOfRelOfDistinctUnder hSymm hSep x y hx hy (hSound x y hx hy (hqx.trans hqy.symm)))

/-- Constructive `0`-axiom bounded `Nat` pigeonhole (`J : {0..M} → {0..M-1}` collides). -/
theorem natPigeonholeBounded (M : Nat) (J : Nat → Nat)
    (hBound : ∀ i, i ≤ M → J i < M) :
    ∃ i j, i < j ∧ j ≤ M ∧ J i = J j :=
  have hLen : (upto M).length = M := uptoLength M
  match revisitsWithin (upto M) J
      (fun n hn => memUpto (hBound n (hLen ▸ hn))) with
  | ⟨i, j, hlt, hle, hEq⟩ => ⟨i, j, hlt, hLen ▸ hle, hEq⟩

/-- Positive-length reachability along an unlabeled relation `R`. -/
inductive EdgeReach {α : Type u} (R : α → α → Prop) : α → α → Prop
  | one {a b : α} : R a b → EdgeReach R a b
  | more {a b c : α} : R a b → EdgeReach R b c → EdgeReach R a c

theorem EdgeReach.trans {α : Type u} {R : α → α → Prop} {a b c : α}
    (p : EdgeReach R a b) (q : EdgeReach R b c) : EdgeReach R a c :=
  match p with
  | .one r => .more r q
  | .more r rest => .more r (rest.trans q)

theorem EdgeReach.headStep {α : Type u} {R : α → α → Prop} {a b : α} :
    EdgeReach R a b → ∃ y, R a y
  | .one r => ⟨b, r⟩
  | .more r _ => ⟨_, r⟩

theorem EdgeReach.lastStep {α : Type u} {R : α → α → Prop} {a b : α} :
    EdgeReach R a b → R a b ∨ ∃ y, EdgeReach R a y ∧ R y b
  | .one r => .inl r
  | .more r rest => match rest.lastStep with
    | .inl r' => .inr ⟨_, .one r, r'⟩
    | .inr ⟨y, p, r'⟩ => .inr ⟨y, .more r p, r'⟩

/-- `Observation.WriteReach G` coincides with `Composition.EdgeReach G.edge` (`0` axioms). -/
theorem writeReachIffEdgeReach {V : Type u} (G : WriteGraph V) (a b : V) :
    WriteReach G a b ↔ EdgeReach G.edge a b := by
  constructor
  · intro h
    induction h with
    | one hEdge => exact EdgeReach.one hEdge
    | more hEdge _ ih => exact EdgeReach.more hEdge ih
  · intro h
    induction h with
    | one hEdge => exact WriteReach.one hEdge
    | more hEdge _ ih => exact WriteReach.more hEdge ih

/-- `Persistence.relClosure R` coincides with reflexive closure of `Composition.EdgeReach R`
(`0` axioms). -/
theorem relClosureIffEqOrEdgeReach {α : Type u} (R : α → α → Prop) (x y : α) :
    relClosure R x y ↔ x = y ∨ EdgeReach R x y := by
  constructor
  · intro hClos
    exact hClos (fun z => x = z ∨ EdgeReach R x z)
      (fun _ h _ huv => match h with
        | .inl hEq => Or.inr (EdgeReach.one (hEq ▸ huv))
        | .inr hReach => Or.inr (EdgeReach.trans hReach (EdgeReach.one huv)))
      (Or.inl rfl)
  · intro h
    cases h with
    | inl hEq => exact hEq ▸ relClosureRefl R x
    | inr hReach =>
      induction hReach with
      | one huv => exact relClosureStep huv
      | more huv _ ih => exact relClosureTrans (relClosureStep huv) ih

def StepIn {α : Type u} (xs : List α) (R : α → α → Prop) (a b : α) : Prop :=
  a ∈ xs ∧ b ∈ xs ∧ R a b

def PathIn {α : Type u} (xs : List α) (R : α → α → Prop) : α → α → Prop :=
  EdgeReach (StepIn xs R)

def HasPredecessors {α : Type u} (xs : List α) (R : α → α → Prop) : Prop :=
  ∀ x, x ∈ xs → ∃ y, y ∈ xs ∧ R y x

theorem existsPredChain {α : Type u} {xs : List α} {R : α → α → Prop}
    (hPred : HasPredecessors xs R) (x : α) (hx : x ∈ xs) :
    ∀ N : Nat, ∃ g : Nat → α, g 0 = x ∧ (∀ n, n ≤ N → g n ∈ xs) ∧
      (∀ n, n < N → StepIn xs R (g (n + 1)) (g n))
  | 0 => ⟨fun _ => x, rfl, fun _ _ => hx, fun _ hlt => absurd hlt (Nat.not_lt_zero _)⟩
  | N + 1 =>
    match existsPredChain hPred x hx N with
    | ⟨g, hg0, hgMem, hgStep⟩ =>
      match hPred (g N) (hgMem N (Nat.le_refl N)) with
      | ⟨y, hyMem, hyR⟩ =>
        ⟨fun k => if k = N + 1 then y else g k,
         (iteNeg' (fun h => Nat.noConfusion h)).trans hg0,
         fun n hn => match Nat.eq_or_lt_of_le hn with
           | .inl hEq =>
             Eq.subst (motive := fun z => z ∈ xs) (itePos' hEq).symm hyMem
           | .inr hLt =>
             Eq.subst (motive := fun z => z ∈ xs) (iteNeg' (Nat.ne_of_lt hLt)).symm
               (hgMem n (Nat.le_of_lt_succ hLt)),
         fun n hn => match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with
           | .inl hEq =>
             have h1 : (if n + 1 = N + 1 then y else g (n + 1)) = y :=
               itePos' (congrArg Nat.succ hEq)
             have h0 : (if n = N + 1 then y else g n) = g N :=
               (iteNeg' (Nat.ne_of_lt hn)).trans (congrArg g hEq)
             Eq.subst (motive := fun z => StepIn xs R z (if n = N + 1 then y else g n)) h1.symm
               (Eq.subst (motive := fun z => StepIn xs R y z) h0.symm
                 ⟨hyMem, hgMem N (Nat.le_refl N), hyR⟩)
           | .inr hLt =>
             have h1 : (if n + 1 = N + 1 then y else g (n + 1)) = g (n + 1) :=
               iteNeg' (Nat.ne_of_lt (Nat.succ_lt_succ hLt))
             have h0 : (if n = N + 1 then y else g n) = g n :=
               iteNeg' (Nat.ne_of_lt hn)
             Eq.subst (motive := fun z => StepIn xs R z (if n = N + 1 then y else g n)) h1.symm
               (Eq.subst (motive := fun z => StepIn xs R (g (n + 1)) z) h0.symm
                 (hgStep n hLt))⟩

theorem reachOfBackChain {α : Type u} {xs : List α} {R : α → α → Prop}
    {g : Nat → α} {N : Nat}
    (hgStep : ∀ n, n < N → StepIn xs R (g (n + 1)) (g n)) :
    ∀ d k, k + (d + 1) ≤ N → PathIn xs R (g (k + (d + 1))) (g k)
  | 0, k, hle => .one (hgStep k hle)
  | d + 1, k, hle =>
    have hlt : k + (d + 1) < N :=
      Nat.lt_of_lt_of_le
        ((Nat.add_assoc k (d + 1) 1) ▸ Nat.lt_succ_self (k + (d + 1)))
        ((Nat.add_assoc k (d + 1) 1) ▸ hle)
    have hTail : PathIn xs R (g (k + (d + 1))) (g k) :=
      reachOfBackChain hgStep d k (Nat.le_of_lt hlt)
    have hStep : StepIn xs R (g (k + (d + 1 + 1))) (g (k + (d + 1))) :=
      (Nat.add_assoc k (d + 1) 1) ▸ hgStep (k + (d + 1)) hlt
    EdgeReach.more hStep hTail

theorem hasPredecessorsIffReachedFromCycle {α : Type u} {xs : List α} {R : α → α → Prop} :
    HasPredecessors xs R ↔ ∀ x, x ∈ xs → ∃ c, PathIn xs R c c ∧ PathIn xs R c x := by
  constructor
  · intro hPred x hx
    obtain ⟨g, hg0, hgMem, hgStep⟩ := existsPredChain hPred x hx xs.length
    obtain ⟨i, j, hlt, hle, hEq⟩ := revisitsWithin xs g hgMem
    obtain ⟨d, hj⟩ := gapOfLt hlt
    have hLoop : PathIn xs R (g i) (g i) :=
      Eq.subst (motive := fun z => PathIn xs R z (g i))
        (hEq.trans (congrArg g hj)).symm
        (reachOfBackChain hgStep d i (hj ▸ hle))
    cases i with
    | zero => exact ⟨g 0, hLoop, hg0 ▸ hLoop⟩
    | succ i' =>
      have hiLe : 0 + (i' + 1) ≤ xs.length :=
        (Nat.zero_add (i' + 1)).symm ▸ Nat.le_trans (Nat.le_of_lt hlt) hle
      have hReach : PathIn xs R (g (i' + 1)) x :=
        hg0 ▸ (Nat.zero_add (i' + 1)) ▸ reachOfBackChain hgStep i' 0 hiLe
      exact ⟨g (i' + 1), hLoop, hReach⟩
  · intro hReached x hx
    obtain ⟨c, _, path⟩ := hReached x hx
    match path.lastStep with
    | .inl edge => exact ⟨c, edge.1, edge.2.2⟩
    | .inr ⟨y, _, edge⟩ => exact ⟨y, edge.1, edge.2.2⟩

theorem existsCycleIffNonempty {α : Type u} {xs : List α} {R : α → α → Prop}
    (predecessors : HasPredecessors xs R) :
    (∃ c, PathIn xs R c c) ↔ xs ≠ [] := by
  constructor
  · intro ⟨_, loop⟩ empty
    obtain ⟨_, edge⟩ := loop.headStep
    exact notMemNil (empty ▸ edge.1)
  · intro nonempty
    cases xs with
    | nil => exact absurd rfl nonempty
    | cons head _ =>
      obtain ⟨c, loop, _⟩ := hasPredecessorsIffReachedFromCycle.mp predecessors head (.head _)
      exact ⟨c, loop⟩

theorem cycleHasDistinctPredecessor {α : Type u} {xs : List α} {R : α → α → Prop}
    {x : α} (noSelf : ¬ R x x) (loop : PathIn xs R x x) :
    ∃ y, y ∈ xs ∧ y ≠ x ∧ R y x ∧ PathIn xs R x y := by
  match loop.lastStep with
  | .inl edge => exact absurd edge.2.2 noSelf
  | .inr ⟨y, path, edge⟩ =>
    exact ⟨y, edge.1, fun same => noSelf (same ▸ edge.2.2), edge.2.2, path⟩

theorem singletonHasPredecessorsIff {α : Type u} {R : α → α → Prop} (x : α) :
    HasPredecessors [x] R ↔ R x x :=
  ⟨fun predecessors => match predecessors x (.head _) with
    | ⟨_, listed, edge⟩ => memSingletonIff.mp listed ▸ edge,
   fun self _ listed => ⟨x, .head _, (memSingletonIff.mp listed).symm ▸ self⟩⟩

private theorem mulLtMulOfPosRight {a b c : Nat} (hlt : a < b) (hc : 0 < c) : a * c < b * c := by
  obtain ⟨d, hd⟩ := gapOfLt hlt
  have hPos : 0 < (d + 1) * c := by
    have h1 : 0 < d * c + c := Nat.lt_of_lt_of_le hc (Nat.le_add_left c (d * c))
    exact (Nat.succ_mul d c).symm ▸ h1
  have hEq : b * c = a * c + (d + 1) * c := by
    rw [hd, addMulSplit]
  exact hEq ▸ Nat.lt_add_of_pos_right hPos

def shiftRemoving (r v : Nat) : Nat :=
  match Nat.decLt v r with
  | .isTrue _ => v
  | .isFalse _ => v - 1

theorem shiftRemovingOfLt {r v : Nat} (hlt : v < r) : shiftRemoving r v = v := by
  unfold shiftRemoving
  cases h : Nat.decLt v r with
  | isTrue _ => rfl
  | isFalse hge => exact absurd hlt hge

theorem shiftRemovingOfGe {r v : Nat} (hge : r ≤ v) : shiftRemoving r v = v - 1 := by
  unfold shiftRemoving
  cases h : Nat.decLt v r with
  | isTrue hlt => exact absurd (Nat.lt_of_lt_of_le hlt hge) (Nat.lt_irrefl v)
  | isFalse _ => rfl

theorem surjectiveOfInjOnLt (q : Nat) (f : Nat → Nat)
    (hBound : ∀ k, k < q → f k < q)
    (hInj : ∀ a b, a < q → b < q → f a = f b → a = b)
    (r : Nat) (hr : r < q) :
    ∃ k, k < q ∧ f k = r := by
  cases q with
  | zero => exact absurd hr (Nat.not_lt_zero r)
  | succ m =>
    have hDec : ∀ t, f t ≠ r ∨ f t = r := fun t =>
      match decEq (f t) r with
      | .isTrue hEq => .inr hEq
      | .isFalse hNe => .inl hNe
    match firstOfDecided hDec m with
    | .inr ⟨k, hkLe, hkEq, _⟩ => exact ⟨k, Nat.lt_succ_of_le hkLe, hkEq⟩
    | .inl hMiss =>
      let h : Nat → Nat := fun k => shiftRemoving r (f k)
      have hLess : ∀ i, i ≤ m → h i < m := by
        intro i hi
        have hiLt : i < m + 1 := Nat.lt_succ_of_le hi
        have hfi : f i < m + 1 := hBound i hiLt
        have hne : f i ≠ r := hMiss i hi
        match Nat.lt_or_ge (f i) r with
        | .inl hlt =>
          have heq : h i = f i := shiftRemovingOfLt hlt
          exact Eq.subst (motive := fun z => z < m) heq.symm
            (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hr))
        | .inr hge =>
          have heq : h i = f i - 1 := shiftRemovingOfGe hge
          have hgt : r < f i := match Nat.eq_or_lt_of_le hge with
            | .inl hEq => absurd hEq.symm hne
            | .inr hgt => hgt
          have hpos : 1 ≤ f i := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r) hgt)
          have hltM : f i - 1 < m :=
            Nat.lt_of_succ_lt_succ (Eq.subst (motive := fun z => z < m + 1)
              (subAddCancel hpos).symm hfi)
          exact Eq.subst (motive := fun z => z < m) heq.symm hltM
      match natPigeonholeBounded m h hLess with
      | ⟨i, j, hij, hjLe, hEq⟩ =>
        have hiLe : i ≤ m := Nat.le_trans (Nat.le_of_lt hij) hjLe
        have hiLt : i < m + 1 := Nat.lt_succ_of_le hiLe
        have hjLt : j < m + 1 := Nat.lt_succ_of_le hjLe
        have hfiNe : f i ≠ r := hMiss i hiLe
        have hfjNe : f j ≠ r := hMiss j hjLe
        have hfeq : f i = f j :=
          match Nat.lt_or_ge (f i) r, Nat.lt_or_ge (f j) r with
          | .inl hiR, .inl hjR =>
            ((shiftRemovingOfLt hiR).symm.trans hEq).trans (shiftRemovingOfLt hjR)
          | .inl hiR, .inr hjGe =>
            have hjGt : r < f j := match Nat.eq_or_lt_of_le hjGe with
              | .inl hEq => absurd hEq.symm hfjNe
              | .inr hgt => hgt
            have hle : r ≤ f j - 1 :=
              leSubOfAddLe (Nat.add_comm r 1 ▸ Nat.succ_le_of_lt hjGt)
            have hfiEq : f i = f j - 1 :=
              ((shiftRemovingOfLt hiR).symm.trans hEq).trans (shiftRemovingOfGe hjGe)
            absurd (Nat.lt_of_lt_of_le hiR (hfiEq ▸ hle)) (Nat.lt_irrefl (f i))
          | .inr hiGe, .inl hjR =>
            have hiGt : r < f i := match Nat.eq_or_lt_of_le hiGe with
              | .inl hEq => absurd hEq.symm hfiNe
              | .inr hgt => hgt
            have hle : r ≤ f i - 1 :=
              leSubOfAddLe (Nat.add_comm r 1 ▸ Nat.succ_le_of_lt hiGt)
            have hfjEq : f j = f i - 1 :=
              ((shiftRemovingOfLt hjR).symm.trans hEq.symm).trans (shiftRemovingOfGe hiGe)
            absurd (Nat.lt_of_lt_of_le hjR (hfjEq ▸ hle)) (Nat.lt_irrefl (f j))
          | .inr hiGe, .inr hjGe =>
            have hiGt : r < f i := match Nat.eq_or_lt_of_le hiGe with
              | .inl hEq => absurd hEq.symm hfiNe
              | .inr hgt => hgt
            have hjGt : r < f j := match Nat.eq_or_lt_of_le hjGe with
              | .inl hEq => absurd hEq.symm hfjNe
              | .inr hgt => hgt
            have hiPos : 1 ≤ f i := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r) hiGt)
            have hjPos : 1 ≤ f j := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le r) hjGt)
            have hSubEq : f i - 1 = f j - 1 :=
              ((shiftRemovingOfGe hiGe).symm.trans hEq).trans (shiftRemovingOfGe hjGe)
            ((subAddCancel hiPos).symm.trans (congrArg (· + 1) hSubEq)).trans
              (subAddCancel hjPos)
        exact absurd (hInj i j hiLt hjLt hfeq) (Nat.ne_of_lt hij)

def BezoutCoprime (p q : Nat) : Prop :=
  ∃ x y : Nat, x * p = y * q + 1 ∨ y * q = x * p + 1

def euclidGcd : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | fuel + 1, a, b =>
    match a, b with
    | 0, b => b
    | a, 0 => a
    | a + 1, b + 1 =>
      match Nat.decLe (a + 1) (b + 1) with
      | .isTrue _ => euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
      | .isFalse _ => euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)

theorem bezoutEuclidGcd :
    ∀ (fuel a b : Nat), a + b ≤ fuel →
      ∃ x y : Nat,
        x * a = y * b + euclidGcd fuel a b ∨
        y * b = x * a + euclidGcd fuel a b
  | 0, a, b, hle =>
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (leOfAddLeRight hle)
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero (leOfAddLeLeft hle)
    ⟨0, 0, .inl (by subst ha0; subst hb0; rfl)⟩
  | fuel + 1, 0, b, _ =>
    ⟨0, 1, .inr (by
      show 1 * b = 0 * 0 + b
      rw [Nat.one_mul, Nat.zero_mul, Nat.zero_add])⟩
  | fuel + 1, a + 1, 0, _ =>
    ⟨1, 0, .inl (by
      show 1 * (a + 1) = 0 * 0 + (a + 1)
      rw [Nat.one_mul, Nat.zero_mul, Nat.zero_add])⟩
  | fuel + 1, a + 1, b + 1, hle => by
    change ∃ x y : Nat,
      x * (a + 1) = y * (b + 1) +
        (match Nat.decLe (a + 1) (b + 1) with
          | .isTrue _ => euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
          | .isFalse _ => euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)) ∨
      y * (b + 1) = x * (a + 1) +
        (match Nat.decLe (a + 1) (b + 1) with
          | .isTrue _ => euclidGcd fuel (a + 1) ((b + 1) - (a + 1))
          | .isFalse _ => euclidGcd fuel ((a + 1) - (b + 1)) (b + 1))
    cases h : Nat.decLe (a + 1) (b + 1) with
    | isTrue hAB =>
      have hSub : (a + 1) + ((b + 1) - (a + 1)) ≤ fuel := by
        have hEq : (a + 1) + ((b + 1) - (a + 1)) = b + 1 := addSubOfLe hAB
        have hLt : b + 1 < (a + 1) + (b + 1) :=
          Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.zero_add (b + 1)).symm)
            (Nat.add_lt_add_right (Nat.zero_lt_succ a) (b + 1))
        exact Nat.le_of_lt_succ
          (Nat.lt_of_le_of_lt (Nat.le_of_eq hEq) (Nat.lt_of_lt_of_le hLt hle))
      match bezoutEuclidGcd fuel (a + 1) ((b + 1) - (a + 1)) hSub with
      | ⟨x, y, .inl hEq⟩ =>
        refine ⟨x + y, y, .inl ?_⟩
        have hb : (b + 1) = (b + 1) - (a + 1) + (a + 1) := (subAddCancel hAB).symm
        calc (x + y) * (a + 1)
            = x * (a + 1) + y * (a + 1) := addMulSplit x y (a + 1)
          _ = (y * ((b + 1) - (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1))) + y * (a + 1) :=
              congrArg (· + y * (a + 1)) hEq
          _ = (y * ((b + 1) - (a + 1)) + y * (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              Nat.add_right_comm _ _ _
          _ = y * ((b + 1) - (a + 1) + (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              congrArg (· + _) (mulAddNat y _ _).symm
          _ = y * (b + 1) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              congrArg (fun k => y * k + _) hb.symm
      | ⟨x, y, .inr hEq⟩ =>
        refine ⟨x + y, y, .inr ?_⟩
        have hb : (b + 1) = (b + 1) - (a + 1) + (a + 1) := (subAddCancel hAB).symm
        calc y * (b + 1)
            = y * ((b + 1) - (a + 1) + (a + 1)) := congrArg (y * ·) hb
          _ = y * ((b + 1) - (a + 1)) + y * (a + 1) := mulAddNat y _ _
          _ = (x * (a + 1) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1))) + y * (a + 1) :=
              congrArg (· + y * (a + 1)) hEq
          _ = (x * (a + 1) + y * (a + 1)) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              Nat.add_right_comm _ _ _
          _ = (x + y) * (a + 1) + euclidGcd fuel (a + 1) ((b + 1) - (a + 1)) :=
              congrArg (· + _) (addMulSplit x y (a + 1)).symm
    | isFalse hNotAB =>
      have hBA : b + 1 ≤ a + 1 := Nat.le_of_lt (Nat.gt_of_not_le hNotAB)
      have hSub : ((a + 1) - (b + 1)) + (b + 1) ≤ fuel := by
        have hEq : ((a + 1) - (b + 1)) + (b + 1) = a + 1 := subAddCancel hBA
        have hLt : a + 1 < (a + 1) + (b + 1) :=
          Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.add_zero (a + 1)).symm)
            (Nat.add_lt_add_left (Nat.zero_lt_succ b) (a + 1))
        exact Nat.le_of_lt_succ
          (Nat.lt_of_le_of_lt (Nat.le_of_eq hEq) (Nat.lt_of_lt_of_le hLt hle))
      match bezoutEuclidGcd fuel ((a + 1) - (b + 1)) (b + 1) hSub with
      | ⟨x, y, .inl hEq⟩ =>
        refine ⟨x, y + x, .inl ?_⟩
        have ha : (a + 1) = (a + 1) - (b + 1) + (b + 1) := (subAddCancel hBA).symm
        calc x * (a + 1)
            = x * ((a + 1) - (b + 1) + (b + 1)) := congrArg (x * ·) ha
          _ = x * ((a + 1) - (b + 1)) + x * (b + 1) := mulAddNat x _ _
          _ = (y * (b + 1) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)) + x * (b + 1) :=
              congrArg (· + x * (b + 1)) hEq
          _ = (y * (b + 1) + x * (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              Nat.add_right_comm _ _ _
          _ = (y + x) * (b + 1) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              congrArg (· + _) (addMulSplit y x (b + 1)).symm
      | ⟨x, y, .inr hEq⟩ =>
        refine ⟨x, y + x, .inr ?_⟩
        have ha : (a + 1) = (a + 1) - (b + 1) + (b + 1) := (subAddCancel hBA).symm
        calc (y + x) * (b + 1)
            = y * (b + 1) + x * (b + 1) := addMulSplit y x (b + 1)
          _ = (x * ((a + 1) - (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1)) + x * (b + 1) :=
              congrArg (· + x * (b + 1)) hEq
          _ = (x * ((a + 1) - (b + 1)) + x * (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              Nat.add_right_comm _ _ _
          _ = x * ((a + 1) - (b + 1) + (b + 1)) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              congrArg (· + _) (mulAddNat x _ _).symm
          _ = x * (a + 1) + euclidGcd fuel ((a + 1) - (b + 1)) (b + 1) :=
              congrArg (fun k => x * k + _) ha.symm

theorem bezoutCoprimeOfEuclidGcdOne {p q : Nat} (h : euclidGcd (p + q) p q = 1) :
    BezoutCoprime p q :=
  match bezoutEuclidGcd (p + q) p q (Nat.le_refl (p + q)) with
  | ⟨x, y, hBez⟩ => ⟨x, y, h ▸ hBez⟩

theorem dvdOfBezoutCoprimeMul {p q k : Nat} (hCop : BezoutCoprime p q)
    (hDvd : ∃ m, k * p = m * q) : ∃ c, k = c * q := by
  rcases hDvd with ⟨m, hm⟩
  rcases hCop with ⟨x, y, hBez | hBez⟩
  · have hEq : (k * y) * q + k = (x * m) * q :=
      calc (k * y) * q + k
          = k * (y * q) + k * 1 := by rw [mulAssocNat, Nat.mul_one]
        _ = k * (y * q + 1) := (mulAddNat k _ _).symm
        _ = k * (x * p) := congrArg (k * ·) hBez.symm
        _ = x * (k * p) := mulTurn k x p
        _ = x * (m * q) := congrArg (x * ·) hm
        _ = (x * m) * q := (mulAssocNat x m q).symm
    cases q with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add] at hEq
      exact ⟨0, hEq⟩
    | succ q' =>
      have hLe : k * y ≤ x * m := by
        match Nat.lt_or_ge (x * m) (k * y) with
        | .inr hge => exact hge
        | .inl hlt =>
          have hStrict : (x * m) * (q' + 1) < (k * y) * (q' + 1) :=
            mulLtMulOfPosRight hlt (Nat.zero_lt_succ q')
          have hLe2 : (k * y) * (q' + 1) ≤ (x * m) * (q' + 1) :=
            hEq ▸ Nat.le_add_right _ k
          exact absurd (Nat.lt_of_lt_of_le hStrict hLe2) (Nat.lt_irrefl _)
      refine ⟨x * m - k * y, ?_⟩
      have hAdd : (k * y) * (q' + 1) + k = (k * y) * (q' + 1) + (x * m - k * y) * (q' + 1) :=
        calc (k * y) * (q' + 1) + k
            = (x * m) * (q' + 1) := hEq
          _ = (k * y + (x * m - k * y)) * (q' + 1) :=
              congrArg (· * (q' + 1)) (addSubOfLe hLe).symm
          _ = (k * y) * (q' + 1) + (x * m - k * y) * (q' + 1) := addMulSplit _ _ (q' + 1)
      exact addLeftCancel hAdd
  · have hEq : (x * m) * q + k = (k * y) * q :=
      calc (x * m) * q + k
          = x * (m * q) + k := congrArg (· + k) (mulAssocNat x m q)
        _ = x * (k * p) + k := congrArg (fun z => x * z + k) hm.symm
        _ = k * (x * p) + k * 1 := by rw [mulTurn x k p, Nat.mul_one]
        _ = k * (x * p + 1) := (mulAddNat k _ _).symm
        _ = k * (y * q) := congrArg (k * ·) hBez.symm
        _ = (k * y) * q := (mulAssocNat k y q).symm
    cases q with
    | zero =>
      rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_add] at hEq
      exact ⟨0, hEq⟩
    | succ q' =>
      have hLe : x * m ≤ k * y := by
        match Nat.lt_or_ge (k * y) (x * m) with
        | .inr hge => exact hge
        | .inl hlt =>
          have hStrict : (k * y) * (q' + 1) < (x * m) * (q' + 1) :=
            mulLtMulOfPosRight hlt (Nat.zero_lt_succ q')
          have hLe2 : (x * m) * (q' + 1) ≤ (k * y) * (q' + 1) :=
            hEq ▸ Nat.le_add_right _ k
          exact absurd (Nat.lt_of_lt_of_le hStrict hLe2) (Nat.lt_irrefl _)
      refine ⟨k * y - x * m, ?_⟩
      have hAdd : (x * m) * (q' + 1) + k = (x * m) * (q' + 1) + (k * y - x * m) * (q' + 1) :=
        calc (x * m) * (q' + 1) + k
            = (k * y) * (q' + 1) := hEq
          _ = (x * m + (k * y - x * m)) * (q' + 1) :=
              congrArg (· * (q' + 1)) (addSubOfLe hLe).symm
          _ = (x * m) * (q' + 1) + (k * y - x * m) * (q' + 1) := addMulSplit _ _ (q' + 1)
      exact addLeftCancel hAdd

/-- General Coprime Phase-Hit / Chinese Remainder Theorem (`0` axioms, `Init`-only). -/
theorem coprimePhaseHit {p q : Nat} (hCop : BezoutCoprime p q)
    {r₁ r₂ : Nat} (hr₁ : r₁ < p) (hr₂ : r₂ < q) :
    (∃ t, t < p * q ∧ t % p = r₁ ∧ t % q = r₂) ∧
    (∀ t₁ t₂, t₁ < p * q → t₂ < p * q →
      t₁ % p = t₂ % p → t₁ % q = t₂ % q → t₁ = t₂) := by
  have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r₁) hr₁
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le r₂) hr₂
  let f : Nat → Nat := fun k => (k * p + r₁) % q
  have hfBound : ∀ k, k < q → f k < q := fun k _ => (divModDecomp hq _).2
  have hfInj : ∀ a b, a < q → b < q → f a = f b → a = b := by
    intro a b ha hb hEq
    have aux : ∀ x y, x < y → y < q → f x = f y → False := by
      intro x y hlt hy hxy
      have hle : x * p + r₁ ≤ y * p + r₁ :=
        Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.le_of_lt hlt)) r₁
      obtain ⟨m, hm⟩ := diffEqMulOfModEq hq hle hxy
      have hDiff : (y * p + r₁) - (x * p + r₁) = (y - x) * p := by
        have h1 : (y * p + r₁) - (x * p + r₁) + (x * p + r₁) = (y - x) * p + (x * p + r₁) :=
          calc (y * p + r₁) - (x * p + r₁) + (x * p + r₁)
              = y * p + r₁ := subAddCancel hle
            _ = ((y - x) * p + x * p) + r₁ := by
                rw [← subMulNat (Nat.le_of_lt hlt) p,
                  subAddCancel (Nat.mul_le_mul_right p (Nat.le_of_lt hlt))]
            _ = (y - x) * p + (x * p + r₁) := Nat.add_assoc _ _ _
        exact addRightCancel (x * p + r₁) h1
      have hMul : (y - x) * p = m * q := hDiff.symm.trans hm
      obtain ⟨c, hc⟩ := dvdOfBezoutCoprimeMul hCop ⟨m, hMul⟩
      have hpos : 0 < y - x := subPosOfLt hlt
      cases c with
      | zero =>
        rw [Nat.zero_mul] at hc
        exact absurd (hc ▸ hpos) (Nat.lt_irrefl 0)
      | succ c' =>
        have hqLe : q ≤ y - x := by
          rw [hc, Nat.succ_mul]
          exact Nat.le_add_left q (c' * q)
        have hltQ : y - x < q := Nat.lt_of_le_of_lt (Nat.sub_le y x) hy
        exact absurd (Nat.lt_of_le_of_lt hqLe hltQ) (Nat.lt_irrefl q)
    match Nat.lt_or_ge a b with
    | .inl hlt => exact False.elim (aux a b hlt hb hEq)
    | .inr hge =>
      match Nat.eq_or_lt_of_le hge with
      | .inl hBA => exact hBA.symm
      | .inr hgt => exact False.elim (aux b a hgt ha hEq.symm)
  have hExist : ∃ t, t < p * q ∧ t % p = r₁ ∧ t % q = r₂ := by
    match surjectiveOfInjOnLt q f hfBound hfInj r₂ hr₂ with
    | ⟨k, hk, hfk⟩ =>
      refine ⟨k * p + r₁, ?_, ?_, hfk⟩
      · have h1 : k * p + r₁ < k * p + p := Nat.add_lt_add_left hr₁ (k * p)
        have h2 : k * p + p = (k + 1) * p := (Nat.succ_mul k p).symm
        have h3 : (k + 1) * p ≤ q * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hk)
        exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_comm q p ▸ h3)
      · exact (modMulAddSelf hp r₁ k).trans (modEqSelfOfLt hp hr₁)
  have hUniq : ∀ t₁ t₂, t₁ < p * q → t₂ < p * q →
      t₁ % p = t₂ % p → t₁ % q = t₂ % q → t₁ = t₂ := by
    intro t₁ t₂ ht₁ ht₂ hmp hmq
    have aux : ∀ x y, x < y → y < p * q → x % p = y % p → x % q = y % q → False := by
      intro x y hlt hy hxp hxq
      obtain ⟨a, ha⟩ := diffEqMulOfModEq hp (Nat.le_of_lt hlt) hxp
      obtain ⟨b, hb⟩ := diffEqMulOfModEq hq (Nat.le_of_lt hlt) hxq
      obtain ⟨c, hc⟩ := dvdOfBezoutCoprimeMul hCop ⟨b, ha.symm.trans hb⟩
      have hDiff : y - x = c * (q * p) :=
        calc y - x = a * p := ha
          _ = (c * q) * p := congrArg (· * p) hc
          _ = c * (q * p) := mulAssocNat c q p
      have hpos : 0 < y - x := subPosOfLt hlt
      cases c with
      | zero =>
        rw [Nat.zero_mul] at hDiff
        exact absurd (hDiff ▸ hpos) (Nat.lt_irrefl 0)
      | succ c' =>
        have hpqLe : p * q ≤ y - x := by
          rw [hDiff, Nat.succ_mul, Nat.mul_comm q p]
          exact Nat.le_add_left (p * q) (c' * (p * q))
        have hltPQ : y - x < p * q := Nat.lt_of_le_of_lt (Nat.sub_le y x) hy
        exact absurd (Nat.lt_of_le_of_lt hpqLe hltPQ) (Nat.lt_irrefl (p * q))
    match Nat.lt_or_ge t₁ t₂ with
    | .inl hlt => exact False.elim (aux t₁ t₂ hlt ht₂ hmp hmq)
    | .inr hge =>
      match Nat.eq_or_lt_of_le hge with
      | .inl hEq => exact hEq.symm
      | .inr hgt => exact False.elim (aux t₂ t₁ hgt ht₁ hmp.symm hmq.symm)
  exact ⟨hExist, hUniq⟩

/-- Single-slot schedule hits `x` within every window of `a` consecutive steps. -/
def WithinWindow {X : Type u} (s : Nat → X) (x : X) (a : Nat) : Prop :=
  ∀ T, ∃ j, j < a ∧ s (T + j) = x

/-- Pinwheel `(2, 3, M)` Obstruction (`0` axioms): no single-slot schedule reads three distinct
targets within every `2`, `3`, and `M` steps. -/
theorem noTwoThreeCollision {X : Type u} {s : Nat → X} {x y z : X}
    (hxy : x ≠ y) (hzy : z ≠ y) (hxz : x ≠ z) (M : Nat) :
    ¬ (WithinWindow s x 2 ∧ WithinWindow s y 3 ∧ WithinWindow s z M) :=
  fun ⟨hTwo, hThree, hMany⟩ =>
    match hMany 1 with
    | ⟨j, _, hThird⟩ =>
      have hMid : s (j + 1) = z := (Nat.add_comm 1 j) ▸ hThird
      have hBefore : s j = x := match hTwo j with
        | ⟨0, _, hRead⟩ => hRead
        | ⟨1, _, hRead⟩ => absurd (hRead.symm.trans hMid) hxz
        | ⟨_ + 2, hlt, _⟩ =>
          absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)) (Nat.not_lt_zero _)
      have hAfter : s (j + 2) = x := match hTwo (j + 1) with
        | ⟨0, _, hRead⟩ => absurd (hRead.symm.trans hMid) hxz
        | ⟨1, _, hRead⟩ => hRead
        | ⟨_ + 2, hlt, _⟩ =>
          absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)) (Nat.not_lt_zero _)
      match hThree j with
      | ⟨0, _, hRead⟩ => hxy (hBefore.symm.trans hRead)
      | ⟨1, _, hRead⟩ => hzy (hMid.symm.trans hRead)
      | ⟨2, _, hRead⟩ => hxy (hAfter.symm.trans hRead)
      | ⟨_ + 3, hlt, _⟩ =>
        absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hlt)))
          (Nat.not_lt_zero _)

theorem addSixModTwo (m : Nat) : (m + 6) % 2 = m % 2 := by
  have h2 : 0 < 2 := Nat.succ_pos 1
  have hStep : m + 6 = ((m + 2) + 2) + 2 := rfl
  rw [hStep, modAddSelf 2 h2, modAddSelf 2 h2, modAddSelf 2 h2]

theorem addSixModThree (m : Nat) : (m + 6) % 3 = m % 3 := by
  have h3 : 0 < 3 := Nat.succ_pos 2
  have hStep : m + 6 = (m + 3) + 3 := rfl
  rw [hStep, modAddSelf 3 h3, modAddSelf 3 h3]

theorem mulSixAddModTwo (m : Nat) : ∀ q : Nat, (q * 6 + m) % 2 = m % 2
  | 0 => congrArg (· % 2) ((congrArg (· + m) (Nat.zero_mul 6)).trans (Nat.zero_add m))
  | q + 1 =>
    have hEq : (q + 1) * 6 + m = (q * 6 + m) + 6 :=
      (congrArg (· + m) (Nat.succ_mul q 6)).trans (Nat.add_right_comm (q * 6) 6 m)
    (congrArg (· % 2) hEq).trans ((addSixModTwo (q * 6 + m)).trans (mulSixAddModTwo m q))

theorem mulSixAddModThree (m : Nat) : ∀ q : Nat, (q * 6 + m) % 3 = m % 3
  | 0 => congrArg (· % 3) ((congrArg (· + m) (Nat.zero_mul 6)).trans (Nat.zero_add m))
  | q + 1 =>
    have hEq : (q + 1) * 6 + m = (q * 6 + m) + 6 :=
      (congrArg (· + m) (Nat.succ_mul q 6)).trans (Nat.add_right_comm (q * 6) 6 m)
    (congrArg (· % 3) hEq).trans ((addSixModThree (q * 6 + m)).trans (mulSixAddModThree m q))

theorem coprimeTwoThree : BezoutCoprime 2 3 :=
  bezoutCoprimeOfEuclidGcdOne rfl

/-- Modular phase-packing collision at `(2, 3)` (`0` axioms). -/
theorem coprimePhaseHitsOverlap {r₂ r₃ : Nat} (h₂ : r₂ < 2) (h₃ : r₃ < 3) :
    ∃ t, t < 6 ∧ t % 2 = r₂ ∧ t % 3 = r₃ :=
  (coprimePhaseHit coprimeTwoThree h₂ h₃).1

/-- Windowed `(2, 3)` modular phase collision from any start time `T` (`0` axioms). -/
theorem coprimePhaseHitsOverlapFrom (T : Nat) {r₂ r₃ : Nat} (h₂ : r₂ < 2) (h₃ : r₃ < 3) :
    ∃ j, j < 6 ∧ (T + j) % 2 = r₂ ∧ (T + j) % 3 = r₃ := by
  obtain ⟨t, ht6, ht2, ht3⟩ := coprimePhaseHitsOverlap h₂ h₃
  have h6 : 0 < 6 := Nat.succ_pos 5
  have hDecomp := divModDecomp h6 T
  let r := T % 6
  match Nat.lt_or_ge t r with
  | .inr hLe =>
    refine ⟨t - r, Nat.lt_of_le_of_lt (Nat.sub_le t r) ht6, ?_, ?_⟩
    · have hSum : T + (t - r) = (T / 6) * 6 + t := by
        calc T + (t - r)
            = ((T / 6) * 6 + r) + (t - r) := congrArg (· + (t - r)) hDecomp.1
          _ = (T / 6) * 6 + (r + (t - r)) := Nat.add_assoc _ _ _
          _ = (T / 6) * 6 + t := congrArg ((T / 6) * 6 + ·) (addSubOfLe hLe)
      rw [hSum, mulSixAddModTwo, ht2]
    · have hSum : T + (t - r) = (T / 6) * 6 + t := by
        calc T + (t - r)
            = ((T / 6) * 6 + r) + (t - r) := congrArg (· + (t - r)) hDecomp.1
          _ = (T / 6) * 6 + (r + (t - r)) := Nat.add_assoc _ _ _
          _ = (T / 6) * 6 + t := congrArg ((T / 6) * 6 + ·) (addSubOfLe hLe)
      rw [hSum, mulSixAddModThree, ht3]
  | .inl hLt =>
    have hrLe : r ≤ t + 6 := Nat.le_trans (Nat.le_of_lt hDecomp.2) (Nat.le_add_left 6 t)
    have hjLt : (t + 6) - r < 6 := by
      have h1 : (t + 6) - r + r < 6 + r := by
        rw [subAddCancel hrLe, Nat.add_comm 6 r]
        exact Nat.add_lt_add_right hLt 6
      have h2 : (t + 6) - r + 1 + r ≤ 6 + r := by
        have hEq : (t + 6) - r + 1 + r = (t + 6) - r + r + 1 :=
          (Nat.add_assoc _ 1 r).trans
            ((congrArg (((t + 6) - r) + ·) (Nat.add_comm 1 r)).trans (Nat.add_assoc _ r 1).symm)
        exact hEq ▸ h1
      exact leOfAddLeAddRight r h2
    refine ⟨(t + 6) - r, hjLt, ?_, ?_⟩
    · have hSum : T + ((t + 6) - r) = (T / 6) * 6 + (t + 6) := by
        calc T + ((t + 6) - r)
            = ((T / 6) * 6 + r) + ((t + 6) - r) := congrArg (· + ((t + 6) - r)) hDecomp.1
          _ = (T / 6) * 6 + (r + ((t + 6) - r)) := Nat.add_assoc _ _ _
          _ = (T / 6) * 6 + (t + 6) := congrArg ((T / 6) * 6 + ·) (addSubOfLe hrLe)
      rw [hSum, mulSixAddModTwo, addSixModTwo, ht2]
    · have hSum : T + ((t + 6) - r) = (T / 6) * 6 + (t + 6) := by
        calc T + ((t + 6) - r)
            = ((T / 6) * 6 + r) + ((t + 6) - r) := congrArg (· + ((t + 6) - r)) hDecomp.1
          _ = (T / 6) * 6 + (r + ((t + 6) - r)) := Nat.add_assoc _ _ _
          _ = (T / 6) * 6 + (t + 6) := congrArg ((T / 6) * 6 + ·) (addSubOfLe hrLe)
      rw [hSum, mulSixAddModThree, addSixModThree, ht3]

theorem noDisjointPeriodicTwoThree {X : Type u} {s : Nat → X} {x y : X}
    (hxy : x ≠ y) {r₂ r₃ : Nat} (h₂ : r₂ < 2) (h₃ : r₃ < 3) :
    ¬ ((∀ t, t % 2 = r₂ → s t = x) ∧ (∀ t, t % 3 = r₃ → s t = y)) :=
  fun ⟨hP2, hP3⟩ =>
    match coprimePhaseHitsOverlap h₂ h₃ with
    | ⟨t, _, ht2, ht3⟩ => hxy ((hP2 t ht2).symm.trans (hP3 t ht3))

/-! ## 5. Separable Gluing & Concurrent-vs-Serial Reserve Drain Dichotomy -/

/-- Commutative monoid for separable linear constraints (`0` axioms). -/
structure CommMonoid (A : Type u) where
  zero : A
  add : A → A → A
  addAssoc : ∀ a b c, add (add a b) c = add a (add b c)
  addComm : ∀ a b, add a b = add b a
  zeroAdd : ∀ a, add zero a = a

namespace CommMonoid

def addZero {A : Type u} (M : CommMonoid A) (a : A) : M.add a M.zero = a :=
  (M.addComm a M.zero).trans (M.zeroAdd a)

def addAddAddComm {A : Type u} (M : CommMonoid A) (a b c d : A) :
    M.add (M.add a b) (M.add c d) = M.add (M.add a c) (M.add b d) :=
  (M.addAssoc a b (M.add c d)).trans
    ((congrArg (M.add a)
      ((M.addAssoc b c d).symm.trans
        ((congrArg (M.add · d) (M.addComm b c)).trans (M.addAssoc c b d)))).trans
      (M.addAssoc a c (M.add b d)).symm)

def totalOf {A : Type u} {X : Type v} (M : CommMonoid A) : List X → (X → A) → A
  | [], _ => M.zero
  | x :: xs, f => M.add (f x) (M.totalOf xs f)

theorem totalOfCongr {A : Type u} {X : Type v} (M : CommMonoid A) {a b : X → A} :
    ∀ {l : List X}, (∀ x, x ∈ l → a x = b x) → M.totalOf l a = M.totalOf l b
  | [], _ => rfl
  | x :: xs, same =>
    Eq.trans
      (congrArg (fun v => M.add v (M.totalOf xs a)) (same x (.head xs)))
      (congrArg (M.add (b x)) (M.totalOfCongr fun y mem => same y (.tail x mem)))

theorem totalOfZero {A : Type u} {X : Type v} (M : CommMonoid A) :
    ∀ l : List X, M.totalOf l (fun _ => M.zero) = M.zero
  | [] => rfl
  | _ :: xs => (M.zeroAdd _).trans (M.totalOfZero xs)

theorem totalOfAdd {A : Type u} {X : Type v} (M : CommMonoid A) (a b : X → A) :
    ∀ l : List X, M.totalOf l (fun x => M.add (a x) (b x)) = M.add (M.totalOf l a) (M.totalOf l b)
  | [] => (M.zeroAdd M.zero).symm
  | x :: xs =>
    (congrArg (M.add (M.add (a x) (b x))) (M.totalOfAdd a b xs)).trans
      (M.addAddAddComm (a x) (b x) (M.totalOf xs a) (M.totalOf xs b))

theorem totalOfSwap {A : Type u} {X : Type v} {Y : Type w} (M : CommMonoid A)
    (f : X → Y → A) :
    ∀ (xs : List X) (ys : List Y),
      M.totalOf xs (fun x => M.totalOf ys (fun y => f x y)) =
        M.totalOf ys (fun y => M.totalOf xs (fun x => f x y))
  | [], ys => (M.totalOfZero ys).symm
  | x :: xs, ys =>
    (congrArg (M.add (M.totalOf ys (f x))) (M.totalOfSwap f xs ys)).trans
      (M.totalOfAdd (fun y => f x y) (fun y => M.totalOf xs (fun x' => f x' y)) ys).symm

theorem totalOfMap {A : Type u} {X : Type v} {Y : Type w} (M : CommMonoid A)
    (g : X → Y) (a : Y → A) :
    ∀ l : List X, M.totalOf (l.map g) a = M.totalOf l (fun x => a (g x))
  | [] => rfl
  | _ :: l => congrArg (M.add _) (M.totalOfMap g a l)

theorem totalOfPerm {A : Type u} {X : Type v} (M : CommMonoid A) {a : X → A} :
    ∀ {l l' : List X}, List.Perm l l' → M.totalOf l a = M.totalOf l' a
  | _, _, .nil => rfl
  | _, _, .cons x h => congrArg (M.add (a x)) (M.totalOfPerm h)
  | _, _, .swap x y l =>
    (M.addAssoc (a y) (a x) (M.totalOf l a)).symm.trans
      ((congrArg (M.add · (M.totalOf l a)) (M.addComm (a y) (a x))).trans
        (M.addAssoc (a x) (a y) (M.totalOf l a)))
  | _, _, .trans h₁ h₂ => (M.totalOfPerm h₁).trans (M.totalOfPerm h₂)

theorem totalOfConstLength {A : Type u} {X : Type v} {Y : Type w} (M : CommMonoid A) {t : A} :
    ∀ {l : List X} {l' : List Y}, l.length = l'.length →
      M.totalOf l (fun _ => t) = M.totalOf l' (fun _ => t)
  | [], [], _ => rfl
  | _ :: _, _ :: _, same => congrArg (M.add t) (M.totalOfConstLength (Nat.succ.inj same))
  | [], _ :: _, same => Nat.noConfusion same
  | _ :: _, [], same => Nat.noConfusion same

def Cancellative {A : Type u} (M : CommMonoid A) : Prop :=
  ∀ a b c, M.add a c = M.add b c → a = b

def Invertible {A : Type u} (M : CommMonoid A) (a : A) : Prop :=
  ∃ b, M.add a b = M.zero

theorem summandOfMem {A : Type u} {X : Type v} (M : CommMonoid A) {a : X → A} :
    ∀ {l : List X} {x : X}, x ∈ l → ∃ r, M.add (a x) r = M.totalOf l a
  | _ :: l, _, .head _ => ⟨M.totalOf l a, rfl⟩
  | y :: _, x, .tail _ mem => match M.summandOfMem (a := a) mem with
    | ⟨r, e⟩ => ⟨M.add (a y) r, (M.addAssoc (a x) (a y) r).symm.trans
        ((congrArg (M.add · r) (M.addComm (a x) (a y))).trans
          ((M.addAssoc (a y) (a x) r).trans (congrArg (M.add (a y)) e)))⟩

theorem invertibleOfMem {A : Type u} {X : Type v} (M : CommMonoid A) {a : X → A}
    {l : List X} {x : X} (mem : x ∈ l) (zero : M.totalOf l a = M.zero) :
    M.Invertible (a x) :=
  match M.summandOfMem (a := a) mem with
  | ⟨r, e⟩ => ⟨r, e.trans zero⟩

theorem invertibleTotalOf {A : Type u} {X : Type v} (M : CommMonoid A) {a : X → A} :
    ∀ {l : List X}, (∀ x, x ∈ l → M.Invertible (a x)) → M.Invertible (M.totalOf l a)
  | [], _ => ⟨M.zero, M.zeroAdd M.zero⟩
  | x :: xs, inv => match inv x (.head xs), M.invertibleTotalOf (fun y mem => inv y (.tail x mem)) with
    | ⟨b, e⟩, ⟨c, e'⟩ =>
      ⟨M.add b c,
       (M.addAddAddComm (a x) (M.totalOf xs a) b c).trans
         ((congrArg (fun z => M.add z (M.add (M.totalOf xs a) c)) e).trans
           ((congrArg (M.add M.zero) e').trans (M.zeroAdd M.zero)))⟩

theorem cancelOfInvertible {A : Type u} (M : CommMonoid A) {a x y : A}
    (inv : M.Invertible a) (same : M.add a x = M.add a y) : x = y :=
  match inv with
  | ⟨b, e⟩ =>
    have ba : M.add b a = M.zero := (M.addComm b a).trans e
    calc x = M.add M.zero x := (M.zeroAdd x).symm
      _ = M.add (M.add b a) x := congrArg (M.add · x) ba.symm
      _ = M.add b (M.add a x) := M.addAssoc b a x
      _ = M.add b (M.add a y) := congrArg (M.add b) same
      _ = M.add (M.add b a) y := (M.addAssoc b a y).symm
      _ = M.add M.zero y := congrArg (M.add · y) ba
      _ = y := M.zeroAdd y

end CommMonoid

/-- Additive homomorphism between commutative monoids. -/
structure AdditiveHom {A : Type u} {B : Type v} (M : CommMonoid A) (N : CommMonoid B) where
  map : A → B
  mapZero : map M.zero = N.zero
  mapAdd : ∀ a b, map (M.add a b) = N.add (map a) (map b)

def AdditiveHom.id {A : Type u} (M : CommMonoid A) : AdditiveHom M M :=
  ⟨fun a => a, rfl, fun _ _ => rfl⟩

theorem AdditiveHom.totalOf {A : Type u} {B : Type v} {X : Type w}
    {M : CommMonoid A} {N : CommMonoid B} (h : AdditiveHom M N) (f : X → A) :
    ∀ l : List X, h.map (M.totalOf l f) = N.totalOf l (fun x => h.map (f x))
  | [] => h.mapZero
  | _ :: l => (h.mapAdd _ _).trans (congrArg (N.add _) (h.totalOf f l))

/-- Separable linear system over a commutative monoid `M`. -/
structure LinearSystem (K : Type u) (C : Type v) (G : Type w) {A : Type x} (M : CommMonoid A) where
  claims : List C
  counts : K → C → Bool
  part : K → C → G → A
  target : K → A
  outside : ∀ k c g, counts k c = false → part k c g = M.zero

namespace LinearSystem

def within {K : Type u} {C : Type v} {G : Type w} {A : Type x} {M : CommMonoid A}
    (S : LinearSystem K C G M) (k : K) (c : C) : Prop :=
  S.counts k c = true

def value {K : Type u} {C : Type v} {G : Type w} {A : Type x} {M : CommMonoid A}
    (S : LinearSystem K C G M) (k : K) (v : C → G) : A :=
  M.totalOf S.claims fun c => S.part k c (v c)

def support {K : Type u} {C : Type v} {G : Type w} {A : Type x} {M : CommMonoid A}
    (S : LinearSystem K C G M) (k : K) (v : C → G) : Prop :=
  S.value k v = S.target k

def Annihilates {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B}
    (S : LinearSystem K C G M) (ws : List (K × AdditiveHom M N)) : Prop :=
  ∀ c, c ∈ S.claims → ∀ g, N.totalOf ws (fun w => w.2.map (S.part w.1 c g)) = N.zero

def Contradicts {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B}
    (S : LinearSystem K C G M) (ws : List (K × AdditiveHom M N)) : Prop :=
  S.Annihilates ws ∧ N.totalOf ws (fun w => w.2.map (S.target w.1)) ≠ N.zero

theorem partCongr {K : Type u} {C : Type v} {G : Type w} {A : Type x} {M : CommMonoid A}
    (S : LinearSystem K C G M) (k : K) (c : C) {g g' : G} (same : S.within k c → g = g') :
    S.part k c g = S.part k c g' :=
  match counted : S.counts k c with
  | true => congrArg (S.part k c) (same counted)
  | false => (S.outside k c g counted).trans (S.outside k c g' counted).symm

theorem localSupport {K : Type u} {C : Type v} {G : Type w} {A : Type x} {M : CommMonoid A}
    (S : LinearSystem K C G M) (k : K) {v v' : C → G}
    (same : ∀ c, S.within k c → v c = v' c) (met : S.support k v) : S.support k v' :=
  show S.value k v' = S.target k from
    (M.totalOfCongr (a := fun c => S.part k c (v' c)) (b := fun c => S.part k c (v c))
      fun c _ => S.partCongr k c fun w => (same c w).symm).trans met

theorem witnessValue {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (ann : S.Annihilates ws) (v : C → G) :
    N.totalOf ws (fun w => w.2.map (S.value w.1 v)) = N.zero :=
  (N.totalOfCongr (l := ws)
      (a := fun (w : K × AdditiveHom M N) => w.2.map (S.value w.1 v))
      (b := fun (w : K × AdditiveHom M N) => N.totalOf S.claims fun c => w.2.map (S.part w.1 c (v c)))
      fun (w : K × AdditiveHom M N) _ => w.2.totalOf (fun c => S.part w.1 c (v c)) S.claims).trans
    ((N.totalOfSwap (fun (w : K × AdditiveHom M N) c => w.2.map (S.part w.1 c (v c))) ws S.claims).trans
      ((N.totalOfCongr (l := S.claims)
          (a := fun c => N.totalOf ws fun (w : K × AdditiveHom M N) => w.2.map (S.part w.1 c (v c)))
          (b := fun _ => N.zero) fun c mem => ann c mem (v c)).trans
        (N.totalOfZero S.claims)))

theorem notAllMet {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (contra : S.Contradicts ws) (v : C → G) :
    ¬ ∀ w, w ∈ ws → S.support w.1 v :=
  fun all => contra.2
    ((N.totalOfCongr (l := ws)
        (a := fun (w : K × AdditiveHom M N) => w.2.map (S.value w.1 v))
        (b := fun (w : K × AdditiveHom M N) => w.2.map (S.target w.1))
        fun (w : K × AdditiveHom M N) mem => congrArg w.2.map (all w mem)).symm.trans
      (witnessValue contra.1 v))

/-- No context-free reading satisfies every context of a `LinearSystem` contradiction (`0` axioms). -/
theorem contradictsNoGlobal {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (contra : S.Contradicts ws) :
    ¬ ∃ v : C → G, ∀ k, S.support k v :=
  fun ⟨v, all⟩ => notAllMet contra v fun w _ => all w.1

theorem valueExchangeList {K : Type u} {C : Type v} {G : Type w} {A : Type x}
    {M : CommMonoid A} (S : LinearSystem K C G M) (k : K) {vs us : List (C → G)}
    (perm : ∀ c, c ∈ S.claims → List.Perm (vs.map fun v => v c) (us.map fun v => v c)) :
    M.totalOf vs (S.value k) = M.totalOf us (S.value k) :=
  (M.totalOfSwap (fun (v : C → G) (c : C) => S.part k c (v c)) vs S.claims).trans
    ((M.totalOfCongr
        (a := fun c => M.totalOf vs fun v => S.part k c (v c))
        (b := fun c => M.totalOf us fun v => S.part k c (v c))
        fun c mem => (M.totalOfMap (fun v : C → G => v c) (S.part k c) vs).symm.trans
          ((M.totalOfPerm (a := S.part k c) (perm c mem)).trans
            (M.totalOfMap (fun v : C → G => v c) (S.part k c) us))).trans
      (M.totalOfSwap (fun (v : C → G) (c : C) => S.part k c (v c)) us S.claims).symm)

/-- Four-reading exchange law for separable values (`0` axioms). -/
theorem valueExchange {K : Type u} {C : Type v} {G : Type w} {A : Type x}
    {M : CommMonoid A} (S : LinearSystem K C G M) (k : K) {v₁ v₂ v₃ v₄ : C → G}
    (swap : ∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v₄ c) ∨ (v₁ c = v₄ c ∧ v₃ c = v₂ c)) :
    M.add (S.value k v₁) (S.value k v₃) = M.add (S.value k v₂) (S.value k v₄) :=
  (congrArg (M.add (S.value k v₁)) (M.addZero (S.value k v₃))).symm.trans
    ((S.valueExchangeList k (vs := [v₁, v₃]) (us := [v₂, v₄]) fun c mem => match swap c mem with
      | .inl ⟨e₁, e₃⟩ =>
        Eq.subst (motive := fun z => List.Perm [v₁ c, v₃ c] [z, v₄ c]) e₁
          (Eq.subst (motive := fun y => List.Perm [v₁ c, v₃ c] [v₁ c, y]) e₃ (List.Perm.refl _))
      | .inr ⟨e₁, e₃⟩ =>
        Eq.subst (motive := fun y => List.Perm [v₁ c, v₃ c] [v₂ c, y]) e₁
          (Eq.subst (motive := fun z => List.Perm [v₁ c, v₃ c] [z, v₁ c]) e₃
            (List.Perm.swap (v₃ c) (v₁ c) []))).trans
      (congrArg (M.add (S.value k v₂)) (M.addZero (S.value k v₄))))

theorem supportExchangeList {K : Type u} {C : Type v} {G : Type w} {A : Type x}
    {M : CommMonoid A} (S : LinearSystem K C G M) (cancel : M.Cancellative) (k : K)
    {vs us : List (C → G)} {u : C → G} (length : vs.length = us.length + 1)
    (perm : ∀ c, c ∈ S.claims → List.Perm (vs.map fun v => v c) ((u :: us).map fun v => v c))
    (vmet : ∀ v, v ∈ vs → S.support k v) (umet : ∀ v, v ∈ us → S.support k v) :
    S.support k u :=
  cancel (S.value k u) (S.target k) (M.totalOf us fun _ => S.target k)
    (calc M.add (S.value k u) (M.totalOf us fun _ => S.target k)
        = M.totalOf (u :: us) (S.value k) :=
          congrArg (M.add (S.value k u))
            (M.totalOfCongr (l := us) (a := fun _ => S.target k) (b := S.value k)
              fun v mem => (umet v mem).symm)
      _ = M.totalOf vs (S.value k) := (S.valueExchangeList k perm).symm
      _ = M.totalOf vs (fun _ => S.target k) :=
          M.totalOfCongr (l := vs) (a := S.value k) (b := fun _ => S.target k) vmet
      _ = M.add (S.target k) (M.totalOf us fun _ => S.target k) :=
          M.totalOfConstLength (l := vs) (l' := u :: us) length)

theorem supportExchange {K : Type u} {C : Type v} {G : Type w} {A : Type x}
    {M : CommMonoid A} (S : LinearSystem K C G M) (cancel : M.Cancellative) (k : K)
    {v₁ v₂ v₃ v₄ : C → G}
    (swap : ∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v₄ c) ∨ (v₁ c = v₄ c ∧ v₃ c = v₂ c))
    (h₁ : S.support k v₁) (h₂ : S.support k v₂) (h₃ : S.support k v₃) : S.support k v₄ :=
  cancel (S.value k v₄) (S.target k) (S.value k v₂)
    (calc M.add (S.value k v₄) (S.value k v₂) = M.add (S.value k v₂) (S.value k v₄) :=
          M.addComm _ _
      _ = M.add (S.value k v₁) (S.value k v₃) := (S.valueExchange k swap).symm
      _ = M.add (S.target k) (S.target k) := congr (congrArg M.add h₁) h₃
      _ = M.add (S.target k) (S.value k v₂) := congrArg (M.add (S.target k)) h₂.symm)

theorem readValueInvertible {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (ann : S.Annihilates ws)
    {w : K × AdditiveHom M N} (mem : w ∈ ws) (v : C → G) :
    N.Invertible (w.2.map (S.value w.1 v)) :=
  Eq.subst (motive := N.Invertible) (w.2.totalOf (fun c => S.part w.1 c (v c)) S.claims).symm
    (N.invertibleTotalOf fun c cmem =>
      N.invertibleOfMem
        (a := fun w' : K × AdditiveHom M N => w'.2.map (S.part w'.1 c (v c))) mem
        (ann c cmem (v c)))

theorem readSupportExchange {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (ann : S.Annihilates ws)
    {w : K × AdditiveHom M N} (mem : w ∈ ws) {v₁ v₂ v₃ v₄ : C → G}
    (swap : ∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v₄ c) ∨ (v₁ c = v₄ c ∧ v₃ c = v₂ c))
    (h₁ : S.support w.1 v₁) (h₂ : S.support w.1 v₂) (h₃ : S.support w.1 v₃) :
    w.2.map (S.value w.1 v₄) = w.2.map (S.target w.1) :=
  N.cancelOfInvertible
    (Eq.subst (motive := N.Invertible) (congrArg w.2.map h₂) (readValueInvertible ann mem v₂))
    (calc N.add (w.2.map (S.target w.1)) (w.2.map (S.value w.1 v₄))
        = w.2.map (M.add (S.target w.1) (S.value w.1 v₄)) := (w.2.mapAdd _ _).symm
      _ = w.2.map (M.add (S.value w.1 v₂) (S.value w.1 v₄)) :=
          congrArg (fun a => w.2.map (M.add a (S.value w.1 v₄))) h₂.symm
      _ = w.2.map (M.add (S.value w.1 v₁) (S.value w.1 v₃)) :=
          congrArg w.2.map (S.valueExchange w.1 swap).symm
      _ = w.2.map (M.add (S.target w.1) (S.target w.1)) :=
          congrArg w.2.map (congr (congrArg M.add h₁) h₃)
      _ = N.add (w.2.map (S.target w.1)) (w.2.map (S.target w.1)) := w.2.mapAdd _ _)

/-- Exchange-closure obstruction: any reading allowed directly or reached via one exchange at every
witness entry defeats every separable `LinearSystem` contradiction (`0` axioms). -/
theorem notContradictsOfExchange {K : Type u} {C : Type v} {G : Type w} {A : Type x} {B : Type q}
    {M : CommMonoid A} {N : CommMonoid B} {S : LinearSystem K C G M}
    {ws : List (K × AdditiveHom M N)} (v : C → G)
    (reach : ∀ w, w ∈ ws → S.support w.1 v ∨ ∃ v₁ v₂ v₃ : C → G,
      (∀ c, c ∈ S.claims → (v₁ c = v₂ c ∧ v₃ c = v c) ∨ (v₁ c = v c ∧ v₃ c = v₂ c)) ∧
        S.support w.1 v₁ ∧ S.support w.1 v₂ ∧ S.support w.1 v₃) :
    ¬ S.Contradicts ws :=
  fun ⟨ann, nz⟩ => nz
    ((N.totalOfCongr (l := ws)
        (a := fun (w : K × AdditiveHom M N) => w.2.map (S.target w.1))
        (b := fun (w : K × AdditiveHom M N) => w.2.map (S.value w.1 v))
        fun (w : K × AdditiveHom M N) mem => match reach w mem with
        | .inl met => congrArg w.2.map met.symm
        | .inr ⟨_, _, _, swap, h₁, h₂, h₃⟩ => (readSupportExchange ann mem swap h₁ h₂ h₃).symm).trans
      (witnessValue ann v))

end LinearSystem

/-- Shared reserve pool parameterizing concurrent vs. staggered serial draw schedules. -/
structure ReservePool where
  storage : Nat
  floor : Nat
  supply : Nat
  draw : Nat
  deriving BEq, DecidableEq

/-- Single-tick reserve update with replenishment `supply` and total draw `d`. -/
def ReservePool.step (supply d res : Nat) : Nat :=
  (res + supply) - d

/-- Concurrent step where two agents draw `d₁` and `d₂` against one `supply` tick. -/
def ReservePool.concurrentStep (pool : ReservePool) (d₁ d₂ : Nat) : Nat :=
  ReservePool.step pool.supply (d₁ + d₂) pool.storage

/-- Staggered two-step serial execution: agent 1 draws `d₁` (with `supply`), then agent 2 draws
`d₂` (with `supply`). -/
def ReservePool.serialStep (pool : ReservePool) (d₁ d₂ : Nat) : Nat :=
  ReservePool.step pool.supply d₂ (ReservePool.step pool.supply d₁ pool.storage)

/-- Multi-step serialized reserve trajectory under a per-tick draw schedule `sched`. -/
def ReservePool.serialTrace (pool : ReservePool) (sched : Nat → Nat) : Nat → Nat
  | 0 => pool.storage
  | t + 1 => ReservePool.step pool.supply (sched t) (pool.serialTrace sched t)

theorem ReservePool.singleStepPreservesFloor {pool : ReservePool} {d : Nat}
    (hSingle : pool.floor + d ≤ pool.storage + pool.supply) :
    pool.floor ≤ ReservePool.step pool.supply d pool.storage :=
  leSubOfAddLe (Nat.add_comm d pool.floor ▸ hSingle)

/-- **Concurrent Drain Breach (`0` axioms):**
when each agent is individually within single-agent headroom (`floor + dᵢ ≤ storage + supply`) yet
combined concurrent demand exceeds headroom (`storage + supply < floor + (d₁ + d₂)` with
`0 < floor`), both agents stay `≥ floor` alone whereas concurrent execution breaches `floor`. -/
theorem concurrentDrainBreachesFloor (pool : ReservePool) (d₁ d₂ : Nat)
    (hFloorPos : 0 < pool.floor)
    (hSingle₁ : pool.floor + d₁ ≤ pool.storage + pool.supply)
    (hSingle₂ : pool.floor + d₂ ≤ pool.storage + pool.supply)
    (hConcExceeds : pool.storage + pool.supply < pool.floor + (d₁ + d₂)) :
    pool.floor ≤ ReservePool.step pool.supply d₁ pool.storage ∧
    pool.floor ≤ ReservePool.step pool.supply d₂ pool.storage ∧
    pool.concurrentStep d₁ d₂ < pool.floor :=
  ⟨ReservePool.singleStepPreservesFloor hSingle₁,
   ReservePool.singleStepPreservesFloor hSingle₂,
   Nat.lt_of_not_le fun hGe =>
     Nat.not_le_of_lt hConcExceeds ((positiveFloor hFloorPos).mp hGe)⟩

/-- **Serial Schedule Preservation (`0` axioms):**
staggering the two draws across consecutive ticks with replenishment `supply` per tick preserves
`floor` at both intermediate and final states whenever `floor + (d₁ + d₂) ≤ storage + 2 * supply`. -/
theorem serialSchedulePreservesFloor (pool : ReservePool) (d₁ d₂ : Nat)
    (hSingle₁ : pool.floor + d₁ ≤ pool.storage + pool.supply)
    (hSerialRoom : pool.floor + (d₁ + d₂) ≤ pool.storage + (pool.supply + pool.supply)) :
    pool.floor ≤ ReservePool.step pool.supply d₁ pool.storage ∧
    pool.floor ≤ pool.serialStep d₁ d₂ := by
  have hStep1 : pool.floor ≤ ReservePool.step pool.supply d₁ pool.storage :=
    ReservePool.singleStepPreservesFloor hSingle₁
  refine ⟨hStep1, ?_⟩
  unfold ReservePool.serialStep ReservePool.step
  have hD1Le : d₁ ≤ pool.storage + pool.supply :=
    Nat.le_trans (Nat.le_add_left d₁ pool.floor) hSingle₁
  have hS1Add : (pool.storage + pool.supply - d₁) + d₁ = pool.storage + pool.supply :=
    subAddCancel hD1Le
  have hMid : (pool.floor + d₂) + d₁ ≤ ((pool.storage + pool.supply - d₁) + pool.supply) + d₁ := by
    calc (pool.floor + d₂) + d₁
        = pool.floor + (d₂ + d₁) := Nat.add_assoc pool.floor d₂ d₁
      _ = pool.floor + (d₁ + d₂) := congrArg (pool.floor + ·) (Nat.add_comm d₂ d₁)
      _ ≤ pool.storage + (pool.supply + pool.supply) := hSerialRoom
      _ = (pool.storage + pool.supply) + pool.supply := (Nat.add_assoc _ _ _).symm
      _ = ((pool.storage + pool.supply - d₁) + d₁) + pool.supply :=
          congrArg (· + pool.supply) hS1Add.symm
      _ = ((pool.storage + pool.supply - d₁) + pool.supply) + d₁ :=
          Nat.add_right_comm _ d₁ pool.supply
  exact leSubOfAddLe (Nat.add_comm d₂ pool.floor ▸ leOfAddLeAddRight d₁ hMid)

theorem serialTracePreservesFloor (pool : ReservePool) (sched : Nat → Nat)
    (hInit : pool.floor ≤ pool.storage)
    (hReplenished : ∀ t, sched t ≤ pool.supply) :
    ∀ t : Nat, pool.floor ≤ pool.serialTrace sched t
  | 0 => hInit
  | t + 1 =>
    have ih := serialTracePreservesFloor pool sched hInit hReplenished t
    have hBound : pool.floor + sched t ≤ pool.serialTrace sched t + pool.supply :=
      Nat.add_le_add ih (hReplenished t)
    leSubOfAddLe (Nat.add_comm (sched t) pool.floor ▸ hBound)

end Dao.Core.Composition
