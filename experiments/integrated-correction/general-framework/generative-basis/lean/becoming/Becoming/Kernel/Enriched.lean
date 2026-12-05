import Becoming.Prelude
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen

/-!
# Core Kernel I — `V`-Enriched Metrics, Lax Simulations, Anti-Ranking, and Bounded-Rank Stabilization (`Becoming.Kernel.Enriched`)

Core Kernel I, 28 November 2026. Pure `0`-axiom, `Init`-only enriched dynamics,
anti-ranking, and discrete stabilization nucleus depending only on `Becoming.Prelude`,
`Becoming.CoreHelpers`, `GenerativeCore`, `Becoming.Kernel.Modal`, and
`Becoming.Kernel.DissipativeOpen` (`0` axioms, `0` `propext`, `0` `Classical.choice`,
`0` `Quot.sound`, `0` `sorry`, `0` warnings).

Consolidates four cross-layer structures into one minimal `0`-axiom layer:
1. **`OrderedScale`-Enriched Quasi-Metrics, DPI, `ContractiveSublevel`, & `ScaleTube`:**
   `QuasiDist`, `IsScaleDPI`, `iterMap`, `dpi_scale_id`, `dpi_scale_comp`, `dpi_scale_iter`,
   relational `ContractiveSublevel` (certified via `Modal.Closed` and `Modal.Gfp`), and deterministic
   `ScaleTube` (`Becoming.Viability.ScaleTube` abbreviates it).
2. **`VSimulation` (Relational Lax Simulation & Absorbing Radius Transfer):**
   `VSimulation` (`near : S → Q → V → Prop`, monotone `gain : V → V`, step simulation), multi-step
   `trace_sim`, closed-set lifting `absorbing_closed`, and `absorbing_radius_transfer` (lifting
   eternal `Modal.Gfp` viability from abstract `R` to concrete `P` across an absorbing radius).
3. **4-Line Universal Anti-Ranking Mother Theorem (`total_refutes_crossed_relations`):**
   Unifies crossed-context anti-ranking (`total_refutes_crossed_relations`), the exact nesting
   characterization (`total_safe_iff_nested`), monotone scalar collapse (`monotone_scalar_collapse`,
   derived directly from `total_refutes_crossed_relations`), and monotone aggregator clone
   dominance (`monotone_aggregator_clone_dominates`).
4. **Universal Bounded-Rank Stabilization (`BoundedRankChain.stabilizes`):**
   Pure `0`-axiom slack-induction stabilization unifying `N`-step, `N - 1`-step (`1 ≤ rank 0`),
   strict-ascent length ceiling (`strict_ascent_length_le`), and descending-chain dual
   (`antitone_chain_stabilizes`).
-/

namespace Becoming.Kernel.Enriched

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen

universe u v w z q

/-! ## 1. `OrderedScale`-Enriched Quasi-Metrics, DPI, `ContractiveSublevel`, and `ScaleTube` -/

/-- Directed quasi-pseudometric over an `OrderedScale V` (asymmetry permitted so directional
drawdown metrics and symmetric total-variation / trace metrics share one `L0` carrier). -/
structure QuasiDist {V : Type u} (M : OrderedScale V) (S : Type v) where
  d : S → S → V
  refl : ∀ x, d x x = M.zero
  tri : ∀ x y z, M.le (d x z) (M.add (d x y) (d y z))

/-- Non-expansive Data Processing Inequality (`coeff ≤ 1`) over any `OrderedScale`. -/
def IsScaleDPI {V : Type u} {M : OrderedScale V} {S : Type v} {T : Type w}
    (dS : QuasiDist M S) (dT : QuasiDist M T) (f : S → T) : Prop :=
  ∀ x y, M.le (dT.d (f x) (f y)) (dS.d x y)

/-- Tail-recursive `n`-step self-map iteration (`Init`-only; definitionally `Nat.iterate`). -/
def iterMap {S : Type u} (g : S → S) : Nat → S → S
  | 0, x => x
  | n + 1, x => iterMap g n (g x)

/-- Head-step unfolding of tail-recursive `iterMap`. -/
theorem iterMap_succ_apply {S : Type u} (g : S → S) :
    ∀ (n : Nat) (x : S), iterMap g (n + 1) x = g (iterMap g n x)
  | 0, _ => rfl
  | n + 1, x => iterMap_succ_apply g n (g x)

/-- Monotone self-map iteration on any `OrderedScale`. -/
theorem iterMap_mono {V : Type u} (M : OrderedScale V) {g : V → V}
    (hMono : ∀ {a b : V}, M.le a b → M.le (g a) (g b)) :
    ∀ (n : Nat) {x y : V}, M.le x y → M.le (iterMap g n x) (iterMap g n y)
  | 0, _, _, h => h
  | n + 1, _, _, h => iterMap_mono M hMono n (hMono h)

/-- Absorbing upper bound under iterated self-map on any `OrderedScale`. -/
theorem iterMap_le_of_absorb {V : Type u} (M : OrderedScale V) {g : V → V} {Δ : V}
    (hAbsorb : ∀ {a : V}, M.le a Δ → M.le (g a) Δ) :
    ∀ (n : Nat) {r : V}, M.le r Δ → M.le (iterMap g n r) Δ
  | 0, _, hr => hr
  | n + 1, _, hr => iterMap_le_of_absorb M hAbsorb n (hAbsorb hr)

/-- Identity maps obey non-expansive DPI on every `QuasiDist`. -/
theorem dpi_scale_id {V : Type u} {M : OrderedScale V} {S : Type v} (dS : QuasiDist M S) :
    IsScaleDPI dS dS id :=
  fun x y => M.le_refl (dS.d x y)

/-- Composition of non-expansive DPI maps preserves non-expansive DPI across typed carriers. -/
theorem dpi_scale_comp {V : Type u} {M : OrderedScale V}
    {S : Type v} {T : Type w} {W : Type z}
    {dS : QuasiDist M S} {dT : QuasiDist M T} {dW : QuasiDist M W}
    {g : T → W} {f : S → T}
    (hg : IsScaleDPI dT dW g) (hf : IsScaleDPI dS dT f) :
    IsScaleDPI dS dW (g ∘ f) :=
  fun x y => M.le_trans (hg (f x) (f y)) (hf x y)

/-- `n`-step iteration of a non-expansive self-map preserves non-expansiveness. -/
theorem dpi_scale_iter {V : Type u} {M : OrderedScale V} {S : Type v}
    {dS : QuasiDist M S} {f : S → S} (hf : IsScaleDPI dS dS f) :
    ∀ (n : Nat) (x y : S), M.le (dS.d (iterMap f n x) (iterMap f n y)) (dS.d x y)
  | 0, x, y => M.le_refl (dS.d x y)
  | n + 1, x, y => M.le_trans (dpi_scale_iter hf n (f x) (f y)) (hf x y)

/-- Relational contractive sublevel over a `Generative.Process S A` and `QuasiDist M S`
with monotone gain `gain`, excursion `ε`, and absorbing radius `radius` (`0` axioms). -/
structure ContractiveSublevel {V : Type u} (M : OrderedScale V) (S : Type v) (A : Type w) where
  proc : Process S A
  metric : QuasiDist M S
  ref : S → S
  viable : S → Prop
  gain : V → V
  ε : V
  radius : V
  gain_mono : ∀ {r₁ r₂ : V}, M.le r₁ r₂ → M.le (gain r₁) (gain r₂)
  radius_closed : M.le (M.add (gain radius) ε) radius
  step_contract : ∀ s a t, proc.step s a t →
    M.le (metric.d t (ref t)) (M.add (gain (metric.d s (ref s))) ε)
  cone_sound : ∀ s, M.le (metric.d s (ref s)) radius → viable s

/-- Closed sublevel band `{s | M.le (metric.d s (ref s)) radius}` of a `ContractiveSublevel`. -/
def ContractiveSublevel.coneSet {V : Type u} {M : OrderedScale V} {S : Type v} {A : Type w}
    (B : ContractiveSublevel M S A) (s : S) : Prop :=
  M.le (B.metric.d s (B.ref s)) B.radius

/-- Every `ContractiveSublevel` band is `Modal.Closed` under `procStepRel B.proc`. -/
theorem ContractiveSublevel.closed {V : Type u} {M : OrderedScale V} {S : Type v} {A : Type w}
    (B : ContractiveSublevel M S A) :
    Closed (procStepRel B.proc) B.coneSet :=
  fun s hs t ⟨a, hStep⟩ =>
    M.le_trans (B.step_contract s a t hStep)
      (M.le_trans (M.add_le_add (B.gain_mono hs) (M.le_refl B.ε)) B.radius_closed)

/-- Every `ContractiveSublevel` band is a `Modal.PostFixed` viability certificate. -/
theorem ContractiveSublevel.postFixed {V : Type u} {M : OrderedScale V} {S : Type v} {A : Type w}
    (B : ContractiveSublevel M S A) :
    PostFixed (guardBoxOp (procStepRel B.proc) B.viable) B.coneSet :=
  (postFixed_guardBoxOp_iff (procStepRel B.proc) B.viable B.coneSet).mpr
    ⟨B.cone_sound, B.closed⟩

/-- Every state in `B.coneSet` lies in the eternal `Modal.Gfp` viability kernel of `B.proc`. -/
theorem ContractiveSublevel.certifies_gfp {V : Type u} {M : OrderedScale V} {S : Type v} {A : Type w}
    (B : ContractiveSublevel M S A) {s : S} (hs : B.coneSet s) :
    Gfp (guardBoxOp (procStepRel B.proc) B.viable) s :=
  gfp_greatest B.postFixed s hs

/-- Deterministic contractive tube around `ref : S → S` (`Becoming.Viability.ScaleTube`
abbreviates this structure). -/
structure ScaleTube {V : Type u} (M : OrderedScale V) (S : Type v) where
  metric : QuasiDist M S
  step : S → S
  ref : S → S
  viable : S → Prop
  gain : V → V
  ε : V
  radius : V
  gain_mono : ∀ {r₁ r₂ : V}, M.le r₁ r₂ → M.le (gain r₁) (gain r₂)
  radius_closed : M.le (M.add (gain radius) ε) radius
  step_contract : ∀ s, M.le (metric.d (step s) (ref (step s))) (M.add (gain (metric.d s (ref s))) ε)
  tube_sound : ∀ s, M.le (metric.d s (ref s)) radius → viable s

/-- Closed tube band `{s | M.le (T.metric.d s (T.ref s)) T.radius}` of a `ScaleTube`. -/
def ScaleTube.tubeSet {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) (s : S) : Prop :=
  M.le (T.metric.d s (T.ref s)) T.radius

/-- Deterministic process associated with `T.step`. -/
def ScaleTube.detProc {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) : Process S Unit :=
  ⟨fun s _ t => t = T.step s⟩

/-- Embed any deterministic `ScaleTube` into a relational `ContractiveSublevel`. -/
def ScaleTube.toContractiveSublevel {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) : ContractiveSublevel M S Unit where
  proc := T.detProc
  metric := T.metric
  ref := T.ref
  viable := T.viable
  gain := T.gain
  ε := T.ε
  radius := T.radius
  gain_mono := T.gain_mono
  radius_closed := T.radius_closed
  step_contract := fun s _ t hStep => by
    subst hStep
    exact T.step_contract s
  cone_sound := T.tube_sound

/-- The tube band is `Modal.Closed` under `procStepRel T.detProc`. -/
theorem ScaleTube.closed {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) :
    Closed (procStepRel T.detProc) T.tubeSet :=
  T.toContractiveSublevel.closed

/-- Every state in `T.tubeSet` lies in the eternal `Modal.Gfp` viability kernel of `T.detProc`. -/
theorem ScaleTube.certifies_gfp {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) {s : S} (hs : T.tubeSet s) :
    Gfp (guardBoxOp (procStepRel T.detProc) T.viable) s :=
  T.toContractiveSublevel.certifies_gfp hs

/-- Every iterate `iterMap T.step n s` stays inside `T.tubeSet` and satisfies `T.viable`. -/
theorem ScaleTube.iter_stays_in_tube {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) :
    ∀ (n : Nat) {s : S}, T.tubeSet s → T.tubeSet (iterMap T.step n s)
  | 0, _, hs => hs
  | n + 1, s, hs =>
    T.iter_stays_in_tube n (T.closed s hs (T.step s) ⟨(), rfl⟩)

theorem ScaleTube.iter_viable {V : Type u} {M : OrderedScale V} {S : Type v}
    (T : ScaleTube M S) (n : Nat) {s : S} (hs : T.tubeSet s) :
    T.viable (iterMap T.step n s) :=
  T.tube_sound _ (T.iter_stays_in_tube n hs)

/-! ## 2. `VSimulation` — Relational Lax Simulations & Absorbing Radius Transfer -/

/-- `V`-enriched lax simulation from concrete process `P` to abstract process `R`:
preserves proximity `near s q r` under a monotone radius gain `gain : V → V` (`0` axioms). -/
structure VSimulation {V : Type u} (M : OrderedScale V)
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    (P : Process S A) (R : Process Q B) where
  near : S → Q → V → Prop
  gain : V → V
  near_mono : ∀ {s q r₁ r₂}, M.le r₁ r₂ → near s q r₁ → near s q r₂
  gain_mono : ∀ {r₁ r₂}, M.le r₁ r₂ → M.le (gain r₁) (gain r₂)
  step_sim : ∀ {s a s' q r}, P.step s a s' → near s q r →
    ∃ b q', R.step q b q' ∧ near s' q' (gain r)

/-- Multi-step lax trace simulation: every `n`-step trace of `P` is tracked by an `n`-step trace of
`R` within radius `iterMap sim.gain n r`. -/
theorem VSimulation.trace_sim {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : VSimulation M P R) :
    ∀ {s s' : S} {as : List A} {q : Q} {r : V},
      Trace P s as s' → sim.near s q r →
      ∃ (bs : List B) (q' : Q), bs.length = as.length ∧ Trace R q bs q' ∧
        sim.near s' q' (iterMap sim.gain as.length r)
  | _, _, [], q, _, .nil _, hNear => ⟨[], q, rfl, .nil q, hNear⟩
  | _, _, _ :: _, _, _, .cons hStep rest, hNear =>
    match sim.step_sim hStep hNear with
    | ⟨b, _, hStepR, hNear₁⟩ =>
      match sim.trace_sim rest hNear₁ with
      | ⟨bs, q', hLen, hTrR, hNear'⟩ =>
        ⟨b :: bs, q', congrArg Nat.succ hLen, .cons hStepR hTrR, hNear'⟩

/-- Single-step preservation at an absorbing radius (`∀ r ≤ radius, gain r ≤ radius`). -/
theorem VSimulation.absorb_step {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : VSimulation M P R) {radius : V}
    (hAbsorb : ∀ {r : V}, M.le r radius → M.le (sim.gain r) radius)
    {s a s' q} (hStep : P.step s a s') (hNear : sim.near s q radius) :
    ∃ b q', R.step q b q' ∧ sim.near s' q' radius :=
  match sim.step_sim hStep hNear with
  | ⟨b, q', hStepR, hNear'⟩ =>
    ⟨b, q', hStepR, sim.near_mono (hAbsorb (M.le_refl radius)) hNear'⟩

/-- Any `R`-closed predicate `K` lifts along an absorbing-radius `VSimulation` to a `P`-closed
predicate `fun s => ∃ q, K q ∧ sim.near s q radius`. -/
theorem VSimulation.absorbing_closed {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : VSimulation M P R) {radius : V}
    (hAbsorb : ∀ {r : V}, M.le r radius → M.le (sim.gain r) radius)
    {K : Q → Prop} (hClosedR : Closed (procStepRel R) K) :
    Closed (procStepRel P) (fun s => ∃ q, K q ∧ sim.near s q radius) :=
  fun _ ⟨q, hKq, hNear⟩ _ ⟨_, hStepP⟩ =>
    match sim.absorb_step hAbsorb hStepP hNear with
    | ⟨b, q', hStepR, hNear'⟩ => ⟨q', hClosedR q hKq q' ⟨b, hStepR⟩, hNear'⟩

/-- **Absorbing Radius Viability Transfer (`VSimulation.absorbing_radius_transfer`, `0` axioms):**
Whenever `sim : VSimulation M P R` has an absorbing radius `radius`, `guardQ` transfers across
`sim.near s q radius` to `guardS`, and abstract state `q` lies in `Modal.Gfp` for `guardQ`, every
concrete state `s` within `r₀ ≤ radius` of `q` lies in `Modal.Gfp` for `guardS` (and stays inside
`guardS` along every finite `Trace P`). -/
theorem VSimulation.absorbing_radius_transfer {V : Type u} {M : OrderedScale V}
    {S : Type v} {A : Type w} {Q : Type z} {B : Type q}
    {P : Process S A} {R : Process Q B} (sim : VSimulation M P R) {radius : V}
    (hAbsorb : ∀ {r : V}, M.le r radius → M.le (sim.gain r) radius)
    {guardS : S → Prop} {guardQ : Q → Prop}
    (hGuardTransfer : ∀ s q, guardQ q → sim.near s q radius → guardS s)
    {s : S} {q : Q} {r₀ : V}
    (hq : Gfp (guardBoxOp (procStepRel R) guardQ) q)
    (hNear : sim.near s q r₀) (hr₀ : M.le r₀ radius) :
    Gfp (guardBoxOp (procStepRel P) guardS) s ∧
    (∀ s', (∃ as, Trace P s as s') → guardS s') :=
  have hPostR : PostFixed (guardBoxOp (procStepRel R) guardQ)
      (Gfp (guardBoxOp (procStepRel R) guardQ)) :=
    gfp_postfixed (guardBoxOp_mono (procStepRel R) guardQ)
  have hLiftClosed : Closed (procStepRel P)
      (fun u => ∃ q', Gfp (guardBoxOp (procStepRel R) guardQ) q' ∧ sim.near u q' radius) :=
    sim.absorbing_closed hAbsorb (fun u hu => (hPostR u hu).2)
  have hPostP : PostFixed (guardBoxOp (procStepRel P) guardS)
      (fun u => ∃ q', Gfp (guardBoxOp (procStepRel R) guardQ) q' ∧ sim.near u q' radius) :=
    (postFixed_guardBoxOp_iff (procStepRel P) guardS _).mpr
      ⟨fun u ⟨q', hq', hN⟩ => hGuardTransfer u q' (hPostR q' hq').1 hN, hLiftClosed⟩
  have hGfp : Gfp (guardBoxOp (procStepRel P) guardS) s :=
    gfp_greatest hPostP s ⟨q, hq, sim.near_mono hr₀ hNear⟩
  ⟨hGfp, (gfp_step_viability P guardS s).mp hGfp⟩

/-- Identity lax simulation on any process (`0` axioms): makes `VSimulation` reflexive. -/
def VSimulation.refl {V : Type u} (M : OrderedScale V)
    {S : Type v} {A : Type w} (P : Process S A) : VSimulation M P P where
  near s q _ := s = q
  gain := id
  near_mono _ h := h
  gain_mono h := h
  step_sim hStep hEq := ⟨_, _, hEq ▸ hStep, rfl⟩

/-- Compositional transitivity of `VSimulation` under any monotone dominating gain `g`
(`∀ r, sim₁.gain r ≤ g r ∧ sim₂.gain r ≤ g r`, `0` axioms). -/
def VSimulation.compOfDom {V : Type u} {M : OrderedScale V}
    {S₁ : Type v} {A₁ : Type w} {S₂ : Type z} {A₂ : Type q} {S₃ : Type v} {A₃ : Type w}
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂} {P₃ : Process S₃ A₃}
    (sim₁ : VSimulation M P₁ P₂) (sim₂ : VSimulation M P₂ P₃)
    (g : V → V) (hgMono : ∀ {r₁ r₂}, M.le r₁ r₂ → M.le (g r₁) (g r₂))
    (hDom₁ : ∀ r, M.le (sim₁.gain r) (g r))
    (hDom₂ : ∀ r, M.le (sim₂.gain r) (g r)) :
    VSimulation M P₁ P₃ where
  near s₁ s₃ r := ∃ s₂, sim₁.near s₁ s₂ r ∧ sim₂.near s₂ s₃ r
  gain := g
  near_mono hLe hNear :=
    match hNear with
    | ⟨s₂, h1, h2⟩ => ⟨s₂, sim₁.near_mono hLe h1, sim₂.near_mono hLe h2⟩
  gain_mono hLe := hgMono hLe
  step_sim hStep hNear :=
    match hNear with
    | ⟨_, h1, h2⟩ =>
      match sim₁.step_sim hStep h1 with
      | ⟨_, s₂', hStep₂, h1'⟩ =>
        match sim₂.step_sim hStep₂ h2 with
        | ⟨b₃, s₃', hStep₃, h2'⟩ =>
          ⟨b₃, s₃', hStep₃, ⟨s₂', sim₁.near_mono (hDom₁ _) h1', sim₂.near_mono (hDom₂ _) h2'⟩⟩

/-- Direct composition of two `VSimulation`s sharing the same radius gain (`0` axioms). -/
def VSimulation.compSameGain {V : Type u} {M : OrderedScale V}
    {S₁ : Type v} {A₁ : Type w} {S₂ : Type z} {A₂ : Type q} {S₃ : Type v} {A₃ : Type w}
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂} {P₃ : Process S₃ A₃}
    (sim₁ : VSimulation M P₁ P₂) (sim₂ : VSimulation M P₂ P₃)
    (hEq : ∀ r, sim₁.gain r = sim₂.gain r) :
    VSimulation M P₁ P₃ :=
  VSimulation.compOfDom sim₁ sim₂ sim₂.gain
    (fun h => sim₂.gain_mono h)
    (fun r => M.le_of_eq (hEq r))
    (fun r => M.le_refl (sim₂.gain r))

/-- Additive composition of two `VSimulation`s whose gains are nonnegative (`0 ≤ gain r`, `0` axioms). -/
def VSimulation.compAdd {V : Type u} {M : OrderedScale V}
    {S₁ : Type v} {A₁ : Type w} {S₂ : Type z} {A₂ : Type q} {S₃ : Type v} {A₃ : Type w}
    {P₁ : Process S₁ A₁} {P₂ : Process S₂ A₂} {P₃ : Process S₃ A₃}
    (sim₁ : VSimulation M P₁ P₂) (sim₂ : VSimulation M P₂ P₃)
    (hNonneg₁ : ∀ r, M.le M.zero (sim₁.gain r))
    (hNonneg₂ : ∀ r, M.le M.zero (sim₂.gain r)) :
    VSimulation M P₁ P₃ :=
  VSimulation.compOfDom sim₁ sim₂ (fun r => M.add (sim₁.gain r) (sim₂.gain r))
    (fun h => M.add_le_add (sim₁.gain_mono h) (sim₂.gain_mono h))
    (fun r => M.le_trans (M.le_of_eq (M.add_zero (sim₁.gain r)).symm)
      (M.add_le_add (M.le_refl _) (hNonneg₂ r)))
    (fun r => M.le_trans (M.le_of_eq (M.zero_add (sim₂.gain r)).symm)
      (M.add_le_add (hNonneg₁ r) (M.le_refl _)))

/-! ## 3. Universal Anti-Ranking Mother Theorem (`total_refutes_crossed_relations`) -/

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

/-- A relation `le` is safe for `live : C → S → Prop` when moving up in `le` preserves liveness
in every context `ctx : C`. -/
def SafeOrder {C : Type u} {S : Type v} (live : C → S → Prop) (le : S → S → Prop) : Prop :=
  ∀ x y, le x y → ∀ ctx, live ctx x → live ctx y

/-- All contextual liveness profiles are linearly nested under `ContextDominates`. -/
def NestedProfiles {C : Type u} {S : Type v} (live : C → S → Prop) : Prop :=
  ∀ s t, ContextDominates live s t ∨ ContextDominates live t s

/-- **4-Line Universal Anti-Ranking Mother Theorem (`total_refutes_crossed_relations`, `0` axioms):**
Whenever two contexts `c, d` cross on states `a, b` (`live c a`, `¬ live c b`, `live d b`,
`¬ live d a`), NO total relation `le` on `S` preserves liveness uniformly across contexts. -/
theorem total_refutes_crossed_relations {C : Type u} {S : Type v}
    (live : C → S → Prop) (le : S → S → Prop)
    (hTotal : ∀ x y, le x y ∨ le y x)
    {c d : C} {a b : S}
    (hCA : live c a) (hCnB : ¬ live c b) (hDB : live d b) (hDnA : ¬ live d a) :
    ¬ (∀ x y, le x y → ∀ ctx, live ctx x → live ctx y) :=
  fun hSafe => match hTotal a b with
    | .inl hAB => hCnB (hSafe a b hAB c hCA)
    | .inr hBA => hDnA (hSafe b a hBA d hDB)

/-- A context-independent safe total preorder exists iff the contextual profiles are nested. -/
theorem total_safe_iff_nested {C : Type u} {S : Type v} (live : C → S → Prop) :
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

/-- Componentwise upward closure of a binary certificate over a total preorder `P`. -/
def UpwardClosed {V : Type u} (P : TotalPreorder V) (Cert : V → V → Prop) : Prop :=
  ∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Cert x1 y1 → Cert x2 y2

/-- **Monotone Scalar Collapse (`monotone_scalar_collapse`, `0` axioms):**
Derived directly from `total_refutes_crossed_relations`: any complementary pair `Viab a b` whose
clones both fail (`¬ Viab a a`, `¬ Viab b b`) refutes every total-preorder solo score `J : α → V`
paired with an upward-closed binary certificate `Cert`. -/
theorem monotone_scalar_collapse {α : Type u} {V : Type v}
    (P : TotalPreorder V) (Viab : α → α → Prop)
    {a b : α} (hComp : Viab a b) (hCloneA : ¬ Viab a a) (hCloneB : ¬ Viab b b)
    (J : α → V) (Cert : V → V → Prop) (hUp : UpwardClosed P Cert) :
    ¬ ((∀ x y, Viab x y → Cert (J x) (J y)) ∧ (∀ x y, Cert (J x) (J y) → Viab x y)) :=
  fun ⟨hCompC, hSoundC⟩ =>
    total_refutes_crossed_relations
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

/-- Monotone aggregator collapse: any componentwise-monotone `G : V → V → W` scores some clone at
least as high as the complementary pair `(a, b)`. -/
theorem monotone_aggregator_clone_dominates {α : Type u} {V : Type v} {W : Type w}
    (P : TotalPreorder V) (Q : Preorder W) (G : V → V → W)
    (hMono : ∀ x1 x2 y1 y2, P.le x1 x2 → P.le y1 y2 → Q.le (G x1 y1) (G x2 y2))
    (J : α → V) (a b : α) :
    Q.le (G (J a) (J b)) (G (J a) (J a)) ∨ Q.le (G (J a) (J b)) (G (J b) (J b)) :=
  match P.total (J a) (J b) with
  | .inl hAB => .inr (hMono (J a) (J b) (J b) (J b) hAB (P.refl (J b)))
  | .inr hBA => .inl (hMono (J a) (J a) (J b) (J a) (P.refl (J a)) hBA)

/-! ## 4. Universal Bounded-Rank Stabilization (`BoundedRankChain.stabilizes`) -/

/-- A weakly ascending `Nat`-valued chain bounded above by `N`. -/
structure BoundedRankChain (N : Nat) where
  rank : Nat → Nat
  mono : ∀ k, rank k ≤ rank (k + 1)
  bound : ∀ k, rank k ≤ N

/-! ### Witnessed lower bounds: stabilization without a rank function -/

/-- **Steady or grown, with witnessed lower bounds (`witnessed_rank_steady_or_grown`, `0` axioms):**
`G j m` reads "at step `j` a lower bound `m` is witnessed"; no rank is computed and `Steady` is
any proposition of a step. If every witnessed bound is at most `N` (`hBound`), each witnessed
step is steady or witnesses one more at the next (`hStep`), and `c` is witnessed at step `0`,
then at every step `j` either some step `k` with `k + c ≤ N` was steady, or `c + j` is witnessed
at step `j`. -/
theorem witnessed_rank_steady_or_grown {G : Nat → Nat → Prop} {Steady : Nat → Prop} {N : Nat}
    (hBound : ∀ j m, G j m → m ≤ N)
    (hStep : ∀ j m, G j m → Steady j ∨ G (j + 1) (m + 1))
    {c : Nat} (hStart : G 0 c) :
    ∀ j : Nat, (∃ k, k + c ≤ N ∧ Steady k) ∨ G j (c + j)
  | 0 => .inr hStart
  | j + 1 =>
    match witnessed_rank_steady_or_grown hBound hStep hStart j with
    | .inl hFound => .inl hFound
    | .inr hG =>
      match hStep j (c + j) hG with
      | .inl hSteady =>
        .inl ⟨j, Nat.le_trans (Nat.le_of_eq (Nat.add_comm j c)) (hBound j (c + j) hG), hSteady⟩
      | .inr hNext => .inr hNext

/-- **Witnessed-Rank Stabilization (`witnessed_rank_stabilizes`, `0` axioms):**
Under the premises of `witnessed_rank_steady_or_grown`, some step `k` with `k + c ≤ N` is steady.
`monotone_chain_stabilizes_within` below is the case `G i m := m ≤ f (j + i)`,
`Steady i := f (j + i) = f (j + i + 1)`, `c := f j`. -/
theorem witnessed_rank_stabilizes {G : Nat → Nat → Prop} {Steady : Nat → Prop} {N : Nat}
    (hBound : ∀ j m, G j m → m ≤ N)
    (hStep : ∀ j m, G j m → Steady j ∨ G (j + 1) (m + 1))
    {c : Nat} (hStart : G 0 c) :
    ∃ k, k + c ≤ N ∧ Steady k :=
  match witnessed_rank_steady_or_grown hBound hStep hStart (N + 1) with
  | .inl hFound => hFound
  | .inr hG =>
    absurd (Nat.le_trans (Nat.le_add_left (N + 1) c) (hBound (N + 1) (c + (N + 1)) hG))
      (Nat.not_succ_le_self N)

/-- **Slack-Induction Stabilization Lemma (`monotone_chain_stabilizes_within`, `0` axioms):**
Starting at index `j` with remaining headroom `N - f j ≤ s`, any monotone `N`-bounded chain
`f : Nat → Nat` stabilizes (`f k = f (k + 1)`) at some `k ≤ j + s`. -/
theorem monotone_chain_stabilizes_within (f : Nat → Nat) (N : Nat)
    (hMono : ∀ k, f k ≤ f (k + 1)) (hBound : ∀ k, f k ≤ N) :
    ∀ (s j : Nat), N - f j ≤ s → ∃ k, k ≤ j + s ∧ f k = f (k + 1) :=
  fun _ j hs =>
    match witnessed_rank_stabilizes (G := fun i m => m ≤ f (j + i))
        (Steady := fun i => f (j + i) = f (j + i + 1)) (N := N)
        (fun i _ hLe => Nat.le_trans hLe (hBound (j + i)))
        (fun i _ hLe => match Nat.eq_or_lt_of_le (hMono (j + i)) with
          | .inl hEq => .inl hEq
          | .inr hLt => .inr (Nat.lt_of_le_of_lt hLe hLt))
        (Nat.le_refl (f j)) with
    | ⟨d, hdLe, hdEq⟩ =>
      have hSlack : d ≤ N - f j :=
        Naturals.le_sub_of_add_le (Nat.le_trans (Nat.le_of_eq (Nat.add_comm (f j) d)) hdLe)
      ⟨j + d, Nat.add_le_add_left (Nat.le_trans hSlack hs) j, hdEq⟩

/-- Sharp headroom-indexed stabilization: `∃ k ≤ N - C.rank 0, C.rank k = C.rank (k + 1)`. -/
theorem BoundedRankChain.stabilizes_within_slack {N : Nat} (C : BoundedRankChain N) :
    ∃ k, k ≤ N - C.rank 0 ∧ C.rank k = C.rank (k + 1) :=
  match monotone_chain_stabilizes_within C.rank N C.mono C.bound (N - C.rank 0) 0 (Nat.le_refl _) with
  | ⟨k, hkLe, hkEq⟩ => ⟨k, Nat.zero_add (N - C.rank 0) ▸ hkLe, hkEq⟩

/-- **Universal Bounded-Rank Stabilization (`BoundedRankChain.stabilizes`, `0` axioms):**
Every `N`-bounded monotone chain stabilizes within at most `N` steps (`∃ k ≤ N, rank k = rank (k + 1)`). -/
theorem BoundedRankChain.stabilizes {N : Nat} (C : BoundedRankChain N) :
    ∃ k, k ≤ N ∧ C.rank k = C.rank (k + 1) :=
  match C.stabilizes_within_slack with
  | ⟨k, hkLe, hkEq⟩ => ⟨k, Nat.le_trans hkLe (Nat.sub_le N (C.rank 0)), hkEq⟩

/-- **Sharp `N - 1` Stabilization (`BoundedRankChain.stabilizes_pred`, `0` axioms):**
When `1 ≤ C.rank 0` (e.g., nontrivial Krylov seed or finite-state partition refinement), stabilization
occurs within `N - 1` steps (`∃ k ≤ N - 1, rank k = rank (k + 1)`). -/
theorem BoundedRankChain.stabilizes_pred {N : Nat} (C : BoundedRankChain N)
    (hPos : 1 ≤ C.rank 0) :
    ∃ k, k ≤ N - 1 ∧ C.rank k = C.rank (k + 1) :=
  match C.stabilizes_within_slack with
  | ⟨k, hkLe, hkEq⟩ => ⟨k, Nat.le_trans hkLe (Naturals.sub_antitone N hPos), hkEq⟩

/-- Strict ascent of length `L` raises `rank` by at least `L`: `C.rank 0 + L ≤ C.rank L`. -/
theorem BoundedRankChain.strict_ascent_lower_bound {N : Nat} (C : BoundedRankChain N) :
    ∀ L : Nat, (∀ k, k < L → C.rank k < C.rank (k + 1)) → C.rank 0 + L ≤ C.rank L
  | 0, _ => Nat.le_refl (C.rank 0)
  | L + 1, hStrict =>
    have ih := C.strict_ascent_lower_bound L
      (fun k hk => hStrict k (Nat.lt_trans hk (Nat.lt_succ_self L)))
    Nat.le_trans (Nat.succ_le_succ ih) (hStrict L (Nat.lt_succ_self L))

/-- Every strictly ascending prefix of an `N`-bounded chain has length `L ≤ N` (in fact `L ≤ N - rank 0`). -/
theorem BoundedRankChain.strict_ascent_length_le {N : Nat} (C : BoundedRankChain N)
    {L : Nat} (hStrict : ∀ k, k < L → C.rank k < C.rank (k + 1)) :
    L ≤ N :=
  Nat.le_trans (Nat.le_add_left L (C.rank 0))
    (Nat.le_trans (C.strict_ascent_lower_bound L hStrict) (C.bound L))

/-- Helper: every entry of an antitone chain `f (k + 1) ≤ f k` lies at most at `f 0`. -/
theorem antitone_le_zero (f : Nat → Nat) (hAnti : ∀ k, f (k + 1) ≤ f k) :
    ∀ k : Nat, f k ≤ f 0
  | 0 => Nat.le_refl (f 0)
  | k + 1 => Nat.le_trans (hAnti k) (antitone_le_zero f hAnti k)

/-- **Antitone Chain Stabilization (`antitone_chain_stabilizes`, `0` axioms):**
Dual of `BoundedRankChain.stabilizes`: every weakly descending `Nat`-valued chain
(`∀ k, f (k + 1) ≤ f k`) stabilizes within `f 0` steps (`∃ k ≤ f 0, f (k + 1) = f k`). -/
theorem antitone_chain_stabilizes (f : Nat → Nat) (hAnti : ∀ k, f (k + 1) ≤ f k) :
    ∃ k, k ≤ f 0 ∧ f (k + 1) = f k :=
  let C : BoundedRankChain (f 0) :=
    { rank := fun k => f 0 - f k
      mono := fun k => Naturals.sub_antitone (f 0) (hAnti k)
      bound := fun k => Nat.sub_le (f 0) (f k) }
  match C.stabilizes with
  | ⟨k, hkLe, hkEq⟩ =>
    have hLeK : f k ≤ f 0 := antitone_le_zero f hAnti k
    have hLeNext : f (k + 1) ≤ f 0 := antitone_le_zero f hAnti (k + 1)
    have hSum : f (k + 1) + (f 0 - f k) = f k + (f 0 - f k) :=
      calc f (k + 1) + (f 0 - f k)
          = f (k + 1) + (f 0 - f (k + 1)) := congrArg (f (k + 1) + ·) hkEq
        _ = f 0 := add_sub_of_le hLeNext
        _ = f k + (f 0 - f k) := (add_sub_of_le hLeK).symm
    ⟨k, hkLe, add_right_cancel (f 0 - f k) hSum⟩

end Becoming.Kernel.Enriched
