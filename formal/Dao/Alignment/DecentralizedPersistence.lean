import Dao.Core.Unfolding
import Dao.Core.Persistence
import Dao.Core.Handoff
import Dao.Alignment.ShengshengSkeleton

set_option genInjectivity false

/-!
# Dynamic Decentralized Multi-Agent Persistence (`Dao.Alignment.DecentralizedPersistence`)

Strict `#[]` zero-axiom (`Init` + `Dao.Core.*` + `Dao.Alignment.ShengshengSkeleton` ONLY,
zero `.injEq` `propext` exemption, zero `Mathlib`, zero `funext`, zero `Classical`, zero `sorry`)
formalization of deterministic local-history policy persistence, addressing the policy-coherence
component of dynamic decentralized persistence from
`docs/design/shengsheng-boundary/UNIFICATION-ARCHITECTURE.zh.md#L66`:

1. **Multi-agent product systems (`MultiAgentPlant`)** with per-agent private observation maps
   `obs : ∀ i, S → ObsI i`, public observation `pubObs : S → PubObs`, tracked observation histories
   (`TrackedState`), and local-history measurable decentralized policies (`LocalPolicy`).
2. **Deterministic Local-Policy Dynamic Persistence (`DynamicDecentralizedCompat` / `W_R^decent`)**:
   requires a single coherent local-history policy `pi : LocalPolicy` supporting a post-fixed
   `Gfp` invariant across all reachable cross-agent successor fibers while checking required joint
   rights `R` independently (general dynamic *rectangular permission-family* closure remains an open
   formalization boundary beyond fixed single-policy `LocalPolicy`).
3. **`dynamicDecentralizedImpliesCentralized` (`W_R^decent ⊆ W_R`)**:
   every `UniformPublicCell` in `W_R^decent` lies in `ShengshengSkeleton.PersistentCompat` (`W_R`)
   whenever `pubObs` refines each agent's observation.
4. **`commonObsDynamicDecentralizedIffCentralizedStrategy` (plus `UniformPublicCell` corollary)**:
   when every agent observes the exact same public reading `pubObs` and local histories match public
   history (`∀ ts ∈ X₀, ∀ i, ts.hist i = ts.pubHist`), `DynamicDecentralizedCompat`
   is constructively equivalent to public-history strategy `CentralizedStrategyCompat`; together with
   `UniformPublicCell plant X₀`, it implies `ShengshengSkeleton.PersistentCompat` (`W_R`).
5. **Sharp Three-Way Separation Counterexample (`centralizedAndStaticRectSeparateFromDynamicDecent`)**:
   explicit 2-agent finite system proving `W_R(X₀) ∧ StaticRectStep0(X₀) ∧ ¬ W_R^decent(X₀)`.
-/

namespace Dao.Alignment.DecentralizedPersistence

open Dao.Core.Unfolding
open Dao.Core.Persistence
open Dao.Core.Handoff
open Dao.Alignment.ShengshengSkeleton

universe u v w y z

/-! ## 1. Multi-Agent Tracked Histories & Local-History Measurable Policies -/

/-- Multi-agent synchronous product system with per-agent private observations `obs i` and a
public observation map `pubObs`. Extensionality `onExt`/`stepExt` avoids needing `funext`. -/
structure MultiAgentPlant (S : Type u) (I : Type w) (ActI : I → Type v)
    (ObsI : I → Type y) (PubObs : Type z) where
  agentWitness : I
  actWitness : ∀ i, ActI i
  floor : S → Prop
  on : S → (∀ i, ActI i) → Prop
  step : S → (∀ i, ActI i) → S → Prop
  onSerial : ∀ s a, on s a → ∃ t, step s a t
  onExt : ∀ s a b, (∀ i, a i = b i) → on s a → on s b
  stepExt : ∀ s a b t, (∀ i, a i = b i) → step s a t → step s b t
  obs : ∀ i, S → ObsI i
  pubObs : S → PubObs

/-- State paired with each agent's local observation history `[o_n, ..., o_0]` and the public
observation history `[p_n, ..., p_0]`. -/
structure TrackedState (S : Type u) (I : Type w) (ObsI : I → Type y) (PubObs : Type z) where
  cur : S
  hist : ∀ i, List (ObsI i)
  pubHist : List PubObs

def initTracked {S : Type u} {I : Type w} {ActI : I → Type v} {ObsI : I → Type y}
    {PubObs : Type z} (plant : MultiAgentPlant S I ActI ObsI PubObs) (s : S) :
    TrackedState S I ObsI PubObs where
  cur := s
  hist i := [plant.obs i s]
  pubHist := [plant.pubObs s]

def stepTracked {S : Type u} {I : Type w} {ActI : I → Type v} {ObsI : I → Type y}
    {PubObs : Type z} (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (ts : TrackedState S I ObsI PubObs) (t : S) : TrackedState S I ObsI PubObs where
  cur := t
  hist i := plant.obs i t :: ts.hist i
  pubHist := plant.pubObs t :: ts.pubHist

/-- A decentralized policy chooses agent `i`'s action strictly from `i`'s own local history. -/
abbrev LocalPolicy (I : Type w) (ObsI : I → Type y) (ActI : I → Type v) :=
  ∀ i : I, List (ObsI i) → ActI i

/-- A centralized public-history strategy chooses joint actions from the full public history. -/
abbrev PublicPolicy (I : Type w) (PubObs : Type z) (ActI : I → Type v) :=
  List PubObs → ∀ i : I, ActI i

def evalPolicy {S : Type u} {I : Type w} {ActI : I → Type v} {ObsI : I → Type y}
    {PubObs : Type z} (pi : LocalPolicy I ObsI ActI)
    (ts : TrackedState S I ObsI PubObs) : ∀ i : I, ActI i :=
  fun i => pi i (ts.hist i)

/-- Every `LocalPolicy` enforces indistinguishable local-history consistency by construction. -/
theorem evalPolicyLocalMeasurable {S : Type u} {I : Type w} {ActI : I → Type v}
    {ObsI : I → Type y} {PubObs : Type z} (pi : LocalPolicy I ObsI ActI)
    (ts₁ ts₂ : TrackedState S I ObsI PubObs) (i : I)
    (hSame : ts₁.hist i = ts₂.hist i) :
    evalPolicy pi ts₁ i = evalPolicy pi ts₂ i := by
  unfold evalPolicy
  rw [hSame]

/-! ## 2. Dynamic Decentralized `W_R^decent` vs Centralized `W_R` -/

section Compatibility

variable {S : Type u} {I : Type w} {ActI : I → Type v} {ObsI : I → Type y} {PubObs : Type z}

/-- Centralized `BoundarySystem` over `TrackedState`. -/
def trackedCentralSystem (plant : MultiAgentPlant S I ActI ObsI PubObs) :
    BoundarySystem (TrackedState S I ObsI PubObs) (∀ i, ActI i) I I where
  actorWitness := plant.agentWitness
  bearerWitness := plant.agentWitness
  actWitness := plant.actWitness
  floor ts := plant.floor ts.cur
  bearerFloor _ ts := plant.floor ts.cur
  floorImpliesBearer _ _ h := h
  on ts a := plant.on ts.cur a
  next ts a ts' := plant.step ts.cur a ts'.cur ∧ ts' = stepTracked plant ts ts'.cur
  onSerial ts a hOn := by
    obtain ⟨t, ht⟩ := plant.onSerial ts.cur a hOn
    exact ⟨stepTracked plant ts t, ht, rfl⟩
  ordinaryEnabled ts a := plant.on ts.cur a

/-- Public observation channel reading `ts'.pubHist`. -/
def trackedPubChannel (_ : MultiAgentPlant S I ActI ObsI PubObs) :
    ObsChannel (TrackedState S I ObsI PubObs) (∀ i, ActI i) (List PubObs) where
  report _ _ ts' := ts'.pubHist

/-- Centralized `PersistentCompat` (`W_R`) on `TrackedState` under `trackedPubChannel`. -/
abbrev CentralizedCompat (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop) :
    Range (TrackedState S I ObsI PubObs) → Prop :=
  PersistentCompat (trackedCentralSystem plant) (trackedPubChannel plant) R

/-- Policy-induced successor membership under local-history policy `pi` and public fiber `pHist`. -/
def DecentAfter (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs)) (pi : LocalPolicy I ObsI ActI)
    (pHist : List PubObs) (ts' : TrackedState S I ObsI PubObs) : Prop :=
  ∃ ts, X.mem ts ∧
    plant.step ts.cur (evalPolicy pi ts) ts'.cur ∧
    ts' = stepTracked plant ts ts'.cur ∧
    ts'.pubHist = pHist

/-- Observation-next transition `DecentNext` under a local-history policy `pi`:
matches the structure of `ShengshengSkeleton.ObsNext`. -/
def DecentNext (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs)) (pi : LocalPolicy I ObsI ActI)
    (Y : Range (TrackedState S I ObsI PubObs)) : Prop :=
  (∀ ts, X.mem ts → plant.on ts.cur (evalPolicy pi ts)) ∧
  ∃ pHist : List PubObs, ∀ ts', Y.mem ts' ↔ DecentAfter plant X pi pHist ts'

/-- A local-history policy `pi` preserves `Z` from cell `X` when `pi` is commonly enabled across
`X` and every realized successor cell `Y` belongs to `Z`. -/
def decentPreserves (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (Z : Range (TrackedState S I ObsI PubObs) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) (pi : LocalPolicy I ObsI ActI) : Prop :=
  (∀ ts, X.mem ts → plant.on ts.cur (evalPolicy pi ts)) ∧
  ∀ Y, DecentNext plant X pi Y → Z Y

/-- Public-history successor membership under strategy `sig` and public fiber `pHist`. -/
def PublicAfter (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs)) (sig : PublicPolicy I PubObs ActI)
    (pHist : List PubObs) (ts' : TrackedState S I ObsI PubObs) : Prop :=
  ∃ ts, X.mem ts ∧
    plant.step ts.cur (sig ts.pubHist) ts'.cur ∧
    ts' = stepTracked plant ts ts'.cur ∧
    ts'.pubHist = pHist

def PublicNext (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs)) (sig : PublicPolicy I PubObs ActI)
    (Y : Range (TrackedState S I ObsI PubObs)) : Prop :=
  (∀ ts, X.mem ts → plant.on ts.cur (sig ts.pubHist)) ∧
  ∃ pHist : List PubObs, ∀ ts', Y.mem ts' ↔ PublicAfter plant X sig pHist ts'

def publicPreserves (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (Z : Range (TrackedState S I ObsI PubObs) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) (sig : PublicPolicy I PubObs ActI) : Prop :=
  (∀ ts, X.mem ts → plant.on ts.cur (sig ts.pubHist)) ∧
  ∀ Y, PublicNext plant X sig Y → Z Y

/-- Policy-fixed post-fixed operator for `DynamicDecentralizedCompat`.
Notice that `pi` is held coherent across the entire run rather than re-picked from public
observations that an individual agent cannot see. -/
def decentPolicyOp (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (pi : LocalPolicy I ObsI ActI)
    (Z : Range (TrackedState S I ObsI PubObs) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  (∀ ts, X.mem ts → plant.floor ts.cur) ∧
  decentPreserves plant Z X pi ∧
  ∀ a, R X a → obsPreserves (trackedCentralSystem plant) (trackedPubChannel plant) Z X a

theorem decentPolicyOpMono (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (pi : LocalPolicy I ObsI ActI) :
    MonotoneOp (decentPolicyOp plant R pi) := by
  intro P Q hSub X ⟨hFl, ⟨hOn, hNext⟩, hReq⟩
  refine ⟨hFl, ⟨hOn, fun Y hDN => hSub Y (hNext Y hDN)⟩, fun a hR => ?_⟩
  exact obsPreservesMono (trackedCentralSystem plant) (trackedPubChannel plant) hSub X a (hReq a hR)

/-- **Deterministic Local-Policy Dynamic Persistence (`DynamicDecentralizedCompat` / `W_R^decent`):**
Existence of a coherent local-history measurable deterministic policy `pi : LocalPolicy`
sustaining a `Gfp` invariant of `decentPolicyOp plant R pi` at `X`, with required joint rights
`R X a` checked independently (not arbitrary dynamic rectangular permission-family closure). -/
def DynamicDecentralizedCompat (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  ∃ pi : LocalPolicy I ObsI ActI, Gfp (decentPolicyOp plant R pi) X

def publicPolicyOp (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (sig : PublicPolicy I PubObs ActI)
    (Z : Range (TrackedState S I ObsI PubObs) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  (∀ ts, X.mem ts → plant.floor ts.cur) ∧
  publicPreserves plant Z X sig ∧
  ∀ a, R X a → obsPreserves (trackedCentralSystem plant) (trackedPubChannel plant) Z X a

theorem publicPolicyOpMono (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (sig : PublicPolicy I PubObs ActI) :
    MonotoneOp (publicPolicyOp plant R sig) := by
  intro P Q hSub X ⟨hFl, ⟨hOn, hNext⟩, hReq⟩
  refine ⟨hFl, ⟨hOn, fun Y hPN => hSub Y (hNext Y hPN)⟩, fun a hR => ?_⟩
  exact obsPreservesMono (trackedCentralSystem plant) (trackedPubChannel plant) hSub X a (hReq a hR)

def CentralizedStrategyCompat (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  ∃ sig : PublicPolicy I PubObs ActI, Gfp (publicPolicyOp plant R sig) X

/-- Uniformity of a `TrackedState` cell: every state in `X` shares the same public history and
every agent's local history is uniquely determined by that public history. -/
def UniformPublicCell (_plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  (∀ ts₁ ts₂, X.mem ts₁ → X.mem ts₂ → ts₁.pubHist = ts₂.pubHist) ∧
  (∀ ts₁ ts₂ i, X.mem ts₁ → X.mem ts₂ → ts₁.pubHist = ts₂.pubHist → ts₁.hist i = ts₂.hist i)

private theorem decentAfterEqObsAfterPointwise (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs)) (pi : LocalPolicy I ObsI ActI)
    (a : ∀ i, ActI i) (hConst : ∀ ts, X.mem ts → ∀ i, evalPolicy pi ts i = a i)
    (pHist : List PubObs) (ts' : TrackedState S I ObsI PubObs) :
    DecentAfter plant X pi pHist ts' ↔
      ∃ ts, X.mem ts ∧ (trackedCentralSystem plant).next ts a ts' ∧
        (trackedPubChannel plant).report ts a ts' = pHist := by
  constructor
  · rintro ⟨ts, hMem, hStep, hEqTs', hPub⟩
    exact ⟨ts, hMem, ⟨plant.stepExt ts.cur _ a ts'.cur (hConst ts hMem) hStep, hEqTs'⟩, hPub⟩
  · rintro ⟨ts, hMem, ⟨hStep, hEqTs'⟩, hPub⟩
    exact ⟨ts, hMem, plant.stepExt ts.cur a _ ts'.cur (fun i => (hConst ts hMem i).symm) hStep,
      hEqTs', hPub⟩

private theorem obsNextPreservesUniform (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (hRefines : ∀ s t i, plant.pubObs s = plant.pubObs t → plant.obs i s = plant.obs i t)
    {X Y : Range (TrackedState S I ObsI PubObs)} (hUni : UniformPublicCell plant X)
    {a : ∀ i, ActI i}
    (hObs : ObsNext (trackedCentralSystem plant) (trackedPubChannel plant) X a Y) :
    UniformPublicCell plant Y := by
  obtain ⟨_, pHist, hY⟩ := hObs
  constructor
  · intro ts₁ ts₂ h1 h2
    obtain ⟨_, _, _, hP1⟩ := (hY ts₁).mp h1
    obtain ⟨_, _, _, hP2⟩ := (hY ts₂).mp h2
    exact hP1.trans hP2.symm
  · intro ts₁ ts₂ i h1 h2 _
    obtain ⟨p₁, hp₁, ⟨_, hEq1⟩, hPub1⟩ := (hY ts₁).mp h1
    obtain ⟨p₂, hp₂, ⟨_, hEq2⟩, hPub2⟩ := (hY ts₂).mp h2
    have hBothPub : (stepTracked plant p₁ ts₁.cur).pubHist =
        (stepTracked plant p₂ ts₂.cur).pubHist := by
      rw [← hEq1, ← hEq2]
      exact hPub1.trans hPub2.symm
    dsimp [stepTracked] at hBothPub
    have hObsEq := hRefines ts₁.cur ts₂.cur i (List.cons.inj hBothPub).1
    have hHistEq := hUni.2 p₁ p₂ i hp₁ hp₂ (List.cons.inj hBothPub).2
    rw [hEq1, hEq2]
    dsimp [stepTracked]
    rw [hObsEq, hHistEq]

/-- **`W_R^decent ⊆ W_R` (`dynamicDecentralizedImpliesCentralized`):**
Whenever `pubObs` refines each agent's local observation, any `UniformPublicCell` in
`DynamicDecentralizedCompat` (`W_R^decent`) also satisfies centralized `CentralizedCompat` (`W_R`). -/
theorem dynamicDecentralizedImpliesCentralized
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (hRefines : ∀ s t i, plant.pubObs s = plant.pubObs t → plant.obs i s = plant.obs i t)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    {X₀ : Range (TrackedState S I ObsI PubObs)} (hUni₀ : UniformPublicCell plant X₀)
    (hDecent : DynamicDecentralizedCompat plant R X₀) :
    CentralizedCompat plant R X₀ := by
  obtain ⟨pi, hGfpPi⟩ := hDecent
  let K : Range (TrackedState S I ObsI PubObs) → Prop :=
    fun X => UniformPublicCell plant X ∧ Gfp (decentPolicyOp plant R pi) X
  refine gfpGreatest (K := K) (fun X ⟨hUni, hGX⟩ => ?_) X₀ ⟨hUni₀, hGfpPi⟩
  have hUnf := gfpPostfixed (decentPolicyOpMono plant R pi) X hGX
  refine ⟨hUnf.1, ?_, fun a hRa => ?_⟩
  · obtain ⟨hOn, hNext⟩ := hUnf.2.1
    obtain ⟨ts₀, hTs0⟩ := X.witness
    let a : ∀ i, ActI i := evalPolicy pi ts₀
    have hConst : ∀ ts, X.mem ts → ∀ i, evalPolicy pi ts i = a i := by
      intro ts hMem i
      dsimp only [a, evalPolicy]
      rw [hUni.2 ts ts₀ i hMem hTs0 (hUni.1 ts ts₀ hMem hTs0)]
    refine ⟨a, fun ts hMem => plant.onExt ts.cur _ a (hConst ts hMem) (hOn ts hMem),
      fun Y hObs => ?_⟩
    have hUniY := obsNextPreservesUniform plant hRefines hUni hObs
    obtain ⟨_, pHist, hYObs⟩ := hObs
    have hDN : DecentNext plant X pi Y := by
      refine ⟨hOn, pHist, fun ts' => ?_⟩
      exact (hYObs ts').trans (decentAfterEqObsAfterPointwise plant X pi a hConst pHist ts').symm
    exact ⟨hUniY, hNext Y hDN⟩
  · obtain ⟨hOnR, hNextR⟩ := hUnf.2.2 a hRa
    exact ⟨hOnR, fun Y hObs => ⟨obsNextPreservesUniform plant hRefines hUni hObs, hNextR Y hObs⟩⟩

/-- Every `CentralizedStrategyCompat` witness on a uniform public cell implies centralized `W_R`. -/
theorem centralizedStrategyImpliesCentralized
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (hRefines : ∀ s t i, plant.pubObs s = plant.pubObs t → plant.obs i s = plant.obs i t)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    {X₀ : Range (TrackedState S I ObsI PubObs)} (hUni₀ : UniformPublicCell plant X₀)
    (hStrat : CentralizedStrategyCompat plant R X₀) :
    CentralizedCompat plant R X₀ := by
  obtain ⟨sig, hGS⟩ := hStrat
  let K : Range (TrackedState S I ObsI PubObs) → Prop :=
    fun X => UniformPublicCell plant X ∧ Gfp (publicPolicyOp plant R sig) X
  refine gfpGreatest (K := K) (fun X ⟨hUni, hGX⟩ => ?_) X₀ ⟨hUni₀, hGS⟩
  have hUnf := gfpPostfixed (publicPolicyOpMono plant R sig) X hGX
  refine ⟨hUnf.1, ?_, fun a hRa => ?_⟩
  · obtain ⟨hOn, hNext⟩ := hUnf.2.1
    obtain ⟨ts₀, hTs0⟩ := X.witness
    let a : ∀ i, ActI i := sig ts₀.pubHist
    have hConst : ∀ ts, X.mem ts → sig ts.pubHist = a := by
      intro ts hMem
      rw [hUni.1 ts ts₀ hMem hTs0]
    refine ⟨a, fun ts hMem => (hConst ts hMem) ▸ hOn ts hMem, fun Y hObs => ?_⟩
    have hUniY := obsNextPreservesUniform plant hRefines hUni hObs
    obtain ⟨_, pHist, hYObs⟩ := hObs
    have hPN : PublicNext plant X sig Y := by
      refine ⟨hOn, pHist, fun ts' => ?_⟩
      constructor
      · intro hMem'
        obtain ⟨ts, hMem, ⟨hSt, hEq⟩, hP⟩ := (hYObs ts').mp hMem'
        exact ⟨ts, hMem, (hConst ts hMem) ▸ hSt, hEq, hP⟩
      · rintro ⟨ts, hMem, hSt, hEq, hP⟩
        exact (hYObs ts').mpr ⟨ts, hMem, ⟨(hConst ts hMem) ▸ hSt, hEq⟩, hP⟩
    exact ⟨hUniY, hNext Y hPN⟩
  · obtain ⟨hOnR, hNextR⟩ := hUnf.2.2 a hRa
    exact ⟨hOnR, fun Y hObs => ⟨obsNextPreservesUniform plant hRefines hUni hObs, hNextR Y hObs⟩⟩

/-- **`commonObsDynamicDecentralizedIffCentralizedStrategy`:**
Under shared common observation (`∀ i s, plant.obs i s = plant.pubObs s`), on any cell where
local histories match public history, `DynamicDecentralizedCompat` (`W_R^decent`) is
constructively equivalent to `CentralizedStrategyCompat`. (Passing from `CentralizedStrategyCompat`
to range-uniform `CentralizedCompat` / `W_R` additionally requires `UniformPublicCell plant X₀`,
see `commonObsUniformDynamicDecentralizedImpliesCentralized` below.) -/
theorem commonObsDynamicDecentralizedIffCentralizedStrategy
    {Act : I → Type v} (plant : MultiAgentPlant S I Act (fun _ => PubObs) PubObs)
    (hCommon : ∀ i s, plant.obs i s = plant.pubObs s)
    (R : Range (TrackedState S I (fun _ => PubObs) PubObs) → (∀ i, Act i) → Prop)
    {X₀ : Range (TrackedState S I (fun _ => PubObs) PubObs)}
    (hMatch₀ : ∀ ts, X₀.mem ts → ∀ i, ts.hist i = ts.pubHist) :
    DynamicDecentralizedCompat plant R X₀ ↔ CentralizedStrategyCompat plant R X₀ := by
  constructor
  · rintro ⟨pi, hGPi⟩
    let sig : PublicPolicy I PubObs Act := fun pHist i => pi i pHist
    let K : Range (TrackedState S I (fun _ => PubObs) PubObs) → Prop :=
      fun X => (∀ ts, X.mem ts → ∀ i, ts.hist i = ts.pubHist) ∧ Gfp (decentPolicyOp plant R pi) X
    refine ⟨sig, gfpGreatest (K := K) (fun X ⟨hMatch, hGX⟩ => ?_) X₀ ⟨hMatch₀, hGPi⟩⟩
    have hUnf := gfpPostfixed (decentPolicyOpMono plant R pi) X hGX
    refine ⟨hUnf.1, ?_, fun a hRa => ?_⟩
    · obtain ⟨hOn, hNext⟩ := hUnf.2.1
      have hPolEq : ∀ ts, X.mem ts → ∀ i, sig ts.pubHist i = evalPolicy pi ts i := by
        intro ts hMem i
        dsimp [sig, evalPolicy]
        rw [hMatch ts hMem i]
      refine ⟨fun ts hMem => plant.onExt ts.cur _ _ (fun i => (hPolEq ts hMem i).symm) (hOn ts hMem),
        fun Y hPN => ?_⟩
      obtain ⟨_, pHist, hYPN⟩ := hPN
      have hDN : DecentNext plant X pi Y := by
        refine ⟨hOn, pHist, fun ts' => ?_⟩
        constructor
        · intro hMem'
          obtain ⟨ts, hMem, hSt, hEq, hP⟩ := (hYPN ts').mp hMem'
          exact ⟨ts, hMem, plant.stepExt ts.cur _ _ ts'.cur (hPolEq ts hMem) hSt, hEq, hP⟩
        · rintro ⟨ts, hMem, hSt, hEq, hP⟩
          exact (hYPN ts').mpr ⟨ts, hMem,
            plant.stepExt ts.cur _ _ ts'.cur (fun i => (hPolEq ts hMem i).symm) hSt, hEq, hP⟩
      refine ⟨?_, hNext Y hDN⟩
      intro ts' hMem' i
      obtain ⟨ts, hMem, _, hEq, _⟩ := (hYPN ts').mp hMem'
      rw [hEq]
      dsimp [stepTracked]
      rw [hCommon i ts'.cur, hMatch ts hMem i]
    · obtain ⟨hOnR, hNextR⟩ := hUnf.2.2 a hRa
      refine ⟨hOnR, fun Y hObs => ?_⟩
      have hNextY := hNextR Y hObs
      obtain ⟨_, pHist, hYObs⟩ := hObs
      refine ⟨?_, hNextY⟩
      intro ts' hMem' i
      obtain ⟨ts, hMem, ⟨_, hEq⟩, _⟩ := (hYObs ts').mp hMem'
      rw [hEq]
      dsimp [stepTracked]
      rw [hCommon i ts'.cur, hMatch ts hMem i]
  · rintro ⟨sig, hGSig⟩
    let pi : LocalPolicy I (fun _ => PubObs) Act := fun i h => sig h i
    let K : Range (TrackedState S I (fun _ => PubObs) PubObs) → Prop :=
      fun X => (∀ ts, X.mem ts → ∀ i, ts.hist i = ts.pubHist) ∧ Gfp (publicPolicyOp plant R sig) X
    refine ⟨pi, gfpGreatest (K := K) (fun X ⟨hMatch, hGX⟩ => ?_) X₀ ⟨hMatch₀, hGSig⟩⟩
    have hUnf := gfpPostfixed (publicPolicyOpMono plant R sig) X hGX
    refine ⟨hUnf.1, ?_, fun a hRa => ?_⟩
    · obtain ⟨hOn, hNext⟩ := hUnf.2.1
      have hPolEq : ∀ ts, X.mem ts → ∀ i, evalPolicy pi ts i = sig ts.pubHist i := by
        intro ts hMem i
        dsimp [pi, evalPolicy]
        rw [hMatch ts hMem i]
      refine ⟨fun ts hMem => plant.onExt ts.cur _ _ (fun i => (hPolEq ts hMem i).symm) (hOn ts hMem),
        fun Y hDN => ?_⟩
      obtain ⟨_, pHist, hYDN⟩ := hDN
      have hPN : PublicNext plant X sig Y := by
        refine ⟨hOn, pHist, fun ts' => ?_⟩
        constructor
        · intro hMem'
          obtain ⟨ts, hMem, hSt, hEq, hP⟩ := (hYDN ts').mp hMem'
          exact ⟨ts, hMem, plant.stepExt ts.cur _ _ ts'.cur (hPolEq ts hMem) hSt, hEq, hP⟩
        · rintro ⟨ts, hMem, hSt, hEq, hP⟩
          exact (hYDN ts').mpr ⟨ts, hMem,
            plant.stepExt ts.cur _ _ ts'.cur (fun i => (hPolEq ts hMem i).symm) hSt, hEq, hP⟩
      refine ⟨?_, hNext Y hPN⟩
      intro ts' hMem' i
      obtain ⟨ts, hMem, _, hEq, _⟩ := (hYDN ts').mp hMem'
      rw [hEq]
      dsimp [stepTracked]
      rw [hCommon i ts'.cur, hMatch ts hMem i]
    · obtain ⟨hOnR, hNextR⟩ := hUnf.2.2 a hRa
      refine ⟨hOnR, fun Y hObs => ?_⟩
      have hNextY := hNextR Y hObs
      obtain ⟨_, pHist, hYObs⟩ := hObs
      refine ⟨?_, hNextY⟩
      intro ts' hMem' i
      obtain ⟨ts, hMem, ⟨_, hEq⟩, _⟩ := (hYObs ts').mp hMem'
      rw [hEq]
      dsimp [stepTracked]
      rw [hCommon i ts'.cur, hMatch ts hMem i]

/-- Under common observation AND initial public uniformity (`UniformPublicCell plant X₀`),
`DynamicDecentralizedCompat` implies centralized range-uniform `CentralizedCompat` (`W_R`). -/
theorem commonObsUniformDynamicDecentralizedImpliesCentralized
    {Act : I → Type v} (plant : MultiAgentPlant S I Act (fun _ => PubObs) PubObs)
    (hCommon : ∀ i s, plant.obs i s = plant.pubObs s)
    (R : Range (TrackedState S I (fun _ => PubObs) PubObs) → (∀ i, Act i) → Prop)
    {X₀ : Range (TrackedState S I (fun _ => PubObs) PubObs)}
    (hUni₀ : UniformPublicCell plant X₀)
    (hMatch₀ : ∀ ts, X₀.mem ts → ∀ i, ts.hist i = ts.pubHist)
    (hDecent : DynamicDecentralizedCompat plant R X₀) :
    CentralizedCompat plant R X₀ :=
  centralizedStrategyImpliesCentralized plant
    (fun s t i hPub => (hCommon i s).trans (hPub.trans (hCommon i t).symm))
    R hUni₀ ((commonObsDynamicDecentralizedIffCentralizedStrategy plant hCommon R hMatch₀).mp hDecent)

end Compatibility

/-! ## 3. Three-Way Separation: `W_R` ∧ `StaticRectStep0` ∧ `¬ W_R^decent` -/

inductive SepState where
  | left0 | right0 | left1 | right1 | bad

inductive SepAgent where
  | a0 | a1

def sepObs0 : SepState → Bool
  | .left0 => false
  | .right0 => false
  | .left1 => false
  | .right1 => true
  | .bad => false

def sepObs1 (_ : SepState) : Bool := false

def sepPubObs : SepState → Nat
  | .left0 => 0
  | .right0 => 0
  | .left1 => 1
  | .right1 => 2
  | .bad => 3

def sepStep (s : SepState) (a : ∀ _ : SepAgent, Bool) (t : SepState) : Prop :=
  match s with
  | .left0 => t = .left1
  | .right0 => t = .right1
  | .left1 => t = if (!(a .a0) && !(a .a1)) then .left1 else .bad
  | .right1 => t = if ((a .a0) && (a .a1)) then .right1 else .bad
  | .bad => t = .bad

def sepPlant : MultiAgentPlant SepState SepAgent (fun _ => Bool) (fun _ => Bool) Nat where
  agentWitness := .a0
  actWitness _ := false
  floor s := match s with
    | .left0 => True
    | .right0 => True
    | .left1 => True
    | .right1 => True
    | .bad => False
  on _ _ := True
  step := sepStep
  onSerial s a _ := by
    cases s with
    | left0 => exact ⟨.left1, rfl⟩
    | right0 => exact ⟨.right1, rfl⟩
    | left1 => exact ⟨_, rfl⟩
    | right1 => exact ⟨_, rfl⟩
    | bad => exact ⟨.bad, rfl⟩
  onExt _ _ _ _ h := h
  stepExt s a b t hExt hSt := by
    cases s with
    | left0 => exact hSt
    | right0 => exact hSt
    | left1 =>
      dsimp [sepStep] at hSt ⊢
      rw [← hExt .a0, ← hExt .a1]
      exact hSt
    | right1 =>
      dsimp [sepStep] at hSt ⊢
      rw [← hExt .a0, ← hExt .a1]
      exact hSt
    | bad => exact hSt
  obs
    | .a0 => sepObs0
    | .a1 => sepObs1
  pubObs := sepPubObs

def sepStartCell : Range (TrackedState SepState SepAgent (fun _ => Bool) Nat) where
  mem ts := ts = initTracked sepPlant .left0 ∨ ts = initTracked sepPlant .right0
  witness := ⟨initTracked sepPlant .left0, Or.inl rfl⟩

/-- Step-0 static rectangular compatibility holds trivially at `sepStartCell`:
any constant joint action keeps all step-0 successors inside `floor`. -/
def StaticRectStep0 : Prop :=
  ∃ a : ∀ _ : SepAgent, Bool,
    ∀ ts, sepStartCell.mem ts → ∀ t, sepPlant.step ts.cur a t → sepPlant.floor t

/-- **Sharp Three-Way Separation (`centralizedAndStaticRectSeparateFromDynamicDecent`):**
At `sepStartCell`:
1. Centralized `CentralizedCompat sepPlant ∅ sepStartCell` (`W_R`) HOLDS;
2. Step-0 static rectangular compatibility `StaticRectStep0` HOLDS;
3. Yet **`DynamicDecentralizedCompat sepPlant ∅ sepStartCell` (`W_R^decent`) FAILS** constructively,
   because Agent `a1` receives identical local history `[false, false]` on both `.left1` and
   `.right1`, making any joint coordination across step 1 impossible! -/
theorem centralizedAndStaticRectSeparateFromDynamicDecent :
    CentralizedCompat sepPlant (fun _ _ => False) sepStartCell ∧
    StaticRectStep0 ∧
    ¬ DynamicDecentralizedCompat sepPlant (fun _ _ => False) sepStartCell := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Centralized W_R holds using public channel [1, 0] vs [2, 0]
    let Reg : Range (TrackedState SepState SepAgent (fun _ => Bool) Nat) → Prop := fun X =>
      (∀ ts, X.mem ts → ts.cur = .left0 ∨ ts.cur = .right0) ∨
      (∀ ts, X.mem ts → ts.cur = .left1) ∨
      (∀ ts, X.mem ts → ts.cur = .right1)
    refine gfpGreatest (K := Reg) (fun X hX => ?_) sepStartCell ?_
    · rcases hX with h0 | hL | hR
      · refine ⟨fun ts h => ?_, ⟨fun _ => false, fun _ _ => trivial, fun Y hObs => ?_⟩,
          fun _ hF => False.elim hF⟩
        · dsimp [trackedCentralSystem, sepPlant]
          cases h0 ts h with
          | inl hl => rw [hl]; trivial
          | inr hr => rw [hr]; trivial
        · obtain ⟨_, pHist, hYObs⟩ := hObs
          obtain ⟨ts0, hTs0⟩ := Y.witness
          obtain ⟨p0, hp0, ⟨hSt0, hEq0⟩, hP0⟩ := (hYObs ts0).mp hTs0
          cases h0 p0 hp0 with
          | inl hl =>
            refine Or.inr (Or.inl fun u hu => ?_)
            obtain ⟨u0, hu0, ⟨huSt, huEq⟩, huP⟩ := (hYObs u).mp hu
            have hPubEq : u.pubHist = ts0.pubHist := huP.trans hP0.symm
            rw [hEq0, huEq] at hPubEq
            dsimp [stepTracked] at hPubEq
            have hHead := (List.cons.inj hPubEq).1
            rw [hl] at hSt0
            dsimp [trackedCentralSystem, sepPlant, sepStep] at hSt0
            rw [hSt0] at hHead
            cases h0 u0 hu0 with
            | inl hul =>
              rw [hul] at huSt
              exact huSt
            | inr hur =>
              rw [hur] at huSt
              dsimp [trackedCentralSystem, sepPlant, sepStep] at huSt
              rw [huSt] at hHead
              exact False.elim (Nat.noConfusion (Nat.succ.inj hHead))
          | inr hr =>
            refine Or.inr (Or.inr fun u hu => ?_)
            obtain ⟨u0, hu0, ⟨huSt, huEq⟩, huP⟩ := (hYObs u).mp hu
            have hPubEq : u.pubHist = ts0.pubHist := huP.trans hP0.symm
            rw [hEq0, huEq] at hPubEq
            dsimp [stepTracked] at hPubEq
            have hHead := (List.cons.inj hPubEq).1
            rw [hr] at hSt0
            dsimp [trackedCentralSystem, sepPlant, sepStep] at hSt0
            rw [hSt0] at hHead
            cases h0 u0 hu0 with
            | inl hul =>
              rw [hul] at huSt
              dsimp [trackedCentralSystem, sepPlant, sepStep] at huSt
              rw [huSt] at hHead
              exact False.elim (Nat.noConfusion (Nat.succ.inj hHead))
            | inr hur =>
              rw [hur] at huSt
              exact huSt
      · refine ⟨fun ts h => by
            dsimp [trackedCentralSystem, sepPlant]
            rw [hL ts h]; trivial,
          ⟨fun _ => false, fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ => Or.inr (Or.inl fun u hu => ?_)⟩,
          fun _ hF => False.elim hF⟩
        obtain ⟨u0, hu0, ⟨huSt, _⟩, _⟩ := (hYObs u).mp hu
        rw [hL u0 hu0] at huSt
        exact huSt
      · refine ⟨fun ts h => by
            dsimp [trackedCentralSystem, sepPlant]
            rw [hR ts h]; trivial,
          ⟨fun _ => true, fun _ _ => trivial, fun Y ⟨_, _, hYObs⟩ => Or.inr (Or.inr fun u hu => ?_)⟩,
          fun _ hF => False.elim hF⟩
        obtain ⟨u0, hu0, ⟨huSt, _⟩, _⟩ := (hYObs u).mp hu
        rw [hR u0 hu0] at huSt
        exact huSt
    · exact Or.inl fun ts h => h.elim
        (fun heq => Or.inl (by rw [heq]; rfl))
        (fun heq => Or.inr (by rw [heq]; rfl))
  · refine ⟨fun _ => false, fun ts hMem t hSt => ?_⟩
    rcases hMem with rfl | rfl <;> exact (by cases hSt; trivial)
  · -- 3. Dynamic Decentralized Compat fails constructively on [false, false]
    rintro ⟨pi, hGfp⟩
    have hUnf0 := gfpPostfixed (decentPolicyOpMono sepPlant (fun _ _ => False) pi) sepStartCell hGfp
    obtain ⟨hOn0, hNext0⟩ := hUnf0.2.1
    let ts0L := initTracked sepPlant .left0
    let tsL1 := stepTracked sepPlant ts0L .left1
    let YL : Range (TrackedState SepState SepAgent (fun _ => Bool) Nat) :=
      ⟨DecentAfter sepPlant sepStartCell pi tsL1.pubHist,
        ⟨tsL1, ts0L, Or.inl rfl, rfl, rfl, rfl⟩⟩
    have hDNL : DecentNext sepPlant sepStartCell pi YL :=
      ⟨hOn0, tsL1.pubHist, fun _ => Iff.rfl⟩
    have hGYL := hNext0 YL hDNL
    have hMemL1 : YL.mem tsL1 := ⟨ts0L, Or.inl rfl, rfl, rfl, rfl⟩
    let ts0R := initTracked sepPlant .right0
    let tsR1 := stepTracked sepPlant ts0R .right1
    let YR : Range (TrackedState SepState SepAgent (fun _ => Bool) Nat) :=
      ⟨DecentAfter sepPlant sepStartCell pi tsR1.pubHist,
        ⟨tsR1, ts0R, Or.inr rfl, rfl, rfl, rfl⟩⟩
    have hDNR : DecentNext sepPlant sepStartCell pi YR :=
      ⟨hOn0, tsR1.pubHist, fun _ => Iff.rfl⟩
    have hGYR := hNext0 YR hDNR
    have hMemR1 : YR.mem tsR1 := ⟨ts0R, Or.inr rfl, rfl, rfl, rfl⟩
    have hEqHist : tsL1.hist .a1 = [false, false] := rfl
    have hEqHistR : tsR1.hist .a1 = [false, false] := rfl
    cases hAct : pi .a1 [false, false] with
    | true =>
      have hUnfL := gfpPostfixed (decentPolicyOpMono sepPlant (fun _ _ => False) pi) YL hGYL
      obtain ⟨hOnL, hNextL⟩ := hUnfL.2.1
      have hEvalA1 : evalPolicy pi tsL1 .a1 = true := by
        unfold evalPolicy
        rw [hEqHist, hAct]
      let nextL := if (!(evalPolicy pi tsL1 .a0) && !(evalPolicy pi tsL1 .a1)) then SepState.left1 else .bad
      have hStepL : sepPlant.step tsL1.cur (evalPolicy pi tsL1) nextL := rfl
      let tsL2 := stepTracked sepPlant tsL1 nextL
      let Y2 : Range (TrackedState SepState SepAgent (fun _ => Bool) Nat) :=
        ⟨DecentAfter sepPlant YL pi tsL2.pubHist, ⟨tsL2, tsL1, hMemL1, hStepL, rfl, rfl⟩⟩
      have hGY2 := hNextL Y2 ⟨hOnL, tsL2.pubHist, fun _ => Iff.rfl⟩
      have hFl2 := (gfpPostfixed (decentPolicyOpMono sepPlant (fun _ _ => False) pi) Y2 hGY2).1
      have hFloorBad := hFl2 tsL2 ⟨tsL1, hMemL1, hStepL, rfl, rfl⟩
      dsimp [sepPlant, tsL2, stepTracked, nextL] at hFloorBad
      rw [hEvalA1] at hFloorBad
      cases hA0 : evalPolicy pi tsL1 .a0 <;> rw [hA0] at hFloorBad <;> exact hFloorBad
    | false =>
      have hUnfR := gfpPostfixed (decentPolicyOpMono sepPlant (fun _ _ => False) pi) YR hGYR
      obtain ⟨hOnR, hNextR⟩ := hUnfR.2.1
      have hEvalA1 : evalPolicy pi tsR1 .a1 = false := by
        unfold evalPolicy
        rw [hEqHistR, hAct]
      let nextR := if ((evalPolicy pi tsR1 .a0) && (evalPolicy pi tsR1 .a1)) then SepState.right1 else .bad
      have hStepR : sepPlant.step tsR1.cur (evalPolicy pi tsR1) nextR := rfl
      let tsR2 := stepTracked sepPlant tsR1 nextR
      let Y2 : Range (TrackedState SepState SepAgent (fun _ => Bool) Nat) :=
        ⟨DecentAfter sepPlant YR pi tsR2.pubHist, ⟨tsR2, tsR1, hMemR1, hStepR, rfl, rfl⟩⟩
      have hGY2 := hNextR Y2 ⟨hOnR, tsR2.pubHist, fun _ => Iff.rfl⟩
      have hFl2 := (gfpPostfixed (decentPolicyOpMono sepPlant (fun _ _ => False) pi) Y2 hGY2).1
      have hFloorBad := hFl2 tsR2 ⟨tsR1, hMemR1, hStepR, rfl, rfl⟩
      dsimp [sepPlant, tsR2, stepTracked, nextR] at hFloorBad
      rw [hEvalA1] at hFloorBad
      cases hA0 : evalPolicy pi tsR1 .a0 <;> rw [hA0] at hFloorBad <;> exact hFloorBad

end Dao.Alignment.DecentralizedPersistence
