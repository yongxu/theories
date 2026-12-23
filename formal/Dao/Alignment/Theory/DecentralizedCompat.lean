import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Handoff
import Dao.Alignment.Theory.CompatCore


set_option genInjectivity false

/-!
# Dynamic Decentralized Persistent Compatibility (`Dao.Alignment.Theory.DecentralizedCompat`)

**Proved inside this model:**
Multi-agent tracked histories, local-history measurable policies, dynamic decentralized
compatibility `W_R^decent` vs centralized `W_R`, 3-way separation, dynamic `W_R^rect`, and
cell-level hierarchy bridges.

**Main theorem.** `dynamicDecentralizedImpliesCentralized`: suppose the public reading determines
each agent's own reading, and all states of the starting cell share one public history and the same
local histories. If one fixed policy per agent, using only its own history, keeps the plant safe
with the required joint actions allowed, then central control from the public history does too.
`centralizedAndStaticRectSeparateFromDynamicDecent`: in one finite plant with no required actions,
central control works from a two-state starting cell, but no choice of local policies does.

**External assumptions & scope (`DE-30`):**
Finite/discrete tracked-history model without probabilistic mixing or continuous dynamics.

**Contract:** `#[]` strict `Init`-only (`Tier 1 Spine`).
-/

namespace Dao.Alignment.Theory.DecentralizedCompat

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Handoff
open Dao.Alignment.Theory.CompatCore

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
matches the structure of `CompatCore.ObsNext`. -/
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

/-- **Separation in one finite plant (`centralizedAndStaticRectSeparateFromDynamicDecent`):**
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

/-! ## 4. Dynamic General Rectangular Permission-Family Closure (`W_R^rect`) -/

section DynamicRect

variable {S : Type u} {I : Type w} {ActI : I → Type v} {ObsI : I → Type y} {PubObs : Type z}

/-- Decentralized observation-history-local permission family `Perm i (hist i) (a i)`. -/
abbrev LocalPerm (I : Type w) (ObsI : I → Type y) (ActI : I → Type v) :=
  ∀ i : I, List (ObsI i) → ActI i → Prop

/-- Public-history permission family `PPerm i pubHist (a i)`. -/
abbrev PubPerm (I : Type w) (PubObs : Type z) (ActI : I → Type v) :=
  ∀ i : I, List PubObs → ActI i → Prop

def ProdLocalPerm (Perm : LocalPerm I ObsI ActI)
    (ts : TrackedState S I ObsI PubObs) (a : ∀ i, ActI i) : Prop :=
  ∀ i : I, Perm i (ts.hist i) (a i)

def ProdPubPerm (PPerm : PubPerm I PubObs ActI)
    (ts : TrackedState S I ObsI PubObs) (a : ∀ i, ActI i) : Prop :=
  ∀ i : I, PPerm i ts.pubHist (a i)

/-- Constructive nonblocking witness inside `Perm` (avoids `Classical.choice` across `I`). -/
def PolicyInPerm (pi : LocalPolicy I ObsI ActI) (Perm : LocalPerm I ObsI ActI) : Prop :=
  ∀ i h, Perm i h (pi i h)

def PubPolicyInPerm (sig : PublicPolicy I PubObs ActI) (PPerm : PubPerm I PubObs ActI) : Prop :=
  ∀ pHist i, PPerm i pHist (sig pHist i)

theorem evalPolicyInProdPerm {pi : LocalPolicy I ObsI ActI}
    {Perm : LocalPerm I ObsI ActI} (hIn : PolicyInPerm pi Perm)
    (ts : TrackedState S I ObsI PubObs) :
    ProdLocalPerm Perm ts (evalPolicy pi ts) :=
  fun i => hIn i (ts.hist i)

private theorem pubPolicyInProdPubPerm {sig : PublicPolicy I PubObs ActI}
    {PPerm : PubPerm I PubObs ActI} (hIn : PubPolicyInPerm sig PPerm)
    (ts : TrackedState S I ObsI PubObs) :
    ProdPubPerm PPerm ts (sig ts.pubHist) :=
  fun i => hIn ts.pubHist i

/-- Observable local-history rectangular hull `RectOn U D` restricted to inductive invariant `U`
containing `X₀`: every cross-agent combination matching `U × D` coordinatewise on `(ts.hist i, a i)`. -/
def RectOn (U : TrackedState S I ObsI PubObs → Prop)
    (D : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (ts : TrackedState S I ObsI PubObs) (a : ∀ i, ActI i) : Prop :=
  ∀ i : I, ∃ ts' a', U ts' ∧ D ts' a' ∧ ts'.hist i = ts.hist i ∧ a' i = a i

def rectStateOp (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (Perm : LocalPerm I ObsI ActI)
    (Z : TrackedState S I ObsI PubObs → Prop)
    (ts : TrackedState S I ObsI PubObs) : Prop :=
  plant.floor ts.cur ∧
  (∀ a, R_st ts a → ProdLocalPerm Perm ts a) ∧
  (∀ a, ProdLocalPerm Perm ts a →
    plant.on ts.cur a ∧ ∀ t, plant.step ts.cur a t → Z (stepTracked plant ts t))

theorem rectStateOpMono (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (Perm : LocalPerm I ObsI ActI) :
    MonotoneOp (rectStateOp plant R_st Perm) := by
  intro P Q hSub ts ⟨hFl, hReq, hPerm⟩
  refine ⟨hFl, hReq, fun a hProd => ?_⟩
  obtain ⟨hOn, hStep⟩ := hPerm a hProd
  exact ⟨hOn, fun t ht => hSub _ (hStep t ht)⟩

/-- State-history-level dynamic rectangular permission compatibility (`#[]` constructive):
fixes `(Perm, pi)` outside `Gfp`, ensuring nonblocking and full cross-product safety. -/
def DynamicStateRectCompat (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X₀ : Range (TrackedState S I ObsI PubObs)) : Prop :=
  ∃ (Perm : LocalPerm I ObsI ActI) (pi : LocalPolicy I ObsI ActI),
    PolicyInPerm pi Perm ∧
    ∀ ts, X₀.mem ts → Gfp (rectStateOp plant R_st Perm) ts

/-- **Exact Constructive Dynamic Rectangular Factorization (`dynamicStateRectCompatibilityIff`, `#[]`):**
`DynamicStateRectCompat plant R_st X₀` holds iff there exist an inductive invariant `U` containing `X₀`
inside `floor`, a joint relation `D`, and a witness policy `pi` inside `D` covering `R_st` on `U`
such that `U` is closed under the restricted dynamic rectangular hull `RectOn U D`. -/
theorem dynamicStateRectCompatibilityIff
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X₀ : Range (TrackedState S I ObsI PubObs)) :
    DynamicStateRectCompat plant R_st X₀ ↔
      ∃ (U : TrackedState S I ObsI PubObs → Prop)
        (D : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
        (pi : LocalPolicy I ObsI ActI),
        (∀ ts, X₀.mem ts → U ts) ∧
        (∀ ts, U ts → plant.floor ts.cur) ∧
        (∀ ts, U ts → D ts (evalPolicy pi ts)) ∧
        (∀ ts a, U ts → R_st ts a → D ts a) ∧
        (∀ ts a, U ts → RectOn U D ts a →
          plant.on ts.cur a ∧ ∀ t, plant.step ts.cur a t → U (stepTracked plant ts t)) := by
  constructor
  · rintro ⟨Perm, pi, hInPerm, hStart⟩
    let U : TrackedState S I ObsI PubObs → Prop := fun ts => Gfp (rectStateOp plant R_st Perm) ts
    refine ⟨U, ProdLocalPerm Perm, pi, hStart, ?_, ?_, ?_, ?_⟩
    · intro ts hU
      exact (gfpPostfixed (rectStateOpMono plant R_st Perm) ts hU).1
    · intro ts _
      exact evalPolicyInProdPerm hInPerm ts
    · intro ts a hU hRa
      exact (gfpPostfixed (rectStateOpMono plant R_st Perm) ts hU).2.1 a hRa
    · intro ts a hU hRect
      have hProd : ProdLocalPerm Perm ts a := by
        intro i
        obtain ⟨ts', a', _, hD', hHist, hAct⟩ := hRect i
        exact hHist ▸ hAct ▸ hD' i
      exact (gfpPostfixed (rectStateOpMono plant R_st Perm) ts hU).2.2 a hProd
  · rintro ⟨U, D, pi, hInit, hFl, hPiD, hRD, hClosed⟩
    let Perm : LocalPerm I ObsI ActI :=
      fun i h ai => (∃ ts' a', U ts' ∧ D ts' a' ∧ ts'.hist i = h ∧ a' i = ai) ∨ ai = pi i h
    refine ⟨Perm, pi, fun _ _ => Or.inr rfl, fun ts hMem => ?_⟩
    refine gfpGreatest (K := U) (fun u hu => ?_) ts (hInit ts hMem)
    refine ⟨hFl u hu, fun a hRu => ?_, fun a hProd => ?_⟩
    · intro i
      exact Or.inl ⟨u, a, hu, hRD u a hu hRu, rfl, rfl⟩
    · have hRect : RectOn U D u a := by
        intro i
        rcases hProd i with ⟨ts', a', hU', hD', hHist, hAct⟩ | hEq
        · exact ⟨ts', a', hU', hD', hHist, hAct⟩
        · exact ⟨u, evalPolicy pi u, hu, hPiD u hu, rfl, hEq.symm⟩
      exact hClosed u a hu hRect

/-! ## 5. Cell-Level Dynamic `W_R^rect` & Hierarchy Bridges -/

def PermAfter (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs)) (Perm : LocalPerm I ObsI ActI)
    (pHist : List PubObs) (ts' : TrackedState S I ObsI PubObs) : Prop :=
  ∃ ts a, X.mem ts ∧
    ProdLocalPerm Perm ts a ∧
    plant.step ts.cur a ts'.cur ∧
    ts' = stepTracked plant ts ts'.cur ∧
    ts'.pubHist = pHist

def PermNext (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs)) (Perm : LocalPerm I ObsI ActI)
    (Y : Range (TrackedState S I ObsI PubObs)) : Prop :=
  (∀ ts a, X.mem ts → ProdLocalPerm Perm ts a → plant.on ts.cur a) ∧
  ∃ pHist : List PubObs, ∀ ts', Y.mem ts' ↔ PermAfter plant X Perm pHist ts'

def rectPermOp (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (Perm : LocalPerm I ObsI ActI)
    (Z : Range (TrackedState S I ObsI PubObs) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  (∀ ts, X.mem ts → plant.floor ts.cur) ∧
  (∀ ts a, X.mem ts → ProdLocalPerm Perm ts a → plant.on ts.cur a) ∧
  (∀ a, R X a → ∀ ts, X.mem ts → ProdLocalPerm Perm ts a) ∧
  (∀ Y, PermNext plant X Perm Y → Z Y) ∧
  (∀ σ : LocalPolicy I ObsI ActI, PolicyInPerm σ Perm → decentPreserves plant Z X σ) ∧
  (∀ a, (∀ ts, X.mem ts → ProdLocalPerm Perm ts a) →
    obsPreserves (trackedCentralSystem plant) (trackedPubChannel plant) Z X a)

theorem rectPermOpMono (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (Perm : LocalPerm I ObsI ActI) :
    MonotoneOp (rectPermOp plant R Perm) := by
  intro P Q hSub X ⟨hFl, hOn, hReq, hPN, hDec, hObs⟩
  refine ⟨hFl, hOn, hReq, fun Y hP => hSub Y (hPN Y hP), fun σ hIn => ?_, fun a hAll => ?_⟩
  · exact ⟨(hDec σ hIn).1, fun Y hDN => hSub Y ((hDec σ hIn).2 Y hDN)⟩
  · exact obsPreservesMono (trackedCentralSystem plant) (trackedPubChannel plant) hSub X a (hObs a hAll)

/-- **Cell-Level Dynamic Rectangular Compatibility (`DynamicRectCompat` / `W_R^rect`):**
A single decentralized permission family `Perm` and witness policy `PolicyInPerm pi Perm` fixed
outside `Gfp` sustain all admissible joint actions, all required cell rights `R`, all member
policies `σ ∈ Perm`, and all full-cell admissible observations across arbitrary depths. -/
def DynamicRectCompat (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  ∃ (Perm : LocalPerm I ObsI ActI) (pi : LocalPolicy I ObsI ActI),
    PolicyInPerm pi Perm ∧ Gfp (rectPermOp plant R Perm) X

def PubPermAfter (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs)) (PPerm : PubPerm I PubObs ActI)
    (pHist : List PubObs) (ts' : TrackedState S I ObsI PubObs) : Prop :=
  ∃ ts a, X.mem ts ∧
    ProdPubPerm PPerm ts a ∧
    plant.step ts.cur a ts'.cur ∧
    ts' = stepTracked plant ts ts'.cur ∧
    ts'.pubHist = pHist

def PubPermNext (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (X : Range (TrackedState S I ObsI PubObs)) (PPerm : PubPerm I PubObs ActI)
    (Y : Range (TrackedState S I ObsI PubObs)) : Prop :=
  (∀ ts a, X.mem ts → ProdPubPerm PPerm ts a → plant.on ts.cur a) ∧
  ∃ pHist : List PubObs, ∀ ts', Y.mem ts' ↔ PubPermAfter plant X PPerm pHist ts'

def pubRectPermOp (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (PPerm : PubPerm I PubObs ActI)
    (Z : Range (TrackedState S I ObsI PubObs) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  (∀ ts, X.mem ts → plant.floor ts.cur) ∧
  (∀ ts a, X.mem ts → ProdPubPerm PPerm ts a → plant.on ts.cur a) ∧
  (∀ a, R X a → ∀ ts, X.mem ts → ProdPubPerm PPerm ts a) ∧
  (∀ Y, PubPermNext plant X PPerm Y → Z Y) ∧
  (∀ τ : PublicPolicy I PubObs ActI, PubPolicyInPerm τ PPerm → publicPreserves plant Z X τ) ∧
  (∀ a, (∀ ts, X.mem ts → ProdPubPerm PPerm ts a) →
    obsPreserves (trackedCentralSystem plant) (trackedPubChannel plant) Z X a)

theorem pubRectPermOpMono (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (PPerm : PubPerm I PubObs ActI) :
    MonotoneOp (pubRectPermOp plant R PPerm) := by
  intro P Q hSub X ⟨hFl, hOn, hReq, hPN, hPub, hObs⟩
  refine ⟨hFl, hOn, hReq, fun Y hP => hSub Y (hPN Y hP), fun τ hIn => ?_, fun a hAll => ?_⟩
  · exact ⟨(hPub τ hIn).1, fun Y hPN => hSub Y ((hPub τ hIn).2 Y hPN)⟩
  · exact obsPreservesMono (trackedCentralSystem plant) (trackedPubChannel plant) hSub X a (hObs a hAll)

def PublicRectCompat (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) : Prop :=
  ∃ (PPerm : PubPerm I PubObs ActI) (sig : PublicPolicy I PubObs ActI),
    PubPolicyInPerm sig PPerm ∧ Gfp (pubRectPermOp plant R PPerm) X

/-- Lifts state-history rights `R_st` to cell-level rights unanimously across `X`. -/
def liftUnivRights (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X : Range (TrackedState S I ObsI PubObs)) (a : ∀ i, ActI i) : Prop :=
  ∀ ts, X.mem ts → R_st ts a

/-- **`W_R^rect ⊆ W_R^decent` (`dynamicRectImpliesDynamicDecentralized`, `#[]`):** -/
theorem dynamicRectImpliesDynamicDecentralized
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    {X₀ : Range (TrackedState S I ObsI PubObs)}
    (hRect : DynamicRectCompat plant R X₀) :
    DynamicDecentralizedCompat plant R X₀ := by
  obtain ⟨Perm, pi, hInPerm, hGR⟩ := hRect
  refine ⟨pi, gfpGreatest (K := Gfp (rectPermOp plant R Perm)) (fun X hGX => ?_) X₀ hGR⟩
  have hUnf := gfpPostfixed (rectPermOpMono plant R Perm) X hGX
  exact ⟨hUnf.1, hUnf.2.2.2.2.1 pi hInPerm,
    fun a hRa => hUnf.2.2.2.2.2 a (hUnf.2.2.1 a hRa)⟩

/-- **Conditional `W_R^rect ⊆ W_R` (`dynamicRectImpliesCentralized`, `#[]`):** holds when public
observations refine private observations (`hRefines`) and `X₀` satisfies `UniformPublicCell plant X₀`
(`hUni₀`); without those hypotheses, private observations can reveal safety-critical bits hidden from `pubObs`. -/
theorem dynamicRectImpliesCentralized
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (hRefines : ∀ s t i, plant.pubObs s = plant.pubObs t → plant.obs i s = plant.obs i t)
    (R : Range (TrackedState S I ObsI PubObs) → (∀ i, ActI i) → Prop)
    {X₀ : Range (TrackedState S I ObsI PubObs)} (hUni₀ : UniformPublicCell plant X₀)
    (hRect : DynamicRectCompat plant R X₀) :
    CentralizedCompat plant R X₀ :=
  dynamicDecentralizedImpliesCentralized plant hRefines R hUni₀
    (dynamicRectImpliesDynamicDecentralized plant R hRect)

/-- State-level dynamic rectangular compatibility unconditionally implies cell-level `DynamicRectCompat`
under unanimous cell lifting `liftUnivRights`. -/
theorem dynamicStateRectImpliesCellRectUniv
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    {X₀ : Range (TrackedState S I ObsI PubObs)}
    (hState : DynamicStateRectCompat plant R_st X₀) :
    DynamicRectCompat plant (liftUnivRights R_st) X₀ := by
  obtain ⟨Perm, pi, hInPerm, hStart⟩ := hState
  let K : Range (TrackedState S I ObsI PubObs) → Prop :=
    fun X => ∀ ts, X.mem ts → Gfp (rectStateOp plant R_st Perm) ts
  refine ⟨Perm, pi, hInPerm, gfpGreatest (K := K) (fun X hKX => ?_) X₀ hStart⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ts hMem
    exact (gfpPostfixed (rectStateOpMono plant R_st Perm) ts (hKX ts hMem)).1
  · intro ts a hMem hProd
    exact ((gfpPostfixed (rectStateOpMono plant R_st Perm) ts (hKX ts hMem)).2.2 a hProd).1
  · intro a hRa ts hMem
    exact (gfpPostfixed (rectStateOpMono plant R_st Perm) ts (hKX ts hMem)).2.1 a (hRa ts hMem)
  · intro Y ⟨_, _, hYObs⟩ ts' hMem'
    obtain ⟨ts, a, hMem, hProd, hStep, hEq, _⟩ := (hYObs ts').mp hMem'
    rw [hEq]
    exact ((gfpPostfixed (rectStateOpMono plant R_st Perm) ts (hKX ts hMem)).2.2 a hProd).2
      ts'.cur hStep
  · intro σ hSig
    refine ⟨fun ts hMem => ((gfpPostfixed (rectStateOpMono plant R_st Perm) ts
        (hKX ts hMem)).2.2 _ (evalPolicyInProdPerm hSig ts)).1,
      fun Y ⟨_, _, hYDN⟩ ts' hMem' => ?_⟩
    obtain ⟨ts, hMem, hStep, hEq, _⟩ := (hYDN ts').mp hMem'
    rw [hEq]
    exact ((gfpPostfixed (rectStateOpMono plant R_st Perm) ts (hKX ts hMem)).2.2 _
      (evalPolicyInProdPerm hSig ts)).2 ts'.cur hStep
  · intro a hAllProd
    refine ⟨fun ts hMem => ((gfpPostfixed (rectStateOpMono plant R_st Perm) ts
        (hKX ts hMem)).2.2 a (hAllProd ts hMem)).1,
      fun Y ⟨_, _, hYObs⟩ ts' hMem' => ?_⟩
    obtain ⟨ts, hMem, ⟨hStep, hEq⟩, _⟩ := (hYObs ts').mp hMem'
    rw [hEq]
    exact ((gfpPostfixed (rectStateOpMono plant R_st Perm) ts (hKX ts hMem)).2.2 a
      (hAllProd ts hMem)).2 ts'.cur hStep

/-- Under public-uniform `X₀` and public-history-measurable rights `R_st`, cell-level `DynamicRectCompat`
and state-level `DynamicStateRectCompat` are constructively equivalent (`↔`). -/
theorem dynamicCellRectIffStateRectOfPubMeasurable
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (hRPub : ∀ ts₁ ts₂ a, ts₁.pubHist = ts₂.pubHist → R_st ts₁ a → R_st ts₂ a)
    {X₀ : Range (TrackedState S I ObsI PubObs)}
    (hPub₀ : ∀ ts₁ ts₂, X₀.mem ts₁ → X₀.mem ts₂ → ts₁.pubHist = ts₂.pubHist) :
    DynamicRectCompat plant (liftUnivRights R_st) X₀ ↔ DynamicStateRectCompat plant R_st X₀ := by
  constructor
  · rintro ⟨Perm, pi, hInPerm, hGR⟩
    let U : TrackedState S I ObsI PubObs → Prop := fun ts =>
      ∃ X, Gfp (rectPermOp plant (liftUnivRights R_st) Perm) X ∧ X.mem ts ∧
        (∀ u₁ u₂, X.mem u₁ → X.mem u₂ → u₁.pubHist = u₂.pubHist)
    refine ⟨Perm, pi, hInPerm, fun ts hMem => ?_⟩
    refine gfpGreatest (K := U) (fun u ⟨X, hGX, hMemX, hPubX⟩ => ?_) ts ⟨X₀, hGR, hMem, hPub₀⟩
    have hUnf := gfpPostfixed (rectPermOpMono plant (liftUnivRights R_st) Perm) X hGX
    refine ⟨hUnf.1 u hMemX, fun a hRa => ?_, fun a hProd => ?_⟩
    · have hUniv : liftUnivRights R_st X a :=
        fun w hw => hRPub u w a (hPubX u w hMemX hw) hRa
      exact hUnf.2.2.1 a hUniv u hMemX
    · refine ⟨hUnf.2.1 u a hMemX hProd, fun t hStep => ?_⟩
      let ts' := stepTracked plant u t
      let Y : Range (TrackedState S I ObsI PubObs) :=
        ⟨PermAfter plant X Perm ts'.pubHist, ⟨ts', u, a, hMemX, hProd, hStep, rfl, rfl⟩⟩
      have hPN : PermNext plant X Perm Y := ⟨hUnf.2.1, ts'.pubHist, fun _ => Iff.rfl⟩
      refine ⟨Y, hUnf.2.2.2.1 Y hPN, ⟨u, a, hMemX, hProd, hStep, rfl, rfl⟩, fun v₁ v₂ hv₁ hv₂ => ?_⟩
      obtain ⟨_, _, _, _, _, _, hP1⟩ := hv₁
      obtain ⟨_, _, _, _, _, _, hP2⟩ := hv₂
      exact hP1.trans hP2.symm
  · exact dynamicStateRectImpliesCellRectUniv plant R_st

/-- Under shared common observation and matching initial histories, `DynamicRectCompat` (`W_R^rect`)
is constructively equivalent to `PublicRectCompat` (note: still strictly stronger than `CentralizedCompat`
`W_R` whenever independent cross-product menus block mixed actions!). -/
theorem commonObsDynamicRectIffPublicRect
    {Act : I → Type v} (plant : MultiAgentPlant S I Act (fun _ => PubObs) PubObs)
    (hCommon : ∀ i s, plant.obs i s = plant.pubObs s)
    (R : Range (TrackedState S I (fun _ => PubObs) PubObs) → (∀ i, Act i) → Prop)
    {X₀ : Range (TrackedState S I (fun _ => PubObs) PubObs)}
    (hMatch₀ : ∀ ts, X₀.mem ts → ∀ i, ts.hist i = ts.pubHist) :
    DynamicRectCompat plant R X₀ ↔ PublicRectCompat plant R X₀ := by
  constructor
  · rintro ⟨Perm, pi, hInPerm, hGR⟩
    let PPerm : PubPerm I PubObs Act := fun i pHist ai => Perm i pHist ai
    let sig : PublicPolicy I PubObs Act := fun pHist i => pi i pHist
    let K : Range (TrackedState S I (fun _ => PubObs) PubObs) → Prop := fun X =>
      (∀ ts, X.mem ts → ∀ i, ts.hist i = ts.pubHist) ∧ Gfp (rectPermOp plant R Perm) X
    refine ⟨PPerm, sig, fun pHist i => hInPerm i pHist,
      gfpGreatest (K := K) (fun X ⟨hMatch, hGX⟩ => ?_) X₀ ⟨hMatch₀, hGR⟩⟩
    have hUnf := gfpPostfixed (rectPermOpMono plant R Perm) X hGX
    have hEquivProd : ∀ ts a, X.mem ts → (ProdPubPerm PPerm ts a ↔ ProdLocalPerm Perm ts a) := by
      intro ts a hMem
      constructor
      · intro hP i
        change Perm i (ts.hist i) (a i)
        rw [hMatch ts hMem i]
        exact hP i
      · intro hL i
        change PPerm i ts.pubHist (a i)
        rw [← hMatch ts hMem i]
        exact hL i
    refine ⟨hUnf.1,
      fun ts a hMem hP => hUnf.2.1 ts a hMem ((hEquivProd ts a hMem).mp hP),
      fun a hRa ts hMem => (hEquivProd ts a hMem).mpr (hUnf.2.2.1 a hRa ts hMem),
      fun Y hPN => ?_, fun τ hTau => ?_, fun a hAllP => ?_⟩
    · obtain ⟨_, pHist, hYPN⟩ := hPN
      have hPermN : PermNext plant X Perm Y := by
        refine ⟨fun ts a hMem hL => hUnf.2.1 ts a hMem hL, pHist, fun ts' => ?_⟩
        constructor
        · intro hMem'
          obtain ⟨ts, a, hMem, hPub, hSt, hEq, hP⟩ := (hYPN ts').mp hMem'
          exact ⟨ts, a, hMem, (hEquivProd ts a hMem).mp hPub, hSt, hEq, hP⟩
        · rintro ⟨ts, a, hMem, hLoc, hSt, hEq, hP⟩
          exact (hYPN ts').mpr ⟨ts, a, hMem, (hEquivProd ts a hMem).mpr hLoc, hSt, hEq, hP⟩
      refine ⟨?_, hUnf.2.2.2.1 Y hPermN⟩
      intro ts' hMem' i
      obtain ⟨ts, _, hMem, _, _, hEq, _⟩ := (hYPN ts').mp hMem'
      rw [hEq]
      dsimp [stepTracked]
      rw [hCommon i ts'.cur, hMatch ts hMem i]
    · have hOn : ∀ ts, X.mem ts → plant.on ts.cur (τ ts.pubHist) :=
        fun ts hMem => hUnf.2.1 ts _ hMem ((hEquivProd ts _ hMem).mp (pubPolicyInProdPubPerm hTau ts))
      refine ⟨hOn, fun Y ⟨_, pHist, hYPub⟩ => ?_⟩
      let σ : LocalPolicy I (fun _ => PubObs) Act := fun i h => τ h i
      have hSigPerm : PolicyInPerm σ Perm := fun i h => hTau h i
      have hDN : DecentNext plant X σ Y := by
        refine ⟨(hUnf.2.2.2.2.1 σ hSigPerm).1, pHist, fun ts' => ?_⟩
        have hPol : ∀ ts, X.mem ts → ∀ i, evalPolicy σ ts i = τ ts.pubHist i := by
          intro ts hMem i
          dsimp [evalPolicy, σ]
          rw [hMatch ts hMem i]
        constructor
        · intro hMem'
          obtain ⟨ts, hMem, hSt, hEq, hP⟩ := (hYPub ts').mp hMem'
          exact ⟨ts, hMem, plant.stepExt ts.cur _ _ ts'.cur (fun i => (hPol ts hMem i).symm) hSt, hEq, hP⟩
        · rintro ⟨ts, hMem, hSt, hEq, hP⟩
          exact (hYPub ts').mpr ⟨ts, hMem, plant.stepExt ts.cur _ _ ts'.cur (hPol ts hMem) hSt, hEq, hP⟩
      refine ⟨?_, (hUnf.2.2.2.2.1 σ hSigPerm).2 Y hDN⟩
      intro ts' hMem' i
      obtain ⟨ts, hMem, _, hEq, _⟩ := (hYPub ts').mp hMem'
      rw [hEq]
      dsimp [stepTracked]
      rw [hCommon i ts'.cur, hMatch ts hMem i]
    · have hObsR := hUnf.2.2.2.2.2 a (fun ts hMem => (hEquivProd ts a hMem).mp (hAllP ts hMem))
      refine ⟨hObsR.1, fun Y hObs => ?_⟩
      have hGY := hObsR.2 Y hObs
      obtain ⟨_, _, hYObs⟩ := hObs
      refine ⟨?_, hGY⟩
      intro ts' hMem' i
      obtain ⟨ts, hMem, ⟨_, hEq⟩, _⟩ := (hYObs ts').mp hMem'
      rw [hEq]
      dsimp [stepTracked]
      rw [hCommon i ts'.cur, hMatch ts hMem i]
  · rintro ⟨PPerm, sig, hInPPerm, hGP⟩
    let Perm : LocalPerm I (fun _ => PubObs) Act := fun i h ai => PPerm i h ai
    let pi : LocalPolicy I (fun _ => PubObs) Act := fun i h => sig h i
    let K : Range (TrackedState S I (fun _ => PubObs) PubObs) → Prop := fun X =>
      (∀ ts, X.mem ts → ∀ i, ts.hist i = ts.pubHist) ∧ Gfp (pubRectPermOp plant R PPerm) X
    refine ⟨Perm, pi, fun i h => hInPPerm h i,
      gfpGreatest (K := K) (fun X ⟨hMatch, hGX⟩ => ?_) X₀ ⟨hMatch₀, hGP⟩⟩
    have hUnf := gfpPostfixed (pubRectPermOpMono plant R PPerm) X hGX
    have hEquivProd : ∀ ts a, X.mem ts → (ProdLocalPerm Perm ts a ↔ ProdPubPerm PPerm ts a) := by
      intro ts a hMem
      constructor
      · intro hL i
        change PPerm i ts.pubHist (a i)
        rw [← hMatch ts hMem i]
        exact hL i
      · intro hP i
        change Perm i (ts.hist i) (a i)
        rw [hMatch ts hMem i]
        exact hP i
    refine ⟨hUnf.1,
      fun ts a hMem hL => hUnf.2.1 ts a hMem ((hEquivProd ts a hMem).mp hL),
      fun a hRa ts hMem => (hEquivProd ts a hMem).mpr (hUnf.2.2.1 a hRa ts hMem),
      fun Y hPN => ?_, fun σ hSig => ?_, fun a hAllL => ?_⟩
    · obtain ⟨_, pHist, hYPN⟩ := hPN
      have hPubN : PubPermNext plant X PPerm Y := by
        refine ⟨fun ts a hMem hP => hUnf.2.1 ts a hMem hP, pHist, fun ts' => ?_⟩
        constructor
        · intro hMem'
          obtain ⟨ts, a, hMem, hLoc, hSt, hEq, hP⟩ := (hYPN ts').mp hMem'
          exact ⟨ts, a, hMem, (hEquivProd ts a hMem).mp hLoc, hSt, hEq, hP⟩
        · rintro ⟨ts, a, hMem, hPub, hSt, hEq, hP⟩
          exact (hYPN ts').mpr ⟨ts, a, hMem, (hEquivProd ts a hMem).mpr hPub, hSt, hEq, hP⟩
      refine ⟨?_, hUnf.2.2.2.1 Y hPubN⟩
      intro ts' hMem' i
      obtain ⟨ts, _, hMem, _, _, hEq, _⟩ := (hYPN ts').mp hMem'
      rw [hEq]
      dsimp [stepTracked]
      rw [hCommon i ts'.cur, hMatch ts hMem i]
    · have hOn : ∀ ts, X.mem ts → plant.on ts.cur (evalPolicy σ ts) :=
        fun ts hMem => hUnf.2.1 ts _ hMem ((hEquivProd ts _ hMem).mp (evalPolicyInProdPerm hSig ts))
      refine ⟨hOn, fun Y ⟨_, pHist, hYDN⟩ => ?_⟩
      let τ : PublicPolicy I PubObs Act := fun pHist i => σ i pHist
      have hTauPerm : PubPolicyInPerm τ PPerm := fun pHist i => hSig i pHist
      have hPubN : PublicNext plant X τ Y := by
        refine ⟨(hUnf.2.2.2.2.1 τ hTauPerm).1, pHist, fun ts' => ?_⟩
        have hPol : ∀ ts, X.mem ts → ∀ i, τ ts.pubHist i = evalPolicy σ ts i := by
          intro ts hMem i
          dsimp [evalPolicy, τ]
          rw [hMatch ts hMem i]
        constructor
        · intro hMem'
          obtain ⟨ts, hMem, hSt, hEq, hP⟩ := (hYDN ts').mp hMem'
          exact ⟨ts, hMem, plant.stepExt ts.cur _ _ ts'.cur (fun i => (hPol ts hMem i).symm) hSt, hEq, hP⟩
        · rintro ⟨ts, hMem, hSt, hEq, hP⟩
          exact (hYDN ts').mpr ⟨ts, hMem, plant.stepExt ts.cur _ _ ts'.cur (hPol ts hMem) hSt, hEq, hP⟩
      refine ⟨?_, (hUnf.2.2.2.2.1 τ hTauPerm).2 Y hPubN⟩
      intro ts' hMem' i
      obtain ⟨ts, hMem, _, hEq, _⟩ := (hYDN ts').mp hMem'
      rw [hEq]
      dsimp [stepTracked]
      rw [hCommon i ts'.cur, hMatch ts hMem i]
    · have hObsR := hUnf.2.2.2.2.2 a (fun ts hMem => (hEquivProd ts a hMem).mp (hAllL ts hMem))
      refine ⟨hObsR.1, fun Y hObs => ?_⟩
      have hGY := hObsR.2 Y hObs
      obtain ⟨_, _, hYObs⟩ := hObs
      refine ⟨?_, hGY⟩
      intro ts' hMem' i
      obtain ⟨ts, hMem, ⟨_, hEq⟩, _⟩ := (hYObs ts').mp hMem'
      rw [hEq]
      dsimp [stepTracked]
      rw [hCommon i ts'.cur, hMatch ts hMem i]

end DynamicRect


end Dao.Alignment.Theory.DecentralizedCompat
