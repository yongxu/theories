import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Openness
import Dao.Core.Structure.ZiOperator

set_option genInjectivity false

/-!
# Multi-Patch Horizon Atlas & Loop Holonomy

**Main theorem.** `twistHolonomyRefutesGlobalSection`: an atlas carrying a `TwistHolonomy` loop
with no fixed point admits no `GlobalSection`.

**Proved inside this model:** `HorizonAtlas`, `AtlasLocal`, `LocalSection`, `GlobalSection`, `TransportStep`, `HolonomyChain`, `TwistHolonomy`, and Möbius 3-cycle obstruction `twistHolonomyRefutesGlobalSection`.

**External assumptions & scope:** Pure topological/combinatorial gluing obstruction; constructive chart selection lives in `CoverSite` (`CoveringAndGluing`).
-/

namespace Dao.Core.Structure.HorizonAtlas

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Openness
open Dao.Core.Structure.ZiOperator

universe u v w x y z q

/-! ## 3. Multi-Patch `HorizonAtlas` (`图册 / 覆境 · 贯 / 阻 / 戾`) & Möbius Loop Holonomy -/

/-- Multi-patch horizon atlas (`图册 / 覆境`) over patches `Patch`, claims `Claim`, and values `Val`. -/
structure HorizonAtlas (Patch : Type u) (Claim : Type v) (Val : Type w) where
  covers : Patch → Claim → Prop
  admissible : Patch → (Claim → Val) → Prop

/-- Locality of patch admissibility: depends only on claims covered by that patch. -/
def AtlasLocal {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∀ (k : Patch) (s s' : Claim → Val),
    (∀ c : Claim, A.covers k c → s c = s' c) → A.admissible k s → A.admissible k s'

/-- Valid local section on patch `k`. -/
structure LocalSection {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) (k : Patch) where
  sec : Claim → Val
  valid : A.admissible k sec

/-- Global section simultaneously admissible on every patch (`贯`). -/
def GlobalSection {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∃ global : Claim → Val, ∀ k : Patch, A.admissible k global

/-- Pairwise overlap agreement of a local section family across all patch intersections. -/
def PairwiseOverlapAgree {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) (σ : (k : Patch) → LocalSection A k) : Prop :=
  ∀ k₁ k₂ : Patch, ∀ c : Claim,
    A.covers k₁ c → A.covers k₂ c → (σ k₁).sec c = (σ k₂).sec c

/-- Unforced local realizability: every value at any covered claim extends to an admissible section. -/
def AtlasUnforced {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∀ (k : Patch) (c : Claim) (v : Val),
    A.covers k c → ∃ sec : Claim → Val, A.admissible k sec ∧ sec c = v

/-- Local triviality of an atlas: every patch is inhabited and unforced. -/
def LocalTriviality {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  (∀ k : Patch, Nonempty (LocalSection A k)) ∧ AtlasUnforced A

/-- Every pair of patches admits locally consistent sections agreeing on their overlap. -/
def PairwiseOverlapConsistent {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∀ k₁ k₂ : Patch, ∃ (s₁ : LocalSection A k₁) (s₂ : LocalSection A k₂),
    ∀ c : Claim, A.covers k₁ c → A.covers k₂ c → s₁.sec c = s₂.sec c

theorem HorizonAtlas.pairwiseAgreeImpliesGlobal {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c)
    (σ : (k : Patch) → LocalSection A k) (hAgree : PairwiseOverlapAgree A σ) :
    GlobalSection A :=
  ⟨fun c => (σ (home c)).sec c,
   fun k => hLoc k (σ k).sec (fun c => (σ (home c)).sec c)
     (fun c hc => hAgree k (home c) c hc (hCov c)) (σ k).valid⟩

theorem HorizonAtlas.globalImpliesPairwiseAgree {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} (hGlobal : GlobalSection A) :
    ∃ σ : (k : Patch) → LocalSection A k, PairwiseOverlapAgree A σ :=
  match hGlobal with
  | ⟨g, hg⟩ => ⟨fun k => ⟨g, hg k⟩, fun _ _ _ _ _ => rfl⟩

theorem HorizonAtlas.globalIffPairwiseAgree {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c) :
    GlobalSection A ↔ ∃ σ : (k : Patch) → LocalSection A k, PairwiseOverlapAgree A σ :=
  ⟨HorizonAtlas.globalImpliesPairwiseAgree,
   fun ⟨σ, hAgree⟩ => HorizonAtlas.pairwiseAgreeImpliesGlobal hLoc home hCov σ hAgree⟩

/-- Single transport step enforced by `patch` from `src` to `dst`. -/
structure TransportStep {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) (src dst : Claim) where
  patch : Patch
  covSrc : A.covers patch src
  covDst : A.covers patch dst
  step : Val → Val
  preserves : ∀ g : Claim → Val, A.admissible patch g → g dst = step (g src)

/-- Composable chain of local transport steps along patches of `A`. -/
inductive HolonomyChain {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Claim → Claim → Type (max u v w) where
  | nil (c : Claim) : HolonomyChain A c c
  | cons {c₁ c₂ c₃ : Claim} (edge : TransportStep A c₁ c₂)
      (rest : HolonomyChain A c₂ c₃) : HolonomyChain A c₁ c₃

/-- Composite monodromy induced along a `HolonomyChain`. -/
def HolonomyChain.holonomy {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} :
    {c₁ c₂ : Claim} → HolonomyChain A c₁ c₂ → Val → Val
  | _, _, .nil _ => fun x => x
  | _, _, .cons edge rest => fun x => rest.holonomy (edge.step x)

private theorem holonomyChainForcesGlobal {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} {c₁ c₂ : Claim}
    (ch : HolonomyChain A c₁ c₂) {g : Claim → Val} (hg : ∀ k, A.admissible k g) :
    g c₂ = ch.holonomy (g c₁) := by
  induction ch with
  | nil _ => rfl
  | cons edge _ ih =>
    have h12 : g _ = edge.step (g _) := edge.preserves g (hg edge.patch)
    rw [ih, h12]
    rfl

/-- Loop holonomy obstruction (`环阻 / 环戾`): closed transport loop whose monodromy has no fixed
point (`Openness.Moves Eq loop.holonomy`). -/
structure TwistHolonomy {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) where
  base : Claim
  loop : HolonomyChain A base base
  noFixpoint : Moves Eq loop.holonomy

/-- **Loop Twist Holonomy Refutes `GlobalSection` (`twistHolonomyRefutesGlobalSection`, P3 obstruction):**
Any closed loop with fixed-point-free monodromy (`环戾`) forbids global gluing (`¬ GlobalSection`). -/
@[pillar P3 obstruction]
theorem twistHolonomyRefutesGlobalSection {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} (tw : TwistHolonomy A) :
    ¬ GlobalSection A := by
  intro ⟨g, hg⟩
  exact tw.noFixpoint (g tw.base) (holonomyChainForcesGlobal tw.loop hg)

/-- Covered `(patch, claim, val)` triple on `A`. -/
structure CoveredVal {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) where
  patch : Patch
  claim : Claim
  val : Val
  covered : A.covers patch claim

/-- Horizon forgetting which patch `Patch` hosts `(Claim × Val)`. -/
def patchForgetHorizon {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) (p : CoveredVal A) : Claim × Val :=
  (p.claim, p.val)

/-- Flat realization predicate for a local section family `σ`. -/
def FlatSectionPred {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} (σ : (k : Patch) → LocalSection A k)
    (p : CoveredVal A) : Prop :=
  (σ p.patch).sec p.claim = p.val

/-- Over any local covering atlas without a global section (`环阻`), no local section family `σ`
admits a flat context-free `StaticXiang` summary. -/
theorem twistedAtlasRefutesFlatStaticXiang {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c)
    (hNoGlobal : ¬ GlobalSection A)
    (σ : (k : Patch) → LocalSection A k) :
    ¬ StaticXiang (patchForgetHorizon A) (FlatSectionPred σ) := by
  intro hClosed
  have hPair : PairwiseOverlapAgree A σ := by
    intro k₁ k₂ c h1 h2
    have hAt1 : FlatSectionPred σ ⟨k₁, c, (σ k₁).sec c, h1⟩ := rfl
    exact (hClosed ⟨k₁, c, (σ k₁).sec c, h1⟩ hAt1 ⟨k₂, c, (σ k₁).sec c, h2⟩ rfl).symm
  exact hNoGlobal (HorizonAtlas.pairwiseAgreeImpliesGlobal hLoc home hCov σ hPair)

/-- Three patches forming a 3-cycle cover. -/
inductive TriPatch where
  | p0
  | p1
  | p2

/-- Three base claims around the 3-cycle. -/
inductive TriClaim where
  | v0
  | v1
  | v2

/-- Each patch covers two adjacent claims on the 3-cycle. -/
def mobiusCovers : TriPatch → TriClaim → Prop
  | .p0, c => c = .v0 ∨ c = .v1
  | .p1, c => c = .v1 ∨ c = .v2
  | .p2, c => c = .v2 ∨ c = .v0

/-- Trivial transitions on `p0, p1` and parity-flipping twist (`v0 = !v2`) on `p2`. -/
def mobiusAdmissible : TriPatch → (TriClaim → Bool) → Prop
  | .p0, s => s .v0 = s .v1
  | .p1, s => s .v1 = s .v2
  | .p2, s => s .v0 = !(s .v2)

/-- Concrete `0`-axiom Möbius 3-cycle `HorizonAtlas`. -/
def mobiusAtlas : HorizonAtlas TriPatch TriClaim Bool where
  covers := mobiusCovers
  admissible := mobiusAdmissible

/-- Home patch assigning each `TriClaim` to a covering patch. -/
def mobiusHome : TriClaim → TriPatch
  | .v0 => .p0
  | .v1 => .p1
  | .v2 => .p2

theorem mobiusHomeCovers : ∀ c : TriClaim, mobiusAtlas.covers (mobiusHome c) c
  | .v0 => .inl rfl
  | .v1 => .inl rfl
  | .v2 => .inl rfl

theorem mobiusAtlasLocal : AtlasLocal mobiusAtlas := by
  intro k s s' hSame hAdm
  cases k with
  | p0 =>
    exact (hSame .v0 (.inl rfl)).symm.trans (hAdm.trans (hSame .v1 (.inr rfl)))
  | p1 =>
    exact (hSame .v1 (.inl rfl)).symm.trans (hAdm.trans (hSame .v2 (.inr rfl)))
  | p2 =>
    exact (hSame .v0 (.inr rfl)).symm.trans (hAdm.trans (congrArg Bool.not (hSame .v2 (.inl rfl))))

theorem mobiusLocalTriviality : LocalTriviality mobiusAtlas := by
  constructor
  · intro k
    cases k with
    | p0 => exact ⟨⟨fun _ => false, rfl⟩⟩
    | p1 => exact ⟨⟨fun _ => false, rfl⟩⟩
    | p2 => exact ⟨⟨fun c => match c with | .v0 => true | .v1 => false | .v2 => false, rfl⟩⟩
  · intro k c b hc
    cases k with
    | p0 => exact ⟨fun _ => b, rfl, rfl⟩
    | p1 => exact ⟨fun _ => b, rfl, rfl⟩
    | p2 =>
      cases hc with
      | inl h2 =>
        subst h2
        exact ⟨fun x => match x with | .v0 => !b | .v1 => false | .v2 => b, rfl, rfl⟩
      | inr h0 =>
        subst h0
        refine ⟨fun x => match x with | .v0 => b | .v1 => false | .v2 => !b, ?_, rfl⟩
        cases b <;> rfl

theorem mobiusPairwiseOverlapConsistent : PairwiseOverlapConsistent mobiusAtlas := by
  intro k₁ k₂
  cases k₁ <;> cases k₂
  · exact ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
  · exact ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
  · refine ⟨⟨fun _ => false, rfl⟩,
      ⟨fun x => match x with | .v0 => false | .v1 => true | .v2 => true, rfl⟩,
      fun c h1 h2 => ?_⟩
    cases c with
    | v0 => rfl
    | v1 => cases h2 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v2 => cases h1 with | inl h => exact nomatch h | inr h => exact nomatch h
  · exact ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
  · exact ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
  · refine ⟨⟨fun _ => false, rfl⟩,
      ⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, rfl⟩,
      fun c h1 h2 => ?_⟩
    cases c with
    | v0 => cases h1 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v1 => cases h2 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v2 => rfl
  · refine ⟨⟨fun x => match x with | .v0 => false | .v1 => true | .v2 => true, rfl⟩,
      ⟨fun _ => false, rfl⟩, fun c h1 h2 => ?_⟩
    cases c with
    | v0 => rfl
    | v1 => cases h1 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v2 => cases h2 with | inl h => exact nomatch h | inr h => exact nomatch h
  · refine ⟨⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, rfl⟩,
      ⟨fun _ => false, rfl⟩, fun c h1 h2 => ?_⟩
    cases c with
    | v0 => cases h2 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v1 => cases h1 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v2 => rfl
  · exact ⟨⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, rfl⟩,
      ⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, rfl⟩,
      fun _ _ _ => rfl⟩

/-- Explicit 3-cycle transport loop `v0 → v1 → v2 → v0` whose holonomy flips parity (`!b`). -/
def mobiusTwistHolonomy : TwistHolonomy mobiusAtlas where
  base := TriClaim.v0
  loop :=
    .cons ⟨TriPatch.p0, .inl rfl, .inr rfl, id, fun _ h => h.symm⟩
      (.cons ⟨TriPatch.p1, .inl rfl, .inr rfl, id, fun _ h => h.symm⟩
        (.cons ⟨TriPatch.p2, .inl rfl, .inr rfl, Bool.not, fun _ h => h⟩
          (.nil TriClaim.v0)))
  noFixpoint := flipMoves

theorem mobiusTricycleLocallyValidNoGlobal :
    LocalTriviality mobiusAtlas ∧
    PairwiseOverlapConsistent mobiusAtlas ∧
    ¬ GlobalSection mobiusAtlas ∧
    (∀ σ : (k : TriPatch) → LocalSection mobiusAtlas k,
      ¬ StaticXiang (patchForgetHorizon mobiusAtlas) (FlatSectionPred σ)) := by
  have hNo : ¬ GlobalSection mobiusAtlas := twistHolonomyRefutesGlobalSection mobiusTwistHolonomy
  exact ⟨mobiusLocalTriviality, mobiusPairwiseOverlapConsistent, hNo,
    twistedAtlasRefutesFlatStaticXiang mobiusAtlasLocal mobiusHome mobiusHomeCovers hNo⟩

end Dao.Core.Structure.HorizonAtlas
