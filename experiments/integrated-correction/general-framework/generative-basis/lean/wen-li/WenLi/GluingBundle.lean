import WenLi.Laws
import Becoming.Context

set_option genInjectivity false

/-!
# WenLi.GluingBundle — Native Fiber-Bundle Obstruction in Law 1 (`境`) (`0` axioms, `Init`-only)

Extends Law 1 (`境`: `View`, `pullback`, `StrictDescent`, `GluedView`) to multi-patch covers
(`HorizonAtlas`) and holonomy / cocycle obstructions without adding any external axioms:
1. **Multi-Patch Atlas (`HorizonAtlas`):**
   - `HorizonAtlas`, `AtlasLocal`, `LocalSection`, `GlobalSection` (`GluesAtlas`),
     `PairwiseOverlapAgree`, `LocalTriviality` (`LocalInhabited ∧ Unforced`),
     `PairwiseOverlapConsistent`, and `TransportStep` / `HolonomyChain` / `TwistHolonomy`.
   - `horizonAtlas_globalSection_iff_pairwiseOverlapAgree` and `twistHolonomy_refutes_globalSection`.
2. **Downward Folding (`GluedView`):**
   - `twoPatchAtlas`, `TwoPatchGluing` explicit roundtrip (`twoPatchGluing_roundtrip`), and
     `gluedView_iff_twoPatch_globalSection` (`Nonempty (GluedView v₁ v₂) ↔ GlobalSection (twoPatchAtlas v₁ v₂)`).
3. **Concrete 0-Axiom Möbius 3-Cycle Bundle (`MobiusTriCycle`):**
   - 3 patches `{p0, p1, p2}` over 3 cycle claims `{v0, v1, v2}` with fiber `Bool`:
     every patch is locally trivial (`LocalTriviality`), every adjacent overlap is locally consistent
     (`PairwiseOverlapConsistent`), yet transport around the 3-cycle flips parity (`!b`) ⇒
     `TwistHolonomy` ⇒ `¬ GlobalSection` (`mobius_tricycle_locally_valid_no_global`).
4. **Zero-Duplication Downward Bridges to `Becoming.Context`:**
   - `horizonAtlas_glues_iff_contextual_glues` (`GlobalSection (contextualAtlas X s) ↔ X.Glues s`);
   - `speckerAtlas` / `specker_horizon_locally_valid_no_global` and
     `squareAtlas` / `square_horizon_locally_valid_no_global` directly from `Becoming.Context`.
5. **P1 × P3 Unification (`twisted_atlas_refutes_flat_lueV`):**
   - No flat context-free `LueV` (nor exact context-free factor `Q`) exists over any locally
     covered atlas that lacks a global section (`MobiusTriCycle`, `Specker`, `Square`); overlap
     conflicts produce explicit P1 `QueV` splits (`overlap_conflict_gives_queV`).
-/

namespace WenLi

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.Diagonal

universe u v w z

/-! ## 1. Multi-Patch `HorizonAtlas`, Local/Global Sections, Overlap Consistency & `TwistHolonomy` -/

/-- A multi-patch horizon cover over patches `Patch`, base claims `Claim`, and fiber values `Val`. -/
structure HorizonAtlas (Patch : Type u) (Claim : Type v) (Val : Type w) where
  covers : Patch → Claim → Prop
  admissible : Patch → (Claim → Val) → Prop

/-- Locality of patch admissibility: depends only on claims covered by that patch. -/
def AtlasLocal {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  Becoming.Local A.covers A.admissible

/-- A valid local section on patch `k`. -/
structure LocalSection {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) (k : Patch) where
  sec : Claim → Val
  valid : A.admissible k sec

/-- Existence of a global section simultaneously admissible on every patch (`GluesAtlas`). -/
def GlobalSection {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∃ global : Claim → Val, ∀ k : Patch, A.admissible k global

/-- Alias exposing `GlobalSection` as `GluesAtlas`. -/
abbrev GluesAtlas {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  GlobalSection A

/-- A family of local sections agrees on all pairwise patch overlaps. -/
def PairwiseOverlapAgree {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) (σ : (k : Patch) → LocalSection A k) : Prop :=
  ∀ k₁ k₂ : Patch, ∀ c : Claim,
    A.covers k₁ c → A.covers k₂ c → (σ k₁).sec c = (σ k₂).sec c

/-- Every patch has at least one admissible local section. -/
def LocalInhabited {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∀ k : Patch, Nonempty (LocalSection A k)

/-- Local triviality: every patch is locally inhabited and every local value at any covered
claim is realizable by an admissible local section (`Becoming.Unforced`). -/
def LocalTriviality {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  LocalInhabited A ∧ Becoming.Unforced A.covers A.admissible

/-- Every individual pair of patches admits locally consistent sections agreeing on their overlap. -/
def PairwiseOverlapConsistent {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : Prop :=
  ∀ k₁ k₂ : Patch, ∃ (s₁ : LocalSection A k₁) (s₂ : LocalSection A k₂),
    ∀ c : Claim, A.covers k₁ c → A.covers k₂ c → s₁.sec c = s₂.sec c

theorem horizonAtlas_pairwiseOverlapAgree_implies_globalSection
    {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c)
    (σ : (k : Patch) → LocalSection A k)
    (hAgree : PairwiseOverlapAgree A σ) :
    GlobalSection A :=
  ⟨fun c => (σ (home c)).sec c,
   fun k => hLoc k (σ k).sec (fun c => (σ (home c)).sec c)
     (fun c hc => hAgree k (home c) c hc (hCov c)) (σ k).valid⟩

theorem horizonAtlas_globalSection_implies_pairwiseOverlapAgree
    {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hGlobal : GlobalSection A) :
    ∃ σ : (k : Patch) → LocalSection A k, PairwiseOverlapAgree A σ := by
  obtain ⟨g, hg⟩ := hGlobal
  exact ⟨fun k => ⟨g, hg k⟩, fun _ _ _ _ _ => rfl⟩

theorem horizonAtlas_globalSection_iff_pairwiseOverlapAgree
    {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c) :
    GlobalSection A ↔ ∃ σ : (k : Patch) → LocalSection A k, PairwiseOverlapAgree A σ :=
  ⟨horizonAtlas_globalSection_implies_pairwiseOverlapAgree,
   fun ⟨σ, hAgree⟩ => horizonAtlas_pairwiseOverlapAgree_implies_globalSection hLoc home hCov σ hAgree⟩

/-- Single transport transition enforced by patch `patch` from claim `src` to `dst`. -/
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

/-- Composite monodromy map induced along a `HolonomyChain`. -/
def HolonomyChain.holonomy {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} :
    {c₁ c₂ : Claim} → HolonomyChain A c₁ c₂ → Val → Val
  | _, _, .nil _ => fun x => x
  | _, _, .cons edge rest => fun x => rest.holonomy (edge.step x)

theorem holonomyChain_forces_global {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} {c₁ c₂ : Claim}
    (ch : HolonomyChain A c₁ c₂) {g : Claim → Val} (hg : ∀ k, A.admissible k g) :
    g c₂ = ch.holonomy (g c₁) := by
  induction ch with
  | nil _ => rfl
  | cons edge rest ih =>
    have h12 : g _ = edge.step (g _) := edge.preserves g (hg edge.patch)
    rw [ih, h12]
    rfl

/-- Cocycle / holonomy obstruction: a closed loop of patch transports whose composite monodromy
has no fixed point (`Becoming.Kernel.Diagonal.Moves Eq loop.holonomy`). -/
structure TwistHolonomy {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) where
  base : Claim
  loop : HolonomyChain A base base
  noFixpoint : Moves Eq loop.holonomy

theorem twistHolonomy_refutes_globalSection {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} (tw : TwistHolonomy A) :
    ¬ GlobalSection A := by
  intro ⟨g, hg⟩
  have hEq : g tw.base = tw.loop.holonomy (g tw.base) :=
    holonomyChain_forces_global tw.loop hg
  exact tw.noFixpoint (g tw.base) hEq

/-! ## 2. Downward Folding: Binary `WenLi.GluedView` as a 2-Patch `HorizonAtlas` -/

/-- Exact 2-patch atlas encoding `GluedView v₁ v₂` over `Bool` patches and shared boundary `Outer`. -/
def twoPatchAtlas {Inner₁ : Type u} {Inner₂ : Type v} {Outer : Type w}
    (v₁ : View Inner₁ Outer) (v₂ : View Inner₂ Outer) :
    HorizonAtlas Bool Unit Outer where
  covers _ _ := True
  admissible b f :=
    match b with
    | false => ∃ x₁ : Inner₁, v₁.proj x₁ = f ()
    | true => ∃ x₂ : Inner₂, v₂.proj x₂ = f ()

theorem twoPatchAtlas_local {Inner₁ : Type u} {Inner₂ : Type v} {Outer : Type w}
    (v₁ : View Inner₁ Outer) (v₂ : View Inner₂ Outer) :
    AtlasLocal (twoPatchAtlas v₁ v₂) := by
  intro b f f' hSame hAdm
  have hEq : f () = f' () := hSame () trivial
  cases b with
  | false =>
    obtain ⟨x₁, hx₁⟩ := hAdm
    exact ⟨x₁, hx₁.trans hEq⟩
  | true =>
    obtain ⟨x₂, hx₂⟩ := hAdm
    exact ⟨x₂, hx₂.trans hEq⟩

/-- Explicit data-level global section witness for `twoPatchAtlas v₁ v₂`. -/
structure TwoPatchGluing {Inner₁ : Type u} {Inner₂ : Type v} {Outer : Type w}
    (v₁ : View Inner₁ Outer) (v₂ : View Inner₂ Outer) where
  sec : Unit → Outer
  left : Inner₁
  right : Inner₂
  leftValid : v₁.proj left = sec ()
  rightValid : v₂.proj right = sec ()

/-- Forward map folding `GluedView v₁ v₂` into `TwoPatchGluing v₁ v₂`. -/
def twoPatchGluingOfGluedView {Inner₁ : Type u} {Inner₂ : Type v} {Outer : Type w}
    {v₁ : View Inner₁ Outer} {v₂ : View Inner₂ Outer}
    (g : GluedView v₁ v₂) : TwoPatchGluing v₁ v₂ where
  sec _ := v₁.proj g.left
  left := g.left
  right := g.right
  leftValid := rfl
  rightValid := g.glued.symm

/-- Inverse map recovering `GluedView v₁ v₂` from `TwoPatchGluing v₁ v₂`. -/
def gluedViewOfTwoPatchGluing {Inner₁ : Type u} {Inner₂ : Type v} {Outer : Type w}
    {v₁ : View Inner₁ Outer} {v₂ : View Inner₂ Outer}
    (tp : TwoPatchGluing v₁ v₂) : GluedView v₁ v₂ where
  left := tp.left
  right := tp.right
  glued := tp.leftValid.trans tp.rightValid.symm

theorem twoPatchGluing_roundtrip {Inner₁ : Type u} {Inner₂ : Type v} {Outer : Type w}
    {v₁ : View Inner₁ Outer} {v₂ : View Inner₂ Outer} :
    (∀ g : GluedView v₁ v₂, gluedViewOfTwoPatchGluing (twoPatchGluingOfGluedView g) = g) ∧
    (∀ tp : TwoPatchGluing v₁ v₂,
      (twoPatchGluingOfGluedView (gluedViewOfTwoPatchGluing tp)).left = tp.left ∧
      (twoPatchGluingOfGluedView (gluedViewOfTwoPatchGluing tp)).right = tp.right ∧
      (twoPatchGluingOfGluedView (gluedViewOfTwoPatchGluing tp)).sec () = tp.sec ()) :=
  ⟨fun g => by cases g; rfl, fun tp => ⟨rfl, rfl, tp.leftValid⟩⟩

theorem gluedView_iff_twoPatch_globalSection
    {Inner₁ : Type u} {Inner₂ : Type v} {Outer : Type w}
    (v₁ : View Inner₁ Outer) (v₂ : View Inner₂ Outer) :
    Nonempty (GluedView v₁ v₂) ↔ GlobalSection (twoPatchAtlas v₁ v₂) := by
  constructor
  · intro ⟨g⟩
    refine ⟨fun _ => v₁.proj g.left, fun b => ?_⟩
    cases b with
    | false => exact ⟨g.left, rfl⟩
    | true => exact ⟨g.right, g.glued.symm⟩
  · intro ⟨f, hf⟩
    obtain ⟨x₁, hx₁⟩ := hf false
    obtain ⟨x₂, hx₂⟩ := hf true
    exact ⟨⟨x₁, x₂, hx₁.trans hx₂.symm⟩⟩

theorem gluedView_induces_pairwiseOverlapAgree
    {Inner₁ : Type u} {Inner₂ : Type v} {Outer : Type w}
    {v₁ : View Inner₁ Outer} {v₂ : View Inner₂ Outer}
    (g : GluedView v₁ v₂) :
    let σ : (b : Bool) → LocalSection (twoPatchAtlas v₁ v₂) b := fun b =>
      match b with
      | false => ⟨fun _ => v₁.proj g.left, ⟨g.left, rfl⟩⟩
      | true => ⟨fun _ => v₂.proj g.right, ⟨g.right, rfl⟩⟩
    PairwiseOverlapAgree (twoPatchAtlas v₁ v₂) σ := by
  intro σ b₁ b₂ _ _ _
  cases b₁ <;> cases b₂
  · rfl
  · exact g.glued
  · exact g.glued.symm
  · rfl

/-! ## 3. Concrete 0-Axiom Möbius 3-Cycle Bundle (`MobiusTriCycle`) -/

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

/-- Trivial transitions on `p0`, `p1` (`v0 = v1`, `v1 = v2`) and parity-flipping twist on `p2`
(`v0 = !v2`). -/
def mobiusAdmissible : TriPatch → (TriClaim → Bool) → Prop
  | .p0, s => s .v0 = s .v1
  | .p1, s => s .v1 = s .v2
  | .p2, s => s .v0 = !(s .v2)

/-- Concrete 0-axiom Möbius 3-cycle bundle as a `HorizonAtlas`. -/
def mobiusAtlas : HorizonAtlas TriPatch TriClaim Bool where
  covers := mobiusCovers
  admissible := mobiusAdmissible

/-- Home patch assigning each `TriClaim` to a covering patch. -/
def mobiusHome : TriClaim → TriPatch
  | .v0 => .p0
  | .v1 => .p1
  | .v2 => .p2

theorem mobiusHome_covers : ∀ c : TriClaim, mobiusAtlas.covers (mobiusHome c) c
  | .v0 => .inl rfl
  | .v1 => .inl rfl
  | .v2 => .inl rfl

theorem mobius_atlas_local : AtlasLocal mobiusAtlas := by
  intro k s s' hSame hAdm
  cases k with
  | p0 =>
    have h0 : s .v0 = s' .v0 := hSame .v0 (.inl rfl)
    have h1 : s .v1 = s' .v1 := hSame .v1 (.inr rfl)
    exact h0.symm.trans (hAdm.trans h1)
  | p1 =>
    have h1 : s .v1 = s' .v1 := hSame .v1 (.inl rfl)
    have h2 : s .v2 = s' .v2 := hSame .v2 (.inr rfl)
    exact h1.symm.trans (hAdm.trans h2)
  | p2 =>
    have h0 : s .v0 = s' .v0 := hSame .v0 (.inr rfl)
    have h2 : s .v2 = s' .v2 := hSame .v2 (.inl rfl)
    exact h0.symm.trans (hAdm.trans (congrArg Bool.not h2))

theorem mobius_local_triviality : LocalTriviality mobiusAtlas := by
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
        refine ⟨fun x => match x with | .v0 => !b | .v1 => false | .v2 => b, rfl, rfl⟩
      | inr h0 =>
        subst h0
        refine ⟨fun x => match x with | .v0 => b | .v1 => false | .v2 => !b, ?_, rfl⟩
        cases b <;> rfl

theorem mobius_pairwise_overlap_consistent : PairwiseOverlapConsistent mobiusAtlas := by
  intro k₁ k₂
  cases k₁ <;> cases k₂
  · refine ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
  · refine ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
  · refine ⟨⟨fun _ => false, rfl⟩,
      ⟨fun x => match x with | .v0 => false | .v1 => true | .v2 => true, rfl⟩,
      fun c h1 h2 => ?_⟩
    cases c with
    | v0 => rfl
    | v1 => cases h2 with | inl h => exact nomatch h | inr h => exact nomatch h
    | v2 => cases h1 with | inl h => exact nomatch h | inr h => exact nomatch h
  · refine ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
  · refine ⟨⟨fun _ => false, rfl⟩, ⟨fun _ => false, rfl⟩, fun _ _ _ => rfl⟩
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
  · refine ⟨⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, rfl⟩,
      ⟨fun x => match x with | .v0 => true | .v1 => false | .v2 => false, rfl⟩,
      fun _ _ _ => rfl⟩

/-- Explicit Möbius 3-cycle transport loop `v0 → v1 → v2 → v0` whose holonomy flips parity (`!b`). -/
def mobiusTwistHolonomy : TwistHolonomy mobiusAtlas where
  base := TriClaim.v0
  loop :=
    .cons ⟨TriPatch.p0, .inl rfl, .inr rfl, id, fun _ h => h.symm⟩
      (.cons ⟨TriPatch.p1, .inl rfl, .inr rfl, id, fun _ h => h.symm⟩
        (.cons ⟨TriPatch.p2, .inl rfl, .inr rfl, Bool.not, fun _ h => h⟩
          (.nil TriClaim.v0)))
  noFixpoint b hEq := by
    cases b with
    | false => exact Bool.noConfusion hEq
    | true => exact Bool.noConfusion hEq

theorem mobius_twist_holonomy_flips :
    ∀ b : Bool, mobiusTwistHolonomy.loop.holonomy b = !b :=
  fun b => by cases b <;> rfl

theorem mobius_tricycle_locally_valid_no_global :
    LocalTriviality mobiusAtlas ∧
    PairwiseOverlapConsistent mobiusAtlas ∧
    ¬ GlobalSection mobiusAtlas :=
  ⟨mobius_local_triviality,
   mobius_pairwise_overlap_consistent,
   twistHolonomy_refutes_globalSection mobiusTwistHolonomy⟩

/-! ## 4. Zero-Duplication Downward Bridges to `Becoming.Context` -/

/-- Lift any `Becoming.Contextual S K C V` at configuration `s` to a `HorizonAtlas K C V`. -/
def contextualAtlas {S : Type u} {K : Type v} {C : Type w} {V : Type z}
    (X : Becoming.Contextual S K C V) (s : S) : HorizonAtlas K C V where
  covers := X.within
  admissible k v := ∀ c, X.within k c → v c = X.shows s k c

theorem contextualAtlas_local {S : Type u} {K : Type v} {C : Type w} {V : Type z}
    (X : Becoming.Contextual S K C V) (s : S) :
    AtlasLocal (contextualAtlas X s) :=
  fun _ _ _ hSame hAdm c hc => (hSame c hc).symm.trans (hAdm c hc)

theorem horizonAtlas_glues_iff_contextual_glues
    {S : Type u} {K : Type v} {C : Type w} {V : Type z}
    (X : Becoming.Contextual S K C V) (s : S) :
    GlobalSection (contextualAtlas X s) ↔ X.Glues s :=
  ⟨fun ⟨g, hg⟩ => ⟨g, fun k c hc => (hg k c hc).symm⟩,
   fun ⟨v, hv⟩ => ⟨v, fun k c hc => (hv k c hc).symm⟩⟩

/-- Canonical local sections induced by `X.shows s k` at each context `k`. -/
def contextualLocalSections {S : Type u} {K : Type v} {C : Type w} {V : Type z}
    (X : Becoming.Contextual S K C V) (s : S) (k : K) :
    LocalSection (contextualAtlas X s) k where
  sec := X.shows s k
  valid _ _ := rfl

theorem contextual_agree_iff_pairwiseOverlapAgree
    {S : Type u} {K : Type v} {C : Type w} {V : Type z}
    (X : Becoming.Contextual S K C V) (s : S) :
    PairwiseOverlapAgree (contextualAtlas X s) (contextualLocalSections X s) ↔ X.Agree s :=
  Iff.rfl

theorem horizonAtlas_contextual_glues_iff_agree
    {S : Type u} {K : Type v} {C : Type w} {V : Type z}
    (X : Becoming.Contextual S K C V) (home : C → K) (covers : ∀ c, X.within (home c) c) (s : S) :
    GlobalSection (contextualAtlas X s) ↔
    PairwiseOverlapAgree (contextualAtlas X s) (contextualLocalSections X s) :=
  (horizonAtlas_glues_iff_contextual_glues X s).trans
    ((X.glues_iff_agree home covers s).trans (contextual_agree_iff_pairwiseOverlapAgree X s).symm)

/-- Lift `Becoming.Specker` (three boxes, pairwise openings) directly into `HorizonAtlas`. -/
def speckerAtlas : HorizonAtlas Becoming.Specker.Opening Becoming.Specker.Box Bool where
  covers := Becoming.Specker.within
  admissible := Becoming.Specker.support

/-- Home opening covering each `Specker.Box`. -/
def speckerHome : Becoming.Specker.Box → Becoming.Specker.Opening
  | .a => .ab
  | .b => .bc
  | .c => .ca

theorem speckerHome_covers : ∀ x : Becoming.Specker.Box, speckerAtlas.covers (speckerHome x) x
  | .a => .inl rfl
  | .b => .inl rfl
  | .c => .inl rfl

private theorem specker_local_from_unforced (k : Becoming.Specker.Opening) (x : Becoming.Specker.Box)
    (hx : Becoming.Specker.within k x) (b : Bool) :
    ∃ s : LocalSection speckerAtlas k, s.sec x = b :=
  let ⟨v, hv, hvb⟩ := Becoming.Specker.unforced k x b hx
  ⟨⟨v, hv⟩, hvb⟩

theorem specker_horizon_locally_valid_no_global :
    AtlasLocal speckerAtlas ∧
    LocalTriviality speckerAtlas ∧
    PairwiseOverlapConsistent speckerAtlas ∧
    ¬ GlobalSection speckerAtlas ∧
    ¬ GlobalSection (contextualAtlas Becoming.Specker.world ()) := by
  refine ⟨Becoming.Specker.local_, ?_, ?_, Becoming.Specker.noGlobal, ?_⟩
  · refine ⟨fun k => ?_, Becoming.Specker.unforced⟩
    obtain ⟨s, _⟩ := specker_local_from_unforced k (Becoming.Specker.first k) (.inl rfl) true
    exact ⟨s⟩
  · intro k₁ k₂
    cases k₁ <;> cases k₂
    · obtain ⟨s, _⟩ := specker_local_from_unforced .ab .a (.inl rfl) true
      exact ⟨s, s, fun _ _ _ => rfl⟩
    · obtain ⟨s₁, h1⟩ := specker_local_from_unforced .ab .b (.inr rfl) true
      obtain ⟨s₂, h2⟩ := specker_local_from_unforced .bc .b (.inl rfl) true
      refine ⟨s₁, s₂, fun bx hc1 hc2 => ?_⟩
      cases bx with
      | a => cases hc2 with | inl h => exact nomatch h | inr h => exact nomatch h
      | b => exact h1.trans h2.symm
      | c => cases hc1 with | inl h => exact nomatch h | inr h => exact nomatch h
    · obtain ⟨s₁, h1⟩ := specker_local_from_unforced .ab .a (.inl rfl) true
      obtain ⟨s₂, h2⟩ := specker_local_from_unforced .ca .a (.inr rfl) true
      refine ⟨s₁, s₂, fun bx hc1 hc2 => ?_⟩
      cases bx with
      | a => exact h1.trans h2.symm
      | b => cases hc2 with | inl h => exact nomatch h | inr h => exact nomatch h
      | c => cases hc1 with | inl h => exact nomatch h | inr h => exact nomatch h
    · obtain ⟨s₁, h1⟩ := specker_local_from_unforced .bc .b (.inl rfl) true
      obtain ⟨s₂, h2⟩ := specker_local_from_unforced .ab .b (.inr rfl) true
      refine ⟨s₁, s₂, fun bx hc1 hc2 => ?_⟩
      cases bx with
      | a => cases hc1 with | inl h => exact nomatch h | inr h => exact nomatch h
      | b => exact h1.trans h2.symm
      | c => cases hc2 with | inl h => exact nomatch h | inr h => exact nomatch h
    · obtain ⟨s, _⟩ := specker_local_from_unforced .bc .b (.inl rfl) true
      exact ⟨s, s, fun _ _ _ => rfl⟩
    · obtain ⟨s₁, h1⟩ := specker_local_from_unforced .bc .c (.inr rfl) true
      obtain ⟨s₂, h2⟩ := specker_local_from_unforced .ca .c (.inl rfl) true
      refine ⟨s₁, s₂, fun bx hc1 hc2 => ?_⟩
      cases bx with
      | a => cases hc1 with | inl h => exact nomatch h | inr h => exact nomatch h
      | b => cases hc2 with | inl h => exact nomatch h | inr h => exact nomatch h
      | c => exact h1.trans h2.symm
    · obtain ⟨s₁, h1⟩ := specker_local_from_unforced .ca .a (.inr rfl) true
      obtain ⟨s₂, h2⟩ := specker_local_from_unforced .ab .a (.inl rfl) true
      refine ⟨s₁, s₂, fun bx hc1 hc2 => ?_⟩
      cases bx with
      | a => exact h1.trans h2.symm
      | b => cases hc1 with | inl h => exact nomatch h | inr h => exact nomatch h
      | c => cases hc2 with | inl h => exact nomatch h | inr h => exact nomatch h
    · obtain ⟨s₁, h1⟩ := specker_local_from_unforced .ca .c (.inl rfl) true
      obtain ⟨s₂, h2⟩ := specker_local_from_unforced .bc .c (.inr rfl) true
      refine ⟨s₁, s₂, fun bx hc1 hc2 => ?_⟩
      cases bx with
      | a => cases hc2 with | inl h => exact nomatch h | inr h => exact nomatch h
      | b => cases hc1 with | inl h => exact nomatch h | inr h => exact nomatch h
      | c => exact h1.trans h2.symm
    · obtain ⟨s, _⟩ := specker_local_from_unforced .ca .c (.inl rfl) true
      exact ⟨s, s, fun _ _ _ => rfl⟩
  · intro hGl
    exact Becoming.Specker.not_glues ((horizonAtlas_glues_iff_contextual_glues _ _).mp hGl)

/-- Lift `Becoming.Square` (Mermin–Peres magic square) directly into `HorizonAtlas`. -/
def squareAtlas : HorizonAtlas Becoming.Square.Line Becoming.Square.Cell Bool where
  covers := Becoming.Square.within
  admissible := Becoming.Square.support

/-- Home row line covering each `Square.Cell`. -/
def squareHome (p : Becoming.Square.Cell) : Becoming.Square.Line :=
  .row p.1

theorem squareHome_covers : ∀ p : Becoming.Square.Cell, squareAtlas.covers (squareHome p) p :=
  fun _ => rfl

theorem square_horizon_locally_valid_no_global :
    AtlasLocal squareAtlas ∧
    LocalTriviality squareAtlas ∧
    PairwiseOverlapConsistent squareAtlas ∧
    ¬ GlobalSection squareAtlas := by
  refine ⟨Becoming.Square.local_, ?_, ?_, Becoming.Square.noGlobal⟩
  · refine ⟨fun l => ?_, Becoming.Square.unforced⟩
    obtain ⟨v, hv, _⟩ :=
      Becoming.Square.unforced l (Becoming.Square.at_ l Becoming.Square.i0) true
        (Becoming.Square.within_at l Becoming.Square.i0)
    exact ⟨⟨v, hv⟩⟩
  · intro l₁ l₂
    cases l₁ with
    | row i₁ =>
      cases l₂ with
      | row i₂ =>
        obtain ⟨v₁, hv₁, _⟩ := Becoming.Square.unforced (.row i₁) (i₁, Becoming.Square.i0) true rfl
        obtain ⟨v₂, hv₂, _⟩ := Becoming.Square.unforced (.row i₂) (i₂, Becoming.Square.i0) true rfl
        by_cases hEq : i₁ = i₂
        · subst hEq
          exact ⟨⟨v₁, hv₁⟩, ⟨v₁, hv₁⟩, fun _ _ _ => rfl⟩
        · exact ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, fun _ hp₁ hp₂ =>
            False.elim (hEq (hp₁.symm.trans hp₂))⟩
      | column j₂ =>
        obtain ⟨v₁, hv₁, h1⟩ := Becoming.Square.unforced (.row i₁) (i₁, j₂) true rfl
        obtain ⟨v₂, hv₂, h2⟩ := Becoming.Square.unforced (.column j₂) (i₁, j₂) true rfl
        refine ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, fun p hp₁ hp₂ => ?_⟩
        cases p with
        | mk r c =>
          change r = i₁ at hp₁
          change c = j₂ at hp₂
          subst hp₁
          subst hp₂
          exact h1.trans h2.symm
    | column j₁ =>
      cases l₂ with
      | row i₂ =>
        obtain ⟨v₁, hv₁, h1⟩ := Becoming.Square.unforced (.column j₁) (i₂, j₁) true rfl
        obtain ⟨v₂, hv₂, h2⟩ := Becoming.Square.unforced (.row i₂) (i₂, j₁) true rfl
        refine ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, fun p hp₁ hp₂ => ?_⟩
        cases p with
        | mk r c =>
          change c = j₁ at hp₁
          change r = i₂ at hp₂
          subst hp₁
          subst hp₂
          exact h1.trans h2.symm
      | column j₂ =>
        obtain ⟨v₁, hv₁, _⟩ := Becoming.Square.unforced (.column j₁) (Becoming.Square.i0, j₁) true rfl
        obtain ⟨v₂, hv₂, _⟩ := Becoming.Square.unforced (.column j₂) (Becoming.Square.i0, j₂) true rfl
        by_cases hEq : j₁ = j₂
        · subst hEq
          exact ⟨⟨v₁, hv₁⟩, ⟨v₁, hv₁⟩, fun _ _ _ => rfl⟩
        · exact ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩, fun _ hp₁ hp₂ =>
            False.elim (hEq (hp₁.symm.trans hp₂))⟩

/-! ## 5. P1 × P3 Unification: Twisted Atlas Refutes Flat Context-Free `LueV` -/

/-- A covered `(patch, claim, val)` triple on `A`. -/
structure CoveredVal {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) where
  patch : Patch
  claim : Claim
  val : Val
  covered : A.covers patch claim

/-- Horizon projection forgetting which patch `Patch` hosts a covered claim-value pair `(Claim × Val)`. -/
def patchForgetView {Patch : Type u} {Claim : Type v} {Val : Type w}
    (A : HorizonAtlas Patch Claim Val) : View (CoveredVal A) (Claim × Val) where
  proj p := (p.claim, p.val)

/-- Flat patch-indexed realization predicate for a local section family `σ`. -/
def FlatSectionPred {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} (σ : (k : Patch) → LocalSection A k) :
    CoveredVal A → Prop :=
  fun p => (σ p.patch).sec p.claim = p.val

theorem pairwiseOverlapAgree_iff_flat_lueV
    {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} (σ : (k : Patch) → LocalSection A k) :
    PairwiseOverlapAgree A σ ↔ LueV (patchForgetView A) (FlatSectionPred σ) := by
  constructor
  · intro hAgree p hp q hEq
    have hc : p.claim = q.claim := congrArg Prod.fst hEq
    have hv : p.val = q.val := congrArg Prod.snd hEq
    have hSec : (σ p.patch).sec p.claim = (σ q.patch).sec p.claim :=
      hAgree p.patch q.patch p.claim p.covered (hc ▸ q.covered)
    show (σ q.patch).sec q.claim = q.val
    rw [← hc, ← hSec, hp, hv]
  · intro hLue k₁ k₂ c h1 h2
    have hAt1 : FlatSectionPred σ ⟨k₁, c, (σ k₁).sec c, h1⟩ := rfl
    exact (hLue ⟨k₁, c, (σ k₁).sec c, h1⟩ hAt1 ⟨k₂, c, (σ k₁).sec c, h2⟩ rfl).symm

/-- **P1 × P3 Unification (`twisted_atlas_refutes_flat_lueV`, `0` axioms):**
Over any local covering atlas without a global section, no local section family `σ` admits a
flat context-free `LueV` summary (nor any exact context-free factor `Q : (Claim × Val) → Prop`). -/
theorem twisted_atlas_refutes_flat_lueV
    {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val}
    (hLoc : AtlasLocal A) (home : Claim → Patch) (hCov : ∀ c, A.covers (home c) c)
    (hNoGlobal : ¬ GlobalSection A)
    (σ : (k : Patch) → LocalSection A k) :
    ¬ LueV (patchForgetView A) (FlatSectionPred σ) ∧
    ¬ ∃ Q : (Claim × Val) → Prop,
      ∀ p : CoveredVal A, FlatSectionPred σ p ↔ pullback (patchForgetView A) Q p := by
  have hNotLue : ¬ LueV (patchForgetView A) (FlatSectionPred σ) := by
    intro hLue
    exact hNoGlobal
      (horizonAtlas_pairwiseOverlapAgree_implies_globalSection hLoc home hCov σ
        ((pairwiseOverlapAgree_iff_flat_lueV σ).mpr hLue))
  exact ⟨hNotLue, fun hEx =>
    hNotLue ((lueV_iff_exact_factor (patchForgetView A) (FlatSectionPred σ)).mpr hEx)⟩

/-- Any overlap conflict in `σ` yields an explicit P1 `QueV` fiber split under `patchForgetView`. -/
theorem overlap_conflict_gives_queV
    {Patch : Type u} {Claim : Type v} {Val : Type w}
    {A : HorizonAtlas Patch Claim Val} (σ : (k : Patch) → LocalSection A k)
    {k₁ k₂ : Patch} {c : Claim}
    (h1 : A.covers k₁ c) (h2 : A.covers k₂ c) (hNe : (σ k₁).sec c ≠ (σ k₂).sec c) :
    QueV (patchForgetView A) (FlatSectionPred σ) (c, (σ k₁).sec c) :=
  ⟨⟨⟨k₁, c, (σ k₁).sec c, h1⟩, rfl, rfl⟩,
   ⟨⟨k₂, c, (σ k₁).sec c, h2⟩, rfl, fun hFlat => hNe hFlat.symm⟩⟩

theorem mobius_refutes_flat_lueV (σ : (k : TriPatch) → LocalSection mobiusAtlas k) :
    ¬ LueV (patchForgetView mobiusAtlas) (FlatSectionPred σ) ∧
    ¬ ∃ Q : (TriClaim × Bool) → Prop,
      ∀ p : CoveredVal mobiusAtlas, FlatSectionPred σ p ↔ pullback (patchForgetView mobiusAtlas) Q p :=
  twisted_atlas_refutes_flat_lueV
    mobius_atlas_local mobiusHome mobiusHome_covers
    mobius_tricycle_locally_valid_no_global.2.2 σ

theorem specker_refutes_flat_lueV
    (σ : (k : Becoming.Specker.Opening) → LocalSection speckerAtlas k) :
    ¬ LueV (patchForgetView speckerAtlas) (FlatSectionPred σ) ∧
    ¬ ∃ Q : (Becoming.Specker.Box × Bool) → Prop,
      ∀ p : CoveredVal speckerAtlas, FlatSectionPred σ p ↔ pullback (patchForgetView speckerAtlas) Q p :=
  twisted_atlas_refutes_flat_lueV
    specker_horizon_locally_valid_no_global.1 speckerHome speckerHome_covers
    specker_horizon_locally_valid_no_global.2.2.2.1 σ

theorem square_refutes_flat_lueV
    (σ : (k : Becoming.Square.Line) → LocalSection squareAtlas k) :
    ¬ LueV (patchForgetView squareAtlas) (FlatSectionPred σ) ∧
    ¬ ∃ Q : (Becoming.Square.Cell × Bool) → Prop,
      ∀ p : CoveredVal squareAtlas, FlatSectionPred σ p ↔ pullback (patchForgetView squareAtlas) Q p :=
  twisted_atlas_refutes_flat_lueV
    square_horizon_locally_valid_no_global.1 squareHome squareHome_covers
    square_horizon_locally_valid_no_global.2.2.2 σ

end WenLi
