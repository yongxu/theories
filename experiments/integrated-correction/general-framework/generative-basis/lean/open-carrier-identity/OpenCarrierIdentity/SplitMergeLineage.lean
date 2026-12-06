import Becoming.CoreHelpers
import Becoming.Kernel.Modal

/-!
# Heterogeneous Split-Merge Lineage Spans (`OpenCarrierIdentity.SplitMergeLineage`)

Pure `0`-axiom, `Init`-only formalization of type-changing open-carrier lineage transitions
depending only on `Becoming.CoreHelpers` and `Becoming.Kernel.Modal` (`0` axioms, `0` `propext`,
`0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings).

Unlike fixed-index `Becoming.Reidentify` (which fixes a single carrier `X` and demands a
stepwise bijection) and unlike `OpenCarrierEmergence.OpenCarrierWeb` (which fixes an ambient
`Nat`-indexed family `Form : Nat → Type` ahead of time), `CarrierStep C₁ C₂` relates arbitrary
distinct carrier types `C₁` and `C₂` via a bare binary lineage span `link : C₁ → C₂ → Prop` with
no forced totality, functionality, injectivity, or surjectivity.

## What this module establishes
1. **Type-Changing Relational Spans (`CarrierStep`, `SpanId`, `SpanComp`, `SpanConverse`):**
   - Arbitrary heterogeneous step transitions `CarrierStep (C₁ C₂ : Type)` with relational
     equivalence `SpanEquiv`, refinement `SpanRefines`, associativity `spanComp_assoc`, identity
     laws `spanComp_id_left`/`spanComp_id_right`, congruence, monotonicity, and converse duality.
2. **Multi-Step Heterogeneous Chains (`LineageChain`, `LineageTrace`):**
   - Constructive type-indexed trajectory chains `LineageChain C₁ C₂` traversing arbitrary
     varying carrier types, with `collapse`, `append`, `snoc`, `reverse`, exact associative
     concatenation `append_assoc`, `collapse_append`, `collapse_reverse`, and explicit path
     witnesses `LineageTrace` (`collapse_link_iff_nonempty_trace`).
3. **Structural Transition Classifiers & Constructors:**
   - Birth (`IsBirthSpan`: `0 → 1` unlinked successor), death (`IsDeathSpan`: `1 → 0` unlinked
     predecessor), split (`IsSplitPair`, `IsSplitSpan`: `1 → k`), merge (`IsMergePair`,
     `IsMergeSpan`: `k → 1`), and coupled chimeric recombination (`IsChimericRecomb`,
     `IsCompleteChimeric`: `m → n`).
   - Explicit constructors (`birthExtensionStep`, `deathRestrictionStep`, `forkStep`, `mergeStep`,
     `chimericMixStep`, `functionalStep`, `subStep`, `completeSpan`), converse dualities,
     composition propagation laws, `Becoming.Kernel.Modal.Closed` inheritance bridge, and a
     concrete heterogeneous cardinality-shifting witness (`heterogeneous_no_fixed_bijection`).

## Scope and Limitations (Rule 2)
- Formalizes finite-step and multi-step relational lineage topology over arbitrary Lean `Type`s.
- Does not establish empirical correspondence with biological or engineered systems, nor infer
  eternal persistence from finite prefixes, nor assert normative standing (`独 ⊭`).
-/

namespace OpenCarrierIdentity

open Becoming
open Becoming.Kernel.Modal

/-! ## 1. Type-Changing Relational Spans and Composition Laws -/

/-- An arbitrary type-changing lineage transition from carrier `C₁` to carrier `C₂`, equipped
solely with a binary relational span `link` (no fixed ambient carrier, no forced bijection). -/
structure CarrierStep (C₁ C₂ : Type) : Type where
  link : C₁ → C₂ → Prop

/-- Identity relational span on a carrier `C`. -/
def SpanId (C : Type) : CarrierStep C C where
  link x y := x = y

/-- Heterogeneous relational composition of two compatible carrier steps. -/
def SpanComp {C₁ C₂ C₃ : Type} (S₁ : CarrierStep C₁ C₂) (S₂ : CarrierStep C₂ C₃) :
    CarrierStep C₁ C₃ where
  link x z := ∃ y : C₂, S₁.link x y ∧ S₂.link y z

/-- Relational converse (time-reversed provenance span) of a `CarrierStep`. -/
def SpanConverse {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) : CarrierStep C₂ C₁ where
  link y x := S.link x y

/-- Relational inclusion (refinement) between two spans over the same endpoints. -/
def SpanRefines {C₁ C₂ : Type} (S₁ S₂ : CarrierStep C₁ C₂) : Prop :=
  ∀ x y, S₁.link x y → S₂.link x y

/-- Extensional relational equivalence of two spans without `funext` or `propext`. -/
def SpanEquiv {C₁ C₂ : Type} (S₁ S₂ : CarrierStep C₁ C₂) : Prop :=
  ∀ x y, S₁.link x y ↔ S₂.link x y

/-- Functional span induced by a total map `f : C₁ → C₂`. -/
def functionalStep {C₁ C₂ : Type} (f : C₁ → C₂) : CarrierStep C₁ C₂ where
  link x y := f x = y

/-- Restricted functional span induced by `f` on a domain predicate `D : C₁ → Prop`. -/
def subStep {C₁ C₂ : Type} (D : C₁ → Prop) (f : C₁ → C₂) : CarrierStep C₁ C₂ where
  link x y := D x ∧ f x = y

/-- Complete bipartite span linking every element of `C₁` to every element of `C₂`. -/
def completeSpan (C₁ C₂ : Type) : CarrierStep C₁ C₂ where
  link _ _ := True

/-- Empty span with no lineage links. -/
def emptySpan (C₁ C₂ : Type) : CarrierStep C₁ C₂ where
  link _ _ := False

theorem spanEquiv_refl {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) : SpanEquiv S S :=
  fun _ _ => Iff.rfl

theorem spanEquiv_symm {C₁ C₂ : Type} {S₁ S₂ : CarrierStep C₁ C₂}
    (h : SpanEquiv S₁ S₂) : SpanEquiv S₂ S₁ :=
  fun x y => (h x y).symm

theorem spanEquiv_trans {C₁ C₂ : Type} {S₁ S₂ S₃ : CarrierStep C₁ C₂}
    (h₁₂ : SpanEquiv S₁ S₂) (h₂₃ : SpanEquiv S₂ S₃) : SpanEquiv S₁ S₃ :=
  fun x y => (h₁₂ x y).trans (h₂₃ x y)

theorem spanEquiv_iff_refines {C₁ C₂ : Type} (S₁ S₂ : CarrierStep C₁ C₂) :
    SpanEquiv S₁ S₂ ↔ SpanRefines S₁ S₂ ∧ SpanRefines S₂ S₁ :=
  ⟨fun h => ⟨fun x y hl => (h x y).mp hl, fun x y hr => (h x y).mpr hr⟩,
   fun ⟨h₁₂, h₂₁⟩ x y => ⟨h₁₂ x y, h₂₁ x y⟩⟩

/-- Relational associativity of heterogeneous span composition. -/
theorem spanComp_assoc {C₁ C₂ C₃ C₄ : Type}
    (S₁ : CarrierStep C₁ C₂) (S₂ : CarrierStep C₂ C₃) (S₃ : CarrierStep C₃ C₄) :
    SpanEquiv (SpanComp (SpanComp S₁ S₂) S₃) (SpanComp S₁ (SpanComp S₂ S₃)) :=
  fun _ _ =>
    ⟨fun ⟨z, ⟨y, h₁, h₂⟩, h₃⟩ => ⟨y, h₁, z, h₂, h₃⟩,
     fun ⟨y, h₁, z, h₂, h₃⟩ => ⟨z, ⟨y, h₁, h₂⟩, h₃⟩⟩

/-- Left identity law for heterogeneous span composition. -/
theorem spanComp_id_left {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) :
    SpanEquiv (SpanComp (SpanId C₁) S) S :=
  fun _ y =>
    ⟨fun ⟨_, hEq, hLink⟩ => Eq.subst (motive := fun x => S.link x y) hEq.symm hLink,
     fun hLink => ⟨_, rfl, hLink⟩⟩

/-- Right identity law for heterogeneous span composition. -/
theorem spanComp_id_right {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) :
    SpanEquiv (SpanComp S (SpanId C₂)) S :=
  fun x _ =>
    ⟨fun ⟨_, hLink, hEq⟩ => Eq.subst (motive := fun y => S.link x y) hEq hLink,
     fun hLink => ⟨_, hLink, rfl⟩⟩

theorem spanComp_congr {C₁ C₂ C₃ : Type}
    {S₁ S₁' : CarrierStep C₁ C₂} {S₂ S₂' : CarrierStep C₂ C₃}
    (h₁ : SpanEquiv S₁ S₁') (h₂ : SpanEquiv S₂ S₂') :
    SpanEquiv (SpanComp S₁ S₂) (SpanComp S₁' S₂') :=
  fun x z =>
    ⟨fun ⟨y, a, b⟩ => ⟨y, (h₁ x y).mp a, (h₂ y z).mp b⟩,
     fun ⟨y, a, b⟩ => ⟨y, (h₁ x y).mpr a, (h₂ y z).mpr b⟩⟩

theorem spanComp_mono {C₁ C₂ C₃ : Type}
    {S₁ S₁' : CarrierStep C₁ C₂} {S₂ S₂' : CarrierStep C₂ C₃}
    (h₁ : SpanRefines S₁ S₁') (h₂ : SpanRefines S₂ S₂') :
    SpanRefines (SpanComp S₁ S₂) (SpanComp S₁' S₂') :=
  fun x z ⟨y, a, b⟩ => ⟨y, h₁ x y a, h₂ y z b⟩

theorem spanConverse_converse {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) :
    SpanEquiv (SpanConverse (SpanConverse S)) S :=
  fun _ _ => Iff.rfl

theorem spanConverse_comp {C₁ C₂ C₃ : Type}
    (S₁ : CarrierStep C₁ C₂) (S₂ : CarrierStep C₂ C₃) :
    SpanEquiv (SpanConverse (SpanComp S₁ S₂)) (SpanComp (SpanConverse S₂) (SpanConverse S₁)) :=
  fun _ _ =>
    ⟨fun ⟨y, h₁, h₂⟩ => ⟨y, h₂, h₁⟩,
     fun ⟨y, h₂, h₁⟩ => ⟨y, h₁, h₂⟩⟩

theorem functionalStep_comp {C₁ C₂ C₃ : Type} (f : C₁ → C₂) (g : C₂ → C₃) :
    SpanEquiv (SpanComp (functionalStep f) (functionalStep g)) (functionalStep (fun x => g (f x))) :=
  fun x _ =>
    ⟨fun ⟨_, hy, hz⟩ => (congrArg g hy).trans hz,
     fun h => ⟨f x, rfl, h⟩⟩

/-! ## 2. Multi-Step Heterogeneous Trajectory Chains (`LineageChain`) -/

/-- A multi-step lineage trajectory traversing an arbitrary sequence of changing carrier types
from `C₁` to `C₂`. -/
inductive LineageChain : Type → Type → Type 1 where
  | nil (C : Type) : LineageChain C C
  | cons {C₁ C₂ C₃ : Type} (step : CarrierStep C₁ C₂) (rest : LineageChain C₂ C₃) :
      LineageChain C₁ C₃

namespace LineageChain

/-- Number of transition steps in a `LineageChain`. -/
def length : {C₁ C₂ : Type} → LineageChain C₁ C₂ → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => rest.length + 1

/-- Collapse a multi-step `LineageChain` into a single composite `CarrierStep`. -/
def collapse : {C₁ C₂ : Type} → LineageChain C₁ C₂ → CarrierStep C₁ C₂
  | C, _, .nil _ => SpanId C
  | _, _, .cons step rest => SpanComp step rest.collapse

/-- Concatenate two compatible heterogeneous `LineageChain`s. -/
def append : {C₁ C₂ C₃ : Type} → LineageChain C₁ C₂ → LineageChain C₂ C₃ → LineageChain C₁ C₃
  | _, _, _, .nil _, ch₂ => ch₂
  | _, _, _, .cons step rest, ch₂ => .cons step (append rest ch₂)

/-- Append a single step at the end of a `LineageChain`. -/
def snoc {C₁ C₂ C₃ : Type} (ch : LineageChain C₁ C₂) (step : CarrierStep C₂ C₃) :
    LineageChain C₁ C₃ :=
  ch.append (.cons step (.nil C₃))

/-- Reverse a `LineageChain` by reversing every step with `SpanConverse`. -/
def reverse : {C₁ C₂ : Type} → LineageChain C₁ C₂ → LineageChain C₂ C₁
  | C, _, .nil _ => .nil C
  | _, _, .cons step rest => rest.reverse.snoc (SpanConverse step)

theorem length_append {C₁ C₂ C₃ : Type} :
    ∀ (ch₁ : LineageChain C₁ C₂) (ch₂ : LineageChain C₂ C₃),
      (ch₁.append ch₂).length = ch₁.length + ch₂.length
  | .nil _, ch₂ => (Nat.zero_add ch₂.length).symm
  | .cons _ rest, ch₂ =>
    (congrArg (· + 1) (length_append rest ch₂)).trans (Nat.add_right_comm rest.length ch₂.length 1)

theorem append_nil_right {C₁ C₂ : Type} :
    ∀ (ch : LineageChain C₁ C₂), ch.append (.nil C₂) = ch
  | .nil _ => rfl
  | .cons step rest => congrArg (LineageChain.cons step) (append_nil_right rest)

theorem append_assoc {C₁ C₂ C₃ C₄ : Type} :
    ∀ (ch₁ : LineageChain C₁ C₂) (ch₂ : LineageChain C₂ C₃) (ch₃ : LineageChain C₃ C₄),
      (ch₁.append ch₂).append ch₃ = ch₁.append (ch₂.append ch₃)
  | .nil _, _, _ => rfl
  | .cons step rest, ch₂, ch₃ => congrArg (LineageChain.cons step) (append_assoc rest ch₂ ch₃)

theorem collapse_append {C₁ C₂ C₃ : Type} :
    ∀ (ch₁ : LineageChain C₁ C₂) (ch₂ : LineageChain C₂ C₃),
      SpanEquiv (ch₁.append ch₂).collapse (SpanComp ch₁.collapse ch₂.collapse)
  | .nil C₁, ch₂ => spanEquiv_symm (spanComp_id_left ch₂.collapse)
  | .cons step rest, ch₂ =>
    spanEquiv_trans
      (spanComp_congr (spanEquiv_refl step) (collapse_append rest ch₂))
      (spanEquiv_symm (spanComp_assoc step rest.collapse ch₂.collapse))

theorem collapse_snoc {C₁ C₂ C₃ : Type} (ch : LineageChain C₁ C₂) (step : CarrierStep C₂ C₃) :
    SpanEquiv (ch.snoc step).collapse (SpanComp ch.collapse step) :=
  spanEquiv_trans
    (collapse_append ch (.cons step (.nil C₃)))
    (spanComp_congr (spanEquiv_refl ch.collapse) (spanComp_id_right step))

theorem collapse_reverse {C₁ C₂ : Type} :
    ∀ (ch : LineageChain C₁ C₂),
      SpanEquiv ch.reverse.collapse (SpanConverse ch.collapse)
  | .nil _ => fun _ _ => ⟨fun h => h.symm, fun h => h.symm⟩
  | .cons step rest =>
    have hSnoc := collapse_snoc rest.reverse (SpanConverse step)
    have hCongr := spanComp_congr (collapse_reverse rest) (spanEquiv_refl (SpanConverse step))
    have hConv := spanEquiv_symm (spanConverse_comp step rest.collapse)
    spanEquiv_trans hSnoc (spanEquiv_trans hCongr hConv)

end LineageChain

/-- Constructive multi-step trajectory witness picking an intermediate state in every carrier
along a `LineageChain`. -/
inductive LineageTrace : {C₁ C₂ : Type} → LineageChain C₁ C₂ → C₁ → C₂ → Type 1 where
  | here (C : Type) (x : C) : LineageTrace (.nil C) x x
  | step {C₁ C₂ C₃ : Type} {S : CarrierStep C₁ C₂} {rest : LineageChain C₂ C₃}
      {x : C₁} {y : C₂} {z : C₃} (h : S.link x y) (tail : LineageTrace rest y z) :
      LineageTrace (.cons S rest) x z

theorem lineageTrace_to_collapse_link {C₁ C₂ : Type} :
    ∀ {ch : LineageChain C₁ C₂} {x : C₁} {z : C₂},
      LineageTrace ch x z → ch.collapse.link x z
  | .nil _, _, _, .here _ _ => rfl
  | .cons _ _, _, _, .step h tail => ⟨_, h, lineageTrace_to_collapse_link tail⟩

theorem collapse_link_to_nonempty_trace {C₁ C₂ : Type} :
    ∀ {ch : LineageChain C₁ C₂} {x : C₁} {z : C₂},
      ch.collapse.link x z → Nonempty (LineageTrace ch x z)
  | .nil C, x, _, rfl => ⟨.here C x⟩
  | .cons _ _, _, _, h =>
    match h with
    | ⟨_, hxy, hRest⟩ =>
      match collapse_link_to_nonempty_trace hRest with
      | ⟨tail⟩ => ⟨.step hxy tail⟩

theorem collapse_link_iff_nonempty_trace {C₁ C₂ : Type} (ch : LineageChain C₁ C₂) (x : C₁) (z : C₂) :
    ch.collapse.link x z ↔ Nonempty (LineageTrace ch x z) :=
  ⟨collapse_link_to_nonempty_trace, fun ⟨t⟩ => lineageTrace_to_collapse_link t⟩

/-! ## 3. Structural Transition Classifiers and Constructors over Spans -/

/-- Whether `y : C₂` has at least one linked predecessor in `C₁`. -/
def HasPredecessor {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (y : C₂) : Prop :=
  ∃ x : C₁, S.link x y

/-- Whether `x : C₁` has at least one linked successor in `C₂`. -/
def HasSuccessor {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (x : C₁) : Prop :=
  ∃ y : C₂, S.link x y

/-- **Birth (`0 → 1`):** `y : C₂` is an unlinked successor with no predecessor in `C₁`. -/
def IsBirthSpan {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (y : C₂) : Prop :=
  ∀ x : C₁, ¬ S.link x y

/-- **Death (`1 → 0`):** `x : C₁` is an unlinked predecessor with no successor in `C₂`. -/
def IsDeathSpan {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (x : C₁) : Prop :=
  ∀ y : C₂, ¬ S.link x y

/-- Two distinct successors `y₁ ≠ y₂` both linked from `x`. -/
def IsSplitPair {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (x : C₁) (y₁ y₂ : C₂) : Prop :=
  y₁ ≠ y₂ ∧ S.link x y₁ ∧ S.link x y₂

/-- **Split (`1 → k`, `k ≥ 2`):** `x : C₁` links to a `Distinct` list `ys` of at least two
successors in `C₂`. -/
structure IsSplitSpan {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (x : C₁) (ys : List C₂) : Prop where
  ysDistinct : Distinct ys
  two_le_targets : 2 ≤ ys.length
  all_linked : ∀ y, y ∈ ys → S.link x y

/-- Two distinct predecessors `x₁ ≠ x₂` both linked into `y`. -/
def IsMergePair {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (x₁ x₂ : C₁) (y : C₂) : Prop :=
  x₁ ≠ x₂ ∧ S.link x₁ y ∧ S.link x₂ y

/-- **Merge (`k → 1`, `k ≥ 2`):** a `Distinct` list `xs` of at least two predecessors in `C₁`
all link into successor `y : C₂`. -/
structure IsMergeSpan {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (xs : List C₁) (y : C₂) : Prop where
  xsDistinct : Distinct xs
  two_le_sources : 2 ≤ xs.length
  all_linked : ∀ x, x ∈ xs → S.link x y

/-- **Chimeric Recombination (`m → n`, `m, n ≥ 2`):** coupled many-to-many transition between
`Distinct` slices `xs : List C₁` and `ys : List C₂` witnessing both splitting and merging across
active participants. -/
structure IsChimericRecomb {C₁ C₂ : Type} (S : CarrierStep C₁ C₂)
    (xs : List C₁) (ys : List C₂) : Prop where
  xsDistinct : Distinct xs
  ysDistinct : Distinct ys
  two_le_sources : 2 ≤ xs.length
  two_le_targets : 2 ≤ ys.length
  each_source_active : ∀ x, x ∈ xs → ∃ y, y ∈ ys ∧ S.link x y
  each_target_active : ∀ y, y ∈ ys → ∃ x, x ∈ xs ∧ S.link x y
  has_split : ∃ x y₁ y₂, x ∈ xs ∧ y₁ ∈ ys ∧ y₂ ∈ ys ∧ IsSplitPair S x y₁ y₂
  has_merge : ∃ x₁ x₂ y, x₁ ∈ xs ∧ x₂ ∈ xs ∧ y ∈ ys ∧ IsMergePair S x₁ x₂ y

/-- Complete `m → n` chimeric recombination where every `x ∈ xs` links to every `y ∈ ys`. -/
structure IsCompleteChimeric {C₁ C₂ : Type} (S : CarrierStep C₁ C₂)
    (xs : List C₁) (ys : List C₂) : Prop where
  xsDistinct : Distinct xs
  ysDistinct : Distinct ys
  two_le_sources : 2 ≤ xs.length
  two_le_targets : 2 ≤ ys.length
  all_cross_linked : ∀ x, x ∈ xs → ∀ y, y ∈ ys → S.link x y

theorem isBirthSpan_iff_not_hasPredecessor {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (y : C₂) :
    IsBirthSpan S y ↔ ¬ HasPredecessor S y :=
  ⟨fun hb ⟨x, hx⟩ => hb x hx, fun hnh x hx => hnh ⟨x, hx⟩⟩

theorem isDeathSpan_iff_not_hasSuccessor {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (x : C₁) :
    IsDeathSpan S x ↔ ¬ HasSuccessor S x :=
  ⟨fun hd ⟨y, hy⟩ => hd y hy, fun hnh y hy => hnh ⟨y, hy⟩⟩

theorem isBirthSpan_converse_iff_isDeathSpan {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (x : C₁) :
    IsBirthSpan (SpanConverse S) x ↔ IsDeathSpan S x :=
  Iff.rfl

theorem isDeathSpan_converse_iff_isBirthSpan {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (y : C₂) :
    IsDeathSpan (SpanConverse S) y ↔ IsBirthSpan S y :=
  Iff.rfl

theorem isSplitSpan_converse_iff_isMergeSpan {C₁ C₂ : Type}
    (S : CarrierStep C₁ C₂) (x : C₁) (ys : List C₂) :
    IsMergeSpan (SpanConverse S) ys x ↔ IsSplitSpan S x ys :=
  ⟨fun ⟨hd, hlen, hlink⟩ => ⟨hd, hlen, hlink⟩,
   fun ⟨hd, hlen, hlink⟩ => ⟨hd, hlen, hlink⟩⟩

theorem isChimericRecomb_converse {C₁ C₂ : Type}
    (S : CarrierStep C₁ C₂) (xs : List C₁) (ys : List C₂) :
    IsChimericRecomb (SpanConverse S) ys xs ↔ IsChimericRecomb S xs ys :=
  ⟨fun h =>
     ⟨h.ysDistinct, h.xsDistinct, h.two_le_targets, h.two_le_sources,
      h.each_target_active, h.each_source_active,
      match h.has_merge with
      | ⟨y₁, y₂, x, hy₁, hy₂, hx, hne, hl₁, hl₂⟩ => ⟨x, y₁, y₂, hx, hy₁, hy₂, hne, hl₁, hl₂⟩,
      match h.has_split with
      | ⟨y, x₁, x₂, hy, hx₁, hx₂, hne, hl₁, hl₂⟩ => ⟨x₁, x₂, y, hx₁, hx₂, hy, hne, hl₁, hl₂⟩⟩,
   fun h =>
     ⟨h.ysDistinct, h.xsDistinct, h.two_le_targets, h.two_le_sources,
      h.each_target_active, h.each_source_active,
      match h.has_merge with
      | ⟨x₁, x₂, y, hx₁, hx₂, hy, hne, hl₁, hl₂⟩ => ⟨y, x₁, x₂, hy, hx₁, hx₂, hne, hl₁, hl₂⟩,
      match h.has_split with
      | ⟨x, y₁, y₂, hx, hy₁, hy₂, hne, hl₁, hl₂⟩ => ⟨y₁, y₂, x, hy₁, hy₂, hx, hne, hl₁, hl₂⟩⟩⟩

/-- Extract two distinct members from any `List` of length `≥ 2`. -/
theorem two_distinct_members_of_two_le {α : Type} :
    ∀ {xs : List α}, Distinct xs → 2 ≤ xs.length → ∃ a b, a ∈ xs ∧ b ∈ xs ∧ a ≠ b
  | [], _, hlen => absurd hlen (Nat.not_succ_le_zero 1)
  | [_], _, hlen => absurd (Nat.le_of_succ_le_succ hlen) (Nat.not_succ_le_zero 0)
  | a :: b :: _, ⟨hFresh, _⟩, _ =>
    ⟨a, b, .head _, .tail _ (.head _), fun hEq => hFresh (hEq ▸ .head _)⟩

/-- Every complete `m → n` bipartite span (`m, n ≥ 2`) realizes `IsChimericRecomb`. -/
theorem IsCompleteChimeric.toChimericRecomb {C₁ C₂ : Type} {S : CarrierStep C₁ C₂}
    {xs : List C₁} {ys : List C₂} (h : IsCompleteChimeric S xs ys) :
    IsChimericRecomb S xs ys :=
  match two_distinct_members_of_two_le h.xsDistinct h.two_le_sources,
        two_distinct_members_of_two_le h.ysDistinct h.two_le_targets with
  | ⟨x₁, x₂, hx₁, hx₂, hneX⟩, ⟨y₁, y₂, hy₁, hy₂, hneY⟩ =>
    ⟨h.xsDistinct, h.ysDistinct, h.two_le_sources, h.two_le_targets,
     fun x hx => ⟨y₁, hy₁, h.all_cross_linked x hx y₁ hy₁⟩,
     fun y hy => ⟨x₁, hx₁, h.all_cross_linked x₁ hx₁ y hy⟩,
     ⟨x₁, y₁, y₂, hx₁, hy₁, hy₂, hneY, h.all_cross_linked x₁ hx₁ y₁ hy₁,
        h.all_cross_linked x₁ hx₁ y₂ hy₂⟩,
     ⟨x₁, x₂, y₁, hx₁, hx₂, hy₁, hneX, h.all_cross_linked x₁ hx₁ y₁ hy₁,
        h.all_cross_linked x₂ hx₂ y₁ hy₁⟩⟩

/-- Every `IsSplitSpan` yields an `IsSplitPair` witness. -/
theorem IsSplitSpan.to_pair {C₁ C₂ : Type} {S : CarrierStep C₁ C₂} {x : C₁} {ys : List C₂}
    (h : IsSplitSpan S x ys) : ∃ y₁ y₂, IsSplitPair S x y₁ y₂ :=
  match two_distinct_members_of_two_le h.ysDistinct h.two_le_targets with
  | ⟨y₁, y₂, hy₁, hy₂, hne⟩ => ⟨y₁, y₂, hne, h.all_linked y₁ hy₁, h.all_linked y₂ hy₂⟩

/-- Every `IsMergeSpan` yields an `IsMergePair` witness. -/
theorem IsMergeSpan.to_pair {C₁ C₂ : Type} {S : CarrierStep C₁ C₂} {xs : List C₁} {y : C₂}
    (h : IsMergeSpan S xs y) : ∃ x₁ x₂, IsMergePair S x₁ x₂ y :=
  match two_distinct_members_of_two_le h.xsDistinct h.two_le_sources with
  | ⟨x₁, x₂, hx₁, hx₂, hne⟩ => ⟨x₁, x₂, hne, h.all_linked x₁ hx₁, h.all_linked x₂ hx₂⟩

/-! ### Explicit Constructors for Birth, Death, Split, Merge, and Chimeric Recombination -/

/-- Canonical birth extension `C → Option C`: old elements continue to `some`, while `none` is
born with zero predecessors. -/
def birthExtensionStep (C : Type) : CarrierStep C (Option C) where
  link c
    | .some c' => c = c'
    | .none => False

/-- Canonical death restriction `Option C → C`: `some c` continues to `c`, while `none` dies
with zero successors. -/
def deathRestrictionStep (C : Type) : CarrierStep (Option C) C where
  link
    | .some c, c' => c = c'
    | .none, _ => False

/-- Canonical `1 → 2` binary split `C → C × Bool`. -/
def forkStep (C : Type) : CarrierStep C (C × Bool) where
  link c p := c = p.1

/-- Canonical `2 → 1` binary merge `C × Bool → C`. -/
def mergeStep (C : Type) : CarrierStep (C × Bool) C where
  link p c' := p.1 = c'

/-- Canonical `m → n` chimeric recombination `A ⊕ B → A × B`: each product `(a, b)` inherits from
both `.inl a` and `.inr b`. -/
def chimericMixStep (A B : Type) : CarrierStep (A ⊕ B) (A × B) where
  link
    | .inl a, p => a = p.1
    | .inr b, p => b = p.2

theorem birthExtensionStep_none_isBirth (C : Type) :
    IsBirthSpan (birthExtensionStep C) none :=
  fun _ h => h

theorem deathRestrictionStep_none_isDeath (C : Type) :
    IsDeathSpan (deathRestrictionStep C) none :=
  fun _ h => h

theorem forkStep_isSplitSpan (C : Type) (c : C) :
    IsSplitSpan (forkStep C) c [(c, false), (c, true)] :=
  ⟨⟨(fun hm => match mem_cons_cases hm with
      | .inl hEq => Bool.noConfusion (congrArg Prod.snd hEq)
      | .inr hNil => nomatch hNil),
    ⟨ListTests.not_mem_nil, trivial⟩⟩,
   Nat.le_refl 2,
   fun _ hp => match mem_cons_cases hp with
     | .inl h1 => (congrArg Prod.fst h1).symm
     | .inr hp' => match mem_cons_cases hp' with
       | .inl h2 => (congrArg Prod.fst h2).symm
       | .inr hNil => nomatch hNil⟩

theorem mergeStep_isMergeSpan (C : Type) (c : C) :
    IsMergeSpan (mergeStep C) [(c, false), (c, true)] c :=
  ⟨⟨(fun hm => match mem_cons_cases hm with
      | .inl hEq => Bool.noConfusion (congrArg Prod.snd hEq)
      | .inr hNil => nomatch hNil),
    ⟨ListTests.not_mem_nil, trivial⟩⟩,
   Nat.le_refl 2,
   fun _ hp => match mem_cons_cases hp with
     | .inl h1 => congrArg Prod.fst h1
     | .inr hp' => match mem_cons_cases hp' with
       | .inl h2 => congrArg Prod.fst h2
       | .inr hNil => nomatch hNil⟩

/-- Concrete `2 → 2` complete chimeric recombination on `Bool → Bool`. -/
theorem completeSpan_bool_isChimeric :
    IsChimericRecomb (completeSpan Bool Bool) [false, true] [false, true] :=
  have hDist : Distinct [false, true] :=
    ⟨(fun hm => match mem_cons_cases hm with
       | .inl h => Bool.noConfusion h
       | .inr h => nomatch h),
     ⟨ListTests.not_mem_nil, trivial⟩⟩
  IsCompleteChimeric.toChimericRecomb
    ⟨hDist, hDist, Nat.le_refl 2, Nat.le_refl 2, fun _ _ _ _ => trivial⟩

/-- Concrete chimeric recombination on `chimericMixStep Bool Bool` where `(.inl false, .inr true)`
splits and recombines across `[(false, false), (false, true)]` and `[(true, false), (true, true)]`. -/
theorem chimericMixStep_bool_has_split_and_merge :
    IsSplitPair (chimericMixStep Bool Bool) (Sum.inl false) (false, false) (false, true) ∧
    IsMergePair (chimericMixStep Bool Bool) (Sum.inl false) (Sum.inr true) (false, true) :=
  ⟨⟨fun h => Bool.noConfusion (congrArg Prod.snd h), rfl, rfl⟩,
   ⟨(fun h => nomatch h), rfl, rfl⟩⟩

/-! ## 4. Span Composition Propagation, Modal Inheritance, and Carrier-Size Shift -/

/-- A birth in the second step remains a birth in the composite span. -/
theorem spanComp_preserves_birth_right {C₁ C₂ C₃ : Type}
    (S₁ : CarrierStep C₁ C₂) {S₂ : CarrierStep C₂ C₃} {z : C₃}
    (hz : IsBirthSpan S₂ z) : IsBirthSpan (SpanComp S₁ S₂) z :=
  fun _ ⟨y, _, h₂⟩ => hz y h₂

/-- A death in the first step remains a death in the composite span. -/
theorem spanComp_preserves_death_left {C₁ C₂ C₃ : Type}
    {S₁ : CarrierStep C₁ C₂} (S₂ : CarrierStep C₂ C₃) {x : C₁}
    (hx : IsDeathSpan S₁ x) : IsDeathSpan (SpanComp S₁ S₂) x :=
  fun _ ⟨y, h₁, _⟩ => hx y h₁

/-- If every `S₁`-successor of `x` dies in `S₂`, then `x` dies in `SpanComp S₁ S₂`. -/
theorem spanComp_delayed_death {C₁ C₂ C₃ : Type}
    {S₁ : CarrierStep C₁ C₂} {S₂ : CarrierStep C₂ C₃} {x : C₁}
    (hDead : ∀ y, S₁.link x y → IsDeathSpan S₂ y) : IsDeathSpan (SpanComp S₁ S₂) x :=
  fun z ⟨y, h₁, h₂⟩ => hDead y h₁ z h₂

/-- A split in `S₁` propagates through distinct `S₂`-continuations to a split in `SpanComp S₁ S₂`. -/
theorem spanComp_split_propagates {C₁ C₂ C₃ : Type}
    {S₁ : CarrierStep C₁ C₂} {S₂ : CarrierStep C₂ C₃}
    {x : C₁} {y₁ y₂ : C₂} {z₁ z₂ : C₃}
    (hSplit : IsSplitPair S₁ x y₁ y₂) (h₁ : S₂.link y₁ z₁) (h₂ : S₂.link y₂ z₂) (hne : z₁ ≠ z₂) :
    IsSplitPair (SpanComp S₁ S₂) x z₁ z₂ :=
  ⟨hne, ⟨y₁, hSplit.2.1, h₁⟩, ⟨y₂, hSplit.2.2, h₂⟩⟩

/-- Distinct ancestors entering a merge in `S₂` yield a merge in `SpanComp S₁ S₂`. -/
theorem spanComp_merge_propagates {C₁ C₂ C₃ : Type}
    {S₁ : CarrierStep C₁ C₂} {S₂ : CarrierStep C₂ C₃}
    {x₁ x₂ : C₁} {y₁ y₂ : C₂} {z : C₃}
    (hne : x₁ ≠ x₂) (h₁ : S₁.link x₁ y₁) (h₂ : S₁.link x₂ y₂)
    (h₃ : S₂.link y₁ z) (h₄ : S₂.link y₂ z) :
    IsMergePair (SpanComp S₁ S₂) x₁ x₂ z :=
  ⟨hne, ⟨y₁, h₁, h₃⟩, ⟨y₂, h₂, h₄⟩⟩

/-- Predicate inheritance along a single heterogeneous span. -/
def SpanInherits {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (P₁ : C₁ → Prop) (P₂ : C₂ → Prop) : Prop :=
  ∀ x y, S.link x y → P₁ x → P₂ y

theorem spanComp_inherits {C₁ C₂ C₃ : Type}
    {S₁ : CarrierStep C₁ C₂} {S₂ : CarrierStep C₂ C₃}
    {P₁ : C₁ → Prop} {P₂ : C₂ → Prop} {P₃ : C₃ → Prop}
    (h₁ : SpanInherits S₁ P₁ P₂) (h₂ : SpanInherits S₂ P₂ P₃) :
    SpanInherits (SpanComp S₁ S₂) P₁ P₃ :=
  fun x z ⟨y, hxy, hyz⟩ hx => h₂ y z hyz (h₁ x y hxy hx)

/-- Homogeneous `SpanInherits` on `C → C` is exact `Becoming.Kernel.Modal.Closed`. -/
theorem modal_closed_iff_self_inherits {C : Type} (S : CarrierStep C C) (P : C → Prop) :
    Closed S.link P ↔ SpanInherits S P P :=
  closed_iff_respects

/-- Homogeneous slice of a `LineageChain C C` preserves `Modal.Closed` predicates. -/
theorem closed_of_self_chain {C : Type} {ch : LineageChain C C} {P : C → Prop}
    (hInv : SpanInherits ch.collapse P P) : Closed ch.collapse.link P :=
  (modal_closed_iff_self_inherits ch.collapse P).mpr hInv

/-- Concrete multi-step heterogeneous chain `Unit → Bool → (Unit ⊕ Bool)` genuinely changing
carrier types at every step. -/
def heterogeneousSizeShiftChain : LineageChain Unit (Unit ⊕ Bool) :=
  .cons (completeSpan Unit Bool)
    (.cons (functionalStep (fun b => Sum.inr b)) (.nil (Unit ⊕ Bool)))

/-- No bijection can exist between `Unit` and `Bool`, nor between `Bool` and `Unit ⊕ Bool`:
arbitrary `CarrierStep` chains strictly exceed fixed-carrier `Reidentify`. -/
theorem heterogeneous_no_fixed_bijection :
    (¬ ∃ f : Bool → Unit, ∀ a b, f a = f b → a = b) ∧
    (¬ ∃ g : Unit → Bool, ∀ y : Bool, ∃ x : Unit, g x = y) ∧
    (∀ b : Bool, heterogeneousSizeShiftChain.collapse.link () (Sum.inr b)) :=
  ⟨fun ⟨f, hInj⟩ =>
     Bool.noConfusion (hInj false true (Subsingleton.elim (f false) (f true))),
   fun ⟨_, hSurj⟩ =>
     match hSurj false, hSurj true with
     | ⟨(), hF⟩, ⟨(), hT⟩ => Bool.noConfusion (hF.symm.trans hT),
   fun b => ⟨b, trivial, ⟨Sum.inr b, rfl, rfl⟩⟩⟩

end OpenCarrierIdentity
