import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Kernel.DissipativeOpen
import Becoming.ContinuedClasses
import Becoming.Persistence
import OpenCarrierIdentity.SplitMergeLineage

/-!
# Identity Phase Boundary across Split-Merge Lineage (`OpenCarrierIdentity.IdentityPhaseBoundary`)

Pure `0`-axiom, `Init`-only formalization of structural invariants across open-carrier
split-merge transitions and the sharp **Identity Dissolution Wall** depending only on
`Becoming.*` `Init`-only modules and `OpenCarrierIdentity.SplitMergeLineage` (`0` axioms, `0`
`propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`, `0` warnings).

## What this module establishes
1. **Additive Weighted Reserve Conservation (`WeightedSpan`, `WeightedChain`):**
   - Proves the `0`-axiom `OrderedScale` double-sum Fubini theorem `sum_swap_orderedScale` over
     any `Interchange M` (`Becoming.Kernel.DissipativeOpen`), deriving exact global reserve
     conservation `weighted_span_reserve_conserved` and dissipative sub-conservation
     `weighted_span_reserve_le` across arbitrary splits, merges, and chimeric recombinations,
     plus `Weight M` rescaling, multi-step `weighted_chain_reserve_conserved`, split
     non-duplication, merge pooling, and a concrete `1 → 2 → 1` witness.
2. **Functional-Ancestor Preservation on Split Trees (`NoMergeAmbiguity`, `UniqueBackwardSection`):**
   - Proves `unique_backward_section_iff_no_merge` (a backward provenance section is unique
     exactly when there is no merge ambiguity), multi-step preservation
     `splitTree_chain_preserves_unique_ancestor` on split trees, and forward propagation of merge
     ambiguity `merge_ambiguity_breaks_unique_ancestor`.
3. **Local-Bijection Orbit Coherence (`CarrierBijection`, `heterogeneous_coset_law`, `conservation_span_fixed_iff`):**
   - Generalizes `Becoming.World.fixed_iff` and `Becoming.Kernel.Modal` / `Reidentify` symmetry
     orbits to heterogeneous spans `CarrierStep C₁ C₂`, proving exact coset factorization under
     `Aut(rel₂)` and recovering the fixed-carrier `Becoming.World.fixed_iff` slice as the strict
     degenerate `C₁ = C₂ = w.Relatum` specialization (`world_fixed_iff_from_conservation_span`).
4. **The Sharp Identity Dissolution Wall (`symmetric_split_merge_dissolves_unique_provenance`):**
   - Contrasts the bijection / split-tree phase (`bijection_span_admits_sections`,
     `splitTree_backward_section_automatically_canonical`) against the symmetric split-merge
     mixing phase (`symmetric_split_merge_dissolves_unique_provenance`), proving both general
     automorphism/bottleneck dissolution theorems and the explicit finite `Bool → Unit → Bool`
     `IdentityPhaseBoundaryWitness` (`identity_phase_boundary_witness_holds`).

## Scope and Limitations (Rule 2)
- Formalizes finite-step and finite-chain algebraic, provenance, and symmetry invariants over
  arbitrary Lean `Type`s.
- Does not establish empirical correspondence with physical or biological systems, nor infer
  eternal identity persistence from finite prefixes, nor assert normative standing (`独 ⊭`).
-/

namespace OpenCarrierIdentity

open Becoming
open Becoming.Kernel.Modal
open Becoming.Kernel.DissipativeOpen

/-! ## 1. Additive Weighted Reserve Conservation across Split-Merge Spans -/

/-- Pooling `M.zero` over any list yields `M.zero`. -/
theorem sum_zero_orderedScale {V : Type} (M : OrderedScale V) {ι : Type} :
    ∀ xs : List ι, M.sum xs (fun _ => M.zero) = M.zero
  | [] => rfl
  | _ :: xs => (congrArg (M.add M.zero) (sum_zero_orderedScale M xs)).trans (M.zero_add M.zero)

/-- Double-sum Fubini swap over any `OrderedScale` satisfying `Interchange`. -/
theorem sum_swap_orderedScale {V : Type} (M : OrderedScale V) (hI : Interchange M)
    {C₁ C₂ : Type} :
    ∀ (xs : List C₁) (ys : List C₂) (f : C₁ → C₂ → V),
      M.sum xs (fun x => M.sum ys (fun y => f x y)) =
      M.sum ys (fun y => M.sum xs (fun x => f x y))
  | [], ys, _ => (sum_zero_orderedScale M ys).symm
  | x :: xs, ys, f =>
    (congrArg (M.add (M.sum ys (f x))) (sum_swap_orderedScale M hI xs ys f)).trans
      (M.sum_add hI (f x) (fun y => M.sum xs (fun x' => f x' y)) ys).symm

/-- Congruence of `OrderedScale.sum` on list members. -/
theorem sum_congr_orderedScale {V : Type} (M : OrderedScale V) {ι : Type} (a b : ι → V) :
    ∀ xs : List ι, (∀ x, x ∈ xs → a x = b x) → M.sum xs a = M.sum xs b
  | [], _ => rfl
  | x :: xs, hEq =>
    (congrArg (fun u => M.add u (M.sum xs a)) (hEq x (.head _))).trans
      (congrArg (M.add (b x)) (sum_congr_orderedScale M a b xs fun y hy => hEq y (.tail _ hy)))

/-- A `CarrierStep` equipped with link-supported additive weights in an `OrderedScale`. -/
structure WeightedSpan (C₁ C₂ V : Type) (M : OrderedScale V) : Type where
  step : CarrierStep C₁ C₂
  weight : C₁ → C₂ → V
  supported : ∀ x y, ¬ step.link x y → weight x y = M.zero

/-- Exact split-outflow and merge-inflow balance for reserves `r₁` and `r₂` across a
`WeightedSpan`. -/
structure SpanReserveBalanced {C₁ C₂ V : Type} {M : OrderedScale V}
    (W : WeightedSpan C₁ C₂ V M) (xs : List C₁) (ys : List C₂)
    (r₁ : C₁ → V) (r₂ : C₂ → V) : Prop where
  outflow_eq : ∀ x, x ∈ xs → r₁ x = M.sum ys (fun y => W.weight x y)
  inflow_eq : ∀ y, y ∈ ys → r₂ y = M.sum xs (fun x => W.weight x y)

/-- Dissipative sub-conservation across a `WeightedSpan`: outgoing weights do not exceed `r₁`
and `r₂` does not exceed pooled incoming weights. -/
structure SpanReserveSubBalanced {C₁ C₂ V : Type} {M : OrderedScale V}
    (W : WeightedSpan C₁ C₂ V M) (xs : List C₁) (ys : List C₂)
    (r₁ : C₁ → V) (r₂ : C₂ → V) : Prop where
  outflow_le : ∀ x, x ∈ xs → M.le (M.sum ys (fun y => W.weight x y)) (r₁ x)
  inflow_le : ∀ y, y ∈ ys → M.le (r₂ y) (M.sum xs (fun x => W.weight x y))

/-- **Additive Weighted Reserve Conservation (`weighted_span_reserve_conserved`):**
Across any balanced split, merge, or chimeric recombination span over an interchange scale, total
pre-step reserve equals total post-step reserve. -/
theorem weighted_span_reserve_conserved {C₁ C₂ V : Type} {M : OrderedScale V}
    (hI : Interchange M) {W : WeightedSpan C₁ C₂ V M}
    {xs : List C₁} {ys : List C₂} {r₁ : C₁ → V} {r₂ : C₂ → V}
    (hBal : SpanReserveBalanced W xs ys r₁ r₂) :
    M.sum xs r₁ = M.sum ys r₂ :=
  have hL : M.sum xs r₁ = M.sum xs (fun x => M.sum ys (fun y => W.weight x y)) :=
    sum_congr_orderedScale M r₁ (fun x => M.sum ys (fun y => W.weight x y)) xs hBal.outflow_eq
  have hR : M.sum ys r₂ = M.sum ys (fun y => M.sum xs (fun x => W.weight x y)) :=
    sum_congr_orderedScale M r₂ (fun y => M.sum xs (fun x => W.weight x y)) ys hBal.inflow_eq
  hL.trans ((sum_swap_orderedScale M hI xs ys W.weight).trans hR.symm)

/-- **Dissipative Reserve Sub-Conservation (`weighted_span_reserve_le`):**
Under sub-balance over an interchange scale, post-step pooled reserve is bounded by pre-step
pooled reserve. -/
theorem weighted_span_reserve_le {C₁ C₂ V : Type} {M : OrderedScale V}
    (hI : Interchange M) {W : WeightedSpan C₁ C₂ V M}
    {xs : List C₁} {ys : List C₂} {r₁ : C₁ → V} {r₂ : C₂ → V}
    (hSub : SpanReserveSubBalanced W xs ys r₁ r₂) :
    M.le (M.sum ys r₂) (M.sum xs r₁) :=
  have h1 : M.le (M.sum ys r₂) (M.sum ys (fun y => M.sum xs (fun x => W.weight x y))) :=
    M.sum_le r₂ (fun y => M.sum xs (fun x => W.weight x y)) ys hSub.inflow_le
  have h2 : M.le (M.sum xs (fun x => M.sum ys (fun y => W.weight x y))) (M.sum xs r₁) :=
    M.sum_le (fun x => M.sum ys (fun y => W.weight x y)) r₁ xs hSub.outflow_le
  M.le_trans h1
    (M.le_trans (M.le_of_eq (sum_swap_orderedScale M hI xs ys W.weight).symm) h2)

/-- Rescale a `WeightedSpan` by a `Becoming.Kernel.DissipativeOpen.Weight M` preserving `M.zero`. -/
def WeightedSpan.rescale {C₁ C₂ V : Type} {M : OrderedScale V}
    (W : WeightedSpan C₁ C₂ V M) (φ : Weight M) (hZero : φ.map M.zero = M.zero) :
    WeightedSpan C₁ C₂ V M where
  step := W.step
  weight x y := φ.map (W.weight x y)
  supported x y hNo := (congrArg φ.map (W.supported x y hNo)).trans hZero

theorem sum_weight_map {V : Type} (M : OrderedScale V) (φ : Weight M) (hZero : φ.map M.zero = M.zero)
    {ι : Type} (f : ι → V) :
    ∀ xs : List ι, φ.map (M.sum xs f) = M.sum xs (fun x => φ.map (f x))
  | [] => hZero
  | x :: xs => (φ.map_add (f x) (M.sum xs f)).trans
      (congrArg (M.add (φ.map (f x))) (sum_weight_map M φ hZero f xs))

theorem WeightedSpan.rescale_balanced {C₁ C₂ V : Type} {M : OrderedScale V}
    {W : WeightedSpan C₁ C₂ V M} (φ : Weight M) (hZero : φ.map M.zero = M.zero)
    {xs : List C₁} {ys : List C₂} {r₁ : C₁ → V} {r₂ : C₂ → V}
    (hBal : SpanReserveBalanced W xs ys r₁ r₂) :
    SpanReserveBalanced (W.rescale φ hZero) xs ys (fun x => φ.map (r₁ x)) (fun y => φ.map (r₂ y)) :=
  ⟨fun x hx => (congrArg φ.map (hBal.outflow_eq x hx)).trans (sum_weight_map M φ hZero _ ys),
   fun y hy => (congrArg φ.map (hBal.inflow_eq y hy)).trans (sum_weight_map M φ hZero _ xs)⟩

/-- Multi-step heterogeneous chain carrying active carrier slices and balanced weighted spans. -/
inductive WeightedChain (V : Type) (M : OrderedScale V) : Type → Type → Type 1 where
  | nil (C : Type) (slice : List C) (res : C → V) : WeightedChain V M C C
  | cons {C₁ C₂ C₃ : Type} (slice₁ : List C₁) (res₁ : C₁ → V)
      (span : WeightedSpan C₁ C₂ V M) (rest : WeightedChain V M C₂ C₃) :
      WeightedChain V M C₁ C₃

namespace WeightedChain

/-- Starting active slice of a `WeightedChain`. -/
def startSlice {V : Type} {M : OrderedScale V} :
    {C₁ C₂ : Type} → WeightedChain V M C₁ C₂ → List C₁
  | _, _, .nil _ s _ => s
  | _, _, .cons s _ _ _ => s

/-- Starting reserve map of a `WeightedChain`. -/
def startRes {V : Type} {M : OrderedScale V} :
    {C₁ C₂ : Type} → WeightedChain V M C₁ C₂ → C₁ → V
  | _, _, .nil _ _ r => r
  | _, _, .cons _ r _ _ => r

/-- Ending active slice of a `WeightedChain`. -/
def endSlice {V : Type} {M : OrderedScale V} :
    {C₁ C₂ : Type} → WeightedChain V M C₁ C₂ → List C₂
  | _, _, .nil _ s _ => s
  | _, _, .cons _ _ _ rest => rest.endSlice

/-- Ending reserve map of a `WeightedChain`. -/
def endRes {V : Type} {M : OrderedScale V} :
    {C₁ C₂ : Type} → WeightedChain V M C₁ C₂ → C₂ → V
  | _, _, .nil _ _ r => r
  | _, _, .cons _ _ _ rest => rest.endRes

/-- Extract the underlying unweighted `LineageChain`. -/
def toLineageChain {V : Type} {M : OrderedScale V} :
    {C₁ C₂ : Type} → WeightedChain V M C₁ C₂ → LineageChain C₁ C₂
  | C, _, .nil _ _ _ => .nil C
  | _, _, .cons _ _ sp rest => .cons sp.step rest.toLineageChain

/-- Stepwise conservation predicate along a `WeightedChain`. -/
def AllBalanced {V : Type} {M : OrderedScale V} :
    {C₁ C₂ : Type} → WeightedChain V M C₁ C₂ → Prop
  | _, _, .nil _ _ _ => True
  | _, _, .cons s₁ r₁ sp rest =>
    SpanReserveBalanced sp s₁ rest.startSlice r₁ rest.startRes ∧ rest.AllBalanced

end WeightedChain

/-- **Multi-Step Reserve Conservation across Heterogeneous Chains:**
Along any balanced `WeightedChain`, total initial reserve equals total final reserve regardless of
intermediate births, deaths, splits, merges, or chimeric recombinations. -/
theorem weighted_chain_reserve_conserved {V : Type} {M : OrderedScale V} (hI : Interchange M) :
    ∀ {C₁ C₂ : Type} (ch : WeightedChain V M C₁ C₂), ch.AllBalanced →
      M.sum ch.startSlice ch.startRes = M.sum ch.endSlice ch.endRes
  | _, _, .nil _ _ _, _ => rfl
  | _, _, .cons _ _ _ rest, hAll =>
    match hAll with
    | ⟨hStep, hRest⟩ =>
      (weighted_span_reserve_conserved hI hStep).trans
        (weighted_chain_reserve_conserved hI rest hRest)

/-- Over `natOrderedScale`, pooling `M.sum` agrees with `Becoming.total`. -/
theorem natOrderedScale_sum_eq_total {α : Type} (q : α → Nat) (xs : List α) :
    natOrderedScale.sum xs q = total xs q :=
  OrderedScale.sum_eq_total natOrderedScale rfl (fun _ _ => rfl) q xs

/-- Every member of a list contributes at most the `natOrderedScale.sum`. -/
theorem le_natSum_of_mem {α : Type} (q : α → Nat) {a : α} :
    ∀ {xs : List α}, a ∈ xs → q a ≤ natOrderedScale.sum xs q
  | [], ha => nomatch ha
  | x :: xs, ha =>
    match mem_cons_cases ha with
    | .inl hax =>
      Eq.subst (motive := fun y => q y ≤ q x + natOrderedScale.sum xs q) hax.symm
        (Nat.le_add_right (q x) (natOrderedScale.sum xs q))
    | .inr ha' =>
      Nat.le_trans (le_natSum_of_mem q ha') (Nat.le_add_left (natOrderedScale.sum xs q) (q x))

/-- Two distinct list elements contribute at most the `OrderedScale.sum` over `natOrderedScale`. -/
theorem add_le_natSum_of_distinct_two {α : Type} (q : α → Nat) {a b : α} (hne : a ≠ b) :
    ∀ {xs : List α}, Distinct xs → a ∈ xs → b ∈ xs → q a + q b ≤ natOrderedScale.sum xs q
  | [], _, ha, _ => nomatch ha
  | x :: xs, ⟨_, hDist⟩, ha, hb =>
    match mem_cons_cases ha, mem_cons_cases hb with
    | .inl hax, .inl hbx => absurd (hax.trans hbx.symm) hne
    | .inl hax, .inr hb' =>
      Eq.subst (motive := fun y => q y + q b ≤ q x + natOrderedScale.sum xs q) hax.symm
        (Nat.add_le_add_left (le_natSum_of_mem q hb') (q x))
    | .inr ha', .inl hbx =>
      have h2 : q b + q a ≤ q x + natOrderedScale.sum xs q :=
        Eq.subst (motive := fun y => q y + q a ≤ q x + natOrderedScale.sum xs q) hbx.symm
          (Nat.add_le_add_left (le_natSum_of_mem q ha') (q x))
      Eq.subst (motive := fun z => z ≤ q x + natOrderedScale.sum xs q) (Nat.add_comm (q b) (q a)) h2
    | .inr ha', .inr hb' =>
      Nat.le_trans (add_le_natSum_of_distinct_two q hne hDist ha' hb')
        (Nat.le_add_left (natOrderedScale.sum xs q) (q x))

/-- **Split non-duplication:** across any balanced `Nat` span, two distinct daughters `y₁ ≠ y₂`
receive combined weight at most the parent reserve `r₁ x`. -/
theorem split_two_daughters_le_parent_reserve {C₁ C₂ : Type}
    {W : WeightedSpan C₁ C₂ Nat natOrderedScale}
    {xs : List C₁} {ys : List C₂} {r₁ : C₁ → Nat} {r₂ : C₂ → Nat}
    (hSub : SpanReserveSubBalanced W xs ys r₁ r₂)
    (hDistY : Distinct ys) {x : C₁} (hx : x ∈ xs)
    {y₁ y₂ : C₂} (hne : y₁ ≠ y₂) (hy₁ : y₁ ∈ ys) (hy₂ : y₂ ∈ ys) :
    W.weight x y₁ + W.weight x y₂ ≤ r₁ x :=
  Nat.le_trans (add_le_natSum_of_distinct_two (W.weight x) hne hDistY hy₁ hy₂)
    (hSub.outflow_le x hx)

/-- **Merge pooling bound:** across any balanced `Nat` span, two distinct parents `x₁ ≠ x₂`
contribute combined weight at most the child reserve `r₂ y`. -/
theorem merge_two_parents_le_child_reserve {C₁ C₂ : Type}
    {W : WeightedSpan C₁ C₂ Nat natOrderedScale}
    {xs : List C₁} {ys : List C₂} {r₁ : C₁ → Nat} {r₂ : C₂ → Nat}
    (hBal : SpanReserveBalanced W xs ys r₁ r₂)
    (hDistX : Distinct xs) {y : C₂} (hy : y ∈ ys)
    {x₁ x₂ : C₁} (hne : x₁ ≠ x₂) (hx₁ : x₁ ∈ xs) (hx₂ : x₂ ∈ xs) :
    W.weight x₁ y + W.weight x₂ y ≤ r₂ y :=
  Nat.le_trans (add_le_natSum_of_distinct_two (fun x => W.weight x y) hne hDistX hx₁ hx₂)
    (Nat.le_of_eq (hBal.inflow_eq y hy).symm)

/-- Concrete `1 → 2` split span for the `1 → 2 → 1` weighted chain witness. -/
def concreteWeightedSplitSpan : WeightedSpan Unit Bool Nat natOrderedScale where
  step := completeSpan Unit Bool
  weight _ b := if b then 3 else 2
  supported _ _ hNo := absurd trivial hNo

/-- Concrete `2 → 1` merge span for the `1 → 2 → 1` weighted chain witness. -/
def concreteWeightedMergeSpan : WeightedSpan Bool Unit Nat natOrderedScale where
  step := completeSpan Bool Unit
  weight b _ := if b then 3 else 2
  supported _ _ hNo := absurd trivial hNo

/-- Concrete `1 → 2 → 1` (`Unit → Bool → Unit`) weighted split-then-merge chain conserving
reserve `5` through split `(2, 3)`. -/
def concreteWeightedMixChain : WeightedChain Nat natOrderedScale Unit Unit :=
  .cons [()] (fun _ => 5) concreteWeightedSplitSpan
    (.cons [false, true] (fun b => if b then 3 else 2) concreteWeightedMergeSpan
      (.nil Unit [()] (fun _ => 5)))

theorem concreteWeightedMixChain_conserves_reserve :
    concreteWeightedMixChain.AllBalanced ∧
    natOrderedScale.sum concreteWeightedMixChain.startSlice concreteWeightedMixChain.startRes =
      natOrderedScale.sum concreteWeightedMixChain.endSlice concreteWeightedMixChain.endRes :=
  have hBal1 : SpanReserveBalanced concreteWeightedSplitSpan [()] [false, true]
      (fun _ => 5) (fun b => if b then 3 else 2) :=
    ⟨fun () _ => rfl,
     fun b _ => match b with | false => rfl | true => rfl⟩
  have hBal2 : SpanReserveBalanced concreteWeightedMergeSpan [false, true] [()]
      (fun b => if b then 3 else 2) (fun _ => 5) :=
    ⟨fun b _ => match b with | false => rfl | true => rfl,
     fun () _ => rfl⟩
  have hAll : concreteWeightedMixChain.AllBalanced := ⟨hBal1, hBal2, trivial⟩
  ⟨hAll, weighted_chain_reserve_conserved natOrderedScale_interchange concreteWeightedMixChain hAll⟩

/-! ## 2. Functional-Ancestor Preservation on Split Trees -/

/-- A backward provenance section assigns a linked predecessor in `C₁` to every non-birth
element `y : C₂`. -/
def IsBackwardSection {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (sec : C₂ → C₁) : Prop :=
  ∀ y : C₂, HasPredecessor S y → S.link (sec y) y

/-- **No merge ambiguity:** every successor `y : C₂` has at most one linked predecessor in `C₁`. -/
def NoMergeAmbiguity {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) : Prop :=
  ∀ x₁ x₂ : C₁, ∀ y : C₂, S.link x₁ y → S.link x₂ y → x₁ = x₂

/-- Every two backward provenance sections agree on all non-birth elements of `C₂`. -/
def UniqueBackwardSection {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) : Prop :=
  ∀ sec₁ sec₂ : C₂ → C₁, IsBackwardSection S sec₁ → IsBackwardSection S sec₂ →
    ∀ y : C₂, HasPredecessor S y → sec₁ y = sec₂ y

theorem noMergeAmbiguity_iff_not_mergePair {C₁ C₂ : Type} (S : CarrierStep C₁ C₂)
    (dec₁ : ∀ a b : C₁, Decidable (a = b)) :
    NoMergeAmbiguity S ↔ ¬ ∃ x₁ x₂ y, IsMergePair S x₁ x₂ y :=
  ⟨fun hNo ⟨x₁, x₂, y, hne, hl₁, hl₂⟩ => hne (hNo x₁ x₂ y hl₁ hl₂),
   fun hNot x₁ x₂ y hl₁ hl₂ =>
     match dec₁ x₁ x₂ with
     | isTrue hEq => hEq
     | isFalse hne => False.elim (hNot ⟨x₁, x₂, y, hne, hl₁, hl₂⟩)⟩

/-- Override a backward section at a single target `y₀`. -/
def overrideAt {C₁ C₂ : Type} (dec₂ : ∀ a b : C₂, Decidable (a = b))
    (base : C₂ → C₁) (y₀ : C₂) (x₀ : C₁) (y : C₂) : C₁ :=
  match dec₂ y y₀ with
  | isTrue _ => x₀
  | isFalse _ => base y

theorem overrideAt_self {C₁ C₂ : Type} (dec₂ : ∀ a b : C₂, Decidable (a = b))
    (base : C₂ → C₁) (y₀ : C₂) (x₀ : C₁) :
    overrideAt dec₂ base y₀ x₀ y₀ = x₀ := by
  unfold overrideAt
  cases dec₂ y₀ y₀ with
  | isTrue _ => rfl
  | isFalse hNe => exact absurd rfl hNe

theorem overrideAt_isBackwardSection {C₁ C₂ : Type} {S : CarrierStep C₁ C₂}
    (dec₂ : ∀ a b : C₂, Decidable (a = b)) (base : C₂ → C₁) (hBase : IsBackwardSection S base)
    {x₀ : C₁} {y₀ : C₂} (hl : S.link x₀ y₀) :
    IsBackwardSection S (overrideAt dec₂ base y₀ x₀) := fun y hy => by
  unfold overrideAt
  cases dec₂ y y₀ with
  | isTrue hEq => exact Eq.subst (motive := fun z => S.link x₀ z) hEq.symm hl
  | isFalse _ => exact hBase y hy

/-- **Unique Backward Section iff No Merge Ambiguity (`unique_backward_section_iff_no_merge`):**
Given an explicit backward section `base` and decidable target equality, backward provenance
sections are unique on non-birth successors if and only if the span has no merge ambiguity. -/
theorem unique_backward_section_iff_no_merge {C₁ C₂ : Type} (S : CarrierStep C₁ C₂)
    (base : C₂ → C₁) (hBase : IsBackwardSection S base)
    (dec₂ : ∀ a b : C₂, Decidable (a = b)) :
    UniqueBackwardSection S ↔ NoMergeAmbiguity S :=
  ⟨fun hUniq x₁ x₂ y₀ hl₁ hl₂ =>
     have hSec₁ : IsBackwardSection S (overrideAt dec₂ base y₀ x₁) :=
       overrideAt_isBackwardSection dec₂ base hBase hl₁
     have hSec₂ : IsBackwardSection S (overrideAt dec₂ base y₀ x₂) :=
       overrideAt_isBackwardSection dec₂ base hBase hl₂
     have hEqSec : overrideAt dec₂ base y₀ x₁ y₀ = overrideAt dec₂ base y₀ x₂ y₀ :=
       hUniq _ _ hSec₁ hSec₂ y₀ ⟨x₁, hl₁⟩
     (overrideAt_self dec₂ base y₀ x₁).symm.trans
       (hEqSec.trans (overrideAt_self dec₂ base y₀ x₂)),
   fun hNo sec₁ sec₂ h₁ h₂ y hy => hNo (sec₁ y) (sec₂ y) y (h₁ y hy) (h₂ y hy)⟩

/-- Constructive backward section on a finite listed source slice with decidable link predicate. -/
def findPredecessor {C₁ C₂ : Type} (S : CarrierStep C₁ C₂)
    (linkDec : ∀ x y, Decidable (S.link x y)) (fallback : C₁) : List C₁ → C₂ → C₁
  | [], _ => fallback
  | x :: xs, y => match linkDec x y with
    | isTrue _ => x
    | isFalse _ => findPredecessor S linkDec fallback xs y

theorem findPredecessor_linked {C₁ C₂ : Type} (S : CarrierStep C₁ C₂)
    (linkDec : ∀ x y, Decidable (S.link x y)) (fallback : C₁) :
    ∀ (xs : List C₁) (y : C₂), (∃ x, x ∈ xs ∧ S.link x y) →
      S.link (findPredecessor S linkDec fallback xs y) y
  | [], _, ⟨_, hx, _⟩ => nomatch hx
  | x :: xs, y, hEx => by
    show S.link (match linkDec x y with | isTrue _ => x | isFalse _ => findPredecessor S linkDec fallback xs y) y
    cases linkDec x y with
    | isTrue hl => exact hl
    | isFalse hnl =>
      exact findPredecessor_linked S linkDec fallback xs y
        (match hEx with
         | ⟨x', hx', hl'⟩ =>
           match mem_cons_cases hx' with
           | .inl hEq => absurd (Eq.subst (motive := fun z => S.link z y) hEq hl') hnl
           | .inr hTail => ⟨x', hTail, hl'⟩)

/-- Split-tree composition preserves `NoMergeAmbiguity`. -/
theorem splitTree_comp_preserves_noMerge {C₁ C₂ C₃ : Type}
    {S₁ : CarrierStep C₁ C₂} {S₂ : CarrierStep C₂ C₃}
    (h₁ : NoMergeAmbiguity S₁) (h₂ : NoMergeAmbiguity S₂) :
    NoMergeAmbiguity (SpanComp S₁ S₂) :=
  fun _ _ z ⟨y₁, hx₁y₁, hy₁z⟩ ⟨y₂, hx₂y₂, hy₂z⟩ =>
    have hyEq : y₁ = y₂ := h₂ y₁ y₂ z hy₁z hy₂z
    h₁ _ _ y₂ (Eq.subst (motive := fun y => S₁.link _ y) hyEq hx₁y₁) hx₂y₂

/-- Every step in a `LineageChain` has no merge ambiguity. -/
def LineageChain.AllNoMerge : {C₁ C₂ : Type} → LineageChain C₁ C₂ → Prop
  | _, _, .nil _ => True
  | _, _, .cons step rest => NoMergeAmbiguity step ∧ rest.AllNoMerge

/-- Multi-step split trees preserve unique backward ancestors across arbitrary chains. -/
theorem splitTree_chain_preserves_noMerge :
    ∀ {C₁ C₂ : Type} (ch : LineageChain C₁ C₂), ch.AllNoMerge → NoMergeAmbiguity ch.collapse
  | _, _, .nil _, _ => fun _ _ _ h₁ h₂ => h₁.trans h₂.symm
  | _, _, .cons _ rest, hTree =>
    match hTree with
    | ⟨hStep, hRest⟩ =>
      splitTree_comp_preserves_noMerge hStep (splitTree_chain_preserves_noMerge rest hRest)

theorem splitTree_chain_preserves_unique_ancestor {C₁ C₂ : Type}
    (ch : LineageChain C₁ C₂) (hTree : ch.AllNoMerge) :
    UniqueBackwardSection ch.collapse ∧
    (∀ x₁ x₂ z, Nonempty (LineageTrace ch x₁ z) → Nonempty (LineageTrace ch x₂ z) → x₁ = x₂) :=
  have hNo : NoMergeAmbiguity ch.collapse := splitTree_chain_preserves_noMerge ch hTree
  ⟨fun _ _ h₁ h₂ y hy => hNo _ _ y (h₁ y hy) (h₂ y hy),
   fun x₁ x₂ z ⟨t₁⟩ ⟨t₂⟩ =>
     hNo x₁ x₂ z (lineageTrace_to_collapse_link t₁) (lineageTrace_to_collapse_link t₂)⟩

/-- Any merge continued forward breaks `NoMergeAmbiguity` in the composite span. -/
theorem merge_ambiguity_breaks_unique_ancestor {C₁ C₂ C₃ : Type}
    {S₁ : CarrierStep C₁ C₂} {S₂ : CarrierStep C₂ C₃}
    {x₁ x₂ : C₁} {y : C₂} {z : C₃}
    (hMerge : IsMergePair S₁ x₁ x₂ y) (hCont : S₂.link y z) :
    IsMergePair (SpanComp S₁ S₂) x₁ x₂ z ∧ ¬ NoMergeAmbiguity (SpanComp S₁ S₂) :=
  have hPair : IsMergePair (SpanComp S₁ S₂) x₁ x₂ z :=
    ⟨hMerge.1, ⟨y, hMerge.2.1, hCont⟩, ⟨y, hMerge.2.2, hCont⟩⟩
  ⟨hPair, fun hNo => hPair.1 (hNo x₁ x₂ z hPair.2.1 hPair.2.2)⟩

/-! ## 3. Local-Bijection Orbit Coherence and Fixed-Carrier Specialization -/

/-- Constructive `0`-axiom bijection between arbitrary carrier types `C₁` and `C₂`. -/
structure CarrierBijection (C₁ C₂ : Type) : Type where
  fwd : C₁ → C₂
  bwd : C₂ → C₁
  bwd_fwd : ∀ x, bwd (fwd x) = x
  fwd_bwd : ∀ y, fwd (bwd y) = y

namespace CarrierBijection

def id (C : Type) : CarrierBijection C C where
  fwd x := x
  bwd x := x
  bwd_fwd _ := rfl
  fwd_bwd _ := rfl

def symm {C₁ C₂ : Type} (φ : CarrierBijection C₁ C₂) : CarrierBijection C₂ C₁ where
  fwd := φ.bwd
  bwd := φ.fwd
  bwd_fwd := φ.fwd_bwd
  fwd_bwd := φ.bwd_fwd

def comp {C₁ C₂ C₃ : Type} (φ : CarrierBijection C₁ C₂) (ψ : CarrierBijection C₂ C₃) :
    CarrierBijection C₁ C₃ where
  fwd x := ψ.fwd (φ.fwd x)
  bwd z := φ.bwd (ψ.bwd z)
  bwd_fwd x := (congrArg φ.bwd (ψ.bwd_fwd (φ.fwd x))).trans (φ.bwd_fwd x)
  fwd_bwd z := (congrArg ψ.fwd (φ.fwd_bwd (ψ.bwd z))).trans (ψ.fwd_bwd z)

end CarrierBijection

/-- Structure-keeping bijection from `(C₁, rel₁)` to `(C₂, rel₂)`. -/
def KeepsRel {I C₁ C₂ : Type} (rel₁ : I → C₁ → C₁ → Prop) (rel₂ : I → C₂ → C₂ → Prop)
    (φ : CarrierBijection C₁ C₂) : Prop :=
  ∀ i x y, rel₁ i x y ↔ rel₂ i (φ.fwd x) (φ.fwd y)

/-- Automorphism orbit on `(C₂, rel₂)`. -/
def HeteroSymmetryOrbit {I C₂ : Type} (rel₂ : I → C₂ → C₂ → Prop) (a b : C₂) : Prop :=
  ∃ p : CarrierBijection C₂ C₂, KeepsRel rel₂ rel₂ p ∧ p.fwd a = b

/-- Heterogeneous coset factorization generalizing `Becoming.continuations_coset` to
arbitrary type-changing carriers `C₁ → C₂`. -/
theorem heterogeneous_coset_law {I C₁ C₂ : Type}
    {rel₁ : I → C₁ → C₁ → Prop} {rel₂ : I → C₂ → C₂ → Prop}
    {τ : CarrierBijection C₁ C₂} (hKept : KeepsRel rel₁ rel₂ τ) (f : C₁ → C₂) :
    (∃ σ : CarrierBijection C₁ C₂, KeepsRel rel₁ rel₂ σ ∧ ∀ x, σ.fwd x = f x) ↔
      ∃ p : CarrierBijection C₂ C₂, KeepsRel rel₂ rel₂ p ∧ ∀ x, f x = p.fwd (τ.fwd x) :=
  ⟨fun ⟨σ, hσ, hf⟩ =>
     let p : CarrierBijection C₂ C₂ := τ.symm.comp σ
     ⟨p,
      fun i a b =>
        ((hKept i (τ.bwd a) (τ.bwd b)).symm.trans (hσ i (τ.bwd a) (τ.bwd b))).symm.trans
          (by
            have hA : τ.fwd (τ.bwd a) = a := τ.fwd_bwd a
            have hB : τ.fwd (τ.bwd b) = b := τ.fwd_bwd b
            exact ⟨fun h => Eq.subst (motive := fun u => rel₂ i u _) hA
                     (Eq.subst (motive := fun v => rel₂ i _ v) hB h),
                   fun h => Eq.subst (motive := fun u => rel₂ i u _) hA.symm
                     (Eq.subst (motive := fun v => rel₂ i _ v) hB.symm h)⟩) |>.symm,
      fun x => (hf x).symm.trans (congrArg σ.fwd (τ.bwd_fwd x)).symm⟩,
   fun ⟨p, hp, hf⟩ =>
     ⟨τ.comp p,
      fun i x y => (hKept i x y).trans (hp i (τ.fwd x) (τ.fwd y)),
      fun x => (hf x).symm⟩⟩

/-- Pointwise heterogeneous orbit law generalizing `Becoming.continues_as_coset`. -/
theorem heterogeneous_continues_as_coset {I C₁ C₂ : Type}
    {rel₁ : I → C₁ → C₁ → Prop} {rel₂ : I → C₂ → C₂ → Prop}
    {τ : CarrierBijection C₁ C₂} (hKept : KeepsRel rel₁ rel₂ τ) (x : C₁) (y : C₂) :
    (∃ σ : CarrierBijection C₁ C₂, KeepsRel rel₁ rel₂ σ ∧ σ.fwd x = y) ↔
      HeteroSymmetryOrbit rel₂ (τ.fwd x) y :=
  ⟨fun ⟨σ, hσ, hxy⟩ =>
     match (heterogeneous_coset_law hKept σ.fwd).mp ⟨σ, hσ, fun _ => rfl⟩ with
     | ⟨p, hp, hThrough⟩ => ⟨p, hp, (hThrough x).symm.trans hxy⟩,
   fun ⟨p, hp, hxy⟩ =>
     match (heterogeneous_coset_law hKept (fun a => p.fwd (τ.fwd a))).mpr
         ⟨p, hp, fun _ => rfl⟩ with
     | ⟨σ, hσ, hThrough⟩ => ⟨σ, hσ, (hThrough x).trans hxy⟩⟩

/-- Heterogeneous fixed-identity characterization generalizing `Becoming.fixed_iff_orbit`. -/
theorem heterogeneous_fixed_iff_orbit {I C₁ C₂ : Type}
    {rel₁ : I → C₁ → C₁ → Prop} {rel₂ : I → C₂ → C₂ → Prop}
    {τ : CarrierBijection C₁ C₂} (hKept : KeepsRel rel₁ rel₂ τ) (x : C₁) :
    (∀ σ : CarrierBijection C₁ C₂, KeepsRel rel₁ rel₂ σ → σ.fwd x = τ.fwd x) ↔
      ∀ d : C₂, HeteroSymmetryOrbit rel₂ (τ.fwd x) d → d = τ.fwd x :=
  ⟨fun hFixed d hOrb =>
     match (heterogeneous_continues_as_coset hKept x d).mpr hOrb with
     | ⟨σ, hσ, hxy⟩ => hxy.symm.trans (hFixed σ hσ),
   fun hApart σ hσ =>
     hApart (σ.fwd x) ((heterogeneous_continues_as_coset hKept x (σ.fwd x)).mp ⟨σ, hσ, rfl⟩)⟩

/-- Span induced by conservation of a standing value `q₁ : C₁ → Q`, `q₂ : C₂ → Q`. -/
def conservationSpan {C₁ C₂ Q : Type} (q₁ : C₁ → Q) (q₂ : C₂ → Q) : CarrierStep C₁ C₂ where
  link x y := q₁ x = q₂ y

/-- A bijection tracks a `CarrierStep` when every element steps to a linked image. -/
def TracksSpan {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (φ : CarrierBijection C₁ C₂) : Prop :=
  ∀ x, S.link x (φ.fwd x)

/-- Swap `c` and `d` on `C` using constructive decidable equality. -/
def swapFun {C : Type} (dec : ∀ a b : C, Decidable (a = b)) (c d x : C) : C :=
  match dec x c with
  | isTrue _ => d
  | isFalse _ => match dec x d with | isTrue _ => c | isFalse _ => x

theorem swapFun_invol {C : Type} (dec : ∀ a b : C, Decidable (a = b)) (c d x : C) :
    swapFun dec c d (swapFun dec c d x) = x := by
  unfold swapFun
  cases hxc : dec x c with
  | isTrue hEqc =>
    dsimp only
    cases dec d c with
    | isTrue hdc => exact hdc.trans hEqc.symm
    | isFalse _ =>
      cases dec d d with
      | isTrue _ => exact hEqc.symm
      | isFalse hnd => exact absurd rfl hnd
  | isFalse hnec =>
    cases hxd : dec x d with
    | isTrue hEqd =>
      dsimp only
      cases dec c c with
      | isTrue _ => exact hEqd.symm
      | isFalse hnc => exact absurd rfl hnc
    | isFalse hned =>
      dsimp only
      rw [hxc, hxd]

/-- Transposition bijection on `C` swapping `c` and `d` constructively. -/
def swapBijection {C : Type} (dec : ∀ a b : C, Decidable (a = b)) (c d : C) :
    CarrierBijection C C where
  fwd := swapFun dec c d
  bwd := swapFun dec c d
  bwd_fwd := swapFun_invol dec c d
  fwd_bwd := swapFun_invol dec c d

theorem swapBijection_left {C : Type} (dec : ∀ a b : C, Decidable (a = b)) (c d : C) :
    (swapBijection dec c d).fwd c = d := by
  change swapFun dec c d c = d
  unfold swapFun
  cases dec c c with
  | isTrue _ => rfl
  | isFalse hnc => exact absurd rfl hnc

theorem swapBijection_preserves_map {C Q : Type} (dec : ∀ a b : C, Decidable (a = b))
    {q : C → Q} {c d : C} (hEq : q d = q c) (x : C) :
    q ((swapBijection dec c d).fwd x) = q x := by
  change q (swapFun dec c d x) = q x
  unfold swapFun
  cases dec x c with
  | isTrue hxc => exact hEq.trans (congrArg q hxc).symm
  | isFalse _ =>
    cases dec x d with
    | isTrue hxd => exact hEq.symm.trans (congrArg q hxd).symm
    | isFalse _ => rfl

/-- **Conservation-Span Coset Law (`conservation_span_coset_law`):**
Across any conservation span `q₁ x = q₂ y` witnessed by a reference bijection `τ`, a local
bijection tracks the span and maps `x ↦ y` iff `y` stands alike to `τ.fwd x`. -/
theorem conservation_span_coset_law {C₁ C₂ Q : Type} {q₁ : C₁ → Q} {q₂ : C₂ → Q}
    (dec₂ : ∀ a b : C₂, Decidable (a = b))
    {τ : CarrierBijection C₁ C₂} (hτ : TracksSpan (conservationSpan q₁ q₂) τ)
    (x : C₁) (y : C₂) :
    (∃ σ : CarrierBijection C₁ C₂, TracksSpan (conservationSpan q₁ q₂) σ ∧ σ.fwd x = y) ↔
      q₂ y = q₂ (τ.fwd x) :=
  ⟨fun ⟨_, hσ, hxy⟩ => (congrArg q₂ hxy).symm.trans ((hσ x).symm.trans (hτ x)),
   fun hAlike =>
     ⟨τ.comp (swapBijection dec₂ (τ.fwd x) y),
      fun a => (hτ a).trans (swapBijection_preserves_map dec₂ hAlike (τ.fwd a)).symm,
      swapBijection_left dec₂ (τ.fwd x) y⟩⟩

/-- **Heterogeneous Fixed-Identity Law (`conservation_span_fixed_iff`):**
Generalizes `Becoming.World.fixed_iff` to heterogeneous conservation spans `C₁ → C₂`: every
span-tracking bijection maps `x` to `τ.fwd x` iff no distinct element in `C₂` shares `q₂ (τ.fwd x)`. -/
theorem conservation_span_fixed_iff {C₁ C₂ Q : Type} {q₁ : C₁ → Q} {q₂ : C₂ → Q}
    (dec₂ : ∀ a b : C₂, Decidable (a = b))
    {τ : CarrierBijection C₁ C₂} (hτ : TracksSpan (conservationSpan q₁ q₂) τ) (x : C₁) :
    (∀ σ : CarrierBijection C₁ C₂, TracksSpan (conservationSpan q₁ q₂) σ → σ.fwd x = τ.fwd x) ↔
      ∀ d : C₂, q₂ d = q₂ (τ.fwd x) → d = τ.fwd x :=
  ⟨fun hFixed d hAlike =>
     match (conservation_span_coset_law dec₂ hτ x d).mpr hAlike with
     | ⟨σ, hσ, hxy⟩ => hxy.symm.trans (hFixed σ hσ),
   fun hApart σ hσ =>
     hApart (σ.fwd x) ((hσ x).symm.trans (hτ x))⟩

/-- Turning by inverse maps cancels identically. -/
theorem turn_bijection_cancel {X : Type} {f g : X → X} (hInv : ∀ x, f (g x) = x) :
    ∀ (b : Bool) (x : X), turn f b (turn g b x) = x
  | false, _ => rfl
  | true, x => hInv x

/-- Twist a `Becoming.Reidentify X X` after step `t` by a `CarrierBijection X X` (without
requiring an involution). -/
def twistReidentifyAfter {X : Type} (t : Nat) (φ : CarrierBijection X X) : Reidentify X X where
  old s x := turn φ.fwd (stepBeyond t s) x
  new s f := turn φ.bwd (stepBeyond t s) f
  old_new s f := turn_bijection_cancel φ.fwd_bwd (stepBeyond t s) f
  new_old s x := turn_bijection_cancel φ.bwd_fwd (stepBeyond t s) x

theorem twistReidentifyAfter_across {X : Type} (t : Nat) (φ : CarrierBijection X X) (x : X) :
    (twistReidentifyAfter t φ).old (t + 1) ((twistReidentifyAfter t φ).new t x) = φ.fwd x :=
  (congrArg (fun b => turn φ.fwd b (turn φ.bwd (stepBeyond t t) x)) (stepBeyond_next t)).trans
    (congrArg (turn φ.fwd true)
      (congrArg (fun b => turn φ.bwd b x) (stepBeyond_self t)))

theorem twistReidentifyAfter_elsewhere {X : Type} {t s : Nat} (hne : ¬ s = t)
    (φ : CarrierBijection X X) (x : X) :
    (twistReidentifyAfter t φ).old (s + 1) ((twistReidentifyAfter t φ).new s x) = x :=
  (congrArg (fun b => turn φ.fwd b (turn φ.bwd (stepBeyond t s) x)) (stepBeyond_step t s hne)).trans
    (turn_bijection_cancel φ.fwd_bwd (stepBeyond t s) x)

theorem twistReidentifyAfter_balanced {w : World} (balanced : w.Balanced) (t : Nat)
    (φ : CarrierBijection w.Relatum w.Relatum)
    (hTrack : TracksSpan (conservationSpan (w.web.level (t + 1)) (w.web.level (t + 1))) φ) :
    (w.reidentify (twistReidentifyAfter t φ)).Balanced :=
  (World.balanced_reidentify_iff _).mpr fun s x =>
    match Nat.decEq s t with
    | isTrue same =>
      Eq.subst (motive := fun u => w.Conserves u x ((twistReidentifyAfter t φ).old (u + 1)
          ((twistReidentifyAfter t φ).new u x))) same.symm
        (Eq.subst (motive := fun y => w.Conserves t x y)
          (twistReidentifyAfter_across t φ x).symm
          ((World.conserves_iff balanced).mpr (hTrack x).symm))
    | isFalse other =>
      Eq.subst (motive := fun y => w.Conserves s x y)
        (twistReidentifyAfter_elsewhere other φ x).symm
        (balanced s x)

/-- Extract the step-`t` local `CarrierBijection` induced by any `Reidentify`. -/
def reidentifyStepBijection {X X' : Type} (σ : Reidentify X X') (t : Nat) :
    CarrierBijection X X where
  fwd c := σ.old (t + 1) (σ.new t c)
  bwd d := σ.old t (σ.new (t + 1) d)
  bwd_fwd c := (congrArg (σ.old t) (σ.new_old (t + 1) (σ.new t c))).trans (σ.old_new t c)
  fwd_bwd d := (congrArg (σ.old (t + 1)) (σ.new_old t (σ.new (t + 1) d))).trans (σ.old_new (t + 1) d)

/-- **Recovering Fixed-Carrier Symmetry Cosets & `World.fixed_iff` as the Degenerate Slice:**
When `C₁ = C₂ = w.Relatum` and `τ = CarrierBijection.id w.Relatum`, `conservation_span_fixed_iff`
recovers `Becoming.World.fixed_iff` exactly. -/
theorem world_fixed_iff_from_conservation_span {w : World} [dec : DecidableEq w.Relatum]
    (balanced : w.Balanced) (t : Nat) (c : w.Relatum) :
    ((∀ σ : Reidentify w.Relatum w.Relatum, (w.reidentify σ).Balanced →
        σ.old (t + 1) (σ.new t c) = c) ↔
      (∀ φ : CarrierBijection w.Relatum w.Relatum,
        TracksSpan (conservationSpan (w.web.level (t + 1)) (w.web.level (t + 1))) φ →
        φ.fwd c = c)) ∧
    ((∀ σ : Reidentify w.Relatum w.Relatum, (w.reidentify σ).Balanced →
        σ.old (t + 1) (σ.new t c) = c) ↔
      ∀ d : w.Relatum, w.web.level (t + 1) d = w.web.level (t + 1) c → d = c) :=
  have hDeg : (∀ σ : Reidentify w.Relatum w.Relatum, (w.reidentify σ).Balanced →
        σ.old (t + 1) (σ.new t c) = c) ↔
      (∀ φ : CarrierBijection w.Relatum w.Relatum,
        TracksSpan (conservationSpan (w.web.level (t + 1)) (w.web.level (t + 1))) φ →
        φ.fwd c = c) :=
    ⟨fun hW φ hTrack =>
       (twistReidentifyAfter_across t φ c).symm.trans
         (hW (twistReidentifyAfter t φ) (twistReidentifyAfter_balanced balanced t φ hTrack)),
     fun hC σ hBal =>
       hC (reidentifyStepBijection σ t) fun x =>
         ((World.conserves_iff balanced).mp ((World.balanced_reidentify_iff σ).mp hBal t x)).symm⟩
  have hFixed : (∀ φ : CarrierBijection w.Relatum w.Relatum,
        TracksSpan (conservationSpan (w.web.level (t + 1)) (w.web.level (t + 1))) φ →
        φ.fwd c = c) ↔
      ∀ d : w.Relatum, w.web.level (t + 1) d = w.web.level (t + 1) c → d = c :=
    conservation_span_fixed_iff (fun a b => dec a b) (τ := CarrierBijection.id w.Relatum)
      (fun _ => rfl) c
  ⟨hDeg, hDeg.trans hFixed⟩

/-! ## 4. The Sharp Identity Dissolution Wall -/

/-- A span automorphism consists of local bijections `(dom, cod)` preserving `S.link`. -/
structure SpanAuto {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) : Type where
  dom : CarrierBijection C₁ C₁
  cod : CarrierBijection C₂ C₂
  preserves_link : ∀ x y, S.link (dom.fwd x) (cod.fwd y) ↔ S.link x y

/-- Relation-preserving unique forward entity section across a span `S`: tracks `S`, is
injective, and is equivariant under all span automorphisms. -/
structure UniqueEntitySection {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (sec : C₁ → C₂) : Prop where
  tracks : ∀ x, S.link x (sec x)
  injective : ∀ x₁ x₂, sec x₁ = sec x₂ → x₁ = x₂
  equivariant : ∀ (α : SpanAuto S) (x : C₁), sec (α.dom.fwd x) = α.cod.fwd (sec x)

/-- Canonical backward provenance section across a span `S`: tracks predecessors of non-birth
successors and is equivariant under all span automorphisms. -/
structure CanonicalProvenanceSection {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) (anc : C₂ → C₁) : Prop where
  tracksParent : ∀ y, HasPredecessor S y → S.link (anc y) y
  equivariant : ∀ (α : SpanAuto S) (y : C₂), HasPredecessor S y →
    anc (α.cod.fwd y) = α.dom.fwd (anc y)

/-- **Positive Phase 1 (Bijection Slice):** every functional-bijection span admits both a
`UniqueEntitySection` and a `CanonicalProvenanceSection` (equivariance proved from the span). -/
theorem bijection_span_admits_sections {C₁ C₂ : Type} (φ : CarrierBijection C₁ C₂) :
    UniqueEntitySection (functionalStep φ.fwd) φ.fwd ∧
    CanonicalProvenanceSection (functionalStep φ.fwd) φ.bwd :=
  ⟨⟨fun _ => rfl,
    fun x₁ x₂ hEq => (φ.bwd_fwd x₁).symm.trans ((congrArg φ.bwd hEq).trans (φ.bwd_fwd x₂)),
    fun α x => (α.preserves_link x (φ.fwd x)).mpr rfl⟩,
   ⟨fun y _ => φ.fwd_bwd y,
    fun α y _ =>
      have hLink : (functionalStep φ.fwd).link (α.dom.fwd (φ.bwd y)) (α.cod.fwd y) :=
        (α.preserves_link (φ.bwd y) y).mpr (φ.fwd_bwd y)
      (congrArg φ.bwd hLink).symm.trans (φ.bwd_fwd (α.dom.fwd (φ.bwd y)))⟩⟩

/-- **Positive Phase 2 (Split-Tree Phase):** on any span with `NoMergeAmbiguity`, every backward
section is automatically canonical (equivariant under all span automorphisms). -/
theorem splitTree_backward_section_automatically_canonical {C₁ C₂ : Type}
    {S : CarrierStep C₁ C₂} (hNo : NoMergeAmbiguity S)
    {anc : C₂ → C₁} (hBack : IsBackwardSection S anc) :
    CanonicalProvenanceSection S anc :=
  ⟨hBack, fun α y hy =>
    have h1 : S.link (α.dom.fwd (anc y)) (α.cod.fwd y) :=
      (α.preserves_link (anc y) y).mpr (hBack y hy)
    have hy' : HasPredecessor S (α.cod.fwd y) := ⟨α.dom.fwd (anc y), h1⟩
    have h2 : S.link (anc (α.cod.fwd y)) (α.cod.fwd y) := hBack (α.cod.fwd y) hy'
    hNo (anc (α.cod.fwd y)) (α.dom.fwd (anc y)) (α.cod.fwd y) h2 h1⟩

/-- Two indistinguishable predecessors `x₁, x₂` (with identical outgoing link profiles) induce a
nontrivial `SpanAuto` swapping `x₁ ↔ x₂` while fixing `C₂`. -/
def indistinguishablePredecessorsSpanAuto {C₁ C₂ : Type} (S : CarrierStep C₁ C₂)
    (dec₁ : ∀ a b : C₁, Decidable (a = b)) {x₁ x₂ : C₁}
    (hIndist : ∀ y, S.link x₁ y ↔ S.link x₂ y) : SpanAuto S where
  dom := swapBijection dec₁ x₁ x₂
  cod := CarrierBijection.id C₂
  preserves_link x y := by
    show S.link (match dec₁ x x₁ with | isTrue _ => x₂ | isFalse _ => match dec₁ x x₂ with | isTrue _ => x₁ | isFalse _ => x) y ↔ S.link x y
    cases dec₁ x x₁ with
    | isTrue hx₁ =>
      exact ⟨fun h => Eq.subst (motive := fun z => S.link z y) hx₁.symm ((hIndist y).mpr h),
             fun h => (hIndist y).mp (Eq.subst (motive := fun z => S.link z y) hx₁ h)⟩
    | isFalse _ =>
      cases dec₁ x x₂ with
      | isTrue hx₂ =>
        exact ⟨fun h => Eq.subst (motive := fun z => S.link z y) hx₂.symm ((hIndist y).mp h),
               fun h => (hIndist y).mpr (Eq.subst (motive := fun z => S.link z y) hx₂ h)⟩
      | isFalse _ => exact Iff.rfl

/-- **Sharp Identity Dissolution Wall (General Theorem, `symmetric_split_merge_dissolves_unique_provenance`):**
1. Any span automorphism fixing `C₂` and moving some `x₀` refutes `UniqueEntitySection`.
2. Any pair of distinct indistinguishable predecessors `x₁ ≠ x₂` refutes `UniqueEntitySection`.
3. Any span automorphism fixing `C₂` with no fixed point on `C₁` (given an active successor)
   refutes `CanonicalProvenanceSection`. -/
theorem symmetric_split_merge_dissolves_unique_provenance {C₁ C₂ : Type} (S : CarrierStep C₁ C₂) :
    ((∃ α : SpanAuto S, (∀ y, α.cod.fwd y = y) ∧ (∃ x₀, α.dom.fwd x₀ ≠ x₀)) →
      ¬ ∃ sec : C₁ → C₂, UniqueEntitySection S sec) ∧
    ((∀ a b : C₁, Decidable (a = b)) →
      (∃ x₁ x₂ : C₁, x₁ ≠ x₂ ∧ ∀ y, S.link x₁ y ↔ S.link x₂ y) →
      ¬ ∃ sec : C₁ → C₂, UniqueEntitySection S sec) ∧
    ((∃ α : SpanAuto S, (∀ y, α.cod.fwd y = y) ∧ (∀ x, α.dom.fwd x ≠ x) ∧ (∃ y, HasPredecessor S y)) →
      ¬ ∃ anc : C₂ → C₁, CanonicalProvenanceSection S anc) :=
  ⟨fun ⟨α, hFixCod, x₀, hMove⟩ ⟨sec, hSec⟩ =>
     have hEq : sec (α.dom.fwd x₀) = sec x₀ :=
       (hSec.equivariant α x₀).trans (hFixCod (sec x₀))
     hMove (hSec.injective (α.dom.fwd x₀) x₀ hEq),
   fun dec₁ ⟨x₁, x₂, hne, hIndist⟩ ⟨sec, hSec⟩ =>
     let α := indistinguishablePredecessorsSpanAuto S dec₁ hIndist
     have hEq : sec (α.dom.fwd x₁) = sec x₁ := hSec.equivariant α x₁
     have hMove : α.dom.fwd x₁ = x₂ := swapBijection_left dec₁ x₁ x₂
     hne ((hSec.injective (α.dom.fwd x₁) x₁ hEq).symm.trans hMove),
   fun ⟨α, hFixCod, hNoFix, y₀, hy₀⟩ ⟨anc, hAnc⟩ =>
     have hEq : anc y₀ = α.dom.fwd (anc y₀) :=
       (congrArg anc (hFixCod y₀).symm).trans (hAnc.equivariant α y₀ hy₀)
     hNoFix (anc y₀) hEq.symm⟩

/-- **Bottleneck Dissolution (Non-Equivariant):** if two distinct predecessors `x₁ ≠ x₂` have a
single common allowed successor `y₀`, not even a non-equivariant injective tracking map exists. -/
theorem merge_bottleneck_dissolves_injective_tracking {C₁ C₂ : Type} (S : CarrierStep C₁ C₂)
    {x₁ x₂ : C₁} {y₀ : C₂} (hne : x₁ ≠ x₂)
    (hOnly₁ : ∀ y, S.link x₁ y → y = y₀) (hOnly₂ : ∀ y, S.link x₂ y → y = y₀) :
    ¬ ∃ sec : C₁ → C₂, (∀ x, S.link x (sec x)) ∧ (∀ a b, sec a = sec b → a = b) :=
  fun ⟨sec, hTrack, hInj⟩ =>
    hne (hInj x₁ x₂ ((hOnly₁ (sec x₁) (hTrack x₁)).trans (hOnly₂ (sec x₂) (hTrack x₂)).symm))

/-- Concrete 2-step symmetric split-merge mixing chain `Bool → Unit → Bool`. -/
def twoStepMixChain : LineageChain Bool Bool :=
  .cons (completeSpan Bool Unit) (.cons (completeSpan Unit Bool) (.nil Bool))

theorem twoStepMixChain_collapse_link (x z : Bool) : twoStepMixChain.collapse.link x z :=
  ⟨(), trivial, z, trivial, rfl⟩

def boolNotBijection : CarrierBijection Bool Bool where
  fwd := Bool.not
  bwd := Bool.not
  bwd_fwd b := match b with | false => rfl | true => rfl
  fwd_bwd b := match b with | false => rfl | true => rfl

def twoStepMixDomSwapAuto : SpanAuto twoStepMixChain.collapse where
  dom := boolNotBijection
  cod := CarrierBijection.id Bool
  preserves_link x z :=
    ⟨fun _ => twoStepMixChain_collapse_link x z,
     fun _ => twoStepMixChain_collapse_link (Bool.not x) z⟩

/-- Named `Prop` witness packaging the exact finite phase boundary between the identity-preserving
bijection slice (`SpanId Bool`) and symmetric split-merge mixing (`Bool → Unit → Bool`) (Gate 3b). -/
structure IdentityPhaseBoundaryWitness : Prop where
  mix_is_chimeric : IsChimericRecomb twoStepMixChain.collapse [false, true] [false, true]
  mix_no_unique_entity_section : ¬ ∃ sec : Bool → Bool, UniqueEntitySection twoStepMixChain.collapse sec
  mix_no_canonical_provenance : ¬ ∃ anc : Bool → Bool, CanonicalProvenanceSection twoStepMixChain.collapse anc
  mix_two_distinct_sections : ∃ s₁ s₂ : Bool → Bool,
    (∀ x, twoStepMixChain.collapse.link x (s₁ x)) ∧
    (∀ x, twoStepMixChain.collapse.link x (s₂ x)) ∧
    s₁ false ≠ s₂ false
  bottleneck_no_inj_tracking : ¬ ∃ sec : Bool → Unit,
    (∀ x, (completeSpan Bool Unit).link x (sec x)) ∧ (∀ a b, sec a = sec b → a = b)
  bijection_slice_preserves_identity :
    UniqueEntitySection (SpanId Bool) (fun b => b) ∧
    CanonicalProvenanceSection (SpanId Bool) (fun b => b)

/-- **Sharp Finite Phase-Boundary Witness (`identity_phase_boundary_witness_holds`):**
Proves that `twoStepMixChain : Bool → Unit → Bool` realizes coupled `2 → 2` chimeric mixing and
dissolves both unique forward entity sections and canonical backward provenance, while the
bijection slice `SpanId Bool` strictly preserves both. -/
theorem identity_phase_boundary_witness_holds : IdentityPhaseBoundaryWitness :=
  have hDist : Distinct [false, true] :=
    ⟨(fun hm => match mem_cons_cases hm with
       | .inl h => Bool.noConfusion h
       | .inr h => nomatch h),
     ⟨ListTests.not_mem_nil, trivial⟩⟩
  have hChim : IsChimericRecomb twoStepMixChain.collapse [false, true] [false, true] :=
    IsCompleteChimeric.toChimericRecomb
      ⟨hDist, hDist, Nat.le_refl 2, Nat.le_refl 2, fun x _ y _ => twoStepMixChain_collapse_link x y⟩
  have hDiss := symmetric_split_merge_dissolves_unique_provenance twoStepMixChain.collapse
  have hNoSec : ¬ ∃ sec : Bool → Bool, UniqueEntitySection twoStepMixChain.collapse sec :=
    hDiss.1 ⟨twoStepMixDomSwapAuto, fun _ => rfl, false, fun h => Bool.noConfusion h⟩
  have hNoAnc : ¬ ∃ anc : Bool → Bool, CanonicalProvenanceSection twoStepMixChain.collapse anc :=
    hDiss.2.2 ⟨twoStepMixDomSwapAuto, fun _ => rfl,
      (fun | false => fun h => Bool.noConfusion h | true => fun h => Bool.noConfusion h),
      false, false, twoStepMixChain_collapse_link false false⟩
  have hTwo : ∃ s₁ s₂ : Bool → Bool,
      (∀ x, twoStepMixChain.collapse.link x (s₁ x)) ∧
      (∀ x, twoStepMixChain.collapse.link x (s₂ x)) ∧
      s₁ false ≠ s₂ false :=
    ⟨fun b => b, Bool.not,
     fun x => twoStepMixChain_collapse_link x x,
     fun x => twoStepMixChain_collapse_link x (Bool.not x),
     fun h => Bool.noConfusion h⟩
  have hBot : ¬ ∃ sec : Bool → Unit,
      (∀ x, (completeSpan Bool Unit).link x (sec x)) ∧ (∀ a b, sec a = sec b → a = b) :=
    merge_bottleneck_dissolves_injective_tracking (completeSpan Bool Unit) (x₁ := false) (x₂ := true) (y₀ := ())
      (fun h => Bool.noConfusion h) (fun _ _ => rfl) (fun _ _ => rfl)
  have hBij : UniqueEntitySection (SpanId Bool) (fun b => b) ∧
      CanonicalProvenanceSection (SpanId Bool) (fun b => b) :=
    bijection_span_admits_sections (CarrierBijection.id Bool)
  ⟨hChim, hNoSec, hNoAnc, hTwo, hBot, hBij⟩

end OpenCarrierIdentity
