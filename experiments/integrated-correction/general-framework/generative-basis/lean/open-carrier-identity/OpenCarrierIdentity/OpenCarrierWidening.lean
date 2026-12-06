import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.Growth

/-!
# Carrier-Independent Relational Widening & Mixed-Turnover Separation (`OpenCarrierIdentity.OpenCarrierWidening`)

Pure `0`-axiom, `Init`-only layer depending only on `Becoming.{Prelude,CoreHelpers,Kernel.Modal,
Viability,Growth}` (`0` axioms, `0` `propext`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorry`,
`0` warnings).

## Relation to `OpenCarrierEmergence.RenewalRichness` and `Becoming.Growth`
`Becoming.Growth` compares fixed carrier types via a point map `e : F → F'`, and
`OpenCarrierEmergence.RenewalRichness` compares time-indexed carrier families via a point map
`e : ∀ t, Form₁ t → Form₂ t`. This module complements both without duplication by comparing two
**heterogeneous** transition systems `(C₁, R₁)` and `(C₂, R₂)` across **distinct** carrier types
via **faithful relational embeddings** `rel : C₁ → C₂ → Prop` and **pullback admissibility**,
requiring neither a shared ambient carrier type, entity naming, nor single-valued maps.

## What this module establishes
1. **Carrier-Independent Relational Embeddings & Pullback Viability (`CarrierRelSystem`,
   `IsFaithfulRelEmbed`, `RelAdmitsEmbed`, `RelWidens`):**
   - Reflexivity (`relAdmitsEmbed_refl`), transitivity (`relAdmitsEmbed_trans`), and widening
     composition (`relWidens_comp_right`, `relWidens_comp_left`).
   - Exact pullback preservation of `Becoming.Kernel.Modal.Closed` viability via
     `Becoming.Kernel.Modal.widening_preserves_closed` (`closed_preserved_under_pullback_widening`)
     and `Becoming.Viability.Certificate` (`viability_certificate_pullback`).
   - Specialization from functional embeddings (`faithfulRelEmbed_of_inj_map`) and `Becoming.Web`
     inclusion (`webIncludes_induces_faithfulRelEmbed`).
2. **Carrier-Independent Renewal Capacity (`RelationalTurnoverProfile`, `RelationalCapacityWidens`,
   `StrictRelationalCapacityWidens`):**
   - Subtraction-free `Nat` invariants (`FloorSafe`, `SurplusAtLeast`, `StrictSurplusAbove`,
     `activeCount`, `renewingCount`, `coupledPairCount`).
   - Reflexivity, transitivity, strict irreflexivity, relabeling invariance without `funext`, and
     order-independent monotonicity under arbitrary faithful relations `rel : C₁ → C₂ → Prop`
     (`faithfulCapacityEmbedding_mono`, `strictRelationalCapacityWidens_of_unmapped_renewing`).
3. **Sharp Mixed-Turnover Incomparability Wall (`heterogeneous_turnover_separates_widening_from_subset_inclusion`):**
   - Explicit inhabited `Type 0` witness proving that constructive heterogeneous turnover (replacing
     a depleted channel with fresh unmapped renewing channels) achieves strict relational capacity
     widening while violating fixed-carrier subset inclusion (`¬ SubsetIncludes oldSub newSub`),
     and works natively across completely disjoint carrier types (`OldChannel` vs `NewChannel`).
   - Explicit inhabited `Type 0` countermodel proving that two mixed-turnover trajectories
     (`2`-cycle + loop vs `3`-cycle) are mutually incomparable under pure relational admission and
     relational capacity widening despite equal aggregate cardinality (`activeCount = 3`,
     `renewingCount = 3`), equal aggregate supply/draw, and `FloorSafe`.

## Scope and limitations
- **What is not proved:** Finite-slice cardinality or relational widening up to a given trajectory
  never certifies eternal viability past unobserved steps, nor does relational embedding settle
  empirical correspondence outside the modeled transition relations and admission predicates.
- On infinite carrier types, pure relational widening (`RelWidens`) can embed a carrier into a
  proper subset of itself; strict irreflexivity holds on finite `Distinct` active slices via
  `StrictRelationalCapacityWidens`.
-/

namespace OpenCarrierIdentity

open Becoming
open Becoming.Kernel.Modal

universe u v w

/-! ## 1. Pure `0`-Axiom `List`, `orderedPairs`, and Relational-Matching Helpers -/

/-- Filtering an appended list splits into filtering each half. -/
theorem filter_append {α : Type} (p : α → Bool) :
    ∀ xs ys : List α, (xs ++ ys).filter p = xs.filter p ++ ys.filter p
  | [], _ => rfl
  | x :: xs, ys => by
    show (match p x with | true => x :: (xs ++ ys).filter p | false => (xs ++ ys).filter p) =
      (match p x with | true => x :: xs.filter p | false => xs.filter p) ++ ys.filter p
    cases p x with
    | true => exact congrArg (x :: ·) (filter_append p xs ys)
    | false => exact filter_append p xs ys

/-- Filtering a `Distinct` list preserves `Distinct`. -/
theorem distinct_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, Distinct xs → Distinct (xs.filter p)
  | [], _ => trivial
  | a :: xs, ⟨hFresh, hDist⟩ => by
    show Distinct (match p a with | true => a :: xs.filter p | false => xs.filter p)
    cases p a with
    | true =>
      exact ⟨fun hm => hFresh (ListTests.mem_filter_iff.mp hm).1, distinct_filter p hDist⟩
    | false =>
      exact distinct_filter p hDist

/-- Mapping a list shifts `total` to the composed quantity. -/
theorem total_map {α β : Type} (φ : α → β) (q : β → Nat) :
    ∀ xs : List α, total (xs.map φ) q = total xs (fun a => q (φ a))
  | [] => rfl
  | a :: xs => congrArg (q (φ a) + ·) (total_map φ q xs)

/-- Counting `cond (p x) 1 0` over a list equals the length of `xs.filter p`. -/
theorem total_cond_one_eq_filter_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, total xs (fun x => cond (p x) 1 0) = (xs.filter p).length
  | [] => rfl
  | x :: xs => by
    show cond (p x) 1 0 + total xs (fun a => cond (p a) 1 0) =
      (match p x with | true => x :: xs.filter p | false => xs.filter p).length
    cases p x with
    | true =>
      show 1 + total xs (fun a => cond (p a) 1 0) = (xs.filter p).length + 1
      rw [total_cond_one_eq_filter_length p xs, Nat.add_comm]
    | false =>
      show 0 + total xs (fun a => cond (p a) 1 0) = (xs.filter p).length
      rw [Nat.zero_add, total_cond_one_eq_filter_length p xs]

/-- Ordered pairs `(x, y)` pairing a head element `x` with each tail element `y ∈ ys`. -/
def pairsWith {α : Type} (x : α) : List α → List (α × α)
  | [] => []
  | y :: ys => (x, y) :: pairsWith x ys

/-- All strictly ordered index pairs `(xs[i], xs[j])` with `i < j`. -/
def orderedPairs {α : Type} : List α → List (α × α)
  | [] => []
  | x :: xs => pairsWith x xs ++ orderedPairs xs

/-- Count of tail elements `y ∈ ys` satisfying `p x y = true`. -/
def countPairsWith {α : Type} (p : α → α → Bool) (x : α) : List α → Nat
  | [] => 0
  | y :: ys => cond (p x y) 1 0 + countPairsWith p x ys

/-- Count of strictly ordered index pairs `(xs[i], xs[j])` (`i < j`) satisfying `p`. -/
def orderedPairCount {α : Type} (p : α → α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => countPairsWith p x xs + orderedPairCount p xs

theorem countPairsWith_map {α β : Type} (φ : α → β) (p : α → α → Bool) (q : β → β → Bool)
    (hPres : ∀ a b, p a b = q (φ a) (φ b)) (x : α) :
    ∀ ys : List α, countPairsWith q (φ x) (ys.map φ) = countPairsWith p x ys
  | [] => rfl
  | y :: ys =>
    Naturals.add_congr (congrArg (fun b => cond b 1 0) (hPres x y).symm)
      (countPairsWith_map φ p q hPres x ys)

/-- Pointwise relabeling invariance of `orderedPairCount` under `List.map` (zero `funext`). -/
theorem orderedPairCount_map {α β : Type} (φ : α → β) (p : α → α → Bool) (q : β → β → Bool)
    (hPres : ∀ a b, p a b = q (φ a) (φ b)) :
    ∀ xs : List α, orderedPairCount q (xs.map φ) = orderedPairCount p xs
  | [] => rfl
  | x :: xs =>
    Naturals.add_congr (countPairsWith_map φ p q hPres x xs)
      (orderedPairCount_map φ p q hPres xs)

theorem countPairsWith_eq_filter_length {α : Type} (p : α → α → Bool) (x : α) :
    ∀ ys : List α,
      countPairsWith p x ys = ((pairsWith x ys).filter (fun pr => p pr.1 pr.2)).length
  | [] => rfl
  | y :: ys => by
    show cond (p x y) 1 0 + countPairsWith p x ys =
      (match p x y with
        | true => (x, y) :: (pairsWith x ys).filter (fun pr => p pr.1 pr.2)
        | false => (pairsWith x ys).filter (fun pr => p pr.1 pr.2)).length
    cases p x y with
    | true =>
      show 1 + countPairsWith p x ys =
        ((pairsWith x ys).filter (fun pr => p pr.1 pr.2)).length + 1
      rw [countPairsWith_eq_filter_length p x ys, Nat.add_comm]
    | false =>
      show 0 + countPairsWith p x ys = ((pairsWith x ys).filter (fun pr => p pr.1 pr.2)).length
      rw [Nat.zero_add, countPairsWith_eq_filter_length p x ys]

theorem orderedPairCount_eq_filter_length {α : Type} (p : α → α → Bool) :
    ∀ xs : List α,
      orderedPairCount p xs = ((orderedPairs xs).filter (fun pr => p pr.1 pr.2)).length
  | [] => rfl
  | x :: xs => by
    show countPairsWith p x xs + orderedPairCount p xs =
      ((pairsWith x xs ++ orderedPairs xs).filter (fun pr => p pr.1 pr.2)).length
    rw [filter_append, ListTests.length_append,
        countPairsWith_eq_filter_length p x xs, orderedPairCount_eq_filter_length p xs]

theorem mem_pairsWith_iff {α : Type} {x a b : α} :
    ∀ {ys : List α}, (a, b) ∈ pairsWith x ys ↔ a = x ∧ b ∈ ys
  | [] => ⟨(fun hm => nomatch hm), (fun ⟨_, hb⟩ => nomatch hb)⟩
  | y :: ys => by
    constructor
    · intro hm
      cases mem_cons_cases hm with
      | inl hEq =>
        have ha : a = x := congrArg Prod.fst hEq
        have hb : b = y := congrArg Prod.snd hEq
        exact ⟨ha, Eq.subst (motive := fun z => z ∈ y :: ys) hb.symm (List.Mem.head ys)⟩
      | inr hm' =>
        have ih := (mem_pairsWith_iff (x := x) (a := a) (b := b) (ys := ys)).mp hm'
        exact ⟨ih.1, List.Mem.tail y ih.2⟩
    · intro ⟨ha, hb⟩
      cases mem_cons_cases hb with
      | inl hby =>
        have hPair : (a, b) = (x, y) := congr (congrArg Prod.mk ha) hby
        exact Eq.subst (motive := fun pr => pr ∈ (x, y) :: pairsWith x ys) hPair.symm
          (List.Mem.head _)
      | inr hb' =>
        exact List.Mem.tail _
          ((mem_pairsWith_iff (x := x) (a := a) (b := b) (ys := ys)).mpr ⟨ha, hb'⟩)

theorem mem_orderedPairs_mem {α : Type} {a b : α} :
    ∀ {xs : List α}, (a, b) ∈ orderedPairs xs → a ∈ xs ∧ b ∈ xs
  | [], hm => nomatch hm
  | x :: xs, hm =>
    match ListTests.mem_append_iff.mp hm with
    | .inl hL =>
      have hP := mem_pairsWith_iff.mp hL
      ⟨Eq.subst (motive := fun z => z ∈ x :: xs) hP.1.symm (List.Mem.head xs),
       List.Mem.tail x hP.2⟩
    | .inr hR =>
      have ih := mem_orderedPairs_mem hR
      ⟨List.Mem.tail x ih.1, List.Mem.tail x ih.2⟩

theorem mem_orderedPairs_ne {α : Type} {a b : α} :
    ∀ {xs : List α}, Distinct xs → (a, b) ∈ orderedPairs xs → a ≠ b
  | [], _, hm => nomatch hm
  | _ :: xs, ⟨hFresh, hDist⟩, hm =>
    match ListTests.mem_append_iff.mp hm with
    | .inl hL =>
      have hP := mem_pairsWith_iff.mp hL
      fun hab => hFresh (Eq.subst (motive := fun z => z ∈ xs) (hab.symm.trans hP.1) hP.2)
    | .inr hR => mem_orderedPairs_ne hDist hR

theorem not_mem_orderedPairs_swap {α : Type} {a b : α} :
    ∀ {xs : List α}, Distinct xs → (a, b) ∈ orderedPairs xs → ¬ (b, a) ∈ orderedPairs xs
  | [], _, hm, _ => nomatch hm
  | _ :: xs, ⟨hFresh, hDist⟩, hm1, hm2 =>
    match ListTests.mem_append_iff.mp hm1, ListTests.mem_append_iff.mp hm2 with
    | .inl hL1, .inl hL2 =>
      have h1 := mem_pairsWith_iff.mp hL1
      have h2 := mem_pairsWith_iff.mp hL2
      hFresh (Eq.subst (motive := fun z => z ∈ xs) h2.1 h1.2)
    | .inl hL1, .inr hR2 =>
      have h1 := mem_pairsWith_iff.mp hL1
      have h2 := mem_orderedPairs_mem hR2
      hFresh (Eq.subst (motive := fun z => z ∈ xs) h1.1 h2.2)
    | .inr hR1, .inl hL2 =>
      have h1 := mem_orderedPairs_mem hR1
      have h2 := mem_pairsWith_iff.mp hL2
      hFresh (Eq.subst (motive := fun z => z ∈ xs) h2.1 h1.2)
    | .inr hR1, .inr hR2 =>
      not_mem_orderedPairs_swap hDist hR1 hR2

theorem distinct_pairsWith {α : Type} (x : α) :
    ∀ {ys : List α}, Distinct ys → Distinct (pairsWith x ys)
  | [], _ => trivial
  | _ :: _, ⟨hFresh, hDist⟩ =>
    ⟨fun hm => hFresh (mem_pairsWith_iff.mp hm).2, distinct_pairsWith x hDist⟩

theorem distinct_orderedPairs {α : Type} :
    ∀ {xs : List α}, Distinct xs → Distinct (orderedPairs xs)
  | [], _ => trivial
  | x :: xs, ⟨hFresh, hDist⟩ =>
    distinct_append (distinct_pairsWith x hDist) (distinct_orderedPairs hDist)
      (fun
        | (_, _), hL, hR =>
          hFresh (Eq.subst (motive := fun z => z ∈ xs) (mem_pairsWith_iff.mp hL).1
            (mem_orderedPairs_mem hR).1))

theorem mem_orderedPairs_or_swap {α : Type} {a b : α} (hne : a ≠ b) :
    ∀ {xs : List α}, a ∈ xs → b ∈ xs →
      (a, b) ∈ orderedPairs xs ∨ (b, a) ∈ orderedPairs xs
  | [], ha, _ => nomatch ha
  | _ :: _, ha, hb =>
    match mem_cons_cases ha, mem_cons_cases hb with
    | .inl hax, .inl hbx => absurd (hax.trans hbx.symm) hne
    | .inl hax, .inr hb' =>
      .inl (mem_append_of_left _ (mem_pairsWith_iff.mpr ⟨hax, hb'⟩))
    | .inr ha', .inl hbx =>
      .inr (mem_append_of_left _ (mem_pairsWith_iff.mpr ⟨hbx, ha'⟩))
    | .inr ha', .inr hb' =>
      match mem_orderedPairs_or_swap hne ha' hb' with
      | .inl h1 => .inl (mem_append_of_right _ h1)
      | .inr h2 => .inr (mem_append_of_right _ h2)

/-- Order-independent list length bound under any faithful binary relation `rel`. -/
theorem list_length_le_of_rel {α β : Type} {xs : List α} {ys : List β}
    (hDistX : Distinct xs) (rel : α → β → Prop)
    (hSerial : ∀ a, a ∈ xs → ∃ b, b ∈ ys ∧ rel a b)
    (hInj : ∀ a₁ a₂ b, a₁ ∈ xs → a₂ ∈ xs → b ∈ ys → rel a₁ b → rel a₂ b → a₁ = a₂) :
    xs.length ≤ ys.length :=
  length_le_of_matched (S := fun a b => b ∈ ys ∧ rel a b) hDistX
    (fun a ha =>
      match hSerial a ha with
      | ⟨b, hbMem, hRel⟩ => ⟨b, hbMem, ⟨hbMem, hRel⟩⟩)
    (fun a₁ a₂ b ha₁ ha₂ ⟨hbMem, h1⟩ ⟨_, h2⟩ => hInj a₁ a₂ b ha₁ ha₂ hbMem h1 h2)

/-- Order-independent monotonicity of active-item counts under any faithful binary relation `rel`
(no functional map `α → β` required). -/
theorem total_cond_one_le_of_rel {α β : Type} (p₁ : α → Bool) (p₂ : β → Bool)
    {xs : List α} {ys : List β} (hDistX : Distinct xs)
    (rel : α → β → Prop)
    (hSerial : ∀ a, a ∈ xs → ∃ b, b ∈ ys ∧ rel a b)
    (hInj : ∀ a₁ a₂ b, a₁ ∈ xs → a₂ ∈ xs → b ∈ ys → rel a₁ b → rel a₂ b → a₁ = a₂)
    (hPres : ∀ a b, a ∈ xs → b ∈ ys → rel a b → p₁ a = true → p₂ b = true) :
    total xs (fun a => cond (p₁ a) 1 0) ≤ total ys (fun b => cond (p₂ b) 1 0) := by
  rw [total_cond_one_eq_filter_length p₁ xs, total_cond_one_eq_filter_length p₂ ys]
  refine length_le_of_matched (S := fun a b => b ∈ ys ∧ rel a b) (distinct_filter p₁ hDistX) ?_ ?_
  · intro a ha
    have hF := ListTests.mem_filter_iff.mp ha
    match hSerial a hF.1 with
    | ⟨b, hbMem, hRel⟩ =>
      exact ⟨b, ListTests.mem_filter_iff.mpr ⟨hbMem, hPres a b hF.1 hbMem hRel hF.2⟩,
             ⟨hbMem, hRel⟩⟩
  · intro a₁ a₂ b ha₁ ha₂ ⟨hbMem, h1⟩ ⟨_, h2⟩
    exact hInj a₁ a₂ b (ListTests.mem_filter_iff.mp ha₁).1 (ListTests.mem_filter_iff.mp ha₂).1
      hbMem h1 h2

/-- Strict monotonicity of active-item counts when an extra target element `bStar` satisfies `p₂`
and lies outside `rel(xs)`. -/
theorem total_cond_one_lt_of_rel_extra {α β : Type} (p₁ : α → Bool) (p₂ : β → Bool)
    {xs : List α} {ys : List β} (hDistX : Distinct xs)
    (rel : α → β → Prop)
    (hSerial : ∀ a, a ∈ xs → ∃ b, b ∈ ys ∧ rel a b)
    (hInj : ∀ a₁ a₂ b, a₁ ∈ xs → a₂ ∈ xs → b ∈ ys → rel a₁ b → rel a₂ b → a₁ = a₂)
    (hPres : ∀ a b, a ∈ xs → b ∈ ys → rel a b → p₁ a = true → p₂ b = true)
    {bStar : β} (hbMem : bStar ∈ ys) (hbP : p₂ bStar = true)
    (hbFresh : ∀ a, a ∈ xs → ¬ rel a bStar) :
    total xs (fun a => cond (p₁ a) 1 0) < total ys (fun b => cond (p₂ b) 1 0) := by
  rw [total_cond_one_eq_filter_length p₁ xs, total_cond_one_eq_filter_length p₂ ys]
  have hbFilt : bStar ∈ ys.filter p₂ := ListTests.mem_filter_iff.mpr ⟨hbMem, hbP⟩
  match List.append_of_mem hbFilt with
  | ⟨p, q, hSplit⟩ =>
    have hLe : (xs.filter p₁).length ≤ (p ++ q).length :=
      length_le_of_matched (S := fun a b => b ∈ ys ∧ rel a b) (distinct_filter p₁ hDistX)
        (fun a ha =>
          have hF := ListTests.mem_filter_iff.mp ha
          match hSerial a hF.1 with
          | ⟨b, hbY, hRel⟩ =>
            have hNe : b ≠ bStar := fun hEq => hbFresh a hF.1 (Eq.subst (motive := rel a) hEq hRel)
            have hm : b ∈ p ++ bStar :: q :=
              Eq.subst (motive := fun l => b ∈ l) hSplit
                (ListTests.mem_filter_iff.mpr ⟨hbY, hPres a b hF.1 hbY hRel hF.2⟩)
            ⟨b, mem_remove hNe hm, ⟨hbY, hRel⟩⟩)
        (fun a₁ a₂ b ha₁ ha₂ ⟨hbY, h1⟩ ⟨_, h2⟩ =>
          hInj a₁ a₂ b (ListTests.mem_filter_iff.mp ha₁).1 (ListTests.mem_filter_iff.mp ha₂).1
            hbY h1 h2)
    have hLen : (ys.filter p₂).length = (p ++ q).length + 1 :=
      (congrArg List.length hSplit).trans
        ((ListTests.length_append p (bStar :: q)).trans
          ((Nat.add_succ _ _).trans (congrArg Nat.succ (ListTests.length_append p q).symm)))
    exact Eq.subst (motive := fun k => (xs.filter p₁).length < k) hLen.symm
      (Nat.lt_succ_of_le hLe)

/-- Order-independent monotonicity of `orderedPairCount` under any faithful binary relation `rel`
when `p₂` is symmetric (works even for one-to-many split relations without `DecidableEq`). -/
theorem orderedPairCount_le_of_rel {α β : Type}
    (p₁ : α → α → Bool) (p₂ : β → β → Bool) (hSym₂ : ∀ u v, p₂ u v = p₂ v u)
    {xs : List α} {ys : List β} (hDistX : Distinct xs)
    (rel : α → β → Prop)
    (hSerial : ∀ a, a ∈ xs → ∃ b, b ∈ ys ∧ rel a b)
    (hInj : ∀ a₁ a₂ b, a₁ ∈ xs → a₂ ∈ xs → b ∈ ys → rel a₁ b → rel a₂ b → a₁ = a₂)
    (hPres : ∀ a₁ a₂ b₁ b₂, a₁ ∈ xs → a₂ ∈ xs → b₁ ∈ ys → b₂ ∈ ys →
      rel a₁ b₁ → rel a₂ b₂ → p₁ a₁ a₂ = true → p₂ b₁ b₂ = true) :
    orderedPairCount p₁ xs ≤ orderedPairCount p₂ ys := by
  rw [orderedPairCount_eq_filter_length p₁ xs, orderedPairCount_eq_filter_length p₂ ys]
  refine length_le_of_matched
    (S := fun (a : α × α) (b : β × β) =>
      b.1 ∈ ys ∧ b.2 ∈ ys ∧
      ((rel a.1 b.1 ∧ rel a.2 b.2) ∨ (rel a.1 b.2 ∧ rel a.2 b.1)))
    (distinct_filter _ (distinct_orderedPairs hDistX)) ?_ ?_
  · intro ⟨a₁, a₂⟩ hMem
    have hF := ListTests.mem_filter_iff.mp hMem
    have hInX := mem_orderedPairs_mem hF.1
    have hNeA : a₁ ≠ a₂ := mem_orderedPairs_ne hDistX hF.1
    match hSerial a₁ hInX.1, hSerial a₂ hInX.2 with
    | ⟨b₁, hb₁, hRel₁⟩, ⟨b₂, hb₂, hRel₂⟩ =>
      have hNeB : b₁ ≠ b₂ := fun hEq =>
        hNeA (hInj a₁ a₂ b₁ hInX.1 hInX.2 hb₁ hRel₁ (Eq.subst (motive := rel a₂) hEq.symm hRel₂))
      have hP2 : p₂ b₁ b₂ = true := hPres a₁ a₂ b₁ b₂ hInX.1 hInX.2 hb₁ hb₂ hRel₁ hRel₂ hF.2
      match mem_orderedPairs_or_swap hNeB hb₁ hb₂ with
      | .inl hOrd =>
        exact ⟨(b₁, b₂), ListTests.mem_filter_iff.mpr ⟨hOrd, hP2⟩,
               ⟨hb₁, hb₂, .inl ⟨hRel₁, hRel₂⟩⟩⟩
      | .inr hSwap =>
        have hP2' : p₂ b₂ b₁ = true := (hSym₂ b₂ b₁).trans hP2
        exact ⟨(b₂, b₁), ListTests.mem_filter_iff.mpr ⟨hSwap, hP2'⟩,
               ⟨hb₂, hb₁, .inr ⟨hRel₁, hRel₂⟩⟩⟩
  · intro ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩ ⟨b₁, b₂⟩ hM1 hM2 ⟨hb₁, hb₂, hS1⟩ ⟨_, _, hS2⟩
    have hF1 := (ListTests.mem_filter_iff.mp hM1).1
    have hF2 := (ListTests.mem_filter_iff.mp hM2).1
    have hIn1 := mem_orderedPairs_mem hF1
    have hIn2 := mem_orderedPairs_mem hF2
    match hS1, hS2 with
    | .inl ⟨r11, r12⟩, .inl ⟨r21, r22⟩ =>
      exact congr (congrArg Prod.mk (hInj a₁ a₁' b₁ hIn1.1 hIn2.1 hb₁ r11 r21))
        (hInj a₂ a₂' b₂ hIn1.2 hIn2.2 hb₂ r12 r22)
    | .inr ⟨r11, r12⟩, .inr ⟨r21, r22⟩ =>
      exact congr (congrArg Prod.mk (hInj a₁ a₁' b₂ hIn1.1 hIn2.1 hb₂ r11 r21))
        (hInj a₂ a₂' b₁ hIn1.2 hIn2.2 hb₁ r12 r22)
    | .inl ⟨r11, r12⟩, .inr ⟨r21, r22⟩ =>
      have e1 : a₁ = a₂' := hInj a₁ a₂' b₁ hIn1.1 hIn2.2 hb₁ r11 r22
      have e2 : a₂ = a₁' := hInj a₂ a₁' b₂ hIn1.2 hIn2.1 hb₂ r12 r21
      have hSwapMem : (a₂, a₁) ∈ orderedPairs xs :=
        Eq.subst (motive := fun pr => pr ∈ orderedPairs xs)
          (congr (congrArg Prod.mk e2.symm) e1.symm) hF2
      exact absurd hSwapMem (not_mem_orderedPairs_swap hDistX hF1)
    | .inr ⟨r11, r12⟩, .inl ⟨r21, r22⟩ =>
      have e2 : a₂ = a₁' := hInj a₂ a₁' b₁ hIn1.2 hIn2.1 hb₁ r12 r21
      have e1 : a₁ = a₂' := hInj a₁ a₂' b₂ hIn1.1 hIn2.2 hb₂ r11 r22
      have hSwapMem : (a₂, a₁) ∈ orderedPairs xs :=
        Eq.subst (motive := fun pr => pr ∈ orderedPairs xs)
          (congr (congrArg Prod.mk e2.symm) e1.symm) hF2
      exact absurd hSwapMem (not_mem_orderedPairs_swap hDistX hF1)

/-! ## 2. Heterogeneous Transition Systems, Faithful Relational Embeddings, & Pullback Viability -/

set_option genInjectivity false in
/-- Heterogeneous carrier transition system `(C, step, admits)` carrying its own carrier type `C`
without requiring any shared ambient universe or entity naming. -/
structure CarrierRelSystem (C : Type u) : Type u where
  step : C → C → Prop
  admits : C → Prop

/-- Universal pullback of a target predicate `P₂ : C₂ → Prop` along correspondence `rel : C₁ → C₂ → Prop`. -/
def pullbackPred {C₁ : Type u} {C₂ : Type v} (rel : C₁ → C₂ → Prop)
    (P₂ : C₂ → Prop) (x : C₁) : Prop :=
  ∀ y, rel x y → P₂ y

/-- Pullback transition relation induced on `C₁` by `R₂` along `rel`: every `rel`-successor
of `x'` has a `rel`-predecessor of `x` linked by `R₂`. -/
def relPullbackStep {C₁ : Type u} {C₂ : Type v} (rel : C₁ → C₂ → Prop)
    (R₂ : C₂ → C₂ → Prop) (x x' : C₁) : Prop :=
  ∀ y', rel x' y' → ∃ y, rel x y ∧ R₂ y y'

/-- **Pullback admissibility** of a correspondence `rel : C₁ → C₂ → Prop` between heterogeneous
transition systems: every admitted `x` has an admitted `rel`-image, `rel` respects admission, and
`S₁.step` refines `relPullbackStep rel S₂.step`. -/
def PullbackAdmissible {C₁ : Type u} {C₂ : Type v}
    (S₁ : CarrierRelSystem C₁) (S₂ : CarrierRelSystem C₂)
    (rel : C₁ → C₂ → Prop) : Prop :=
  (∀ x, S₁.admits x → ∃ y, S₂.admits y ∧ rel x y) ∧
  (∀ x y, S₁.admits x → rel x y → S₂.admits y) ∧
  (∀ x x', S₁.step x x' → relPullbackStep rel S₂.step x x')

set_option genInjectivity false in
/-- **Faithful relational embedding** from `(C₁, S₁)` into `(C₂, S₂)` along `rel : C₁ → C₂ → Prop`:
pullback-admissible and right-injective on admitted states (no conflation of distinct admitted
channels in `C₁`), without assuming `rel` is single-valued. -/
structure IsFaithfulRelEmbed {C₁ : Type u} {C₂ : Type v}
    (S₁ : CarrierRelSystem C₁) (S₂ : CarrierRelSystem C₂)
    (rel : C₁ → C₂ → Prop) : Prop where
  serial : ∀ x, S₁.admits x → ∃ y, S₂.admits y ∧ rel x y
  admitPres : ∀ x y, S₁.admits x → rel x y → S₂.admits y
  injective : ∀ x₁ x₂ y, S₁.admits x₁ → S₁.admits x₂ → S₂.admits y →
    rel x₁ y → rel x₂ y → x₁ = x₂
  stepPullback : ∀ x x', S₁.step x x' → relPullbackStep rel S₂.step x x'

theorem IsFaithfulRelEmbed.pullbackAdmissible {C₁ : Type u} {C₂ : Type v}
    {S₁ : CarrierRelSystem C₁} {S₂ : CarrierRelSystem C₂} {rel : C₁ → C₂ → Prop}
    (hEmb : IsFaithfulRelEmbed S₁ S₂ rel) :
    PullbackAdmissible S₁ S₂ rel :=
  ⟨hEmb.serial, hEmb.admitPres, hEmb.stepPullback⟩

/-- Carrier-independent relational admission preorder between heterogeneous transition systems. -/
def RelAdmitsEmbed {C₁ : Type u} {C₂ : Type v}
    (S₁ : CarrierRelSystem C₁) (S₂ : CarrierRelSystem C₂) : Prop :=
  ∃ rel : C₁ → C₂ → Prop, IsFaithfulRelEmbed S₁ S₂ rel

/-- Strict carrier-independent relational widening: `S₁` embeds faithfully into `S₂` while `S₂`
admits at least one carrier `yStar` unrelated to every admitted carrier of `S₁`. -/
def RelWidens {C₁ : Type u} {C₂ : Type v}
    (S₁ : CarrierRelSystem C₁) (S₂ : CarrierRelSystem C₂) : Prop :=
  ∃ rel : C₁ → C₂ → Prop,
    IsFaithfulRelEmbed S₁ S₂ rel ∧
    ∃ yStar : C₂, S₂.admits yStar ∧ ∀ x, S₁.admits x → ¬ rel x yStar

/-- Relational composition of heterogeneous correspondences. -/
def relComp {C₁ : Type u} {C₂ : Type v} {C₃ : Type w}
    (rel₁₂ : C₁ → C₂ → Prop) (rel₂₃ : C₂ → C₃ → Prop) (x : C₁) (z : C₃) : Prop :=
  ∃ y, rel₁₂ x y ∧ rel₂₃ y z

/-- Identity faithful relational embedding on any `CarrierRelSystem`. -/
theorem isFaithfulRelEmbed_refl {C : Type u} (S : CarrierRelSystem C) :
    IsFaithfulRelEmbed S S Eq where
  serial x hx := ⟨x, hx, rfl⟩
  admitPres _ _ hx hEq := Eq.subst (motive := S.admits) hEq hx
  injective _ _ _ _ _ _ h1 h2 := h1.trans h2.symm
  stepPullback x _ hStep _ hEq :=
    ⟨x, rfl, Eq.subst (motive := fun z => S.step x z) hEq hStep⟩

/-- Reflexivity of `RelAdmitsEmbed` along equality (no shared ambient supertype needed). -/
theorem relAdmitsEmbed_refl {C : Type u} (S : CarrierRelSystem C) : RelAdmitsEmbed S S :=
  ⟨Eq, isFaithfulRelEmbed_refl S⟩

/-- Composition of faithful relational embeddings across arbitrary carrier types. -/
theorem isFaithfulRelEmbed_comp {C₁ : Type u} {C₂ : Type v} {C₃ : Type w}
    {S₁ : CarrierRelSystem C₁} {S₂ : CarrierRelSystem C₂} {S₃ : CarrierRelSystem C₃}
    {rel₁₂ : C₁ → C₂ → Prop} {rel₂₃ : C₂ → C₃ → Prop}
    (h₁₂ : IsFaithfulRelEmbed S₁ S₂ rel₁₂) (h₂₃ : IsFaithfulRelEmbed S₂ S₃ rel₂₃) :
    IsFaithfulRelEmbed S₁ S₃ (relComp rel₁₂ rel₂₃) where
  serial x hx :=
    match h₁₂.serial x hx with
    | ⟨y, hy, r12⟩ =>
      match h₂₃.serial y hy with
      | ⟨z, hz, r23⟩ => ⟨z, hz, ⟨y, r12, r23⟩⟩
  admitPres x z hx hComp :=
    match hComp with
    | ⟨y, r12, r23⟩ => h₂₃.admitPres y z (h₁₂.admitPres x y hx r12) r23
  injective x₁ x₂ z hx₁ hx₂ hz hComp₁ hComp₂ :=
    match hComp₁, hComp₂ with
    | ⟨y₁, r12₁, r23₁⟩, ⟨y₂, r12₂, r23₂⟩ =>
      have hy₁ : S₂.admits y₁ := h₁₂.admitPres x₁ y₁ hx₁ r12₁
      have hy₂ : S₂.admits y₂ := h₁₂.admitPres x₂ y₂ hx₂ r12₂
      have hyEq : y₁ = y₂ := h₂₃.injective y₁ y₂ z hy₁ hy₂ hz r23₁ r23₂
      h₁₂.injective x₁ x₂ y₁ hx₁ hx₂ hy₁ r12₁ (Eq.subst (motive := rel₁₂ x₂) hyEq.symm r12₂)
  stepPullback x x' hStep₁ z' hComp' :=
    match hComp' with
    | ⟨y', r12', r23'⟩ =>
      match h₁₂.stepPullback x x' hStep₁ y' r12' with
      | ⟨y, r12, hStep₂⟩ =>
        match h₂₃.stepPullback y y' hStep₂ z' r23' with
        | ⟨z, r23, hStep₃⟩ => ⟨z, ⟨y, r12, r23⟩, hStep₃⟩

/-- Transitivity of `RelAdmitsEmbed` across three heterogeneous carrier types. -/
theorem relAdmitsEmbed_trans {C₁ : Type u} {C₂ : Type v} {C₃ : Type w}
    {S₁ : CarrierRelSystem C₁} {S₂ : CarrierRelSystem C₂} {S₃ : CarrierRelSystem C₃}
    (h₁₂ : RelAdmitsEmbed S₁ S₂) (h₂₃ : RelAdmitsEmbed S₂ S₃) :
    RelAdmitsEmbed S₁ S₃ :=
  match h₁₂, h₂₃ with
  | ⟨_, e₁₂⟩, ⟨_, e₂₃⟩ => ⟨_, isFaithfulRelEmbed_comp e₁₂ e₂₃⟩

/-- Composition of relational admission with a strict widening final step. -/
theorem relWidens_comp_right {C₁ : Type u} {C₂ : Type v} {C₃ : Type w}
    {S₁ : CarrierRelSystem C₁} {S₂ : CarrierRelSystem C₂} {S₃ : CarrierRelSystem C₃}
    (h₁₂ : RelAdmitsEmbed S₁ S₂) (h₂₃ : RelWidens S₂ S₃) :
    RelWidens S₁ S₃ :=
  match h₁₂, h₂₃ with
  | ⟨rel₁₂, e₁₂⟩, ⟨rel₂₃, e₂₃, ⟨zStar, hzStar, hUnmapped⟩⟩ =>
    ⟨relComp rel₁₂ rel₂₃, isFaithfulRelEmbed_comp e₁₂ e₂₃,
     ⟨zStar, hzStar, fun x hx ⟨y, r12, r23⟩ =>
       hUnmapped y (e₁₂.admitPres x y hx r12) r23⟩⟩

/-- Composition of an earlier strict widening step with a faithful embedding (requiring zero extra
assumptions because injectivity is built into `IsFaithfulRelEmbed`). -/
theorem relWidens_comp_left {C₁ : Type u} {C₂ : Type v} {C₃ : Type w}
    {S₁ : CarrierRelSystem C₁} {S₂ : CarrierRelSystem C₂} {S₃ : CarrierRelSystem C₃}
    (h₁₂ : RelWidens S₁ S₂) (h₂₃ : RelAdmitsEmbed S₂ S₃) :
    RelWidens S₁ S₃ :=
  match h₁₂, h₂₃ with
  | ⟨rel₁₂, e₁₂, ⟨yStar, hyStar, hUnmapped⟩⟩, ⟨rel₂₃, e₂₃⟩ =>
    match e₂₃.serial yStar hyStar with
    | ⟨zStar, hzStar, r23Star⟩ =>
      ⟨relComp rel₁₂ rel₂₃, isFaithfulRelEmbed_comp e₁₂ e₂₃,
       ⟨zStar, hzStar, fun x hx ⟨y, r12, r23⟩ =>
         have hy : S₂.admits y := e₁₂.admitPres x y hx r12
         have hEq : y = yStar := e₂₃.injective y yStar zStar hy hyStar hzStar r23 r23Star
         hUnmapped x hx (Eq.subst (motive := rel₁₂ x) hEq r12)⟩⟩

/-- Functional injective map preserving `admits` and `step` induces a faithful relational embedding. -/
theorem faithfulRelEmbed_of_inj_map {C₁ : Type u} {C₂ : Type v}
    (S₁ : CarrierRelSystem C₁) (S₂ : CarrierRelSystem C₂) (e : C₁ → C₂)
    (hAdmit : ∀ x, S₁.admits x → S₂.admits (e x))
    (hInj : ∀ x₁ x₂, S₁.admits x₁ → S₁.admits x₂ → e x₁ = e x₂ → x₁ = x₂)
    (hStep : ∀ x x', S₁.step x x' → S₂.step (e x) (e x')) :
    IsFaithfulRelEmbed S₁ S₂ (fun x y => y = e x) where
  serial x hx := ⟨e x, hAdmit x hx, rfl⟩
  admitPres x _ hx hEq := Eq.subst (motive := S₂.admits) hEq.symm (hAdmit x hx)
  injective x₁ x₂ _ hx₁ hx₂ _ h1 h2 := hInj x₁ x₂ hx₁ hx₂ (h1.symm.trans h2)
  stepPullback x x' hs _ hEq :=
    ⟨e x, rfl, Eq.subst (motive := fun z => S₂.step (e x) z) hEq.symm (hStep x x' hs)⟩

/-- Lift a `Becoming.Web F C` with level path `l` and step relation `R` on `(Nat × F)`. -/
def webStepSystem {F C : Type} (W : Web F C) (l : Nat → C → Nat)
    (R : Nat × F → Nat × F → Prop) : CarrierRelSystem (Nat × F) where
  step := R
  admits p := W.Admits (l p.1) p.1 p.2

/-- Any `Becoming.Web.IncludesAlong` along an injective reading `e` preserving steps induces a
faithful relational embedding between `webStepSystem`s. -/
theorem webIncludes_induces_faithfulRelEmbed {F C F' C' : Type}
    {W : Web F C} {W' : Web F' C'} {l : Nat → C → Nat} {l' : Nat → C' → Nat}
    {e : F → F'} {R : Nat × F → Nat × F → Prop} {R' : Nat × F' → Nat × F' → Prop}
    (hInc : W.IncludesAlong W' e l l')
    (hInj : ∀ f₁ f₂, e f₁ = e f₂ → f₁ = f₂)
    (hStep : ∀ p q, R p q → R' (p.1, e p.2) (q.1, e q.2)) :
    IsFaithfulRelEmbed (webStepSystem W l R) (webStepSystem W' l' R')
      (fun p q => q = (p.1, e p.2)) :=
  faithfulRelEmbed_of_inj_map (webStepSystem W l R) (webStepSystem W' l' R')
    (fun p => (p.1, e p.2))
    (fun p hp => hInc p.1 p.2 hp)
    (fun p₁ p₂ _ _ hEq =>
      congr (congrArg Prod.mk (congrArg Prod.fst hEq))
        (hInj p₁.2 p₂.2 (congrArg Prod.snd hEq)))
    hStep

/-! ### Preservation of `Becoming.Kernel.Modal.Closed` and `Becoming.Viability.Certificate` -/

/-- Any `R₂`-closed predicate pulls back along `rel` to a predicate closed under `relPullbackStep rel R₂`. -/
theorem closed_relPullbackStep {C₁ : Type u} {C₂ : Type v}
    {rel : C₁ → C₂ → Prop} {R₂ : C₂ → C₂ → Prop} {P₂ : C₂ → Prop}
    (hClosed : Closed R₂ P₂) :
    Closed (relPullbackStep rel R₂) (pullbackPred rel P₂) :=
  fun _ hx _ hPull y' hRel' =>
    match hPull y' hRel' with
    | ⟨y, hRel, hR2⟩ => hClosed y (hx y hRel) y' hR2

/-- **Preservation of `Becoming.Kernel.Modal.Closed` under faithful pullback widening:**
directly applies `Becoming.Kernel.Modal.widening_preserves_closed` to transfer target closure
along any transition relation refining `relPullbackStep rel R₂`. -/
theorem closed_preserved_under_pullback_widening {C₁ : Type u} {C₂ : Type v}
    {R₁ : C₁ → C₁ → Prop} {R₂ : C₂ → C₂ → Prop}
    {rel : C₁ → C₂ → Prop} {P₂ : C₂ → Prop}
    (hRefines : ∀ x x', R₁ x x' → relPullbackStep rel R₂ x x')
    (hClosed : Closed R₂ P₂) :
    Closed R₁ (pullbackPred rel P₂) :=
  widening_preserves_closed hRefines (closed_relPullbackStep hClosed)

/-- Every `IsFaithfulRelEmbed` preserves `Modal.Closed` viability backward along `rel`. -/
theorem closed_preserved_under_faithfulRelEmbed {C₁ : Type u} {C₂ : Type v}
    {S₁ : CarrierRelSystem C₁} {S₂ : CarrierRelSystem C₂} {rel : C₁ → C₂ → Prop}
    (hEmb : IsFaithfulRelEmbed S₁ S₂ rel) {P₂ : C₂ → Prop}
    (hClosed : Closed S₂.step P₂) :
    Closed S₁.step (pullbackPred rel P₂) :=
  closed_preserved_under_pullback_widening hEmb.stepPullback hClosed

/-- Unlabeled single-step `Generative.Process` induced by a `CarrierRelSystem`. -/
def stepProcess {C : Type u} (S : CarrierRelSystem C) : Generative.Process C Unit where
  step s _ t := S.step s t

/-- **Preservation of `Becoming.Viability.Certificate` under faithful relational embedding**,
together with non-vacuity on admitted states via `serial`. -/
theorem viability_certificate_pullback {C₁ : Type u} {C₂ : Type v}
    {S₁ : CarrierRelSystem C₁} {S₂ : CarrierRelSystem C₂} {rel : C₁ → C₂ → Prop}
    (hEmb : IsFaithfulRelEmbed S₁ S₂ rel) {guard₂ K₂ : C₂ → Prop}
    (hCert : Viability.Certificate (stepProcess S₂) guard₂ K₂) :
    Viability.Certificate (stepProcess S₁) (pullbackPred rel guard₂) (pullbackPred rel K₂) ∧
    (∀ x, S₁.admits x → pullbackPred rel K₂ x →
      ∃ y, S₂.admits y ∧ rel x y ∧ K₂ y ∧ guard₂ y) := by
  have hClosed₂ : Closed S₂.step K₂ := fun x hx y hStep => hCert.closed x () y hStep hx
  have hClosed₁ : Closed S₁.step (pullbackPred rel K₂) :=
    closed_preserved_under_faithfulRelEmbed hEmb hClosed₂
  refine ⟨⟨fun x hx y hRel => hCert.within y (hx y hRel),
           fun x _ y hStep hx => hClosed₁ x hx y hStep⟩,
          fun x hxAdm hxK => ?_⟩
  match hEmb.serial x hxAdm with
  | ⟨y, hyAdm, hRel⟩ =>
    exact ⟨y, hyAdm, hRel, hxK y hRel, hCert.within y (hxK y hRel)⟩

/-! ## 3. Carrier-Independent Renewal Capacity & Monotonicity -/

set_option genInjectivity false in
/-- Carrier-independent renewal-turnover profile over an arbitrary finite `Distinct` active slice
of carrier type `C`. -/
structure RelationalTurnoverProfile (C : Type) : Type where
  sys : CarrierRelSystem C
  active : List C
  activeDistinct : Distinct active
  activeAdmitted : ∀ c, c ∈ active → sys.admits c
  renewing : C → Bool
  coupled : C → C → Bool
  coupledSymm : ∀ a b, coupled a b = coupled b a
  gives : C → Nat
  takes : C → Nat
  floorNeed : Nat

namespace RelationalTurnoverProfile

variable {C : Type}

/-- Total renewal supply across the active carrier slice. -/
def totalGives (P : RelationalTurnoverProfile C) : Nat :=
  total P.active P.gives

/-- Total renewal draw across the active carrier slice. -/
def totalTakes (P : RelationalTurnoverProfile C) : Nat :=
  total P.active P.takes

/-- Subtraction-free floor safety: `totalTakes + floorNeed ≤ totalGives`. -/
def FloorSafe (P : RelationalTurnoverProfile C) : Prop :=
  P.totalTakes + P.floorNeed ≤ P.totalGives

/-- Cardinality of the active carrier slice. -/
def activeCount (P : RelationalTurnoverProfile C) : Nat :=
  P.active.length

/-- Number of active renewing carriers. -/
def renewingCount (P : RelationalTurnoverProfile C) : Nat :=
  total P.active (fun c => cond (P.renewing c) 1 0)

/-- Pair-level renewing coupling predicate. -/
def renewingPair (P : RelationalTurnoverProfile C) (a b : C) : Bool :=
  (P.renewing a && P.renewing b) && P.coupled a b

/-- Count of strictly ordered distinct active renewing coupled pairs. -/
def coupledPairCount (P : RelationalTurnoverProfile C) : Nat :=
  orderedPairCount P.renewingPair P.active

theorem renewingPair_symm (P : RelationalTurnoverProfile C) (a b : C) :
    P.renewingPair a b = P.renewingPair b a := by
  unfold renewingPair
  have hAnd : (P.renewing a && P.renewing b) = (P.renewing b && P.renewing a) := by
    cases P.renewing a <;> cases P.renewing b <;> rfl
  rw [hAnd, P.coupledSymm a b]

end RelationalTurnoverProfile

/-- Subtraction-free cross-added renewal surplus comparison across unrelated carrier types:
`takes₂ + gives₁ ≤ takes₁ + gives₂`. -/
def SurplusAtLeast {C₁ C₂ : Type}
    (P₂ : RelationalTurnoverProfile C₂) (P₁ : RelationalTurnoverProfile C₁) : Prop :=
  P₂.totalTakes + P₁.totalGives ≤ P₁.totalTakes + P₂.totalGives

/-- Strict subtraction-free cross-added renewal surplus superiority. -/
def StrictSurplusAbove {C₁ C₂ : Type}
    (P₂ : RelationalTurnoverProfile C₂) (P₁ : RelationalTurnoverProfile C₁) : Prop :=
  P₂.totalTakes + P₁.totalGives < P₁.totalTakes + P₂.totalGives

theorem surplusAtLeast_refl {C : Type} (P : RelationalTurnoverProfile C) :
    SurplusAtLeast P P :=
  Nat.le_refl _

theorem surplusAtLeast_trans {C₁ C₂ C₃ : Type}
    {P₁ : RelationalTurnoverProfile C₁} {P₂ : RelationalTurnoverProfile C₂}
    {P₃ : RelationalTurnoverProfile C₃}
    (h₂₁ : SurplusAtLeast P₂ P₁) (h₃₂ : SurplusAtLeast P₃ P₂) :
    SurplusAtLeast P₃ P₁ := by
  have hAdd :
      (P₂.totalTakes + P₁.totalGives) + (P₃.totalTakes + P₂.totalGives) ≤
      (P₁.totalTakes + P₂.totalGives) + (P₂.totalTakes + P₃.totalGives) :=
    Nat.add_le_add h₂₁ h₃₂
  have hL :
      (P₂.totalTakes + P₁.totalGives) + (P₃.totalTakes + P₂.totalGives) =
      (P₃.totalTakes + P₁.totalGives) + (P₂.totalTakes + P₂.totalGives) := by
    calc (P₂.totalTakes + P₁.totalGives) + (P₃.totalTakes + P₂.totalGives)
        = (P₂.totalTakes + P₃.totalTakes) + (P₁.totalGives + P₂.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
      _ = (P₃.totalTakes + P₂.totalTakes) + (P₁.totalGives + P₂.totalGives) :=
            congrArg (· + _) (Nat.add_comm _ _)
      _ = (P₃.totalTakes + P₁.totalGives) + (P₂.totalTakes + P₂.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
  have hR :
      (P₁.totalTakes + P₂.totalGives) + (P₂.totalTakes + P₃.totalGives) =
      (P₁.totalTakes + P₃.totalGives) + (P₂.totalTakes + P₂.totalGives) := by
    calc (P₁.totalTakes + P₂.totalGives) + (P₂.totalTakes + P₃.totalGives)
        = (P₁.totalTakes + P₂.totalTakes) + (P₂.totalGives + P₃.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
      _ = (P₁.totalTakes + P₂.totalTakes) + (P₃.totalGives + P₂.totalGives) :=
            congrArg (_ + ·) (Nat.add_comm _ _)
      _ = (P₁.totalTakes + P₃.totalGives) + (P₂.totalTakes + P₂.totalGives) :=
            Nat.add_add_add_comm _ _ _ _
  rw [hL, hR] at hAdd
  exact le_of_add_le_add_right (P₂.totalTakes + P₂.totalGives) hAdd

set_option genInjectivity false in
/-- **Faithful relational capacity embedding** from `P₁` into `P₂` across heterogeneous carrier
types `C₁` and `C₂` along correspondence `rel : C₁ → C₂ → Prop`. -/
structure FaithfulCapacityEmbedding {C₁ C₂ : Type}
    (P₁ : RelationalTurnoverProfile C₁) (P₂ : RelationalTurnoverProfile C₂)
    (rel : C₁ → C₂ → Prop) : Prop where
  embed : IsFaithfulRelEmbed P₁.sys P₂.sys rel
  activeSerial : ∀ a, a ∈ P₁.active → ∃ b, b ∈ P₂.active ∧ rel a b
  activeImage : ∀ a b, a ∈ P₁.active → rel a b → b ∈ P₂.active
  renewingPres : ∀ a b, a ∈ P₁.active → b ∈ P₂.active → rel a b →
    P₁.renewing a = true → P₂.renewing b = true
  coupledPres : ∀ a₁ a₂ b₁ b₂, a₁ ∈ P₁.active → a₂ ∈ P₁.active →
    b₁ ∈ P₂.active → b₂ ∈ P₂.active → rel a₁ b₁ → rel a₂ b₂ →
    P₁.coupled a₁ a₂ = true → P₂.coupled b₁ b₂ = true
  safeTarget : P₂.FloorSafe
  surplusAtLeast : SurplusAtLeast P₂ P₁

/-- Carrier-independent weak relational capacity widening across heterogeneous carrier types. -/
def RelationalCapacityWidens {C₁ C₂ : Type}
    (P₁ : RelationalTurnoverProfile C₁) (P₂ : RelationalTurnoverProfile C₂) : Prop :=
  ∃ rel : C₁ → C₂ → Prop, FaithfulCapacityEmbedding P₁ P₂ rel

/-- Carrier-independent strict relational capacity widening across heterogeneous carrier types. -/
def StrictRelationalCapacityWidens {C₁ C₂ : Type}
    (P₁ : RelationalTurnoverProfile C₁) (P₂ : RelationalTurnoverProfile C₂) : Prop :=
  ∃ rel : C₁ → C₂ → Prop,
    FaithfulCapacityEmbedding P₁ P₂ rel ∧
    (StrictSurplusAbove P₂ P₁ ∨
     P₁.renewingCount < P₂.renewingCount ∨
     P₁.coupledPairCount < P₂.coupledPairCount)

/-- Reflexivity of `RelationalCapacityWidens` on any floor-safe profile. -/
theorem relationalCapacityWidens_refl {C : Type} (P : RelationalTurnoverProfile C)
    (hSafe : P.FloorSafe) : RelationalCapacityWidens P P :=
  ⟨Eq,
   { embed := isFaithfulRelEmbed_refl P.sys
     activeSerial := fun a ha => ⟨a, ha, rfl⟩
     activeImage := fun _ _ ha hEq => Eq.subst (motive := (· ∈ P.active)) hEq ha
     renewingPres := fun _ _ _ _ hEq hr => Eq.subst (motive := fun z => P.renewing z = true) hEq hr
     coupledPres := fun _ _ _ _ _ _ _ _ h1 h2 hc =>
       Eq.subst (motive := fun z => P.coupled _ z = true) h2
         (Eq.subst (motive := fun z => P.coupled z _ = true) h1 hc)
     safeTarget := hSafe
     surplusAtLeast := surplusAtLeast_refl P }⟩

/-- Composition of `FaithfulCapacityEmbedding` across three unrelated carrier types. -/
theorem faithfulCapacityEmbedding_comp {C₁ C₂ C₃ : Type}
    {P₁ : RelationalTurnoverProfile C₁} {P₂ : RelationalTurnoverProfile C₂}
    {P₃ : RelationalTurnoverProfile C₃}
    {rel₁₂ : C₁ → C₂ → Prop} {rel₂₃ : C₂ → C₃ → Prop}
    (h₁₂ : FaithfulCapacityEmbedding P₁ P₂ rel₁₂)
    (h₂₃ : FaithfulCapacityEmbedding P₂ P₃ rel₂₃) :
    FaithfulCapacityEmbedding P₁ P₃ (relComp rel₁₂ rel₂₃) where
  embed := isFaithfulRelEmbed_comp h₁₂.embed h₂₃.embed
  activeSerial a ha :=
    match h₁₂.activeSerial a ha with
    | ⟨b, hb, r12⟩ =>
      match h₂₃.activeSerial b hb with
      | ⟨c, hc, r23⟩ => ⟨c, hc, ⟨b, r12, r23⟩⟩
  activeImage a c ha hComp :=
    match hComp with
    | ⟨b, r12, r23⟩ => h₂₃.activeImage b c (h₁₂.activeImage a b ha r12) r23
  renewingPres a c ha hc hComp hr :=
    match hComp with
    | ⟨b, r12, r23⟩ =>
      have hb : b ∈ P₂.active := h₁₂.activeImage a b ha r12
      h₂₃.renewingPres b c hb hc r23 (h₁₂.renewingPres a b ha hb r12 hr)
  coupledPres a₁ a₂ c₁ c₂ ha₁ ha₂ hc₁ hc₂ hComp₁ hComp₂ hCoupled :=
    match hComp₁, hComp₂ with
    | ⟨b₁, r12₁, r23₁⟩, ⟨b₂, r12₂, r23₂⟩ =>
      have hb₁ : b₁ ∈ P₂.active := h₁₂.activeImage a₁ b₁ ha₁ r12₁
      have hb₂ : b₂ ∈ P₂.active := h₁₂.activeImage a₂ b₂ ha₂ r12₂
      h₂₃.coupledPres b₁ b₂ c₁ c₂ hb₁ hb₂ hc₁ hc₂ r23₁ r23₂
        (h₁₂.coupledPres a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ r12₁ r12₂ hCoupled)
  safeTarget := h₂₃.safeTarget
  surplusAtLeast := surplusAtLeast_trans h₁₂.surplusAtLeast h₂₃.surplusAtLeast

/-- Transitivity of `RelationalCapacityWidens` across three unrelated carrier types. -/
theorem relationalCapacityWidens_trans {C₁ C₂ C₃ : Type}
    {P₁ : RelationalTurnoverProfile C₁} {P₂ : RelationalTurnoverProfile C₂}
    {P₃ : RelationalTurnoverProfile C₃}
    (h₁₂ : RelationalCapacityWidens P₁ P₂) (h₂₃ : RelationalCapacityWidens P₂ P₃) :
    RelationalCapacityWidens P₁ P₃ :=
  match h₁₂, h₂₃ with
  | ⟨_, e₁₂⟩, ⟨_, e₂₃⟩ => ⟨_, faithfulCapacityEmbedding_comp e₁₂ e₂₃⟩

/-- Irreflexivity of `StrictRelationalCapacityWidens`. -/
theorem strictRelationalCapacityWidens_irrefl {C : Type} (P : RelationalTurnoverProfile C) :
    ¬ StrictRelationalCapacityWidens P P := by
  intro ⟨_, _, hStrict⟩
  match hStrict with
  | .inl hS => exact Nat.lt_irrefl _ hS
  | .inr (.inl hR) => exact Nat.lt_irrefl _ hR
  | .inr (.inr hC) => exact Nat.lt_irrefl _ hC

set_option genInjectivity false in
/-- Named monotonicity result bundle under a faithful capacity embedding (avoids raw tuple chains). -/
structure CapacityMonotonicityResult {C₁ C₂ : Type}
    (P₁ : RelationalTurnoverProfile C₁) (P₂ : RelationalTurnoverProfile C₂) : Prop where
  safeTarget : P₂.FloorSafe
  surplusAtLeast : SurplusAtLeast P₂ P₁
  activeLe : P₁.activeCount ≤ P₂.activeCount
  renewingLe : P₁.renewingCount ≤ P₂.renewingCount
  coupledLe : P₁.coupledPairCount ≤ P₂.coupledPairCount

/-- **Monotonicity under faithful relational embeddings (`faithfulCapacityEmbedding_mono`):**
even for non-functional, one-to-many split correspondences `rel : C₁ → C₂ → Prop`, every
faithful capacity embedding preserves floor safety and is monotone in surplus, active slice
cardinality, active renewing count, and coupled renewing pair count. -/
theorem faithfulCapacityEmbedding_mono {C₁ C₂ : Type}
    {P₁ : RelationalTurnoverProfile C₁} {P₂ : RelationalTurnoverProfile C₂}
    {rel : C₁ → C₂ → Prop} (hEmb : FaithfulCapacityEmbedding P₁ P₂ rel) :
    CapacityMonotonicityResult P₁ P₂ :=
  have hInjActive :
      ∀ a₁ a₂ b, a₁ ∈ P₁.active → a₂ ∈ P₁.active → b ∈ P₂.active →
        rel a₁ b → rel a₂ b → a₁ = a₂ :=
    fun a₁ a₂ b ha₁ ha₂ hb r1 r2 =>
      hEmb.embed.injective a₁ a₂ b (P₁.activeAdmitted a₁ ha₁) (P₁.activeAdmitted a₂ ha₂)
        (P₂.activeAdmitted b hb) r1 r2
  { safeTarget := hEmb.safeTarget
    surplusAtLeast := hEmb.surplusAtLeast
    activeLe := list_length_le_of_rel P₁.activeDistinct rel hEmb.activeSerial hInjActive
    renewingLe := total_cond_one_le_of_rel P₁.renewing P₂.renewing P₁.activeDistinct rel
      hEmb.activeSerial hInjActive hEmb.renewingPres
    coupledLe := orderedPairCount_le_of_rel P₁.renewingPair P₂.renewingPair P₂.renewingPair_symm
      P₁.activeDistinct rel hEmb.activeSerial hInjActive
      (fun a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ r1 r2 hPair => by
        unfold RelationalTurnoverProfile.renewingPair at hPair ⊢
        have h12 := ListTests.and_true_iff.mp hPair
        have h1 := ListTests.and_true_iff.mp h12.1
        exact ListTests.and_true_iff.mpr
          ⟨ListTests.and_true_iff.mpr
            ⟨hEmb.renewingPres a₁ b₁ ha₁ hb₁ r1 h1.1,
             hEmb.renewingPres a₂ b₂ ha₂ hb₂ r2 h1.2⟩,
           hEmb.coupledPres a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ r1 r2 h12.2⟩) }

/-- Strict capacity widening composes on the left with weak capacity widening. -/
theorem strictRelationalCapacityWidens_trans_left {C₁ C₂ C₃ : Type}
    {P₁ : RelationalTurnoverProfile C₁} {P₂ : RelationalTurnoverProfile C₂}
    {P₃ : RelationalTurnoverProfile C₃}
    (h₁₂ : StrictRelationalCapacityWidens P₁ P₂)
    (h₂₃ : RelationalCapacityWidens P₂ P₃) :
    StrictRelationalCapacityWidens P₁ P₃ :=
  match h₁₂, h₂₃ with
  | ⟨_, e₁₂, hStrict⟩, ⟨_, e₂₃⟩ =>
    have hMono := faithfulCapacityEmbedding_mono e₂₃
    have hComp := faithfulCapacityEmbedding_comp e₁₂ e₂₃
    match hStrict with
    | .inl hS =>
      have hAdd :
          (P₂.totalTakes + P₁.totalGives) + (P₃.totalTakes + P₂.totalGives) <
          (P₁.totalTakes + P₂.totalGives) + (P₂.totalTakes + P₃.totalGives) :=
        Nat.add_lt_add_of_lt_of_le hS e₂₃.surplusAtLeast
      have hL :
          (P₂.totalTakes + P₁.totalGives) + (P₃.totalTakes + P₂.totalGives) =
          (P₃.totalTakes + P₁.totalGives) + (P₂.totalTakes + P₂.totalGives) := by
        calc (P₂.totalTakes + P₁.totalGives) + (P₃.totalTakes + P₂.totalGives)
            = (P₂.totalTakes + P₃.totalTakes) + (P₁.totalGives + P₂.totalGives) :=
                Nat.add_add_add_comm _ _ _ _
          _ = (P₃.totalTakes + P₂.totalTakes) + (P₁.totalGives + P₂.totalGives) :=
                congrArg (· + _) (Nat.add_comm _ _)
          _ = (P₃.totalTakes + P₁.totalGives) + (P₂.totalTakes + P₂.totalGives) :=
                Nat.add_add_add_comm _ _ _ _
      have hR :
          (P₁.totalTakes + P₂.totalGives) + (P₂.totalTakes + P₃.totalGives) =
          (P₁.totalTakes + P₃.totalGives) + (P₂.totalTakes + P₂.totalGives) := by
        calc (P₁.totalTakes + P₂.totalGives) + (P₂.totalTakes + P₃.totalGives)
            = (P₁.totalTakes + P₂.totalTakes) + (P₂.totalGives + P₃.totalGives) :=
                Nat.add_add_add_comm _ _ _ _
          _ = (P₁.totalTakes + P₂.totalTakes) + (P₃.totalGives + P₂.totalGives) :=
                congrArg (_ + ·) (Nat.add_comm _ _)
          _ = (P₁.totalTakes + P₃.totalGives) + (P₂.totalTakes + P₂.totalGives) :=
                Nat.add_add_add_comm _ _ _ _
      have hStrict₁₃ : StrictSurplusAbove P₃ P₁ := by
        rw [hL, hR] at hAdd
        exact Nat.lt_of_add_lt_add_right hAdd
      ⟨_, hComp, .inl hStrict₁₃⟩
    | .inr (.inl hR) =>
      ⟨_, hComp, .inr (.inl (Nat.lt_of_lt_of_le hR hMono.renewingLe))⟩
    | .inr (.inr hC) =>
      ⟨_, hComp, .inr (.inr (Nat.lt_of_lt_of_le hC hMono.coupledLe))⟩

/-- Strict capacity widening composes on the right with weak capacity widening. -/
theorem strictRelationalCapacityWidens_trans_right {C₁ C₂ C₃ : Type}
    {P₁ : RelationalTurnoverProfile C₁} {P₂ : RelationalTurnoverProfile C₂}
    {P₃ : RelationalTurnoverProfile C₃}
    (h₁₂ : RelationalCapacityWidens P₁ P₂)
    (h₂₃ : StrictRelationalCapacityWidens P₂ P₃) :
    StrictRelationalCapacityWidens P₁ P₃ :=
  match h₁₂, h₂₃ with
  | ⟨_, e₁₂⟩, ⟨_, e₂₃, hStrict⟩ =>
    have hMono := faithfulCapacityEmbedding_mono e₁₂
    have hComp := faithfulCapacityEmbedding_comp e₁₂ e₂₃
    match hStrict with
    | .inl hS =>
      have hAdd :
          (P₂.totalTakes + P₁.totalGives) + (P₃.totalTakes + P₂.totalGives) <
          (P₁.totalTakes + P₂.totalGives) + (P₂.totalTakes + P₃.totalGives) :=
        Nat.add_lt_add_of_le_of_lt e₁₂.surplusAtLeast hS
      have hL :
          (P₂.totalTakes + P₁.totalGives) + (P₃.totalTakes + P₂.totalGives) =
          (P₃.totalTakes + P₁.totalGives) + (P₂.totalTakes + P₂.totalGives) := by
        calc (P₂.totalTakes + P₁.totalGives) + (P₃.totalTakes + P₂.totalGives)
            = (P₂.totalTakes + P₃.totalTakes) + (P₁.totalGives + P₂.totalGives) :=
                Nat.add_add_add_comm _ _ _ _
          _ = (P₃.totalTakes + P₂.totalTakes) + (P₁.totalGives + P₂.totalGives) :=
                congrArg (· + _) (Nat.add_comm _ _)
          _ = (P₃.totalTakes + P₁.totalGives) + (P₂.totalTakes + P₂.totalGives) :=
                Nat.add_add_add_comm _ _ _ _
      have hR :
          (P₁.totalTakes + P₂.totalGives) + (P₂.totalTakes + P₃.totalGives) =
          (P₁.totalTakes + P₃.totalGives) + (P₂.totalTakes + P₂.totalGives) := by
        calc (P₁.totalTakes + P₂.totalGives) + (P₂.totalTakes + P₃.totalGives)
            = (P₁.totalTakes + P₂.totalTakes) + (P₂.totalGives + P₃.totalGives) :=
                Nat.add_add_add_comm _ _ _ _
          _ = (P₁.totalTakes + P₂.totalTakes) + (P₃.totalGives + P₂.totalGives) :=
                congrArg (_ + ·) (Nat.add_comm _ _)
          _ = (P₁.totalTakes + P₃.totalGives) + (P₂.totalTakes + P₂.totalGives) :=
                Nat.add_add_add_comm _ _ _ _
      have hStrict₁₃ : StrictSurplusAbove P₃ P₁ := by
        rw [hL, hR] at hAdd
        exact Nat.lt_of_add_lt_add_right hAdd
      ⟨_, hComp, .inl hStrict₁₃⟩
    | .inr (.inl hR) =>
      ⟨_, hComp, .inr (.inl (Nat.lt_of_le_of_lt hMono.renewingLe hR))⟩
    | .inr (.inr hC) =>
      ⟨_, hComp, .inr (.inr (Nat.lt_of_le_of_lt hMono.coupledLe hC))⟩

/-- Any extra active renewing carrier `bStar` outside `rel(P₁.active)` yields strict relational
capacity widening. -/
theorem strictRelationalCapacityWidens_of_unmapped_renewing {C₁ C₂ : Type}
    {P₁ : RelationalTurnoverProfile C₁} {P₂ : RelationalTurnoverProfile C₂}
    {rel : C₁ → C₂ → Prop} (hEmb : FaithfulCapacityEmbedding P₁ P₂ rel)
    {bStar : C₂} (hbMem : bStar ∈ P₂.active) (hbRen : P₂.renewing bStar = true)
    (hbFresh : ∀ a, a ∈ P₁.active → ¬ rel a bStar) :
    P₁.renewingCount < P₂.renewingCount ∧ StrictRelationalCapacityWidens P₁ P₂ :=
  have hInjActive :
      ∀ a₁ a₂ b, a₁ ∈ P₁.active → a₂ ∈ P₁.active → b ∈ P₂.active →
        rel a₁ b → rel a₂ b → a₁ = a₂ :=
    fun a₁ a₂ b ha₁ ha₂ hb r1 r2 =>
      hEmb.embed.injective a₁ a₂ b (P₁.activeAdmitted a₁ ha₁) (P₁.activeAdmitted a₂ ha₂)
        (P₂.activeAdmitted b hb) r1 r2
  have hLt : P₁.renewingCount < P₂.renewingCount :=
    total_cond_one_lt_of_rel_extra P₁.renewing P₂.renewing P₁.activeDistinct rel
      hEmb.activeSerial hInjActive hEmb.renewingPres hbMem hbRen hbFresh
  ⟨hLt, ⟨rel, hEmb, .inr (.inl hLt)⟩⟩

/-! ### Carrier-Type Relabeling Invariance (Zero `funext`) -/

set_option genInjectivity false in
/-- Pointwise carrier isomorphism between two `RelationalTurnoverProfile`s across arbitrary
distinct carrier types `C₁` and `C₂`. -/
structure ProfileIso {C₁ C₂ : Type}
    (P₁ : RelationalTurnoverProfile C₁) (P₂ : RelationalTurnoverProfile C₂) : Type where
  mapC : C₁ → C₂
  invC : C₂ → C₁
  leftInv : ∀ a, invC (mapC a) = a
  rightInv : ∀ b, mapC (invC b) = b
  active_eq : P₂.active = P₁.active.map mapC
  gives_eq : ∀ a, P₁.gives a = P₂.gives (mapC a)
  takes_eq : ∀ a, P₁.takes a = P₂.takes (mapC a)
  renewing_eq : ∀ a, P₁.renewing a = P₂.renewing (mapC a)
  coupled_eq : ∀ a₁ a₂, P₁.coupled a₁ a₂ = P₂.coupled (mapC a₁) (mapC a₂)
  floor_eq : P₁.floorNeed = P₂.floorNeed

set_option genInjectivity false in
/-- Named bundle of structural invariant equalities preserved under `ProfileIso`. -/
structure ProfileInvariantsEq {C₁ C₂ : Type}
    (P₁ : RelationalTurnoverProfile C₁) (P₂ : RelationalTurnoverProfile C₂) : Prop where
  givesEq : P₂.totalGives = P₁.totalGives
  takesEq : P₂.totalTakes = P₁.totalTakes
  activeCountEq : P₂.activeCount = P₁.activeCount
  renewingCountEq : P₂.renewingCount = P₁.renewingCount
  coupledPairCountEq : P₂.coupledPairCount = P₁.coupledPairCount
  floorSafeIff : P₂.FloorSafe ↔ P₁.FloorSafe

/-- **Carrier-independent relabeling invariance (`ProfileIso.invariants_eq`, zero `funext`).** -/
theorem ProfileIso.invariants_eq {C₁ C₂ : Type}
    {P₁ : RelationalTurnoverProfile C₁} {P₂ : RelationalTurnoverProfile C₂}
    (iso : ProfileIso P₁ P₂) : ProfileInvariantsEq P₁ P₂ := by
  have hG : P₂.totalGives = P₁.totalGives := by
    unfold RelationalTurnoverProfile.totalGives
    rw [iso.active_eq, total_map]
    exact total_congr (fun a => (iso.gives_eq a).symm) P₁.active
  have hT : P₂.totalTakes = P₁.totalTakes := by
    unfold RelationalTurnoverProfile.totalTakes
    rw [iso.active_eq, total_map]
    exact total_congr (fun a => (iso.takes_eq a).symm) P₁.active
  have hA : P₂.activeCount = P₁.activeCount := by
    unfold RelationalTurnoverProfile.activeCount
    rw [iso.active_eq, length_map]
  have hR : P₂.renewingCount = P₁.renewingCount := by
    unfold RelationalTurnoverProfile.renewingCount
    rw [iso.active_eq, total_map]
    exact total_congr (fun a => congrArg (fun b => cond b 1 0) (iso.renewing_eq a).symm) P₁.active
  have hC : P₂.coupledPairCount = P₁.coupledPairCount := by
    unfold RelationalTurnoverProfile.coupledPairCount
    rw [iso.active_eq]
    refine orderedPairCount_map iso.mapC P₁.renewingPair P₂.renewingPair ?_ P₁.active
    intro a b
    unfold RelationalTurnoverProfile.renewingPair
    rw [iso.renewing_eq a, iso.renewing_eq b, iso.coupled_eq a b]
  have hSafe : P₂.FloorSafe ↔ P₁.FloorSafe := by
    unfold RelationalTurnoverProfile.FloorSafe
    rw [hT, hG, ← iso.floor_eq]
  exact ⟨hG, hT, hA, hR, hC, hSafe⟩

/-! ## 4. Mixed-Turnover Incomparability Wall (`heterogeneous_turnover_separates_widening_from_subset_inclusion`) -/

/-- Fixed-carrier subset inclusion predicate on an ambient channel type `U`. -/
def SubsetIncludes {U : Type} (oldSub newSub : U → Prop) : Prop :=
  ∀ u, oldSub u → newSub u

/-! ### Part A1: Constructive Turnover Replaces Depleted Channel (Violates Subset Inclusion, Widens Relationally) -/

set_option genInjectivity false in
/-- Ambient channel tag demonstrating constructive turnover replacing `.depOld` with fresh
renewing channels `.renewA` and `.renewB`. -/
inductive TurnoverChan : Type where
  | depOld
  | coreKeep
  | renewA
  | renewB

theorem distinct_turnover_old : Distinct ([TurnoverChan.depOld, TurnoverChan.coreKeep]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr h => nomatch h),
   ⟨ListTests.not_mem_nil, trivial⟩⟩

theorem distinct_turnover_new :
    Distinct ([TurnoverChan.coreKeep, TurnoverChan.renewA, TurnoverChan.renewB]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr hm' => match mem_cons_cases hm' with
      | .inl h => nomatch h
      | .inr h => nomatch h),
   ⟨(fun hm => match mem_cons_cases hm with
     | .inl h => nomatch h
     | .inr h => nomatch h),
    ⟨ListTests.not_mem_nil, trivial⟩⟩⟩

/-- Symmetric coupling linking `.coreKeep`, `.renewA`, and `.renewB` pairwise. -/
def newTurnoverCoupled (a b : TurnoverChan) : Bool :=
  match a with
  | .depOld => false
  | .coreKeep => match b with | .renewA => true | .renewB => true | .depOld => false | .coreKeep => false
  | .renewA => match b with | .coreKeep => true | .renewB => true | .depOld => false | .renewA => false
  | .renewB => match b with | .coreKeep => true | .renewA => true | .depOld => false | .renewB => false

theorem newTurnoverCoupled_symm (a b : TurnoverChan) :
    newTurnoverCoupled a b = newTurnoverCoupled b a := by
  cases a <;> cases b <;> rfl

/-- Old profile with depleted non-renewing `.depOld` and active renewing `.coreKeep`:
`totalGives = 4`, `totalTakes = 3`, `floorNeed = 1` (`FloorSafe`), `renewingCount = 1`. -/
def oldTurnoverProfile : RelationalTurnoverProfile TurnoverChan where
  sys :=
    { step := fun a b =>
        (a = .depOld ∧ b = .coreKeep) ∨ (a = .coreKeep ∧ b = .coreKeep)
      admits := fun a => a = .depOld ∨ a = .coreKeep }
  active := [.depOld, .coreKeep]
  activeDistinct := distinct_turnover_old
  activeAdmitted _ hc :=
    match mem_cons_cases hc with
    | .inl h => .inl h
    | .inr hc' => match mem_cons_cases hc' with
      | .inl h => .inr h
      | .inr hm => nomatch hm
  renewing c := match c with
    | .coreKeep => true
    | .depOld => false
    | .renewA => false
    | .renewB => false
  coupled _ _ := false
  coupledSymm _ _ := rfl
  gives c := match c with | .depOld => 1 | .coreKeep => 3 | .renewA => 0 | .renewB => 0
  takes c := match c with | .depOld => 2 | .coreKeep => 1 | .renewA => 0 | .renewB => 0
  floorNeed := 1

/-- Constructive turnover profile replacing `.depOld` with fresh renewing `.renewA` and `.renewB`:
`totalGives = 7`, `totalTakes = 1`, `floorNeed = 1` (`FloorSafe`), `renewingCount = 3`,
`coupledPairCount = 3`. -/
def newTurnoverProfile : RelationalTurnoverProfile TurnoverChan where
  sys :=
    { step := fun a b =>
        (a = .coreKeep ∧ b = .coreKeep) ∨
        (a = .renewA ∧ b = .coreKeep) ∨
        (a = .renewA ∧ b = .renewB) ∨
        (a = .renewB ∧ b = .coreKeep)
      admits := fun a => a = .coreKeep ∨ a = .renewA ∨ a = .renewB }
  active := [.coreKeep, .renewA, .renewB]
  activeDistinct := distinct_turnover_new
  activeAdmitted _ hc :=
    match mem_cons_cases hc with
    | .inl h => .inl h
    | .inr hc' => match mem_cons_cases hc' with
      | .inl h => .inr (.inl h)
      | .inr hc'' => match mem_cons_cases hc'' with
        | .inl h => .inr (.inr h)
        | .inr hm => nomatch hm
  renewing c := match c with
    | .depOld => false
    | .coreKeep => true
    | .renewA => true
    | .renewB => true
  coupled := newTurnoverCoupled
  coupledSymm := newTurnoverCoupled_symm
  gives c := match c with | .depOld => 0 | .coreKeep => 3 | .renewA => 2 | .renewB => 2
  takes c := match c with | .depOld => 0 | .coreKeep => 1 | .renewA => 0 | .renewB => 0
  floorNeed := 1

/-- Witness correspondence mapping `.coreKeep ↦ .coreKeep` and replacing depleted `.depOld ↦ .renewA`,
leaving `.renewB` as an unmapped newborn renewing channel. -/
def turnoverWitnessRel (a b : TurnoverChan) : Prop :=
  (a = .depOld ∧ b = .renewA) ∨ (a = .coreKeep ∧ b = .coreKeep)

theorem turnover_not_subset_included :
    ¬ SubsetIncludes oldTurnoverProfile.sys.admits newTurnoverProfile.sys.admits := by
  intro hSub
  have hNew := hSub .depOld (.inl rfl)
  match hNew with
  | .inl h => exact nomatch h
  | .inr (.inl h) => exact nomatch h
  | .inr (.inr h) => exact nomatch h

theorem turnover_faithful_capacity_embedding :
    FaithfulCapacityEmbedding oldTurnoverProfile newTurnoverProfile turnoverWitnessRel where
  embed :=
    { serial := fun x hx => match hx with
        | .inl h => ⟨.renewA, .inr (.inl rfl), .inl ⟨h, rfl⟩⟩
        | .inr h => ⟨.coreKeep, .inl rfl, .inr ⟨h, rfl⟩⟩
      admitPres := fun _ _ _ hRel => match hRel with
        | .inl ⟨_, hB⟩ => Eq.subst (motive := newTurnoverProfile.sys.admits) hB.symm (.inr (.inl rfl))
        | .inr ⟨_, hB⟩ => Eq.subst (motive := newTurnoverProfile.sys.admits) hB.symm (.inl rfl)
      injective := fun x₁ x₂ _ _ _ _ h1 h2 =>
        match h1, h2 with
        | .inl ⟨hx1, _⟩, .inl ⟨hx2, _⟩ => hx1.trans hx2.symm
        | .inr ⟨hx1, _⟩, .inr ⟨hx2, _⟩ => hx1.trans hx2.symm
        | .inl ⟨_, hb1⟩, .inr ⟨_, hb2⟩ => nomatch (hb1.symm.trans hb2)
        | .inr ⟨_, hb1⟩, .inl ⟨_, hb2⟩ => nomatch (hb1.symm.trans hb2)
      stepPullback := fun x x' hStep y' hRel' =>
        match hStep, hRel' with
        | .inl ⟨hx, hx'⟩, .inl ⟨hx'', _⟩ => nomatch (hx'.symm.trans hx'')
        | .inl ⟨hx, _⟩, .inr ⟨_, hy'⟩ =>
          ⟨.renewA, .inl ⟨hx, rfl⟩,
           .inr (.inl ⟨rfl, hy'⟩)⟩
        | .inr ⟨hx, hx'⟩, .inl ⟨hx'', _⟩ => nomatch (hx'.symm.trans hx'')
        | .inr ⟨hx, _⟩, .inr ⟨_, hy'⟩ =>
          ⟨.coreKeep, .inr ⟨hx, rfl⟩,
           .inl ⟨rfl, hy'⟩⟩ }
  activeSerial a ha :=
    match mem_cons_cases ha with
    | .inl h => ⟨.renewA, List.Mem.tail _ (List.Mem.head _), .inl ⟨h, rfl⟩⟩
    | .inr ha' => match mem_cons_cases ha' with
      | .inl h => ⟨.coreKeep, List.Mem.head _, .inr ⟨h, rfl⟩⟩
      | .inr hm => nomatch hm
  activeImage _ b _ hRel := match hRel with
    | .inl ⟨_, hb⟩ => Eq.subst (motive := (· ∈ newTurnoverProfile.active)) hb.symm
        (List.Mem.tail _ (List.Mem.head _))
    | .inr ⟨_, hb⟩ => Eq.subst (motive := (· ∈ newTurnoverProfile.active)) hb.symm
        (List.Mem.head _)
  renewingPres a b _ _ hRel hr := match hRel with
    | .inl ⟨ha, _⟩ => by
      have hFalse : false = true := Eq.subst (motive := fun z => oldTurnoverProfile.renewing z = true) ha hr
      exact Bool.noConfusion hFalse
    | .inr ⟨_, hb⟩ => Eq.subst (motive := fun z => newTurnoverProfile.renewing z = true) hb.symm rfl
  coupledPres a₁ a₂ _ _ _ _ _ _ _ _ hc := by
    have hFalse : false = true := hc
    exact Bool.noConfusion hFalse
  safeTarget := by show 1 + 1 ≤ 7; decide
  surplusAtLeast := by show 1 + 4 ≤ 3 + 7; decide

theorem turnover_strict_capacity_widens :
    StrictRelationalCapacityWidens oldTurnoverProfile newTurnoverProfile :=
  (strictRelationalCapacityWidens_of_unmapped_renewing turnover_faithful_capacity_embedding
    (bStar := .renewB) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl
    (fun _ _ hRel => match hRel with
      | .inl ⟨_, hb⟩ => nomatch hb
      | .inr ⟨_, hb⟩ => nomatch hb)).2

theorem newTurnoverProfile_admit_closed :
    Closed newTurnoverProfile.sys.step newTurnoverProfile.sys.admits := by
  intro x _ y hStep
  match hStep with
  | .inl ⟨_, hy⟩ => exact .inl hy
  | .inr (.inl ⟨_, hy⟩) => exact .inl hy
  | .inr (.inr (.inl ⟨_, hy⟩)) => exact .inr (.inr hy)
  | .inr (.inr (.inr ⟨_, hy⟩)) => exact .inl hy

/-! ### Part A2: Completely Disjoint Carrier Types `OldChannel` vs `NewChannel` -/

set_option genInjectivity false in
/-- Old heterogeneous carrier type (disjoint from `NewChannel`, no shared supertype). -/
inductive OldChannel : Type where
  | depleted
  | steady

set_option genInjectivity false in
/-- New heterogeneous carrier type after turnover. -/
inductive NewChannel : Type where
  | anchor
  | sproutA
  | sproutB

theorem distinct_oldChannel : Distinct ([OldChannel.depleted, OldChannel.steady]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr h => nomatch h),
   ⟨ListTests.not_mem_nil, trivial⟩⟩

theorem distinct_newChannel : Distinct ([NewChannel.anchor, NewChannel.sproutA, NewChannel.sproutB]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr hm' => match mem_cons_cases hm' with
      | .inl h => nomatch h
      | .inr h => nomatch h),
   ⟨(fun hm => match mem_cons_cases hm with
     | .inl h => nomatch h
     | .inr h => nomatch h),
    ⟨ListTests.not_mem_nil, trivial⟩⟩⟩

def newChannelCoupled (a b : NewChannel) : Bool :=
  match a with
  | .anchor => match b with | .anchor => false | .sproutA => true | .sproutB => true
  | .sproutA => match b with | .anchor => true | .sproutA => false | .sproutB => true
  | .sproutB => match b with | .anchor => true | .sproutA => true | .sproutB => false

theorem newChannelCoupled_symm (a b : NewChannel) :
    newChannelCoupled a b = newChannelCoupled b a := by
  cases a <;> cases b <;> rfl

def oldHeteroProfile : RelationalTurnoverProfile OldChannel where
  sys :=
    { step := fun a b => (a = .depleted ∧ b = .steady) ∨ (a = .steady ∧ b = .steady)
      admits := fun _ => True }
  active := [.depleted, .steady]
  activeDistinct := distinct_oldChannel
  activeAdmitted _ _ := trivial
  renewing c := match c with | .depleted => false | .steady => true
  coupled _ _ := false
  coupledSymm _ _ := rfl
  gives c := match c with | .depleted => 1 | .steady => 3
  takes c := match c with | .depleted => 2 | .steady => 1
  floorNeed := 1

def newHeteroProfile : RelationalTurnoverProfile NewChannel where
  sys :=
    { step := fun a b =>
        (a = .anchor ∧ b = .anchor) ∨
        (a = .sproutA ∧ b = .anchor) ∨
        (a = .sproutA ∧ b = .sproutB) ∨
        (a = .sproutB ∧ b = .anchor)
      admits := fun _ => True }
  active := [.anchor, .sproutA, .sproutB]
  activeDistinct := distinct_newChannel
  activeAdmitted _ _ := trivial
  renewing _ := true
  coupled := newChannelCoupled
  coupledSymm := newChannelCoupled_symm
  gives c := match c with | .anchor => 3 | .sproutA => 2 | .sproutB => 2
  takes c := match c with | .anchor => 1 | .sproutA => 0 | .sproutB => 0
  floorNeed := 1

def heteroTurnoverRel (a : OldChannel) (b : NewChannel) : Prop :=
  (a = .depleted ∧ b = .sproutA) ∨ (a = .steady ∧ b = .anchor)

theorem hetero_strict_capacity_widens :
    StrictRelationalCapacityWidens oldHeteroProfile newHeteroProfile := by
  have hEmb : FaithfulCapacityEmbedding oldHeteroProfile newHeteroProfile heteroTurnoverRel :=
    { embed :=
        { serial := fun x _ => match x with
            | .depleted => ⟨.sproutA, trivial, .inl ⟨rfl, rfl⟩⟩
            | .steady => ⟨.anchor, trivial, .inr ⟨rfl, rfl⟩⟩
          admitPres := fun _ _ _ _ => trivial
          injective := fun x₁ x₂ _ _ _ _ h1 h2 =>
            match h1, h2 with
            | .inl ⟨hx1, _⟩, .inl ⟨hx2, _⟩ => hx1.trans hx2.symm
            | .inr ⟨hx1, _⟩, .inr ⟨hx2, _⟩ => hx1.trans hx2.symm
            | .inl ⟨_, hb1⟩, .inr ⟨_, hb2⟩ => nomatch (hb1.symm.trans hb2)
            | .inr ⟨_, hb1⟩, .inl ⟨_, hb2⟩ => nomatch (hb1.symm.trans hb2)
          stepPullback := fun x x' hStep y' hRel' =>
            match hStep, hRel' with
            | .inl ⟨hx, hx'⟩, .inl ⟨hx'', _⟩ => nomatch (hx'.symm.trans hx'')
            | .inl ⟨hx, _⟩, .inr ⟨_, hy'⟩ =>
              ⟨.sproutA, .inl ⟨hx, rfl⟩, .inr (.inl ⟨rfl, hy'⟩)⟩
            | .inr ⟨hx, hx'⟩, .inl ⟨hx'', _⟩ => nomatch (hx'.symm.trans hx'')
            | .inr ⟨hx, _⟩, .inr ⟨_, hy'⟩ =>
              ⟨.anchor, .inr ⟨hx, rfl⟩, .inl ⟨rfl, hy'⟩⟩ }
      activeSerial a _ := match a with
        | .depleted => ⟨.sproutA, List.Mem.tail _ (List.Mem.head _), .inl ⟨rfl, rfl⟩⟩
        | .steady => ⟨.anchor, List.Mem.head _, .inr ⟨rfl, rfl⟩⟩
      activeImage _ b _ _ := match b with
        | .anchor => List.Mem.head _
        | .sproutA => List.Mem.tail _ (List.Mem.head _)
        | .sproutB => List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
      renewingPres _ _ _ _ _ _ := rfl
      coupledPres _ _ _ _ _ _ _ _ _ _ hc := Bool.noConfusion hc
      safeTarget := by show 1 + 1 ≤ 7; decide
      surplusAtLeast := by show 1 + 4 ≤ 3 + 7; decide }
  exact (strictRelationalCapacityWidens_of_unmapped_renewing hEmb
    (bStar := .sproutB) (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))) rfl
    (fun _ _ hRel => match hRel with
      | .inl ⟨_, hb⟩ => nomatch hb
      | .inr ⟨_, hb⟩ => nomatch hb)).2

/-! ### Part B: Equal-Cardinality Mixed-Turnover Trajectories Mutually Incomparable -/

set_option genInjectivity false in
/-- Mixed-turnover trajectory A: `a0 ↔ a1` (`2`-cycle turnover) alongside persistent `a2 → a2`. -/
inductive MixedTrajAChan : Type where
  | a0
  | a1
  | a2

set_option genInjectivity false in
/-- Mixed-turnover trajectory B: `b0 → b1 → b2 → b0` (`3`-cycle turnover, zero self-loops). -/
inductive MixedTrajBChan : Type where
  | b0
  | b1
  | b2

theorem distinct_mixedTrajA : Distinct ([MixedTrajAChan.a0, MixedTrajAChan.a1, MixedTrajAChan.a2]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr hm' => match mem_cons_cases hm' with
      | .inl h => nomatch h
      | .inr h => nomatch h),
   ⟨(fun hm => match mem_cons_cases hm with
     | .inl h => nomatch h
     | .inr h => nomatch h),
    ⟨ListTests.not_mem_nil, trivial⟩⟩⟩

theorem distinct_mixedTrajB : Distinct ([MixedTrajBChan.b0, MixedTrajBChan.b1, MixedTrajBChan.b2]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr hm' => match mem_cons_cases hm' with
      | .inl h => nomatch h
      | .inr h => nomatch h),
   ⟨(fun hm => match mem_cons_cases hm with
     | .inl h => nomatch h
     | .inr h => nomatch h),
    ⟨ListTests.not_mem_nil, trivial⟩⟩⟩

theorem distinct_mixedTrajA_01 : Distinct ([MixedTrajAChan.a0, MixedTrajAChan.a1]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr h => nomatch h),
   ⟨ListTests.not_mem_nil, trivial⟩⟩

def mixedTrajAStep (x y : MixedTrajAChan) : Prop :=
  (x = .a0 ∧ y = .a1) ∨ (x = .a1 ∧ y = .a0) ∨ (x = .a2 ∧ y = .a2)

def mixedTrajBStep (x y : MixedTrajBChan) : Prop :=
  (x = .b0 ∧ y = .b1) ∨ (x = .b1 ∧ y = .b2) ∨ (x = .b2 ∧ y = .b0)

def mixedTrajA : RelationalTurnoverProfile MixedTrajAChan where
  sys := { step := mixedTrajAStep, admits := fun _ => True }
  active := [.a0, .a1, .a2]
  activeDistinct := distinct_mixedTrajA
  activeAdmitted _ _ := trivial
  renewing _ := true
  coupled _ _ := false
  coupledSymm _ _ := rfl
  gives _ := 2
  takes _ := 1
  floorNeed := 1

def mixedTrajB : RelationalTurnoverProfile MixedTrajBChan where
  sys := { step := mixedTrajBStep, admits := fun _ => True }
  active := [.b0, .b1, .b2]
  activeDistinct := distinct_mixedTrajB
  activeAdmitted _ _ := trivial
  renewing _ := true
  coupled _ _ := false
  coupledSymm _ _ := rfl
  gives _ := 2
  takes _ := 1
  floorNeed := 1

theorem mixedTrajB_no_self_loop : ∀ y : MixedTrajBChan, ¬ mixedTrajBStep y y := by
  intro y hStep
  cases y with
  | b0 => match hStep with
    | .inl ⟨_, h⟩ => exact nomatch h
    | .inr (.inl ⟨h, _⟩) => exact nomatch h
    | .inr (.inr ⟨h, _⟩) => exact nomatch h
  | b1 => match hStep with
    | .inl ⟨h, _⟩ => exact nomatch h
    | .inr (.inl ⟨_, h⟩) => exact nomatch h
    | .inr (.inr ⟨h, _⟩) => exact nomatch h
  | b2 => match hStep with
    | .inl ⟨h, _⟩ => exact nomatch h
    | .inr (.inl ⟨h, _⟩) => exact nomatch h
    | .inr (.inr ⟨_, h⟩) => exact nomatch h

/-- Any two distinct elements of `MixedTrajBChan` leave at most a 1-element list for `[.a0, .a1]`. -/
theorem mixedTrajB_rest_singleton (y y' : MixedTrajBChan) (hNe : y ≠ y') :
    ∃ z : MixedTrajBChan, ∀ w : MixedTrajBChan, w ≠ y → w ≠ y' → w = z := by
  cases y <;> cases y'
  · exact absurd rfl hNe
  · exact ⟨.b2, fun w h0 h1 => by cases w <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact rfl⟩
  · exact ⟨.b1, fun w h0 h2 => by cases w <;> first | exact absurd rfl h0 | exact absurd rfl h2 | exact rfl⟩
  · exact ⟨.b2, fun w h1 h0 => by cases w <;> first | exact absurd rfl h1 | exact absurd rfl h0 | exact rfl⟩
  · exact absurd rfl hNe
  · exact ⟨.b0, fun w h1 h2 => by cases w <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact rfl⟩
  · exact ⟨.b1, fun w h2 h0 => by cases w <;> first | exact absurd rfl h2 | exact absurd rfl h0 | exact rfl⟩
  · exact ⟨.b0, fun w h2 h1 => by cases w <;> first | exact absurd rfl h2 | exact absurd rfl h1 | exact rfl⟩
  · exact absurd rfl hNe

theorem mixedTraj_not_embed_AB : ¬ RelAdmitsEmbed mixedTrajA.sys mixedTrajB.sys := by
  intro ⟨rel, hEmb⟩
  match hEmb.serial .a2 trivial with
  | ⟨y', _, hRel'⟩ =>
    match hEmb.stepPullback .a2 .a2 (.inr (.inr ⟨rfl, rfl⟩)) y' hRel' with
    | ⟨y, hRel, hStep⟩ =>
      have hNe : y ≠ y' := fun hEq =>
        mixedTrajB_no_self_loop y' (Eq.subst (motive := fun z => mixedTrajBStep z y') hEq hStep)
      match mixedTrajB_rest_singleton y y' hNe with
      | ⟨z, hzOnly⟩ =>
        have hLe : ([MixedTrajAChan.a0, MixedTrajAChan.a1]).length ≤ ([z]).length :=
          length_le_of_matched (S := fun a w => w = z ∧ rel a w) distinct_mixedTrajA_01
            (fun a ha =>
              match hEmb.serial a trivial with
              | ⟨w, _, hRelW⟩ =>
                have hNeY : w ≠ y := fun hEq =>
                  have haEq : a = .a2 :=
                    hEmb.injective a .a2 y trivial trivial trivial
                      (Eq.subst (motive := rel a) hEq hRelW) hRel
                  match mem_cons_cases ha with
                  | .inl h0 => nomatch (h0.symm.trans haEq)
                  | .inr ha' => match mem_cons_cases ha' with
                    | .inl h1 => nomatch (h1.symm.trans haEq)
                    | .inr hm => nomatch hm
                have hNeY' : w ≠ y' := fun hEq =>
                  have haEq : a = .a2 :=
                    hEmb.injective a .a2 y' trivial trivial trivial
                      (Eq.subst (motive := rel a) hEq hRelW) hRel'
                  match mem_cons_cases ha with
                  | .inl h0 => nomatch (h0.symm.trans haEq)
                  | .inr ha' => match mem_cons_cases ha' with
                    | .inl h1 => nomatch (h1.symm.trans haEq)
                    | .inr hm => nomatch hm
                have hWz : w = z := hzOnly w hNeY hNeY'
                ⟨z, List.Mem.head _, ⟨rfl, Eq.subst (motive := rel a) hWz hRelW⟩⟩)
            (fun a₁ a₂ w ha₁ ha₂ ⟨_, r1⟩ ⟨_, r2⟩ =>
              hEmb.injective a₁ a₂ w trivial trivial trivial r1 r2)
        exact Nat.not_le_of_gt (by decide : 1 < 2) hLe

theorem mixedTraj_not_embed_BA : ¬ RelAdmitsEmbed mixedTrajB.sys mixedTrajA.sys := by
  intro ⟨rel, hEmb⟩
  have hNoA2 : ∀ b : MixedTrajBChan, ¬ rel b .a2 := fun b hRelB => by
    cases b with
    | b0 =>
      match hEmb.stepPullback .b2 .b0 (.inr (.inr ⟨rfl, rfl⟩)) .a2 hRelB with
      | ⟨x, hRelPrev, hStep⟩ =>
        have hx : x = .a2 := match hStep with
          | .inl ⟨_, h⟩ => nomatch h
          | .inr (.inl ⟨_, h⟩) => nomatch h
          | .inr (.inr ⟨hxEq, _⟩) => hxEq
        have hEq : MixedTrajBChan.b2 = .b0 :=
          hEmb.injective .b2 .b0 .a2 trivial trivial trivial
            (Eq.subst (motive := rel .b2) hx hRelPrev) hRelB
        exact nomatch hEq
    | b1 =>
      match hEmb.stepPullback .b0 .b1 (.inl ⟨rfl, rfl⟩) .a2 hRelB with
      | ⟨x, hRelPrev, hStep⟩ =>
        have hx : x = .a2 := match hStep with
          | .inl ⟨_, h⟩ => nomatch h
          | .inr (.inl ⟨_, h⟩) => nomatch h
          | .inr (.inr ⟨hxEq, _⟩) => hxEq
        have hEq : MixedTrajBChan.b0 = .b1 :=
          hEmb.injective .b0 .b1 .a2 trivial trivial trivial
            (Eq.subst (motive := rel .b0) hx hRelPrev) hRelB
        exact nomatch hEq
    | b2 =>
      match hEmb.stepPullback .b1 .b2 (.inr (.inl ⟨rfl, rfl⟩)) .a2 hRelB with
      | ⟨x, hRelPrev, hStep⟩ =>
        have hx : x = .a2 := match hStep with
          | .inl ⟨_, h⟩ => nomatch h
          | .inr (.inl ⟨_, h⟩) => nomatch h
          | .inr (.inr ⟨hxEq, _⟩) => hxEq
        have hEq : MixedTrajBChan.b1 = .b2 :=
          hEmb.injective .b1 .b2 .a2 trivial trivial trivial
            (Eq.subst (motive := rel .b1) hx hRelPrev) hRelB
        exact nomatch hEq
  have hLe : ([MixedTrajBChan.b0, MixedTrajBChan.b1, MixedTrajBChan.b2]).length ≤
      ([MixedTrajAChan.a0, MixedTrajAChan.a1]).length :=
    length_le_of_matched (S := fun b a => (a = .a0 ∨ a = .a1) ∧ rel b a) distinct_mixedTrajB
      (fun b _ =>
        match hEmb.serial b trivial with
        | ⟨a, _, hRelA⟩ =>
          match a with
          | .a0 => ⟨.a0, List.Mem.head _, ⟨.inl rfl, hRelA⟩⟩
          | .a1 => ⟨.a1, List.Mem.tail _ (List.Mem.head _), ⟨.inr rfl, hRelA⟩⟩
          | .a2 => absurd hRelA (hNoA2 b))
      (fun b₁ b₂ a _ _ ⟨_, r1⟩ ⟨_, r2⟩ =>
        hEmb.injective b₁ b₂ a trivial trivial trivial r1 r2)
  exact Nat.not_le_of_gt (by decide : 2 < 3) hLe

theorem mixedTraj_not_widens_AB : ¬ RelationalCapacityWidens mixedTrajA mixedTrajB :=
  fun ⟨rel, hCap⟩ => mixedTraj_not_embed_AB ⟨rel, hCap.embed⟩

theorem mixedTraj_not_widens_BA : ¬ RelationalCapacityWidens mixedTrajB mixedTrajA :=
  fun ⟨rel, hCap⟩ => mixedTraj_not_embed_BA ⟨rel, hCap.embed⟩

set_option genInjectivity false in
/-- **Named Witness Structure (`MixedTurnoverSeparationWitness`):**
packages both directions of the sharp mixed-turnover incomparability wall without raw tuple
conjunctions. -/
structure MixedTurnoverSeparationWitness : Prop where
  turnoverNotSubset : ¬ SubsetIncludes oldTurnoverProfile.sys.admits newTurnoverProfile.sys.admits
  turnoverCapacityWidens : StrictRelationalCapacityWidens oldTurnoverProfile newTurnoverProfile
  turnoverPullbackClosed :
    Closed oldTurnoverProfile.sys.step (pullbackPred turnoverWitnessRel newTurnoverProfile.sys.admits)
  turnoverHeteroWidens : StrictRelationalCapacityWidens oldHeteroProfile newHeteroProfile
  incompEqualActive : mixedTrajA.activeCount = mixedTrajB.activeCount
  incompEqualRenewing : mixedTrajA.renewingCount = mixedTrajB.renewingCount
  incompEqualGives : mixedTrajA.totalGives = mixedTrajB.totalGives
  incompEqualTakes : mixedTrajA.totalTakes = mixedTrajB.totalTakes
  incompFloorSafeA : mixedTrajA.FloorSafe
  incompFloorSafeB : mixedTrajB.FloorSafe
  incompNotEmbedAB : ¬ RelAdmitsEmbed mixedTrajA.sys mixedTrajB.sys
  incompNotEmbedBA : ¬ RelAdmitsEmbed mixedTrajB.sys mixedTrajA.sys
  incompNotWidensAB : ¬ RelationalCapacityWidens mixedTrajA mixedTrajB
  incompNotWidensBA : ¬ RelationalCapacityWidens mixedTrajB mixedTrajA

/-- **Sharp Mixed-Turnover Incomparability Wall
(`heterogeneous_turnover_separates_widening_from_subset_inclusion`, `0` axioms):**
1. Constructive heterogeneous turnover replacing depleted `.depOld` with fresh unmapped renewing
   channels achieves strict relational capacity widening and `Modal.Closed` pullback preservation
   while violating fixed-carrier subset inclusion (`¬ SubsetIncludes oldSub newSub`), and lifts
   across completely disjoint carrier types (`OldChannel` vs `NewChannel`).
2. Conversely, two mixed-turnover trajectories (`mixedTrajA` with `2`-cycle + persistent channel,
   `mixedTrajB` with `3`-cycle) are mutually incomparable under pure relational admission and
   relational capacity widening despite equal aggregate cardinality (`3 = 3`), equal renewing count
   (`3 = 3`), equal aggregate supply/draw, and `FloorSafe`. -/
theorem heterogeneous_turnover_separates_widening_from_subset_inclusion :
    MixedTurnoverSeparationWitness where
  turnoverNotSubset := turnover_not_subset_included
  turnoverCapacityWidens := turnover_strict_capacity_widens
  turnoverPullbackClosed :=
    closed_preserved_under_faithfulRelEmbed turnover_faithful_capacity_embedding.embed
      newTurnoverProfile_admit_closed
  turnoverHeteroWidens := hetero_strict_capacity_widens
  incompEqualActive := rfl
  incompEqualRenewing := rfl
  incompEqualGives := rfl
  incompEqualTakes := rfl
  incompFloorSafeA := by show 3 + 1 ≤ 6; decide
  incompFloorSafeB := by show 3 + 1 ≤ 6; decide
  incompNotEmbedAB := mixedTraj_not_embed_AB
  incompNotEmbedBA := mixedTraj_not_embed_BA
  incompNotWidensAB := mixedTraj_not_widens_AB
  incompNotWidensBA := mixedTraj_not_widens_BA

end OpenCarrierIdentity
