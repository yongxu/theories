import Becoming.CoreHelpers
import OpenCarrierEmergence.CarrierDynamics

/-!
# Pillar C — Subtraction-Free Renewal Safety, Relational Richness, and Honest Incompleteness (`OpenCarrierEmergence.RenewalRichness`)

Pure `0`-axiom, `Init`-only structural comparison layer depending only on `Becoming.CoreHelpers`
and `OpenCarrierEmergence.CarrierDynamics` (`0` axioms, `0` `propext`, `0` `Classical.choice`,
`0` `Quot.sound`, `0` `sorry`, `0` warnings).

## What this module establishes
1. **Three Subtraction-Free `Nat` Structural Invariants:**
   - `renewalGives R t`, `renewalTakes R t`, `floorNeed R t`, with pre-subtraction safety
     `OpenFloorSafe R t := R.renewalTakes t + R.floorNeed t ≤ R.renewalGives t` and cross-added
     surplus comparison `SurplusAtLeast R₂ R₁ t := R₂.renewalTakes t + R₁.renewalGives t ≤ R₁.renewalTakes t + R₂.renewalGives t`
     (NEVER using truncated `Nat` subtraction `a - b`).
   - `relRichness R t`: count of active renewing ordered index pairs `i < j` over the `Distinct`
     active list coupled across distinct formations (zero `DecidableEq` deduplication needed).
   - `activeRenewingCount R t`: count of active renewing formations at step `t`.
2. **Horizon-Bounded Product Dominance (`StructuralRenewalDominates`, `StrictStructuralRenewalDominates`):**
   - Explicitly parameterized by finite horizon `H` in accordance with Rule 2 empirical humility
     (finite prefix comparison never certifies eternal dominance past `H`).
   - Proves reflexivity on floor-safe webs, transitivity across arbitrary carrier families, and
     irreflexivity of strict dominance.
3. **Pillar C Flagship (`structuralRenewal_coherence_invariance_and_mixed_separation`):**
   - (1) Pointwise web-isomorphism relabeling invariance without `funext`.
   - (2) Quantitative monotonicity (and strict gain under an extra renewing formation) under
     injective renewing embeddings across distinct carrier families (order-independent!).
   - (3) Strict separation on constructive turnover paired with genuine rejection of
     reserve-draining churn (`takes + floor > gives` fails `OpenFloorSafe` without `Nat`
     subtraction masking).
   - (4) Honest product-order incompleteness on concrete floor-safe mixed profiles
     `(surplus = 2, richness = 1)` vs `(surplus = 1, richness = 2)`, reversed by positive linear
     weightings `(2, 1)` vs `(1, 2)`.
-/

namespace OpenCarrierEmergence

open Becoming

/-! ## 1. Pure `0`-Axiom `filter`, `orderedPairs`, and Injection-Counting Helpers -/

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

/-- Order-independent monotonicity of active-item counts under any injection `e`. -/
theorem activeCount_le_of_inj {α β : Type} (p₁ : α → Bool) (p₂ : β → Bool)
    {xs : List α} {ys : List β} (hDistX : Distinct xs)
    (e : α → β)
    (hMap : ∀ a, a ∈ xs → e a ∈ ys)
    (hInj : ∀ a₁ a₂, a₁ ∈ xs → a₂ ∈ xs → e a₁ = e a₂ → a₁ = a₂)
    (hPres : ∀ a, a ∈ xs → p₁ a = true → p₂ (e a) = true) :
    total xs (fun a => cond (p₁ a) 1 0) ≤ total ys (fun b => cond (p₂ b) 1 0) := by
  rw [total_cond_one_eq_filter_length p₁ xs, total_cond_one_eq_filter_length p₂ ys]
  refine length_le_of_matched (S := fun a b => b = e a) (distinct_filter p₁ hDistX) ?_ ?_
  · intro a ha
    have hF := ListTests.mem_filter_iff.mp ha
    exact ⟨e a, ListTests.mem_filter_iff.mpr ⟨hMap a hF.1, hPres a hF.1 hF.2⟩, rfl⟩
  · intro a₁ a₂ _ ha₁ ha₂ h1 h2
    exact hInj a₁ a₂ (ListTests.mem_filter_iff.mp ha₁).1 (ListTests.mem_filter_iff.mp ha₂).1
      (h1.symm.trans h2)

/-- Strict monotonicity of active-item counts when an extra target element lies outside `e(xs)`. -/
theorem activeCount_lt_of_inj_extra {α β : Type} (p₁ : α → Bool) (p₂ : β → Bool)
    {xs : List α} {ys : List β} (hDistX : Distinct xs)
    (e : α → β)
    (hMap : ∀ a, a ∈ xs → e a ∈ ys)
    (hInj : ∀ a₁ a₂, a₁ ∈ xs → a₂ ∈ xs → e a₁ = e a₂ → a₁ = a₂)
    (hPres : ∀ a, a ∈ xs → p₁ a = true → p₂ (e a) = true)
    {bStar : β} (hbMem : bStar ∈ ys) (hbP : p₂ bStar = true)
    (hbFresh : ∀ a, a ∈ xs → e a ≠ bStar) :
    total xs (fun a => cond (p₁ a) 1 0) < total ys (fun b => cond (p₂ b) 1 0) := by
  rw [total_cond_one_eq_filter_length p₁ xs, total_cond_one_eq_filter_length p₂ ys]
  have hbFilt : bStar ∈ ys.filter p₂ := ListTests.mem_filter_iff.mpr ⟨hbMem, hbP⟩
  match List.append_of_mem hbFilt with
  | ⟨p, q, hSplit⟩ =>
    have hLe : (xs.filter p₁).length ≤ (p ++ q).length :=
      length_le_of_matched (S := fun a b => b = e a) (distinct_filter p₁ hDistX)
        (fun a ha =>
          have hF := ListTests.mem_filter_iff.mp ha
          have hm : e a ∈ p ++ bStar :: q :=
            Eq.subst (motive := fun l => e a ∈ l) hSplit
              (ListTests.mem_filter_iff.mpr ⟨hMap a hF.1, hPres a hF.1 hF.2⟩)
          ⟨e a, mem_remove (hbFresh a hF.1) hm, rfl⟩)
        (fun a₁ a₂ _ ha₁ ha₂ h1 h2 =>
          hInj a₁ a₂ (ListTests.mem_filter_iff.mp ha₁).1 (ListTests.mem_filter_iff.mp ha₂).1
            (h1.symm.trans h2))
    have hLen : (ys.filter p₂).length = (p ++ q).length + 1 :=
      (congrArg List.length hSplit).trans
        ((ListTests.length_append p (bStar :: q)).trans
          ((Nat.add_succ _ _).trans (congrArg Nat.succ (ListTests.length_append p q).symm)))
    exact Eq.subst (motive := fun k => (xs.filter p₁).length < k) hLen.symm
      (Nat.lt_succ_of_le hLe)

/-- Order-independent monotonicity of `orderedPairCount` under any injection `e` when `p₂` is
symmetric (requiring ZERO `DecidableEq` or list-order preservation). -/
theorem orderedPairCount_le_of_inj {α β : Type}
    (p₁ : α → α → Bool) (p₂ : β → β → Bool) (hSym₂ : ∀ u v, p₂ u v = p₂ v u)
    {xs : List α} {ys : List β} (hDistX : Distinct xs)
    (e : α → β)
    (hMap : ∀ a, a ∈ xs → e a ∈ ys)
    (hInj : ∀ a₁ a₂, a₁ ∈ xs → a₂ ∈ xs → e a₁ = e a₂ → a₁ = a₂)
    (hPres : ∀ a₁ a₂, a₁ ∈ xs → a₂ ∈ xs → p₁ a₁ a₂ = true → p₂ (e a₁) (e a₂) = true) :
    orderedPairCount p₁ xs ≤ orderedPairCount p₂ ys := by
  rw [orderedPairCount_eq_filter_length p₁ xs, orderedPairCount_eq_filter_length p₂ ys]
  refine length_le_of_matched
    (S := fun (a : α × α) (b : β × β) =>
      (b.1 = e a.1 ∧ b.2 = e a.2) ∨ (b.1 = e a.2 ∧ b.2 = e a.1))
    (distinct_filter _ (distinct_orderedPairs hDistX)) ?_ ?_
  · intro ⟨a₁, a₂⟩ hMem
    have hF := ListTests.mem_filter_iff.mp hMem
    have hInX := mem_orderedPairs_mem hF.1
    have hNeA : a₁ ≠ a₂ := mem_orderedPairs_ne hDistX hF.1
    have hNeE : e a₁ ≠ e a₂ := fun hEq => hNeA (hInj a₁ a₂ hInX.1 hInX.2 hEq)
    have hP2 : p₂ (e a₁) (e a₂) = true := hPres a₁ a₂ hInX.1 hInX.2 hF.2
    match mem_orderedPairs_or_swap hNeE (hMap a₁ hInX.1) (hMap a₂ hInX.2) with
    | .inl hOrd =>
      exact ⟨(e a₁, e a₂), ListTests.mem_filter_iff.mpr ⟨hOrd, hP2⟩, .inl ⟨rfl, rfl⟩⟩
    | .inr hSwap =>
      have hP2' : p₂ (e a₂) (e a₁) = true := (hSym₂ (e a₂) (e a₁)).trans hP2
      exact ⟨(e a₂, e a₁), ListTests.mem_filter_iff.mpr ⟨hSwap, hP2'⟩, .inr ⟨rfl, rfl⟩⟩
  · intro ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩ ⟨_, _⟩ hM1 hM2 hS1 hS2
    have hF1 := (ListTests.mem_filter_iff.mp hM1).1
    have hF2 := (ListTests.mem_filter_iff.mp hM2).1
    have hIn1 := mem_orderedPairs_mem hF1
    have hIn2 := mem_orderedPairs_mem hF2
    match hS1, hS2 with
    | .inl ⟨h11, h12⟩, .inl ⟨h21, h22⟩ =>
      have e1 : a₁ = a₁' := hInj a₁ a₁' hIn1.1 hIn2.1 (h11.symm.trans h21)
      have e2 : a₂ = a₂' := hInj a₂ a₂' hIn1.2 hIn2.2 (h12.symm.trans h22)
      exact congr (congrArg Prod.mk e1) e2
    | .inr ⟨h11, h12⟩, .inr ⟨h21, h22⟩ =>
      have e2 : a₂ = a₂' := hInj a₂ a₂' hIn1.2 hIn2.2 (h11.symm.trans h21)
      have e1 : a₁ = a₁' := hInj a₁ a₁' hIn1.1 hIn2.1 (h12.symm.trans h22)
      exact congr (congrArg Prod.mk e1) e2
    | .inl ⟨h11, h12⟩, .inr ⟨h21, h22⟩ =>
      have e1 : a₁ = a₂' := hInj a₁ a₂' hIn1.1 hIn2.2 (h11.symm.trans h21)
      have e2 : a₂ = a₁' := hInj a₂ a₁' hIn1.2 hIn2.1 (h12.symm.trans h22)
      have hSwapMem : (a₂, a₁) ∈ orderedPairs xs :=
        Eq.subst (motive := fun pr => pr ∈ orderedPairs xs)
          (congr (congrArg Prod.mk e2.symm) e1.symm) hF2
      exact absurd hSwapMem (not_mem_orderedPairs_swap hDistX hF1)
    | .inr ⟨h11, h12⟩, .inl ⟨h21, h22⟩ =>
      have e2 : a₂ = a₁' := hInj a₂ a₁' hIn1.2 hIn2.1 (h11.symm.trans h21)
      have e1 : a₁ = a₂' := hInj a₁ a₂' hIn1.1 hIn2.2 (h12.symm.trans h22)
      have hSwapMem : (a₂, a₁) ∈ orderedPairs xs :=
        Eq.subst (motive := fun pr => pr ∈ orderedPairs xs)
          (congr (congrArg Prod.mk e2.symm) e1.symm) hF2
      exact absurd hSwapMem (not_mem_orderedPairs_swap hDistX hF1)

/-! ## 2. Structural Renewal Webs and Subtraction-Free Invariants -/

set_option genInjectivity false in
/-- Open-carrier web equipped with constructive renewing flags, binary relational coupling, and a
step-indexed floor need `floorNeed`. -/
structure RenewalWeb (Form Cond : Nat → Type) : Type where
  web : OpenCarrierWeb Form Cond
  renewing : ∀ t, Form t → Bool
  coupled : ∀ t, Form t → Form t → Bool
  floorNeed : Nat → Nat

namespace RenewalWeb

variable {Form Cond : Nat → Type}

/-- Aggregate `gives` across all active formations and listed conditions at step `t`. -/
def renewalGives (R : RenewalWeb Form Cond) (t : Nat) : Nat :=
  total (R.web.activeList t) (fun f => R.web.totalGivesAt t f)

/-- Aggregate `takes` across all active formations and listed conditions at step `t`. -/
def renewalTakes (R : RenewalWeb Form Cond) (t : Nat) : Nat :=
  total (R.web.activeList t) (fun f => R.web.totalTakesAt t f)

/-- **Pre-subtraction floor safety:** `renewalTakes + floorNeed ≤ renewalGives` (never masks
negative deficits via truncated `Nat` subtraction). -/
def OpenFloorSafe (R : RenewalWeb Form Cond) (t : Nat) : Prop :=
  R.renewalTakes t + R.floorNeed t ≤ R.renewalGives t

/-- Active renewing formation count at step `t`. -/
def activeRenewingCount (R : RenewalWeb Form Cond) (t : Nat) : Nat :=
  total (R.web.activeList t) (fun f => cond (R.renewing t f) 1 0)

/-- Pair-level renewing coupling predicate. -/
def renewingPair (R : RenewalWeb Form Cond) (t : Nat) (f g : Form t) : Bool :=
  (R.renewing t f && R.renewing t g) && R.coupled t f g

/-- **Relational richness (`relRichness`):** count of active renewing ordered index pairs `i < j`
over the `Distinct` active list coupled across distinct formations. -/
def relRichness (R : RenewalWeb Form Cond) (t : Nat) : Nat :=
  orderedPairCount (R.renewingPair t) (R.web.activeList t)

theorem renewingPair_symm (R : RenewalWeb Form Cond) (t : Nat)
    (hSym : ∀ a b, R.coupled t a b = R.coupled t b a) (a b : Form t) :
    R.renewingPair t a b = R.renewingPair t b a := by
  unfold renewingPair
  have hAnd : (R.renewing t a && R.renewing t b) = (R.renewing t b && R.renewing t a) := by
    cases R.renewing t a <;> cases R.renewing t b <;> rfl
  rw [hAnd, hSym a b]

end RenewalWeb

/-- **Cross-added renewal surplus comparison (`SurplusAtLeast`):** subtraction-free form of
`gives₁ - takes₁ ≤ gives₂ - takes₂`, i.e., `takes₂ + gives₁ ≤ takes₁ + gives₂`. -/
def SurplusAtLeast {Form₁ Cond₁ Form₂ Cond₂ : Nat → Type}
    (R₂ : RenewalWeb Form₂ Cond₂) (R₁ : RenewalWeb Form₁ Cond₁) (t : Nat) : Prop :=
  R₂.renewalTakes t + R₁.renewalGives t ≤ R₁.renewalTakes t + R₂.renewalGives t

/-- **Strict cross-added renewal surplus superiority (`StrictSurplusAbove`).** -/
def StrictSurplusAbove {Form₁ Cond₁ Form₂ Cond₂ : Nat → Type}
    (R₂ : RenewalWeb Form₂ Cond₂) (R₁ : RenewalWeb Form₁ Cond₁) (t : Nat) : Prop :=
  R₂.renewalTakes t + R₁.renewalGives t < R₁.renewalTakes t + R₂.renewalGives t

theorem surplusAtLeast_refl {Form Cond : Nat → Type} (R : RenewalWeb Form Cond) (t : Nat) :
    SurplusAtLeast R R t :=
  Nat.le_refl _

theorem surplusAtLeast_trans {Form₁ Cond₁ Form₂ Cond₂ Form₃ Cond₃ : Nat → Type}
    {R₁ : RenewalWeb Form₁ Cond₁} {R₂ : RenewalWeb Form₂ Cond₂} {R₃ : RenewalWeb Form₃ Cond₃}
    {t : Nat} (h₂₁ : SurplusAtLeast R₂ R₁ t) (h₃₂ : SurplusAtLeast R₃ R₂ t) :
    SurplusAtLeast R₃ R₁ t := by
  have hAdd :
      (R₂.renewalTakes t + R₁.renewalGives t) + (R₃.renewalTakes t + R₂.renewalGives t) ≤
      (R₁.renewalTakes t + R₂.renewalGives t) + (R₂.renewalTakes t + R₃.renewalGives t) :=
    Nat.add_le_add h₂₁ h₃₂
  have hL :
      (R₂.renewalTakes t + R₁.renewalGives t) + (R₃.renewalTakes t + R₂.renewalGives t) =
      (R₃.renewalTakes t + R₁.renewalGives t) + (R₂.renewalTakes t + R₂.renewalGives t) := by
    calc (R₂.renewalTakes t + R₁.renewalGives t) + (R₃.renewalTakes t + R₂.renewalGives t)
        = (R₂.renewalTakes t + R₃.renewalTakes t) + (R₁.renewalGives t + R₂.renewalGives t) :=
            Nat.add_add_add_comm _ _ _ _
      _ = (R₃.renewalTakes t + R₂.renewalTakes t) + (R₁.renewalGives t + R₂.renewalGives t) :=
            congrArg (· + _) (Nat.add_comm _ _)
      _ = (R₃.renewalTakes t + R₁.renewalGives t) + (R₂.renewalTakes t + R₂.renewalGives t) :=
            Nat.add_add_add_comm _ _ _ _
  have hR :
      (R₁.renewalTakes t + R₂.renewalGives t) + (R₂.renewalTakes t + R₃.renewalGives t) =
      (R₁.renewalTakes t + R₃.renewalGives t) + (R₂.renewalTakes t + R₂.renewalGives t) := by
    calc (R₁.renewalTakes t + R₂.renewalGives t) + (R₂.renewalTakes t + R₃.renewalGives t)
        = (R₁.renewalTakes t + R₂.renewalTakes t) + (R₂.renewalGives t + R₃.renewalGives t) :=
            Nat.add_add_add_comm _ _ _ _
      _ = (R₁.renewalTakes t + R₂.renewalTakes t) + (R₃.renewalGives t + R₂.renewalGives t) :=
            congrArg (_ + ·) (Nat.add_comm _ _)
      _ = (R₁.renewalTakes t + R₃.renewalGives t) + (R₂.renewalTakes t + R₂.renewalGives t) :=
            Nat.add_add_add_comm _ _ _ _
  rw [hL, hR] at hAdd
  exact le_of_add_le_add_right (R₂.renewalTakes t + R₂.renewalGives t) hAdd

/-- **Horizon-Bounded Structural Renewal Dominance (`StructuralRenewalDominates`):**
On every step `t ≤ H` (finite horizon `H` honoring Rule 2 empirical humility), `R₂` is floor-safe
and weakly dominates `R₁` on cross-added renewal surplus, relational richness, and active renewing
count. Compares webs across arbitrary distinct open-carrier families. -/
def StructuralRenewalDominates {Form₁ Cond₁ Form₂ Cond₂ : Nat → Type}
    (R₂ : RenewalWeb Form₂ Cond₂) (R₁ : RenewalWeb Form₁ Cond₁) (H : Nat) : Prop :=
  ∀ t, t ≤ H →
    R₂.OpenFloorSafe t ∧
    SurplusAtLeast R₂ R₁ t ∧
    R₁.relRichness t ≤ R₂.relRichness t ∧
    R₁.activeRenewingCount t ≤ R₂.activeRenewingCount t

/-- **Strict Horizon-Bounded Structural Renewal Dominance (`StrictStructuralRenewalDominates`).** -/
def StrictStructuralRenewalDominates {Form₁ Cond₁ Form₂ Cond₂ : Nat → Type}
    (R₂ : RenewalWeb Form₂ Cond₂) (R₁ : RenewalWeb Form₁ Cond₁) (H : Nat) : Prop :=
  StructuralRenewalDominates R₂ R₁ H ∧
  ∃ t, t ≤ H ∧
    (StrictSurplusAbove R₂ R₁ t ∨
     R₁.relRichness t < R₂.relRichness t ∨
     R₁.activeRenewingCount t < R₂.activeRenewingCount t)

theorem StructuralRenewalDominates.trans {Form₁ Cond₁ Form₂ Cond₂ Form₃ Cond₃ : Nat → Type}
    {R₁ : RenewalWeb Form₁ Cond₁} {R₂ : RenewalWeb Form₂ Cond₂} {R₃ : RenewalWeb Form₃ Cond₃}
    {H : Nat} (h₂₁ : StructuralRenewalDominates R₂ R₁ H)
    (h₃₂ : StructuralRenewalDominates R₃ R₂ H) :
    StructuralRenewalDominates R₃ R₁ H := fun t ht =>
  ⟨(h₃₂ t ht).1,
   surplusAtLeast_trans (h₂₁ t ht).2.1 (h₃₂ t ht).2.1,
   Nat.le_trans (h₂₁ t ht).2.2.1 (h₃₂ t ht).2.2.1,
   Nat.le_trans (h₂₁ t ht).2.2.2 (h₃₂ t ht).2.2.2⟩

theorem StrictStructuralRenewalDominates.irrefl {Form Cond : Nat → Type}
    (R : RenewalWeb Form Cond) (H : Nat) :
    ¬ StrictStructuralRenewalDominates R R H := by
  intro ⟨_, ⟨t, _, hStrict⟩⟩
  match hStrict with
  | .inl hS => exact Nat.lt_irrefl _ hS
  | .inr (.inl hR) => exact Nat.lt_irrefl _ hR
  | .inr (.inr hC) => exact Nat.lt_irrefl _ hC

/-! ## 3. Web-Isomorphism Relabeling Invariance (Zero `funext`) -/

set_option genInjectivity false in
/-- Pointwise isomorphism between two `RenewalWeb`s across potentially different carrier types. -/
structure RenewalWebIso {Form₁ Cond₁ Form₂ Cond₂ : Nat → Type}
    (R₁ : RenewalWeb Form₁ Cond₁) (R₂ : RenewalWeb Form₂ Cond₂) : Type where
  mapForm : ∀ t, Form₁ t → Form₂ t
  invForm : ∀ t, Form₂ t → Form₁ t
  mapCond : ∀ t, Cond₁ t → Cond₂ t
  invCond : ∀ t, Cond₂ t → Cond₁ t
  leftInvForm : ∀ t f, invForm t (mapForm t f) = f
  rightInvForm : ∀ t g, mapForm t (invForm t g) = g
  leftInvCond : ∀ t c, invCond t (mapCond t c) = c
  rightInvCond : ∀ t d, mapCond t (invCond t d) = d
  active_eq : ∀ t, R₂.web.activeList t = (R₁.web.activeList t).map (mapForm t)
  cond_eq : ∀ t, R₂.web.condList t = (R₁.web.condList t).map (mapCond t)
  lineage_eq : ∀ t f g, R₁.web.lineage t f g = R₂.web.lineage t (mapForm t f) (mapForm (t + 1) g)
  gives_eq : ∀ t f c, R₁.web.gives t f c = R₂.web.gives t (mapForm t f) (mapCond t c)
  takes_eq : ∀ t f c, R₁.web.takes t f c = R₂.web.takes t (mapForm t f) (mapCond t c)
  renewing_eq : ∀ t f, R₁.renewing t f = R₂.renewing t (mapForm t f)
  coupled_eq : ∀ t f g, R₁.coupled t f g = R₂.coupled t (mapForm t f) (mapForm t g)
  floor_eq : ∀ t, R₁.floorNeed t = R₂.floorNeed t

/-- **Pointwise Relabeling Invariance (`RenewalWebIso.invariants_eq`, zero `funext`):**
Every structural invariant (`renewalGives`, `renewalTakes`, `activeRenewingCount`, `relRichness`,
and `OpenFloorSafe`) is preserved identically under `RenewalWebIso`. -/
theorem RenewalWebIso.invariants_eq {Form₁ Cond₁ Form₂ Cond₂ : Nat → Type}
    {R₁ : RenewalWeb Form₁ Cond₁} {R₂ : RenewalWeb Form₂ Cond₂}
    (iso : RenewalWebIso R₁ R₂) (t : Nat) :
    R₂.renewalGives t = R₁.renewalGives t ∧
    R₂.renewalTakes t = R₁.renewalTakes t ∧
    R₂.activeRenewingCount t = R₁.activeRenewingCount t ∧
    R₂.relRichness t = R₁.relRichness t ∧
    (R₂.OpenFloorSafe t ↔ R₁.OpenFloorSafe t) := by
  have hGivesAt : ∀ f, R₂.web.totalGivesAt t (iso.mapForm t f) = R₁.web.totalGivesAt t f := fun f => by
    unfold OpenCarrierWeb.totalGivesAt
    rw [iso.cond_eq t, total_map]
    exact total_congr (fun c => (iso.gives_eq t f c).symm) (R₁.web.condList t)
  have hTakesAt : ∀ f, R₂.web.totalTakesAt t (iso.mapForm t f) = R₁.web.totalTakesAt t f := fun f => by
    unfold OpenCarrierWeb.totalTakesAt
    rw [iso.cond_eq t, total_map]
    exact total_congr (fun c => (iso.takes_eq t f c).symm) (R₁.web.condList t)
  have hG : R₂.renewalGives t = R₁.renewalGives t := by
    unfold RenewalWeb.renewalGives
    rw [iso.active_eq t, total_map]
    exact total_congr hGivesAt (R₁.web.activeList t)
  have hT : R₂.renewalTakes t = R₁.renewalTakes t := by
    unfold RenewalWeb.renewalTakes
    rw [iso.active_eq t, total_map]
    exact total_congr hTakesAt (R₁.web.activeList t)
  have hA : R₂.activeRenewingCount t = R₁.activeRenewingCount t := by
    unfold RenewalWeb.activeRenewingCount
    rw [iso.active_eq t, total_map]
    exact total_congr (fun f => congrArg (fun b => cond b 1 0) (iso.renewing_eq t f).symm)
      (R₁.web.activeList t)
  have hR : R₂.relRichness t = R₁.relRichness t := by
    unfold RenewalWeb.relRichness
    rw [iso.active_eq t]
    refine orderedPairCount_map (iso.mapForm t) (R₁.renewingPair t) (R₂.renewingPair t) ?_
      (R₁.web.activeList t)
    intro a b
    unfold RenewalWeb.renewingPair
    rw [iso.renewing_eq t a, iso.renewing_eq t b, iso.coupled_eq t a b]
  have hSafe : R₂.OpenFloorSafe t ↔ R₁.OpenFloorSafe t := by
    unfold RenewalWeb.OpenFloorSafe
    rw [hT, hG, ← iso.floor_eq t]
  exact ⟨hG, hT, hA, hR, hSafe⟩

/-! ## 4. Quantitative Monotonicity Under Injective Renewing `OpenWidens` -/

/-- **Quantitative Monotonicity Under Injective Renewing Embedding:**
Whenever `e` injects `R₁`'s active list into `R₂`'s active list preserving `renewing` and symmetric
`coupled`, and `R₂` is floor-safe with non-decreasing cross-added surplus up to horizon `H`, then
`StructuralRenewalDominates R₂ R₁ H` holds; if moreover at some `t₀ ≤ H` an extra active renewing
formation lies outside `e t₀(R₁.activeList t₀)`, then `StrictStructuralRenewalDominates R₂ R₁ H`
holds. -/
theorem structuralRenewal_mono_of_inj_openWidens {Form₁ Cond₁ Form₂ Cond₂ : Nat → Type}
    (R₁ : RenewalWeb Form₁ Cond₁) (R₂ : RenewalWeb Form₂ Cond₂) (H : Nat)
    (e : ∀ t, Form₁ t → Form₂ t)
    (hSym₂ : ∀ t, t ≤ H → ∀ u v, R₂.coupled t u v = R₂.coupled t v u)
    (hActiveMap : ∀ t, t ≤ H → ∀ f, R₁.web.Active t f → R₂.web.Active t (e t f))
    (hInj : ∀ t, t ≤ H → ∀ f₁ f₂, R₁.web.Active t f₁ → R₁.web.Active t f₂ →
      e t f₁ = e t f₂ → f₁ = f₂)
    (hRenewPres : ∀ t, t ≤ H → ∀ f, R₁.web.Active t f →
      R₁.renewing t f = true → R₂.renewing t (e t f) = true)
    (hCoupledPres : ∀ t, t ≤ H → ∀ f₁ f₂, R₁.web.Active t f₁ → R₁.web.Active t f₂ →
      R₁.coupled t f₁ f₂ = true → R₂.coupled t (e t f₁) (e t f₂) = true)
    (hSafe₂ : ∀ t, t ≤ H → R₂.OpenFloorSafe t)
    (hSurplus : ∀ t, t ≤ H → SurplusAtLeast R₂ R₁ t) :
    StructuralRenewalDominates R₂ R₁ H ∧
    (∀ t₀, t₀ ≤ H → ∀ gStar : Form₂ t₀, R₂.web.Active t₀ gStar → R₂.renewing t₀ gStar = true →
      (∀ f, R₁.web.Active t₀ f → e t₀ f ≠ gStar) →
      StrictStructuralRenewalDominates R₂ R₁ H) := by
  have hDom : StructuralRenewalDominates R₂ R₁ H := by
    intro t ht
    have hRich : R₁.relRichness t ≤ R₂.relRichness t :=
      orderedPairCount_le_of_inj (R₁.renewingPair t) (R₂.renewingPair t)
        (R₂.renewingPair_symm t (hSym₂ t ht)) (R₁.web.activeDistinct t) (e t)
        (hActiveMap t ht) (hInj t ht)
        (fun a₁ a₂ ha₁ ha₂ hPair => by
          unfold RenewalWeb.renewingPair at hPair ⊢
          have h12 := ListTests.and_true_iff.mp hPair
          have h1 := ListTests.and_true_iff.mp h12.1
          exact ListTests.and_true_iff.mpr
            ⟨ListTests.and_true_iff.mpr
              ⟨hRenewPres t ht a₁ ha₁ h1.1, hRenewPres t ht a₂ ha₂ h1.2⟩,
             hCoupledPres t ht a₁ a₂ ha₁ ha₂ h12.2⟩)
    have hCount : R₁.activeRenewingCount t ≤ R₂.activeRenewingCount t :=
      activeCount_le_of_inj (R₁.renewing t) (R₂.renewing t) (R₁.web.activeDistinct t) (e t)
        (hActiveMap t ht) (hInj t ht) (hRenewPres t ht)
    exact ⟨hSafe₂ t ht, hSurplus t ht, hRich, hCount⟩
  refine ⟨hDom, fun t₀ ht₀ gStar hgAct hgRen hgFresh => ⟨hDom, ⟨t₀, ht₀, .inr (.inr ?_)⟩⟩⟩
  exact activeCount_lt_of_inj_extra (R₁.renewing t₀) (R₂.renewing t₀) (R₁.web.activeDistinct t₀)
    (e t₀) (hActiveMap t₀ ht₀) (hInj t₀ ht₀) (hRenewPres t₀ ht₀) hgAct hgRen hgFresh

/-! ## 5. Concrete Turnover Separation, Churn Rejection, and Mixed `(2, 1)` vs `(1, 2)` Incompleteness -/

set_option genInjectivity false in
/-- Three-node concrete carrier tag for turnover, churn, and mixed-profile separation witnesses. -/
inductive Node3 : Type where
  | n0
  | n1
  | n2

/-- Helper distinctness of `[.n0, .n1, .n2]`. -/
theorem distinct_node3_all : Distinct ([Node3.n0, Node3.n1, Node3.n2]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr hm' => match mem_cons_cases hm' with
      | .inl h => nomatch h
      | .inr h => nomatch h),
   ⟨(fun hm => match mem_cons_cases hm with
     | .inl h => nomatch h
     | .inr h => nomatch h),
    ⟨ListTests.not_mem_nil, trivial⟩⟩⟩

theorem distinct_node3_01 : Distinct ([Node3.n0, Node3.n1]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr h => nomatch h),
   ⟨ListTests.not_mem_nil, trivial⟩⟩

theorem distinct_node3_12 : Distinct ([Node3.n1, Node3.n2]) :=
  ⟨(fun hm => match mem_cons_cases hm with
    | .inl h => nomatch h
    | .inr h => nomatch h),
   ⟨ListTests.not_mem_nil, trivial⟩⟩

/-- Symmetric coupling helper connecting only `.n0` and `.n1`. -/
def couple01 (a b : Node3) : Bool :=
  match a with
  | .n0 => match b with | .n0 => false | .n1 => true | .n2 => false
  | .n1 => match b with | .n0 => true | .n1 => false | .n2 => false
  | .n2 => false

/-- Symmetric coupling helper connecting `(.n0, .n1)` and `(.n1, .n2)`. -/
def couple01_12 (a b : Node3) : Bool :=
  match a with
  | .n0 => match b with | .n0 => false | .n1 => true | .n2 => false
  | .n1 => match b with | .n0 => true | .n1 => false | .n2 => true
  | .n2 => match b with | .n0 => false | .n1 => true | .n2 => false

/-- Symmetric coupling connecting any two distinct nodes in `Node3`. -/
def coupleAllDistinct (a b : Node3) : Bool :=
  match a with
  | .n0 => match b with | .n0 => false | .n1 => true | .n2 => true
  | .n1 => match b with | .n0 => true | .n1 => false | .n2 => true
  | .n2 => match b with | .n0 => true | .n1 => true | .n2 => false

/-- **Healthy constructive turnover web:** `[.n0, .n1]` at `t = 0` turns over to `[.n1, .n2]` at
`t ≥ 1`, maintaining `gives = 5`, `takes = 1`, `floorNeed = 2`, `relRichness = 1`,
`activeRenewingCount = 2`. -/
def healthyTurnoverWeb : RenewalWeb (fun _ => Node3) (fun _ => Unit) where
  web :=
    { activeList := fun t => match t with | 0 => [.n0, .n1] | _ + 1 => [.n1, .n2]
      activeDistinct := fun t => match t with | 0 => distinct_node3_01 | _ + 1 => distinct_node3_12
      condList := fun _ => [()]
      condDistinct := fun _ => ⟨ListTests.not_mem_nil, trivial⟩
      lineage := fun _ _ _ => true
      admits := fun _ _ => True
      gives := fun t f _ => match t with
        | Nat.zero => match f with | .n0 => 3 | .n1 => 2 | .n2 => 0
        | Nat.succ _ => match f with | .n0 => 0 | .n1 => 3 | .n2 => 2
      takes := fun t f _ => match t with
        | Nat.zero => match f with | .n0 => 1 | .n1 => 0 | .n2 => 0
        | Nat.succ _ => match f with | .n0 => 0 | .n1 => 1 | .n2 => 0 }
  renewing _ _ := true
  coupled _ := coupleAllDistinct
  floorNeed _ := 2

/-- **Static baseline web:** single node `[.n0]` with `gives = 3`, `takes = 1`, `floorNeed = 2`,
`relRichness = 0`, `activeRenewingCount = 1`. -/
def staticBaselineWeb : RenewalWeb (fun _ => Node3) (fun _ => Unit) where
  web :=
    { activeList := fun _ => [.n0]
      activeDistinct := fun _ => ⟨ListTests.not_mem_nil, trivial⟩
      condList := fun _ => [()]
      condDistinct := fun _ => ⟨ListTests.not_mem_nil, trivial⟩
      lineage := fun _ _ _ => true
      admits := fun _ _ => True
      gives := fun _ f _ => match f with | .n0 => 3 | .n1 => 0 | .n2 => 0
      takes := fun _ f _ => match f with | .n0 => 1 | .n1 => 0 | .n2 => 0 }
  renewing _ _ := true
  coupled _ _ _ := false
  floorNeed _ := 2

/-- **Reserve-draining churn web:** 3 active nodes with `gives = 3`, `takes = 4`, `floorNeed = 2`
(`takes + floorNeed = 6 > 3 = gives`), failing `OpenFloorSafe` without `Nat` subtraction masking. -/
def drainingChurnWeb : RenewalWeb (fun _ => Node3) (fun _ => Unit) where
  web :=
    { activeList := fun _ => [.n0, .n1, .n2]
      activeDistinct := fun _ => distinct_node3_all
      condList := fun _ => [()]
      condDistinct := fun _ => ⟨ListTests.not_mem_nil, trivial⟩
      lineage := fun _ _ _ => true
      admits := fun _ _ => True
      gives := fun _ _ _ => 1
      takes := fun _ f _ => match f with | .n0 => 2 | .n1 => 1 | .n2 => 1 }
  renewing _ _ := true
  coupled _ := coupleAllDistinct
  floorNeed _ := 2

/-- Constructive turnover strictly dominates `staticBaselineWeb`, while `drainingChurnWeb` fails
`OpenFloorSafe` at every step and never dominates `healthyTurnoverWeb`. -/
theorem turnover_separates_and_churn_rejected (H : Nat) :
    (healthyTurnoverWeb.web.Active 0 .n0 ∧ ¬ healthyTurnoverWeb.web.Active 1 .n0 ∧
     healthyTurnoverWeb.web.Active 1 .n2 ∧ ¬ healthyTurnoverWeb.web.Active 0 .n2) ∧
    StrictStructuralRenewalDominates healthyTurnoverWeb staticBaselineWeb H ∧
    (∀ t, ¬ drainingChurnWeb.OpenFloorSafe t) ∧
    ¬ StructuralRenewalDominates drainingChurnWeb healthyTurnoverWeb H := by
  have hTurn :
      healthyTurnoverWeb.web.Active 0 .n0 ∧ ¬ healthyTurnoverWeb.web.Active 1 .n0 ∧
      healthyTurnoverWeb.web.Active 1 .n2 ∧ ¬ healthyTurnoverWeb.web.Active 0 .n2 :=
    ⟨List.Mem.head _,
     (fun hm => match mem_cons_cases hm with
       | .inl h => nomatch h
       | .inr hm' => match mem_cons_cases hm' with
         | .inl h => nomatch h
         | .inr h => nomatch h),
     List.Mem.tail _ (List.Mem.head _),
     (fun hm => match mem_cons_cases hm with
       | .inl h => nomatch h
       | .inr hm' => match mem_cons_cases hm' with
         | .inl h => nomatch h
         | .inr h => nomatch h)⟩
  have hDom : StructuralRenewalDominates healthyTurnoverWeb staticBaselineWeb H := by
    intro t _
    cases t with
    | zero =>
      exact ⟨(by show 1 + 2 ≤ 5; decide), (by show 1 + 3 ≤ 1 + 5; decide),
             (by show 0 ≤ 1; decide), (by show 1 ≤ 2; decide)⟩
    | succ _ =>
      exact ⟨(by show 1 + 2 ≤ 5; decide), (by show 1 + 3 ≤ 1 + 5; decide),
             (by show 0 ≤ 1; decide), (by show 1 ≤ 2; decide)⟩
  have hStrict : StrictStructuralRenewalDominates healthyTurnoverWeb staticBaselineWeb H :=
    ⟨hDom, ⟨0, Nat.zero_le H, .inl (by show 1 + 3 < 1 + 5; decide)⟩⟩
  have hChurnUnsafe : ∀ t, ¬ drainingChurnWeb.OpenFloorSafe t := fun _ hSafe =>
    Nat.not_le_of_gt (by decide : 3 < 6) (by show 4 + 2 ≤ 3; exact hSafe)
  have hChurnNoDom : ¬ StructuralRenewalDominates drainingChurnWeb healthyTurnoverWeb H :=
    fun hD => hChurnUnsafe 0 (hD 0 (Nat.zero_le H)).1
  exact ⟨hTurn, hStrict, hChurnUnsafe, hChurnNoDom⟩

/-! ### Concrete Floor-Safe Mixed Profiles `(surplus = 2, richness = 1)` vs `(surplus = 1, richness = 2)` -/

/-- Mixed profile A: `gives = 4, takes = 2` (surplus `2`), `floorNeed = 1` (floor-safe),
`relRichness = 1`, `activeRenewingCount = 3`. -/
def mixedProfileA : RenewalWeb (fun _ => Node3) (fun _ => Unit) where
  web :=
    { activeList := fun _ => [.n0, .n1, .n2]
      activeDistinct := fun _ => distinct_node3_all
      condList := fun _ => [()]
      condDistinct := fun _ => ⟨ListTests.not_mem_nil, trivial⟩
      lineage := fun _ _ _ => true
      admits := fun _ _ => True
      gives := fun _ f _ => match f with | .n0 => 2 | .n1 => 1 | .n2 => 1
      takes := fun _ f _ => match f with | .n0 => 1 | .n1 => 1 | .n2 => 0 }
  renewing _ _ := true
  coupled _ := couple01
  floorNeed _ := 1

/-- Mixed profile B: `gives = 3, takes = 2` (surplus `1`), `floorNeed = 1` (floor-safe),
`relRichness = 2`, `activeRenewingCount = 3`. -/
def mixedProfileB : RenewalWeb (fun _ => Node3) (fun _ => Unit) where
  web :=
    { activeList := fun _ => [.n0, .n1, .n2]
      activeDistinct := fun _ => distinct_node3_all
      condList := fun _ => [()]
      condDistinct := fun _ => ⟨ListTests.not_mem_nil, trivial⟩
      lineage := fun _ _ _ => true
      admits := fun _ _ => True
      gives := fun _ _ _ => 1
      takes := fun _ f _ => match f with | .n0 => 1 | .n1 => 1 | .n2 => 0 }
  renewing _ _ := true
  coupled _ := couple01_12
  floorNeed _ := 1

/-- Subtraction-free positive linear weighting comparison: `(wSurplus, wRich)` ranks `R₂` strictly
above `R₁` at step `t` iff `wSurplus * gives₁ + wRich * rich₁ + wSurplus * takes₂ < wSurplus * gives₂ + wRich * rich₂ + wSurplus * takes₁`. -/
def LinearWeightsRankHigher {Form₁ Cond₁ Form₂ Cond₂ : Nat → Type}
    (wSurplus wRich : Nat)
    (R₁ : RenewalWeb Form₁ Cond₁) (R₂ : RenewalWeb Form₂ Cond₂) (t : Nat) : Prop :=
  wSurplus * R₁.renewalGives t + wRich * R₁.relRichness t + wSurplus * R₂.renewalTakes t <
  wSurplus * R₂.renewalGives t + wRich * R₂.relRichness t + wSurplus * R₁.renewalTakes t

/-- **Honest Product-Order Incompleteness (`mixed_profiles_incomparable_and_reversed`):**
Concrete floor-safe profiles `mixedProfileA` `(surplus = 2, richness = 1)` and `mixedProfileB`
`(surplus = 1, richness = 2)` are incomparable under `StructuralRenewalDominates`, while positive
linear weightings `(2, 1)` and `(1, 2)` reverse their strict ranking. -/
theorem mixed_profiles_incomparable_and_reversed :
    mixedProfileA.OpenFloorSafe 0 ∧
    mixedProfileB.OpenFloorSafe 0 ∧
    mixedProfileA.renewalGives 0 = 4 ∧ mixedProfileA.renewalTakes 0 = 2 ∧
    mixedProfileA.relRichness 0 = 1 ∧ mixedProfileA.activeRenewingCount 0 = 3 ∧
    mixedProfileB.renewalGives 0 = 3 ∧ mixedProfileB.renewalTakes 0 = 2 ∧
    mixedProfileB.relRichness 0 = 2 ∧ mixedProfileB.activeRenewingCount 0 = 3 ∧
    ¬ StructuralRenewalDominates mixedProfileA mixedProfileB 0 ∧
    ¬ StructuralRenewalDominates mixedProfileB mixedProfileA 0 ∧
    LinearWeightsRankHigher 2 1 mixedProfileB mixedProfileA 0 ∧
    LinearWeightsRankHigher 1 2 mixedProfileA mixedProfileB 0 := by
  refine ⟨(by show 2 + 1 ≤ 4; decide), (by show 2 + 1 ≤ 3; decide),
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ?_, ?_,
          (by show 2 * 3 + 1 * 2 + 2 * 2 < 2 * 4 + 1 * 1 + 2 * 2; decide),
          (by show 1 * 4 + 2 * 1 + 1 * 2 < 1 * 3 + 2 * 2 + 1 * 2; decide)⟩
  · intro hAB
    exact Nat.not_le_of_gt (by decide : 1 < 2) (hAB 0 (Nat.le_refl 0)).2.2.1
  · intro hBA
    exact Nat.not_le_of_gt (by decide : 5 < 6) (hBA 0 (Nat.le_refl 0)).2.1

/-! ## 6. Flagship Pillar C Theorem (`structuralRenewal_coherence_invariance_and_mixed_separation`) -/

/-- **Pillar C Flagship Theorem (`structuralRenewal_coherence_invariance_and_mixed_separation`,
`0` axioms):**
Combines:
1. Pointwise `RenewalWebIso` relabeling invariance without `funext`,
2. Quantitative monotonicity (and strict dominance with an extra renewing formation) under
   injective renewing embeddings across distinct open-carrier families,
3. Strict separation on constructive turnover paired with genuine rejection of reserve-draining
   churn (no `Nat` subtraction masking), and
4. Honest product-order incompleteness on mixed profiles `(2, 1)` vs `(1, 2)` reversed by
   positive linear weightings `(2, 1)` vs `(1, 2)`. -/
theorem structuralRenewal_coherence_invariance_and_mixed_separation
    {Form₁ Cond₁ Form₂ Cond₂ Form₃ Cond₃ Form₄ Cond₄ : Nat → Type}
    {R₁ : RenewalWeb Form₁ Cond₁} {R₂ : RenewalWeb Form₂ Cond₂}
    (iso : RenewalWebIso R₁ R₂)
    (R₃ : RenewalWeb Form₃ Cond₃) (R₄ : RenewalWeb Form₄ Cond₄) (H : Nat)
    (e : ∀ t, Form₃ t → Form₄ t)
    (hSym₄ : ∀ t, t ≤ H → ∀ u v, R₄.coupled t u v = R₄.coupled t v u)
    (hActiveMap : ∀ t, t ≤ H → ∀ f, R₃.web.Active t f → R₄.web.Active t (e t f))
    (hInj : ∀ t, t ≤ H → ∀ f₁ f₂, R₃.web.Active t f₁ → R₃.web.Active t f₂ →
      e t f₁ = e t f₂ → f₁ = f₂)
    (hRenewPres : ∀ t, t ≤ H → ∀ f, R₃.web.Active t f →
      R₃.renewing t f = true → R₄.renewing t (e t f) = true)
    (hCoupledPres : ∀ t, t ≤ H → ∀ f₁ f₂, R₃.web.Active t f₁ → R₃.web.Active t f₂ →
      R₃.coupled t f₁ f₂ = true → R₄.coupled t (e t f₁) (e t f₂) = true)
    (hSafe₄ : ∀ t, t ≤ H → R₄.OpenFloorSafe t)
    (hSurplus : ∀ t, t ≤ H → SurplusAtLeast R₄ R₃ t) :
    (∀ t, R₂.renewalGives t = R₁.renewalGives t ∧
          R₂.renewalTakes t = R₁.renewalTakes t ∧
          R₂.activeRenewingCount t = R₁.activeRenewingCount t ∧
          R₂.relRichness t = R₁.relRichness t ∧
          (R₂.OpenFloorSafe t ↔ R₁.OpenFloorSafe t)) ∧
    StructuralRenewalDominates R₄ R₃ H ∧
    (∀ t₀, t₀ ≤ H → ∀ gStar : Form₄ t₀, R₄.web.Active t₀ gStar → R₄.renewing t₀ gStar = true →
      (∀ f, R₃.web.Active t₀ f → e t₀ f ≠ gStar) →
      StrictStructuralRenewalDominates R₄ R₃ H) ∧
    (StrictStructuralRenewalDominates healthyTurnoverWeb staticBaselineWeb H ∧
      (∀ t, ¬ drainingChurnWeb.OpenFloorSafe t) ∧
      ¬ StructuralRenewalDominates drainingChurnWeb healthyTurnoverWeb H) ∧
    (¬ StructuralRenewalDominates mixedProfileA mixedProfileB 0 ∧
      ¬ StructuralRenewalDominates mixedProfileB mixedProfileA 0 ∧
      LinearWeightsRankHigher 2 1 mixedProfileB mixedProfileA 0 ∧
      LinearWeightsRankHigher 1 2 mixedProfileA mixedProfileB 0) := by
  have hMono :=
    structuralRenewal_mono_of_inj_openWidens R₃ R₄ H e hSym₄ hActiveMap hInj
      hRenewPres hCoupledPres hSafe₄ hSurplus
  have hTurn := turnover_separates_and_churn_rejected H
  match mixed_profiles_incomparable_and_reversed with
  | ⟨_, _, _, _, _, _, _, _, _, _, hNotAB, hNotBA, hW21, hW12⟩ =>
    exact ⟨fun t => iso.invariants_eq t, hMono.1, hMono.2,
           ⟨hTurn.2.1, hTurn.2.2.1, hTurn.2.2.2⟩,
           ⟨hNotAB, hNotBA, hW21, hW12⟩⟩

end OpenCarrierEmergence
