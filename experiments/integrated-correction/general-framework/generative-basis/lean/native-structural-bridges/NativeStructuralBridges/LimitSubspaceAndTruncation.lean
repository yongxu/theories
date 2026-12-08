import Becoming.Prelude
import Becoming.CoreHelpers
import GenerativeCore
import Becoming.Kernel.Modal
import Becoming.FinitePrefixFirewall

/-!
# Native Structural Bridges VI — Limit Invariant-Subspace Collapse & Finite-Truncation Gap (`NativeStructuralBridges.LimitSubspaceAndTruncation`)

`0`-axiom `Init`-only (`L1-discrete`) native Lean 4 formalization of two infinite/limit
phenomena distilled from 2026 external formalizations:
1. **Anthropic `ISP` (*Invariant Subspace Problem counterexample on `ℓ²`*):**
   Every finite truncated stage `n ≥ 1` of the right-clamped shift `stageShift n` on finite window
   `0..n` possesses a non-empty proper forward-invariant subset (`{ n }`), whereas the constructive
   bilateral chain limit (`BilateralIdx`, `⋯ ↔ neg 1 ↔ neg 0 ↔ pos 0 ↔ pos 1 ↔ ⋯`) under
   `bilateralStep` has **no** non-empty proper bi-invariant subset
   (`nsb_finite_stage_has_nontrivial_invariant`, `nsb_bilateral_limit_no_nontrivial_biinvariant`).
2. **OpenAI Family 298 (*Microstates `χ` vs. Nonmicrostates `χ*` Free-Entropy Separation*):**
   Sequence of finite-order moment truncations `momentShadow : Nat → TruncationState → Nat` agrees
   identically up to any cutoff `m` across tail-shifted states whose exact global invariant
   `exactFreeVal` separates by an arbitrary gap `g ≥ 1`, refuting every finite-truncation
   classifier via `FinitePrefixFirewall.agree_refutes_exact_classifier`
   (`nsb_finite_truncation_blind_to_full_invariant`).

*Epistemic boundary (`L1-discrete`, Rule 2):* Establishes the discrete finite-stage vs. bilateral
chain collapse and truncation-shadow gap with `0` axioms; topological closedness on `ℓ²(ℕ, ℂ)`
and Voiculescu `χ < χ*` operator-algebra Lebesgue volume limits (`L2-continuous`) lie outside.
-/

namespace NativeStructuralBridges.LimitSubspaceAndTruncation

open Becoming
open Generative
open Becoming.Kernel.Modal

universe u

/-! ## Part A — Finite-Stage Invariants vs. Infinite-Limit Collapse (`ISP` Analogue) -/

private def natBlt : Nat → Nat → Bool
  | _, 0 => false
  | 0, _ + 1 => true
  | a + 1, b + 1 => natBlt a b

private theorem natBlt_irrefl : ∀ n : Nat, natBlt n n = false
  | 0 => rfl
  | n + 1 => natBlt_irrefl n

private def natBle : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBle a b

private theorem natBle_of_le : ∀ {a b : Nat}, a ≤ b → natBle a b = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => nomatch h
  | a + 1, b + 1, h => natBle_of_le (a := a) (b := b) (Nat.le_of_succ_le_succ h)

/-- Truncated right-clamped shift on finite window `0..n`: steps `k ↦ k + 1` while `k < n`,
fixing boundary endpoint `n` (`0` axioms). -/
def stageShift (n k : Nat) : Nat :=
  match natBlt k n with
  | true => k + 1
  | false => k

theorem stageShift_fixes_top (n : Nat) : stageShift n n = n :=
  congrArg (fun b => match b with | true => n + 1 | false => n) (natBlt_irrefl n)

/-- Witness of a non-empty proper forward-invariant subset inside finite stage `0..n`. -/
structure NsbStageInvariantWitness (n : Nat) : Prop where
  subset : Nat → Prop
  hasMember : ∃ k, k ≤ n ∧ subset k
  avoidsMember : ∃ k, k ≤ n ∧ ¬ subset k
  forwardInv : ∀ k, subset k → subset (stageShift n k)

/-- **Every Finite Stage Has a Non-Empty Proper Invariant Subset (`nsb_finite_stage_has_nontrivial_invariant`, `0` axioms):**
Inside finite window `0..n` for `n ≥ 1`, singleton `{ n }` is non-empty, avoids `0 ≤ n`,
and is forward-invariant under `stageShift n`. -/
theorem nsb_finite_stage_has_nontrivial_invariant (n : Nat) (hn : 1 ≤ n) :
    NsbStageInvariantWitness n :=
  ⟨fun k => k = n,
   ⟨n, Nat.le_refl n, rfl⟩,
   ⟨0, Nat.zero_le n, fun h => Nat.ne_of_lt hn h⟩,
   fun _ hk => hk ▸ stageShift_fixes_top n⟩

/-- Constructive two-sided discrete chain `⋯ ↔ neg 1 ↔ neg 0 ↔ pos 0 ↔ pos 1 ↔ ⋯` (`0` axioms). -/
inductive BilateralIdx : Type
  | pos : Nat → BilateralIdx
  | neg : Nat → BilateralIdx

/-- Unit right-shift along `BilateralIdx` (`0` axioms). -/
def bilateralStep : BilateralIdx → BilateralIdx
  | .pos n => .pos (n + 1)
  | .neg 0 => .pos 0
  | .neg (k + 1) => .neg k

private theorem shift_to_pos0_from_pos (S : BilateralIdx → Prop)
    (hBwd : ∀ z, S (bilateralStep z) → S z) :
    ∀ n : Nat, S (.pos n) → S (.pos 0)
  | 0, h => h
  | n + 1, h => shift_to_pos0_from_pos S hBwd n (hBwd (.pos n) h)

private theorem shift_to_pos0_from_neg (S : BilateralIdx → Prop)
    (hFwd : ∀ z, S z → S (bilateralStep z)) :
    ∀ k : Nat, S (.neg k) → S (.pos 0)
  | 0, h => hFwd (.neg 0) h
  | k + 1, h => shift_to_pos0_from_neg S hFwd k (hFwd (.neg (k + 1)) h)

private theorem shift_from_pos0_to_pos (S : BilateralIdx → Prop)
    (hFwd : ∀ z, S z → S (bilateralStep z)) (h0 : S (.pos 0)) :
    ∀ n : Nat, S (.pos n)
  | 0 => h0
  | n + 1 => hFwd (.pos n) (shift_from_pos0_to_pos S hFwd h0 n)

private theorem shift_from_pos0_to_neg (S : BilateralIdx → Prop)
    (hBwd : ∀ z, S (bilateralStep z) → S z) (h0 : S (.pos 0)) :
    ∀ k : Nat, S (.neg k)
  | 0 => hBwd (.neg 0) h0
  | k + 1 => hBwd (.neg (k + 1)) (shift_from_pos0_to_neg S hBwd h0 k)

/-- **Bilateral Limit Has No Non-Trivial Bi-Invariant Subset (`nsb_bilateral_limit_no_nontrivial_biinvariant`, `0` axioms):**
Every non-empty subset `S : BilateralIdx → Prop` closed under both `bilateralStep` and its
backward inverse equals the whole carrier `∀ z, S z`. -/
theorem nsb_bilateral_limit_no_nontrivial_biinvariant (S : BilateralIdx → Prop)
    (hNonempty : ∃ z₀, S z₀)
    (hFwd : ∀ z, S z → S (bilateralStep z))
    (hBwd : ∀ z, S (bilateralStep z) → S z) :
    ∀ z : BilateralIdx, S z :=
  have hPos0 : S (.pos 0) :=
    match hNonempty with
    | ⟨.pos n, hn⟩ => shift_to_pos0_from_pos S hBwd n hn
    | ⟨.neg k, hk⟩ => shift_to_pos0_from_neg S hFwd k hk
  fun z => match z with
  | .pos n => shift_from_pos0_to_pos S hFwd hPos0 n
  | .neg k => shift_from_pos0_to_neg S hBwd hPos0 k

/-! ## Part B — Finite-Moment / Truncation Shadow Gap (Family 298) -/

/-- State carrying a tail-threshold separation hidden beyond finite moment order `cutoff`. -/
structure TruncationState where
  cutoff : Nat
  highVal : Nat

/-- Finite-order `k`-th moment shadow agrees with `0` whenever `k ≤ cutoff` (`0` axioms). -/
def momentShadow (k : Nat) (s : TruncationState) : Nat :=
  match natBle k s.cutoff with
  | true => 0
  | false => s.highVal

/-- Exact global invariant (`0` axioms). -/
def exactFreeVal (s : TruncationState) : Nat := s.highVal

private theorem momentShadow_zero_of_le (k : Nat) (s : TruncationState) (hk : k ≤ s.cutoff) :
    momentShadow k s = 0 :=
  congrArg (fun b => match b with | true => 0 | false => s.highVal) (natBle_of_le hk)

/-- **Finite Truncation Shadow Gap (`nsb_finite_truncation_blind_to_full_invariant`, `0` axioms):**
For every finite moment cutoff `m` and desired gap `g ≥ 1`, there exist two states `s₁, s₂`
that agree on **all** moments `0..m` while separating `exactFreeVal` by `g`, refuting every
finite-truncation classifier `cert` via `FinitePrefixFirewall.agree_refutes_exact_classifier`. -/
theorem nsb_finite_truncation_blind_to_full_invariant (m g : Nat) (hg : 1 ≤ g)
    (cert : TruncationState → Prop)
    (hClosed : Closed (fun x y => ∀ k, k ≤ m → momentShadow k x = momentShadow k y) cert) :
    ∃ s₁ s₂ : TruncationState,
      (∀ k, k ≤ m → momentShadow k s₁ = momentShadow k s₂) ∧
      exactFreeVal s₂ ≥ exactFreeVal s₁ + g ∧
      ¬ ((∀ s, (exactFreeVal s ≥ g) → cert s) ∧ (∀ s, cert s → (exactFreeVal s ≥ g))) :=
  let s₁ : TruncationState := ⟨m, 0⟩
  let s₂ : TruncationState := ⟨m, g⟩
  have hAgree : ∀ k, k ≤ m → momentShadow k s₁ = momentShadow k s₂ := fun k hk =>
    (momentShadow_zero_of_le k s₁ hk).trans (momentShadow_zero_of_le k s₂ hk).symm
  have hAgreeRev : ∀ k, k ≤ m → momentShadow k s₂ = momentShadow k s₁ := fun k hk =>
    (hAgree k hk).symm
  have hYes : exactFreeVal s₂ ≥ g := Nat.le_refl g
  have hNo : ¬ (exactFreeVal s₁ ≥ g) := Nat.not_le_of_lt hg
  have hRef :=
    (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun x y => ∀ k, k ≤ m → momentShadow k x = momentShadow k y)
      (TailProp := fun s => exactFreeVal s ≥ g)
      hAgreeRev hYes hNo cert hClosed).2.2
  ⟨s₁, s₂, hAgree, Nat.le_of_eq (Nat.zero_add g), hRef⟩

end NativeStructuralBridges.LimitSubspaceAndTruncation
