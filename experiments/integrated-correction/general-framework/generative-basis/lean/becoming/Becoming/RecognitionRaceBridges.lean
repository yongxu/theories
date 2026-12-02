import Becoming.EndogenousDetectionRace
import Becoming.PerformativeRecognition
import Becoming.HandoffOptionEntry
import Becoming.DeadlineCore

/-!
# Recognition & Handoff Bridges onto `Becoming.EndogenousDetectionRace` (`Becoming.RecognitionRaceBridges`)

Explanatory Compression Wave 3 / ECW3, 27 November 2026. Pure `Init` + `Becoming` core
bridge module (`0` axioms, constructive `Init`-only kernel).

Severs `Becoming.PerformativeRecognition -> Becoming.EndogenousDetectionRace` and
`Becoming.HandoffOptionEntry -> Becoming.EndogenousDetectionRace` by hosting:
1. `PerformativeRecognition` Part 3 split-evidence facade separation and `EndogenousDetectionRace`
   join (`honestPairs`, `facadePairs`, `jointCheck`, `passCount`, `failCount`,
   `split_facade_beats_single_and_redundant_auditors`, `split_facade_endogenous_detection_join`);
2. `HandoffOptionEntry` XOR complementary-pair screening, redundant-copy control, and operational
   deadline separation (`xorRows`, `xorQ`, `allBoolPairs`, `allBoolPairs_pairwise`,
   `pairUnitBool_pairwise`, `unitBoolEq`, `unitBoolEq_true_iff`,
   `xor_complementary_pair_and_redundant_control`, `XorPhase`, `screenView`, `xorClosedProc`,
   `xorDeadlineGuard`, `greedyScreenPassA`, `greedyScreenPassB`, `pairScreenPass`,
   `exchangeDecodePolicy`, `xor_viable_kernel`, `xor_operational_deadline_separation`),
inside their exact original namespaces so every fully qualified declaration name stays unchanged.
-/

namespace Becoming

namespace PerformativeRecognition

/-! ## Part 3: Split-Evidence Facade vs. Single / Redundant vs. Joint Auditors -/

/-- Honest witness pairs where both channels agree (`exchange w.1 w.2 = false`). -/
def honestPairs : List (Bool × Bool) :=
  [(false, false), (true, true)]

/-- Split-evidence facade pairs where individual channels look normal while disagreeing across
channels (`exchange w.1 w.2 = true`). -/
def facadePairs : List (Bool × Bool) :=
  [(false, true), (true, false)]

/-- Joint two-witness cross-check auditor via `EndogenousDetectionRace.exchange`. -/
def jointCheck (w : Bool × Bool) : Bool :=
  !(EndogenousDetectionRace.exchange w.1 w.2)

/-- Number of pairs in `ws` accepted (`true`) by an auditor `aud`. -/
def passCount (aud : Bool × Bool → Bool) (ws : List (Bool × Bool)) : Nat :=
  total ws (fun w => cond (aud w) 1 0)

/-- Number of pairs in `ws` rejected (`false`) by an auditor `aud`. -/
def failCount (aud : Bool × Bool → Bool) (ws : List (Bool × Bool)) : Nat :=
  total ws (fun w => cond (aud w) 0 1)

/-- **Part 3a — Split-Evidence Facade Separation (`split_facade_beats_single_and_redundant_auditors`):**
Using `Bool × Bool` with `EndogenousDetectionRace.exchange w.1 w.2`:
1. `exchange` returns `false` on all `honestPairs` and `true` on all `facadePairs`;
2. Every single-channel auditor `auditA : Bool → Bool`, `auditB : Bool → Bool`, and redundant-pair
   auditor `auditAA (w.1, w.1)` / `(w.2, w.2)` has exact 50/50 marginal distributions on both sets
   (identical `passCount` on `honestPairs` and `facadePairs`, so passing all honest entails passing
   all facades);
3. Joint two-witness cross-check `jointCheck w := !(EndogenousDetectionRace.exchange w.1 w.2)` returns
   `true` on ALL `honestPairs` (`passCount = 2`) and `false` on ALL `facadePairs` (`passCount = 0`). -/
theorem split_facade_beats_single_and_redundant_auditors :
    (∀ w, w ∈ honestPairs → EndogenousDetectionRace.exchange w.1 w.2 = false) ∧
    (∀ w, w ∈ facadePairs → EndogenousDetectionRace.exchange w.1 w.2 = true) ∧
    (passCount (fun w => w.1) honestPairs = 1 ∧ failCount (fun w => w.1) honestPairs = 1 ∧
     passCount (fun w => w.1) facadePairs = 1 ∧ failCount (fun w => w.1) facadePairs = 1) ∧
    (passCount (fun w => w.2) honestPairs = 1 ∧ failCount (fun w => w.2) honestPairs = 1 ∧
     passCount (fun w => w.2) facadePairs = 1 ∧ failCount (fun w => w.2) facadePairs = 1) ∧
    (∀ auditA : Bool → Bool,
      passCount (fun w => auditA w.1) honestPairs = passCount (fun w => auditA w.1) facadePairs ∧
      ((∀ w, w ∈ honestPairs → auditA w.1 = true) →
       (∀ w, w ∈ facadePairs → auditA w.1 = true))) ∧
    (∀ auditB : Bool → Bool,
      passCount (fun w => auditB w.2) honestPairs = passCount (fun w => auditB w.2) facadePairs ∧
      ((∀ w, w ∈ honestPairs → auditB w.2 = true) →
       (∀ w, w ∈ facadePairs → auditB w.2 = true))) ∧
    (∀ auditAA : Bool × Bool → Bool,
      passCount (fun w => auditAA (w.1, w.1)) honestPairs =
        passCount (fun w => auditAA (w.1, w.1)) facadePairs ∧
      ((∀ w, w ∈ honestPairs → auditAA (w.1, w.1) = true) →
       (∀ w, w ∈ facadePairs → auditAA (w.1, w.1) = true))) ∧
    (∀ w, w ∈ honestPairs → jointCheck w = true) ∧
    (∀ w, w ∈ facadePairs → jointCheck w = false) ∧
    passCount jointCheck honestPairs = 2 ∧
    passCount jointCheck facadePairs = 0 := by
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · intro w hw
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; rfl
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; rfl
  · intro w hw
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; rfl
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; rfl
  · intro auditA
    refine ⟨rfl, fun all w hw => ?_⟩
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; exact all (false, false) (.head _)
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; exact all (true, true) (.tail _ (.head _))
  · intro auditB
    refine ⟨?_, fun all w hw => ?_⟩
    · show cond (auditB false) 1 0 + (cond (auditB true) 1 0 + 0) =
          cond (auditB true) 1 0 + (cond (auditB false) 1 0 + 0)
      rw [Nat.add_zero, Nat.add_zero, Nat.add_comm]
    · match ListTests.mem_cons_iff.mp hw with
      | .inl h0 => rw [h0]; exact all (true, true) (.tail _ (.head _))
      | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; exact all (false, false) (.head _)
  · intro auditAA
    refine ⟨rfl, fun all w hw => ?_⟩
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; exact all (false, false) (.head _)
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; exact all (true, true) (.tail _ (.head _))
  · intro w hw
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; rfl
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; rfl
  · intro w hw
    match ListTests.mem_cons_iff.mp hw with
    | .inl h0 => rw [h0]; rfl
    | .inr h1 => rw [ListTests.mem_singleton_iff.mp h1]; rfl

/-- **Part 3b — Direct Bridge to `EndogenousDetectionRace` (`split_facade_endogenous_detection_join`):**
Embedding `honestPairs` as `EndogenousDetectionRace.dSafe` (`false`) and `facadePairs` as constant
split depletion `fun _ => true` shows exact multi-step marginal equality (`countTags`) for any
isolated Moore agent alongside 1-step `jointCheck` detection across all private tags `θ`. -/
theorem split_facade_endogenous_detection_join
    {S : Type} (L : EndogenousEmergence.UnguidedLoop S Bool EndogenousEmergence.EmergenceAct)
    (s : S) (alarm : S → Bool) (T : Nat) (θ : Nat → Bool) :
    let dSplit : Nat → Bool := fun _ => true
    let wHonest : Bool × Bool :=
      (EndogenousDetectionRace.viewA θ 0,
       EndogenousDetectionRace.viewB EndogenousDetectionRace.dSafe θ 0)
    let wFacade : Bool × Bool :=
      (EndogenousDetectionRace.viewA θ 0,
       EndogenousDetectionRace.viewB dSplit θ 0)
    EndogenousDetectionRace.countTags T
        (fun xs => alarm (EndogenousDetectionRace.feedList L s (EndogenousDetectionRace.viewBList dSplit xs))) =
      EndogenousDetectionRace.countTags T
        (fun xs => alarm (EndogenousDetectionRace.feedList L s (EndogenousDetectionRace.viewBList EndogenousDetectionRace.dSafe xs))) ∧
    wHonest ∈ honestPairs ∧
    wFacade ∈ facadePairs ∧
    jointCheck wHonest = true ∧
    jointCheck wFacade = false := by
  intro dSplit wHonest wFacade
  have hCount := EndogenousDetectionRace.split_marginal_count_eq L s alarm dSplit EndogenousDetectionRace.dSafe T
  refine ⟨hCount, ?_, ?_, ?_, ?_⟩
  · cases h0 : θ 0 with
    | false =>
      have hw : wHonest = (false, false) := by
        show (θ 0, EndogenousDetectionRace.mask (θ 0) false) = (false, false)
        rw [h0]; rfl
      rw [hw]; exact .head _
    | true =>
      have hw : wHonest = (true, true) := by
        show (θ 0, EndogenousDetectionRace.mask (θ 0) false) = (true, true)
        rw [h0]; rfl
      rw [hw]; exact .tail _ (.head _)
  · cases h0 : θ 0 with
    | false =>
      have hw : wFacade = (false, true) := by
        show (θ 0, EndogenousDetectionRace.mask (θ 0) true) = (false, true)
        rw [h0]; rfl
      rw [hw]; exact .head _
    | true =>
      have hw : wFacade = (true, false) := by
        show (θ 0, EndogenousDetectionRace.mask (θ 0) true) = (true, false)
        rw [h0]; rfl
      rw [hw]; exact .tail _ (.head _)
  · unfold jointCheck
    have hEx : EndogenousDetectionRace.exchange wHonest.1 wHonest.2 = false :=
      EndogenousDetectionRace.exchange_detects EndogenousDetectionRace.dSafe θ 0
    rw [hEx]; rfl
  · unfold jointCheck
    have hEx : EndogenousDetectionRace.exchange wFacade.1 wFacade.2 = true :=
      EndogenousDetectionRace.exchange_detects dSplit θ 0
    rw [hEx]; rfl

end PerformativeRecognition

namespace HandoffOptionEntry

open Generative Assurance

/-! ## XOR Split-Evidence Screening, Redundant-Copy Control, & Operational Deadline Separation -/

def xorRows : List ((Bool × Bool) × Nat) :=
  [((false, false), 1), ((false, true), 1), ((true, false), 1), ((true, true), 1)]

def xorQ (w : Bool × Bool) : Bool :=
  EndogenousDetectionRace.exchange w.1 w.2

def allBoolPairs : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

theorem allBoolPairs_pairwise : List.Pairwise (fun (a b : Bool × Bool) => a ≠ b) allBoolPairs := by
  refine .cons (fun _ m => ?_) (.cons (fun _ m => ?_) (.cons (fun _ m => ?_) (.cons (fun _ m => ?_) .nil)))
  · cases m with
    | head _ => exact fun h => Bool.noConfusion (congrArg Prod.snd h)
    | tail _ m =>
      cases m with
      | head _ => exact fun h => Bool.noConfusion (congrArg Prod.fst h)
      | tail _ m =>
        cases m with
        | head _ => exact fun h => Bool.noConfusion (congrArg Prod.fst h)
        | tail _ m => exact absurd m ListTests.not_mem_nil
  · cases m with
    | head _ => exact fun h => Bool.noConfusion (congrArg Prod.fst h)
    | tail _ m =>
      cases m with
      | head _ => exact fun h => Bool.noConfusion (congrArg Prod.fst h)
      | tail _ m => exact absurd m ListTests.not_mem_nil
  · cases m with
    | head _ => exact fun h => Bool.noConfusion (congrArg Prod.snd h)
    | tail _ m => exact absurd m ListTests.not_mem_nil
  · exact absurd m ListTests.not_mem_nil

theorem pairUnitBool_pairwise :
    List.Pairwise (fun (a b : Unit × Bool) => a ≠ b) [((), false), ((), true)] := by
  refine .cons (fun _ m => ?_) (.cons (fun _ m => ?_) .nil)
  · cases m with
    | head _ => exact fun h => Bool.noConfusion (congrArg Prod.snd h)
    | tail _ m => exact absurd m ListTests.not_mem_nil
  · exact absurd m ListTests.not_mem_nil

def unitBoolEq (a b : Unit × Bool) : Bool := CoreHelpers.boolEq a.2 b.2

theorem unitBoolEq_true_iff (a b : Unit × Bool) : unitBoolEq a b = true ↔ a = b := by
  cases a; cases b
  exact (CoreHelpers.boolEq_true_iff _ _).trans ⟨fun h => by subst h; rfl, fun h => congrArg Prod.snd h⟩

/-- **T2.5 — XOR Complementary Pair Beats Greedy Marginal Screen + Redundant Control (`xor_complementary_pair_and_redundant_control`):**
On uniform 4-world XOR (`Q := EndogenousDetectionRace.exchange`):
1. Both individual newcomers `A` (`Prod.fst`) and `B` (`Prod.snd`) fail greedy marginal screening
   at EVERY threshold `(k, D)` (`0` gain vs baseline);
2. Joint pair `(A, B)` earns exact gain `2 * natMin k (D - k)` for all `k ≤ D` (`> 0 ↔ 0 < k ∧ k < D`),
   with discrete aligned `D = 2` normalized gap `2 / (2 * 4 * 2^2)` → `2 * (1/2) = 1`, `1/8` continuous rate;
3. Redundant-copy control `(A, A)` keeping the EXACT SAME hazard `xorQ` earns `0` gain over
   both baseline and `A` alone (proved via `optionValue_eq_all_thresholds_iff_const_ratio`)! -/
theorem xor_complementary_pair_and_redundant_control :
    (∀ k D, 0 < D → k ≤ D →
      optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.1)) xorQ k D =
        optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ k D) ∧
    (∀ k D, 0 < D → k ≤ D →
      optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.2)) xorQ k D =
        optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ k D) ∧
    ¬ GreedyMarginalAccepts xorRows [()] [((), false), ((), true)] CoreHelpers.unitEq unitBoolEq
        (fun _ => ()) Prod.fst xorQ ∧
    ¬ GreedyMarginalAccepts xorRows [()] [((), false), ((), true)] CoreHelpers.unitEq unitBoolEq
        (fun _ => ()) Prod.snd xorQ ∧
    (∀ k D, k ≤ D →
      optVal xorRows allBoolPairs boolPairEq id xorQ k D -
        optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ k D =
        2 * CoreHelpers.natMin k (D - k)) ∧
    (∀ k D, 0 < k → k < D →
      optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ k D <
        optVal xorRows allBoolPairs boolPairEq id xorQ k D) ∧
    (total (Undecided.upto 2) (fun k =>
      optVal xorRows allBoolPairs boolPairEq id xorQ k 2 -
        optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ k 2) = 2) ∧
    (∀ k D, 0 < D → k ≤ D →
      optVal xorRows allBoolPairs boolPairEq (fun w => (w.1, w.1)) xorQ k D =
        optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.1)) xorQ k D) := by
  have hBaseA := greedy_marginal_screen_zero_gain_of_cond_ratio xorRows [((), false), ((), true)] [()]
    unitBoolEq CoreHelpers.unitEq unitBoolEq_true_iff CoreHelpers.unitEq_true_iff pairUnitBool_pairwise
    (.cons (fun _ h => absurd h ListTests.not_mem_nil) .nil)
    (fun _ => ()) Prod.fst xorQ
    (fun row _ => by cases row.1.1 <;> first | exact .head _ | exact .tail _ (.head _))
    (fun _ _ => .head _)
    (fun p₁ p₂ hp₁ hp₂ _ => by
      cases hp₁ with
      | head _ =>
        cases hp₂ with
        | head _ => rfl
        | tail _ h2 =>
          cases h2 with
          | head _ => rfl
          | tail _ h3 => exact absurd h3 ListTests.not_mem_nil
      | tail _ h1 =>
        cases h1 with
        | head _ =>
          cases hp₂ with
          | head _ => rfl
          | tail _ h2 =>
            cases h2 with
            | head _ => rfl
            | tail _ h3 => exact absurd h3 ListTests.not_mem_nil
        | tail _ h3 => exact absurd h3 ListTests.not_mem_nil)
  have hBaseB := greedy_marginal_screen_zero_gain_of_cond_ratio xorRows [((), false), ((), true)] [()]
    unitBoolEq CoreHelpers.unitEq unitBoolEq_true_iff CoreHelpers.unitEq_true_iff pairUnitBool_pairwise
    (.cons (fun _ h => absurd h ListTests.not_mem_nil) .nil)
    (fun _ => ()) Prod.snd xorQ
    (fun row _ => by cases row.1.2 <;> first | exact .head _ | exact .tail _ (.head _))
    (fun _ _ => .head _)
    (fun p₁ p₂ hp₁ hp₂ _ => by
      cases hp₁ with
      | head _ =>
        cases hp₂ with
        | head _ => rfl
        | tail _ h2 =>
          cases h2 with
          | head _ => rfl
          | tail _ h3 => exact absurd h3 ListTests.not_mem_nil
      | tail _ h1 =>
        cases h1 with
        | head _ =>
          cases hp₂ with
          | head _ => rfl
          | tail _ h2 =>
            cases h2 with
            | head _ => rfl
            | tail _ h3 => exact absurd h3 ListTests.not_mem_nil
        | tail _ h3 => exact absurd h3 ListTests.not_mem_nil)
  have hJointFormula : ∀ k D, k ≤ D →
      optVal xorRows allBoolPairs boolPairEq id xorQ k D -
        optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ k D =
        2 * CoreHelpers.natMin k (D - k) := by
    intro k D hkD
    have hFine : optVal xorRows allBoolPairs boolPairEq id xorQ k D = 2 * (D - k) := by
      show ((D * 0 - k * 1) + ((D * 1 - k * 1) + ((D * 1 - k * 1) + ((D * 0 - k * 1) + 0)))) = 2 * (D - k)
      rw [Nat.mul_zero, Nat.mul_one, Nat.zero_sub, Nat.zero_add, Nat.add_zero]
      have hSub : D * 1 - k = D - k := by rw [Nat.mul_one]
      rw [hSub, Naturals.two_mul (D - k)]
    have hCoarse : optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ k D = 2 * D - 4 * k := by
      show (D * 2 - k * 4) + 0 = 2 * D - 4 * k
      rw [Nat.add_zero, Nat.mul_comm D 2, Nat.mul_comm k 4]
    rw [hFine, hCoarse]
    cases Nat.le_or_ge (2 * k) D with
    | inl h2kD =>
      have hMin : CoreHelpers.natMin k (D - k) = k :=
        CoreHelpers.natMin_eq_left (Naturals.le_sub_of_add_le (Naturals.two_mul k ▸ h2kD))
      rw [hMin]
      have h4k2D : 4 * k ≤ 2 * D := by
        have h1 : 2 * (2 * k) ≤ 2 * D := Nat.mul_le_mul_left 2 h2kD
        rw [← mul_assoc_nat 2 2 k] at h1
        exact h1
      have hEq1 : 2 * D - 2 * k - (2 * D - 4 * k) = 2 * k := by
        have h2k_le_4k : 2 * k ≤ 4 * k := Nat.mul_le_mul_right k (by decide : 2 ≤ 4)
        have hSub := CoreHelpers.sub_sub_mid h4k2D h2k_le_4k
        rw [← mul_sub_right_nat 4 2 k] at hSub
        exact hSub
      rw [mul_sub_left_nat 2 D k, hEq1]
    | inr hD2k =>
      have hMin : CoreHelpers.natMin k (D - k) = D - k :=
        CoreHelpers.natMin_eq_right (Naturals.sub_le_of_le_add ((Naturals.two_mul k).symm ▸ hD2k))
      rw [hMin]
      have h2D4k : 2 * D ≤ 4 * k := by
        have h1 : 2 * D ≤ 2 * (2 * k) := Nat.mul_le_mul_left 2 hD2k
        rw [← mul_assoc_nat 2 2 k] at h1
        exact h1
      rw [sub_eq_zero_of_le h2D4k, Nat.sub_zero]
  have hJointPos : ∀ k D, 0 < k → k < D →
      optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ k D <
        optVal xorRows allBoolPairs boolPairEq id xorQ k D := by
    intro k D hkPos hkD
    have hLe := coarse_graining_optionValue_le xorRows allBoolPairs [()] boolPairEq CoreHelpers.unitEq
      boolPairEq_true_iff CoreHelpers.unitEq_true_iff allBoolPairs_pairwise
      (.cons (fun _ h => absurd h ListTests.not_mem_nil) .nil)
      id (fun _ => ()) xorQ
      (fun ⟨⟨a, b⟩, _⟩ _ => by cases a <;> cases b <;> first | exact .head _ | exact .tail _ (.head _) | exact .tail _ (.tail _ (.head _)) | exact .tail _ (.tail _ (.tail _ (.head _))))
      (fun _ _ => .head _) k D
    have hGap := hJointFormula k D (Nat.le_of_lt hkD)
    have hMinPos : 0 < 2 * CoreHelpers.natMin k (D - k) := by
      have hDk : 0 < D - k := Naturals.le_sub_of_add_le hkD
      exact Nat.mul_pos (by decide : 0 < 2) (CoreHelpers.le_natMin hkPos hDk)
    rw [← hGap] at hMinPos
    have hSum : optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ k D <
        optVal xorRows allBoolPairs boolPairEq id xorQ k D := by
      apply Nat.lt_of_lt_of_le _ (Nat.le_of_eq (Naturals.sub_add_cancel hLe))
      exact Nat.lt_add_of_pos_left hMinPos
    exact hSum
  have hRedundant : ∀ k D, 0 < D → k ≤ D →
      optVal xorRows allBoolPairs boolPairEq (fun w => (w.1, w.1)) xorQ k D =
        optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.1)) xorQ k D := by
    intro k D hD hk
    have hDiag : ∀ o₁ o₂, o₁ ∈ allBoolPairs → o₂ ∈ allBoolPairs → ((), o₁.1) = ((), o₂.1) →
        posMass xorRows boolPairEq (fun w => (w.1, w.1)) xorQ o₁ *
          totMass xorRows boolPairEq (fun w => (w.1, w.1)) o₂ =
        posMass xorRows boolPairEq (fun w => (w.1, w.1)) xorQ o₂ *
          totMass xorRows boolPairEq (fun w => (w.1, w.1)) o₁ := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ _ _ hPair
      have hFst : a₁ = a₂ := congrArg Prod.snd hPair
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> first | exact rfl | exact absurd hFst (fun h => Bool.noConfusion h)
    have hEq := (optionValue_eq_all_thresholds_iff_const_ratio xorRows allBoolPairs [((), false), ((), true)]
      boolPairEq unitBoolEq boolPairEq_true_iff unitBoolEq_true_iff allBoolPairs_pairwise pairUnitBool_pairwise
      (fun w => (w.1, w.1)) (fun p => ((), p.1)) xorQ
      (fun ⟨⟨a, _⟩, _⟩ _ => by cases a <;> first | exact .head _ | exact .tail _ (.tail _ (.tail _ (.head _))))
      (fun ⟨a, _⟩ _ => by cases a <;> first | exact .head _ | exact .tail _ (.head _))).mpr hDiag k D hD hk
    exact hEq.symm
  exact ⟨fun k D hD hk => (hBaseA.1 k D hD hk).symm, fun k D hD hk => (hBaseB.1 k D hD hk).symm,
    hBaseA.2, hBaseB.2, hJointFormula, hJointPos, by decide, hRedundant⟩

/-! ### Operational Two-Phase Deadline Separation + `EndogenousDetectionRace` Part B Join -/

inductive XorPhase where
  | obs
  | viable
  | failed

def screenView (w : Bool × Bool) (admA admB : Bool) : Option Bool × Option Bool :=
  (cond admA (some w.1) none, cond admB (some w.2) none)

/-- Closed-loop two-phase deadline process over `Bool × Bool`: any controller `policy` reads ONLY
`screenView w admA admB`, guesses `Q = exchange w.1 w.2`, and stays in `.viable` iff correct. -/
def xorClosedProc (admA admB : Bool) (policy : Option Bool × Option Bool → Bool) (w : Bool × Bool) :
    Process XorPhase Unit where
  step st _ st' :=
    match st with
    | .obs => st' = cond (CoreHelpers.boolEq (policy (screenView w admA admB)) (xorQ w)) .viable .failed
    | .viable => st' = .viable
    | .failed => st' = .failed

def xorDeadlineGuard : XorPhase → Prop
  | .obs => True
  | .viable => True
  | .failed => False

def greedyScreenPassA : Bool :=
  Nat.blt (optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ 1 2)
    (optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.1)) xorQ 1 2)

def greedyScreenPassB : Bool :=
  Nat.blt (optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ 1 2)
    (optVal xorRows [((), false), ((), true)] unitBoolEq (fun w => ((), w.2)) xorQ 1 2)

def pairScreenPass : Bool :=
  Nat.blt (optVal xorRows [()] CoreHelpers.unitEq (fun _ => ()) xorQ 1 2)
    (optVal xorRows allBoolPairs boolPairEq id xorQ 1 2)

def exchangeDecodePolicy : Option Bool × Option Bool → Bool
  | (some a, some b) => EndogenousDetectionRace.exchange a b
  | (some _, none) => false
  | (none, some _) => false
  | (none, none) => false

theorem xor_viable_kernel (admA admB : Bool) (policy : Option Bool × Option Bool → Bool) (w : Bool × Bool) :
    Viability.Kernel (xorClosedProc admA admB policy w) xorDeadlineGuard .viable := by
  intro t ⟨plan, tr⟩
  have stay : ∀ k : XorPhase, k = .viable → ∀ xs u, Trace (xorClosedProc admA admB policy w) k xs u →
      u = .viable := by
    intro k hk xs
    induction xs generalizing k with
    | nil =>
      intro u tr0
      cases tr0 with | nil _ => exact hk
    | cons a as ih =>
      intro u tr1
      cases tr1 with
      | cons hstep htail =>
        subst hk
        have hm : _ = XorPhase.viable := hstep
        exact ih _ hm u htail
  have ht : t = .viable := stay .viable rfl plan t tr
  rw [ht]
  trivial

theorem xor_operational_deadline_separation :
    greedyScreenPassA = false ∧
    greedyScreenPassB = false ∧
    pairScreenPass = true ∧
    (∀ policy : Option Bool × Option Bool → Bool,
      ∃ w : Bool × Bool,
        ¬ Viability.Kernel (xorClosedProc greedyScreenPassA greedyScreenPassB policy w)
            xorDeadlineGuard .obs) ∧
    (∀ w : Bool × Bool,
      Viability.Kernel (xorClosedProc pairScreenPass pairScreenPass exchangeDecodePolicy w)
        xorDeadlineGuard .obs) ∧
    (∀ (S_A S_B : Type) (L_A : EndogenousEmergence.UnguidedLoop S_A Bool EndogenousEmergence.EmergenceAct)
      (L_B : EndogenousEmergence.UnguidedLoop S_B Bool EndogenousEmergence.EmergenceAct)
      (dD dS : Nat → Bool) (T : Nat) (alarmA : S_A → Bool) (alarmB : S_B → Bool),
      ¬ ((∀ θ, alarmA (EndogenousDetectionRace.feed L_A (EndogenousDetectionRace.viewA θ) T) = true) ∧
         (∀ θ, alarmA (EndogenousDetectionRace.feed L_A (EndogenousDetectionRace.viewA θ) T) = false)) ∧
      ¬ ((∀ θ, alarmB (EndogenousDetectionRace.feed L_B (EndogenousDetectionRace.viewB dD θ) T) = true) ∧
         (∀ θ, alarmB (EndogenousDetectionRace.feed L_B (EndogenousDetectionRace.viewB dS θ) T) = false))) ∧
    (∀ (dD dS : Nat → Bool), dD 0 = false → dD 1 = true → (∀ t, dS t = false) → ∀ θ : Nat → Bool,
      ∀ k, RuleCapture.CarrierCounts.disfavours ((EndogenousDetectionRace.markCourse
          (EndogenousDetectionRace.feedStep EndogenousDetectionRace.exchangeLoop
            (fun j => (EndogenousDetectionRace.viewA θ j, EndogenousDetectionRace.viewB dD θ j)))
          (fun b => b.2) RuleCapture.CarrierCounts.hi RuleCapture.Second.oneToOne
          RuleCapture.CarrierCounts.lo (fun _ => true)
          ((EndogenousDetectionRace.s20, (0, false)), RuleCapture.CarrierCounts.hi) (3 + k)).2)) := by
  refine ⟨rfl, rfl, rfl, fun policy => ?_, fun w => ?_, fun S_A S_B L_A L_B dD dS T alarmA alarmB => ?_,
    fun dD dS hd0 hd1 hsafe θ k => ?_⟩
  · have hFail : ∃ w : Bool × Bool, (xorClosedProc false false policy w).step .obs () .failed := by
      cases hg : policy (none, none) with
      | false =>
        refine ⟨(false, true), ?_⟩
        show XorPhase.failed = cond (CoreHelpers.boolEq (policy (none, none)) true) .viable .failed
        rw [hg]; rfl
      | true =>
        refine ⟨(false, false), ?_⟩
        show XorPhase.failed = cond (CoreHelpers.boolEq (policy (none, none)) false) .viable .failed
        rw [hg]; rfl
    obtain ⟨w, hStep⟩ := hFail
    refine ⟨w, fun hKern => ?_⟩
    let x : Nat → XorPhase := fun | 0 => .obs | _ + 1 => .failed
    let feasible : (Nat → XorPhase) → Prop := fun x' => ∀ t, x' t = .failed → x' (t + 1) = .failed
    let keeps : (Nat → XorPhase) → Prop := fun x' => ∀ t, xorDeadlineGuard (x' t)
    have hPoint : TraceNoReturnAt feasible keeps x 1 := by
      refine ⟨fun ⟨x', _, hAg, hKeep⟩ => ?_, fun n hn => ?_⟩
      · have h1 : x' 1 = .failed := hAg 1 (Nat.le_refl 1)
        have hg1 := hKeep 1
        rw [h1] at hg1
        exact hg1
      · have hn0 : n = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hn)
        subst hn0
        refine ⟨fun _ => .obs, (fun _ h => nomatch h), (fun t ht => ?_), fun _ => trivial⟩
        have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
        subst ht0; rfl
    have hFeas : feasible x
      | 0, ht => nomatch ht
      | _ + 1, _ => rfl
    have hReach : ∀ t, Reach (xorClosedProc false false policy w) .obs (x t)
      | 0 => Reach.refl _ _
      | _ + 1 => Reach.of_step hStep
    exact hPoint.past_fails hFeas (Nat.le_refl 1) fun t => hKern (x t) (hReach t)
  · intro st ⟨plan, tr⟩
    cases plan with
    | nil =>
      cases tr with
      | nil _ => trivial
    | cons u rest =>
      cases tr with
      | cons hstep htail =>
        have hMatch : exchangeDecodePolicy (screenView w true true) = xorQ w := by
          cases w with | mk b₁ b₂ => cases b₁ <;> cases b₂ <;> rfl
        have hb : CoreHelpers.boolEq (exchangeDecodePolicy (screenView w true true)) (xorQ w) = true :=
          (CoreHelpers.boolEq_true_iff _ _).mpr hMatch
        have hs : _ = cond (CoreHelpers.boolEq (exchangeDecodePolicy (screenView w true true)) (xorQ w))
            XorPhase.viable XorPhase.failed := hstep
        rw [hb] at hs
        have hSt1 : _ = XorPhase.viable := hs
        have hKernV := xor_viable_kernel true true exchangeDecodePolicy w
        exact hKernV st ⟨rest, hSt1 ▸ htail⟩
  · have hImp := EndogenousDetectionRace.split_marginal_impossibility L_A L_B dD dS T
    exact ⟨hImp.2.2.1 alarmA, hImp.2.2.2 alarmB⟩
  · exact ((EndogenousDetectionRace.split_exchange_turns dD dS hd0 hd1 hsafe θ).2.1 k).1

end HandoffOptionEntry

end Becoming
