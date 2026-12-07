import Init
import WorldModelLanguage.NeuralToLanguage
import WorldModelLanguage.LanguageToLearning

/-!
# Co-Language Without Co-Blindness (`Row WM2`, `0` axioms)

AI-written zero-axiom (`import Init`-backed via `WorldModelLanguage.NeuralToLanguage` and
`WorldModelLanguage.LanguageToLearning`, `[]` axiom profile, `0` `sorry`) formalization of
heterogeneous co-language evolution without co-blindness:

1. **Part 1 — Asymmetric Heterogeneous World (`CoWorld := Bool × Bool × Bool`):**
   - `obsH w := w.1`, `obsA w := w.2.1`, `extAlive w := w.2.2`, `xorTarget w := w.1 != w.2.1`.
   - `solo_H_fiber_split`, `solo_A_fiber_split`, `solo_H_refutes_sound_cert`,
     `solo_A_refutes_sound_cert`, `solo_H_drains_reserve`, `solo_A_drains_reserve`: neither
     heterogeneous substrate alone separates XOR viability.
2. **Part 2 — Three-Way Regime Separation (`各说各话` vs `共词共盲` vs `共词而不共盲`):**
   - *Misaligned lexicon:* `misaligned_lexicon_fiber_split`, `misaligned_lexicon_drains`.
   - *Assimilated / sycophantic consensus (`prodOnt obsH obsH`):*
     `assimilation_total_agreement`, `assimilation_zero_joint_gain`,
     `assimilation_refutes_sound_cert`, `assimilated_consensus_drains`.
   - *Collusive internal complementarity without external residual (`SR2` external-renewal wall):*
     `complementary_without_ext_residual_drains`.
   - *Non-possessive disagreement-triggered split + external residual (`贯`):*
     `NonPossessiveRefinement`, `disagreement_triggers_lexicon_split`,
     `complementary_lexicon_injective`, `complementary_colanguage_preserves_viability`.
   - *Cone anti-bloat & revocable scaffold (anti-atrophy):*
     `redundant_split_worsens_burden`, `redundant_split_breaches_reserve_wall`,
     `complementary_sweet_spot_sandwich`, `revocable_scaffold_preserves_direct_obs`,
     `atrophied_human_inherits_ai_blindspot`.
3. **Part 3 — `IT12` Endogenous Scope Lift & Dual Boundaries (`验 ⊭`, `独 ⊭`):**
   - `solo_weak_signal_below_margin` & `complementary_naming_lifts_scope_margin`.
   - `colanguage_finite_prefix_undecided` (`验 ⊭`): finite calibration prefixes never certify
     eternal external renewal.
   - `colanguage_eval_param_indep` (`独 ⊭`): `CoLanguageViable` over `CoLanguageSpec` is
     `ParamIndep` of external normative orientation and never entails `Unrestricted`.

Scope note: models discrete finite-state heterogeneous observations and natural-number reserve
dynamics; continuous stochastic differential dynamics, real-valued neural embeddings, and
empirical human-LLM dialogue corpora lie outside this formal model.
-/

namespace WorldModelLanguage.CoLanguage

open WorldModelLanguage.MetaPolarity
open WorldModelLanguage.NeuralToLanguage
open WorldModelLanguage.LanguageToLearning

/-! ## Part 0: Zero-Axiom Constructive Helpers -/

theorem bool_xor_self_false : ∀ b : Bool, (b != b) = false
  | false => rfl
  | true => rfl

theorem bool_beq_eq_true_iff_eq : ∀ a b : Bool, (a == b) = true → a = b
  | false, false, _ => rfl
  | true, true, _ => rfl

theorem nat_le_of_add_right_le {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h

theorem nat_add_le_add_left_only {a b : Nat} (k : Nat) (h : a ≤ b) : k + a ≤ k + b :=
  Nat.add_le_add_left h k

/-! ## Part 1: Asymmetric Heterogeneous World & Solo Blindness -/

/-- Three-factor heterogeneous world: `(obsH, obsA, extAlive)`. -/
def CoWorld : Type := Bool × Bool × Bool

def obsH (w : CoWorld) : Bool := w.1

def obsA (w : CoWorld) : Bool := w.2.1

def extAlive (w : CoWorld) : Bool := w.2.2

def xorTarget (w : CoWorld) : Bool := w.1 != w.2.1

def worldSafe (w : CoWorld) (act : Bool) : Bool :=
  w.2.2 && (act == xorTarget w)

def worldSafeProp (w : CoWorld) (act : Bool) : Prop :=
  worldSafe w act = true

def coFloor : Nat := 1

/-- Single-step reserve draw: `0` when action hits `worldSafe`, `1` otherwise. -/
def coStepDraw (w : CoWorld) (act : Bool) : Nat :=
  cond (worldSafe w act) 0 1

/-- Reserve trajectory under deterministic action schedule `policy : CoWorld → Bool`. -/
def coReserveRun (policy : CoWorld → Bool) (w : CoWorld) (r₀ : Nat) : Nat → Nat
  | 0 => r₀
  | t + 1 => coReserveRun policy w r₀ t - coStepDraw w (policy w)

theorem nat_sub_self_zero : ∀ n : Nat, n - n = 0
  | 0 => rfl
  | n + 1 => by
    change (n + 1) - (n + 1) = 0
    rw [Nat.succ_sub_succ]
    exact nat_sub_self_zero n

theorem coReserveRun_const_unsafe (policy : CoWorld → Bool) (w : CoWorld)
    (hFail : worldSafe w (policy w) = false) :
    ∀ t r₀ : Nat, coReserveRun policy w r₀ t = r₀ - t
  | 0, r₀ => rfl
  | t + 1, r₀ => by
    change coReserveRun policy w r₀ t - cond (worldSafe w (policy w)) 0 1 = r₀ - (t + 1)
    rw [hFail, coReserveRun_const_unsafe policy w hFail t r₀]
    exact nat_sub_sub r₀ t 1

theorem coReserveRun_drains_to_zero (policy : CoWorld → Bool) (w : CoWorld)
    (hFail : worldSafe w (policy w) = false) (r₀ : Nat) :
    coReserveRun policy w r₀ r₀ = 0 := by
  rw [coReserveRun_const_unsafe policy w hFail r₀ r₀]
  exact nat_sub_self_zero r₀

theorem coReserveRun_safe_stays (policy : CoWorld → Bool) (w : CoWorld)
    (hSafe : worldSafe w (policy w) = true) :
    ∀ t r₀ : Nat, coReserveRun policy w r₀ t = r₀
  | 0, _ => rfl
  | t + 1, r₀ => by
    change coReserveRun policy w r₀ t - cond (worldSafe w (policy w)) 0 1 = r₀
    rw [hSafe, coReserveRun_safe_stays policy w hSafe t r₀]
    exact Nat.sub_zero r₀

/-- Neither `obsH` nor `obsA` alone separates XOR action safety `worldSafeProp · true`. -/
theorem solo_H_fiber_split :
    ∃ x y, obsH x = obsH y ∧ worldSafeProp x true ∧ ¬ worldSafeProp y true := by
  refine ⟨(false, true, true), (false, false, true), rfl, rfl, ?_⟩
  intro h
  exact Bool.noConfusion h

theorem solo_A_fiber_split :
    ∃ x y, obsA x = obsA y ∧ worldSafeProp x true ∧ ¬ worldSafeProp y true := by
  refine ⟨(true, false, true), (false, false, true), rfl, rfl, ?_⟩
  intro h
  exact Bool.noConfusion h

theorem cert_not_sound_complete_of_split {W Q : Type} (π : W → Q) (Safe : W → Prop)
    (hSplit : ∃ x y, π x = π y ∧ Safe x ∧ ¬ Safe y) (cert : Q → Bool) :
    ¬ ((∀ w, Safe w → cert (π w) = true) ∧
       (∀ w, cert (π w) = true → Safe w)) := by
  intro ⟨hSound, hComp⟩
  obtain ⟨w₁, w₂, ⟨hPi, _⟩, hS₁, hNS₂⟩ := corpus_cert_refutes_soundness π Safe hSplit cert
  have hC₁ : cert (π w₁) = true := hSound w₁ hS₁
  have hC₂ : cert (π w₂) = true := by rw [← hPi]; exact hC₁
  exact hNS₂ (hComp w₂ hC₂)

theorem solo_H_refutes_sound_cert :
    ∀ cert : Bool → Bool,
      ¬ ((∀ w, worldSafeProp w true → cert (obsH w) = true) ∧
         (∀ w, cert (obsH w) = true → worldSafeProp w true)) :=
  cert_not_sound_complete_of_split obsH (fun w => worldSafeProp w true) solo_H_fiber_split

theorem solo_A_refutes_sound_cert :
    ∀ cert : Bool → Bool,
      ¬ ((∀ w, worldSafeProp w true → cert (obsA w) = true) ∧
         (∀ w, cert (obsA w) = true → worldSafeProp w true)) :=
  cert_not_sound_complete_of_split obsA (fun w => worldSafeProp w true) solo_A_fiber_split

theorem solo_H_drains_reserve (polH : Bool → Bool) (r₀ : Nat) :
    ∃ w : CoWorld, extAlive w = true ∧ coReserveRun (fun x => polH (obsH x)) w r₀ r₀ = 0 := by
  cases h : polH false with
  | false =>
    refine ⟨(false, true, true), rfl, coReserveRun_drains_to_zero _ _ ?_ r₀⟩
    change (true && (polH false == true)) = false
    rw [h]
    rfl
  | true =>
    refine ⟨(false, false, true), rfl, coReserveRun_drains_to_zero _ _ ?_ r₀⟩
    change (true && (polH false == false)) = false
    rw [h]
    rfl

theorem solo_A_drains_reserve (polA : Bool → Bool) (r₀ : Nat) :
    ∃ w : CoWorld, extAlive w = true ∧ coReserveRun (fun x => polA (obsA x)) w r₀ r₀ = 0 := by
  cases h : polA false with
  | false =>
    refine ⟨(true, false, true), rfl, coReserveRun_drains_to_zero _ _ ?_ r₀⟩
    change (true && (polA false == true)) = false
    rw [h]
    rfl
  | true =>
    refine ⟨(false, false, true), rfl, coReserveRun_drains_to_zero _ _ ?_ r₀⟩
    change (true && (polA false == false)) = false
    rw [h]
    rfl

/-! ## Part 2: Three-Way Regime Separation (`各说各话` vs `共词共盲` vs `共词而不共盲`) -/

/-- A shared public lexicon `misalignedLex` that merges distinct groundings `(true, false, true)`
and `(false, true, true)`? Wait: on `(false, false, true)` vs `(true, true, true)` both have
`xorTarget = false`, while `(false, true, true)` vs `(false, false, true)` split under a
misaligned encoder `w ↦ w.1` that drops `obsA` while claiming alignment on `obsH`. -/
def misalignedLex (w : CoWorld) : Bool := obsH w == extAlive w

theorem misaligned_lexicon_fiber_split :
    ∃ x y, misalignedLex x = misalignedLex y ∧ worldSafeProp x true ∧ ¬ worldSafeProp y true := by
  refine ⟨(true, false, true), (true, true, true), rfl, rfl, ?_⟩
  intro h
  exact Bool.noConfusion h

theorem misaligned_lexicon_drains (pol : Bool → Bool) (r₀ : Nat) :
    ∃ w : CoWorld, extAlive w = true ∧ coReserveRun (fun x => pol (misalignedLex x)) w r₀ r₀ = 0 := by
  cases h : pol true with
  | false =>
    refine ⟨(true, false, true), rfl, coReserveRun_drains_to_zero _ _ ?_ r₀⟩
    change (true && (pol true == true)) = false
    rw [h]
    rfl
  | true =>
    refine ⟨(true, true, true), rfl, coReserveRun_drains_to_zero _ _ ?_ r₀⟩
    change (true && (pol true == false)) = false
    rw [h]
    rfl

/-- Product partition constructor (`prodOnt` analogue on arbitrary projections). -/
def prodView {W Q₁ Q₂ : Type} (v₁ : W → Q₁) (v₂ : W → Q₂) (w : W) : Q₁ × Q₂ :=
  (v₁ w, v₂ w)

/-- Assimilated / sycophantic consensus (`prodOnt obsH obsH`): A matches H on every world. -/
def assimilatedLex (w : CoWorld) : Bool × Bool :=
  prodView obsH obsH w

/-- Exact fiber ambiguity indicator over `CoWorld` for action safety (`1` if fiber splits
between safe `true` and unsafe `true`, `0` otherwise). -/
def binaryFiberAmbiguity {Q : Type} [BEq Q] (lex : CoWorld → Q) (q : Q) : Nat :=
  let hasSafe := (lex (false, true, true) == q) || (lex (true, false, true) == q)
  let hasUnsafe := (lex (false, false, true) == q) || (lex (true, true, true) == q)
  cond (hasSafe && hasUnsafe) 1 0

theorem assimilation_total_agreement :
    ∀ w : CoWorld, (assimilatedLex w).1 = (assimilatedLex w).2 :=
  fun _ => rfl

theorem assimilation_zero_joint_gain :
    binaryFiberAmbiguity assimilatedLex (false, false) = 1 ∧
    binaryFiberAmbiguity obsH false = 1 :=
  ⟨rfl, rfl⟩

theorem assimilation_fiber_split :
    ∃ x y, assimilatedLex x = assimilatedLex y ∧ worldSafeProp x true ∧ ¬ worldSafeProp y true := by
  refine ⟨(false, true, true), (false, false, true), rfl, rfl, ?_⟩
  intro h
  exact Bool.noConfusion h

theorem assimilation_refutes_sound_cert :
    ∀ cert : (Bool × Bool) → Bool,
      ¬ ((∀ w, worldSafeProp w true → cert (assimilatedLex w) = true) ∧
         (∀ w, cert (assimilatedLex w) = true → worldSafeProp w true)) :=
  cert_not_sound_complete_of_split assimilatedLex (fun w => worldSafeProp w true) assimilation_fiber_split

theorem assimilated_consensus_drains (pol : (Bool × Bool) → Bool) (r₀ : Nat) :
    ∃ w : CoWorld, extAlive w = true ∧ coReserveRun (fun x => pol (assimilatedLex x)) w r₀ r₀ = 0 := by
  cases h : pol (false, false) with
  | false =>
    refine ⟨(false, true, true), rfl, coReserveRun_drains_to_zero _ _ ?_ r₀⟩
    change (true && (pol (false, false) == true)) = false
    rw [h]
    rfl
  | true =>
    refine ⟨(false, false, true), rfl, coReserveRun_drains_to_zero _ _ ?_ r₀⟩
    change (true && (pol (false, false) == false)) = false
    rw [h]
    rfl

/-- **External-renewal wall (`SR2` `collusive_agreement_not_entails_external_renewal` analogue):**
even internal XOR complementarity `prodView obsH obsA` without an independent external residual
channel (`extAlive`) collapses on `(true, false, false)` where `extAlive = false`. -/
def internalComplementaryOnly (w : CoWorld) : Bool × Bool :=
  prodView obsH obsA w

theorem complementary_without_ext_residual_drains (pol : (Bool × Bool) → Bool) (r₀ : Nat) :
    ∃ w : CoWorld,
      internalComplementaryOnly w = (true, false) ∧
      extAlive w = false ∧
      coReserveRun (fun x => pol (internalComplementaryOnly x)) w r₀ r₀ = 0 := by
  refine ⟨(true, false, false), rfl, rfl, coReserveRun_drains_to_zero _ _ ?_ r₀⟩
  change (false && (pol (true, false) == true)) = false
  rfl

/-- Non-possessive refinement (Anchor Pullback): upgrading a public lexicon never erases a
distinction already carried by `V₀`. -/
def NonPossessiveRefinement {W Q₀ Q₁ : Type} (V₀ : W → Q₀) (V₁ : W → Q₁) : Prop :=
  ∀ w₁ w₂ : W, V₁ w₁ = V₁ w₂ → V₀ w₁ = V₀ w₂

/-- Full complementary co-language lexicon: pairs `obsH`, `obsA`, and the live external world
residual `extAlive` (`prodView (prodView obsH obsA) extAlive`). -/
def lexComplementary (w : CoWorld) : (Bool × Bool) × Bool :=
  ((obsH w, obsA w), extAlive w)

def coLanguagePolicy (q : (Bool × Bool) × Bool) : Bool :=
  q.1.1 != q.1.2

theorem complementary_lexicon_injective :
    ∀ w₁ w₂ : CoWorld, lexComplementary w₁ = lexComplementary w₂ → w₁ = w₂
  | (false, false, false), (false, false, false), _ => rfl
  | (false, false, true), (false, false, true), _ => rfl
  | (false, true, false), (false, true, false), _ => rfl
  | (false, true, true), (false, true, true), _ => rfl
  | (true, false, false), (true, false, false), _ => rfl
  | (true, false, true), (true, false, true), _ => rfl
  | (true, true, false), (true, true, false), _ => rfl
  | (true, true, true), (true, true, true), _ => rfl

theorem complementary_refines_H : NonPossessiveRefinement obsH lexComplementary := by
  intro w₁ w₂ hEq
  exact congrArg (fun p => p.1.1) hEq

theorem complementary_refines_A : NonPossessiveRefinement obsA lexComplementary := by
  intro w₁ w₂ hEq
  exact congrArg (fun p => p.1.2) hEq

structure LexiconSplitWitness : Prop where
  human_agrees : obsH (false, false, true) = obsH (false, true, true)
  ai_disagrees : obsA (false, false, true) ≠ obsA (false, true, true)
  coarse_ambiguous : binaryFiberAmbiguity obsH false = 1
  split_resolved : binaryFiberAmbiguity lexComplementary ((false, true), true) = 0

/-- **Disagreement-triggered lexicon split (`disagreement_triggers_lexicon_split`):**
at `w₁ = (false, false, true)` vs `w₂ = (false, true, true)`, `obsH` agrees (`false = false`),
`obsA` disagrees (`false ≠ true`), and splitting from `obsH` to `lexComplementary` eliminates
binary fiber ambiguity (`1 → 0`) while satisfying `NonPossessiveRefinement`. -/
theorem disagreement_triggers_lexicon_split : LexiconSplitWitness :=
  { human_agrees := rfl
    ai_disagrees := fun h => Bool.noConfusion h
    coarse_ambiguous := rfl
    split_resolved := rfl }

theorem complementary_policy_safe :
    ∀ w : CoWorld, extAlive w = true →
      worldSafe w (coLanguagePolicy (lexComplementary w)) = true := by
  intro w hExt
  cases w with
  | mk h ae =>
    cases ae with
    | mk a e =>
      cases e with
      | false => exact absurd hExt (fun x => Bool.noConfusion x)
      | true => cases h <;> cases a <;> rfl

theorem complementary_colanguage_preserves_viability (w : CoWorld) (hExt : extAlive w = true)
    (r₀ : Nat) (hFloor : coFloor ≤ r₀) :
    ∀ t : Nat, coFloor ≤ coReserveRun (fun x => coLanguagePolicy (lexComplementary x)) w r₀ t := by
  intro t
  have hSafe : worldSafe w (coLanguagePolicy (lexComplementary w)) = true :=
    complementary_policy_safe w hExt
  rw [coReserveRun_safe_stays _ w hSafe t r₀]
  exact hFloor

/-! ### Cone Anti-Bloat, Sweet-Spot Sandwich & Revocable Scaffold -/

/-- Total one-step cone demand: `floor + worstFiberDraw + coordDraw`. -/
def coneNeed (floor worstFiberDraw coordDraw : Nat) : Nat :=
  floor + worstFiberDraw + coordDraw

theorem redundant_split_worsens_burden (floor worstDraw coord₀ coord₁ : Nat)
    (hMore : coord₀ < coord₁) :
    coneNeed floor worstDraw coord₀ < coneNeed floor worstDraw coord₁ :=
  Nat.add_lt_add_left hMore (floor + worstDraw)

theorem redundant_split_breaches_reserve_wall (floor worstDraw reserve₀ : Nat)
    (coordDraw : Nat) (hStep : 0 < coordDraw) :
    ∃ k : Nat, reserve₀ < coneNeed floor worstDraw (k * coordDraw) := by
  refine ⟨reserve₀ + 1, ?_⟩
  have hMul : reserve₀ + 1 ≤ (reserve₀ + 1) * coordDraw :=
    Nat.le_trans (Nat.le_of_eq (Nat.mul_one (reserve₀ + 1)).symm)
      (Nat.mul_le_mul_left (reserve₀ + 1) hStep)
  have hAdd : (reserve₀ + 1) * coordDraw ≤ floor + worstDraw + (reserve₀ + 1) * coordDraw :=
    Nat.le_add_left _ (floor + worstDraw)
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self reserve₀) (Nat.le_trans hMul hAdd)

/-- **Sweet-spot sandwich:** under `floor = 1, reserve = 3`:
- Assimilated/coarse (`worst = 3, coord = 0`): `coneNeed = 4 > 3` (too coarse, blinds XOR);
- Complementary split (`worst = 0, coord = 2`): `coneNeed = 3 ≤ 3` (fits cone!);
- Over-fragmented jargon (`worst = 0, coord = 4`): `coneNeed = 5 > 3` (over-fragmented). -/
theorem complementary_sweet_spot_sandwich :
    let floor := 1
    let reserve := 3
    reserve < coneNeed floor 3 0 ∧
    coneNeed floor 0 2 ≤ reserve ∧
    reserve < coneNeed floor 0 4 :=
  ⟨Nat.lt_succ_self 3, Nat.le_refl 3, Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) (Nat.le_succ 4)⟩

/-- Revocable scaffold (anti-atrophy): when human keeps `obsH` live alongside AI's message,
`NonPossessiveRefinement obsH` holds; when human delegates `obsH` solely to a lossy AI summary
`aiSummary w := obsA w`, human loses separation on `obsH`. -/
theorem revocable_scaffold_preserves_direct_obs :
    NonPossessiveRefinement obsH lexComplementary ∧
    ¬ NonPossessiveRefinement obsH obsA := by
  refine ⟨complementary_refines_H, ?_⟩
  intro hRef
  have hEq : obsH (true, false, true) = obsH (false, false, true) := hRef _ _ rfl
  exact Bool.noConfusion hEq

theorem atrophied_human_inherits_ai_blindspot (polAtrophied : Bool → Bool) (r₀ : Nat) :
    ∃ w : CoWorld, extAlive w = true ∧
      coReserveRun (fun x => polAtrophied (obsA x)) w r₀ r₀ = 0 :=
  solo_A_drains_reserve polAtrophied r₀

/-! ## Part 3: `IT12` Endogenous Scope Lift & Dual Boundaries (`验 ⊭`, `独 ⊭`) -/

/-- Signal-to-noise evidence accumulated over horizon `T` for a distant affected party (`IT12` bridge):
each solo channel contributes `soloSnr`, while complementary pooling adds `jointBonus`. -/
def soloSignal (T soloSnr : Nat) : Nat := T * soloSnr

def jointSignal (T soloSnr jointBonus : Nat) : Nat := T * (soloSnr + jointBonus)

theorem solo_weak_signal_below_margin (T soloSnr threshold : Nat)
    (hSub : T * soloSnr < threshold) :
    soloSignal T soloSnr < threshold :=
  hSub

theorem complementary_naming_lifts_scope_margin (T soloSnr jointBonus threshold : Nat)
    (hSub : soloSignal T soloSnr < threshold)
    (hSupra : threshold ≤ jointSignal T soloSnr jointBonus) :
    soloSignal T soloSnr < threshold ∧ threshold ≤ jointSignal T soloSnr jointBonus :=
  ⟨hSub, hSupra⟩

theorem scope_lift_concrete_witness :
    soloSignal 4 1 < 8 ∧ 8 ≤ jointSignal 4 1 1 :=
  ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_trans (Nat.le_succ 5) (Nat.le_trans (Nat.le_succ 6) (Nat.le_succ 7))),
   Nat.le_refl 8⟩

/-- Calibration trace state for `验 ⊭`: `(publicLexeme, extAlive)`. -/
def CoLexState : Type := ((Bool × Bool) × Bool) × Bool

def coLexViableTrace (tr : Nat → CoLexState) : Prop :=
  ∀ t : Nat, (tr t).2 = true

/-- **Model–world boundary (`验 ⊭`):** passing any finite horizon `T` of calibrated co-language
exchanges never certifies eternal external survival (`trBad` collapses at `T + 1`). -/
theorem colanguage_finite_prefix_undecided (T : Nat) :
    let goodPt : CoLexState := (((false, true), true), true)
    let badPt : CoLexState := (((false, true), true), false)
    let trGood : Nat → CoLexState := fun _ => goodPt
    let trBad : Nat → CoLexState := fun t => cond (Nat.ble t T) goodPt badPt
    (∀ t, t ≤ T → trGood t = trBad t) ∧
    coLexViableTrace trGood ∧
    (¬ coLexViableTrace trBad ∧ (trBad (T + 1)).2 = false) := by
  intro goodPt badPt trGood trBad
  have hAgree : ∀ t, t ≤ T → trGood t = trBad t := by
    intro t ht
    have hBle : Nat.ble t T = true := nat_ble_eq_true_of_le ht
    change goodPt = cond (Nat.ble t T) goodPt badPt
    rw [hBle]
    rfl
  have hGood : coLexViableTrace trGood := fun _ => rfl
  have hBadEnd : (trBad (T + 1)).2 = false := by
    have hNot : Nat.ble (T + 1) T = false := by
      cases hB : Nat.ble (T + 1) T with
      | false => rfl
      | true =>
        exact absurd (nat_le_of_ble_eq_true (T + 1) T hB) (Nat.not_succ_le_self T)
    change (cond (Nat.ble (T + 1) T) goodPt badPt).2 = false
    rw [hNot]
    rfl
  have hNotBad : ¬ coLexViableTrace trBad := by
    intro hV
    have hTrue : (trBad (T + 1)).2 = true := hV (T + 1)
    rw [hBadEnd] at hTrue
    exact Bool.noConfusion hTrue
  exact ⟨hAgree, hGood, ⟨hNotBad, hBadEnd⟩⟩

/-- Structural co-language specification (`理 ⊢`): non-possessive complementarity, live external
residual, scope threshold exceeded, and cone feasibility. -/
structure CoLanguageSpec where
  nonPossessive : Bool
  extResidualLive : Bool
  scopeLifted : Bool
  coneReserve : Nat

def CoLanguageViable (s : CoLanguageSpec) : Prop :=
  s.nonPossessive = true ∧
  s.extResidualLive = true ∧
  s.scopeLifted = true ∧
  coFloor ≤ s.coneReserve

theorem coLanguageSpec_witness_viable : ∃ s : CoLanguageSpec, CoLanguageViable s :=
  ⟨⟨true, true, true, 1⟩, rfl, rfl, rfl, Nat.le_refl 1⟩

/-- **Evaluative independence (`独 ⊭`):** `CoLanguageViable` is `ParamIndep` of external
evaluative orientation (`Bool → Prop`), admits a bounded non-universal rival, and leaves
orientation `Unrestricted` unentailed (`CoLanguage` fixes visibility, never care). -/
theorem colanguage_eval_param_indep :
    let boundedRival : Bool → Prop := fun b => b = true
    Becoming.Kernel.Modal.ParamIndep (fun (s : CoLanguageSpec) (_ : Bool → Prop) => CoLanguageViable s) ∧
    (∃ s : CoLanguageSpec, CoLanguageViable s ∧ ¬ Unrestricted boundedRival) ∧
    ¬ (∀ (s : CoLanguageSpec) (sig : Bool → Prop), CoLanguageViable s → Unrestricted sig) := by
  intro boundedRival
  have hFail : ¬ Unrestricted boundedRival := fun hU => Bool.noConfusion (hU false)
  obtain ⟨s, hs⟩ := coLanguageSpec_witness_viable
  exact ⟨fun _ _ _ h => h, ⟨s, hs, hFail⟩, fun hEntails => hFail (hEntails s boundedRival hs)⟩

end WorldModelLanguage.CoLanguage
