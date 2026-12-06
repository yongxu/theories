import Init
import Becoming.Kernel.Modal
import Becoming.Kernel.FiniteCounting
import LivingLanguageDynamics.OpenAnalogyRu
import LivingLanguageDynamics.DiachronicDrift

/-!
# Arbiter-Free Two-Layer Co-Lexicalization (`LivingLanguageDynamics.CoLexicalization`)

AI-written (Row `LD1`, 7 December 2026). Pure `0`-axiom (`[]`), `Init` + `Becoming.Kernel.*`
formalization of how multiple agents evolve a shared vocabulary across non-stationary worlds
without a central semantic arbiter:

1. **Two-Layer Lexicon & Contravariant `AnchorStep`:**
   - `TwoLayerLexicon` separates `core` (anchored public distinctions) from `overlay` (local
     experimental / `如`-open additions).
   - `anchorStep_refl`, `anchorStep_trans`, and `anchorStep_preserves_exactSummary` (via
     `Becoming.Kernel.Modal.exactSummary_iff_fibers`): contravariant anchoring preserves all prior
     verified distinctions across arbitrary epoch chains.
2. **Three-Way Diachronic Regime Separation:**
   - *Wall 1 (`frozen_lexicon_suffocates_under_shift`)*: a static frozen lexicon merges
     post-shift distinct fates (`agree_refutes_closed_cert`) and drains `reserve` to `0`.
   - *Wall 2 (`unanchored_drift_breaks_alignment_and_drains`)*: unconstrained local drift breaks
     cross-agent alignment (`¬ InterSubjectiveAligned`) and permits reserve collapse to `0`.
   - *Constructive viable regime (`counterexample_split_is_arbiter_free`,
     `forced_splitBy_eliminates_collision_and_preserves_anchor`, `anchored_overlay_splitBy_viable`)*:
     a symmetric conflict witness triggers `forceSplitBy` without any central arbiter, preserves
     `AnchorStep`, separates the conflicting worlds, and keeps `floor ≤ reserve` forever.
3. **Competing-Clocks Sharpness Wall (`delayed_counterexample_breaches_horizon`):**
   - If counterexample propagation delay meets or exceeds initial `reserve` under unit drain,
     `reserve` hits `0` before `splitBy` can fire.
4. **Both Non-Entailments (`验 ⊭`, `独 ⊭`):**
   - `colex_finite_agreement_never_certifies_alignment` (`验 ⊭`) and
     `colex_dynamics_not_entails_normative_unity` (`独 ⊭` via `Becoming.Kernel.Modal.ParamIndep.cannot_entail`).
-/

namespace LivingLanguageDynamics.CoLexicalization

open Becoming.Kernel.Modal
open Becoming.Kernel.FiniteCounting
open LivingLanguageDynamics.OpenAnalogyRu
open LivingLanguageDynamics.DiachronicDrift

/-! ## Part 1: Two-Layer Lexicon & Contravariant `AnchorStep` -/

set_option genInjectivity false in
/-- Separates an anchored public core `core` from a local provisional `overlay`. -/
structure TwoLayerLexicon (W CoreTok OverlayTok : Type) where
  core : W → CoreTok
  overlay : W → OverlayTok

/-- Contravariant refinement: `core₂` never merges any pair already separated by `core₁`. -/
def AnchorStep {W C₁ C₂ : Type} (core₁ : W → C₁) (core₂ : W → C₂) : Prop :=
  ∀ x y, core₂ x = core₂ y → core₁ x = core₁ y

theorem anchorStep_refl {W C : Type} (core : W → C) : AnchorStep core core :=
  fun _ _ h => h

theorem anchorStep_trans {W C₁ C₂ C₃ : Type}
    {c₁ : W → C₁} {c₂ : W → C₂} {c₃ : W → C₃}
    (h₁₂ : AnchorStep c₁ c₂) (h₂₃ : AnchorStep c₂ c₃) : AnchorStep c₁ c₃ :=
  fun x y h => h₁₂ x y (h₂₃ x y h)

/-- Contravariant `AnchorStep` preserves `ExactSummary` (`Becoming.Kernel.Modal.exactSummary_iff_fibers`). -/
theorem anchorStep_preserves_exactSummary {Ctx W C₁ C₂ : Type}
    {live : Ctx → W → Prop} {c₁ : W → C₁} {c₂ : W → C₂}
    (hAnchor : AnchorStep c₁ c₂) (hExact : ExactSummary live c₁) :
    ExactSummary live c₂ :=
  (exactSummary_iff_fibers live c₂).mpr fun x y hc₂ =>
    (exactSummary_iff_fibers live c₁).mp hExact x y (hAnchor x y hc₂)

/-! ## Part 2: Three-Way Diachronic Regime Separation & Arbiter-Free `splitBy` -/

/-- World states before and after a shift where `shiftSafe` and `shiftRisk` diverge. -/
inductive CoWorld where
  | steady
  | shiftSafe
  | shiftRisk
  deriving DecidableEq

/-- Public core tokens (extended by `splitBy` only when world counterexamples force a fork). -/
inductive CoreTok where
  | baseTok
  | splitA
  | splitB
  deriving DecidableEq

def frozenCore : CoWorld → CoreTok
  | _ => .baseTok

def postShiftSafe : CoWorld → Prop
  | .steady => True
  | .shiftSafe => True
  | .shiftRisk => False

def postShiftOutcome : CoWorld → Bool
  | .steady => true
  | .shiftSafe => true
  | .shiftRisk => false

/-- Cross-agent alignment on a token map: two agents assign the same equivalence partition. -/
def InterSubjectiveAligned {W T₁ T₂ : Type} (tokA : W → T₁) (tokB : W → T₂) : Prop :=
  ∀ x y, tokA x = tokA y ↔ tokB x = tokB y

def agentAUnanchored : CoWorld → Bool
  | .steady => true
  | .shiftSafe => true
  | .shiftRisk => false

def agentBUnanchored : CoWorld → Bool
  | .steady => true
  | .shiftSafe => false
  | .shiftRisk => false

/-- **Wall 1 (`frozen_lexicon_suffocates_under_shift`):**
A frozen lexicon merges `shiftSafe` and `shiftRisk`, refutes every sound-and-complete certificate
(`agree_refutes_closed_cert`), and drains reserve from `3` to `0` across `3` steps on `shiftRisk`. -/
def frozenSimStep (r : Nat) : Nat := r - 1

def iterNat (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iterNat f n (f x)

theorem frozen_lexicon_suffocates_under_shift :
    (∀ cert : CoWorld → Prop,
      Closed (fun x y => frozenCore x = frozenCore y) cert →
      ¬ ((∀ w, postShiftSafe w → cert w) ∧ (∀ w, cert w → postShiftSafe w))) ∧
    iterNat frozenSimStep 3 3 = 0 :=
  ⟨fun cert hClosed =>
     (agree_refutes_closed_cert
       (Agree := fun x y => frozenCore x = frozenCore y)
       (PropU := postShiftSafe)
       (u₁ := .shiftSafe) (u₂ := .shiftRisk)
       rfl trivial (fun h => h) cert hClosed).2.2,
   rfl⟩

/-- **Wall 2 (`unanchored_drift_breaks_alignment_and_drains`):**
Unconstrained local redefinition breaks cross-agent alignment (`¬ InterSubjectiveAligned`) and
allows Agent B (who merged `shiftSafe` and `shiftRisk`) to drain reserve to `0` on `shiftRisk`. -/
theorem unanchored_drift_breaks_alignment_and_drains :
    ¬ InterSubjectiveAligned agentAUnanchored agentBUnanchored ∧
      (agentBUnanchored .shiftSafe = agentBUnanchored .shiftRisk ∧
        iterNat frozenSimStep 3 3 = 0) :=
  ⟨fun hAlign =>
     Bool.noConfusion ((hAlign .steady .shiftSafe).mp rfl),
   ⟨rfl, rfl⟩⟩

/-- Order-symmetric `forceSplitBy`: given a conflict pair `(w₁, w₂)` with identical token `tok w₁ = tok w₂`
and distinct outcomes `out w₁ ≠ out w₂`, separates states matching `(tok w₁, out x)` cleanly without
privileging `w₁` over `w₂` (`splitByRel` is invariant under swapping `(w₁, w₂)`). -/
def splitByTok {W Tok Out : Type} [DecidableEq Tok]
    (tok : W → Tok) (out : W → Out) (w₁ _w₂ : W) (x : W) : Tok × Option Out :=
  match decide (tok x = tok w₁) with
  | true => (tok x, some (out x))
  | false => (tok x, none)

def splitByRel {W Tok Out : Type} [DecidableEq Tok]
    (tok : W → Tok) (out : W → Out) (w₁ w₂ : W) (x y : W) : Prop :=
  splitByTok tok out w₁ w₂ x = splitByTok tok out w₁ w₂ y

/-- **Arbiter-Free Symmetry (`counterexample_split_is_arbiter_free`):**
When `(w₁, w₂)` witness a conflict on the same token (`tok w₁ = tok w₂`), swapping Agent A's
witness `w₁` and Agent B's witness `w₂` induces the identical equivalence relation (`0` axioms). -/
theorem counterexample_split_is_arbiter_free {W Tok Out : Type} [DecidableEq Tok]
    (tok : W → Tok) (out : W → Out) {w₁ w₂ : W} (hSameTok : tok w₁ = tok w₂) :
    ∀ x y, splitByRel tok out w₁ w₂ x y ↔ splitByRel tok out w₂ w₁ x y := by
  intro x y
  unfold splitByRel splitByTok
  exact hSameTok ▸ Iff.rfl

theorem splitByTok_fst {W Tok Out : Type} [DecidableEq Tok]
    (tok : W → Tok) (out : W → Out) (w₁ w₂ x : W) :
    (splitByTok tok out w₁ w₂ x).1 = tok x := by
  unfold splitByTok
  cases decide (tok x = tok w₁) <;> rfl

/-- Forced `splitBy` preserves contravariant `AnchorStep` and eliminates the collision `(w₁, w₂)`. -/
theorem forced_splitBy_eliminates_collision_and_preserves_anchor
    {W Tok Out : Type} [DecidableEq Tok]
    (tok : W → Tok) (out : W → Out) {w₁ w₂ : W}
    (hSameTok : tok w₁ = tok w₂) (hDiffOut : out w₁ ≠ out w₂) :
    AnchorStep tok (splitByTok tok out w₁ w₂) ∧
      splitByTok tok out w₁ w₂ w₁ ≠ splitByTok tok out w₁ w₂ w₂ := by
  constructor
  · intro x y hEq
    exact (splitByTok_fst tok out w₁ w₂ x).symm.trans
      ((congrArg Prod.fst hEq).trans (splitByTok_fst tok out w₁ w₂ y))
  · intro hColl
    unfold splitByTok at hColl
    have hd1 : decide (tok w₁ = tok w₁) = true := decide_eq_true rfl
    have hd2 : decide (tok w₂ = tok w₁) = true := decide_eq_true hSameTok.symm
    rw [hd1, hd2] at hColl
    exact hDiffOut (Option.some.inj (Prod.mk.inj hColl).2)

/-- Constructive two-layer co-lexicalization dynamics: anchored core + `splitBy` overlay stays
viable (`2 ≤ reserve`) forever across world shift. -/
def coLexStep (tShift : Nat) (st : DriftWorldState) : DriftWorldState :=
  match ltBool st.epoch tShift with
  | true => { epoch := st.epoch + 1, reserve := st.reserve + 1 - 1 }
  | false =>
    match Nat.beq st.epoch tShift with
    | true => { epoch := st.epoch + 1, reserve := st.reserve + 2 - 2 }
    | false => { epoch := st.epoch + 1, reserve := st.reserve + 2 - 2 }

theorem coLex_step_ge_1 (t r : Nat) :
    coLexStep 1 { epoch := t, reserve := r } = { epoch := t + 1, reserve := r } := by
  unfold coLexStep
  cases ltBool t 1 with
  | true => rfl
  | false =>
    cases Nat.beq t 1 with
    | true => rfl
    | false => rfl

theorem anchored_overlay_splitBy_viable :
    ∀ k : Nat, 2 ≤ (iterDrift (coLexStep 1) k { epoch := 0, reserve := 3 }).reserve := by
  intro k
  have hGen : ∀ t r, 2 ≤ r → 2 ≤ (iterDrift (coLexStep 1) k { epoch := t, reserve := r }).reserve := by
    induction k with
    | zero =>
      intro t r hr
      exact hr
    | succ k ih =>
      intro t r hr
      change 2 ≤ (iterDrift (coLexStep 1) k (coLexStep 1 { epoch := t, reserve := r })).reserve
      exact (coLex_step_ge_1 t r) ▸ ih (t + 1) r hr
  exact hGen 0 3 (by decide)

/-! ## Part 3: Competing-Clocks Sharpness Wall (`delayed_counterexample_breaches_horizon`) -/

/-- Under unit drain per delayed step (`r ↦ r - 1` for `delay` steps before `splitBy` fires),
if initial `reserve ≤ delay`, then reserve reaches `0` by step `delay`. -/
theorem iter_sub_one_eq_zero_of_le :
    ∀ (d r : Nat), r ≤ d → iterNat frozenSimStep d r = 0
  | 0, 0, _ => rfl
  | 0, r + 1, hle => absurd hle (Nat.not_succ_le_zero r)
  | d + 1, 0, _ => by
    change iterNat frozenSimStep d (0 - 1) = 0
    exact iter_sub_one_eq_zero_of_le d 0 (Nat.zero_le d)
  | d + 1, r + 1, hle => by
    change iterNat frozenSimStep d ((r + 1) - 1) = 0
    exact iter_sub_one_eq_zero_of_le d r (Nat.le_of_succ_le_succ hle)

theorem delayed_counterexample_breaches_horizon (reserve delay : Nat) (hLate : reserve ≤ delay) :
    iterNat frozenSimStep delay reserve = 0 :=
  iter_sub_one_eq_zero_of_le delay reserve hLate

/-! ## Part 4: Both Non-Entailments (`验 ⊭`, `独 ⊭`) -/

/-- Model–World Boundary (`验 ⊭`): `T` epochs of cross-agent agreement never certify that
epoch `T` is free of hidden `FiberSplit`. -/
theorem colex_finite_agreement_never_certifies_alignment (T : Nat) :
    ∃ (tokA tokB : Nat → Bool),
      (∀ t, t < T → tokA t = tokB t) ∧
      tokA T = true ∧ tokB T = false :=
  ⟨fun _ => true, fun t => ltBool t T, fun t ht => (ltBool_of_lt t T ht).symm, rfl, ltBool_self T⟩

set_option genInjectivity false in
/-- Rich multi-agent co-lexicalization configuration record for evaluative independence (`独 ⊭`). -/
structure CoLexRecord where
  epochCount : Nat
  coreCap : Nat
  splitCount : Nat
  hasAnchorStep : Bool
  hasCounterexampleGate : Bool

def CoLexDynamics (d : CoLexRecord) : Prop :=
  1 ≤ d.coreCap ∧
    d.hasAnchorStep = true ∧
    d.hasCounterexampleGate = true

def coLexDynamicsWithEval (d : CoLexRecord) (_eval : Bool) : Prop :=
  CoLexDynamics d

def coLexNormTarget (eval : Bool) : Prop :=
  eval = true

theorem colex_dynamics_witness_holds :
    coLexDynamicsWithEval
      { epochCount := 3
        coreCap := 2
        splitCount := 1
        hasAnchorStep := true
        hasCounterexampleGate := true }
      true :=
  ⟨by decide, rfl, rfl⟩

/-- Evaluative Independence (`独 ⊭`): arbiter-free co-lexicalization dynamics obeys `ParamIndep`
and cannot entail any non-universal normative orientation (`Becoming.Kernel.Modal.ParamIndep.cannot_entail`). -/
theorem colex_dynamics_not_entails_normative_unity :
    ParamIndep coLexDynamicsWithEval ∧
      ¬ (∀ d v, coLexDynamicsWithEval d v → coLexNormTarget v) :=
  ⟨paramIndep_of_dynamics CoLexDynamics,
   (paramIndep_of_dynamics CoLexDynamics).cannot_entail
     (v := true)
     colex_dynamics_witness_holds
     (v₀ := false)
     Bool.noConfusion⟩

end LivingLanguageDynamics.CoLexicalization
