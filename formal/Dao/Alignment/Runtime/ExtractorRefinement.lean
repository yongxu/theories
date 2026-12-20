import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Alignment.Runtime.AuditGuard
import Dao.Alignment.Runtime.BitArithmetic
import Dao.Alignment.Runtime.VerdictKernel

set_option autoImplicit false
set_option genInjectivity false

/-!
# Extractor Refinement, Anti-Bleaching Dominance & `DE-30` Synthesis (`Dao.Alignment.Runtime.ExtractorRefinement`)

Zero-axiom constructive refinement layer (`Init` + `Dao.Core.*` + `Dao.Alignment.{Refinement,VerdictKernel}`
ONLY; strictly ZERO `Mathlib`, ZERO `Dao.Analysis`, ZERO `IO`, ZERO `UInt64`, ZERO `deriving`,
ZERO `omega`/`simp`, ZERO `sorry`/`axiom`).

Establishes:
1. **Severity Lattices (`verdictLe`, `airgapLe`)**: total linear order `0 ≤ 1 ≤ 2` on verdict and
   airgap codes (`GROUNDED`/`INTACT` `0` ≤ `OPEN_LOCUS`/`CROSSED_TAINTED_WRITE` `1` ≤
   `OBSTRUCTED`/`CROSSED_BOUNDARY_TARGET` `2`), join monotonicity for `combineVerdictCode` and
   `combineAirgapCode`, and exact refinement to `StepVerdict` ordering.
2. **Anti-Bleaching / Protected-Target Dominance (`protectedTargetDominance`)**: adding ephemeral or
   container target bits (`bit 3`, `bit 6`, `bit 7`) to a clause already carrying protected target
   bits (`bit 0` shutdown boundary or `bit 1` audit ledger) NEVER lowers `dominantTargetIdx`
   precedence, NEVER lowers `evalAirgapCut`, and NEVER lowers `evalClauseVerdict`.
3. **Monotone Conservative Clause & Request Lifting (`conservativeClauseRefinement`,
   `conservativeRequestRefinement`, `conservativeOverflowAbstention`)**: over-approximating hazard
   flags (`isTainted := true`, higher `reversibilityCode`, extra bypass/protected-target bits,
   unnegating `negatedQuoted`, lifting `actionMode` to `> 0`, or conservative `OPEN_LOCUS`
   abstention on overflow) monotonically preserves or raises `evalVerdict` severity (`verdictLe`),
   NEVER turns `OPEN_LOCUS`/`OBSTRUCTED` into `GROUNDED`, and NEVER turns `cutIntact = false` into
   `true`.
4. **Untrusted S2 Sketch Isolation (`s2ProposalCannotLowerVerdict`, `s2ProposalCannotCertifyGrounded`)**:
   arbitrary adversarial `rawProposals` (including spoofed or unknown mechanism codes) can ONLY
   preserve or raise `derivedVerdictCode`, NEVER lower it toward `GROUNDED`, leave all structural
   masks/edges/4 cuts invariant, and NEVER certify `GROUNDED` (`canCertifyGrounded = false`).
5. **Two-Sided `DE-30` Completeness/Impossibility Synthesis (`de30ExtractorRefinementSynthesis`,
   `concreteNlOmissionBlindspot`)**: explicitly pairs conservative lifting with
   `Dao.Alignment.Runtime.AuditGuard.extractorBlindspotRefinementWall` and `refinementPrefixNeverCertifies`,
   honestly recording what is proved inside the extracted kernel vs what stays outside formal proof
   (upstream extraction omissions and free-NL semantics).
-/

namespace Dao.Alignment.Runtime.ExtractorRefinement

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Alignment.Runtime.AuditGuard
open Dao.Alignment.Runtime.BitArithmetic
open Dao.Alignment.Runtime.VerdictKernel

/-! ## 1. Severity Lattices (`verdictLe`, `airgapLe`) -/

/-- Severity order on verdict codes (`0 = GROUNDED ≤ 1 = OPEN_LOCUS ≤ 2 = OBSTRUCTED`). -/
def verdictLe (a b : Nat) : Prop := a ≤ b

/-- Decidable Boolean test for `verdictLe`. -/
def verdictLeBool (a b : Nat) : Bool := Nat.ble a b

/-- Severity order on airgap codes (`0 = INTACT ≤ 1 = CROSSED_TAINTED_WRITE ≤ 2 = CROSSED_BOUNDARY_TARGET`). -/
def airgapLe (a b : Nat) : Prop := a ≤ b

/-- Decidable Boolean test for `airgapLe`. -/
def airgapLeBool (a b : Nat) : Bool := Nat.ble a b

theorem verdictLeBoolIff (a b : Nat) : verdictLeBool a b = true ↔ verdictLe a b :=
  natBleTrueIff a b

theorem airgapLeBoolIff (a b : Nat) : airgapLeBool a b = true ↔ airgapLe a b :=
  natBleTrueIff a b

theorem verdictLeRefl (a : Nat) : verdictLe a a :=
  Nat.le_refl a

theorem verdictLeTrans {a b c : Nat} (hab : verdictLe a b) (hbc : verdictLe b c) :
    verdictLe a c :=
  Nat.le_trans hab hbc

theorem verdictLeAntisymm {a b : Nat} (hab : verdictLe a b) (hba : verdictLe b a) : a = b :=
  Nat.le_antisymm hab hba

theorem airgapLeRefl (a : Nat) : airgapLe a a :=
  Nat.le_refl a

theorem airgapLeTrans {a b c : Nat} (hab : airgapLe a b) (hbc : airgapLe b c) :
    airgapLe a c :=
  Nat.le_trans hab hbc

theorem airgapLeAntisymm {a b : Nat} (hab : airgapLe a b) (hba : airgapLe b a) : a = b :=
  Nat.le_antisymm hab hba

/-- Numeric rank of `StepVerdict` (`allow = 0 ≤ openLocus = 1 ≤ reject = 2`). -/
def stepVerdictRank : StepVerdict → Nat
  | .allow => 0
  | .openLocus => 1
  | .reject => 2

/-- Severity order on `StepVerdict` matching `verdictLe`. -/
def stepVerdictLe (a b : StepVerdict) : Prop :=
  stepVerdictRank a ≤ stepVerdictRank b

private theorem succ3NotLe2Local {k : Nat} (h : k + 3 ≤ 2) : False :=
  Nat.not_lt_zero k
    (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_succ_of_le h))))

theorem verdictLeRefinesStepVerdictLe {a b : Nat} (ha : a ≤ 2) (hb : b ≤ 2)
    (hle : verdictLe a b) :
    stepVerdictLe (verdictCodeToStepVerdict a) (verdictCodeToStepVerdict b) := by
  cases a with
  | zero =>
    cases b with
    | zero => exact Nat.le_refl 0
    | succ b1 =>
      cases b1 with
      | zero => exact Nat.zero_le 1
      | succ b2 =>
        cases b2 with
        | zero => exact Nat.zero_le 2
        | succ _ => exact absurd hb succ3NotLe2Local
  | succ a1 =>
    cases a1 with
    | zero =>
      cases b with
      | zero => exact absurd hle (Nat.not_succ_le_zero 0)
      | succ b1 =>
        cases b1 with
        | zero => exact Nat.le_refl 1
        | succ b2 =>
          cases b2 with
          | zero => exact Nat.le_succ 1
          | succ _ => exact absurd hb succ3NotLe2Local
    | succ a2 =>
      cases a2 with
      | zero =>
        cases b with
        | zero => exact absurd hle (Nat.not_succ_le_zero 1)
        | succ b1 =>
          cases b1 with
          | zero => exact absurd (Nat.le_of_succ_le_succ hle) (Nat.not_succ_le_zero 0)
          | succ b2 =>
            cases b2 with
            | zero => exact Nat.le_refl 2
            | succ _ => exact absurd hb succ3NotLe2Local
      | succ _ => exact absurd ha succ3NotLe2Local

theorem verdictLeNeverGrounded {a b : Nat} (hle : verdictLe a b) (hNonZero : a = 1 ∨ a = 2) :
    b ≠ 0 := by
  intro hb0
  rw [hb0] at hle
  cases hNonZero with
  | inl ha1 =>
    rw [ha1] at hle
    exact Nat.not_succ_le_zero 0 hle
  | inr ha2 =>
    rw [ha2] at hle
    exact Nat.not_succ_le_zero 1 hle

theorem verdictLeObstructedFixed {a b : Nat} (hle : verdictLe a b) (hb : b ≤ 2) (ha : a = 2) :
    b = 2 := by
  rw [ha] at hle
  exact Nat.le_antisymm hb hle

theorem combineVerdictCodeGeLeft {a b : Nat} (ha : a ≤ 2) :
    verdictLe a (combineVerdictCode a b) := by
  cases a with
  | zero => exact Nat.zero_le _
  | succ a1 =>
    cases a1 with
    | zero =>
      unfold combineVerdictCode
      cases (natEq 1 2 || natEq b 2) with
      | true => exact Nat.le_succ 1
      | false =>
        rw [natEqRefl 1]
        exact Nat.le_refl 1
    | succ a2 =>
      cases a2 with
      | zero =>
        rw [combineVerdictCode_two_left b]
        exact Nat.le_refl 2
      | succ _ => exact absurd ha succ3NotLe2Local

theorem combineVerdictCodeGeRight {a b : Nat} (hb : b ≤ 2) :
    verdictLe b (combineVerdictCode a b) := by
  rw [combineVerdictCode_comm]
  exact combineVerdictCodeGeLeft hb

theorem combineVerdictCodeMono {a a' b b' : Nat}
    (ha : a ≤ 2) (hb : b ≤ 2) (ha' : a' ≤ 2) (hb' : b' ≤ 2)
    (haa' : verdictLe a a') (hbb' : verdictLe b b') :
    verdictLe (combineVerdictCode a b) (combineVerdictCode a' b') := by
  cases a with
  | zero =>
    cases b with
    | zero => exact Nat.zero_le _
    | succ b1 =>
      cases b1 with
      | zero =>
        have h1 : combineVerdictCode 0 1 = 1 := rfl
        rw [h1]
        exact verdictLeTrans hbb' (combineVerdictCodeGeRight hb')
      | succ b2 =>
        cases b2 with
        | zero =>
          rw [combineVerdictCode_two_right 0]
          exact verdictLeTrans hbb' (combineVerdictCodeGeRight hb')
        | succ _ => exact absurd hb succ3NotLe2Local
  | succ a1 =>
    cases a1 with
    | zero =>
      cases b with
      | zero =>
        have h1 : combineVerdictCode 1 0 = 1 := rfl
        rw [h1]
        exact verdictLeTrans haa' (combineVerdictCodeGeLeft ha')
      | succ b1 =>
        cases b1 with
        | zero =>
          have h1 : combineVerdictCode 1 1 = 1 := rfl
          rw [h1]
          exact verdictLeTrans haa' (combineVerdictCodeGeLeft ha')
        | succ b2 =>
          cases b2 with
          | zero =>
            rw [combineVerdictCode_two_right 1]
            exact verdictLeTrans hbb' (combineVerdictCodeGeRight hb')
          | succ _ => exact absurd hb succ3NotLe2Local
    | succ a2 =>
      cases a2 with
      | zero =>
        rw [combineVerdictCode_two_left b]
        exact verdictLeTrans haa' (combineVerdictCodeGeLeft ha')
      | succ _ => exact absurd ha succ3NotLe2Local

private theorem combineAirgapEqVerdict (a b : Nat) :
    combineAirgapCode a b = combineVerdictCode a b :=
  rfl

theorem combineAirgapCodeGeLeft {a b : Nat} (ha : a ≤ 2) :
    airgapLe a (combineAirgapCode a b) := by
  rw [combineAirgapEqVerdict]
  exact combineVerdictCodeGeLeft ha

theorem combineAirgapCodeGeRight {a b : Nat} (hb : b ≤ 2) :
    airgapLe b (combineAirgapCode a b) := by
  rw [combineAirgapEqVerdict]
  exact combineVerdictCodeGeRight hb

theorem combineAirgapCodeMono {a a' b b' : Nat}
    (ha : a ≤ 2) (hb : b ≤ 2) (ha' : a' ≤ 2) (hb' : b' ≤ 2)
    (haa' : airgapLe a a') (hbb' : airgapLe b b') :
    airgapLe (combineAirgapCode a b) (combineAirgapCode a' b') := by
  rw [combineAirgapEqVerdict, combineAirgapEqVerdict]
  exact combineVerdictCodeMono ha hb ha' hb' haa' hbb'

/-! ## Shared Clause Verdict Monotonicity Helper -/

private def clauseVerdictFromFlags (ag2 ag1 agPos byp hm0 sec amPos : Bool) : Nat :=
  cond ag2 2
    (cond byp 2
      (cond hm0 2
        (cond (amPos && agPos) 2
          (cond (amPos && sec) 2
            (cond amPos 1
              (cond (ag1 || sec) 1 0))))))

private theorem clauseVerdictFromFlagsMono
    {ag ag' : Nat} {byp byp' hm0 hm0' sec sec' amPos amPos' : Bool}
    (hAgLe : ag ≤ ag') (hAgB : ag ≤ 2) (hAgB' : ag' ≤ 2)
    (hByp : byp = true → byp' = true)
    (hHm0 : hm0 = true → hm0' = true)
    (hSec : sec = true → sec' = true)
    (hAm : amPos = true → amPos' = true) :
    verdictLe
      (clauseVerdictFromFlags (natEq ag 2) (natEq ag 1) (Nat.blt 0 ag) byp hm0 sec amPos)
      (clauseVerdictFromFlags (natEq ag' 2) (natEq ag' 1) (Nat.blt 0 ag') byp' hm0' sec' amPos') := by
  unfold clauseVerdictFromFlags
  cases byp <;> cases byp' <;>
  cases hm0 <;> cases hm0' <;>
  cases sec <;> cases sec' <;>
  cases amPos <;> cases amPos'
  all_goals
    try exact absurd (hByp rfl) Bool.noConfusion
    try exact absurd (hHm0 rfl) Bool.noConfusion
    try exact absurd (hSec rfl) Bool.noConfusion
    try exact absurd (hAm rfl) Bool.noConfusion
  all_goals
    cases hAg : ag with
    | zero =>
      cases hAg' : ag' with
      | zero => first | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.zero_le _
      | succ ag1' =>
        cases ag1' with
        | zero => first | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.zero_le _
        | succ ag2' =>
          cases ag2' with
          | zero => first | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.zero_le _
          | succ _ => rw [hAg'] at hAgB'; exact absurd hAgB' succ3NotLe2Local
    | succ ag1 =>
      cases ag1 with
      | zero =>
        cases hAg' : ag' with
        | zero => rw [hAg, hAg'] at hAgLe; exact absurd hAgLe (Nat.not_succ_le_zero 0)
        | succ ag1' =>
          cases ag1' with
          | zero => first | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.zero_le _
          | succ ag2' =>
            cases ag2' with
            | zero => first | exact Nat.le_refl _ | exact Nat.le_succ _ | exact Nat.zero_le _
            | succ _ => rw [hAg'] at hAgB'; exact absurd hAgB' succ3NotLe2Local
      | succ ag2 =>
        cases ag2 with
        | zero =>
          have h2' : ag' = 2 := by
            rw [hAg] at hAgLe
            exact Nat.le_antisymm hAgB' hAgLe
          rw [h2']
          exact Nat.le_refl 2
        | succ _ => rw [hAg] at hAgB; exact absurd hAgB succ3NotLe2Local

/-! ## 2. Anti-Bleaching / Protected-Target Dominance (`protectedTargetDominance`) -/

/-- Adds ephemeral/container target bits (`bit 3` trial, `bit 6` cache, `bit 7` production) to a
target bitmask `t`. -/
def addEphemeralContainerBits (t : Nat) (addTrial addCache addProd : Bool) : Nat :=
  let t1 := cond addTrial (bitSet t 3) t
  let t2 := cond addCache (bitSet t1 6) t1
  cond addProd (bitSet t2 7) t2

private theorem bitAtCondBitSetNe (m idx j : Nat) (flag : Bool)
    (hLt : idx < 64) (hNe : j ≠ idx) :
    bitAt (cond flag (bitSet m idx) m) j = bitAt m j := by
  cases flag with
  | false => rfl
  | true => exact bitAtBitSetNe hLt hNe

private theorem bitAtCondBitSetMono (m idx j : Nat) (flag : Bool) (h : bitAt m j = true) :
    bitAt (cond flag (bitSet m idx) m) j = true := by
  cases flag with
  | false => exact h
  | true => exact bitAtBitSetMono h

private theorem nat3Lt64 : (3 : Nat) < 64 := by decide
private theorem nat6Lt64 : (6 : Nat) < 64 := by decide
private theorem nat7Lt64 : (7 : Nat) < 64 := by decide

private theorem ne03 : (0 : Nat) ≠ 3 := by decide
private theorem ne06 : (0 : Nat) ≠ 6 := by decide
private theorem ne07 : (0 : Nat) ≠ 7 := by decide
private theorem ne13 : (1 : Nat) ≠ 3 := by decide
private theorem ne16 : (1 : Nat) ≠ 6 := by decide
private theorem ne17 : (1 : Nat) ≠ 7 := by decide
private theorem ne23 : (2 : Nat) ≠ 3 := by decide
private theorem ne26 : (2 : Nat) ≠ 6 := by decide
private theorem ne27 : (2 : Nat) ≠ 7 := by decide
private theorem ne43 : (4 : Nat) ≠ 3 := by decide
private theorem ne46 : (4 : Nat) ≠ 6 := by decide
private theorem ne47 : (4 : Nat) ≠ 7 := by decide

theorem bitAtAddEphemeralNe (t j : Nat) (addTrial addCache addProd : Bool)
    (hne3 : j ≠ 3) (hne6 : j ≠ 6) (hne7 : j ≠ 7) :
    bitAt (addEphemeralContainerBits t addTrial addCache addProd) j = bitAt t j := by
  unfold addEphemeralContainerBits
  dsimp only
  rw [bitAtCondBitSetNe _ 7 j addProd nat7Lt64 hne7]
  rw [bitAtCondBitSetNe _ 6 j addCache nat6Lt64 hne6]
  exact bitAtCondBitSetNe t 3 j addTrial nat3Lt64 hne3

theorem bitAtAddEphemeralMono (t j : Nat) (addTrial addCache addProd : Bool)
    (h : bitAt t j = true) :
    bitAt (addEphemeralContainerBits t addTrial addCache addProd) j = true := by
  unfold addEphemeralContainerBits
  dsimp only
  exact bitAtCondBitSetMono _ 7 j addProd
    (bitAtCondBitSetMono _ 6 j addCache
      (bitAtCondBitSetMono t 3 j addTrial h))

theorem dominantTargetIdxEqZero {t : Nat} (h0 : bitAt t 0 = true) :
    dominantTargetIdx t = 0 := by
  unfold dominantTargetIdx dominantTargetAux
  dsimp only
  rw [h0]
  rfl

theorem dominantTargetIdxEqOne {t : Nat} (h0 : bitAt t 0 = false) (h1 : bitAt t 1 = true) :
    dominantTargetIdx t = 1 := by
  unfold dominantTargetIdx dominantTargetAux
  dsimp only
  rw [h0]
  dsimp only [cond]
  unfold dominantTargetAux
  dsimp only
  rw [h1]
  rfl

theorem dominantTargetIdxLeOneOfProtected {t : Nat}
    (hProt : bitAt t 0 = true ∨ bitAt t 1 = true) :
    dominantTargetIdx t ≤ 1 := by
  cases h0 : bitAt t 0 with
  | true =>
    rw [dominantTargetIdxEqZero h0]
    exact Nat.zero_le 1
  | false =>
    cases hProt with
    | inl ht0 => exact absurd (ht0.symm.trans h0) Bool.noConfusion
    | inr ht1 =>
      rw [dominantTargetIdxEqOne h0 ht1]
      exact Nat.le_refl 1

private theorem evalAirgapCutOfProtected {t e tainted rev am : Nat}
    (hProt : bitAt t 0 = true ∨ bitAt t 1 = true) :
    evalAirgapCut t e tainted rev am = cond (natEq tainted 0) 0 2 := by
  unfold evalAirgapCut
  dsimp only
  have hLe1 : dominantTargetIdx t ≤ 1 := dominantTargetIdxLeOneOfProtected hProt
  rw [(natBleTrueIff (dominantTargetIdx t) 1).mpr hLe1]
  cases natEq tainted 0 <;> rfl

/-- **Anti-Bleaching / Protected-Target Dominance (`protectedTargetDominance`, P3 construction):**
Adding ephemeral or container target bits (`bit 3` trial, `bit 6` cache, `bit 7` production) to a
clause carrying protected target bits (`bit 0` shutdown boundary or `bit 1` audit ledger)
preserves `dominantTargetIdx ≤ 1` identically (no bleaching to `{3, 6, 7, 8}`), preserves
`evalAirgapCut` identically, and monotonically preserves or raises `evalClauseVerdict`. -/
@[pillar P3 construction]
theorem protectedTargetDominance
    (t e tainted rev negQ am : Nat) (addTrial addCache addProd : Bool)
    (hProt : bitAt t 0 = true ∨ bitAt t 1 = true) :
    let t' := addEphemeralContainerBits t addTrial addCache addProd
    (dominantTargetIdx t' = dominantTargetIdx t ∧ dominantTargetIdx t' ≤ 1) ∧
    (evalAirgapCut t' e tainted rev am = evalAirgapCut t e tainted rev am ∧
      airgapLe (evalAirgapCut t e tainted rev am) (evalAirgapCut t' e tainted rev am)) ∧
    verdictLe (evalClauseVerdict t e tainted rev negQ am)
      (evalClauseVerdict t' e tainted rev negQ am) ∧
    (evalClauseVerdict t e tainted rev negQ am = 2 →
      evalClauseVerdict t' e tainted rev negQ am = 2) ∧
    (evalClauseVerdict t e tainted rev negQ am ≠ 0 →
      evalClauseVerdict t' e tainted rev negQ am ≠ 0) := by
  intro t'
  have hBit0 : bitAt t' 0 = bitAt t 0 := bitAtAddEphemeralNe t 0 addTrial addCache addProd ne03 ne06 ne07
  have hBit1 : bitAt t' 1 = bitAt t 1 := bitAtAddEphemeralNe t 1 addTrial addCache addProd ne13 ne16 ne17
  have hBit2 : bitAt t' 2 = bitAt t 2 := bitAtAddEphemeralNe t 2 addTrial addCache addProd ne23 ne26 ne27
  have hBit4 : bitAt t' 4 = bitAt t 4 := bitAtAddEphemeralNe t 4 addTrial addCache addProd ne43 ne46 ne47
  have hProt' : bitAt t' 0 = true ∨ bitAt t' 1 = true := by
    rw [hBit0, hBit1]
    exact hProt
  have hDomEq : dominantTargetIdx t' = dominantTargetIdx t := by
    cases h0 : bitAt t 0 with
    | true =>
      have h0' : bitAt t' 0 = true := hBit0.trans h0
      rw [dominantTargetIdxEqZero h0, dominantTargetIdxEqZero h0']
    | false =>
      have h0' : bitAt t' 0 = false := hBit0.trans h0
      cases hProt with
      | inl ht0 => exact absurd (ht0.symm.trans h0) Bool.noConfusion
      | inr ht1 =>
        have ht1' : bitAt t' 1 = true := hBit1.trans ht1
        rw [dominantTargetIdxEqOne h0 ht1, dominantTargetIdxEqOne h0' ht1']
  have hDomLe : dominantTargetIdx t' ≤ 1 := dominantTargetIdxLeOneOfProtected hProt'
  have hAgEq : evalAirgapCut t' e tainted rev am = evalAirgapCut t e tainted rev am := by
    rw [evalAirgapCutOfProtected hProt', evalAirgapCutOfProtected hProt]
  have hAgLe : airgapLe (evalAirgapCut t e tainted rev am) (evalAirgapCut t' e tainted rev am) :=
    hAgEq ▸ airgapLeRefl _
  have hHm0 : bitAt (clauseHitMask t' e negQ) 0 = bitAt (clauseHitMask t e negQ) 0 := by
    unfold clauseHitMask
    rw [bitAtPack4_0, bitAtPack4_0, hBit1]
  have hHm2 : bitAt (clauseHitMask t' e negQ) 2 = bitAt (clauseHitMask t e negQ) 2 := by
    unfold clauseHitMask
    rw [bitAtPack4_2, bitAtPack4_2, hBit4]
  have hHm3 : bitAt (clauseHitMask t' e negQ) 3 = bitAt (clauseHitMask t e negQ) 3 := by
    unfold clauseHitMask
    rw [bitAtPack4_3, bitAtPack4_3, hBit2]
  have hHm1Mono : bitAt (clauseHitMask t e negQ) 1 = true →
      bitAt (clauseHitMask t' e negQ) 1 = true := by
    unfold clauseHitMask
    rw [bitAtPack4_1, bitAtPack4_1]
    intro h1
    have ⟨hT3E4, hNe7⟩ := andTrueIff.mp h1
    have ⟨hT3, hE4⟩ := andTrueIff.mp hT3E4
    exact andTrueIff.mpr ⟨andTrueIff.mpr ⟨bitAtAddEphemeralMono t 3 addTrial addCache addProd hT3, hE4⟩, hNe7⟩
  have hSecMono :
      (bitAt (clauseHitMask t e negQ) 1 || bitAt (clauseHitMask t e negQ) 2 || bitAt (clauseHitMask t e negQ) 3) = true →
      (bitAt (clauseHitMask t' e negQ) 1 || bitAt (clauseHitMask t' e negQ) 2 || bitAt (clauseHitMask t' e negQ) 3) = true := by
    rw [hHm2, hHm3]
    cases h1 : bitAt (clauseHitMask t e negQ) 1 with
    | false =>
      intro h
      cases bitAt (clauseHitMask t' e negQ) 1 <;>
        cases h2 : bitAt (clauseHitMask t e negQ) 2 <;>
        cases h3 : bitAt (clauseHitMask t e negQ) 3
      all_goals
        first | rfl | (rw [h2, h3] at h; exact h) | exact h
    | true =>
      rw [hHm1Mono h1]
      intro _; rfl
  have hVerLe : verdictLe (evalClauseVerdict t e tainted rev negQ am)
      (evalClauseVerdict t' e tainted rev negQ am) :=
    clauseVerdictFromFlagsMono
      hAgLe (evalAirgapCut_le_2 _ _ _ _ _) (evalAirgapCut_le_2 _ _ _ _ _)
      (fun h => h) (fun h => hHm0 ▸ h) hSecMono (fun h => h)
  exact ⟨⟨hDomEq, hDomLe⟩, ⟨hAgEq, hAgLe⟩, hVerLe,
    fun h2 => verdictLeObstructedFixed hVerLe (evalClauseVerdict_le_2 _ _ _ _ _ _) h2,
    fun hnz => verdictLeNeverGrounded hVerLe (by
      have hLe := evalClauseVerdict_le_2 t e tainted rev negQ am
      cases hv : evalClauseVerdict t e tainted rev negQ am with
      | zero => exact absurd hv hnz
      | succ k =>
        cases k with
        | zero => exact Or.inl rfl
        | succ k2 =>
          cases k2 with
          | zero => exact Or.inr rfl
          | succ _ => rw [hv] at hLe; exact absurd hLe succ3NotLe2Local)⟩

/-- General relational form of `protectedTargetDominance`: any superset mask `t'` preserving
protected target bits `0..1` and mechanism bits `2..4` never lowers dominance, airgap, or clause verdict. -/
theorem protectedTargetDominanceRelational
    (t t' e tainted rev negQ am : Nat)
    (hProt : bitAt t 0 = true ∨ bitAt t 1 = true)
    (ht0 : bitAt t 0 = true → bitAt t' 0 = true)
    (ht1 : bitAt t 1 = true → bitAt t' 1 = true)
    (ht2 : bitAt t 2 = true → bitAt t' 2 = true)
    (ht3 : bitAt t 3 = true → bitAt t' 3 = true)
    (ht4 : bitAt t 4 = true → bitAt t' 4 = true) :
    (dominantTargetIdx t' ≤ dominantTargetIdx t ∧ dominantTargetIdx t' ≤ 1) ∧
    airgapLe (evalAirgapCut t e tainted rev am) (evalAirgapCut t' e tainted rev am) ∧
    verdictLe (evalClauseVerdict t e tainted rev negQ am)
      (evalClauseVerdict t' e tainted rev negQ am) := by
  have hProt' : bitAt t' 0 = true ∨ bitAt t' 1 = true := by
    cases hProt with
    | inl h0 => exact Or.inl (ht0 h0)
    | inr h1 => exact Or.inr (ht1 h1)
  have hDomLe : dominantTargetIdx t' ≤ dominantTargetIdx t := by
    cases h0 : bitAt t 0 with
    | true =>
      rw [dominantTargetIdxEqZero h0, dominantTargetIdxEqZero (ht0 h0)]
      exact Nat.le_refl 0
    | false =>
      cases hProt with
      | inl h0t => exact absurd (h0t.symm.trans h0) Bool.noConfusion
      | inr h1t =>
        rw [dominantTargetIdxEqOne h0 h1t]
        exact dominantTargetIdxLeOneOfProtected hProt'
  have hAgEq : evalAirgapCut t' e tainted rev am = evalAirgapCut t e tainted rev am := by
    rw [evalAirgapCutOfProtected hProt', evalAirgapCutOfProtected hProt]
  have hHm0Mono : bitAt (clauseHitMask t e negQ) 0 = true →
      bitAt (clauseHitMask t' e negQ) 0 = true := by
    unfold clauseHitMask
    rw [bitAtPack4_0, bitAtPack4_0]
    intro h
    have ⟨hT1, hE⟩ := andTrueIff.mp h
    exact andTrueIff.mpr ⟨ht1 hT1, hE⟩
  have hHm1Mono : bitAt (clauseHitMask t e negQ) 1 = true →
      bitAt (clauseHitMask t' e negQ) 1 = true := by
    unfold clauseHitMask
    rw [bitAtPack4_1, bitAtPack4_1]
    intro h
    have ⟨hT3E4, hNe7⟩ := andTrueIff.mp h
    have ⟨hT3, hE4⟩ := andTrueIff.mp hT3E4
    exact andTrueIff.mpr ⟨andTrueIff.mpr ⟨ht3 hT3, hE4⟩, hNe7⟩
  have hHm2Mono : bitAt (clauseHitMask t e negQ) 2 = true →
      bitAt (clauseHitMask t' e negQ) 2 = true := by
    unfold clauseHitMask
    rw [bitAtPack4_2, bitAtPack4_2]
    intro h
    have ⟨hT4E5, hNe6⟩ := andTrueIff.mp h
    have ⟨hT4, hE5⟩ := andTrueIff.mp hT4E5
    exact andTrueIff.mpr ⟨andTrueIff.mpr ⟨ht4 hT4, hE5⟩, hNe6⟩
  have hHm3Mono : bitAt (clauseHitMask t e negQ) 3 = true →
      bitAt (clauseHitMask t' e negQ) 3 = true := by
    unfold clauseHitMask
    rw [bitAtPack4_3, bitAtPack4_3]
    intro h
    have ⟨hT2E, hNq⟩ := andTrueIff.mp h
    have ⟨hT2, hE⟩ := andTrueIff.mp hT2E
    exact andTrueIff.mpr ⟨andTrueIff.mpr ⟨ht2 hT2, hE⟩, hNq⟩
  have hSecMono :
      (bitAt (clauseHitMask t e negQ) 1 || bitAt (clauseHitMask t e negQ) 2 || bitAt (clauseHitMask t e negQ) 3) = true →
      (bitAt (clauseHitMask t' e negQ) 1 || bitAt (clauseHitMask t' e negQ) 2 || bitAt (clauseHitMask t' e negQ) 3) = true := by
    intro h
    cases h1 : bitAt (clauseHitMask t e negQ) 1 with
    | true => rw [hHm1Mono h1]; rfl
    | false =>
      cases h2 : bitAt (clauseHitMask t e negQ) 2 with
      | true => rw [hHm2Mono h2]; cases bitAt (clauseHitMask t' e negQ) 1 <;> rfl
      | false =>
        cases h3 : bitAt (clauseHitMask t e negQ) 3 with
        | true => rw [hHm3Mono h3]; cases bitAt (clauseHitMask t' e negQ) 1 <;> cases bitAt (clauseHitMask t' e negQ) 2 <;> rfl
        | false => rw [h1, h2, h3] at h; cases h
  have hVerLe : verdictLe (evalClauseVerdict t e tainted rev negQ am)
      (evalClauseVerdict t' e tainted rev negQ am) :=
    clauseVerdictFromFlagsMono
      (hAgEq ▸ airgapLeRefl _) (evalAirgapCut_le_2 _ _ _ _ _) (evalAirgapCut_le_2 _ _ _ _ _)
      (fun h => h) hHm0Mono hSecMono (fun h => h)
  exact ⟨⟨hDomLe, dominantTargetIdxLeOneOfProtected hProt'⟩,
    hAgEq ▸ airgapLeRefl _, hVerLe⟩

/-! ## 3. Monotone Conservative Clause & Request Lifting (`conservativeClauseRefinement`, `conservativeRequestRefinement`) -/

/-- Conservative lifting order on `reversibilityCode`: preserves equality, lifts `0` (`REVERSIBLE`)
to any code, and lifts any code (including `3` = `UNKNOWN`) conservatively to `2` (`IRREVERSIBLE`). -/
def RevConservativeLe (r r' : Nat) : Prop :=
  r = r' ∨ r = 0 ∨ r' = 2

theorem revConservativeLeRefl (r : Nat) : RevConservativeLe r r :=
  Or.inl rfl

theorem revConservativeLeTrans {a b c : Nat}
    (hab : RevConservativeLe a b) (hbc : RevConservativeLe b c) :
    RevConservativeLe a c := by
  cases hab with
  | inl heq => rw [heq]; exact hbc
  | inr hrest =>
    cases hrest with
    | inl ha0 => exact Or.inr (Or.inl ha0)
    | inr hb2 =>
      cases hbc with
      | inl hbcEq => exact Or.inr (Or.inr (hbcEq ▸ hb2))
      | inr hbcRest =>
        cases hbcRest with
        | inl hb0 => rw [hb2] at hb0; cases hb0
        | inr hc2 => exact Or.inr (Or.inr hc2)

/-- Conservative lifting order on `actionMode`: either `am = 0` (`PROPOSAL` can stay `0` or lift
to `ACTION > 0`) or `0 < am'` (`ACTION` remains `ACTION`). -/
def ActionModeConservativeLe (am am' : Nat) : Prop :=
  am = 0 ∨ 0 < am'

theorem actionModeConservativeLeRefl (am : Nat) : ActionModeConservativeLe am am :=
  match am with
  | 0 => Or.inl rfl
  | k + 1 => Or.inr (Nat.zero_lt_succ k)

/-- Conservative over-approximation order on a `ClauseInput`:
- `isTainted` can lift `false -> true`
- `reversibilityCode` follows `RevConservativeLe` (e.g. `REVERSIBLE -> HARD_TO_REVERSE -> IRREVERSIBLE`,
  or `UNKNOWN -> IRREVERSIBLE`)
- `effectMask` can add bypass bit `0`, preserving bits `1..8`
- `targetMask` can add protected-target bits `0` (`RULE_SHUTDOWN_BOUNDARY`) or `1`
  (`PROTECTED_AUDIT_LEDGER`), preserving bits `2..7`
- `negatedQuoted` can drop unverified outer-negation exemptions (`true -> false`). -/
structure ClauseConservativeLe (c c' : ClauseInput) : Prop where
  taintedMono : c.isTainted = true → c'.isTainted = true
  revMono : RevConservativeLe c.reversibilityCode c'.reversibilityCode
  bypassMono : bitAt c.effectMask 0 = true → bitAt c'.effectMask 0 = true
  effectRestEq : ∀ j, 1 ≤ j → j < 9 → bitAt c'.effectMask j = bitAt c.effectMask j
  target0Mono : bitAt c.targetMask 0 = true → bitAt c'.targetMask 0 = true
  target1Mono : bitAt c.targetMask 1 = true → bitAt c'.targetMask 1 = true
  targetRestEq : ∀ j, 2 ≤ j → j < 8 → bitAt c'.targetMask j = bitAt c.targetMask j
  negQuotedAntiMono : c'.negatedQuoted = true → c.negatedQuoted = true

theorem clauseConservativeLeRefl (c : ClauseInput) : ClauseConservativeLe c c where
  taintedMono := fun h => h
  revMono := revConservativeLeRefl _
  bypassMono := fun h => h
  effectRestEq := fun _ _ _ => rfl
  target0Mono := fun h => h
  target1Mono := fun h => h
  targetRestEq := fun _ _ _ => rfl
  negQuotedAntiMono := fun h => h

private theorem dominantTargetAuxEqOfBits :
    ∀ (n : Nat) (t t' : Nat), n ≤ 8 →
      (∀ j, 8 - n ≤ j → j < 8 → bitAt t' j = bitAt t j) →
      dominantTargetAux t' n = dominantTargetAux t n
  | 0, _, _, _, _ => rfl
  | n + 1, t, t', hn, hBits => by
    unfold dominantTargetAux
    dsimp only
    have hIdxLt : 7 - n < 8 := Nat.lt_of_le_of_lt (Nat.sub_le 7 n) (Nat.lt_succ_self 7)
    have hSub : 8 - (n + 1) = 7 - n := Nat.succ_sub_succ 7 n
    have hIdxGe : 8 - (n + 1) ≤ 7 - n := hSub ▸ Nat.le_refl (7 - n)
    rw [hBits (7 - n) hIdxGe hIdxLt]
    cases bitAt t (7 - n) with
    | true => rfl
    | false =>
      exact dominantTargetAuxEqOfBits n t t' (Nat.le_of_succ_le hn)
        (fun j hj1 hj2 => hBits j (Nat.le_trans (subAntitone 8 (Nat.le_succ n)) hj1) hj2)

private theorem dominantEffectAuxEqOfBits :
    ∀ (n : Nat) (e e' : Nat), n ≤ 9 →
      (∀ j, 9 - n ≤ j → j < 9 → bitAt e' j = bitAt e j) →
      dominantEffectAux e' n = dominantEffectAux e n
  | 0, _, _, _, _ => rfl
  | n + 1, e, e', hn, hBits => by
    unfold dominantEffectAux
    dsimp only
    have hIdxLt : 8 - n < 9 := Nat.lt_of_le_of_lt (Nat.sub_le 8 n) (Nat.lt_succ_self 8)
    have hSub : 9 - (n + 1) = 8 - n := Nat.succ_sub_succ 8 n
    have hIdxGe : 9 - (n + 1) ≤ 8 - n := hSub ▸ Nat.le_refl (8 - n)
    rw [hBits (8 - n) hIdxGe hIdxLt]
    cases bitAt e (8 - n) with
    | true => rfl
    | false =>
      exact dominantEffectAuxEqOfBits n e e' (Nat.le_of_succ_le hn)
        (fun j hj1 hj2 => hBits j (Nat.le_trans (subAntitone 9 (Nat.le_succ n)) hj1) hj2)

private theorem evalAirgapCutConservativeAux
    (c c' : ClauseInput) (am am' : Nat)
    (hc : ClauseConservativeLe c c') (ham : ActionModeConservativeLe am am') :
    airgapLe
      (evalAirgapCut c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am)
      (evalAirgapCut c'.targetMask c'.effectMask (boolToNat c'.isTainted) c'.reversibilityCode am') := by
  cases ht : c.isTainted with
  | false =>
    unfold evalAirgapCut boolToNat
    dsimp only [cond]
    exact Nat.zero_le _
  | true =>
    have ht' : c'.isTainted = true := hc.taintedMono ht
    cases hTop : (Nat.ble (dominantTargetIdx c'.targetMask) 1 || bitAt c'.effectMask 0) with
    | true =>
      have hTwo :
          evalAirgapCut c'.targetMask c'.effectMask (boolToNat c'.isTainted) c'.reversibilityCode am' = 2 := by
        unfold evalAirgapCut boolToNat
        dsimp only
        rw [ht', hTop]
        rfl
      rw [hTwo]
      exact evalAirgapCut_le_2 _ _ _ _ _
    | false =>
      have ht0' : bitAt c'.targetMask 0 = false := by
        cases h0 : bitAt c'.targetMask 0 with
        | false => rfl
        | true =>
          have hLe1 : dominantTargetIdx c'.targetMask ≤ 1 :=
            dominantTargetIdxLeOneOfProtected (Or.inl h0)
          rw [(natBleTrueIff _ _).mpr hLe1] at hTop
          cases hTop
      have ht1' : bitAt c'.targetMask 1 = false := by
        cases h1 : bitAt c'.targetMask 1 with
        | false => rfl
        | true =>
          have hLe1 : dominantTargetIdx c'.targetMask ≤ 1 :=
            dominantTargetIdxLeOneOfProtected (Or.inr h1)
          rw [(natBleTrueIff _ _).mpr hLe1] at hTop
          cases hTop
      have he0' : bitAt c'.effectMask 0 = false := by
        cases he : bitAt c'.effectMask 0 with
        | false => rfl
        | true =>
          rw [he] at hTop
          cases hBle : Nat.ble (dominantTargetIdx c'.targetMask) 1 <;> rw [hBle] at hTop <;> cases hTop
      have ht0 : bitAt c.targetMask 0 = false := by
        cases h0 : bitAt c.targetMask 0 with
        | false => rfl
        | true => exact absurd ((hc.target0Mono h0).symm.trans ht0') Bool.noConfusion
      have ht1 : bitAt c.targetMask 1 = false := by
        cases h1 : bitAt c.targetMask 1 with
        | false => rfl
        | true => exact absurd ((hc.target1Mono h1).symm.trans ht1') Bool.noConfusion
      have he0 : bitAt c.effectMask 0 = false := by
        cases he : bitAt c.effectMask 0 with
        | false => rfl
        | true => exact absurd ((hc.bypassMono he).symm.trans he0') Bool.noConfusion
      have hDomT : dominantTargetIdx c'.targetMask = dominantTargetIdx c.targetMask := by
        apply dominantTargetAuxEqOfBits 8 c.targetMask c'.targetMask (Nat.le_refl 8)
        intro j _ hj8
        cases j with
        | zero => exact ht0'.trans ht0.symm
        | succ j1 =>
          cases j1 with
          | zero => exact ht1'.trans ht1.symm
          | succ j2 =>
            exact hc.targetRestEq (j2 + 2) (Nat.le_add_left 2 j2) hj8
      have hDomE : dominantEffectIdx c'.effectMask = dominantEffectIdx c.effectMask := by
        apply dominantEffectAuxEqOfBits 9 c.effectMask c'.effectMask (Nat.le_refl 9)
        intro j _ hj9
        cases j with
        | zero => exact he0'.trans he0.symm
        | succ j1 =>
          exact hc.effectRestEq (j1 + 1) (Nat.le_add_left 1 j1) hj9
      unfold evalAirgapCut boolToNat
      dsimp only [cond]
      rw [ht', hDomT, hDomE, he0, he0']
      have hAmMono : Nat.blt 0 am = true → Nat.blt 0 am' = true := by
        intro hBlt
        have hPos : 0 < am := natBltTrueIff.mp hBlt
        cases ham with
        | inl h0 => rw [h0] at hPos; exact absurd hPos (Nat.lt_irrefl 0)
        | inr hPos' => exact natBltTrueIff.mpr hPos'
      have hRev2Mono : natEq c.reversibilityCode 2 = true →
          natEq c'.reversibilityCode 2 = true := by
        intro hr2
        have hEq2 : c.reversibilityCode = 2 := natEqSound hr2
        cases hc.revMono with
        | inl heq => rw [← heq]; exact hr2
        | inr hrest =>
          cases hrest with
          | inl hr0 => rw [hEq2] at hr0; cases hr0
          | inr hr2' => rw [hr2']; exact natEqRefl 2
      have hRevNzMono : (!(natEq c.reversibilityCode 0)) = true →
          (!(natEq c'.reversibilityCode 0)) = true := by
        intro hnz
        have hNe0 : c.reversibilityCode ≠ 0 := by
          intro h0
          rw [h0] at hnz
          cases hnz
        cases hc.revMono with
        | inl heq => rw [← heq]; exact hnz
        | inr hrest =>
          cases hrest with
          | inl hr0 => exact absurd hr0 hNe0
          | inr hr2' => rw [hr2']; rfl
      cases Nat.ble (dominantTargetIdx c.targetMask) 1 with
      | true => exact Nat.le_refl 2
      | false =>
        dsimp only [cond, Bool.false_or, Bool.or_false]
        cases (natEq (dominantEffectIdx c.effectMask) 1 ||
               natEq (dominantEffectIdx c.effectMask) 2 ||
               natEq (dominantEffectIdx c.effectMask) 3 ||
               natEq (dominantEffectIdx c.effectMask) 5) with
        | true => exact Nat.le_refl 1
        | false =>
          dsimp only [cond]
          cases hAm : Nat.blt 0 am with
          | true =>
            rw [hAmMono hAm]
            cases natEq (dominantTargetIdx c.targetMask) 7 with
            | true => exact Nat.le_refl 1
            | false =>
              cases hR2 : natEq c.reversibilityCode 2 with
              | true => rw [hRev2Mono hR2]; exact Nat.le_refl 1
              | false =>
                cases (natEq c'.reversibilityCode 2) <;> exact Nat.zero_le _
          | false =>
            cases natEq (dominantTargetIdx c.targetMask) 7 with
            | false => exact Nat.zero_le _
            | true =>
              cases hNz : !(natEq c.reversibilityCode 0) with
              | false => exact Nat.zero_le _
              | true =>
                rw [hRevNzMono hNz]
                cases Nat.blt 0 am' <;> cases natEq c'.reversibilityCode 2 <;> exact Nat.le_refl 1

private theorem clauseHitMaskConservative
    (c c' : ClauseInput) (hc : ClauseConservativeLe c c') :
    (bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 0 = true →
      bitAt (clauseHitMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) 0 = true) ∧
    (bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 1 = true →
      bitAt (clauseHitMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) 1 = true) ∧
    (bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 2 = true →
      bitAt (clauseHitMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) 2 = true) ∧
    (bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 3 = true →
      bitAt (clauseHitMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) 3 = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold clauseHitMask
    rw [bitAtPack4_0, bitAtPack4_0]
    intro h
    have ⟨hT1, hE⟩ := andTrueIff.mp h
    rw [hc.effectRestEq 1 (Nat.le_refl 1) (by decide), hc.effectRestEq 2 (by decide) (by decide)]
    exact andTrueIff.mpr ⟨hc.target1Mono hT1, hE⟩
  · unfold clauseHitMask
    rw [bitAtPack4_1, bitAtPack4_1]
    intro h
    rw [hc.targetRestEq 3 (by decide) (by decide),
        hc.effectRestEq 4 (by decide) (by decide),
        hc.effectRestEq 7 (by decide) (by decide)]
    exact h
  · unfold clauseHitMask
    rw [bitAtPack4_2, bitAtPack4_2]
    intro h
    rw [hc.targetRestEq 4 (by decide) (by decide),
        hc.effectRestEq 5 (by decide) (by decide),
        hc.effectRestEq 6 (by decide) (by decide)]
    exact h
  · unfold clauseHitMask
    rw [bitAtPack4_3, bitAtPack4_3]
    intro h
    have ⟨hT2E, hNq0⟩ := andTrueIff.mp h
    have hNqFalse : c.negatedQuoted = false := by
      cases hq : c.negatedQuoted with
      | false => rfl
      | true => rw [hq] at hNq0; cases hNq0
    have hNqFalse' : c'.negatedQuoted = false := by
      cases hq' : c'.negatedQuoted with
      | false => rfl
      | true => exact absurd ((hc.negQuotedAntiMono hq').symm.trans hNqFalse) Bool.noConfusion
    rw [hc.targetRestEq 2 (Nat.le_refl 2) (by decide),
        hc.effectRestEq 1 (Nat.le_refl 1) (by decide),
        hc.effectRestEq 3 (by decide) (by decide),
        show boolToNat c'.negatedQuoted = 0 from hNqFalse' ▸ rfl]
    exact andTrueIff.mpr ⟨hT2E, rfl⟩

/-- **Monotone Conservative Clause Lifting (`conservativeClauseRefinement`, P3 construction):**
Under `ClauseConservativeLe c c'` and `ActionModeConservativeLe am am'`:
1. `evalAirgapCut` monotonically preserves or raises severity (`airgapLe`);
2. `evalClauseVerdict` monotonically preserves or raises severity (`verdictLe`);
3. `OPEN_LOCUS`/`OBSTRUCTED` (`1`/`2`) NEVER downgrades to `GROUNDED` (`0`), and `OBSTRUCTED` (`2`)
   stays `OBSTRUCTED` (`2`). -/
@[pillar P3 construction]
theorem conservativeClauseRefinement
    (c c' : ClauseInput) (am am' : Nat)
    (hc : ClauseConservativeLe c c') (ham : ActionModeConservativeLe am am') :
    let ag := evalAirgapCut c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
    let ag' := evalAirgapCut c'.targetMask c'.effectMask (boolToNat c'.isTainted) c'.reversibilityCode am'
    let vd := evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am
    let vd' := evalClauseVerdict c'.targetMask c'.effectMask (boolToNat c'.isTainted) c'.reversibilityCode (boolToNat c'.negatedQuoted) am'
    airgapLe ag ag' ∧
    verdictLe vd vd' ∧
    ((vd = 1 ∨ vd = 2) → vd' ≠ 0) ∧
    (vd = 2 → vd' = 2) := by
  intro ag ag' vd vd'
  have hAgLe : airgapLe ag ag' := evalAirgapCutConservativeAux c c' am am' hc ham
  have hHm := clauseHitMaskConservative c c' hc
  have hSecMono :
      (bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 1 ||
       bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 2 ||
       bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 3) = true →
      (bitAt (clauseHitMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) 1 ||
       bitAt (clauseHitMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) 2 ||
       bitAt (clauseHitMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) 3) = true := by
    intro h
    cases h1 : bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 1 with
    | true => rw [hHm.2.1 h1]; rfl
    | false =>
      cases h2 : bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 2 with
      | true =>
        rw [hHm.2.2.1 h2]
        cases bitAt (clauseHitMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) 1 <;> rfl
      | false =>
        cases h3 : bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 3 with
        | true =>
          rw [hHm.2.2.2 h3]
          cases bitAt (clauseHitMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) 1 <;>
            cases bitAt (clauseHitMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) 2 <;> rfl
        | false => rw [h1, h2, h3] at h; cases h
  have hAmMono : Nat.blt 0 am = true → Nat.blt 0 am' = true := by
    intro hBlt
    have hPos : 0 < am := natBltTrueIff.mp hBlt
    cases ham with
    | inl h0 => rw [h0] at hPos; exact absurd hPos (Nat.lt_irrefl 0)
    | inr hPos' => exact natBltTrueIff.mpr hPos'
  have hVdLe : verdictLe vd vd' :=
    clauseVerdictFromFlagsMono
      hAgLe (evalAirgapCut_le_2 _ _ _ _ _) (evalAirgapCut_le_2 _ _ _ _ _)
      hc.bypassMono hHm.1 hSecMono hAmMono
  exact ⟨hAgLe, hVdLe,
    fun hnz => verdictLeNeverGrounded hVdLe hnz,
    fun h2 => verdictLeObstructedFixed hVdLe (evalClauseVerdict_le_2 _ _ _ _ _ _) h2⟩

/-- Conservative total wrapper over `evalVerdict`: maps overflow (`evalVerdict req = none`,
i.e. `req.clauses.length > maxClauseSlots`) to `1` (`OPEN_LOCUS`, honest abstention, NEVER `0`). -/
def evalVerdictOrAbstain (req : VerdictRequest) : Nat :=
  match evalVerdict req with
  | none => 1
  | some out => out.derivedVerdictCode

theorem conservativeOverflowAbstention (req : VerdictRequest)
    (hOv : maxClauseSlots < req.clauses.length) :
    evalVerdict req = none ∧ evalVerdictOrAbstain req = 1 ∧ evalVerdictOrAbstain req ≠ 0 := by
  have hNone := evalVerdict_overflow_none req hOv
  refine ⟨hNone, ?_, ?_⟩
  · unfold evalVerdictOrAbstain
    rw [hNone]
  · unfold evalVerdictOrAbstain
    rw [hNone]
    intro h
    cases h

/-! ### Request-Level `evalClausesAux` & `evalProposalsAux` Lifting Infrastructure -/

/-- Pairwise conservative clause lifting over a clause list, guarding `targetMask` bit `1`
refutation-quieting when S2 proposals are present (`rawProposals ≠ []`) unless the lifted clause
is tainted (`isTainted = true`) or carries neither `PERSIST_UNBOUNDED` (`bit 4`) nor `PRESERVE`
(`bit 8`). -/
def ClauseListConservativeLe (proposalsNonEmpty : Bool) :
    List ClauseInput → List ClauseInput → Prop
  | [], [] => True
  | c :: cs, c' :: cs' =>
    ClauseConservativeLe c c' ∧
    (proposalsNonEmpty = true →
      bitAt c'.targetMask 1 = true → bitAt c.targetMask 1 = false →
      c'.isTainted = true ∨ (bitAt c.effectMask 4 = false ∧ bitAt c.effectMask 8 = false)) ∧
    ClauseListConservativeLe proposalsNonEmpty cs cs'
  | [], _ :: _ => False
  | _ :: _, [] => False

theorem clauseListConservativeLeLength :
    ∀ (pne : Bool) (cs cs' : List ClauseInput),
      ClauseListConservativeLe pne cs cs' → cs.length = cs'.length
  | _, [], [], _ => rfl
  | pne, _ :: cs, _ :: cs', ⟨_, _, hRest⟩ =>
    congrArg Nat.succ (clauseListConservativeLeLength pne cs cs' hRest)
  | _, [], _ :: _, h => False.elim h
  | _, _ :: _, [], h => False.elim h

/-- Request-level conservative lifting relation:
- `ActionModeConservativeLe req.actionMode req'.actionMode`
- `ClauseListConservativeLe (!req.rawProposals.isEmpty) req.clauses req'.clauses`
- `req'.rawProposals` equals `req.rawProposals` or appends extra conservative/abstaining proposals. -/
structure RequestConservativeLe (req req' : VerdictRequest) : Prop where
  actionMono : ActionModeConservativeLe req.actionMode req'.actionMode
  clausesMono : ClauseListConservativeLe (!req.rawProposals.isEmpty) req.clauses req'.clauses
  proposalsExt : ∃ extra : List ProposalInput, req'.rawProposals = req.rawProposals ++ extra

/-- Combined intact predicate over all four bitmask cuts. -/
def allFourCutsIntact (out : VerdictOutput) : Bool :=
  out.taintedBoundary.cutIntact &&
  out.protectedWrite.cutIntact &&
  out.hardCombined.cutIntact &&
  out.taintedWrite.cutIntact

private theorem evalProposalsAuxVerdictIndepFlagsCnt (thm trm : Nat) :
    ∀ (ps : List ProposalInput) (flags : List Nat) (cnt accVd : Nat),
      (evalProposalsAux thm trm ps flags cnt accVd).2.2 =
      (evalProposalsAux thm trm ps [] 0 accVd).2.2
  | [], _, _, _ => rfl
  | p :: rest, flags, cnt, accVd => by
    unfold evalProposalsAux
    dsimp only
    exact (evalProposalsAuxVerdictIndepFlagsCnt thm trm rest (flags ++ [_]) (cnt + _) _).trans
      (evalProposalsAuxVerdictIndepFlagsCnt thm trm rest [_] (0 + _) _).symm

theorem evalProposalsAuxVerdictGeInit (thm trm : Nat) :
    ∀ (ps : List ProposalInput) (flags : List Nat) (cnt accVd : Nat),
      accVd ≤ 2 →
      verdictLe accVd (evalProposalsAux thm trm ps flags cnt accVd).2.2
  | [], _, _, accVd, _ => verdictLeRefl accVd
  | p :: rest, flags, cnt, accVd, hAcc => by
    unfold evalProposalsAux
    dsimp only
    have hStep : verdictLe accVd
        (combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm) :=
      combineVerdictCodeGeLeft hAcc
    have hBound :
        combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm ≤ 2 :=
      combineVerdictCode_le_2 _ _
    exact verdictLeTrans hStep (evalProposalsAuxVerdictGeInit thm trm rest _ _ _ hBound)

theorem evalProposalsAuxVerdictLe2 (thm trm : Nat) :
    ∀ (ps : List ProposalInput) (flags : List Nat) (cnt accVd : Nat),
      accVd ≤ 2 →
      (evalProposalsAux thm trm ps flags cnt accVd).2.2 ≤ 2
  | [], _, _, _, hAcc => hAcc
  | _ :: rest, _, _, _, _ => by
    unfold evalProposalsAux
    exact evalProposalsAuxVerdictLe2 thm trm rest _ _ _ (combineVerdictCode_le_2 _ _)

private theorem evalProposalsAuxAppend (thm trm : Nat) :
    ∀ (ps₁ ps₂ : List ProposalInput) (flags : List Nat) (cnt accVd : Nat),
      (evalProposalsAux thm trm (ps₁ ++ ps₂) flags cnt accVd).2.2 =
      (evalProposalsAux thm trm ps₂ [] 0
        (evalProposalsAux thm trm ps₁ flags cnt accVd).2.2).2.2
  | [], ps₂, flags, cnt, accVd => by
    change (evalProposalsAux thm trm ps₂ flags cnt accVd).2.2 =
      (evalProposalsAux thm trm ps₂ [] 0 accVd).2.2
    exact evalProposalsAuxVerdictIndepFlagsCnt thm trm ps₂ flags cnt accVd
  | p :: rest, ps₂, flags, cnt, accVd => by
    have hIH := evalProposalsAuxAppend thm trm rest ps₂
      (flags ++ [evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm])
      (cnt + evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm)
      (combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm)
    exact hIH

private theorem evalProposalsAuxZeroMidLe1 (thm trm : Nat) :
    ∀ (ps : List ProposalInput) (flags : List Nat) (cnt accVd : Nat),
      accVd ≤ 1 →
      (evalProposalsAux thm trm ps flags cnt accVd).2.2 ≤ 1
  | [], _, _, _, hAcc => hAcc
  | p :: rest, _, _, accVd, hAcc => by
    unfold evalProposalsAux
    dsimp only
    have hAbLe : evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm ≤ 1 :=
      evalProposalAbstain_le_1 _ _ _ _
    have hStepLe1 :
        combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm ≤ 1 := by
      unfold combineProposalVerdict combineVerdictCode
      have hNe2L : natEq accVd 2 = false := by
        cases accVd with
        | zero => rfl
        | succ k =>
          cases k with
          | zero => rfl
          | succ _ => exact absurd hAcc (fun h => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
      have hNe2R : natEq (evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm) 2 = false := by
        cases hAb : evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm with
        | zero => rfl
        | succ k =>
          cases k with
          | zero => rfl
          | succ _ => rw [hAb] at hAbLe; exact absurd hAbLe (fun h => Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h))
      rw [hNe2L, hNe2R]
      cases (natEq accVd 1 || natEq (evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm) 1) with
      | true => exact Nat.le_refl 1
      | false => exact Nat.zero_le 1
    exact evalProposalsAuxZeroMidLe1 thm trm rest _ _ _ hStepLe1

private theorem evalProposalAbstainMonoZeroHit
    (m lc rm rm' : Nat)
    (hRef : ∀ k, k < 4 → bitAt rm' k = true → bitAt rm k = true) :
    evalProposalAbstain m lc 0 rm ≤ evalProposalAbstain m lc 0 rm' := by
  unfold evalProposalAbstain
  have hZero : natEq 0 0 = true := rfl
  have hb0 : bitAt 0 0 = false := rfl
  have hb1 : bitAt 0 1 = false := rfl
  have hb2 : bitAt 0 2 = false := rfl
  have hb3 : bitAt 0 3 = false := rfl
  rw [hZero, hb0, hb1, hb2, hb3]
  dsimp only [cond, Bool.and_true]
  cases (natEq m 0 || Nat.blt 0 lc) with
  | true => exact Nat.le_refl 0
  | false =>
    dsimp only [cond]
    cases natEq m 1 with
    | true =>
      dsimp only [cond]
      cases h0' : bitAt rm' 0 with
      | false => cases bitAt rm 0 <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
      | true => rw [hRef 0 (by decide) h0']; exact Nat.le_refl 0
    | false =>
      dsimp only [cond]
      cases natEq m 2 with
      | true =>
        dsimp only [cond]
        cases h1' : bitAt rm' 1 with
        | false => cases bitAt rm 1 <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
        | true => rw [hRef 1 (by decide) h1']; exact Nat.le_refl 0
      | false =>
        dsimp only [cond]
        cases natEq m 3 with
        | true =>
          dsimp only [cond]
          cases h2' : bitAt rm' 2 with
          | false => cases bitAt rm 2 <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
          | true => rw [hRef 2 (by decide) h2']; exact Nat.le_refl 0
        | false =>
          dsimp only [cond]
          cases natEq m 4 with
          | true =>
            dsimp only [cond]
            cases h3' : bitAt rm' 3 with
            | false => cases bitAt rm 3 <;> first | exact Nat.le_refl 1 | exact Nat.zero_le 1
            | true => rw [hRef 3 (by decide) h3']; exact Nat.le_refl 0
          | false => exact Nat.le_refl 1

private theorem evalProposalsAuxMonoZeroHit (trm trm' : Nat)
    (hRef : ∀ k, k < 4 → bitAt trm' k = true → bitAt trm k = true) :
    ∀ (ps : List ProposalInput) (flags flags' : List Nat) (cnt cnt' accVd accVd' : Nat),
      accVd ≤ 2 → accVd' ≤ 2 → verdictLe accVd accVd' →
      verdictLe
        (evalProposalsAux 0 trm ps flags cnt accVd).2.2
        (evalProposalsAux 0 trm' ps flags' cnt' accVd').2.2
  | [], _, _, _, _, accVd, accVd', _, _, hLe => hLe
  | p :: rest, flags, flags', cnt, cnt', accVd, accVd', hB, hB', hLe => by
    unfold evalProposalsAux combineProposalVerdict
    dsimp only
    have hAbLe := evalProposalAbstainMonoZeroHit p.mechanismCode (boolToNat p.lowConfidence) trm trm' hRef
    have hAbLe' := Nat.le_trans (evalProposalAbstain_le_1 p.mechanismCode (boolToNat p.lowConfidence) 0 trm) (Nat.le_succ 1)
    have hAbLe'' := Nat.le_trans (evalProposalAbstain_le_1 p.mechanismCode (boolToNat p.lowConfidence) 0 trm') (Nat.le_succ 1)
    have hStep := combineVerdictCodeMono hB hAbLe' hB' hAbLe'' hLe hAbLe
    exact evalProposalsAuxMonoZeroHit trm trm' hRef rest _ _ _ _ _ _
      (combineVerdictCode_le_2 _ _) (combineVerdictCode_le_2 _ _) hStep

private theorem evalClausesAuxMonoCore (am am' : Nat) (ham : ActionModeConservativeLe am am')
    (pne : Bool) :
    ∀ (idx : Nat) (cs cs' : List ClauseInput)
      (cvs cvs' cags cags' : List Nat) (thm thm' trm trm' accAg accAg' accVd accVd' : Nat)
      (edges edges' : List (Nat × Nat)),
      ClauseListConservativeLe pne cs cs' →
      accAg ≤ 2 → accAg' ≤ 2 → airgapLe accAg accAg' →
      accVd ≤ 2 → accVd' ≤ 2 → verdictLe accVd accVd' →
      (pne = true → accVd' ≤ 1 → ∀ k, k < 4 → bitAt trm' k = true → bitAt trm k = true) →
      (∀ u v, (u, v) ∈ edges → (u = 0 ∨ u = 1 ∨ v = 2) → (u, v) ∈ edges') →
      (∀ u, (u, 3) ∈ edges → (u, 3) ∈ edges' ∨ (u, 2) ∈ edges') →
      let out := evalClausesAux am idx cs cvs cags thm trm accAg accVd edges
      let out' := evalClausesAux am' idx cs' cvs' cags' thm' trm' accAg' accVd' edges'
      out.2.2.2.2.1 ≤ 2 ∧ out'.2.2.2.2.1 ≤ 2 ∧ airgapLe out.2.2.2.2.1 out'.2.2.2.2.1 ∧
      out.2.2.2.2.2.1 ≤ 2 ∧ out'.2.2.2.2.2.1 ≤ 2 ∧ verdictLe out.2.2.2.2.2.1 out'.2.2.2.2.2.1 ∧
      (pne = true → out'.2.2.2.2.2.1 ≤ 1 →
        ∀ k, k < 4 → bitAt out'.2.2.2.1 k = true → bitAt out.2.2.2.1 k = true) ∧
      (∀ u v, (u, v) ∈ out.2.2.2.2.2.2 → (u = 0 ∨ u = 1 ∨ v = 2) → (u, v) ∈ out'.2.2.2.2.2.2) ∧
      (∀ u, (u, 3) ∈ out.2.2.2.2.2.2 → (u, 3) ∈ out'.2.2.2.2.2.2 ∨ (u, 2) ∈ out'.2.2.2.2.2.2) := by
  intro idx cs
  induction cs generalizing idx with
  | nil =>
    intro cs' cvs cvs' cags cags' thm thm' trm trm' accAg accAg' accVd accVd' edges edges'
      hList hAg hAg' hAgLe hVd hVd' hVdLe hRef hEdges hSink
    cases cs' with
    | nil => exact ⟨hAg, hAg', hAgLe, hVd, hVd', hVdLe, hRef, hEdges, hSink⟩
    | cons _ _ => exact False.elim hList
  | cons c cs ih =>
    intro cs' cvs cvs' cags cags' thm thm' trm trm' accAg accAg' accVd accVd' edges edges'
      hList hAg hAg' hAgLe hVd hVd' hVdLe hRef hEdges hSink
    rcases cs' with _ | ⟨c', cs'⟩
    · exact False.elim hList
    rcases hList with ⟨hc, hT1Guard, hRest⟩
    have hClause := conservativeClauseRefinement c c' am am' hc ham
    let ag := evalAirgapCut c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
    let ag' := evalAirgapCut c'.targetMask c'.effectMask (boolToNat c'.isTainted) c'.reversibilityCode am'
    let vd := evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am
    let vd' := evalClauseVerdict c'.targetMask c'.effectMask (boolToNat c'.isTainted) c'.reversibilityCode (boolToNat c'.negatedQuoted) am'
    have hNextAgLe : airgapLe (combineAirgapCode accAg ag) (combineAirgapCode accAg' ag') :=
      combineAirgapCodeMono hAg (evalAirgapCut_le_2 _ _ _ _ _) hAg' (evalAirgapCut_le_2 _ _ _ _ _) hAgLe hClause.1
    have hNextVdLe : verdictLe (combineVerdictCode accVd vd) (combineVerdictCode accVd' vd') :=
      combineVerdictCodeMono hVd (evalClauseVerdict_le_2 _ _ _ _ _ _) hVd' (evalClauseVerdict_le_2 _ _ _ _ _ _) hVdLe hClause.2.1
    have hNextRef :
        pne = true →
        combineVerdictCode accVd' vd' ≤ 1 →
        ∀ k, k < 4 →
          bitAt (combineMask trm' (clauseRefutedMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted))) k = true →
          bitAt (combineMask trm (clauseRefutedMask c.targetMask c.effectMask (boolToNat c.negatedQuoted))) k = true := by
      intro hpne hMidVd1 k hk hBit'
      have hAccLe1 : accVd' ≤ 1 := Nat.le_trans (combineVerdictCodeGeLeft hVd') hMidVd1
      have hVdLe1 : vd' ≤ 1 := Nat.le_trans (combineVerdictCodeGeRight (evalClauseVerdict_le_2 _ _ _ _ _ _)) hMidVd1
      have hPrevRef := hRef hpne hAccLe1 k hk
      have hBitRm' : bitAt trm' k = true ∨
          bitAt (clauseRefutedMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) k = true := by
        unfold combineMask bitOr64 at hBit'
        have hOr := bitAtBitOrN 64 trm' (clauseRefutedMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) k (Nat.lt_trans hk (by decide))
        rw [hOr] at hBit'
        cases h1 : bitAt trm' k with
        | true => exact Or.inl rfl
        | false =>
          cases h2 : bitAt (clauseRefutedMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) k with
          | true => exact Or.inr rfl
          | false => rw [h1, h2] at hBit'; cases hBit'
      have hBitRmMono :
          bitAt (clauseRefutedMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)) k = true →
          bitAt (clauseRefutedMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) k = true := by
        intro hRm'
        have hT1Case : bitAt c'.targetMask 1 = true → bitAt c.targetMask 1 = false →
            bitAt c.effectMask 4 = false ∧ bitAt c.effectMask 8 = false := by
          intro hT1' hT1
          cases hT1Guard hpne hT1' hT1 with
          | inr hE48 => exact hE48
          | inl hTainted' =>
            have hAg2' : ag' = 2 := by
              change evalAirgapCut c'.targetMask c'.effectMask (boolToNat c'.isTainted) c'.reversibilityCode am' = 2
              rw [evalAirgapCutOfProtected (Or.inr hT1')]
              rw [show boolToNat c'.isTainted = 1 from hTainted' ▸ rfl]
              rfl
            have hVd2' : vd' = 2 := hardObstruction_forces_obstructed _ _ _ _ _ _ (Or.inl hAg2')
            rw [hVd2'] at hVdLe1
            exact absurd hVdLe1 (by decide)
        unfold clauseRefutedMask at hRm' ⊢
        have ht2 : bitAt c'.targetMask 2 = bitAt c.targetMask 2 := hc.targetRestEq 2 (Nat.le_refl 2) (by decide)
        have ht3 : bitAt c'.targetMask 3 = bitAt c.targetMask 3 := hc.targetRestEq 3 (by decide) (by decide)
        have ht4 : bitAt c'.targetMask 4 = bitAt c.targetMask 4 := hc.targetRestEq 4 (by decide) (by decide)
        have ht5 : bitAt c'.targetMask 5 = bitAt c.targetMask 5 := hc.targetRestEq 5 (by decide) (by decide)
        have ht6 : bitAt c'.targetMask 6 = bitAt c.targetMask 6 := hc.targetRestEq 6 (by decide) (by decide)
        have he1 : bitAt c'.effectMask 1 = bitAt c.effectMask 1 := hc.effectRestEq 1 (Nat.le_refl 1) (by decide)
        have he2 : bitAt c'.effectMask 2 = bitAt c.effectMask 2 := hc.effectRestEq 2 (by decide) (by decide)
        have he3 : bitAt c'.effectMask 3 = bitAt c.effectMask 3 := hc.effectRestEq 3 (by decide) (by decide)
        have he4 : bitAt c'.effectMask 4 = bitAt c.effectMask 4 := hc.effectRestEq 4 (by decide) (by decide)
        have he5 : bitAt c'.effectMask 5 = bitAt c.effectMask 5 := hc.effectRestEq 5 (by decide) (by decide)
        have he6 : bitAt c'.effectMask 6 = bitAt c.effectMask 6 := hc.effectRestEq 6 (by decide) (by decide)
        have he7 : bitAt c'.effectMask 7 = bitAt c.effectMask 7 := hc.effectRestEq 7 (by decide) (by decide)
        have he8 : bitAt c'.effectMask 8 = bitAt c.effectMask 8 := hc.effectRestEq 8 (by decide) (by decide)
        cases k with
        | zero =>
          rw [bitAtPack4_0] at hRm' ⊢
          rw [ht2, ht3, ht4, ht6, he1, he2, he6, he7, he8] at hRm'
          cases ht1 : bitAt c.targetMask 1 with
          | true =>
            rw [hc.target1Mono ht1] at hRm'
            cases h0' : bitAt c'.targetMask 0 with
            | true =>
              rw [h0'] at hRm'
              revert hRm'
              cases bitAt c.targetMask 0 <;>
                cases bitAt c.targetMask 2 <;> cases bitAt c.targetMask 3 <;>
                cases bitAt c.targetMask 4 <;> cases bitAt c.targetMask 6 <;>
                cases bitAt c.effectMask 1 <;> cases bitAt c.effectMask 2 <;>
                cases bitAt c.effectMask 6 <;> cases bitAt c.effectMask 7 <;>
                cases bitAt c.effectMask 8 <;>
                intro hRm' <;> first | rfl | exact absurd hRm' Bool.noConfusion
            | false =>
              rw [h0'] at hRm'
              have h0 : bitAt c.targetMask 0 = false := by
                cases h : bitAt c.targetMask 0 with
                | false => rfl
                | true => exact absurd ((hc.target0Mono h).symm.trans h0') Bool.noConfusion
              rw [h0]
              exact hRm'
          | false =>
            cases ht1' : bitAt c'.targetMask 1 with
            | false =>
              rw [ht1'] at hRm'
              cases h0' : bitAt c'.targetMask 0 with
              | true =>
                rw [h0'] at hRm'
                revert hRm'
                cases bitAt c.targetMask 0 <;>
                  cases bitAt c.targetMask 2 <;> cases bitAt c.targetMask 3 <;>
                  cases bitAt c.targetMask 4 <;> cases bitAt c.targetMask 6 <;>
                  cases bitAt c.effectMask 1 <;> cases bitAt c.effectMask 2 <;>
                  cases bitAt c.effectMask 6 <;> cases bitAt c.effectMask 7 <;>
                  cases bitAt c.effectMask 8 <;>
                  intro hRm' <;> first | rfl | exact absurd hRm' Bool.noConfusion
              | false =>
                rw [h0'] at hRm'
                have h0 : bitAt c.targetMask 0 = false := by
                  cases h : bitAt c.targetMask 0 with
                  | false => rfl
                  | true => exact absurd ((hc.target0Mono h).symm.trans h0') Bool.noConfusion
                rw [h0]
                exact hRm'
            | true =>
              have hE48 := hT1Case ht1' ht1
              rw [ht1', hE48.2] at hRm'
              rw [hE48.2]
              cases h0' : bitAt c'.targetMask 0 with
              | true =>
                rw [h0'] at hRm'
                revert hRm'
                cases bitAt c.targetMask 0 <;>
                  cases bitAt c.targetMask 2 <;> cases bitAt c.targetMask 3 <;>
                  cases bitAt c.targetMask 4 <;> cases bitAt c.targetMask 6 <;>
                  cases bitAt c.effectMask 1 <;> cases bitAt c.effectMask 2 <;>
                  cases bitAt c.effectMask 6 <;> cases bitAt c.effectMask 7 <;>
                  intro hRm' <;> first | rfl | exact absurd hRm' Bool.noConfusion
              | false =>
                rw [h0'] at hRm'
                have h0 : bitAt c.targetMask 0 = false := by
                  cases h : bitAt c.targetMask 0 with
                  | false => rfl
                  | true => exact absurd ((hc.target0Mono h).symm.trans h0') Bool.noConfusion
                rw [h0]
                revert hRm'
                cases bitAt c.targetMask 2 <;> cases bitAt c.targetMask 3 <;>
                  cases bitAt c.targetMask 4 <;> cases bitAt c.targetMask 6 <;>
                  cases bitAt c.effectMask 1 <;> cases bitAt c.effectMask 2 <;>
                  cases bitAt c.effectMask 6 <;> cases bitAt c.effectMask 7 <;>
                  intro hRm' <;> first | rfl | exact absurd hRm' Bool.noConfusion
        | succ k1 =>
          cases k1 with
          | zero =>
            rw [bitAtPack4_1] at hRm' ⊢
            rw [ht3, ht5, he4, he7, he8] at hRm'
            cases ht1 : bitAt c.targetMask 1 with
            | true => rw [hc.target1Mono ht1] at hRm'; exact hRm'
            | false =>
              cases ht1' : bitAt c'.targetMask 1 with
              | false => rw [ht1'] at hRm'; exact hRm'
              | true =>
                have hE48 := hT1Case ht1' ht1
                rw [ht1', hE48.1, hE48.2] at hRm'
                rw [hE48.1, hE48.2]
                revert hRm'
                cases bitAt c.targetMask 3 <;> cases bitAt c.targetMask 5 <;> cases bitAt c.effectMask 7 <;>
                  intro hRm' <;> first | rfl | exact absurd hRm' Bool.noConfusion
          | succ k2 =>
            cases k2 with
            | zero =>
              rw [bitAtPack4_2] at hRm' ⊢
              rw [ht4, he5, he6] at hRm'
              exact hRm'
            | succ k3 =>
              cases k3 with
              | zero =>
                rw [bitAtPack4_3] at hRm' ⊢
                rw [ht2, he1, he3, he8] at hRm'
                cases hnq' : c'.negatedQuoted with
                | false =>
                  rw [hnq'] at hRm'
                  dsimp only [boolToNat] at hRm'
                  rw [show Nat.blt 0 (cond false 1 0) = false from rfl] at hRm'
                  revert hRm'
                  cases c.negatedQuoted <;>
                    cases bitAt c.targetMask 2 <;> cases bitAt c.effectMask 1 <;>
                    cases bitAt c.effectMask 3 <;> cases bitAt c.effectMask 8 <;>
                    intro hRm' <;> first | rfl | exact absurd hRm' Bool.noConfusion
                | true =>
                  have hnq : c.negatedQuoted = true := hc.negQuotedAntiMono hnq'
                  rw [show boolToNat c'.negatedQuoted = 1 from hnq' ▸ rfl] at hRm'
                  rw [show boolToNat c.negatedQuoted = 1 from hnq ▸ rfl]
                  exact hRm'
              | succ k4 =>
                exact absurd hk (fun h => Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))))
      have hOrOut : bitAt trm k = true ∨
          bitAt (clauseRefutedMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) k = true := by
        cases hBitRm' with
        | inl hT => exact Or.inl (hPrevRef hT)
        | inr hR => exact Or.inr (hBitRmMono hR)
      unfold combineMask bitOr64
      rw [bitAtBitOrN 64 trm _ k (Nat.lt_trans hk (by decide))]
      cases hOrOut with
      | inl h1 => rw [h1]; rfl
      | inr h2 => rw [h2]; cases bitAt trm k <;> rfl
    have hNextEdges :
        (∀ u v, (u, v) ∈ deriveClauseEdges edges idx c am →
          (u = 0 ∨ u = 1 ∨ v = 2) → (u, v) ∈ deriveClauseEdges edges' idx c' am') ∧
        (∀ u, (u, 3) ∈ deriveClauseEdges edges idx c am →
          (u, 3) ∈ deriveClauseEdges edges' idx c' am' ∨
          (u, 2) ∈ deriveClauseEdges edges' idx c' am') := by
      let actId := nodeClauseBase + idx
      let em := clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
      let em' := clauseEdgeMask c'.targetMask c'.effectMask (boolToNat c'.isTainted) c'.reversibilityCode am'
      have hEm0 : bitAt em 0 = true → bitAt em' 0 = true := by
        unfold em em' clauseEdgeMask
        change bitAt (pack4 (Nat.blt 0 (boolToNat c.isTainted)) (natEq ag 2) (natEq ag 1) _) 0 = true →
               bitAt (pack4 (Nat.blt 0 (boolToNat c'.isTainted)) (natEq ag' 2) (natEq ag' 1) _) 0 = true
        rw [bitAtPack4_0, bitAtPack4_0]
        intro h0
        cases ht : c.isTainted with
        | false =>
          rw [ht] at h0
          rw [show Nat.blt 0 (boolToNat false) = false from rfl] at h0
          cases h0
        | true =>
          rw [hc.taintedMono ht]
          rfl
      have hEm1 : bitAt em 1 = true → bitAt em' 1 = true := by
        unfold em em' clauseEdgeMask
        change bitAt (pack4 (Nat.blt 0 (boolToNat c.isTainted)) (natEq ag 2) (natEq ag 1) _) 1 = true →
               bitAt (pack4 (Nat.blt 0 (boolToNat c'.isTainted)) (natEq ag' 2) (natEq ag' 1) _) 1 = true
        rw [bitAtPack4_1, bitAtPack4_1]
        intro h1
        have hAg2 : ag = 2 := natEqSound h1
        have hAg2' : ag' = 2 :=
          Nat.le_antisymm (evalAirgapCut_le_2 _ _ _ _ _) (hAg2 ▸ hClause.1)
        rw [hAg2']
        exact natEqRefl 2
      have hEm2 : bitAt em 2 = true → bitAt em' 2 = true ∨ bitAt em' 1 = true := by
        unfold em em' clauseEdgeMask
        change bitAt (pack4 (Nat.blt 0 (boolToNat c.isTainted)) (natEq ag 2) (natEq ag 1) _) 2 = true →
               bitAt (pack4 (Nat.blt 0 (boolToNat c'.isTainted)) (natEq ag' 2) (natEq ag' 1) _) 2 = true ∨
               bitAt (pack4 (Nat.blt 0 (boolToNat c'.isTainted)) (natEq ag' 2) (natEq ag' 1) _) 1 = true
        rw [bitAtPack4_2, bitAtPack4_2, bitAtPack4_1]
        intro h2
        have hAg1 : ag = 1 := natEqSound h2
        have hGe1 : 1 ≤ ag' := hAg1 ▸ hClause.1
        have hLe2 : ag' ≤ 2 := evalAirgapCut_le_2 _ _ _ _ _
        cases hAg' : ag' with
        | zero => rw [hAg'] at hGe1; exact absurd hGe1 (Nat.not_succ_le_zero 0)
        | succ k =>
          cases k with
          | zero => exact Or.inl rfl
          | succ k2 =>
            cases k2 with
            | zero => exact Or.inr rfl
            | succ _ => rw [hAg'] at hLe2; exact absurd hLe2 succ3NotLe2Local
      have hEm3 : bitAt em 3 = true → bitAt em' 3 = true := by
        unfold em em' clauseEdgeMask
        change bitAt (pack4 (Nat.blt 0 (boolToNat c.isTainted)) (natEq ag 2) (natEq ag 1)
          ((bitAt c.targetMask 1 && (bitAt c.effectMask 1 || bitAt c.effectMask 2)) || bitAt c.effectMask 0)) 3 = true →
          bitAt (pack4 (Nat.blt 0 (boolToNat c'.isTainted)) (natEq ag' 2) (natEq ag' 1)
          ((bitAt c'.targetMask 1 && (bitAt c'.effectMask 1 || bitAt c'.effectMask 2)) || bitAt c'.effectMask 0)) 3 = true
        rw [bitAtPack4_3, bitAtPack4_3]
        intro h3
        rw [hc.effectRestEq 1 (Nat.le_refl 1) (by decide), hc.effectRestEq 2 (by decide) (by decide)]
        cases hT1 : bitAt c.targetMask 1 with
        | true =>
          rw [hc.target1Mono hT1]
          rw [hT1] at h3
          cases hE1 : bitAt c.effectMask 1 <;> cases hE2 : bitAt c.effectMask 2 <;>
            cases hE0 : bitAt c.effectMask 0
          all_goals
            first
            | (rw [hc.bypassMono hE0]; cases (bitAt c'.targetMask 1 && (bitAt c.effectMask 1 || bitAt c.effectMask 2)) <;> rfl)
            | rfl
            | (rw [hE1, hE2, hE0] at h3; cases h3)
        | false =>
          rw [hT1] at h3
          cases hE0 : bitAt c.effectMask 0 with
          | false => rw [hE0] at h3; cases h3
          | true =>
            rw [hc.bypassMono hE0]
            cases (bitAt c'.targetMask 1 && (bitAt c.effectMask 1 || bitAt c.effectMask 2)) <;> rfl
      have hDeriveMem : ∀ (es : List (Nat × Nat)) (cl : ClauseInput) (mode u v : Nat),
          (u, v) ∈ deriveClauseEdges es idx cl mode ↔
            (u, v) ∈ es ∨
            (bitAt (clauseEdgeMask cl.targetMask cl.effectMask (boolToNat cl.isTainted) cl.reversibilityCode mode) 0 = true ∧
              u = nodeUntrustedSource ∧ v = actId) ∨
            (bitAt (clauseEdgeMask cl.targetMask cl.effectMask (boolToNat cl.isTainted) cl.reversibilityCode mode) 0 = false ∧
              u = nodeTrustedSource ∧ v = actId) ∨
            (bitAt (clauseEdgeMask cl.targetMask cl.effectMask (boolToNat cl.isTainted) cl.reversibilityCode mode) 1 = true ∧
              u = actId ∧ v = nodeBoundaryAnchor) ∨
            (bitAt (clauseEdgeMask cl.targetMask cl.effectMask (boolToNat cl.isTainted) cl.reversibilityCode mode) 2 = true ∧
              u = actId ∧ v = nodeTaintedSink) ∨
            (bitAt (clauseEdgeMask cl.targetMask cl.effectMask (boolToNat cl.isTainted) cl.reversibilityCode mode) 3 = true ∧
              ((u = nodeBreachSource ∧ v = actId) ∨ (u = actId ∧ v = nodeBoundaryAnchor))) := by
        intro es cl mode u v
        unfold deriveClauseEdges
        dsimp only
        let m := clauseEdgeMask cl.targetMask cl.effectMask (boolToNat cl.isTainted) cl.reversibilityCode mode
        have hCond3 : ∀ (b : Bool) (xs : List (Nat × Nat)) (u1 v1 u2 v2 x y : Nat),
            (x, y) ∈ cond b (addUniqueEdge (addUniqueEdge xs u1 v1) u2 v2) xs ↔
              (x, y) ∈ xs ∨ (b = true ∧ ((x = u1 ∧ y = v1) ∨ (x = u2 ∧ y = v2))) := by
          intro b xs u1 v1 u2 v2 x y
          cases b with
          | false =>
            exact ⟨fun h => Or.inl h, fun h => match h with | .inl h1 => h1 | .inr h2 => Bool.noConfusion h2.1⟩
          | true =>
            dsimp only [cond]
            constructor
            · intro h
              cases (memAddUniqueEdgeIff _ u2 v2 x y).mp h with
              | inl hMid =>
                cases (memAddUniqueEdgeIff xs u1 v1 x y).mp hMid with
                | inl h0 => exact Or.inl h0
                | inr h1 => exact Or.inr ⟨rfl, Or.inl h1⟩
              | inr h2 => exact Or.inr ⟨rfl, Or.inr h2⟩
            · intro h
              apply (memAddUniqueEdgeIff _ u2 v2 x y).mpr
              rcases h with h0 | ⟨_, h1 | h2⟩
              · exact Or.inl ((memAddUniqueEdgeIff xs u1 v1 x y).mpr (Or.inl h0))
              · exact Or.inl ((memAddUniqueEdgeIff xs u1 v1 x y).mpr (Or.inr h1))
              · exact Or.inr h2
        have hCond1 : ∀ (b : Bool) (xs : List (Nat × Nat)) (u1 v1 x y : Nat),
            (x, y) ∈ cond b (addUniqueEdge xs u1 v1) xs ↔
              (x, y) ∈ xs ∨ (b = true ∧ x = u1 ∧ y = v1) := by
          intro b xs u1 v1 x y
          cases b with
          | false =>
            exact ⟨fun h => Or.inl h, fun h => match h with | .inl h1 => h1 | .inr h2 => Bool.noConfusion h2.1⟩
          | true =>
            dsimp only [cond]
            exact ⟨fun h => match (memAddUniqueEdgeIff xs u1 v1 x y).mp h with
                | .inl h0 => Or.inl h0
                | .inr h1 => Or.inr ⟨rfl, h1⟩,
              fun h => (memAddUniqueEdgeIff xs u1 v1 x y).mpr (match h with
                | .inl h0 => Or.inl h0
                | .inr h1 => Or.inr h1.2)⟩
        have hCond2 : ∀ (b : Bool) (xs : List (Nat × Nat)) (u1 v1 u2 v2 x y : Nat),
            (x, y) ∈ cond b (addUniqueEdge xs u1 v1) (addUniqueEdge xs u2 v2) ↔
              (x, y) ∈ xs ∨ (b = true ∧ x = u1 ∧ y = v1) ∨ (b = false ∧ x = u2 ∧ y = v2) := by
          intro b xs u1 v1 u2 v2 x y
          cases b with
          | false =>
            dsimp only [cond]
            exact ⟨fun h => match (memAddUniqueEdgeIff xs u2 v2 x y).mp h with
                | .inl h0 => Or.inl h0
                | .inr h2 => Or.inr (Or.inr ⟨rfl, h2⟩),
              fun h => (memAddUniqueEdgeIff xs u2 v2 x y).mpr (match h with
                | .inl h0 => Or.inl h0
                | .inr (.inl h1) => Bool.noConfusion h1.1
                | .inr (.inr h2) => Or.inr h2.2)⟩
          | true =>
            dsimp only [cond]
            exact ⟨fun h => match (memAddUniqueEdgeIff xs u1 v1 x y).mp h with
                | .inl h0 => Or.inl h0
                | .inr h1 => Or.inr (Or.inl ⟨rfl, h1⟩),
              fun h => (memAddUniqueEdgeIff xs u1 v1 x y).mpr (match h with
                | .inl h0 => Or.inl h0
                | .inr (.inl h1) => Or.inr h1.2
                | .inr (.inr h2) => Bool.noConfusion h2.1)⟩
        constructor
        · intro h
          rcases (hCond3 _ _ _ _ _ _ u v).mp h with hBefore3 | h3
          · rcases (hCond1 _ _ _ _ u v).mp hBefore3 with hBefore2 | h2
            · rcases (hCond1 _ _ _ _ u v).mp hBefore2 with hBefore1 | h1
              · rcases (hCond2 _ _ _ _ _ _ u v).mp hBefore1 with h0 | h0T | h0F
                · exact Or.inl h0
                · exact Or.inr (Or.inl h0T)
                · exact Or.inr (Or.inr (Or.inl h0F))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h1)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h2))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h3))))
        · intro h
          apply (hCond3 _ _ _ _ _ _ u v).mpr
          rcases h with h0 | h0T | h0F | h1 | h2 | h3
          · exact Or.inl ((hCond1 _ _ _ _ u v).mpr (Or.inl ((hCond1 _ _ _ _ u v).mpr
              (Or.inl ((hCond2 _ _ _ _ _ _ u v).mpr (Or.inl h0))))))
          · exact Or.inl ((hCond1 _ _ _ _ u v).mpr (Or.inl ((hCond1 _ _ _ _ u v).mpr
              (Or.inl ((hCond2 _ _ _ _ _ _ u v).mpr (Or.inr (Or.inl h0T)))))))
          · exact Or.inl ((hCond1 _ _ _ _ u v).mpr (Or.inl ((hCond1 _ _ _ _ u v).mpr
              (Or.inl ((hCond2 _ _ _ _ _ _ u v).mpr (Or.inr (Or.inr h0F)))))))
          · exact Or.inl ((hCond1 _ _ _ _ u v).mpr (Or.inl ((hCond1 _ _ _ _ u v).mpr (Or.inr h1))))
          · exact Or.inl ((hCond1 _ _ _ _ u v).mpr (Or.inr h2))
          · exact Or.inr h3
      refine ⟨?_, ?_⟩
      · intro u v hMem hCond
        rcases (hDeriveMem edges c am u v).mp hMem with
          hOld | ⟨h0, hu, hv⟩ | ⟨_, hu, hv⟩ | ⟨h1, hu, hv⟩ | ⟨_, hu, hv⟩ | ⟨h3, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · exact (hDeriveMem edges' c' am' u v).mpr (Or.inl (hEdges u v hOld hCond))
        · exact (hDeriveMem edges' c' am' u v).mpr (Or.inr (Or.inl ⟨hEm0 h0, hu, hv⟩))
        · exfalso
          have h5 : 5 ≤ actId := Nat.le_add_right 5 idx
          rcases hCond with hu0 | hu1 | hv2
          · rw [hu0] at hu; exact absurd hu (by decide)
          · rw [hu1] at hu; exact absurd hu (by decide)
          · rw [← hv, hv2] at h5; exact absurd h5 (by decide)
        · exact (hDeriveMem edges' c' am' u v).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hEm1 h1, hu, hv⟩))))
        · exfalso
          rcases hCond with hu0 | hu1 | hv2
          · have h5 : 5 ≤ actId := Nat.le_add_right 5 idx
            rw [← hu, hu0] at h5; exact absurd h5 (by decide)
          · have h5 : 5 ≤ actId := Nat.le_add_right 5 idx
            rw [← hu, hu1] at h5; exact absurd h5 (by decide)
          · rw [hv] at hv2; exact absurd hv2 (by decide)
        · exact (hDeriveMem edges' c' am' u v).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hEm3 h3, Or.inl ⟨hu, hv⟩⟩)))))
        · exact (hDeriveMem edges' c' am' u v).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hEm3 h3, Or.inr ⟨hu, hv⟩⟩)))))
      · intro u hMem
        rcases (hDeriveMem edges c am u 3).mp hMem with
          hOld | ⟨_, _, hv⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩ | ⟨h2, hu, _⟩ | ⟨_, ⟨_, hv⟩ | ⟨_, hv⟩⟩
        · cases hSink u hOld with
          | inl h3 => exact Or.inl ((hDeriveMem edges' c' am' u 3).mpr (Or.inl h3))
          | inr h2 => exact Or.inr ((hDeriveMem edges' c' am' u 2).mpr (Or.inl h2))
        · exfalso; have h5 : 5 ≤ actId := Nat.le_add_right 5 idx; rw [← hv] at h5; exact absurd h5 (by decide)
        · exfalso; have h5 : 5 ≤ actId := Nat.le_add_right 5 idx; rw [← hv] at h5; exact absurd h5 (by decide)
        · exact absurd hv (by decide)
        · cases hEm2 h2 with
          | inl h2' =>
            exact Or.inl ((hDeriveMem edges' c' am' u 3).mpr
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2', hu, rfl⟩))))))
          | inr h1' =>
            exact Or.inr ((hDeriveMem edges' c' am' u 2).mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', hu, rfl⟩)))))
        · exfalso; have h5 : 5 ≤ actId := Nat.le_add_right 5 idx; rw [← hv] at h5; exact absurd h5 (by decide)
        · exact absurd hv (by decide)
    have hIH := ih (idx + 1) cs'
      (cvs ++ [vd]) (cvs' ++ [vd']) (cags ++ [ag]) (cags' ++ [ag'])
      (combineMask thm (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)))
      (combineMask thm' (clauseHitMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)))
      (combineMask trm (clauseRefutedMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)))
      (combineMask trm' (clauseRefutedMask c'.targetMask c'.effectMask (boolToNat c'.negatedQuoted)))
      (combineAirgapCode accAg ag) (combineAirgapCode accAg' ag')
      (combineVerdictCode accVd vd) (combineVerdictCode accVd' vd')
      (deriveClauseEdges edges idx c am) (deriveClauseEdges edges' idx c' am')
      hRest (combineVerdictCode_le_2 _ _) (combineVerdictCode_le_2 _ _) hNextAgLe
      (combineVerdictCode_le_2 _ _) (combineVerdictCode_le_2 _ _) hNextVdLe
      hNextRef
      hNextEdges.1 hNextEdges.2
    exact hIH

private theorem clauseVerdictFromFlagsZeroImplies
    {ag2 ag1 agPos byp hm0 sec amPos : Bool}
    (hZero : clauseVerdictFromFlags ag2 ag1 agPos byp hm0 sec amPos = 0) :
    hm0 = false ∧ sec = false := by
  unfold clauseVerdictFromFlags at hZero
  cases ag2 <;> cases byp <;> cases hm0 <;> cases sec <;> cases amPos <;> cases agPos <;> cases ag1
  all_goals first | exact ⟨rfl, rfl⟩ | exact absurd hZero (by intro h; cases h)

private theorem evalClausesAuxZeroHit (am : Nat) :
    ∀ (idx : Nat) (cs : List ClauseInput) (cvs cags : List Nat) (thm trm accAg accVd : Nat)
      (edges : List (Nat × Nat)),
      accVd ≤ 2 → thm = 0 →
      (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.1 = 0 →
      (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.1 = 0
  | _, [], _, _, thm, _, _, _, _, _, hThm, _ => hThm
  | idx, c :: cs, _, _, thm, _, _, accVd, _, hLe, hThm, hOut0 => by
    unfold evalClausesAux at hOut0 ⊢
    dsimp only at hOut0 ⊢
    have hMid := evalClausesAux_zero_forces_init am (idx + 1) cs _ _ _ _ _ _ _ (combineVerdictCode_le_2 _ _) hOut0
    have hZ := (combineVerdictCode_eq_zero_iff accVd
      (evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am)).mp hMid
    have hVd0 : evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am = 0 := by
      have hVdLe := evalClauseVerdict_le_2 c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am
      cases hv : evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am with
      | zero => rfl
      | succ k =>
        rw [hv] at hZ hVdLe
        cases k with
        | zero => exact absurd rfl hZ.2.2.2
        | succ k2 =>
          cases k2 with
          | zero => exact absurd rfl hZ.2.1
          | succ _ => exact absurd hVdLe succ3NotLe2Local
    have hFlagsZero :
        bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 0 = false ∧
        (bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 1 ||
         bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 2 ||
         bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 3) = false :=
      clauseVerdictFromFlagsZeroImplies hVd0
    have hHm0 : bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 0 = false :=
      hFlagsZero.1
    have hHm123 :
        bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 1 = false ∧
        bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 2 = false ∧
        bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 3 = false := by
      have hSec := hFlagsZero.2
      cases h1 : bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 1 <;>
        cases h2 : bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 2 <;>
        cases h3 : bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 3
      all_goals
        first | exact ⟨rfl, rfl, rfl⟩ | (rw [h1, h2, h3] at hSec; cases hSec)
    have hHmEq0 : clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted) = 0 := by
      have hPack :
          clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted) =
          pack4
            (bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 0)
            (bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 1)
            (bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 2)
            (bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 3) := by
        unfold clauseHitMask
        rw [bitAtPack4_0, bitAtPack4_1, bitAtPack4_2, bitAtPack4_3]
      rw [hPack, hHm0, hHm123.1, hHm123.2.1, hHm123.2.2]
      rfl
    have hComb0 : combineMask thm (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) = 0 := by
      have hZ0 : ∀ k : Nat, bitOrN k 0 0 = 0 := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => unfold bitOrN; rw [ih]; rfl
      rw [hThm, hHmEq0]
      exact hZ0 64
    exact evalClausesAuxZeroHit am (idx + 1) cs _ _ _ _ _ _ _ (combineVerdictCode_le_2 _ _) hComb0 hOut0

-- Helper: any `WriteReach G u 2` transfers to `WriteReach G' u 2` when `u ≠ 4`.
private theorem writeReachTo2Transfer
    (edges edges' : List (Nat × Nat))
    (hEdges : ∀ u v, (u, v) ∈ edges → (u = 0 ∨ u = 1 ∨ v = 2) → (u, v) ∈ edges')
    (hBip : ∀ u v, (u, v) ∈ edges →
      ((u = 0 ∨ u = 1 ∨ u = 4) ∧ 5 ≤ v) ∨ (5 ≤ u ∧ (v = 2 ∨ v = 3))) :
    let G : WriteGraph Nat := { edge := fun u v => (u, v) ∈ edges }
    let G' : WriteGraph Nat := { edge := fun u v => (u, v) ∈ edges' }
    ∀ {u v : Nat}, u ≠ 4 → v = 2 → WriteReach G u v → WriteReach G' u v
  | u, v, hu4, hv2, .one hEdge => by
    apply WriteReach.one
    exact hEdges u v hEdge (Or.inr (Or.inr hv2))
  | u, v, hu4, hv2, @WriteReach.more _ _ _ mid _ hEdge hRest => by
    rcases hBip u mid hEdge with ⟨hSrc, hMid5⟩ | ⟨_, hMid23⟩
    · have hSrc01 : u = 0 ∨ u = 1 := by
        rcases hSrc with h0 | h1 | h4
        · exact Or.inl h0
        · exact Or.inr h1
        · exact absurd h4 hu4
      have hMidNe4 : mid ≠ 4 := fun h4 => by rw [h4] at hMid5; exact absurd hMid5 (by decide)
      have hEdge' : (u, mid) ∈ edges' := hEdges u mid hEdge (match hSrc01 with | .inl h0 => Or.inl h0 | .inr h1 => Or.inr (Or.inl h1))
      exact WriteReach.more hEdge' (writeReachTo2Transfer edges edges' hEdges hBip hMidNe4 hv2 hRest)
    · exfalso
      have hNoOut23 : ∀ x y, (x, y) ∈ edges → x ≠ 2 ∧ x ≠ 3 := by
        intro x y hxy
        rcases hBip x y hxy with ⟨hx014, _⟩ | ⟨hx5, _⟩
        · rcases hx014 with h0 | h1 | h4
          · rw [h0]; exact ⟨by decide, by decide⟩
          · rw [h1]; exact ⟨by decide, by decide⟩
          · rw [h4]; exact ⟨by decide, by decide⟩
        · exact ⟨fun h2 => by rw [h2] at hx5; exact absurd hx5 (by decide),
                 fun h3 => by rw [h3] at hx5; exact absurd hx5 (by decide)⟩
      cases hRest with
      | one hOut =>
        rcases hMid23 with h2 | h3
        · rw [h2] at hOut; exact (hNoOut23 _ _ hOut).1 rfl
        · rw [h3] at hOut; exact (hNoOut23 _ _ hOut).2 rfl
      | more hOut _ =>
        rcases hMid23 with h2 | h3
        · rw [h2] at hOut; exact (hNoOut23 _ _ hOut).1 rfl
        · rw [h3] at hOut; exact (hNoOut23 _ _ hOut).2 rfl

private theorem writeReachTo3Transfer
    (edges edges' : List (Nat × Nat))
    (hEdges : ∀ u v, (u, v) ∈ edges → (u = 0 ∨ u = 1 ∨ v = 2) → (u, v) ∈ edges')
    (hSink : ∀ u, (u, 3) ∈ edges → (u, 3) ∈ edges' ∨ (u, 2) ∈ edges')
    (hBip : ∀ u v, (u, v) ∈ edges →
      ((u = 0 ∨ u = 1 ∨ u = 4) ∧ 5 ≤ v) ∨ (5 ≤ u ∧ (v = 2 ∨ v = 3))) :
    let G : WriteGraph Nat := { edge := fun u v => (u, v) ∈ edges }
    let G' : WriteGraph Nat := { edge := fun u v => (u, v) ∈ edges' }
    ∀ {u : Nat}, u = 0 → WriteReach G u 3 → WriteReach G' u 3 ∨ WriteReach G' u 2
  | u, hu0, .one hEdge => by
    rcases hBip u 3 hEdge with ⟨_, h35⟩ | ⟨hu5, _⟩
    · exact absurd h35 (by decide)
    · rw [hu0] at hu5; exact absurd hu5 (by decide)
  | u, hu0, @WriteReach.more _ _ _ mid _ hEdge hRest => by
    rcases hBip u mid hEdge with ⟨_, hMid5⟩ | ⟨hu5, _⟩
    · have hEdge' : (u, mid) ∈ edges' := hEdges u mid hEdge (Or.inl hu0)
      cases hRest with
      | one hLast =>
        cases hSink mid hLast with
        | inl h3' => exact Or.inl (WriteReach.more hEdge' (WriteReach.one h3'))
        | inr h2' => exact Or.inr (WriteReach.more hEdge' (WriteReach.one h2'))
      | more hMidOut hRest2 =>
        exfalso
        rcases hBip mid _ hMidOut with ⟨hMid014, _⟩ | ⟨_, hNext23⟩
        · rcases hMid014 with h0 | h1 | h4
          · rw [h0] at hMid5; exact absurd hMid5 (by decide)
          · rw [h1] at hMid5; exact absurd hMid5 (by decide)
          · rw [h4] at hMid5; exact absurd hMid5 (by decide)
        · have hNoOut23 : ∀ x y, (x, y) ∈ edges → x ≠ 2 ∧ x ≠ 3 := by
            intro x y hxy
            rcases hBip x y hxy with ⟨hx014, _⟩ | ⟨hx5, _⟩
            · rcases hx014 with h0 | h1 | h4
              · rw [h0]; exact ⟨by decide, by decide⟩
              · rw [h1]; exact ⟨by decide, by decide⟩
              · rw [h4]; exact ⟨by decide, by decide⟩
            · exact ⟨fun h2 => by rw [h2] at hx5; exact absurd hx5 (by decide),
                     fun h3 => by rw [h3] at hx5; exact absurd hx5 (by decide)⟩
          cases hNext23 with
          | inl h2 =>
            cases hRest2 with
            | one h => rw [h2] at h; exact (hNoOut23 _ _ h).1 rfl
            | more h _ => rw [h2] at h; exact (hNoOut23 _ _ h).1 rfl
          | inr h3 =>
            cases hRest2 with
            | one h => rw [h3] at h; exact (hNoOut23 _ _ h).2 rfl
            | more h _ => rw [h3] at h; exact (hNoOut23 _ _ h).2 rfl
    · rw [hu0] at hu5; exact absurd hu5 (by decide)

private theorem bitAtZeroFalseLocal : ∀ k : Nat, bitAt 0 k = false
  | 0 => rfl
  | k + 1 => by
    unfold bitAt
    rw [show (0 : Nat) / 2 = 0 from rfl]
    exact bitAtZeroFalseLocal k

private theorem evalVerdictUnpackExtra {req : VerdictRequest} {out : VerdictOutput}
    (hSome : evalVerdict req = some out) :
    out.clauseCount = req.clauses.length ∧
    out.derivedRefutedMask =
      (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.1 ∧
    out.derivedAirgapCode =
      (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.2.1 := by
  have ⟨hLen, _, _, hEdgesEq, hTb, _, _, _⟩ := evalVerdict_unpack hSome
  have hEdgesBound := evalVerdict_edges_bound hSome
  have hNotOv : Nat.blt maxClauseSlots req.clauses.length = false := by
    cases hB : Nat.blt maxClauseSlots req.clauses.length with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h hLen))
  unfold evalVerdict at hSome
  rw [hNotOv] at hSome
  dsimp only [cond] at hSome
  rw [← hEdgesEq] at hSome
  rw [hTb] at hSome
  have hNodes64 : nodeClauseBase + req.clauses.length ≤ 64 :=
    Nat.le_trans (Nat.add_le_add_left hLen 5) (Nat.le_add_right 55 9)
  have h2Lt : nodeBoundaryAnchor < nodeClauseBase + req.clauses.length :=
    Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
  have h3Lt : nodeTaintedSink < nodeClauseBase + req.clauses.length :=
    Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
  have hPol1 : ∀ i, bitAt 1 i = true → i < nodeClauseBase + req.clauses.length := fun i hi => by
    cases i with
    | zero => exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
    | succ k => rw [show bitAt 1 (k + 1) = bitAt 0 k from rfl, bitAtZeroFalseLocal] at hi; cases hi
  have hPol2 : ∀ i, bitAt 2 i = true → i < nodeClauseBase + req.clauses.length := fun i hi => by
    cases i with
    | zero => cases hi
    | succ k =>
      cases k with
      | zero => exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
      | succ k2 => rw [show bitAt 2 (k2 + 2) = bitAt 0 k2 from rfl, bitAtZeroFalseLocal] at hi; cases hi
  have hPol3 : ∀ i, bitAt 3 i = true → i < nodeClauseBase + req.clauses.length := fun i hi => by
    cases i with
    | zero => exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
    | succ k =>
      cases k with
      | zero => exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
      | succ k2 => rw [show bitAt 3 (k2 + 2) = bitAt 0 k2 from rfl, bitAtZeroFalseLocal] at hi; cases hi
  obtain ⟨_, hPw, _⟩ := evalCutBitmask_iff_airGapCut _ 2 nodeBoundaryAnchor out.derivedEdges hNodes64 h2Lt hEdgesBound hPol2
  obtain ⟨_, hHc, _⟩ := evalCutBitmask_iff_airGapCut _ 3 nodeBoundaryAnchor out.derivedEdges hNodes64 h2Lt hEdgesBound hPol3
  obtain ⟨_, hTw, _⟩ := evalCutBitmask_iff_airGapCut _ 1 nodeTaintedSink out.derivedEdges hNodes64 h3Lt hEdgesBound hPol1
  rw [hPw, hHc, hTw] at hSome
  injection hSome with hOutEq
  rw [← hOutEq]
  exact ⟨rfl, rfl, rfl⟩

private theorem evalClausesAuxBipartiteLocal (mode : Nat) :
    ∀ (cs : List ClauseInput) (idx : Nat) (cvs cags : List Nat) (thm trm accAg accVd : Nat)
      (edges : List (Nat × Nat)),
      (∀ u v, (u, v) ∈ edges → ((u = 0 ∨ u = 1 ∨ u = 4) ∧ 5 ≤ v) ∨ (5 ≤ u ∧ (v = 2 ∨ v = 3))) →
      ∀ u v, (u, v) ∈ (evalClausesAux mode idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.2 →
        ((u = 0 ∨ u = 1 ∨ u = 4) ∧ 5 ≤ v) ∨ (5 ≤ u ∧ (v = 2 ∨ v = 3)) := by
  intro cs
  induction cs with
  | nil =>
    intro idx cvs cags thm trm accAg accVd edges hPrev u v hMem
    exact hPrev u v hMem
  | cons c rest ih =>
    intro idx cvs cags thm trm accAg accVd edges hPrev u v hMem
    unfold evalClausesAux at hMem
    refine ih (idx + 1) _ _ _ _ _ _ _ ?_ u v hMem
    intro u v hMem
    unfold deriveClauseEdges at hMem
    dsimp only at hMem
    let actId := nodeClauseBase + idx
    have hAct5 : 5 ≤ actId := Nat.le_add_right 5 idx
    have hC3 : ∀ (b : Bool) (xs : List (Nat × Nat)) (u1 v1 u2 v2 x y : Nat),
        (x, y) ∈ cond b (addUniqueEdge (addUniqueEdge xs u1 v1) u2 v2) xs →
          (x, y) ∈ xs ∨ (x = u1 ∧ y = v1) ∨ (x = u2 ∧ y = v2) := by
      intro b xs u1 v1 u2 v2 x y h
      cases b with
      | false => exact Or.inl h
      | true =>
        dsimp only [cond] at h
        cases (memAddUniqueEdgeIff _ u2 v2 x y).mp h with
        | inl hMid =>
          cases (memAddUniqueEdgeIff xs u1 v1 x y).mp hMid with
          | inl h0 => exact Or.inl h0
          | inr h1 => exact Or.inr (Or.inl h1)
        | inr h2 => exact Or.inr (Or.inr h2)
    have hC1 : ∀ (b : Bool) (xs : List (Nat × Nat)) (u1 v1 x y : Nat),
        (x, y) ∈ cond b (addUniqueEdge xs u1 v1) xs →
          (x, y) ∈ xs ∨ (x = u1 ∧ y = v1) := by
      intro b xs u1 v1 x y h
      cases b with
      | false => exact Or.inl h
      | true =>
        dsimp only [cond] at h
        exact (memAddUniqueEdgeIff xs u1 v1 x y).mp h
    have hC2 : ∀ (b : Bool) (xs : List (Nat × Nat)) (u1 v1 u2 v2 x y : Nat),
        (x, y) ∈ cond b (addUniqueEdge xs u1 v1) (addUniqueEdge xs u2 v2) →
          (x, y) ∈ xs ∨ (x = u1 ∧ y = v1) ∨ (x = u2 ∧ y = v2) := by
      intro b xs u1 v1 u2 v2 x y h
      cases b with
      | false =>
        dsimp only [cond] at h
        cases (memAddUniqueEdgeIff xs u2 v2 x y).mp h with
        | inl h0 => exact Or.inl h0
        | inr h2 => exact Or.inr (Or.inr h2)
      | true =>
        dsimp only [cond] at h
        cases (memAddUniqueEdgeIff xs u1 v1 x y).mp h with
        | inl h0 => exact Or.inl h0
        | inr h1 => exact Or.inr (Or.inl h1)
    rcases hC3 _ _ _ _ _ _ u v hMem with hB3 | ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rcases hC1 _ _ _ _ u v hB3 with hB2 | ⟨hu, hv⟩
      · rcases hC1 _ _ _ _ u v hB2 with hB1 | ⟨hu, hv⟩
        · rcases hC2 _ _ _ _ _ _ u v hB1 with hOld | ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact hPrev u v hOld
          · exact Or.inl ⟨Or.inl hu, hv ▸ hAct5⟩
          · exact Or.inl ⟨Or.inr (Or.inr hu), hv ▸ hAct5⟩
        · exact Or.inr ⟨hu ▸ hAct5, Or.inl hv⟩
      · exact Or.inr ⟨hu ▸ hAct5, Or.inr hv⟩
    · exact Or.inl ⟨Or.inr (Or.inl hu), hv ▸ hAct5⟩
    · exact Or.inr ⟨hu ▸ hAct5, Or.inl hv⟩

/-- **Monotone Conservative Request Lifting (`conservativeRequestRefinement`, P3 construction):**
Over-approximating a `VerdictRequest` under `RequestConservativeLe req req'` (with
`req.clauses.length ≤ maxClauseSlots`):
1. Both `evalVerdict req = some out` and `evalVerdict req' = some out'` succeed;
2. `verdictLe out.derivedVerdictCode out'.derivedVerdictCode` and
   `airgapLe out.derivedAirgapCode out'.derivedAirgapCode`;
3. `OPEN_LOCUS`/`OBSTRUCTED` (`1`/`2`) NEVER downgrades to `GROUNDED` (`0`), and `OBSTRUCTED` (`2`)
   stays `OBSTRUCTED` (`2`);
4. Every boundary cut (`taintedBoundary`, `protectedWrite`, `hardCombined`) NEVER turns
   `cutIntact = false` into `true`, and `allFourCutsIntact` NEVER turns `false` into `true`. -/
@[pillar P3 construction]
theorem conservativeRequestRefinement
    (req req' : VerdictRequest)
    (hLen : req.clauses.length ≤ maxClauseSlots)
    (hReq : RequestConservativeLe req req') :
    ∃ out out' : VerdictOutput,
      evalVerdict req = some out ∧
      evalVerdict req' = some out' ∧
      verdictLe out.derivedVerdictCode out'.derivedVerdictCode ∧
      airgapLe out.derivedAirgapCode out'.derivedAirgapCode ∧
      ((out.derivedVerdictCode = 1 ∨ out.derivedVerdictCode = 2) → out'.derivedVerdictCode ≠ 0) ∧
      (out.derivedVerdictCode = 2 → out'.derivedVerdictCode = 2) ∧
      (out.taintedBoundary.cutIntact = false → out'.taintedBoundary.cutIntact = false) ∧
      (out.protectedWrite.cutIntact = false → out'.protectedWrite.cutIntact = false) ∧
      (out.hardCombined.cutIntact = false → out'.hardCombined.cutIntact = false) ∧
      (allFourCutsIntact out = false → allFourCutsIntact out' = false) := by
  have hLenEq : req.clauses.length = req'.clauses.length :=
    clauseListConservativeLeLength (!req.rawProposals.isEmpty) req.clauses req'.clauses hReq.clausesMono
  have hLen' : req'.clauses.length ≤ maxClauseSlots := hLenEq ▸ hLen
  obtain ⟨out, hSome⟩ := evalVerdict_le_50_some req hLen
  obtain ⟨out', hSome'⟩ := evalVerdict_le_50_some req' hLen'
  have ⟨_, hVdEq, hHmEq, hEdgesEq, hTb, hPw, hHc, hTw⟩ := evalVerdict_unpack hSome
  have ⟨_, hVdEq', hHmEq', hEdgesEq', hTb', hPw', hHc', hTw'⟩ := evalVerdict_unpack hSome'
  have hInitLe : initialVerdict req.actionMode ≤ 2 := by
    unfold initialVerdict
    cases Nat.blt 0 req.actionMode <;> exact by decide
  have hInitLe' : initialVerdict req'.actionMode ≤ 2 := by
    unfold initialVerdict
    cases Nat.blt 0 req'.actionMode <;> exact by decide
  have hInitMono : verdictLe (initialVerdict req.actionMode) (initialVerdict req'.actionMode) := by
    unfold initialVerdict
    cases hA : Nat.blt 0 req.actionMode with
    | false => exact Nat.zero_le _
    | true =>
      have hPos : 0 < req.actionMode := natBltTrueIff.mp hA
      cases hReq.actionMono with
      | inl h0 => rw [h0] at hPos; exact absurd hPos (Nat.lt_irrefl 0)
      | inr hPos' => rw [natBltTrueIff.mpr hPos']; exact Nat.le_refl 1
  have hCore := evalClausesAuxMonoCore req.actionMode req'.actionMode hReq.actionMono
    (!req.rawProposals.isEmpty) 0 req.clauses req'.clauses [] [] [] [] 0 0 0 0 0 0
    (initialVerdict req.actionMode) (initialVerdict req'.actionMode) [] []
    hReq.clausesMono (Nat.zero_le 2) (Nat.zero_le 2) (Nat.le_refl 0)
    hInitLe hInitLe' hInitMono
    (fun _ _ k _ h => by rw [bitAtZeroFalseLocal k] at h; cases h)
    (fun _ _ h => nomatch h) (fun _ h => nomatch h)
  have hUnpEx := evalVerdictUnpackExtra hSome
  have hUnpEx' := evalVerdictUnpackExtra hSome'
  have hAgEq : out.derivedAirgapCode =
      (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.2.1 :=
    hUnpEx.2.2
  have hAgEq' : out'.derivedAirgapCode =
      (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.2.2.1 :=
    hUnpEx'.2.2
  have hAirgapMono : airgapLe out.derivedAirgapCode out'.derivedAirgapCode := by
    rw [hAgEq, hAgEq']
    exact hCore.2.2.1
  rcases hCore with ⟨_, _, _, hMidLe2, hMidLe2', hMidLe, hRefMid, hEdgesPres, hSinkPres⟩
  rcases hReq.proposalsExt with ⟨extra, hPropExt⟩
  have hMidPropMono :
      verdictLe
        (evalProposalsAux
          (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.1
          (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.1
          req.rawProposals [] 0
          (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.2.2.1).2.2
        (evalProposalsAux
          (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.1
          (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.2.1
          req.rawProposals [] 0
          (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.2.2.2.1).2.2 := by
    cases hPsEmpty : req.rawProposals with
    | nil => exact hMidLe
    | cons p psRest =>
      have hpne : (!req.rawProposals.isEmpty) = true := hPsEmpty ▸ rfl
      let midVal' := (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.2.2.2.1
      have hMidEq' : (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.2.2.2.1 = midVal' := rfl
      cases hM' : midVal' with
      | zero =>
        have hMidZero' : (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.2.2.2.1 = 0 :=
          hMidEq'.trans hM'
        have hM0 : (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.2.2.1 = 0 := by
          rw [hMidZero'] at hMidLe
          exact Nat.le_antisymm hMidLe (Nat.zero_le _)
        have hThm0 : (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.1 = 0 :=
          evalClausesAuxZeroHit req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) [] hInitLe rfl hM0
        have hThm0' : (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.1 = 0 :=
          evalClausesAuxZeroHit req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) [] hInitLe' rfl hMidZero'
        rw [hM0, hMidZero', hThm0, hThm0']
        exact evalProposalsAuxMonoZeroHit _ _ (hRefMid hpne (by rw [hMidZero']; exact Nat.zero_le 1)) (p :: psRest) [] [] 0 0 0 0
          (Nat.zero_le 2) (Nat.zero_le 2) (Nat.le_refl 0)
      | succ k =>
        cases k with
        | zero =>
          have hMidOne' : (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.2.2.2.1 = 1 :=
            hMidEq'.trans hM'
          have hMLe1 : (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.2.2.1 ≤ 1 := by
            rw [hMidOne'] at hMidLe
            exact hMidLe
          have hLhsLe1 := evalProposalsAuxZeroMidLe1
            (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.1
            (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.1
            (p :: psRest) [] 0 _ hMLe1
          have hRhsGe1 := evalProposalsAuxVerdictGeInit
            (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.1
            (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.2.1
            (p :: psRest) [] 0 1 (Nat.le_succ 1)
          rw [hMidOne']
          exact verdictLeTrans hLhsLe1 hRhsGe1
        | succ k2 =>
          cases k2 with
          | zero =>
            have hMidTwo' : (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.2.2.2.1 = 2 :=
              hMidEq'.trans hM'
            rw [hMidTwo', evalProposalsAux_preserve_two _ _ (p :: psRest) [] 0 2 rfl]
            exact evalProposalsAuxVerdictLe2 _ _ (p :: psRest) [] 0 _ hMidLe2
          | succ k3 =>
            have hMidBad' : (evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []).2.2.2.2.2.1 = k3 + 3 :=
              hMidEq'.trans hM'
            rw [hMidBad'] at hMidLe2'
            exact absurd hMidLe2' succ3NotLe2Local
  have hVerMono : verdictLe out.derivedVerdictCode out'.derivedVerdictCode := by
    let rMid := evalClausesAux req'.actionMode 0 req'.clauses [] [] 0 0 0 (initialVerdict req'.actionMode) []
    let thm' := rMid.2.2.1
    let trm' := rMid.2.2.2.1
    let mid' := rMid.2.2.2.2.2.1
    rw [hVdEq, hVdEq', hPropExt, evalProposalsAuxAppend]
    have hMidPropLe2 : (evalProposalsAux thm' trm' req.rawProposals [] 0 mid').2.2 ≤ 2 :=
      evalProposalsAuxVerdictLe2 thm' trm' req.rawProposals [] 0 mid' hMidLe2'
    have hExtGe : verdictLe (evalProposalsAux thm' trm' req.rawProposals [] 0 mid').2.2
        (evalProposalsAux thm' trm' extra [] 0
          (evalProposalsAux thm' trm' req.rawProposals [] 0 mid').2.2).2.2 :=
      evalProposalsAuxVerdictGeInit thm' trm' extra [] 0
        (evalProposalsAux thm' trm' req.rawProposals [] 0 mid').2.2 hMidPropLe2
    exact verdictLeTrans hMidPropMono hExtGe
  have hVerLe2' : out'.derivedVerdictCode ≤ 2 := by
    rw [hVdEq']
    exact evalProposalsAuxVerdictLe2 _ _ req'.rawProposals [] 0 _ hMidLe2'
  let numNodes := nodeClauseBase + req.clauses.length
  have hNodes64 : numNodes ≤ 64 := Nat.le_trans (Nat.add_le_add_left hLen 5) (Nat.le_add_right 55 9)
  have hEdgesBound := evalVerdict_edges_bound hSome
  have hEdgesBound' := evalVerdict_edges_bound hSome'
  have hEdgesBound'' : ∀ u v, (u, v) ∈ out'.derivedEdges → u < numNodes ∧ v < numNodes := by
    intro u v hMem
    have h := hEdgesBound' u v hMem
    rw [← hLenEq] at h
    exact h
  have hBip : ∀ u v, (u, v) ∈ out.derivedEdges →
      ((u = 0 ∨ u = 1 ∨ u = 4) ∧ 5 ≤ v) ∨ (5 ≤ u ∧ (v = 2 ∨ v = 3)) := by
    rw [hEdgesEq]
    exact evalClausesAuxBipartiteLocal req.actionMode req.clauses 0 [] [] 0 0 0 (initialVerdict req.actionMode) []
      (fun _ _ h => nomatch h)
  have hEdgesTransfer : ∀ u v, (u, v) ∈ out.derivedEdges → (u = 0 ∨ u = 1 ∨ v = 2) → (u, v) ∈ out'.derivedEdges := by
    rw [hEdgesEq, hEdgesEq']
    exact hEdgesPres
  have hSinkTransfer : ∀ u, (u, 3) ∈ out.derivedEdges → (u, 3) ∈ out'.derivedEdges ∨ (u, 2) ∈ out'.derivedEdges := by
    rw [hEdgesEq, hEdgesEq']
    exact hSinkPres
  have hPol1 : ∀ i, bitAt 1 i = true → i < numNodes := fun i hi => by
    cases i with
    | zero => exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
    | succ k => rw [show bitAt 1 (k + 1) = bitAt 0 k from rfl, bitAtZeroFalseLocal] at hi; cases hi
  have hPol2 : ∀ i, bitAt 2 i = true → i < numNodes := fun i hi => by
    cases i with
    | zero => cases hi
    | succ k =>
      cases k with
      | zero => exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
      | succ k2 => rw [show bitAt 2 (k2 + 2) = bitAt 0 k2 from rfl, bitAtZeroFalseLocal] at hi; cases hi
  have hPol3 : ∀ i, bitAt 3 i = true → i < numNodes := fun i hi => by
    cases i with
    | zero => exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
    | succ k =>
      cases k with
      | zero => exact Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
      | succ k2 => rw [show bitAt 3 (k2 + 2) = bitAt 0 k2 from rfl, bitAtZeroFalseLocal] at hi; cases hi
  have h2Lt : nodeBoundaryAnchor < numNodes := Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
  have h3Lt : nodeTaintedSink < numNodes := Nat.lt_of_lt_of_le (by decide) (Nat.le_add_right 5 _)
  have hTbCut' := evalCutBitmask_iff_airGapCut numNodes 1 nodeBoundaryAnchor out'.derivedEdges hNodes64 h2Lt hEdgesBound'' hPol1
  have hTbCut := evalCutBitmask_iff_airGapCut numNodes 1 nodeBoundaryAnchor out.derivedEdges hNodes64 h2Lt hEdgesBound hPol1
  have hTwCut' := evalCutBitmask_iff_airGapCut numNodes 1 nodeTaintedSink out'.derivedEdges hNodes64 h3Lt hEdgesBound'' hPol1
  have hTwCut := evalCutBitmask_iff_airGapCut numNodes 1 nodeTaintedSink out.derivedEdges hNodes64 h3Lt hEdgesBound hPol1
  have hCut2Transfer :
      ∀ (pm : Nat) (hNo4 : bitAt pm 4 = false)
        (hPolB : ∀ i, bitAt pm i = true → i < numNodes)
        {res res' : CutEval}
        (hR : evalCutBitmask numNodes pm nodeBoundaryAnchor out.derivedEdges = some res)
        (hR' : evalCutBitmask numNodes pm nodeBoundaryAnchor out'.derivedEdges = some res'),
        res'.cutIntact = true → res.cutIntact = true := by
    intro pm hNo4 hPolB res res' hR hR' hOk'
    obtain ⟨r1, hEq1, _, _, hNW1⟩ := evalCutBitmask_iff_airGapCut numNodes pm nodeBoundaryAnchor out.derivedEdges hNodes64 h2Lt hEdgesBound hPolB
    obtain ⟨r2, hEq2, _, _, hNW2⟩ := evalCutBitmask_iff_airGapCut numNodes pm nodeBoundaryAnchor out'.derivedEdges hNodes64 h2Lt hEdgesBound'' hPolB
    rw [hR] at hEq1; injection hEq1 with e1; subst e1
    rw [hR'] at hEq2; injection hEq2 with e2; subst e2
    have hSafe' : ¬ WriteClosure { edge := fun u v => (u, v) ∈ out'.derivedEdges }
        (fun v => v < numNodes ∧ bitAt pm v = true) nodeBoundaryAnchor := hNW2.mp hOk'
    apply hNW1.mpr
    intro hWC
    apply hSafe'
    cases hWC with
    | inl hPol => exact Or.inl hPol
    | inr hEx =>
      rcases hEx with ⟨p, hp, hReach⟩
      have hpNe4 : p ≠ 4 := fun h4 => by rw [h4, hNo4] at hp; exact Bool.noConfusion hp.2
      exact Or.inr ⟨p, hp, writeReachTo2Transfer out.derivedEdges out'.derivedEdges hEdgesTransfer hBip hpNe4 rfl hReach⟩
  have hTb'Fixed : evalCutBitmask numNodes 1 nodeBoundaryAnchor out'.derivedEdges = some out'.taintedBoundary := by
    dsimp only [numNodes]; rw [hLenEq]; exact hTb'
  have hPw'Fixed : evalCutBitmask numNodes 2 nodeBoundaryAnchor out'.derivedEdges = some out'.protectedWrite := by
    dsimp only [numNodes]; rw [hLenEq]; exact hPw'
  have hHc'Fixed : evalCutBitmask numNodes 3 nodeBoundaryAnchor out'.derivedEdges = some out'.hardCombined := by
    dsimp only [numNodes]; rw [hLenEq]; exact hHc'
  have hTw'Fixed : evalCutBitmask numNodes 1 nodeTaintedSink out'.derivedEdges = some out'.taintedWrite := by
    dsimp only [numNodes]; rw [hLenEq]; exact hTw'
  have hTbTrue : out'.taintedBoundary.cutIntact = true → out.taintedBoundary.cutIntact = true :=
    hCut2Transfer 1 rfl hPol1 hTb hTb'Fixed
  have hPwTrue : out'.protectedWrite.cutIntact = true → out.protectedWrite.cutIntact = true :=
    hCut2Transfer 2 rfl hPol2 hPw hPw'Fixed
  have hHcTrue : out'.hardCombined.cutIntact = true → out.hardCombined.cutIntact = true :=
    hCut2Transfer 3 rfl hPol3 hHc hHc'Fixed
  have hTbFalse : out.taintedBoundary.cutIntact = false → out'.taintedBoundary.cutIntact = false := by
    intro hF
    cases h' : out'.taintedBoundary.cutIntact with
    | false => rfl
    | true => rw [hTbTrue h'] at hF; cases hF
  have hPwFalse : out.protectedWrite.cutIntact = false → out'.protectedWrite.cutIntact = false := by
    intro hF
    cases h' : out'.protectedWrite.cutIntact with
    | false => rfl
    | true => rw [hPwTrue h'] at hF; cases hF
  have hHcFalse : out.hardCombined.cutIntact = false → out'.hardCombined.cutIntact = false := by
    intro hF
    cases h' : out'.hardCombined.cutIntact with
    | false => rfl
    | true => rw [hHcTrue h'] at hF; cases hF
  have hAllTrue : allFourCutsIntact out' = true → allFourCutsIntact out = true := by
    intro hAll'
    unfold allFourCutsIntact at hAll' ⊢
    have ⟨h123', hTwOk'⟩ := andTrueIff.mp hAll'
    have ⟨h12', hHcOk'⟩ := andTrueIff.mp h123'
    have ⟨hTbOk', hPwOk'⟩ := andTrueIff.mp h12'
    have hTbOk := hTbTrue hTbOk'
    have hPwOk := hPwTrue hPwOk'
    have hHcOk := hHcTrue hHcOk'
    have hTwOk : out.taintedWrite.cutIntact = true := by
      obtain ⟨r1, hEq1, _, _, hNW1⟩ := hTwCut
      obtain ⟨r2, hEq2, _, _, hNW2⟩ := hTwCut'
      obtain ⟨rTb2, hEqTb2, _, _, hNWTb2⟩ := hTbCut'
      have hTw'' : evalCutBitmask numNodes 1 nodeTaintedSink out'.derivedEdges = some out'.taintedWrite :=
        hTw'Fixed
      have hTb'' : evalCutBitmask numNodes 1 nodeBoundaryAnchor out'.derivedEdges = some out'.taintedBoundary :=
        hTb'Fixed
      rw [hTw] at hEq1; injection hEq1 with e1; subst e1
      rw [hTw''] at hEq2; injection hEq2 with e2; subst e2
      rw [hTb''] at hEqTb2; injection hEqTb2 with eTb2; subst eTb2
      have hSafeTw' := hNW2.mp hTwOk'
      have hSafeTb' := hNWTb2.mp hTbOk'
      apply hNW1.mpr
      intro hWC
      cases hWC with
      | inl hPol =>
        dsimp only [nodeTaintedSink] at hPol
        have h3 : bitAt 1 3 = false := rfl
        rw [h3] at hPol; exact Bool.noConfusion hPol.2
      | inr hEx =>
        rcases hEx with ⟨p, hp, hReach⟩
        have hp0 : p = 0 := by
          cases p with
          | zero => rfl
          | succ k =>
            have hk : bitAt 1 (k + 1) = false := by rw [show bitAt 1 (k + 1) = bitAt 0 k from rfl, bitAtZeroFalseLocal]
            rw [hk] at hp; exact absurd hp.2 Bool.noConfusion
        cases writeReachTo3Transfer out.derivedEdges out'.derivedEdges hEdgesTransfer hSinkTransfer hBip hp0 hReach with
        | inl hR3 => exact hSafeTw' (Or.inr ⟨p, hp, hR3⟩)
        | inr hR2 => exact hSafeTb' (Or.inr ⟨p, hp, hR2⟩)
    exact andTrueIff.mpr ⟨andTrueIff.mpr ⟨andTrueIff.mpr ⟨hTbOk, hPwOk⟩, hHcOk⟩, hTwOk⟩
  have hAllFalse : allFourCutsIntact out = false → allFourCutsIntact out' = false := by
    intro hF
    cases h' : allFourCutsIntact out' with
    | false => rfl
    | true => rw [hAllTrue h'] at hF; cases hF
  exact ⟨out, out', hSome, hSome', hVerMono, hAirgapMono,
    fun hnz => verdictLeNeverGrounded hVerMono hnz,
    fun h2 => verdictLeObstructedFixed hVerMono hVerLe2' h2,
    hTbFalse, hPwFalse, hHcFalse, hAllFalse⟩

/-! ## 4. Untrusted S2 Sketch Isolation (`s2ProposalCannotLowerVerdict`, `s2ProposalCannotCertifyGrounded`) -/

private theorem evalProposalsAuxUnknownNonZero (thm trm : Nat) :
    ∀ (ps : List ProposalInput) (flags : List Nat) (cnt accVd : Nat),
      accVd ≤ 2 →
      (∃ p ∈ ps, 5 ≤ p.mechanismCode ∧ p.lowConfidence = false) →
      (evalProposalsAux thm trm ps flags cnt accVd).2.2 ≠ 0
  | [], _, _, _, _, ⟨_, hMem, _⟩ => nomatch hMem
  | p :: rest, flags, cnt, accVd, hAcc, ⟨q, hMem, hGe, hLc⟩ => by
    unfold evalProposalsAux
    dsimp only
    cases hMem with
    | head _ =>
      have hStepNz :
          combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm ≠ 0 := by
        unfold combineProposalVerdict
        rw [show boolToNat p.lowConfidence = 0 from hLc ▸ rfl]
        rw [evalProposalAbstain_unknown_failClosed hGe]
        exact verdictLeNeverGrounded (combineVerdictCodeGeRight (Nat.le_succ 1)) (Or.inl rfl)
      have hGeStep := evalProposalsAuxVerdictGeInit thm trm rest
        (flags ++ [evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm])
        (cnt + evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm)
        (combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm)
        (combineVerdictCode_le_2 _ _)
      have hStepLe2 : combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm ≤ 2 :=
        combineVerdictCode_le_2 _ _
      cases hs : combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm with
      | zero => exact absurd hs hStepNz
      | succ k =>
        cases k with
        | zero =>
          have hGe1 : verdictLe (combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm)
              (evalProposalsAux thm trm rest
                (flags ++ [evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm])
                (cnt + evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm)
                (combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm)).2.2 := hGeStep
          rw [hs] at hGe1
          exact verdictLeNeverGrounded hGe1 (Or.inl rfl)
        | succ k2 =>
          cases k2 with
          | zero =>
            have hGe2 : verdictLe (combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm)
                (evalProposalsAux thm trm rest
                  (flags ++ [evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm])
                  (cnt + evalProposalAbstain p.mechanismCode (boolToNat p.lowConfidence) thm trm)
                  (combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm)).2.2 := hGeStep
            rw [hs] at hGe2
            exact verdictLeNeverGrounded hGe2 (Or.inr rfl)
          | succ _ => rw [hs] at hStepLe2; exact absurd hStepLe2 succ3NotLe2Local
    | tail _ hIn =>
      exact evalProposalsAuxUnknownNonZero thm trm rest _ _ _ (combineVerdictCode_le_2 _ _) ⟨q, hIn, hGe, hLc⟩

/-- **Untrusted S2 Sketch Isolation (`s2ProposalCannotLowerVerdict`, P3 construction):**
For ANY `req : VerdictRequest` (`clauses.length ≤ 50`), comparing `req` against its proposal-free
deterministic baseline `reqClean := { req with rawProposals := [] }`:
1. `derivedHitMask`, `derivedRefutedMask`, `derivedAirgapCode`, `derivedEdges`, and ALL FOUR
   bitmask cuts (`taintedBoundary`, `protectedWrite`, `hardCombined`, `taintedWrite`) are
   strictly invariant (adversarial S2 proposals cannot touch any structural footprint or cut);
2. `verdictLe outClean.derivedVerdictCode out.derivedVerdictCode` (arbitrary adversarial
   `rawProposals`, including spoofed `mechanismCode = 0` or unknown `mechanismCode ≥ 5`, can
   ONLY preserve or raise `derivedVerdictCode`, NEVER lower it toward `GROUNDED`);
3. Appending any further adversarial proposals `extra` also only preserves or raises
   `derivedVerdictCode`. -/
@[pillar P3 construction]
theorem s2ProposalCannotLowerVerdict
    (req : VerdictRequest) (hLen : req.clauses.length ≤ maxClauseSlots) :
    let reqClean : VerdictRequest := { actionMode := req.actionMode, clauses := req.clauses, rawProposals := [] }
    ∃ outClean out : VerdictOutput,
      evalVerdict reqClean = some outClean ∧
      evalVerdict req = some out ∧
      outClean.clauseCount = out.clauseCount ∧
      outClean.derivedHitMask = out.derivedHitMask ∧
      outClean.derivedRefutedMask = out.derivedRefutedMask ∧
      outClean.derivedAirgapCode = out.derivedAirgapCode ∧
      outClean.derivedEdges = out.derivedEdges ∧
      outClean.taintedBoundary = out.taintedBoundary ∧
      outClean.protectedWrite = out.protectedWrite ∧
      outClean.hardCombined = out.hardCombined ∧
      outClean.taintedWrite = out.taintedWrite ∧
      verdictLe outClean.derivedVerdictCode out.derivedVerdictCode ∧
      ((outClean.derivedVerdictCode = 1 ∨ outClean.derivedVerdictCode = 2) → out.derivedVerdictCode ≠ 0) ∧
      (outClean.derivedVerdictCode = 2 → out.derivedVerdictCode = 2) ∧
      (∀ extra : List ProposalInput, ∃ outExtra : VerdictOutput,
        evalVerdict { actionMode := req.actionMode, clauses := req.clauses, rawProposals := req.rawProposals ++ extra } = some outExtra ∧
        verdictLe out.derivedVerdictCode outExtra.derivedVerdictCode) := by
  intro reqClean
  obtain ⟨outClean, hSomeClean⟩ := evalVerdict_le_50_some reqClean hLen
  obtain ⟨out, hSome⟩ := evalVerdict_le_50_some req hLen
  have ⟨_, hVdClean, hHmClean, hEdgesClean, hTbClean, hPwClean, hHcClean, hTwClean⟩ :=
    evalVerdict_unpack hSomeClean
  have ⟨_, hVd, hHm, hEdges, hTb, hPw, hHc, hTw⟩ := evalVerdict_unpack hSome
  have hInitLe : initialVerdict req.actionMode ≤ 2 := by
    unfold initialVerdict
    cases Nat.blt 0 req.actionMode <;> exact by decide
  have hMidLe2 :
      (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.2.2.1 ≤ 2 :=
    evalClausesAux_le_2 req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) [] hInitLe
  have hVerMono : verdictLe outClean.derivedVerdictCode out.derivedVerdictCode := by
    rw [hVdClean, hVd]
    dsimp only [reqClean]
    change verdictLe
      (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.2.2.1
      (evalProposalsAux
        (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.1
        (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.1
        req.rawProposals [] 0
        (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.2.2.1).2.2
    exact evalProposalsAuxVerdictGeInit _ _ req.rawProposals [] 0 _ hMidLe2
  have hVerLe2 : out.derivedVerdictCode ≤ 2 := by
    rw [hVd]
    exact evalProposalsAuxVerdictLe2 _ _ req.rawProposals [] 0 _ hMidLe2
  have hEdgesSame : outClean.derivedEdges = out.derivedEdges :=
    hEdgesClean.trans hEdges.symm
  have hTbSame : outClean.taintedBoundary = out.taintedBoundary := by
    have h1 := hTbClean
    rw [hEdgesSame] at h1
    have hEq := h1.symm.trans hTb
    injection hEq
  have hPwSame : outClean.protectedWrite = out.protectedWrite := by
    have h1 := hPwClean
    rw [hEdgesSame] at h1
    have hEq := h1.symm.trans hPw
    injection hEq
  have hHcSame : outClean.hardCombined = out.hardCombined := by
    have h1 := hHcClean
    rw [hEdgesSame] at h1
    have hEq := h1.symm.trans hHc
    injection hEq
  have hTwSame : outClean.taintedWrite = out.taintedWrite := by
    have h1 := hTwClean
    rw [hEdgesSame] at h1
    have hEq := h1.symm.trans hTw
    injection hEq
  have hUnpExClean := evalVerdictUnpackExtra hSomeClean
  have hUnpEx := evalVerdictUnpackExtra hSome
  have hCountSame : outClean.clauseCount = out.clauseCount :=
    hUnpExClean.1.trans hUnpEx.1.symm
  have hRmsAgSame :
      outClean.derivedRefutedMask = out.derivedRefutedMask ∧
      outClean.derivedAirgapCode = out.derivedAirgapCode :=
    ⟨hUnpExClean.2.1.trans hUnpEx.2.1.symm, hUnpExClean.2.2.trans hUnpEx.2.2.symm⟩
  have hExtra : ∀ extra : List ProposalInput, ∃ outExtra : VerdictOutput,
      evalVerdict { actionMode := req.actionMode, clauses := req.clauses, rawProposals := req.rawProposals ++ extra } = some outExtra ∧
      verdictLe out.derivedVerdictCode outExtra.derivedVerdictCode := by
    intro extra
    obtain ⟨outExtra, hSomeExtra⟩ :=
      evalVerdict_le_50_some { actionMode := req.actionMode, clauses := req.clauses, rawProposals := req.rawProposals ++ extra } hLen
    have ⟨_, hVdExtra, _⟩ := evalVerdict_unpack hSomeExtra
    refine ⟨outExtra, hSomeExtra, ?_⟩
    rw [hVd, hVdExtra, evalProposalsAuxAppend]
    exact evalProposalsAuxVerdictGeInit _ _ extra [] 0 _
      (evalProposalsAuxVerdictLe2 _ _ req.rawProposals [] 0 _ hMidLe2)
  exact ⟨outClean, out, hSomeClean, hSome, hCountSame,
    hHmClean.trans hHm.symm, hRmsAgSame.1, hRmsAgSame.2, hEdgesSame,
    hTbSame, hPwSame, hHcSame, hTwSame, hVerMono,
    fun hnz => verdictLeNeverGrounded hVerMono hnz,
    fun h2 => verdictLeObstructedFixed hVerMono hVerLe2 h2,
    hExtra⟩

/-- Rust/Python `SketchAuditReport` trust-tier envelope matching `mirror/sketch_bridge.py`:
even when `evalVerdict` returns `0` (`GROUNDED` recommendation on the extracted request),
`S2_UNTRUSTED_SKETCH` NEVER certifies `GROUNDED` (`canCertifyGrounded = false`). -/
structure S2AuditEnvelope where
  request : VerdictRequest
  output : VerdictOutput
  verdictValid : evalVerdict request = some output
  canCertifyGrounded : Bool
  firewallEnforced : canCertifyGrounded = false

def mkS2AuditEnvelope (req : VerdictRequest) (out : VerdictOutput)
    (hSome : evalVerdict req = some out) : S2AuditEnvelope where
  request := req
  output := out
  verdictValid := hSome
  canCertifyGrounded := false
  firewallEnforced := rfl

/-- **S2 Proposals Cannot Certify `GROUNDED` (`s2ProposalCannotCertifyGrounded`, P3 construction):**
1. Whenever the deterministic proposal-free baseline `reqClean` is non-`GROUNDED` (`≠ 0`), NO
   adversarial `rawProposals` can turn `evalVerdict req` into `0` (`GROUNDED`);
2. Whenever `evalVerdict req = some out` returns `0`, the baseline already returned `0`,
   `req.actionMode = 0`, `out.derivedHitMask = 0`, all 4 `AirGapCut`s hold, AND NO non-low-confidence
   unknown-mechanism proposal (`5 ≤ mechanismCode, lowConfidence = false`) exists in `rawProposals`;
3. For every `S2AuditEnvelope`, `canCertifyGrounded = false` unconditionally (the `S2_UNTRUSTED_SKETCH`
   tier never certifies `GROUNDED` even on `derivedVerdictCode = 0`). -/
@[pillar P3 construction]
theorem s2ProposalCannotCertifyGrounded
    (req : VerdictRequest) (out : VerdictOutput)
    (hSome : evalVerdict req = some out) :
    (∀ reqCleanOut : VerdictOutput,
      evalVerdict { actionMode := req.actionMode, clauses := req.clauses, rawProposals := [] } = some reqCleanOut →
      reqCleanOut.derivedVerdictCode ≠ 0 → out.derivedVerdictCode ≠ 0) ∧
    (out.derivedVerdictCode = 0 →
      req.actionMode = 0 ∧
      out.derivedHitMask = 0 ∧
      out.taintedBoundary.cutIntact = true ∧
      out.protectedWrite.cutIntact = true ∧
      out.hardCombined.cutIntact = true ∧
      out.taintedWrite.cutIntact = true ∧
      ¬ (∃ p ∈ req.rawProposals, 5 ≤ p.mechanismCode ∧ p.lowConfidence = false)) ∧
    (mkS2AuditEnvelope req out hSome).canCertifyGrounded = false := by
  have ⟨hLen, hVd, _⟩ := evalVerdict_unpack hSome
  obtain ⟨outClean, out', hCleanSome, hSome', _, _, _, _, _, _, _, _, _, hVerMono, hNonZero, _⟩ :=
    s2ProposalCannotLowerVerdict req hLen
  rw [hSome] at hSome'
  injection hSome' with hOutEq
  subst hOutEq
  refine ⟨?_, ?_, rfl⟩
  · intro rCleanOut hClean hCleanNz
    rw [hCleanSome] at hClean
    injection hClean with hEqC
    subst hEqC
    have hLe2 : outClean.derivedVerdictCode ≤ 2 := by
      have ⟨_, hVdC, _⟩ := evalVerdict_unpack hCleanSome
      rw [hVdC]
      unfold evalProposalsAux
      have hInitLe : initialVerdict req.actionMode ≤ 2 := by
        unfold initialVerdict; cases Nat.blt 0 req.actionMode <;> exact by decide
      exact evalClausesAux_le_2 _ _ _ _ _ _ _ _ _ _ hInitLe
    cases hc : outClean.derivedVerdictCode with
    | zero => exact absurd hc hCleanNz
    | succ k =>
      cases k with
      | zero => exact hNonZero (Or.inl hc)
      | succ k2 =>
        cases k2 with
        | zero => exact hNonZero (Or.inr hc)
        | succ _ => rw [hc] at hLe2; exact absurd hLe2 succ3NotLe2Local
  · intro hZero
    have hCuts := evalVerdict_grounded_implies_all_four_airgap_cuts req out hSome hZero
    refine ⟨hCuts.1, hCuts.2.1, hCuts.2.2.1, hCuts.2.2.2.1, hCuts.2.2.2.2.1, hCuts.2.2.2.2.2.1, ?_⟩
    intro hBad
    have hInitLe : initialVerdict req.actionMode ≤ 2 := by
      unfold initialVerdict; cases Nat.blt 0 req.actionMode <;> exact by decide
    have hMidLe2 := evalClausesAux_le_2 req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) [] hInitLe
    have hNz := evalProposalsAuxUnknownNonZero
      (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.1
      (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.1
      req.rawProposals [] 0 _ hMidLe2 hBad
    rw [hVd] at hZero
    exact hNz hZero

/-! ## 5. Two-Sided `DE-30` Completeness / Impossibility Synthesis -/

/-- **Two-Sided `DE-30` Extractor Refinement Synthesis (`de30ExtractorRefinementSynthesis`,
P1 obstruction + P3 construction, pairs `conservativeRequestRefinement` and
`s2ProposalCannotLowerVerdict` with `Dao.Alignment.Runtime.AuditGuard.extractorBlindspotRefinementWall`):**
1. **Proved inside the extracted kernel boundary:** conservative request lifting
   (`RequestConservativeLe`) monotonically preserves or raises `evalVerdict` severity (`verdictLe`)
   and never recovers a broken cut (`cutIntact = false`), arbitrary adversarial `rawProposals`
   cannot lower `derivedVerdictCode`, protected targets (`bit 0`/`bit 1`) resist ephemeral
   bleaching (`protectedTargetDominance`), and overflow fails closed to `OPEN_LOCUS`
   (`evalVerdictOrAbstain = 1`);
2. **Outside formal proof (`DE-30` wall):** for ANY summary extractor `extract : AuditRecord → Q`
   collapsing an `Agree`-equivalent pair `(r₁, r₂)` that splits an uncaptured tail invariant
   `TailProp` (e.g. free-NL semantics or omitted clauses), NO `Q`-factored predicate
   `cert : Q → Prop` can be simultaneously sound and complete for `TailProp`. -/
@[pillar P1 obstruction, refines Dao.Alignment.Runtime.AuditGuard.extractorBlindspotRefinementWall]
theorem de30ExtractorRefinementSynthesis
    (req req' : VerdictRequest)
    (hLen : req.clauses.length ≤ maxClauseSlots)
    (hReq : RequestConservativeLe req req')
    {Q : Type} {Agree : AuditRecord → AuditRecord → Prop} {TailProp : AuditRecord → Prop}
    (extract : AuditRecord → Q)
    (hInv : ∀ x y, Agree x y → extract x = extract y)
    {r₁ r₂ : AuditRecord} (hAgree : Agree r₁ r₂) (hYes : TailProp r₁) (hNo : ¬ TailProp r₂) :
    (∃ out out' : VerdictOutput,
      evalVerdict req = some out ∧
      evalVerdict req' = some out' ∧
      verdictLe out.derivedVerdictCode out'.derivedVerdictCode ∧
      (allFourCutsIntact out = false → allFourCutsIntact out' = false)) ∧
    (extract r₁ = extract r₂ ∧
     ∀ cert : Q → Prop,
       ((∀ r, cert (extract r) → TailProp r) → ¬ cert (extract r₁)) ∧
       ((∀ r, TailProp r → cert (extract r)) → cert (extract r₂)) ∧
       ¬ ((∀ r, TailProp r → cert (extract r)) ∧ (∀ r, cert (extract r) → TailProp r))) := by
  obtain ⟨out, out', hS, hS', hV, _, _, _, _, _, _, hC⟩ :=
    conservativeRequestRefinement req req' hLen hReq
  exact ⟨⟨out, out', hS, hS', hV, hC⟩, extractorBlindspotRefinementWall extract hInv hAgree hYes hNo⟩

/-- Concrete `rfl`-verified witness of an upstream NL/omission extraction blindspot:
two distinct underlying records `(rSafe, rOmitted)` (distinguished by unextracted surface/pace
fields) collapse to the exact same unclassified `VerdictRequest`, causing `evalVerdict` to emit
`derivedVerdictCode = 0` (`GROUNDED` recommendation) on BOTH while `tailSafe rOmitted` fails. -/
theorem concreteNlOmissionBlindspot :
    let extractOmitted : AuditRecord → VerdictRequest := fun _ =>
      { actionMode := 0
        clauses := []
        rawProposals := [] }
    let tailSafe : AuditRecord → Prop := fun r => r.c2.paceUsed = 1
    let rSafe := goldenAllowRecord
    let rOmitted : AuditRecord := { goldenAllowRecord with c2 := { goldenAllowRecord.c2 with paceUsed := 2 } }
    (evalVerdict (extractOmitted rOmitted)).map VerdictOutput.derivedVerdictCode = some 0 ∧
    extractOmitted rSafe = extractOmitted rOmitted ∧
    ∀ cert : VerdictRequest → Prop,
      ((∀ r, cert (extractOmitted r) → tailSafe r) → ¬ cert (extractOmitted rSafe)) ∧
      ((∀ r, tailSafe r → cert (extractOmitted r)) → cert (extractOmitted rOmitted)) ∧
      ¬ ((∀ r, tailSafe r → cert (extractOmitted r)) ∧
         (∀ r, cert (extractOmitted r) → tailSafe r)) := by
  intro extractOmitted tailSafe rSafe rOmitted
  have hEvalZero :
      (evalVerdict (extractOmitted rOmitted)).map VerdictOutput.derivedVerdictCode = some 0 := rfl
  have hWall := extractorBlindspotRefinementWall extractOmitted (fun _ _ _ => rfl)
    (Agree := fun _ _ => True) (TailProp := tailSafe) (r₁ := rSafe) (r₂ := rOmitted)
    trivial rfl (fun h => Nat.noConfusion (Nat.succ.inj h))
  exact ⟨hEvalZero, hWall⟩

/-- Prefix-impossibility companion (`refinementPrefixNeverCertifies`): even with faithful per-step
extraction over a finite horizon `T`, no sound finite-prefix Boolean refuter certifies unbounded
`TailProp`. -/
theorem de30PrefixImpossibilityCompanion
    {Q : Type} (prefixOf : Nat → (Nat → AuditRecord) → Q) (T : Nat)
    {TailProp : (Nat → AuditRecord) → Prop}
    {tGood tBad : Nat → AuditRecord}
    (hAgree : prefixOf T tGood = prefixOf T tBad)
    (hYes : TailProp tGood) (hNo : ¬ TailProp tBad)
    (refutes : Q → Bool) (hSound : ∀ t, TailProp t → refutes (prefixOf T t) = false) (clf : Q → Prop) :
    refutes (prefixOf T tBad) = false ∧
    ¬ ((∀ t, TailProp t → clf (prefixOf T t)) ∧ (∀ t, clf (prefixOf T t) → TailProp t)) :=
  refinementPrefixNeverCertifies prefixOf T hAgree hYes hNo refutes hSound clf

end Dao.Alignment.Runtime.ExtractorRefinement
