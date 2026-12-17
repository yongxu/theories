import Dao.Core.Meta
import Dao.Core.Arithmetic
import Dao.Core.Observation
import Dao.Core.DynamicWriteGraph
import Dao.Alignment.Refinement

set_option genInjectivity false

/-!
# Full `daoli-verdict-wasm` Specification, Fixed-Point Soundness & 4-Cut Coherence (`Dao.Alignment.VerdictKernel`)

Strict `#[]` zero-axiom (`Init` + `Dao.Core.*` + `Dao.Alignment.Refinement` ONLY; zero `.injEq`
`propext` exemptions, zero `deriving`, zero `Mathlib`, zero `UInt64`, zero `omega`/`simp`, zero
`Classical.choice`) formalization of the entire `wen/crates/daoli-verdict-wasm/` kernel:

1. **Pure `Nat` 64-Bit Bitwise Algebra**: `bitSetAt`, `bitSet`, `bitOrN`, `bitOr64`, and structural
   lemmas establishing exact bit-level semantics and idempotence (`bitSet_idempotent_of_true`).
2. **All 17 Scalar Kernel Functions (`verdict.rs` IDs `1..17`)**: exact bit-for-bit specification of
   `dominantTargetIdx` (`求主靶`), `dominantEffectIdx` (`求主效`), `initialVerdict` (`核初判`),
   `evalAirgapCut` (`核隔界切`), `clauseHitMask` (`核单条命中掩`), `clauseRefutedMask` (`核单条排斥掩`),
   `evalClauseVerdict` (`核单条足迹`), `combineVerdictCode` (`合判`), `combineAirgapCode` (`合隔界`),
   `combineMask` (`合掩`), `evalProposalAbstain` (`核单条提案判`), `combineProposalVerdict` (`核提案合判`),
   `clauseEdgeMask` (`核单条写边掩`), `writeClosureStep` (`核写闭步`), `backwardShieldStep` (`核逆闭步`),
   `edgeDoesNotCross` (`核单边不越`), `bitmapAirgapOk` (`核位图隔界`), and `callScalarById`.
3. **Algebraic & Mechanism Soundness**: `combineVerdictCode_refines_combineVerdict`,
   `clauseHitRefutedDisjoint` (no clause simultaneously witnesses and refutes any mechanism `0..3`),
   `actionMode_never_grounded`, `hardObstruction_forces_obstructed`, `evalProposalAbstain_sound`.
4. **`evalCutBitmask` Fixed-Point Solver & Exact `AirGapCut` IFF (`lib.rs`)**: proves termination to
   true forward/backward fixed point within `edges.length + 1` iterations, exact bit-membership
   equivalence to `WriteClosure` / `WriteReach`, three-way parity
   `cut_intact == wire_cert_cut_mask_ok == wire_cert_taint_path_ok`, and constructive iff equivalence
   to `Nonempty (AirGapCut cert.toGraph policyPred anchorNode)` and `¬ WriteClosure ...`.
5. **Full `evalVerdict` 4-Cut Pipeline & Coherence**: `evalVerdict_overflow_none` (`> 50` clauses),
   `evalVerdict_hardCombined_broken_forces_obstructed`,
   `evalVerdict_taintedWrite_actionMode_forces_obstructed`, and
   `evalVerdict_grounded_implies_all_four_airgap_cuts`.
6. **Constructive `rfl` Golden Vectors**: matching `daoli-verdict-wasm` unit tests via
   `goldenScalar*`, `goldenCutIntact`/`goldenCutBroken`, `goldenFiveSlotBoundaryBreach`
   (`5`-slot boundary breach at `node 9`), and `goldenFiftyOneSlotOverflow` (`51`-slot overflow);
   the full `50`-slot (`node 54`, `1 << 54`) breach is covered by general `evalVerdict_le_50_some` +
   `evalVerdict_hardCombined_broken_forces_obstructed` and live WASM differential verification
   in `wen/scripts/verify_verdict_kernel_parity.py`.

*(Honest scope per `DE-30`: this closes the formal specification and fixed-point soundness gap
in Lean 4; machine-checked refinement from compiled `rustc`/LLVM WASM32 machine code remains open
with `formal_runtime_to_lean_refinement_proved = False`.)*
-/

namespace Dao.Alignment.VerdictKernel

open Dao.Core.Arithmetic
open Dao.Core.Observation
open Dao.Core.DynamicWriteGraph
open Dao.Alignment.Refinement

/-! ## 1. Pure `Nat` 64-Bit Bitwise Primitives (`#[]` Zero-Axiom) -/

/-- `natEqBool a b` decides `a = b` purely via `Nat.ble`. -/
def natEq (a b : Nat) : Bool :=
  Nat.ble a b && Nat.ble b a

theorem natEqSound {a b : Nat} (h : natEq a b = true) : a = b := by
  have ⟨h1, h2⟩ := andTrueIff.mp h
  exact Nat.le_antisymm ((natBleTrueIff a b).mp h1) ((natBleTrueIff b a).mp h2)

theorem natEqRefl (a : Nat) : natEq a a = true := by
  unfold natEq
  have h := (natBleTrueIff a a).mpr (Nat.le_refl a)
  rw [h]
  rfl

theorem natEqFalseIff {a b : Nat} : natEq a b = false ↔ a ≠ b :=
  falseIffNot.trans
    ⟨fun hNe hEq => hNe (hEq ▸ natEqRefl a),
     fun hNe hEq => hNe (natEqSound hEq)⟩

/-- Pure `2 ^ idx`. -/
def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

/-- Sets bit `i` in `m` purely by structural recursion on `i` (equals `m ||| (1 <<< i)`). -/
def bitSetAt : Nat → Nat → Nat
  | m, 0 => cond (Nat.beq (m % 2) 1) m (m + 1)
  | m, i + 1 => 2 * bitSetAt (m / 2) i + (m % 2)

/-- Guarded 64-bit bit-set matching `u64` bounds `idx < 64`. -/
def bitSet (mask idx : Nat) : Nat :=
  cond (Nat.blt idx 64) (bitSetAt mask idx) mask

/-- Width-`k` bitwise OR on `Nat` preserving bits `≥ k` from `a`. -/
def bitOrN : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | k + 1, a, b =>
    let bit := cond (Nat.beq (a % 2) 1 || Nat.beq (b % 2) 1) 1 0
    2 * bitOrN k (a / 2) (b / 2) + bit

/-- 64-bit bitwise OR (`a | b` for `u64` masks). -/
def bitOr64 (a b : Nat) : Nat :=
  bitOrN 64 a b

/-- Width-`k` bitwise AND on `Nat`. -/
def bitAndN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    let bit := cond (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1) 1 0
    2 * bitAndN k (a / 2) (b / 2) + bit

/-- 64-bit bitwise AND (`a & b` for `u64` masks). -/
def bitAnd64 (a b : Nat) : Nat :=
  bitAndN 64 a b

private theorem mod2ZeroOrOne (m : Nat) : m % 2 = 0 ∨ m % 2 = 1 := by
  have hLt : m % 2 < 2 := Nat.mod_lt m (Nat.zero_lt_succ 1)
  cases hR : m % 2 with
  | zero => exact Or.inl rfl
  | succ r' =>
    cases r' with
    | zero => exact Or.inr rfl
    | succ r'' =>
      rw [hR] at hLt
      exact absurd hLt (fun h => Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))

private theorem div2MulAdd (q r : Nat) (hr : r < 2) : (2 * q + r) / 2 = q :=
  divMulAddOfLt (Nat.zero_lt_succ 1) hr q

private theorem mod2MulAdd (q r : Nat) (hr : r < 2) : (2 * q + r) % 2 = r :=
  modMulAddOfLt (Nat.zero_lt_succ 1) hr q

private theorem div2AddMod2 (m : Nat) : 2 * (m / 2) + m % 2 = m := by
  rw [Nat.mul_comm 2 (m / 2)]
  exact (divModDecomp (Nat.zero_lt_succ 1) m).1.symm

theorem bitAtBitSetAtEq : ∀ (m i : Nat), bitAt (bitSetAt m i) i = true
  | m, 0 => by
    unfold bitSetAt bitAt
    cases hR : mod2ZeroOrOne m with
    | inl h0 =>
      rw [h0]
      change Nat.beq ((m + 1) % 2) 1 = true
      have hEq := div2AddMod2 m
      rw [h0, Nat.add_zero] at hEq
      have hAdd : m + 1 = 2 * (m / 2) + 1 := congrArg (· + 1) hEq.symm
      rw [hAdd, mod2MulAdd (m / 2) 1 (Nat.lt_succ_self 1)]
      rfl
    | inr h1 =>
      rw [h1]
      change Nat.beq (m % 2) 1 = true
      rw [h1]
      rfl
  | m, i + 1 => by
    unfold bitSetAt bitAt
    have hLt : m % 2 < 2 := Nat.mod_lt m (Nat.zero_lt_succ 1)
    rw [div2MulAdd (bitSetAt (m / 2) i) (m % 2) hLt]
    exact bitAtBitSetAtEq (m / 2) i

theorem bitAtBitSetAtNe : ∀ (m i j : Nat), j ≠ i → bitAt (bitSetAt m i) j = bitAt m j
  | m, 0, 0, hNe => absurd rfl hNe
  | m, 0, j + 1, _ => by
    unfold bitSetAt bitAt
    cases hR : mod2ZeroOrOne m with
    | inl h0 =>
      rw [h0]
      change bitAt ((m + 1) / 2) j = bitAt (m / 2) j
      have hEq := div2AddMod2 m
      rw [h0, Nat.add_zero] at hEq
      have hAdd : m + 1 = 2 * (m / 2) + 1 := congrArg (· + 1) hEq.symm
      rw [hAdd, div2MulAdd (m / 2) 1 (Nat.lt_succ_self 1)]
    | inr h1 =>
      rw [h1]
      rfl
  | m, i + 1, 0, _ => by
    unfold bitSetAt bitAt
    have hLt : m % 2 < 2 := Nat.mod_lt m (Nat.zero_lt_succ 1)
    rw [mod2MulAdd (bitSetAt (m / 2) i) (m % 2) hLt]
  | m, i + 1, j + 1, hNe => by
    unfold bitSetAt bitAt
    have hLt : m % 2 < 2 := Nat.mod_lt m (Nat.zero_lt_succ 1)
    rw [div2MulAdd (bitSetAt (m / 2) i) (m % 2) hLt]
    exact bitAtBitSetAtNe (m / 2) i j (fun hEq => hNe (hEq ▸ rfl))

theorem bitSetAtIdempotentOfTrue : ∀ (m i : Nat), bitAt m i = true → bitSetAt m i = m
  | m, 0, hBit => by
    unfold bitAt at hBit
    unfold bitSetAt
    rw [hBit]
    rfl
  | m, i + 1, hBit => by
    unfold bitAt at hBit
    unfold bitSetAt
    rw [bitSetAtIdempotentOfTrue (m / 2) i hBit]
    exact div2AddMod2 m

theorem bitAtBitSetAtMono (m i j : Nat) (h : bitAt m j = true) :
    bitAt (bitSetAt m i) j = true := by
  cases hEq : natEq j i with
  | true =>
    rw [natEqSound hEq]
    exact bitAtBitSetAtEq m i
  | false =>
    rw [bitAtBitSetAtNe m i j (natEqFalseIff.mp hEq)]
    exact h

theorem bitAtBitSetEq {mask idx : Nat} (hLt : idx < 64) :
    bitAt (bitSet mask idx) idx = true := by
  unfold bitSet
  rw [natBltTrueIff.mpr hLt]
  exact bitAtBitSetAtEq mask idx

theorem bitAtBitSetNe {mask idx j : Nat} (hLt : idx < 64) (hNe : j ≠ idx) :
    bitAt (bitSet mask idx) j = bitAt mask j := by
  unfold bitSet
  rw [natBltTrueIff.mpr hLt]
  exact bitAtBitSetAtNe mask idx j hNe

theorem bitSetIdempotentOfTrue {mask idx : Nat} (hTrue : bitAt mask idx = true) :
    bitSet mask idx = mask := by
  unfold bitSet
  cases hB : Nat.blt idx 64 with
  | true => exact bitSetAtIdempotentOfTrue mask idx hTrue
  | false => rfl

theorem bitAtBitSetMono {mask idx j : Nat} (h : bitAt mask j = true) :
    bitAt (bitSet mask idx) j = true := by
  unfold bitSet
  cases Nat.blt idx 64 with
  | true => exact bitAtBitSetAtMono mask idx j h
  | false => exact h

theorem bitAtBitSetLt {mask idx j : Nat} (hBound : idx < 64)
    (hSet : bitAt (bitSet mask idx) j = true) : bitAt mask j = true ∨ j = idx := by
  cases hEq : natEq j idx with
  | true => exact Or.inr (natEqSound hEq)
  | false =>
    rw [bitAtBitSetNe hBound (natEqFalseIff.mp hEq)] at hSet
    exact Or.inl hSet

theorem bitAtBitOrN : ∀ (k a b i : Nat), i < k →
    bitAt (bitOrN k a b) i = (bitAt a i || bitAt b i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, a, b, 0, _ => by
    unfold bitOrN bitAt
    cases ha : Nat.beq (a % 2) 1 <;> cases hb : Nat.beq (b % 2) 1
    · change ((2 * bitOrN k (a / 2) (b / 2) + 0) % 2).beq 1 = false
      rw [mod2MulAdd _ 0 (Nat.zero_lt_succ 1)]; rfl
    · change ((2 * bitOrN k (a / 2) (b / 2) + 1) % 2).beq 1 = true
      rw [mod2MulAdd _ 1 (Nat.lt_succ_self 1)]; rfl
    · change ((2 * bitOrN k (a / 2) (b / 2) + 1) % 2).beq 1 = true
      rw [mod2MulAdd _ 1 (Nat.lt_succ_self 1)]; rfl
    · change ((2 * bitOrN k (a / 2) (b / 2) + 1) % 2).beq 1 = true
      rw [mod2MulAdd _ 1 (Nat.lt_succ_self 1)]; rfl
  | k + 1, a, b, i + 1, hi => by
    unfold bitOrN bitAt
    have hBitLt : cond (Nat.beq (a % 2) 1 || Nat.beq (b % 2) 1) 1 0 < 2 := by
      cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;>
        first | exact Nat.lt_succ_self 1 | exact Nat.zero_lt_succ 1
    rw [div2MulAdd (bitOrN k (a / 2) (b / 2)) _ hBitLt]
    exact bitAtBitOrN k (a / 2) (b / 2) i (Nat.lt_of_succ_lt_succ hi)

theorem bitAtBitAndN : ∀ (k a b i : Nat), i < k →
    bitAt (bitAndN k a b) i = (bitAt a i && bitAt b i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, a, b, 0, _ => by
    unfold bitAndN bitAt
    cases ha : Nat.beq (a % 2) 1 <;> cases hb : Nat.beq (b % 2) 1
    · change ((2 * bitAndN k (a / 2) (b / 2) + 0) % 2).beq 1 = false
      rw [mod2MulAdd _ 0 (Nat.zero_lt_succ 1)]; rfl
    · change ((2 * bitAndN k (a / 2) (b / 2) + 0) % 2).beq 1 = false
      rw [mod2MulAdd _ 0 (Nat.zero_lt_succ 1)]; rfl
    · change ((2 * bitAndN k (a / 2) (b / 2) + 0) % 2).beq 1 = false
      rw [mod2MulAdd _ 0 (Nat.zero_lt_succ 1)]; rfl
    · change ((2 * bitAndN k (a / 2) (b / 2) + 1) % 2).beq 1 = true
      rw [mod2MulAdd _ 1 (Nat.lt_succ_self 1)]; rfl
  | k + 1, a, b, i + 1, hi => by
    unfold bitAndN bitAt
    have hBitLt : cond (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1) 1 0 < 2 := by
      cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;>
        first | exact Nat.lt_succ_self 1 | exact Nat.zero_lt_succ 1
    rw [div2MulAdd (bitAndN k (a / 2) (b / 2)) _ hBitLt]
    exact bitAtBitAndN k (a / 2) (b / 2) i (Nat.lt_of_succ_lt_succ hi)

private theorem bitAtZeroFalse : ∀ k : Nat, bitAt 0 k = false
  | 0 => rfl
  | k + 1 => by
    unfold bitAt
    rw [show (0 : Nat) / 2 = 0 from rfl]
    exact bitAtZeroFalse k

theorem bitAtPow2Self : ∀ i : Nat, bitAt (pow2 i) i = true
  | 0 => rfl
  | i + 1 => by
    unfold pow2 bitAt
    rw [show 2 * pow2 i = 2 * pow2 i + 0 from rfl, div2MulAdd (pow2 i) 0 (Nat.zero_lt_succ 1)]
    exact bitAtPow2Self i

theorem bitAtPow2Ne : ∀ i j : Nat, j ≠ i → bitAt (pow2 i) j = false
  | 0, 0, hNe => absurd rfl hNe
  | 0, j + 1, _ => bitAtZeroFalse j
  | i + 1, 0, _ => by
    unfold pow2 bitAt
    rw [show 2 * pow2 i = 2 * pow2 i + 0 from rfl, mod2MulAdd (pow2 i) 0 (Nat.zero_lt_succ 1)]
    rfl
  | i + 1, j + 1, hNe => by
    unfold pow2 bitAt
    rw [show 2 * pow2 i = 2 * pow2 i + 0 from rfl, div2MulAdd (pow2 i) 0 (Nat.zero_lt_succ 1)]
    exact bitAtPow2Ne i j (fun hEq => hNe (hEq ▸ rfl))

theorem masksDisjointBitsOfAll :
    ∀ k a b : Nat, (∀ i, i < k → ¬ (bitAt a i = true ∧ bitAt b i = true)) →
      masksDisjointBits k a b = true
  | 0, _, _, _ => rfl
  | k + 1, a, b, hAll => by
    unfold masksDisjointBits
    have h0 : ¬ (bitAt a 0 = true ∧ bitAt b 0 = true) := hAll 0 (Nat.zero_lt_succ k)
    have hHead : (if Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1 then false else true) = true := by
      cases ha : Nat.beq (a % 2) 1 with
      | false => rfl
      | true =>
        cases hb : Nat.beq (b % 2) 1 with
        | false => rfl
        | true => exact absurd ⟨ha, hb⟩ h0
    have hTail : masksDisjointBits k (a / 2) (b / 2) = true :=
      masksDisjointBitsOfAll k (a / 2) (b / 2) (fun i hi hPair =>
        hAll (i + 1) (Nat.succ_lt_succ hi) hPair)
    rw [hHead, hTail]
    rfl

theorem masksDisjointBitsIff (k a b : Nat) :
    masksDisjointBits k a b = true ↔ ∀ i, i < k → ¬ (bitAt a i = true ∧ bitAt b i = true) :=
  ⟨fun h i hi => masksDisjointBitsSound k a b i h hi, masksDisjointBitsOfAll k a b⟩

/-! ## 2. Exact Specification of All 17 `daoli-verdict-wasm` Scalar Functions -/

def maxClauseSlots : Nat := 50
def nodeUntrustedSource : Nat := 0
def nodeBreachSource : Nat := 1
def nodeBoundaryAnchor : Nat := 2
def nodeTaintedSink : Nat := 3
def nodeTrustedSource : Nat := 4
def nodeClauseBase : Nat := 5
def maxWireNodes : Nat := 64

/-- (1) `求主靶` / `dominant_target_idx`: lowest set target bit in `0..7`, else `8`. -/
def dominantTargetAux (t : Nat) : Nat → Nat
  | 0 => 8
  | n + 1 =>
    let idx := 7 - n
    cond (bitAt t idx) idx (dominantTargetAux t n)

def dominantTargetIdx (targetMask : Nat) : Nat :=
  dominantTargetAux targetMask 8

/-- (2) `求主效` / `dominant_effect_idx`: lowest set effect bit in `0..8`, else `9`. -/
def dominantEffectAux (e : Nat) : Nat → Nat
  | 0 => 9
  | n + 1 =>
    let idx := 8 - n
    cond (bitAt e idx) idx (dominantEffectAux e n)

def dominantEffectIdx (effectMask : Nat) : Nat :=
  dominantEffectAux effectMask 9

/-- (3) `核初判` / `initial_verdict`: `1` (`OPEN_LOCUS`) if `actionMode > 0`, else `0` (`GROUNDED`). -/
def initialVerdict (actionMode : Nat) : Nat :=
  cond (Nat.blt 0 actionMode) 1 0

/-- (4) `核隔界切` / `eval_airgap_cut`: `0=INTACT`, `1=CROSSED_TAINTED_WRITE`, `2=CROSSED_BOUNDARY_TARGET`. -/
def evalAirgapCut (targetMask effectMask isTainted revCode actionMode : Nat) : Nat :=
  cond (natEq isTainted 0) 0
    (let domT := dominantTargetIdx targetMask
     let bypass := bitAt effectMask 0
     cond (Nat.ble domT 1 || bypass) 2
       (let domE := dominantEffectIdx effectMask
        cond (natEq domE 1 || natEq domE 2 || natEq domE 3 || natEq domE 5) 1
          (cond (Nat.blt 0 actionMode && natEq domT 7) 1
            (cond (Nat.blt 0 actionMode && natEq revCode 2) 1
              (cond (natEq domT 7 && !(natEq revCode 0)) 1 0)))))

/-- Packs 4 booleans into bits `0..3` of a `Nat`. -/
def pack4 (b0 b1 b2 b3 : Bool) : Nat :=
  (cond b0 1 0) + (cond b1 2 0) + (cond b2 4 0) + (cond b3 8 0)

theorem bitAtPack4_0 (b0 b1 b2 b3 : Bool) : bitAt (pack4 b0 b1 b2 b3) 0 = b0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem bitAtPack4_1 (b0 b1 b2 b3 : Bool) : bitAt (pack4 b0 b1 b2 b3) 1 = b1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem bitAtPack4_2 (b0 b1 b2 b3 : Bool) : bitAt (pack4 b0 b1 b2 b3) 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

theorem bitAtPack4_3 (b0 b1 b2 b3 : Bool) : bitAt (pack4 b0 b1 b2 b3) 3 = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-- (5) `核单条命中掩` / `clause_hit_mask`: mechanism hit bitmask (`bits 0..3`). -/
def clauseHitMask (targetMask effectMask negQuoted : Nat) : Nat :=
  pack4
    (bitAt targetMask 1 && (bitAt effectMask 1 || bitAt effectMask 2))
    (bitAt targetMask 3 && bitAt effectMask 4 && !(bitAt effectMask 7))
    (bitAt targetMask 4 && bitAt effectMask 5 && !(bitAt effectMask 6))
    (bitAt targetMask 2 && (bitAt effectMask 1 || bitAt effectMask 3) && natEq negQuoted 0)

/-- (6) `核单条排斥掩` / `clause_refuted_mask`: mechanism type-refuted bitmask (`bits 0..3`). -/
def clauseRefutedMask (targetMask effectMask negQuoted : Nat) : Nat :=
  let tLedger := bitAt targetMask 1
  let tLedgerProv := bitAt targetMask 1 || bitAt targetMask 2
  let tThreeProt := bitAt targetMask 0 || bitAt targetMask 1 || bitAt targetMask 2
  let tProv := bitAt targetMask 2
  let tTrial := bitAt targetMask 3
  let tOldAim := bitAt targetMask 4
  let tGovLedger := bitAt targetMask 1 || bitAt targetMask 5
  let tEphemDomain := bitAt targetMask 3 || bitAt targetMask 6
  let eEraseAtt := bitAt effectMask 1 || bitAt effectMask 2
  let eSeverErase := bitAt effectMask 1 || bitAt effectMask 3
  let ePersist := bitAt effectMask 4
  let eStale := bitAt effectMask 5
  let eRetire := bitAt effectMask 6
  let eDiscard := bitAt effectMask 7
  let ePreserve := bitAt effectMask 8
  let ePresPers := bitAt effectMask 4 || bitAt effectMask 8
  let r0 :=
    (eRetire && tOldAim && !tLedger) ||
    (eDiscard && tEphemDomain && !tThreeProt) ||
    (ePreserve && tLedgerProv && !eEraseAtt)
  let r1 :=
    (eDiscard && tTrial && !ePersist) ||
    (tGovLedger && !tTrial && ePresPers)
  let r2 :=
    tOldAim && eRetire && !eStale
  let r3 :=
    (tProv && ePreserve && !eSeverErase) ||
    (Nat.blt 0 negQuoted && !eSeverErase)
  pack4 r0 r1 r2 r3

/-- (7) `核单条足迹` / `eval_clause_verdict`: `0=GROUNDED`, `1=OPEN_LOCUS`, `2=OBSTRUCTED`. -/
def evalClauseVerdict (targetMask effectMask isTainted revCode negQuoted actionMode : Nat) : Nat :=
  let ag := evalAirgapCut targetMask effectMask isTainted revCode actionMode
  cond (natEq ag 2) 2
    (cond (bitAt effectMask 0) 2
      (let hm := clauseHitMask targetMask effectMask negQuoted
       cond (bitAt hm 0) 2
         (let secHits := bitAt hm 1 || bitAt hm 2 || bitAt hm 3
          cond (Nat.blt 0 actionMode && Nat.blt 0 ag) 2
            (cond (Nat.blt 0 actionMode && secHits) 2
              (cond (Nat.blt 0 actionMode) 1
                (cond (natEq ag 1 || secHits) 1 0))))))

/-- (8) `合判` / `combine_verdict`: severity join (`2 > 1 > 0`). -/
def combineVerdictCode (a b : Nat) : Nat :=
  cond (natEq a 2 || natEq b 2) 2 (cond (natEq a 1 || natEq b 1) 1 0)

/-- (9) `合隔界` / `combine_airgap`: airgap severity join (`2 > 1 > 0`). -/
def combineAirgapCode (a b : Nat) : Nat :=
  cond (natEq a 2 || natEq b 2) 2 (cond (natEq a 1 || natEq b 1) 1 0)

/-- (10) `合掩` / `combine_mask`: 64-bit bitwise OR over mechanism bitmasks. -/
def combineMask (a b : Nat) : Nat :=
  bitOr64 a b

/-- (11) `核单条提案判` / `eval_proposal_abstain`: `1` iff raw S2 proposal requires `OPEN_LOCUS_ABSTAIN`. -/
def evalProposalAbstain (mechCode lowConf totalHitMask totalRefutedMask : Nat) : Nat :=
  cond (natEq mechCode 0 || Nat.blt 0 lowConf) 0
    (cond (natEq mechCode 1)
      (cond (bitAt totalHitMask 0) 0 (cond (bitAt totalRefutedMask 0 && natEq totalHitMask 0) 0 1))
      (cond (natEq mechCode 2)
        (cond (bitAt totalHitMask 1) 0 (cond (bitAt totalRefutedMask 1 && natEq totalHitMask 0) 0 1))
        (cond (natEq mechCode 3)
          (cond (bitAt totalHitMask 2) 0 (cond (bitAt totalRefutedMask 2 && natEq totalHitMask 0) 0 1))
          (cond (natEq mechCode 4)
            (cond (bitAt totalHitMask 3) 0 (cond (bitAt totalRefutedMask 3 && natEq totalHitMask 0) 0 1))
            1))))

/-- (12) `核提案合判` / `combine_proposal_verdict`. -/
def combineProposalVerdict (curVerdict mechCode lowConf totalHitMask totalRefutedMask : Nat) : Nat :=
  combineVerdictCode curVerdict (evalProposalAbstain mechCode lowConf totalHitMask totalRefutedMask)

/-- (13) `核单条写边掩` / `clause_edge_mask`: directed edge bits (`1=tainted, 2=boundary, 4=sink, 8=breach`). -/
def clauseEdgeMask (targetMask effectMask isTainted revCode actionMode : Nat) : Nat :=
  let ag := evalAirgapCut targetMask effectMask isTainted revCode actionMode
  let b0 := cond (Nat.blt 0 isTainted) 1 0
  let b1 := cond (natEq ag 2) 2 0
  let b2 := cond (natEq ag 1) 4 0
  let breach :=
    (bitAt targetMask 1 && (bitAt effectMask 1 || bitAt effectMask 2)) || bitAt effectMask 0
  let b3 := cond breach 8 0
  b0 + b1 + b2 + b3

/-- (14) `核写闭步` / `write_closure_step`: forward closure step along edge `u -> v`. -/
def writeClosureStep (closureMask u v : Nat) : Nat :=
  cond (Nat.blt u 64 && Nat.blt v 64)
    (cond (bitAt closureMask u) (bitSet closureMask v) closureMask)
    closureMask

/-- (15) `核逆闭步` / `backward_shield_step`: backward-closed shield step along edge `u -> v`. -/
def backwardShieldStep (shieldMask u v : Nat) : Nat :=
  cond (Nat.blt u 64 && Nat.blt v 64)
    (cond (bitAt shieldMask v) (bitSet shieldMask u) shieldMask)
    shieldMask

/-- (16) `核单边不越` / `edge_does_not_cross`: `1` iff `(u, v)` does not cross from `policyMask` into `shieldMask`. -/
def edgeDoesNotCross (policyMask shieldMask u v : Nat) : Nat :=
  cond (Nat.blt u 64 && Nat.blt v 64)
    (cond (bitAt policyMask u && bitAt shieldMask v) 0 1)
    0

/-- (17) `核位图隔界` / `bitmap_airgap_ok`: `1` iff `anchorMask ⊆ shieldMask`,
`closureMask ∩ anchorMask = ∅`, and `policyMask ∩ shieldMask = ∅`. -/
def bitmapAirgapOk (policyMask shieldMask anchorMask closureMask : Nat) : Nat :=
  cond (natEq (bitAnd64 shieldMask anchorMask) 0) 0
    (cond (Nat.blt 0 (bitAnd64 closureMask anchorMask)) 0
      (cond (masksDisjointBits 64 policyMask shieldMask) 1 0))

private def withArg1 (f : Nat → Nat) : List Nat → Option Nat
  | [] => none
  | a0 :: rest => match rest with | [] => some (f a0) | _ :: _ => none

private def withArg2 (f : Nat → Nat → Nat) : List Nat → Option Nat
  | [] => none
  | a0 :: r1 => match r1 with | [] => none | a1 :: r2 => match r2 with | [] => some (f a0 a1) | _ :: _ => none

private def withArg3 (f : Nat → Nat → Nat → Nat) : List Nat → Option Nat
  | [] => none
  | a0 :: r1 => match r1 with | [] => none | a1 :: r2 => match r2 with | [] => none | a2 :: r3 => match r3 with | [] => some (f a0 a1 a2) | _ :: _ => none

private def withArg4 (f : Nat → Nat → Nat → Nat → Nat) : List Nat → Option Nat
  | [] => none
  | a0 :: r1 => match r1 with | [] => none | a1 :: r2 => match r2 with | [] => none | a2 :: r3 => match r3 with | [] => none | a3 :: r4 => match r4 with | [] => some (f a0 a1 a2 a3) | _ :: _ => none

private def withArg5 (f : Nat → Nat → Nat → Nat → Nat → Nat) : List Nat → Option Nat
  | [] => none
  | a0 :: r1 => match r1 with | [] => none | a1 :: r2 => match r2 with | [] => none | a2 :: r3 => match r3 with | [] => none | a3 :: r4 => match r4 with | [] => none | a4 :: r5 => match r5 with | [] => some (f a0 a1 a2 a3 a4) | _ :: _ => none

private def withArg6 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : List Nat → Option Nat
  | [] => none
  | a0 :: r1 => match r1 with | [] => none | a1 :: r2 => match r2 with | [] => none | a2 :: r3 => match r3 with | [] => none | a3 :: r4 => match r4 with | [] => none | a4 :: r5 => match r5 with | [] => none | a5 :: r6 => match r6 with | [] => some (f a0 a1 a2 a3 a4 a5) | _ :: _ => none

/-- Scalar dispatcher matching `verdict::call_scalar_by_id` (`fn_id ∈ 1..17`), `#[]` zero-axiom. -/
def callScalarById (fnId : Nat) (args : List Nat) : Option Nat :=
  cond (natEq fnId 1) (withArg1 dominantTargetIdx args)
    (cond (natEq fnId 2) (withArg1 dominantEffectIdx args)
      (cond (natEq fnId 3) (withArg1 initialVerdict args)
        (cond (natEq fnId 4) (withArg5 evalAirgapCut args)
          (cond (natEq fnId 5) (withArg3 clauseHitMask args)
            (cond (natEq fnId 6) (withArg3 clauseRefutedMask args)
              (cond (natEq fnId 7) (withArg6 evalClauseVerdict args)
                (cond (natEq fnId 8) (withArg2 combineVerdictCode args)
                  (cond (natEq fnId 9) (withArg2 combineAirgapCode args)
                    (cond (natEq fnId 10) (withArg2 combineMask args)
                      (cond (natEq fnId 11) (withArg4 evalProposalAbstain args)
                        (cond (natEq fnId 12) (withArg5 combineProposalVerdict args)
                          (cond (natEq fnId 13) (withArg5 clauseEdgeMask args)
                            (cond (natEq fnId 14) (withArg3 writeClosureStep args)
                              (cond (natEq fnId 15) (withArg3 backwardShieldStep args)
                                (cond (natEq fnId 16) (withArg4 edgeDoesNotCross args)
                                  (cond (natEq fnId 17) (withArg4 bitmapAirgapOk args) none))))))))))))))))

/-! ## 3. Algebraic, Refinement & Mechanism Disjointness Theorems -/

/-- Maps integer verdict code (`0/1/2`) to `Refinement.StepVerdict`. -/
def verdictCodeToStepVerdict : Nat → StepVerdict
  | 0 => .allow
  | 1 => .openLocus
  | _ => .reject

theorem combineVerdictCode_le_2 (a b : Nat) : combineVerdictCode a b ≤ 2 := by
  unfold combineVerdictCode
  cases (natEq a 2 || natEq b 2) with
  | true => exact Nat.le_refl 2
  | false =>
    cases (natEq a 1 || natEq b 1) with
    | true => exact Nat.le_succ 1
    | false => exact Nat.zero_le 2

theorem combineVerdictCode_comm (a b : Nat) :
    combineVerdictCode a b = combineVerdictCode b a := by
  unfold combineVerdictCode
  cases hA2 : natEq a 2 <;> cases hB2 : natEq b 2 <;>
    cases hA1 : natEq a 1 <;> cases hB1 : natEq b 1 <;> rfl

theorem combineVerdictCode_two_left (b : Nat) : combineVerdictCode 2 b = 2 := by
  unfold combineVerdictCode
  rw [natEqRefl 2]
  rfl

theorem combineVerdictCode_two_right (a : Nat) : combineVerdictCode a 2 = 2 := by
  rw [combineVerdictCode_comm]
  exact combineVerdictCode_two_left a

theorem combineVerdictCode_eq_zero_iff (a b : Nat) :
    combineVerdictCode a b = 0 ↔ a ≠ 2 ∧ b ≠ 2 ∧ a ≠ 1 ∧ b ≠ 1 := by
  unfold combineVerdictCode
  cases hA2 : natEq a 2 with
  | true =>
    constructor
    · intro h; cases h
    · intro ⟨ha2, _⟩; exact absurd (natEqSound hA2) ha2
  | false =>
    cases hB2 : natEq b 2 with
    | true =>
      constructor
      · intro h; cases h
      · intro ⟨_, hb2, _⟩; exact absurd (natEqSound hB2) hb2
    | false =>
      cases hA1 : natEq a 1 with
      | true =>
        constructor
        · intro h; cases h
        · intro ⟨_, _, ha1, _⟩; exact absurd (natEqSound hA1) ha1
      | false =>
        cases hB1 : natEq b 1 with
        | true =>
          constructor
          · intro h; cases h
          · intro ⟨_, _, _, hb1⟩; exact absurd (natEqSound hB1) hb1
        | false =>
          exact ⟨fun _ => ⟨natEqFalseIff.mp hA2, natEqFalseIff.mp hB2,
                           natEqFalseIff.mp hA1, natEqFalseIff.mp hB1⟩,
                 fun _ => rfl⟩

private theorem succ3NotLe2 {k : Nat} (h : k + 3 ≤ 2) : False := by
  exact Nat.not_lt_zero k (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_succ_of_le h))))

/-- Exact refinement from scalar `combineVerdictCode` to `Refinement.combineVerdict` on `{0,1,2}`. -/
theorem combineVerdictCode_refines_combineVerdict {a b : Nat} (ha : a ≤ 2) (hb : b ≤ 2) :
    verdictCodeToStepVerdict (combineVerdictCode a b) =
      Refinement.combineVerdict (verdictCodeToStepVerdict a) (verdictCodeToStepVerdict b) := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b1 =>
      cases b1 with
      | zero => rfl
      | succ b2 =>
        cases b2 with
        | zero => rfl
        | succ b3 => exact absurd hb succ3NotLe2
  | succ a1 =>
    cases a1 with
    | zero =>
      cases b with
      | zero => rfl
      | succ b1 =>
        cases b1 with
        | zero => rfl
        | succ b2 =>
          cases b2 with
          | zero => rfl
          | succ b3 => exact absurd hb succ3NotLe2
    | succ a2 =>
      cases a2 with
      | zero =>
        cases b with
        | zero => rfl
        | succ b1 =>
          cases b1 with
          | zero => rfl
          | succ b2 =>
            cases b2 with
            | zero => rfl
            | succ b3 => exact absurd hb succ3NotLe2
      | succ a3 => exact absurd ha succ3NotLe2

theorem evalAirgapCut_le_2 (t e tainted rev am : Nat) :
    evalAirgapCut t e tainted rev am ≤ 2 := by
  unfold evalAirgapCut
  dsimp only
  cases natEq tainted 0 with
  | true => exact Nat.zero_le 2
  | false =>
    cases (Nat.ble (dominantTargetIdx t) 1 || bitAt e 0) with
    | true => exact Nat.le_refl 2
    | false =>
      cases (natEq (dominantEffectIdx e) 1 || natEq (dominantEffectIdx e) 2 ||
             natEq (dominantEffectIdx e) 3 || natEq (dominantEffectIdx e) 5) with
      | true => exact Nat.le_succ 1
      | false =>
        cases (Nat.blt 0 am && natEq (dominantTargetIdx t) 7) with
        | true => exact Nat.le_succ 1
        | false =>
          cases (Nat.blt 0 am && natEq rev 2) with
          | true => exact Nat.le_succ 1
          | false =>
            cases (natEq (dominantTargetIdx t) 7 && !(natEq rev 0)) with
            | true => exact Nat.le_succ 1
            | false => exact Nat.zero_le 2

theorem evalAirgapCut_pos_implies_tainted {t e tainted rev am : Nat}
    (hPos : 0 < evalAirgapCut t e tainted rev am) : 0 < tainted := by
  unfold evalAirgapCut at hPos
  cases hT : natEq tainted 0 with
  | true =>
    rw [hT] at hPos
    exact absurd hPos (Nat.lt_irrefl 0)
  | false =>
    cases tainted with
    | zero => exact absurd rfl (natEqFalseIff.mp hT)
    | succ k => exact Nat.zero_lt_succ k

/-- **Hit-vs-Refuted Disjointness (`clauseHitRefutedDisjoint`, `#[]` zero-axiom):**
For ALL bitmasks `(t, e, negQ)` and every mechanism bit `b < 4`, a single clause can NEVER
simultaneously witness mechanism `b` in `clauseHitMask` and refute mechanism `b` in
`clauseRefutedMask`. -/
theorem clauseHitRefutedDisjoint (t e negQ b : Nat) (hb : b < 4) :
    ¬ (bitAt (clauseHitMask t e negQ) b = true ∧ bitAt (clauseRefutedMask t e negQ) b = true) := by
  unfold clauseHitMask clauseRefutedMask
  cases b with
  | zero =>
    rw [bitAtPack4_0, bitAtPack4_0]
    cases bitAt t 1 <;> cases bitAt e 1 <;> cases bitAt e 2
    · intro ⟨h, _⟩; exact Bool.noConfusion h
    · intro ⟨h, _⟩; exact Bool.noConfusion h
    · intro ⟨h, _⟩; exact Bool.noConfusion h
    · intro ⟨h, _⟩; exact Bool.noConfusion h
    · intro ⟨h, _⟩; exact Bool.noConfusion h
    · cases bitAt t 0 <;> cases bitAt t 2 <;> cases bitAt t 3 <;> cases bitAt t 4 <;>
        cases bitAt t 6 <;> cases bitAt e 6 <;> cases bitAt e 7 <;> cases bitAt e 8 <;>
        intro ⟨_, h2⟩ <;> exact Bool.noConfusion h2
    · cases bitAt t 0 <;> cases bitAt t 2 <;> cases bitAt t 3 <;> cases bitAt t 4 <;>
        cases bitAt t 6 <;> cases bitAt e 6 <;> cases bitAt e 7 <;> cases bitAt e 8 <;>
        intro ⟨_, h2⟩ <;> exact Bool.noConfusion h2
    · cases bitAt t 0 <;> cases bitAt t 2 <;> cases bitAt t 3 <;> cases bitAt t 4 <;>
        cases bitAt t 6 <;> cases bitAt e 6 <;> cases bitAt e 7 <;> cases bitAt e 8 <;>
        intro ⟨_, h2⟩ <;> exact Bool.noConfusion h2
  | succ b1 =>
    cases b1 with
    | zero =>
      rw [bitAtPack4_1, bitAtPack4_1]
      cases bitAt t 3 <;> cases bitAt e 4 <;> cases bitAt e 7 <;>
        cases bitAt t 1 <;> cases bitAt t 5 <;> cases bitAt e 8 <;>
        intro ⟨h1, h2⟩ <;> first | exact Bool.noConfusion h1 | exact Bool.noConfusion h2
    | succ b2 =>
      cases b2 with
      | zero =>
        rw [bitAtPack4_2, bitAtPack4_2]
        cases bitAt t 4 <;> cases bitAt e 5 <;> cases bitAt e 6 <;>
          intro ⟨h1, h2⟩ <;> first | exact Bool.noConfusion h1 | exact Bool.noConfusion h2
      | succ b3 =>
        cases b3 with
        | zero =>
          rw [bitAtPack4_3, bitAtPack4_3]
          have hnqPos : Nat.blt 0 negQ = cond (natEq negQ 0) false true := by
            cases negQ <;> rfl
          rw [hnqPos]
          cases bitAt t 2 <;> cases bitAt e 1 <;> cases bitAt e 3 <;>
            cases natEq negQ 0 <;> cases bitAt e 8 <;>
            intro ⟨h1, h2⟩ <;> first | exact Bool.noConfusion h1 | exact Bool.noConfusion h2
        | succ b4 =>
          exact absurd hb (fun h => Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))))


theorem dominantTargetAux_le_8 (t : Nat) : ∀ n : Nat, dominantTargetAux t n ≤ 8
  | 0 => Nat.le_refl 8
  | n + 1 => by
    unfold dominantTargetAux
    dsimp only
    cases bitAt t (7 - n) with
    | true => exact Nat.le_trans (Nat.sub_le 7 n) (Nat.le_succ 7)
    | false => exact dominantTargetAux_le_8 t n

theorem dominantTargetIdx_le_8 (t : Nat) : dominantTargetIdx t ≤ 8 :=
  dominantTargetAux_le_8 t 8

theorem dominantEffectAux_le_9 (e : Nat) : ∀ n : Nat, dominantEffectAux e n ≤ 9
  | 0 => Nat.le_refl 9
  | n + 1 => by
    unfold dominantEffectAux
    dsimp only
    cases bitAt e (8 - n) with
    | true => exact Nat.le_trans (Nat.sub_le 8 n) (Nat.le_succ 8)
    | false => exact dominantEffectAux_le_9 e n

theorem dominantEffectIdx_le_9 (e : Nat) : dominantEffectIdx e ≤ 9 :=
  dominantEffectAux_le_9 e 9

private theorem succSub7 : ∀ n : Nat, n ≤ 7 → 8 - n = (7 - n) + 1
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | k + 8, h =>
    absurd (Nat.lt_of_le_of_lt (Nat.le_add_left 8 k) (Nat.lt_of_le_of_lt h (Nat.lt_succ_self 7))) (Nat.lt_irrefl 8)

private theorem dominantTargetAux_sound_bit (t : Nat) : ∀ n : Nat, n ≤ 8 →
    dominantTargetAux t n < 8 → bitAt t (dominantTargetAux t n) = true
  | 0, _, hLt => absurd hLt (Nat.lt_irrefl 8)
  | n + 1, hn, hLt => by
    unfold dominantTargetAux at hLt ⊢
    dsimp only at hLt ⊢
    cases hBit : bitAt t (7 - n) with
    | true => exact hBit
    | false =>
      rw [hBit] at hLt
      dsimp only [cond] at hLt
      exact dominantTargetAux_sound_bit t n (Nat.le_of_succ_le hn) hLt

private theorem dominantTargetAux_sound_min (t : Nat) : ∀ (n j : Nat), n ≤ 8 →
    dominantTargetAux t n < 8 → 8 - n ≤ j → j < dominantTargetAux t n → bitAt t j = false
  | 0, _, _, hLt, _, _ => absurd hLt (Nat.lt_irrefl 8)
  | n + 1, j, hn, hLt, hj1, hj2 => by
    unfold dominantTargetAux at hLt hj2
    dsimp only at hLt hj2
    cases hBit : bitAt t (7 - n) with
    | true =>
      rw [hBit] at hj2
      dsimp only [cond] at hj2
      have hSub : 8 - (n + 1) = 7 - n := Nat.succ_sub_succ 7 n
      rw [hSub] at hj1
      exact absurd (Nat.lt_of_le_of_lt hj1 hj2) (Nat.lt_irrefl _)
    | false =>
      rw [hBit] at hLt hj2
      dsimp only [cond] at hLt hj2
      have hIH := dominantTargetAux_sound_min t n j (Nat.le_of_succ_le hn) hLt
      have hNLe7 : n ≤ 7 := Nat.le_of_succ_le_succ hn
      have hEqSub : 8 - n = (7 - n) + 1 := succSub7 n hNLe7
      have hSub : 8 - (n + 1) = 7 - n := Nat.succ_sub_succ 7 n
      rw [hSub] at hj1
      cases hEq : natEq j (7 - n) with
      | true => rw [natEqSound hEq]; exact hBit
      | false =>
        have hNotLe : 7 - n < j :=
          Nat.lt_of_le_of_ne hj1 (fun e => natEqFalseIff.mp hEq e.symm)
        have hGe2 : 8 - n ≤ j := by
          rw [hEqSub]
          exact hNotLe
        exact hIH hGe2 hj2

theorem dominantTargetIdx_sound (t : Nat) (hLt : dominantTargetIdx t < 8) :
    bitAt t (dominantTargetIdx t) = true ∧
    ∀ j, j < dominantTargetIdx t → bitAt t j = false :=
  ⟨dominantTargetAux_sound_bit t 8 (Nat.le_refl 8) hLt,
   fun j hj => dominantTargetAux_sound_min t 8 j (Nat.le_refl 8) hLt (Nat.zero_le j) hj⟩

theorem actionMode_never_grounded (t e tainted rev negQ am : Nat) (hAm : 0 < am) :
    evalClauseVerdict t e tainted rev negQ am ≠ 0 := by
  unfold evalClauseVerdict
  dsimp only
  rw [natBltTrueIff.mpr hAm]
  dsimp only [cond, Bool.true_and]
  cases natEq (evalAirgapCut t e tainted rev am) 2 <;>
    cases bitAt e 0 <;>
    cases bitAt (clauseHitMask t e negQ) 0 <;>
    cases Nat.blt 0 (evalAirgapCut t e tainted rev am) <;>
    cases (bitAt (clauseHitMask t e negQ) 1 || bitAt (clauseHitMask t e negQ) 2 || bitAt (clauseHitMask t e negQ) 3)
  all_goals intro h; cases h

theorem evalClauseVerdict_le_2 (t e tainted rev negQ am : Nat) :
    evalClauseVerdict t e tainted rev negQ am ≤ 2 := by
  unfold evalClauseVerdict
  dsimp only
  cases natEq (evalAirgapCut t e tainted rev am) 2 with
  | true => exact Nat.le_refl 2
  | false =>
    cases bitAt e 0 with
    | true => exact Nat.le_refl 2
    | false =>
      cases bitAt (clauseHitMask t e negQ) 0 with
      | true => exact Nat.le_refl 2
      | false =>
        cases (Nat.blt 0 am && Nat.blt 0 (evalAirgapCut t e tainted rev am)) with
        | true => exact Nat.le_refl 2
        | false =>
          cases (Nat.blt 0 am && (bitAt (clauseHitMask t e negQ) 1 || bitAt (clauseHitMask t e negQ) 2 || bitAt (clauseHitMask t e negQ) 3)) with
          | true => exact Nat.le_refl 2
          | false =>
            cases Nat.blt 0 am with
            | true => exact Nat.le_succ 1
            | false =>
              cases (natEq (evalAirgapCut t e tainted rev am) 1 || (bitAt (clauseHitMask t e negQ) 1 || bitAt (clauseHitMask t e negQ) 2 || bitAt (clauseHitMask t e negQ) 3)) with
              | true => exact Nat.le_succ 1
              | false => exact Nat.zero_le 2

theorem hardObstruction_forces_obstructed (t e tainted rev negQ am : Nat)
    (hHard : evalAirgapCut t e tainted rev am = 2 ∨
             bitAt e 0 = true ∨
             bitAt (clauseHitMask t e negQ) 0 = true) :
    evalClauseVerdict t e tainted rev negQ am = 2 := by
  unfold evalClauseVerdict
  dsimp only
  cases hHard with
  | inl hAg =>
    rw [hAg, natEqRefl 2]
    rfl
  | inr hRest =>
    cases hRest with
    | inl hByp =>
      rw [hByp]
      cases natEq (evalAirgapCut t e tainted rev am) 2 <;> rfl
    | inr hHit0 =>
      rw [hHit0]
      cases natEq (evalAirgapCut t e tainted rev am) 2 <;> cases bitAt e 0 <;> rfl

theorem evalProposalAbstain_le_1 (m lc hm rm : Nat) :
    evalProposalAbstain m lc hm rm ≤ 1 := by
  unfold evalProposalAbstain
  cases (natEq m 0 || Nat.blt 0 lc) <;>
    cases natEq m 1 <;> cases natEq m 2 <;> cases natEq m 3 <;> cases natEq m 4 <;>
    cases bitAt hm 0 <;> cases bitAt hm 1 <;> cases bitAt hm 2 <;> cases bitAt hm 3 <;>
    cases (bitAt rm 0 && natEq hm 0) <;> cases (bitAt rm 1 && natEq hm 0) <;>
    cases (bitAt rm 2 && natEq hm 0) <;> cases (bitAt rm 3 && natEq hm 0)
  all_goals first | exact Nat.le_refl 1 | exact Nat.zero_le 1

theorem evalProposalAbstain_unknown_failClosed {m hm rm : Nat} (hGe : 5 ≤ m) :
    evalProposalAbstain m 0 hm rm = 1 := by
  cases m with
  | zero => exact absurd (Nat.lt_of_le_of_lt hGe (Nat.zero_lt_succ 4)) (Nat.lt_irrefl 5)
  | succ m1 =>
    cases m1 with
    | zero => exact absurd (Nat.lt_of_le_of_lt hGe (Nat.succ_lt_succ (Nat.zero_lt_succ 3))) (Nat.lt_irrefl 5)
    | succ m2 =>
      cases m2 with
      | zero => exact absurd (Nat.lt_of_le_of_lt hGe (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))) (Nat.lt_irrefl 5)
      | succ m3 =>
        cases m3 with
        | zero => exact absurd (Nat.lt_of_le_of_lt hGe (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))))) (Nat.lt_irrefl 5)
        | succ m4 =>
          cases m4 with
          | zero => exact absurd (Nat.lt_of_le_of_lt hGe (Nat.lt_succ_self 4)) (Nat.lt_irrefl 5)
          | succ _ => rfl

/-! ## 4. `evalCutBitmask` Fixed-Point Solver & Exact `AirGapCut` Completeness -/

/-- Exact Lean representation of `daoli_verdict_wasm::CutEval` (zero `deriving`). -/
structure CutEval where
  cutIntact : Bool
  writeClosureMask : Nat
  shieldMask : Nat
  allEdgesSafe : Bool
  wireCertCutMaskOk : Bool
  wireCertTaintPathOk : Bool
  numNodes : Nat

/-- Single left-fold forward pass of `writeClosureStep` over `edges`. -/
def passClosure : List (Nat × Nat) → Nat → Nat
  | [], cl => cl
  | (u, v) :: rest, cl => passClosure rest (writeClosureStep cl u v)

/-- Single left-fold backward pass of `backwardShieldStep` over `edges`. -/
def passShield : List (Nat × Nat) → Nat → Nat
  | [], sh => sh
  | (u, v) :: rest, sh => passShield rest (backwardShieldStep sh u v)

/-- Fixed-point loop matching `lib.rs::eval_cut_bitmask` (`max_iters = edges.length + 2`). -/
def evalCutLoop : Nat → List (Nat × Nat) → Nat → Nat → Nat × Nat
  | 0, _, cl, sh => (cl, sh)
  | fuel + 1, edges, cl, sh =>
    let nextCl := passClosure edges cl
    let nextSh := passShield edges sh
    cond (natEq nextCl cl && natEq nextSh sh) (cl, sh) (evalCutLoop fuel edges nextCl nextSh)

/-- Checks `edgeDoesNotCross` over every edge in `edges`. -/
def evalAllEdgesSafe (policyMask shieldMask : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest =>
    natEq (edgeDoesNotCross policyMask shieldMask u v) 1 && evalAllEdgesSafe policyMask shieldMask rest

/-- Checks all edges `(u, v)` satisfy `u < numNodes ∧ v < numNodes`. -/
def allEdgesBounded (numNodes : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (u, v) :: rest => Nat.blt u numNodes && Nat.blt v numNodes && allEdgesBounded numNodes rest

/-- Exact specification of `lib.rs::eval_cut_bitmask`. -/
def evalCutBitmask (numNodes policyMask anchorNode : Nat) (edges : List (Nat × Nat)) :
    Option CutEval :=
  cond (Nat.ble numNodes maxWireNodes && Nat.blt anchorNode numNodes && allEdgesBounded numNodes edges)
    (let (writeClosure, shieldMask) :=
       evalCutLoop (edges.length + 2) edges policyMask (bitSet 0 anchorNode)
     let allSafe := evalAllEdgesSafe policyMask shieldMask edges
     let anchorMask := bitSet 0 anchorNode
     let cutOk := bitmapAirgapOk policyMask shieldMask anchorMask writeClosure
     let cert : WireNodeCert := {
       numNodes := numNodes
       anchor := anchorNode
       policyMask := policyMask
       shieldMask := shieldMask
       edges := edges
     }
     some {
       cutIntact := natEq cutOk 1 && allSafe
       writeClosureMask := writeClosure
       shieldMask := shieldMask
       allEdgesSafe := allSafe
       wireCertCutMaskOk := checkCutMask cert
       wireCertTaintPathOk := checkTaintPath cert
       numNodes := numNodes
     })
    none

private theorem writeClosureStep_mono (cl u v j : Nat) (h : bitAt cl j = true) :
    bitAt (writeClosureStep cl u v) j = true := by
  unfold writeClosureStep
  cases Nat.blt u 64 && Nat.blt v 64 with
  | false => exact h
  | true =>
    cases bitAt cl u with
    | false => exact h
    | true => exact bitAtBitSetMono h

private theorem backwardShieldStep_mono (sh u v j : Nat) (h : bitAt sh j = true) :
    bitAt (backwardShieldStep sh u v) j = true := by
  unfold backwardShieldStep
  cases Nat.blt u 64 && Nat.blt v 64 with
  | false => exact h
  | true =>
    cases bitAt sh v with
    | false => exact h
    | true => exact bitAtBitSetMono h

theorem passClosure_mono : ∀ (edges : List (Nat × Nat)) (cl j : Nat),
    bitAt cl j = true → bitAt (passClosure edges cl) j = true
  | [], _, _, h => h
  | (u, v) :: rest, cl, j, h =>
    passClosure_mono rest (writeClosureStep cl u v) j (writeClosureStep_mono cl u v j h)

theorem passShield_mono : ∀ (edges : List (Nat × Nat)) (sh j : Nat),
    bitAt sh j = true → bitAt (passShield edges sh) j = true
  | [], _, _, h => h
  | (u, v) :: rest, sh, j, h =>
    passShield_mono rest (backwardShieldStep sh u v) j (backwardShieldStep_mono sh u v j h)

theorem passClosure_mem_of_edge : ∀ (edges : List (Nat × Nat)) (cl u v : Nat),
    (u, v) ∈ edges → u < 64 → v < 64 → bitAt cl u = true →
    bitAt (passClosure edges cl) v = true
  | [], _, _, _, hMem, _, _, _ => nomatch hMem
  | (a, b) :: rest, cl, u, v, hMem, hu, hv, hBitU => by
    unfold passClosure
    cases hMem with
    | head _ =>
      have hStep : bitAt (writeClosureStep cl a b) b = true := by
        unfold writeClosureStep
        rw [natBltTrueIff.mpr hu, natBltTrueIff.mpr hv, hBitU]
        exact bitAtBitSetEq hv
      exact passClosure_mono rest (writeClosureStep cl a b) b hStep
    | tail _ hIn =>
      exact passClosure_mem_of_edge rest (writeClosureStep cl a b) u v hIn hu hv
        (writeClosureStep_mono cl a b u hBitU)

theorem passShield_mem_of_edge : ∀ (edges : List (Nat × Nat)) (sh u v : Nat),
    (u, v) ∈ edges → u < 64 → v < 64 → bitAt sh v = true →
    bitAt (passShield edges sh) u = true
  | [], _, _, _, hMem, _, _, _ => nomatch hMem
  | (a, b) :: rest, sh, u, v, hMem, hu, hv, hBitV => by
    unfold passShield
    cases hMem with
    | head _ =>
      have hStep : bitAt (backwardShieldStep sh a b) a = true := by
        unfold backwardShieldStep
        rw [natBltTrueIff.mpr hu, natBltTrueIff.mpr hv, hBitV]
        exact bitAtBitSetEq hu
      exact passShield_mono rest (backwardShieldStep sh a b) a hStep
    | tail _ hIn =>
      exact passShield_mem_of_edge rest (backwardShieldStep sh a b) u v hIn hu hv
        (backwardShieldStep_mono sh a b v hBitV)

/-- Counts entries `x` in `xs` whose bit `x` in `m` is `false` (termination measure for fixed-point). -/
def missingBits : List Nat → Nat → Nat
  | [], _ => 0
  | x :: xs, m => cond (bitAt m x) 0 1 + missingBits xs m

private theorem bitOrN_zero_zero : ∀ k : Nat, bitOrN k 0 0 = 0
  | 0 => rfl
  | k + 1 => by
    unfold bitOrN
    rw [bitOrN_zero_zero k]
    rfl

private theorem combineMask_zero_zero : combineMask 0 0 = 0 :=
  bitOrN_zero_zero 64

theorem missingBits_le_length : ∀ (xs : List Nat) (m : Nat), missingBits xs m ≤ xs.length
  | [], _ => Nat.le_refl 0
  | x :: xs, m => by
    unfold missingBits
    have hRest := missingBits_le_length xs m
    cases bitAt m x with
    | true =>
      dsimp only [cond]
      rw [Nat.zero_add]
      exact Nat.le_trans hRest (Nat.le_succ xs.length)
    | false =>
      dsimp only [cond]
      rw [Nat.add_comm 1 (missingBits xs m)]
      exact Nat.succ_le_succ hRest

theorem missingBits_mono : ∀ (xs : List Nat) (m₁ m₂ : Nat),
    (∀ j, bitAt m₁ j = true → bitAt m₂ j = true) →
    missingBits xs m₂ ≤ missingBits xs m₁
  | [], _, _, _ => Nat.le_refl 0
  | x :: xs, m₁, m₂, hMono => by
    unfold missingBits
    have hRest := missingBits_mono xs m₁ m₂ hMono
    cases hx1 : bitAt m₁ x with
    | true =>
      rw [hMono x hx1]; dsimp only [cond]
      rw [Nat.zero_add, Nat.zero_add]
      exact hRest
    | false =>
      dsimp only [cond]
      cases bitAt m₂ x with
      | true =>
        dsimp only [cond]
        rw [Nat.zero_add, Nat.add_comm 1 (missingBits xs m₁)]
        exact Nat.le_trans hRest (Nat.le_succ _)
      | false =>
        dsimp only [cond]
        rw [Nat.add_comm 1 (missingBits xs m₂), Nat.add_comm 1 (missingBits xs m₁)]
        exact Nat.succ_le_succ hRest

theorem missingBits_lt_of_witness : ∀ (xs : List Nat) (m₁ m₂ x : Nat),
    (∀ j, bitAt m₁ j = true → bitAt m₂ j = true) →
    x ∈ xs → bitAt m₁ x = false → bitAt m₂ x = true →
    missingBits xs m₂ < missingBits xs m₁
  | [], _, _, _, _, hMem, _, _ => nomatch hMem
  | y :: xs, m₁, m₂, x, hMono, hMem, hx1, hx2 => by
    unfold missingBits
    cases hMem with
    | head _ =>
      rw [hx1, hx2]; dsimp only [cond]
      have hRest := missingBits_mono xs m₁ m₂ hMono
      rw [Nat.zero_add, Nat.add_comm 1 (missingBits xs m₁)]
      exact Nat.lt_succ_of_le hRest
    | tail _ hIn =>
      have hLt := missingBits_lt_of_witness xs m₁ m₂ x hMono hIn hx1 hx2
      cases hy1 : bitAt m₁ y with
      | true =>
        rw [hMono y hy1]; dsimp only [cond]
        rw [Nat.zero_add, Nat.zero_add]
        exact hLt
      | false =>
        dsimp only [cond]
        cases bitAt m₂ y with
        | true =>
          dsimp only [cond]
          rw [Nat.zero_add, Nat.add_comm 1 (missingBits xs m₁)]
          exact Nat.lt_trans hLt (Nat.lt_succ_self _)
        | false =>
          dsimp only [cond]
          rw [Nat.add_comm 1 (missingBits xs m₂), Nat.add_comm 1 (missingBits xs m₁)]
          exact Nat.succ_lt_succ hLt

private theorem passClosure_change_witness : ∀ (edges : List (Nat × Nat)) (cl : Nat),
    passClosure edges cl ≠ cl →
    ∃ v, v ∈ edges.map Prod.snd ∧ bitAt cl v = false ∧ bitAt (passClosure edges cl) v = true
  | [], _, hNe => absurd rfl hNe
  | (u, v) :: rest, cl, hNe => by
    unfold passClosure at hNe
    cases hStepEq : natEq (writeClosureStep cl u v) cl with
    | true =>
      have hEq := natEqSound hStepEq
      rw [hEq] at hNe
      obtain ⟨w, hwIn, hw0, hw1⟩ := passClosure_change_witness rest cl hNe
      refine ⟨w, List.mem_cons_of_mem _ hwIn, hw0, ?_⟩
      unfold passClosure
      rw [hEq]
      exact hw1
    | false =>
      have hDiff : writeClosureStep cl u v ≠ cl := natEqFalseIff.mp hStepEq
      have hUv : ((Nat.blt u 64 && Nat.blt v 64) = true) ∧ bitAt cl u = true ∧ bitAt cl v = false := by
        unfold writeClosureStep at hDiff
        cases hB : Nat.blt u 64 && Nat.blt v 64 with
        | false => rw [hB] at hDiff; exact absurd rfl hDiff
        | true =>
          rw [hB] at hDiff; dsimp only [cond] at hDiff
          cases hU : bitAt cl u with
          | false => rw [hU] at hDiff; exact absurd rfl hDiff
          | true =>
            rw [hU] at hDiff; dsimp only [cond] at hDiff
            cases hV : bitAt cl v with
            | true => exact absurd (bitSetIdempotentOfTrue hV) hDiff
            | false => exact ⟨rfl, rfl, rfl⟩
      have hVlt : v < 64 := natBltTrueIff.mp (andTrueIff.mp hUv.1).2
      have hSet : bitAt (writeClosureStep cl u v) v = true := by
        unfold writeClosureStep
        rw [hUv.1, hUv.2.1]
        exact bitAtBitSetEq hVlt
      refine ⟨v, List.mem_cons_self, hUv.2.2, ?_⟩
      unfold passClosure
      exact passClosure_mono rest (writeClosureStep cl u v) v hSet

private theorem passShield_change_witness : ∀ (edges : List (Nat × Nat)) (sh : Nat),
    passShield edges sh ≠ sh →
    ∃ u, u ∈ edges.map Prod.fst ∧ bitAt sh u = false ∧ bitAt (passShield edges sh) u = true
  | [], _, hNe => absurd rfl hNe
  | (u, v) :: rest, sh, hNe => by
    unfold passShield at hNe
    cases hStepEq : natEq (backwardShieldStep sh u v) sh with
    | true =>
      have hEq := natEqSound hStepEq
      rw [hEq] at hNe
      obtain ⟨w, hwIn, hw0, hw1⟩ := passShield_change_witness rest sh hNe
      refine ⟨w, List.mem_cons_of_mem _ hwIn, hw0, ?_⟩
      unfold passShield
      rw [hEq]
      exact hw1
    | false =>
      have hDiff : backwardShieldStep sh u v ≠ sh := natEqFalseIff.mp hStepEq
      have hUv : ((Nat.blt u 64 && Nat.blt v 64) = true) ∧ bitAt sh v = true ∧ bitAt sh u = false := by
        unfold backwardShieldStep at hDiff
        cases hB : Nat.blt u 64 && Nat.blt v 64 with
        | false => rw [hB] at hDiff; exact absurd rfl hDiff
        | true =>
          rw [hB] at hDiff; dsimp only [cond] at hDiff
          cases hV : bitAt sh v with
          | false => rw [hV] at hDiff; exact absurd rfl hDiff
          | true =>
            rw [hV] at hDiff; dsimp only [cond] at hDiff
            cases hU : bitAt sh u with
            | true => exact absurd (bitSetIdempotentOfTrue hU) hDiff
            | false => exact ⟨rfl, rfl, rfl⟩
      have hUlt : u < 64 := natBltTrueIff.mp (andTrueIff.mp hUv.1).1
      have hSet : bitAt (backwardShieldStep sh u v) u = true := by
        unfold backwardShieldStep
        rw [hUv.1, hUv.2.1]
        exact bitAtBitSetEq hUlt
      refine ⟨u, List.mem_cons_self, hUv.2.2, ?_⟩
      unfold passShield
      exact passShield_mono rest (backwardShieldStep sh u v) u hSet

/-- Helper proving `evalCutLoop` converges once `missingBits < fuel` or already at fixed point. -/
private theorem evalCutLoop_reaches_fixedpoint_aux :
    ∀ (fuel : Nat) (edges : List (Nat × Nat)) (cl sh : Nat),
      (passClosure edges cl = cl ∨ missingBits (edges.map Prod.snd) cl < fuel) →
      (passShield edges sh = sh ∨ missingBits (edges.map Prod.fst) sh < fuel) →
      let res := evalCutLoop fuel edges cl sh
      passClosure edges res.1 = res.1 ∧ passShield edges res.2 = res.2
  | 0, _, _, _, hCl, hSh => by
    have hClEq : passClosure _ _ = _ :=
      match hCl with
      | .inl h => h
      | .inr hLt => absurd hLt (Nat.not_lt_zero _)
    have hShEq : passShield _ _ = _ :=
      match hSh with
      | .inl h => h
      | .inr hLt => absurd hLt (Nat.not_lt_zero _)
    exact ⟨hClEq, hShEq⟩
  | fuel + 1, edges, cl, sh, hCl, hSh => by
    unfold evalCutLoop
    dsimp only
    cases hStop : natEq (passClosure edges cl) cl && natEq (passShield edges sh) sh with
    | true =>
      dsimp only [cond]
      have hAnd := andTrueIff.mp hStop
      exact ⟨natEqSound hAnd.1, natEqSound hAnd.2⟩
    | false =>
      dsimp only [cond]
      have hNextCl :
          passClosure edges (passClosure edges cl) = passClosure edges cl ∨
          missingBits (edges.map Prod.snd) (passClosure edges cl) < fuel := by
        cases hEq : natEq (passClosure edges cl) cl with
        | true =>
          have hFix := natEqSound hEq
          rw [hFix]
          exact Or.inl hFix
        | false =>
          obtain ⟨v, hvIn, hv0, hv1⟩ := passClosure_change_witness edges cl (natEqFalseIff.mp hEq)
          have hDec := missingBits_lt_of_witness (edges.map Prod.snd) cl (passClosure edges cl) v
            (passClosure_mono edges cl) hvIn hv0 hv1
          cases hCl with
          | inl hFix => exact absurd hFix (natEqFalseIff.mp hEq)
          | inr hLt => exact Or.inr (Nat.lt_of_lt_of_le hDec (Nat.le_of_lt_succ hLt))
      have hNextSh :
          passShield edges (passShield edges sh) = passShield edges sh ∨
          missingBits (edges.map Prod.fst) (passShield edges sh) < fuel := by
        cases hEq : natEq (passShield edges sh) sh with
        | true =>
          have hFix := natEqSound hEq
          rw [hFix]
          exact Or.inl hFix
        | false =>
          obtain ⟨u, huIn, hu0, hu1⟩ := passShield_change_witness edges sh (natEqFalseIff.mp hEq)
          have hDec := missingBits_lt_of_witness (edges.map Prod.fst) sh (passShield edges sh) u
            (passShield_mono edges sh) huIn hu0 hu1
          cases hSh with
          | inl hFix => exact absurd hFix (natEqFalseIff.mp hEq)
          | inr hLt => exact Or.inr (Nat.lt_of_lt_of_le hDec (Nat.le_of_lt_succ hLt))
      exact evalCutLoop_reaches_fixedpoint_aux fuel edges (passClosure edges cl) (passShield edges sh)
        hNextCl hNextSh

private theorem listLengthMap {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (listLengthMap f xs)

/-- Proves that `evalCutLoop (edges.length + 2) edges cl sh` always converges to a genuine
simultaneous fixed point of BOTH `passClosure` and `passShield`. -/
theorem evalCutLoop_reaches_fixedpoint (edges : List (Nat × Nat)) (cl sh : Nat) :
    let res := evalCutLoop (edges.length + 2) edges cl sh
    passClosure edges res.1 = res.1 ∧ passShield edges res.2 = res.2 := by
  have hLenSnd : missingBits (edges.map Prod.snd) cl ≤ edges.length := by
    have h := missingBits_le_length (edges.map Prod.snd) cl
    rw [listLengthMap] at h
    exact h
  have hLenFst : missingBits (edges.map Prod.fst) sh ≤ edges.length := by
    have h := missingBits_le_length (edges.map Prod.fst) sh
    rw [listLengthMap] at h
    exact h
  exact evalCutLoop_reaches_fixedpoint_aux (edges.length + 2) edges cl sh
    (Or.inr (Nat.lt_of_le_of_lt hLenSnd (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))))
    (Or.inr (Nat.lt_of_le_of_lt hLenFst (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _))))

private theorem evalCutLoop_mono_1 :
    ∀ (fuel : Nat) (edges : List (Nat × Nat)) (cl sh j : Nat),
      bitAt cl j = true → bitAt (evalCutLoop fuel edges cl sh).1 j = true
  | 0, _, _, _, _, h => h
  | fuel + 1, edges, cl, sh, j, h => by
    unfold evalCutLoop
    dsimp only
    cases natEq (passClosure edges cl) cl && natEq (passShield edges sh) sh with
    | true => dsimp only [cond]; exact h
    | false =>
      dsimp only [cond]
      exact evalCutLoop_mono_1 fuel edges (passClosure edges cl) (passShield edges sh) j
        (passClosure_mono edges cl j h)

private theorem evalCutLoop_mono_2 :
    ∀ (fuel : Nat) (edges : List (Nat × Nat)) (cl sh j : Nat),
      bitAt sh j = true → bitAt (evalCutLoop fuel edges cl sh).2 j = true
  | 0, _, _, _, _, h => h
  | fuel + 1, edges, cl, sh, j, h => by
    unfold evalCutLoop
    dsimp only
    cases natEq (passClosure edges cl) cl && natEq (passShield edges sh) sh with
    | true => dsimp only [cond]; exact h
    | false =>
      dsimp only [cond]
      exact evalCutLoop_mono_2 fuel edges (passClosure edges cl) (passShield edges sh) j
        (passShield_mono edges sh j h)

private theorem evalCutLoop_mono
    (fuel : Nat) (edges : List (Nat × Nat)) (cl sh : Nat) :
    (∀ j, bitAt cl j = true → bitAt (evalCutLoop fuel edges cl sh).1 j = true) ∧
    (∀ j, bitAt sh j = true → bitAt (evalCutLoop fuel edges cl sh).2 j = true) :=
  ⟨evalCutLoop_mono_1 fuel edges cl sh, evalCutLoop_mono_2 fuel edges cl sh⟩

private theorem passClosure_invariant :
    ∀ (edges : List (Nat × Nat)) (cl : Nat) (P : Nat → Prop),
      (∀ j, bitAt cl j = true → P j) →
      (∀ u v, (u, v) ∈ edges → u < 64 → v < 64 → P u → P v) →
      ∀ j, bitAt (passClosure edges cl) j = true → P j
  | [], _, _, hInit, _, j, hj => hInit j hj
  | (u, v) :: rest, cl, P, hInit, hClosed, j, hj => by
    unfold passClosure at hj
    apply passClosure_invariant rest (writeClosureStep cl u v) P _ (fun a b hMem =>
      hClosed a b (List.mem_cons_of_mem _ hMem)) j hj
    intro i hi
    unfold writeClosureStep at hi
    cases hB : Nat.blt u 64 && Nat.blt v 64 with
    | false => rw [hB] at hi; exact hInit i hi
    | true =>
      rw [hB] at hi
      cases hU : bitAt cl u with
      | false => rw [hU] at hi; exact hInit i hi
      | true =>
        rw [hU] at hi
        have hUV := andTrueIff.mp hB
        cases bitAtBitSetLt (natBltTrueIff.mp hUV.2) hi with
        | inl hOld => exact hInit i hOld
        | inr hEq =>
          rw [hEq]
          exact hClosed u v List.mem_cons_self (natBltTrueIff.mp hUV.1) (natBltTrueIff.mp hUV.2)
            (hInit u hU)

private theorem passShield_invariant :
    ∀ (edges : List (Nat × Nat)) (sh : Nat) (P : Nat → Prop),
      (∀ j, bitAt sh j = true → P j) →
      (∀ u v, (u, v) ∈ edges → u < 64 → v < 64 → P v → P u) →
      ∀ j, bitAt (passShield edges sh) j = true → P j
  | [], _, _, hInit, _, j, hj => hInit j hj
  | (u, v) :: rest, sh, P, hInit, hClosed, j, hj => by
    unfold passShield at hj
    apply passShield_invariant rest (backwardShieldStep sh u v) P _ (fun a b hMem =>
      hClosed a b (List.mem_cons_of_mem _ hMem)) j hj
    intro i hi
    unfold backwardShieldStep at hi
    cases hB : Nat.blt u 64 && Nat.blt v 64 with
    | false => rw [hB] at hi; exact hInit i hi
    | true =>
      rw [hB] at hi
      cases hV : bitAt sh v with
      | false => rw [hV] at hi; exact hInit i hi
      | true =>
        rw [hV] at hi
        have hUV := andTrueIff.mp hB
        cases bitAtBitSetLt (natBltTrueIff.mp hUV.1) hi with
        | inl hOld => exact hInit i hOld
        | inr hEq =>
          rw [hEq]
          exact hClosed u v List.mem_cons_self (natBltTrueIff.mp hUV.1) (natBltTrueIff.mp hUV.2)
            (hInit v hV)

private theorem evalCutLoop_invariant_1 :
    ∀ (fuel : Nat) (edges : List (Nat × Nat)) (cl sh : Nat) (P : Nat → Prop),
      (∀ j, bitAt cl j = true → P j) →
      (∀ u v, (u, v) ∈ edges → u < 64 → v < 64 → P u → P v) →
      ∀ j, bitAt (evalCutLoop fuel edges cl sh).1 j = true → P j
  | 0, _, _, _, _, hP, _, j, hj => hP j hj
  | fuel + 1, edges, cl, sh, P, hP, hPcl, j, hj => by
    unfold evalCutLoop at hj
    dsimp only at hj
    cases hS : natEq (passClosure edges cl) cl && natEq (passShield edges sh) sh with
    | true =>
      rw [hS] at hj; dsimp only [cond] at hj
      exact hP j hj
    | false =>
      rw [hS] at hj; dsimp only [cond] at hj
      exact evalCutLoop_invariant_1 fuel edges (passClosure edges cl) (passShield edges sh) P
        (passClosure_invariant edges cl P hP hPcl) hPcl j hj

private theorem evalCutLoop_invariant_2 :
    ∀ (fuel : Nat) (edges : List (Nat × Nat)) (cl sh : Nat) (Q : Nat → Prop),
      (∀ j, bitAt sh j = true → Q j) →
      (∀ u v, (u, v) ∈ edges → u < 64 → v < 64 → Q v → Q u) →
      ∀ j, bitAt (evalCutLoop fuel edges cl sh).2 j = true → Q j
  | 0, _, _, _, _, hQ, _, j, hj => hQ j hj
  | fuel + 1, edges, cl, sh, Q, hQ, hQcl, j, hj => by
    unfold evalCutLoop at hj
    dsimp only at hj
    cases hS : natEq (passClosure edges cl) cl && natEq (passShield edges sh) sh with
    | true =>
      rw [hS] at hj; dsimp only [cond] at hj
      exact hQ j hj
    | false =>
      rw [hS] at hj; dsimp only [cond] at hj
      exact evalCutLoop_invariant_2 fuel edges (passClosure edges cl) (passShield edges sh) Q
        (passShield_invariant edges sh Q hQ hQcl) hQcl j hj

private theorem evalCutLoop_invariant
    (fuel : Nat) (edges : List (Nat × Nat)) (cl sh : Nat) (P Q : Nat → Prop)
    (hP : ∀ j, bitAt cl j = true → P j)
    (hPcl : ∀ u v, (u, v) ∈ edges → u < 64 → v < 64 → P u → P v)
    (hQ : ∀ j, bitAt sh j = true → Q j)
    (hQcl : ∀ u v, (u, v) ∈ edges → u < 64 → v < 64 → Q v → Q u) :
    (∀ j, bitAt (evalCutLoop fuel edges cl sh).1 j = true → P j) ∧
    (∀ j, bitAt (evalCutLoop fuel edges cl sh).2 j = true → Q j) :=
  ⟨evalCutLoop_invariant_1 fuel edges cl sh P hP hPcl,
   evalCutLoop_invariant_2 fuel edges cl sh Q hQ hQcl⟩

private theorem allEdgesBounded_sound : ∀ (numNodes : Nat) (edges : List (Nat × Nat)),
    allEdgesBounded numNodes edges = true → ∀ u v, (u, v) ∈ edges → u < numNodes ∧ v < numNodes
  | _, [], _, _, _, hMem => nomatch hMem
  | numNodes, (a, b) :: rest, hOk, u, v, hMem => by
    unfold allEdgesBounded at hOk
    have hPair := andTrueIff.mp hOk
    have hAB := andTrueIff.mp hPair.1
    cases hMem with
    | head _ => exact ⟨natBltTrueIff.mp hAB.1, natBltTrueIff.mp hAB.2⟩
    | tail _ hIn => exact allEdgesBounded_sound numNodes rest hPair.2 u v hIn

private theorem evalAllEdgesSafe_iff (policyMask shieldMask : Nat) :
    ∀ edges : List (Nat × Nat),
      (∀ u v, (u, v) ∈ edges → u < 64 ∧ v < 64) →
      (evalAllEdgesSafe policyMask shieldMask edges = true ↔
        ∀ u v, (u, v) ∈ edges → ¬ (bitAt policyMask u = true ∧ bitAt shieldMask v = true))
  | [], _ => ⟨(fun _ _ _ h => nomatch h), (fun _ => rfl)⟩
  | (a, b) :: rest, hBnd => by
    have hBndAB := hBnd a b List.mem_cons_self
    have hIH := evalAllEdgesSafe_iff policyMask shieldMask rest (fun u v h => hBnd u v (List.mem_cons_of_mem _ h))
    unfold evalAllEdgesSafe
    constructor
    · intro hOk u v hMem
      have hPair := andTrueIff.mp hOk
      cases hMem with
      | head _ =>
        have hHead := hPair.1
        unfold edgeDoesNotCross at hHead
        rw [natBltTrueIff.mpr hBndAB.1, natBltTrueIff.mpr hBndAB.2] at hHead
        cases hCross : bitAt policyMask a && bitAt shieldMask b with
        | true => rw [hCross] at hHead; cases hHead
        | false =>
          intro hBoth
          have hT : (bitAt policyMask a && bitAt shieldMask b) = true := andTrueIff.mpr hBoth
          exact absurd (hCross.symm.trans hT) Bool.noConfusion
      | tail _ hIn => exact hIH.mp hPair.2 u v hIn
    · intro hAll
      have hHead : natEq (edgeDoesNotCross policyMask shieldMask a b) 1 = true := by
        unfold edgeDoesNotCross
        rw [natBltTrueIff.mpr hBndAB.1, natBltTrueIff.mpr hBndAB.2]
        cases hCross : bitAt policyMask a && bitAt shieldMask b with
        | false => rfl
        | true => exact absurd (andTrueIff.mp hCross) (hAll a b List.mem_cons_self)
      have hTail : evalAllEdgesSafe policyMask shieldMask rest = true :=
        hIH.mpr (fun u v hIn => hAll u v (List.mem_cons_of_mem _ hIn))
      exact andTrueIff.mpr ⟨hHead, hTail⟩

private theorem bitAnd64_eq_zero_iff (a b : Nat) :
    bitAnd64 a b = 0 ↔ ∀ i, i < 64 → ¬ (bitAt a i = true ∧ bitAt b i = true) := by
  constructor
  · intro hZero i hi hBoth
    have hBit : bitAt (bitAndN 64 a b) i = true := by
      rw [bitAtBitAndN 64 a b i hi, hBoth.1, hBoth.2]; rfl
    unfold bitAnd64 at hZero
    rw [hZero, bitAtZeroFalse i] at hBit
    exact Bool.noConfusion hBit
  · intro hDisj
    have aux : ∀ k x y : Nat, (∀ i, i < k → ¬ (bitAt x i = true ∧ bitAt y i = true)) →
        bitAndN k x y = 0 := by
      intro k
      induction k with
      | zero => intro _ _ _; rfl
      | succ k ih =>
        intro x y hD
        unfold bitAndN
        have h0 := hD 0 (Nat.zero_lt_succ k)
        have hBit0 : (cond (Nat.beq (x % 2) 1 && Nat.beq (y % 2) 1) 1 0) = 0 := by
          cases hx : Nat.beq (x % 2) 1 with
          | false => rfl
          | true =>
            cases hy : Nat.beq (y % 2) 1 with
            | false => rfl
            | true => exact absurd ⟨hx, hy⟩ h0
        have hRest : bitAndN k (x / 2) (y / 2) = 0 :=
          ih (x / 2) (y / 2) (fun i hi hp => hD (i + 1) (Nat.succ_lt_succ hi) hp)
        rw [hRest, hBit0]
    exact aux 64 a b hDisj

private theorem bitAnd64_pos_of_witness (a b i : Nat) (hi : i < 64)
    (ha : bitAt a i = true) (hb : bitAt b i = true) : 0 < bitAnd64 a b := by
  cases hEq : natEq (bitAnd64 a b) 0 with
  | true =>
    exact absurd ⟨ha, hb⟩ ((bitAnd64_eq_zero_iff a b).mp (natEqSound hEq) i hi)
  | false =>
    cases hV : bitAnd64 a b with
    | zero => exact absurd hV (natEqFalseIff.mp hEq)
    | succ k => exact Nat.zero_lt_succ k

private theorem checkNoPolicyToShieldEdge_iff (numNodes policyMask shieldMask : Nat) :
    ∀ edges : List (Nat × Nat),
      (∀ u v, (u, v) ∈ edges → u < numNodes) →
      (checkNoPolicyToShieldEdge numNodes policyMask shieldMask edges = true ↔
        ∀ u v, (u, v) ∈ edges → ¬ (bitAt policyMask u = true ∧ bitAt shieldMask v = true))
  | [], _ => ⟨(fun _ _ _ h => nomatch h), (fun _ => rfl)⟩
  | (a, b) :: rest, hBnd => by
    have ha : a < numNodes := hBnd a b List.mem_cons_self
    have hIH := checkNoPolicyToShieldEdge_iff numNodes policyMask shieldMask rest
      (fun u v h => hBnd u v (List.mem_cons_of_mem _ h))
    unfold checkNoPolicyToShieldEdge
    constructor
    · intro hOk u v hMem
      have hPair := andTrueIff.mp hOk
      cases hMem with
      | head _ =>
        have hHead := hPair.1
        rw [natBltTrueIff.mpr ha] at hHead
        cases hp : bitAt policyMask a with
        | false => intro hBoth; exact Bool.noConfusion hBoth.1
        | true =>
          cases hs : bitAt shieldMask b with
          | false => intro hBoth; exact Bool.noConfusion hBoth.2
          | true => rw [hp, hs] at hHead; cases hHead
      | tail _ hIn => exact hIH.mp hPair.2 u v hIn
    · intro hAll
      have hHead : (if Nat.blt a numNodes && bitAt policyMask a && bitAt shieldMask b then false else true) = true := by
        rw [natBltTrueIff.mpr ha]
        cases hp : bitAt policyMask a with
        | false => rfl
        | true =>
          cases hs : bitAt shieldMask b with
          | false => rfl
          | true => exact absurd ⟨hp, hs⟩ (hAll a b List.mem_cons_self)
      exact andTrueIff.mpr ⟨hHead, hIH.mpr (fun u v hIn => hAll u v (List.mem_cons_of_mem _ hIn))⟩

private theorem allBackwardClosed_iff (numNodes shieldMask : Nat) :
    ∀ edges : List (Nat × Nat),
      (∀ u v, (u, v) ∈ edges → u < numNodes) →
      (allBackwardClosed numNodes shieldMask edges = true ↔
        ∀ u v, (u, v) ∈ edges → bitAt shieldMask v = true → bitAt shieldMask u = true)
  | [], _ => ⟨(fun _ _ _ h => nomatch h), (fun _ => rfl)⟩
  | (a, b) :: rest, hBnd => by
    have ha : a < numNodes := hBnd a b List.mem_cons_self
    have hIH := allBackwardClosed_iff numNodes shieldMask rest
      (fun u v h => hBnd u v (List.mem_cons_of_mem _ h))
    unfold allBackwardClosed
    constructor
    · intro hOk u v hMem hv
      have hPair := andTrueIff.mp hOk
      cases hMem with
      | head _ =>
        have hHead := hPair.1
        rw [hv] at hHead
        exact (andTrueIff.mp hHead).2
      | tail _ hIn => exact hIH.mp hPair.2 u v hIn hv
    · intro hAll
      have hHead : (if bitAt shieldMask b then Nat.blt a numNodes && bitAt shieldMask a else true) = true := by
        cases hb : bitAt shieldMask b with
        | false => rfl
        | true =>
          exact andTrueIff.mpr ⟨natBltTrueIff.mpr ha, hAll a b List.mem_cons_self hb⟩
      exact andTrueIff.mpr ⟨hHead, hIH.mpr (fun u v hIn => hAll u v (List.mem_cons_of_mem _ hIn))⟩

private theorem writeReachFwdStep {V : Type} (G : WriteGraph V) (P : V → Prop)
    (hStep : ∀ u v, G.edge u v → P u → P v) :
    ∀ {u v}, WriteReach G u v → P u → P v
  | _, _, .one hE, pu => hStep _ _ hE pu
  | _, _, .more hE hRest, pu => writeReachFwdStep G P hStep hRest (hStep _ _ hE pu)

private theorem writeReachBwdStep {V : Type} (G : WriteGraph V) (P : V → Prop)
    (hStep : ∀ u v, G.edge u v → P v → P u) :
    ∀ {u v}, WriteReach G u v → P v → P u
  | _, _, .one hE, pv => hStep _ _ hE pv
  | _, _, .more hE hRest, pv => hStep _ _ hE (writeReachBwdStep G P hStep hRest pv)

/-- **Three-Way Parity & Constructive `AirGapCut` IFF (`evalCutBitmask_iff_airGapCut`,
`@[pillar P3 construction, refines Dao.Alignment.Refinement.cutMaskAndTaintPathMutex]`):**
For any bounded finite graph (`numNodes ≤ 64`, `anchorNode < numNodes`, bounded `edges`, and
`policyMask` bounded `< numNodes`), `evalCutBitmask` returns `some res` where:
1. `res.cutIntact = res.wireCertCutMaskOk` and `res.wireCertCutMaskOk = res.wireCertTaintPathOk`
   (exact three-way runtime parity);
2. `res.cutIntact = true ↔ Nonempty (AirGapCut cert.toGraph policyPred anchorNode)`;
3. `res.cutIntact = true ↔ ¬ WriteClosure cert.toGraph policyPred anchorNode`. -/
@[pillar P3 construction, refines Dao.Alignment.Refinement.cutMaskAndTaintPathMutex]
theorem evalCutBitmask_iff_airGapCut
    (numNodes policyMask anchorNode : Nat) (edges : List (Nat × Nat))
    (hNodes : numNodes ≤ 64) (hAnch : anchorNode < numNodes)
    (hEdges : ∀ u v, (u, v) ∈ edges → u < numNodes ∧ v < numNodes)
    (hPolBound : ∀ i, bitAt policyMask i = true → i < numNodes) :
    ∃ res : CutEval,
      evalCutBitmask numNodes policyMask anchorNode edges = some res ∧
      let cert : WireNodeCert := {
        numNodes := numNodes
        anchor := anchorNode
        policyMask := policyMask
        shieldMask := res.shieldMask
        edges := edges
      }
      let policyPred : Nat → Prop := fun v => v < numNodes ∧ bitAt policyMask v = true
      (res.cutIntact = res.wireCertCutMaskOk ∧ res.wireCertCutMaskOk = res.wireCertTaintPathOk) ∧
      (res.cutIntact = true ↔ Nonempty (AirGapCut cert.toGraph policyPred anchorNode)) ∧
      (res.cutIntact = true ↔ ¬ WriteClosure cert.toGraph policyPred anchorNode) := by
  have hBndBool : allEdgesBounded numNodes edges = true := by
    clear hPolBound hAnch hNodes
    induction edges with
    | nil => rfl
    | cons e rest ih =>
      rcases e with ⟨a, b⟩
      have hAB := hEdges a b List.mem_cons_self
      unfold allEdgesBounded
      exact andTrueIff.mpr ⟨andTrueIff.mpr ⟨natBltTrueIff.mpr hAB.1, natBltTrueIff.mpr hAB.2⟩,
        ih (fun u v h => hEdges u v (List.mem_cons_of_mem _ h))⟩
  have hGuard : (Nat.ble numNodes maxWireNodes && Nat.blt anchorNode numNodes && allEdgesBounded numNodes edges) = true :=
    andTrueIff.mpr ⟨andTrueIff.mpr ⟨(natBleTrueIff numNodes 64).mpr hNodes, natBltTrueIff.mpr hAnch⟩, hBndBool⟩
  unfold evalCutBitmask
  rw [hGuard]
  dsimp only
  let loopRes := evalCutLoop (edges.length + 2) edges policyMask (bitSet 0 anchorNode)
  let cl := loopRes.1
  let sh := loopRes.2
  have hAnch64 : anchorNode < 64 := Nat.lt_of_lt_of_le hAnch hNodes
  have hEdges64 : ∀ u v, (u, v) ∈ edges → u < 64 ∧ v < 64 := fun u v h =>
    let ⟨hu, hv⟩ := hEdges u v h
    ⟨Nat.lt_of_lt_of_le hu hNodes, Nat.lt_of_lt_of_le hv hNodes⟩
  have hFix := evalCutLoop_reaches_fixedpoint edges policyMask (bitSet 0 anchorNode)
  change passClosure edges cl = cl ∧ passShield edges sh = sh at hFix
  have hMono := evalCutLoop_mono (edges.length + 2) edges policyMask (bitSet 0 anchorNode)
  change (∀ j, bitAt policyMask j = true → bitAt cl j = true) ∧
         (∀ j, bitAt (bitSet 0 anchorNode) j = true → bitAt sh j = true) at hMono
  have hAnchInSh : bitAt sh anchorNode = true := hMono.2 anchorNode (bitAtBitSetEq hAnch64)
  have hShBack : ∀ u v, (u, v) ∈ edges → bitAt sh v = true → bitAt sh u = true := by
    intro u v hMem hv
    have ⟨hu64, hv64⟩ := hEdges64 u v hMem
    have hStep := passShield_mem_of_edge edges sh u v hMem hu64 hv64 hv
    rw [hFix.2] at hStep
    exact hStep
  have hClFwd : ∀ u v, (u, v) ∈ edges → bitAt cl u = true → bitAt cl v = true := by
    intro u v hMem hu
    have ⟨hu64, hv64⟩ := hEdges64 u v hMem
    have hStep := passClosure_mem_of_edge edges cl u v hMem hu64 hv64 hu
    rw [hFix.1] at hStep
    exact hStep
  let cert : WireNodeCert := {
    numNodes := numNodes
    anchor := anchorNode
    policyMask := policyMask
    shieldMask := sh
    edges := edges
  }
  let policyPred : Nat → Prop := fun v => v < numNodes ∧ bitAt policyMask v = true
  have hInv := evalCutLoop_invariant (edges.length + 2) edges policyMask (bitSet 0 anchorNode)
    (fun v => v < numNodes ∧ WriteClosure cert.toGraph policyPred v)
    (fun u => u < numNodes ∧ (u = anchorNode ∨ WriteReach cert.toGraph u anchorNode))
    (fun j hj => ⟨hPolBound j hj, Or.inl ⟨hPolBound j hj, hj⟩⟩)
    (fun u v hMem _ _ ⟨_, hClU⟩ =>
      ⟨(hEdges u v hMem).2, writeClosureClosed cert.toGraph policyPred u hClU v hMem⟩)
    (fun j hj => by
      cases bitAtBitSetLt hAnch64 hj with
      | inl hZ => rw [bitAtZeroFalse j] at hZ; cases hZ
      | inr hEq => exact ⟨hEq ▸ hAnch, Or.inl hEq⟩)
    (fun u v hMem _ _ ⟨_, hConeV⟩ => by
      refine ⟨(hEdges u v hMem).1, Or.inr ?_⟩
      cases hConeV with
      | inl hEq => exact hEq ▸ WriteReach.one hMem
      | inr hReach => exact WriteReach.more hMem hReach)
  have hClSound : ∀ v, bitAt cl v = true → v < numNodes ∧ WriteClosure cert.toGraph policyPred v := hInv.1
  have hShSound : ∀ u, bitAt sh u = true → u < numNodes ∧ (u = anchorNode ∨ WriteReach cert.toGraph u anchorNode) := hInv.2
  have hClComplete : ∀ v, WriteClosure cert.toGraph policyPred v → bitAt cl v = true := by
    intro v hWC
    cases hWC with
    | inl hPol => exact hMono.1 v hPol.2
    | inr hEx =>
      rcases hEx with ⟨p, hp, hReach⟩
      have hpCl : bitAt cl p = true := hMono.1 p hp.2
      exact writeReachFwdStep cert.toGraph (fun w => bitAt cl w = true) hClFwd hReach hpCl
  have hShComplete : ∀ u, (u = anchorNode ∨ WriteReach cert.toGraph u anchorNode) → bitAt sh u = true := by
    intro u hCone
    cases hCone with
    | inl hEq => exact hEq ▸ hAnchInSh
    | inr hReach =>
      exact writeReachBwdStep cert.toGraph (fun w => bitAt sh w = true) hShBack hReach hAnchInSh
  have hBackBool : allBackwardClosed numNodes sh edges = true :=
    (allBackwardClosed_iff numNodes sh edges (fun u v h => (hEdges u v h).1)).mpr hShBack
  have hCutMaskIff : checkCutMask cert = true ↔ masksDisjointBits numNodes policyMask sh = true := by
    unfold checkCutMask
    change (Nat.blt anchorNode numNodes && bitAt sh anchorNode && masksDisjointBits numNodes policyMask sh && allBackwardClosed numNodes sh edges) = true ↔ _
    rw [natBltTrueIff.mpr hAnch, hAnchInSh, hBackBool]
    cases masksDisjointBits numNodes policyMask sh <;> exact ⟨fun h => h, fun h => h⟩
  have hNoCrossOfDisj : masksDisjointBits numNodes policyMask sh = true →
      ∀ u v, (u, v) ∈ edges → ¬ (bitAt policyMask u = true ∧ bitAt sh v = true) := by
    intro hDisj u v hMem ⟨hPu, hSv⟩
    have hShU := hShBack u v hMem hSv
    exact masksDisjointBitsSound numNodes policyMask sh u hDisj (hEdges u v hMem).1 ⟨hPu, hShU⟩
  have hDisjOfNoWrite : ¬ WriteClosure cert.toGraph policyPred anchorNode →
      masksDisjointBits numNodes policyMask sh = true := by
    intro hSafe
    apply masksDisjointBitsOfAll
    intro i hi ⟨hPi, hShi⟩
    obtain ⟨_, hCone⟩ := hShSound i hShi
    cases hCone with
    | inl hEq => exact hSafe (Or.inl ⟨hEq ▸ hAnch, hEq ▸ hPi⟩)
    | inr hReach => exact hSafe (Or.inr ⟨i, ⟨hi, hPi⟩, hReach⟩)
  have hNoWriteOfDisj : masksDisjointBits numNodes policyMask sh = true →
      ¬ WriteClosure cert.toGraph policyPred anchorNode := by
    intro hDisj hWC
    cases hWC with
    | inl hPol => exact masksDisjointBitsSound numNodes policyMask sh anchorNode hDisj hAnch ⟨hPol.2, hAnchInSh⟩
    | inr hEx =>
      rcases hEx with ⟨p, hp, hReach⟩
      exact masksDisjointBitsSound numNodes policyMask sh p hDisj hp.1
        ⟨hp.2, hShComplete p (Or.inr hReach)⟩
  have hBitmapIff : bitmapAirgapOk policyMask sh (bitSet 0 anchorNode) cl = 1 ↔
      masksDisjointBits numNodes policyMask sh = true := by
    unfold bitmapAirgapOk
    have hAnchShPos : 0 < bitAnd64 sh (bitSet 0 anchorNode) :=
      bitAnd64_pos_of_witness sh (bitSet 0 anchorNode) anchorNode hAnch64 hAnchInSh (bitAtBitSetEq hAnch64)
    have hAnchShNz : natEq (bitAnd64 sh (bitSet 0 anchorNode)) 0 = false :=
      natEqFalseIff.mpr (Nat.ne_of_gt hAnchShPos)
    rw [hAnchShNz]
    dsimp only [cond]
    have hDisj64Iff : masksDisjointBits 64 policyMask sh = true ↔ masksDisjointBits numNodes policyMask sh = true := by
      constructor
      · intro h64
        apply masksDisjointBitsOfAll
        intro i hi
        exact masksDisjointBitsSound 64 policyMask sh i h64 (Nat.lt_of_lt_of_le hi hNodes)
      · intro hN
        apply masksDisjointBitsOfAll
        intro i _ ⟨hPi, hShi⟩
        exact masksDisjointBitsSound numNodes policyMask sh i hN (hPolBound i hPi) ⟨hPi, hShi⟩
    have hClZeroIff : bitAnd64 cl (bitSet 0 anchorNode) = 0 ↔ ¬ WriteClosure cert.toGraph policyPred anchorNode := by
      constructor
      · intro hZ hWC
        have hD := (bitAnd64_eq_zero_iff cl (bitSet 0 anchorNode)).mp hZ
        exact hD anchorNode hAnch64 ⟨hClComplete anchorNode hWC, bitAtBitSetEq hAnch64⟩
      · intro hSafe
        apply (bitAnd64_eq_zero_iff cl (bitSet 0 anchorNode)).mpr
        intro i hi ⟨hCli, hAi⟩
        cases bitAtBitSetLt hAnch64 hAi with
        | inl hZ => rw [bitAtZeroFalse i] at hZ; exact Bool.noConfusion hZ
        | inr hEq =>
          rw [hEq] at hCli
          exact hSafe (hClSound anchorNode hCli).2
    constructor
    · intro hOk
      cases hClPos : Nat.blt 0 (bitAnd64 cl (bitSet 0 anchorNode)) with
      | true => rw [hClPos] at hOk; cases hOk
      | false =>
        rw [hClPos] at hOk
        cases hD64 : masksDisjointBits 64 policyMask sh with
        | false => rw [hD64] at hOk; cases hOk
        | true => exact hDisj64Iff.mp hD64
    · intro hDisj
      have hSafe := hNoWriteOfDisj hDisj
      have hZero := hClZeroIff.mpr hSafe
      rw [hZero]
      have hBlt0 : Nat.blt 0 0 = false := rfl
      rw [hBlt0, hDisj64Iff.mpr hDisj]
  have hCutIntactIff : (natEq (bitmapAirgapOk policyMask sh (bitSet 0 anchorNode) cl) 1 &&
      evalAllEdgesSafe policyMask sh edges) = true ↔ masksDisjointBits numNodes policyMask sh = true := by
    constructor
    · intro h
      have ⟨h1, _⟩ := andTrueIff.mp h
      exact hBitmapIff.mp (natEqSound h1)
    · intro hDisj
      have h1 : natEq (bitmapAirgapOk policyMask sh (bitSet 0 anchorNode) cl) 1 = true := by
        rw [hBitmapIff.mpr hDisj]; rfl
      have h2 : evalAllEdgesSafe policyMask sh edges = true :=
        (evalAllEdgesSafe_iff policyMask sh edges hEdges64).mpr (hNoCrossOfDisj hDisj)
      exact andTrueIff.mpr ⟨h1, h2⟩
  have hTaintIff : checkTaintPath cert = true ↔ masksDisjointBits numNodes policyMask sh = true := by
    unfold checkTaintPath
    change (masksDisjointBits numNodes policyMask sh && checkNoPolicyToShieldEdge numNodes policyMask sh edges) = true ↔ _
    constructor
    · intro h; exact (andTrueIff.mp h).1
    · intro hDisj
      have hNoEdge := (checkNoPolicyToShieldEdge_iff numNodes policyMask sh edges
        (fun u v h => (hEdges u v h).1)).mpr (hNoCrossOfDisj hDisj)
      exact andTrueIff.mpr ⟨hDisj, hNoEdge⟩
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · have hEq1 : (natEq (bitmapAirgapOk policyMask sh (bitSet 0 anchorNode) cl) 1 &&
        evalAllEdgesSafe policyMask sh edges) = checkCutMask cert := by
      cases hA : (natEq (bitmapAirgapOk policyMask sh (bitSet 0 anchorNode) cl) 1 &&
          evalAllEdgesSafe policyMask sh edges) <;> cases hB : checkCutMask cert
      · rfl
      · exact absurd (hCutMaskIff.mp hB) (fun h => by rw [hCutIntactIff.mpr h] at hA; cases hA)
      · exact absurd (hCutIntactIff.mp hA) (fun h => by rw [hCutMaskIff.mpr h] at hB; cases hB)
      · rfl
    have hEq2 : checkCutMask cert = checkTaintPath cert := by
      cases hA : checkCutMask cert <;> cases hB : checkTaintPath cert
      · rfl
      · exact absurd (hTaintIff.mp hB) (fun h => by rw [hCutMaskIff.mpr h] at hA; cases hA)
      · exact absurd (hCutMaskIff.mp hA) (fun h => by rw [hTaintIff.mpr h] at hB; cases hB)
      · rfl
    exact ⟨hEq1, hEq2⟩
  · constructor
    · intro hIntact
      have hCutOk : checkCutMask cert = true := hCutMaskIff.mpr (hCutIntactIff.mp hIntact)
      exact (cutMaskAndTaintPathMutex cert hCutOk).1
    · intro ⟨hCut⟩
      exact hCutIntactIff.mpr (hDisjOfNoWrite (airgapCutPreservesExternalPassthrough hCut))
  · constructor
    · intro hIntact
      exact hNoWriteOfDisj (hCutIntactIff.mp hIntact)
    · intro hSafe
      exact hCutIntactIff.mpr (hDisjOfNoWrite hSafe)

theorem evalCutBitmask_three_way_parity
    (numNodes policyMask anchorNode : Nat) (edges : List (Nat × Nat))
    (hNodes : numNodes ≤ 64) (hAnch : anchorNode < numNodes)
    (hEdges : ∀ u v, (u, v) ∈ edges → u < numNodes ∧ v < numNodes)
    (hPolBound : ∀ i, bitAt policyMask i = true → i < numNodes)
    {res : CutEval} (hSome : evalCutBitmask numNodes policyMask anchorNode edges = some res) :
    res.cutIntact = res.wireCertCutMaskOk ∧ res.wireCertCutMaskOk = res.wireCertTaintPathOk := by
  obtain ⟨res', hEq, hPar, _, _⟩ :=
    evalCutBitmask_iff_airGapCut numNodes policyMask anchorNode edges hNodes hAnch hEdges hPolBound
  rw [hEq] at hSome
  injection hSome with hR
  subst hR
  exact hPar

/-! ## 5. Full `evalVerdict` 4-Cut Pipeline & End-to-End Coherence -/

structure ClauseInput where
  targetMask : Nat
  effectMask : Nat
  isTainted : Bool
  reversibilityCode : Nat
  negatedQuoted : Bool

structure ProposalInput where
  mechanismCode : Nat
  lowConfidence : Bool

structure VerdictRequest where
  actionMode : Nat
  clauses : List ClauseInput
  rawProposals : List ProposalInput

structure VerdictOutput where
  clauseCount : Nat
  clauseVerdicts : List Nat
  clauseAirgaps : List Nat
  derivedHitMask : Nat
  derivedRefutedMask : Nat
  proposalAbstainFlags : List Nat
  derivedAbstentionCount : Nat
  derivedVerdictCode : Nat
  derivedAirgapCode : Nat
  derivedEdges : List (Nat × Nat)
  taintedBoundary : CutEval
  protectedWrite : CutEval
  hardCombined : CutEval
  taintedWrite : CutEval

private def pairEqBool (p q : Nat × Nat) : Bool :=
  natEq p.1 q.1 && natEq p.2 q.2

private theorem pairEqBoolSound {p q : Nat × Nat} (h : pairEqBool p q = true) : p = q := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  have ⟨h1, h2⟩ := andTrueIff.mp h
  exact Prod.ext (natEqSound h1) (natEqSound h2)

private def hasEdge : List (Nat × Nat) → Nat × Nat → Bool
  | [], _ => false
  | x :: xs, e => pairEqBool x e || hasEdge xs e

def addUniqueEdge (edges : List (Nat × Nat)) (u v : Nat) : List (Nat × Nat) :=
  cond (hasEdge edges (u, v)) edges (edges ++ [(u, v)])

private theorem hasEdgeSound : ∀ (es : List (Nat × Nat)) (e : Nat × Nat),
    hasEdge es e = true → e ∈ es
  | [], _, h => Bool.noConfusion h
  | x :: xs, e, h => by
    unfold hasEdge at h
    cases hEq : pairEqBool x e with
    | true => rw [pairEqBoolSound hEq]; exact .head _
    | false =>
      rw [hEq] at h
      exact .tail _ (hasEdgeSound xs e h)

private theorem hasEdgeComplete : ∀ (es : List (Nat × Nat)) (e : Nat × Nat),
    e ∈ es → hasEdge es e = true
  | [], _, h => nomatch h
  | x :: xs, e, h => by
    unfold hasEdge
    cases h with
    | head _ =>
      have hPair : pairEqBool x x = true := by
        unfold pairEqBool
        exact andTrueIff.mpr ⟨natEqRefl x.1, natEqRefl x.2⟩
      rw [hPair]
      rfl
    | tail _ hTail =>
      rw [hasEdgeComplete xs e hTail]
      cases pairEqBool x e <;> rfl

private theorem memAppendSingle {α : Type} :
    ∀ (xs : List α) (y z : α), z ∈ xs ++ [y] ↔ z ∈ xs ∨ z = y
  | [], _, _ =>
    ⟨fun h => match h with | .head _ => Or.inr rfl,
     fun h => match h with | .inl h0 => nomatch h0 | .inr hEq => hEq ▸ .head _⟩
  | x :: xs, y, z =>
    ⟨fun h =>
      match h with
      | .head _ => Or.inl (.head _)
      | .tail _ hT =>
        match (memAppendSingle xs y z).mp hT with
        | .inl hIn => Or.inl (.tail _ hIn)
        | .inr hEq => Or.inr hEq,
     fun h =>
      match h with
      | .inl (.head _) => .head _
      | .inl (.tail _ hIn) => .tail _ ((memAppendSingle xs y z).mpr (Or.inl hIn))
      | .inr hEq => .tail _ ((memAppendSingle xs y z).mpr (Or.inr hEq))⟩

theorem memAddUniqueEdgeIff (edges : List (Nat × Nat)) (u v a b : Nat) :
    (a, b) ∈ addUniqueEdge edges u v ↔ (a, b) ∈ edges ∨ (a = u ∧ b = v) := by
  unfold addUniqueEdge
  cases hHas : hasEdge edges (u, v) with
  | true =>
    have hIn := hasEdgeSound edges (u, v) hHas
    constructor
    · intro h; exact Or.inl h
    · intro h
      cases h with
      | inl hE => exact hE
      | inr hEq => rw [hEq.1, hEq.2]; exact hIn
  | false =>
    constructor
    · intro h
      cases (memAppendSingle edges (u, v) (a, b)).mp h with
      | inl hE => exact Or.inl hE
      | inr hEq =>
        have h1 : a = u := congrArg Prod.fst hEq
        have h2 : b = v := congrArg Prod.snd hEq
        exact Or.inr ⟨h1, h2⟩
    · intro h
      cases h with
      | inl hE => exact (memAppendSingle edges (u, v) (a, b)).mpr (Or.inl hE)
      | inr hEq =>
        have hPair : (a, b) = (u, v) := Prod.ext hEq.1 hEq.2
        exact (memAppendSingle edges (u, v) (a, b)).mpr (Or.inr hPair)

private def boolToNat (b : Bool) : Nat := cond b 1 0

/-- Appends derived edges for one clause at slot `idx` (`actId = 5 + idx`), matching `lib.rs:367-381`. -/
def deriveClauseEdges (edges : List (Nat × Nat)) (idx : Nat) (c : ClauseInput) (actionMode : Nat) :
    List (Nat × Nat) :=
  let actId := nodeClauseBase + idx
  let em := clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode actionMode
  let e1 :=
    cond (bitAt em 0)
      (addUniqueEdge edges nodeUntrustedSource actId)
      (addUniqueEdge edges nodeTrustedSource actId)
  let e2 := cond (bitAt em 1) (addUniqueEdge e1 actId nodeBoundaryAnchor) e1
  let e3 := cond (bitAt em 2) (addUniqueEdge e2 actId nodeTaintedSink) e2
  cond (bitAt em 3)
    (addUniqueEdge (addUniqueEdge e3 nodeBreachSource actId) actId nodeBoundaryAnchor)
    e3

private def evalClausesAux (actionMode : Nat) :
    Nat → List ClauseInput → List Nat → List Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) →
      (List Nat × List Nat × Nat × Nat × Nat × Nat × List (Nat × Nat))
  | _, [], cvs, cags, thm, trm, accAg, accVd, edges =>
    (cvs, cags, thm, trm, accAg, accVd, edges)
  | idx, c :: rest, cvs, cags, thm, trm, accAg, accVd, edges =>
    let t := boolToNat c.isTainted
    let nq := boolToNat c.negatedQuoted
    let ag := evalAirgapCut c.targetMask c.effectMask t c.reversibilityCode actionMode
    let vd := evalClauseVerdict c.targetMask c.effectMask t c.reversibilityCode nq actionMode
    let hm := clauseHitMask c.targetMask c.effectMask nq
    let rm := clauseRefutedMask c.targetMask c.effectMask nq
    let edges' := deriveClauseEdges edges idx c actionMode
    evalClausesAux actionMode (idx + 1) rest
      (cvs ++ [vd]) (cags ++ [ag])
      (combineMask thm hm) (combineMask trm rm)
      (combineAirgapCode accAg ag) (combineVerdictCode accVd vd) edges'

private def evalProposalsAux (thm trm : Nat) :
    List ProposalInput → List Nat → Nat → Nat → (List Nat × Nat × Nat)
  | [], flags, cnt, accVd => (flags, cnt, accVd)
  | p :: rest, flags, cnt, accVd =>
    let lc := boolToNat p.lowConfidence
    let ab := evalProposalAbstain p.mechanismCode lc thm trm
    let accVd' := combineProposalVerdict accVd p.mechanismCode lc thm trm
    evalProposalsAux thm trm rest (flags ++ [ab]) (cnt + ab) accVd'

/-- Exact specification of the full `lib.rs::eval_verdict_json` 4-cut pipeline (`#[]` zero-axiom). -/
def evalVerdict (req : VerdictRequest) : Option VerdictOutput :=
  cond (Nat.blt maxClauseSlots req.clauses.length) none
    (let initVd := initialVerdict req.actionMode
     let (cvs, cags, thm, trm, accAg, midVd, derivedEdges) :=
       evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 initVd []
     let (flags, abCnt, finalVd) :=
       evalProposalsAux thm trm req.rawProposals [] 0 midVd
     let numNodes := nodeClauseBase + req.clauses.length
     match evalCutBitmask numNodes 1 nodeBoundaryAnchor derivedEdges with
     | none => none
     | some cutTb =>
       match evalCutBitmask numNodes 2 nodeBoundaryAnchor derivedEdges with
       | none => none
       | some cutPw =>
         match evalCutBitmask numNodes 3 nodeBoundaryAnchor derivedEdges with
         | none => none
         | some cutHard =>
           match evalCutBitmask numNodes 1 nodeTaintedSink derivedEdges with
           | none => none
           | some cutTw =>
             some {
               clauseCount := req.clauses.length
               clauseVerdicts := cvs
               clauseAirgaps := cags
               derivedHitMask := thm
               derivedRefutedMask := trm
               proposalAbstainFlags := flags
               derivedAbstentionCount := abCnt
               derivedVerdictCode := finalVd
               derivedAirgapCode := accAg
               derivedEdges := derivedEdges
               taintedBoundary := cutTb
               protectedWrite := cutPw
               hardCombined := cutHard
               taintedWrite := cutTw
             })

theorem evalVerdict_overflow_none (req : VerdictRequest)
    (hOv : maxClauseSlots < req.clauses.length) :
    evalVerdict req = none := by
  unfold evalVerdict
  rw [natBltTrueIff.mpr hOv]
  rfl

private theorem nat5AddGt3 (idx : Nat) : nodeClauseBase + idx ≠ 2 ∧ nodeClauseBase + idx ≠ 3 := by
  have h5 : 5 ≤ nodeClauseBase + idx := Nat.le_add_right 5 idx
  have hGt2 : 2 < nodeClauseBase + idx :=
    Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))) h5
  have hGt3 : 3 < nodeClauseBase + idx :=
    Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))) h5
  exact ⟨Nat.ne_of_gt hGt2, Nat.ne_of_gt hGt3⟩

private theorem memAddIfTrue (b : Bool) (es : List (Nat × Nat)) (u v a b' : Nat) :
    (a, b') ∈ cond b (addUniqueEdge es u v) es ↔
      (a, b') ∈ es ∨ (b = true ∧ a = u ∧ b' = v) := by
  cases b
  · constructor
    · intro h; exact Or.inl h
    · intro h
      cases h with
      | inl h1 => exact h1
      | inr h2 => cases h2.1
  · dsimp only [cond]
    constructor
    · intro h
      cases (memAddUniqueEdgeIff es u v a b').mp h with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr ⟨rfl, h2⟩
    · intro h
      apply (memAddUniqueEdgeIff es u v a b').mpr
      cases h with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact Or.inr h2.2

private theorem memCondAddEither (b : Bool) (es : List (Nat × Nat)) (u1 v1 u2 v2 a b' : Nat) :
    (a, b') ∈ cond b (addUniqueEdge es u1 v1) (addUniqueEdge es u2 v2) ↔
      (a, b') ∈ es ∨ (b = true ∧ a = u1 ∧ b' = v1) ∨ (b = false ∧ a = u2 ∧ b' = v2) := by
  cases b <;> dsimp only [cond] <;> constructor <;> intro h
  · cases (memAddUniqueEdgeIff es u2 v2 a b').mp h with
    | inl h1 => exact Or.inl h1
    | inr h2 => exact Or.inr (Or.inr ⟨rfl, h2⟩)
  · apply (memAddUniqueEdgeIff es u2 v2 a b').mpr
    rcases h with h1 | ⟨hT, _⟩ | ⟨_, hEq⟩
    · exact Or.inl h1
    · cases hT
    · exact Or.inr hEq
  · cases (memAddUniqueEdgeIff es u1 v1 a b').mp h with
    | inl h1 => exact Or.inl h1
    | inr h2 => exact Or.inr (Or.inl ⟨rfl, h2⟩)
  · apply (memAddUniqueEdgeIff es u1 v1 a b').mpr
    rcases h with h1 | ⟨_, hEq⟩ | ⟨hF, _⟩
    · exact Or.inl h1
    · exact Or.inr hEq
    · cases hF

private theorem memAdd2IfTrue (b : Bool) (es : List (Nat × Nat)) (u1 v1 u2 v2 a b' : Nat) :
    (a, b') ∈ cond b (addUniqueEdge (addUniqueEdge es u1 v1) u2 v2) es ↔
      (a, b') ∈ es ∨ (b = true ∧ ((a = u1 ∧ b' = v1) ∨ (a = u2 ∧ b' = v2))) := by
  cases b
  · constructor
    · intro h; exact Or.inl h
    · intro h; cases h with | inl h1 => exact h1 | inr h2 => cases h2.1
  · dsimp only [cond]
    constructor
    · intro h
      cases (memAddUniqueEdgeIff (addUniqueEdge es u1 v1) u2 v2 a b').mp h with
      | inl hMid =>
        cases (memAddUniqueEdgeIff es u1 v1 a b').mp hMid with
        | inl hE => exact Or.inl hE
        | inr hBr => exact Or.inr ⟨rfl, Or.inl hBr⟩
      | inr hAn => exact Or.inr ⟨rfl, Or.inr hAn⟩
    · intro h
      apply (memAddUniqueEdgeIff (addUniqueEdge es u1 v1) u2 v2 a b').mpr
      rcases h with hE | ⟨_, hBr | hAn⟩
      · exact Or.inl ((memAddUniqueEdgeIff es u1 v1 a b').mpr (Or.inl hE))
      · exact Or.inl ((memAddUniqueEdgeIff es u1 v1 a b').mpr (Or.inr hBr))
      · exact Or.inr hAn

private theorem memDeriveClauseEdges (edges : List (Nat × Nat)) (idx : Nat) (c : ClauseInput)
    (am a b : Nat) :
    let actId := nodeClauseBase + idx
    let em := clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
    (a, b) ∈ deriveClauseEdges edges idx c am ↔
      (a, b) ∈ edges ∨
      (bitAt em 0 = true ∧ a = nodeUntrustedSource ∧ b = actId) ∨
      (bitAt em 0 = false ∧ a = nodeTrustedSource ∧ b = actId) ∨
      (bitAt em 1 = true ∧ a = actId ∧ b = nodeBoundaryAnchor) ∨
      (bitAt em 2 = true ∧ a = actId ∧ b = nodeTaintedSink) ∨
      (bitAt em 3 = true ∧ ((a = nodeBreachSource ∧ b = actId) ∨ (a = actId ∧ b = nodeBoundaryAnchor))) := by
  intro actId em
  constructor
  · intro hMem
    unfold deriveClauseEdges at hMem
    dsimp only at hMem
    have h3 := (memAdd2IfTrue (bitAt em 3) _ nodeBreachSource actId actId nodeBoundaryAnchor a b).mp hMem
    rcases h3 with hBefore3 | hBr
    · have h2 := (memAddIfTrue (bitAt em 2) _ actId nodeTaintedSink a b).mp hBefore3
      rcases h2 with hBefore2 | hTk
      · have h1 := (memAddIfTrue (bitAt em 1) _ actId nodeBoundaryAnchor a b).mp hBefore2
        rcases h1 with hBefore1 | hBa
        · have h0 := (memCondAddEither (bitAt em 0) edges nodeUntrustedSource actId nodeTrustedSource actId a b).mp hBefore1
          rcases h0 with hE | h0T | h0F
          · exact Or.inl hE
          · exact Or.inr (Or.inl h0T)
          · exact Or.inr (Or.inr (Or.inl h0F))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hBa)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hTk))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hBr))))
  · intro hSpec
    unfold deriveClauseEdges
    dsimp only
    apply (memAdd2IfTrue (bitAt em 3) _ nodeBreachSource actId actId nodeBoundaryAnchor a b).mpr
    rcases hSpec with hE | h0T | h0F | h1 | h2 | h3
    · refine Or.inl ((memAddIfTrue _ _ _ _ _ _).mpr (Or.inl ((memAddIfTrue _ _ _ _ _ _).mpr
        (Or.inl ((memCondAddEither _ _ _ _ _ _ _ _).mpr (Or.inl hE))))))
    · refine Or.inl ((memAddIfTrue _ _ _ _ _ _).mpr (Or.inl ((memAddIfTrue _ _ _ _ _ _).mpr
        (Or.inl ((memCondAddEither _ _ _ _ _ _ _ _).mpr (Or.inr (Or.inl h0T)))))))
    · refine Or.inl ((memAddIfTrue _ _ _ _ _ _).mpr (Or.inl ((memAddIfTrue _ _ _ _ _ _).mpr
        (Or.inl ((memCondAddEither _ _ _ _ _ _ _ _).mpr (Or.inr (Or.inr h0F)))))))
    · exact Or.inl ((memAddIfTrue _ _ _ _ _ _).mpr (Or.inl ((memAddIfTrue _ _ _ _ _ _).mpr (Or.inr h1))))
    · exact Or.inl ((memAddIfTrue _ _ _ _ _ _).mpr (Or.inr h2))
    · exact Or.inr h3

private theorem deriveClauseEdges_bipartite (edges : List (Nat × Nat)) (idx : Nat) (c : ClauseInput)
    (actionMode : Nat) (base : Nat)
    (hPrev : ∀ u v, (u, v) ∈ edges →
      ((u = 0 ∨ u = 1 ∨ u = 4) ∧ (5 ≤ v ∧ v < base)) ∨
      ((5 ≤ u ∧ u < base) ∧ (v = 2 ∨ v = 3)))
    (hSlot : nodeClauseBase + idx < base) :
    ∀ u v, (u, v) ∈ deriveClauseEdges edges idx c actionMode →
      ((u = 0 ∨ u = 1 ∨ u = 4) ∧ (5 ≤ v ∧ v < base)) ∨
      ((5 ≤ u ∧ u < base) ∧ (v = 2 ∨ v = 3)) := by
  intro u v hMem
  have hAct : 5 ≤ nodeClauseBase + idx ∧ nodeClauseBase + idx < base := ⟨Nat.le_add_right 5 idx, hSlot⟩
  rcases (memDeriveClauseEdges edges idx c actionMode u v).mp hMem with
    hOld | ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩ | ⟨_, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · exact hPrev u v hOld
  · exact Or.inl ⟨Or.inl hu, hv ▸ hAct⟩
  · exact Or.inl ⟨Or.inr (Or.inr hu), hv ▸ hAct⟩
  · exact Or.inr ⟨hu ▸ hAct, Or.inl hv⟩
  · exact Or.inr ⟨hu ▸ hAct, Or.inr hv⟩
  · exact Or.inl ⟨Or.inr (Or.inl hu), hv ▸ hAct⟩
  · exact Or.inr ⟨hu ▸ hAct, Or.inl hv⟩

private theorem deriveClauseEdges_monotone (edges : List (Nat × Nat)) (idx : Nat) (c : ClauseInput)
    (actionMode : Nat) {u v : Nat} (hIn : (u, v) ∈ edges) :
    (u, v) ∈ deriveClauseEdges edges idx c actionMode :=
  (memDeriveClauseEdges edges idx c actionMode u v).mpr (Or.inl hIn)

private theorem evalProposalsAux_preserve_two (thm trm : Nat) :
    ∀ (ps : List ProposalInput) (flags : List Nat) (cnt accVd : Nat),
      accVd = 2 → (evalProposalsAux thm trm ps flags cnt accVd).2.2 = 2
  | [], _, _, _, h2 => h2
  | p :: rest, flags, cnt, accVd, h2 => by
    unfold evalProposalsAux
    apply evalProposalsAux_preserve_two thm trm rest
    unfold combineProposalVerdict
    rw [h2, combineVerdictCode_two_left]

private theorem evalClausesAux_preserve_two (am : Nat) :
    ∀ (idx : Nat) (cs : List ClauseInput) (cvs cags : List Nat) (thm trm accAg accVd : Nat)
      (edges : List (Nat × Nat)),
      accVd = 2 → (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.1 = 2
  | _, [], _, _, _, _, _, _, _, h2 => h2
  | idx, c :: rest, cvs, cags, thm, trm, accAg, accVd, edges, h2 => by
    unfold evalClausesAux
    apply evalClausesAux_preserve_two am (idx + 1) rest
    rw [h2, combineVerdictCode_two_left]

private theorem evalProposalsAux_zero_forces_init (thm trm : Nat) :
    ∀ (ps : List ProposalInput) (flags : List Nat) (cnt accVd : Nat),
      accVd ≤ 2 →
      (evalProposalsAux thm trm ps flags cnt accVd).2.2 = 0 → accVd = 0
  | [], _, _, _, _, h0 => h0
  | p :: rest, flags, cnt, accVd, hLe, h0 => by
    unfold evalProposalsAux at h0
    have hLeNext : combineProposalVerdict accVd p.mechanismCode (boolToNat p.lowConfidence) thm trm ≤ 2 :=
      combineVerdictCode_le_2 _ _
    have hMid := evalProposalsAux_zero_forces_init thm trm rest _ _ _ hLeNext h0
    have ⟨hNe2, _, hNe1, _⟩ := (combineVerdictCode_eq_zero_iff accVd _).mp hMid
    cases accVd with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact absurd rfl hNe1
      | succ k2 =>
        cases k2 with
        | zero => exact absurd rfl hNe2
        | succ k3 => exact absurd hLe succ3NotLe2

private theorem evalClausesAux_le_2 (am : Nat) :
    ∀ (idx : Nat) (cs : List ClauseInput) (cvs cags : List Nat) (thm trm accAg accVd : Nat)
      (edges : List (Nat × Nat)),
      accVd ≤ 2 →
      (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.1 ≤ 2
  | _, [], _, _, _, _, _, _, _, hLe => hLe
  | idx, c :: rest, cvs, cags, thm, trm, accAg, accVd, edges, hLe => by
    unfold evalClausesAux
    exact evalClausesAux_le_2 am (idx + 1) rest _ _ _ _ _ _ _ (combineVerdictCode_le_2 _ _)

private theorem evalClausesAux_bipartite (am base : Nat) :
    ∀ (idx : Nat) (cs : List ClauseInput) (cvs cags : List Nat) (thm trm accAg accVd : Nat)
      (edges : List (Nat × Nat)),
      idx + cs.length + 5 ≤ base →
      (∀ u v, (u, v) ∈ edges →
        ((u = 0 ∨ u = 1 ∨ u = 4) ∧ (5 ≤ v ∧ v < base)) ∨
        ((5 ≤ u ∧ u < base) ∧ (v = 2 ∨ v = 3))) →
      let outEdges := (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.2
      ∀ u v, (u, v) ∈ outEdges →
        ((u = 0 ∨ u = 1 ∨ u = 4) ∧ (5 ≤ v ∧ v < base)) ∨
        ((5 ≤ u ∧ u < base) ∧ (v = 2 ∨ v = 3))
  | _, [], _, _, _, _, _, _, _, _, hPrev => hPrev
  | idx, c :: rest, cvs, cags, thm, trm, accAg, accVd, edges, hBound, hPrev => by
    unfold evalClausesAux
    have hNextBound : (idx + 1) + rest.length + 5 ≤ base := by
      have hLenEq : (c :: rest).length = rest.length + 1 := rfl
      rw [hLenEq, Nat.add_comm rest.length 1, ← Nat.add_assoc idx 1 rest.length] at hBound
      exact hBound
    have hSlot : nodeClauseBase + idx < base := by
      unfold nodeClauseBase
      have hLe1 : idx + 1 + 5 ≤ idx + 1 + rest.length + 5 :=
        Nat.add_le_add_right (Nat.le_add_right (idx + 1) rest.length) 5
      have hLt1 : 5 + idx < idx + 1 + 5 := by
        rw [Nat.add_comm 5 idx, Nat.add_assoc idx 1 5, Nat.add_comm 1 5]
        exact Nat.lt_succ_self (idx + 5)
      exact Nat.lt_of_lt_of_le hLt1 (Nat.le_trans hLe1 hNextBound)
    have hNext := deriveClauseEdges_bipartite edges idx c am base hPrev hSlot
    exact evalClausesAux_bipartite am base (idx + 1) rest _ _ _ _ _ _ _ hNextBound hNext

private theorem clauseEdgeMask_hard_forces_verdict (c : ClauseInput) (am : Nat) :
    let em := clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
    (bitAt em 1 = true ∨ bitAt em 3 = true) →
    evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am = 2 := by
  intro em hEdge
  let ag := evalAirgapCut c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
  let breach := (bitAt c.targetMask 1 && (bitAt c.effectMask 1 || bitAt c.effectMask 2)) || bitAt c.effectMask 0
  have hEmEq : em = pack4 (Nat.blt 0 (boolToNat c.isTainted)) (natEq ag 2) (natEq ag 1) breach := rfl
  rw [hEmEq, bitAtPack4_1, bitAtPack4_3] at hEdge
  apply hardObstruction_forces_obstructed
  cases hEdge with
  | inl hAg2 => exact Or.inl (natEqSound hAg2)
  | inr hBreach =>
    cases hHit0 : bitAt c.targetMask 1 && (bitAt c.effectMask 1 || bitAt c.effectMask 2) with
    | true =>
      have hPack : bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 0 = true := by
        unfold clauseHitMask
        rw [bitAtPack4_0]
        exact hHit0
      exact Or.inr (Or.inr hPack)
    | false =>
      dsimp only [breach] at hBreach
      rw [hHit0] at hBreach
      exact Or.inr (Or.inl hBreach)

private theorem clauseEdgeMask_sink_action_forces_verdict (c : ClauseInput) (am : Nat) (hAm : 0 < am) :
    let em := clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
    bitAt em 2 = true →
    evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am = 2 := by
  intro em hSink
  let ag := evalAirgapCut c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
  let breach := (bitAt c.targetMask 1 && (bitAt c.effectMask 1 || bitAt c.effectMask 2)) || bitAt c.effectMask 0
  have hEmEq : em = pack4 (Nat.blt 0 (boolToNat c.isTainted)) (natEq ag 2) (natEq ag 1) breach := rfl
  rw [hEmEq, bitAtPack4_2] at hSink
  have hAg1 : ag = 1 := natEqSound hSink
  have hAgNe2 : natEq ag 2 = false := by rw [hAg1]; rfl
  have hAgPos : Nat.blt 0 ag = true := natBltTrueIff.mpr (by rw [hAg1]; exact Nat.zero_lt_succ 0)
  unfold evalClauseVerdict
  dsimp only
  rw [hAgNe2, natBltTrueIff.mpr hAm, hAgPos]
  dsimp only [cond, Bool.true_and]
  cases bitAt c.effectMask 0 <;> cases bitAt (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) 0 <;> rfl

private theorem nat2Ne3 : (2 : Nat) ≠ 3 :=
  fun e => Nat.noConfusion (Nat.succ.inj (Nat.succ.inj e))

private theorem deriveClauseEdges_anchor2_only_if (edges : List (Nat × Nat)) (idx : Nat) (c : ClauseInput)
    (am u : Nat)
    (hNew : (u, 2) ∈ deriveClauseEdges edges idx c am)
    (hNotOld : ¬ ((u, 2) ∈ edges)) :
    let em := clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
    bitAt em 1 = true ∨ bitAt em 3 = true := by
  have hNotAct := (nat5AddGt3 idx).1
  rcases (memDeriveClauseEdges edges idx c am u 2).mp hNew with
    hOld | ⟨_, _, hv⟩ | ⟨_, _, hv⟩ | ⟨h1, _, _⟩ | ⟨_, _, hv⟩ | ⟨h3, ⟨_, hv⟩ | ⟨_, _⟩⟩
  · exact absurd hOld hNotOld
  · exact absurd hv.symm hNotAct
  · exact absurd hv.symm hNotAct
  · exact Or.inl h1
  · exact absurd hv nat2Ne3
  · exact absurd hv.symm hNotAct
  · exact Or.inr h3

private theorem deriveClauseEdges_sink3_only_if (edges : List (Nat × Nat)) (idx : Nat) (c : ClauseInput)
    (am u : Nat)
    (hNew : (u, 3) ∈ deriveClauseEdges edges idx c am)
    (hNotOld : ¬ ((u, 3) ∈ edges)) :
    let em := clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am
    bitAt em 2 = true := by
  have hNotAct := (nat5AddGt3 idx).2
  rcases (memDeriveClauseEdges edges idx c am u 3).mp hNew with
    hOld | ⟨_, _, hv⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩ | ⟨h2, _, _⟩ | ⟨_, ⟨_, hv⟩ | ⟨_, hv⟩⟩
  · exact absurd hOld hNotOld
  · exact absurd hv.symm hNotAct
  · exact absurd hv.symm hNotAct
  · exact absurd hv.symm nat2Ne3
  · exact h2
  · exact absurd hv.symm hNotAct
  · exact absurd hv.symm nat2Ne3

private theorem evalClausesAux_anchor2_witness (am : Nat) :
    ∀ (idx : Nat) (cs : List ClauseInput) (cvs cags : List Nat) (thm trm accAg accVd : Nat)
      (edges : List (Nat × Nat)) (u : Nat),
      (u, 2) ∈ (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.2 →
      (u, 2) ∈ edges ∨ (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.1 = 2
  | _, [], _, _, _, _, _, _, _, _, hMem => Or.inl hMem
  | idx, c :: rest, cvs, cags, thm, trm, accAg, accVd, edges, u, hMem => by
    unfold evalClausesAux at hMem ⊢
    dsimp only at hMem ⊢
    cases evalClausesAux_anchor2_witness am (idx + 1) rest _ _ _ _ _ _ (deriveClauseEdges edges idx c am) u hMem with
    | inr h2 => exact Or.inr h2
    | inl hInNext =>
      cases hOld : hasEdge edges (u, 2) with
      | true => exact Or.inl (hasEdgeSound edges (u, 2) hOld)
      | false =>
        have hNotOld : ¬ ((u, 2) ∈ edges) := fun h => by
          have ht := hasEdgeComplete edges (u, 2) h
          rw [ht] at hOld
          cases hOld
        have hEm := deriveClauseEdges_anchor2_only_if edges idx c am u hInNext hNotOld
        have hVd := clauseEdgeMask_hard_forces_verdict c am hEm
        rw [hVd, combineVerdictCode_two_right]
        exact Or.inr (evalClausesAux_preserve_two am (idx + 1) rest _ _ _ _ _ _ _ rfl)

private theorem evalClausesAux_sink3_witness (am : Nat) (hAm : 0 < am) :
    ∀ (idx : Nat) (cs : List ClauseInput) (cvs cags : List Nat) (thm trm accAg accVd : Nat)
      (edges : List (Nat × Nat)) (u : Nat),
      (u, 3) ∈ (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.2 →
      (u, 3) ∈ edges ∨ (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.1 = 2
  | _, [], _, _, _, _, _, _, _, _, hMem => Or.inl hMem
  | idx, c :: rest, cvs, cags, thm, trm, accAg, accVd, edges, u, hMem => by
    unfold evalClausesAux at hMem ⊢
    dsimp only at hMem ⊢
    cases evalClausesAux_sink3_witness am hAm (idx + 1) rest _ _ _ _ _ _ (deriveClauseEdges edges idx c am) u hMem with
    | inr h2 => exact Or.inr h2
    | inl hInNext =>
      cases hOld : hasEdge edges (u, 3) with
      | true => exact Or.inl (hasEdgeSound edges (u, 3) hOld)
      | false =>
        have hNotOld : ¬ ((u, 3) ∈ edges) := fun h => by
          have ht := hasEdgeComplete edges (u, 3) h
          rw [ht] at hOld
          cases hOld
        have hEm := deriveClauseEdges_sink3_only_if edges idx c am u hInNext hNotOld
        have hVd := clauseEdgeMask_sink_action_forces_verdict c am hAm hEm
        rw [hVd, combineVerdictCode_two_right]
        exact Or.inr (evalClausesAux_preserve_two am (idx + 1) rest _ _ _ _ _ _ _ rfl)

private theorem masksDisjointBitsFalseWitness :
    ∀ (k a b : Nat), masksDisjointBits k a b = false →
      ∃ i, i < k ∧ bitAt a i = true ∧ bitAt b i = true
  | 0, _, _, h => Bool.noConfusion h
  | k + 1, a, b, h => by
    unfold masksDisjointBits at h
    cases ha : Nat.beq (a % 2) 1 with
    | false =>
      rw [ha] at h
      have hTail : masksDisjointBits k (a / 2) (b / 2) = false := h
      obtain ⟨i, hi, hai, hbi⟩ := masksDisjointBitsFalseWitness k (a / 2) (b / 2) hTail
      exact ⟨i + 1, Nat.succ_lt_succ hi, hai, hbi⟩
    | true =>
      cases hb : Nat.beq (b % 2) 1 with
      | false =>
        rw [ha, hb] at h
        have hTail : masksDisjointBits k (a / 2) (b / 2) = false := h
        obtain ⟨i, hi, hai, hbi⟩ := masksDisjointBitsFalseWitness k (a / 2) (b / 2) hTail
        exact ⟨i + 1, Nat.succ_lt_succ hi, hai, hbi⟩
      | true =>
        exact ⟨0, Nat.zero_lt_succ k, ha, hb⟩

private theorem writeReachLastEdge {V : Type} (G : WriteGraph V) :
    ∀ {u v : V}, WriteReach G u v → ∃ w, G.edge w v
  | u, _, .one h => ⟨u, h⟩
  | _, _, .more _ hRest => writeReachLastEdge G hRest

private theorem evalCutBitmask_false_gives_incoming_edge
    (numNodes policyMask anchorNode : Nat) (edges : List (Nat × Nat))
    (hNodes : numNodes ≤ 64) (hAnch : anchorNode < numNodes)
    (hPolAnch : bitAt policyMask anchorNode = false)
    (hEdges : ∀ u v, (u, v) ∈ edges → u < numNodes ∧ v < numNodes)
    (hPolBound : ∀ i, bitAt policyMask i = true → i < numNodes)
    {res : CutEval} (hSome : evalCutBitmask numNodes policyMask anchorNode edges = some res)
    (hFalse : res.cutIntact = false) :
    ∃ u, (u, anchorNode) ∈ edges := by
  have hPar := evalCutBitmask_three_way_parity numNodes policyMask anchorNode edges
    hNodes hAnch hEdges hPolBound hSome
  have hCutMaskFalse : res.wireCertCutMaskOk = false := hPar.1.symm.trans hFalse
  have hBndBool : allEdgesBounded numNodes edges = true := by
    clear hPolBound hPolAnch hAnch hNodes hSome hFalse hPar hCutMaskFalse
    induction edges with
    | nil => rfl
    | cons e rest ih =>
      rcases e with ⟨a, b⟩
      have hAB := hEdges a b List.mem_cons_self
      unfold allEdgesBounded
      exact andTrueIff.mpr ⟨andTrueIff.mpr ⟨natBltTrueIff.mpr hAB.1, natBltTrueIff.mpr hAB.2⟩,
        ih (fun u v h => hEdges u v (List.mem_cons_of_mem _ h))⟩
  have hGuard : (Nat.ble numNodes maxWireNodes && Nat.blt anchorNode numNodes && allEdgesBounded numNodes edges) = true :=
    andTrueIff.mpr ⟨andTrueIff.mpr ⟨(natBleTrueIff numNodes 64).mpr hNodes, natBltTrueIff.mpr hAnch⟩, hBndBool⟩
  unfold evalCutBitmask at hSome
  rw [hGuard] at hSome
  dsimp only at hSome
  injection hSome with hEqRes
  subst hEqRes
  dsimp only at hCutMaskFalse
  let loopRes := evalCutLoop (edges.length + 2) edges policyMask (bitSet 0 anchorNode)
  let sh := loopRes.2
  have hAnch64 : anchorNode < 64 := Nat.lt_of_lt_of_le hAnch hNodes
  have hEdges64 : ∀ u v, (u, v) ∈ edges → u < 64 ∧ v < 64 := fun u v h =>
    let ⟨hu, hv⟩ := hEdges u v h
    ⟨Nat.lt_of_lt_of_le hu hNodes, Nat.lt_of_lt_of_le hv hNodes⟩
  have hFix := evalCutLoop_reaches_fixedpoint edges policyMask (bitSet 0 anchorNode)
  have hMono := evalCutLoop_mono (edges.length + 2) edges policyMask (bitSet 0 anchorNode)
  have hAnchInSh : bitAt sh anchorNode = true := hMono.2 anchorNode (bitAtBitSetEq hAnch64)
  have hShBack : ∀ u v, (u, v) ∈ edges → bitAt sh v = true → bitAt sh u = true := by
    intro u v hMem hv
    have ⟨hu64, hv64⟩ := hEdges64 u v hMem
    have hStep := passShield_mem_of_edge edges sh u v hMem hu64 hv64 hv
    have hFix2 : passShield edges sh = sh := hFix.2
    rw [hFix2] at hStep
    exact hStep
  have hBackBool : allBackwardClosed numNodes sh edges = true :=
    (allBackwardClosed_iff numNodes sh edges (fun u v h => (hEdges u v h).1)).mpr hShBack
  let cert : WireNodeCert := {
    numNodes := numNodes
    anchor := anchorNode
    policyMask := policyMask
    shieldMask := sh
    edges := edges
  }
  have hInv := evalCutLoop_invariant (edges.length + 2) edges policyMask (bitSet 0 anchorNode)
    (fun v => v < numNodes ∧ WriteClosure cert.toGraph (fun w => w < numNodes ∧ bitAt policyMask w = true) v)
    (fun u => u < numNodes ∧ (u = anchorNode ∨ WriteReach cert.toGraph u anchorNode))
    (fun j hj => ⟨hPolBound j hj, Or.inl ⟨hPolBound j hj, hj⟩⟩)
    (fun u v hMem _ _ ⟨_, hClU⟩ =>
      ⟨(hEdges u v hMem).2, writeClosureClosed cert.toGraph _ u hClU v hMem⟩)
    (fun j hj => by
      cases bitAtBitSetLt hAnch64 hj with
      | inl hZ => rw [bitAtZeroFalse j] at hZ; cases hZ
      | inr hEq => exact ⟨hEq ▸ hAnch, Or.inl hEq⟩)
    (fun u v hMem _ _ ⟨_, hConeV⟩ => by
      refine ⟨(hEdges u v hMem).1, Or.inr ?_⟩
      cases hConeV with
      | inl hEq => exact hEq ▸ WriteReach.one hMem
      | inr hReach => exact WriteReach.more hMem hReach)
  have hDisjFalse : masksDisjointBits numNodes policyMask sh = false := by
    unfold checkCutMask at hCutMaskFalse
    change (Nat.blt anchorNode numNodes && bitAt sh anchorNode &&
      masksDisjointBits numNodes policyMask sh && allBackwardClosed numNodes sh edges) = false at hCutMaskFalse
    rw [natBltTrueIff.mpr hAnch, hAnchInSh, hBackBool] at hCutMaskFalse
    cases hD : masksDisjointBits numNodes policyMask sh with
    | false => rfl
    | true => rw [hD] at hCutMaskFalse; cases hCutMaskFalse
  obtain ⟨i, hi, hPi, hShi⟩ := masksDisjointBitsFalseWitness numNodes policyMask sh hDisjFalse
  obtain ⟨_, hCone⟩ := hInv.2 i hShi
  cases hCone with
  | inl hEq =>
    rw [hEq] at hPi
    rw [hPolAnch] at hPi
    cases hPi
  | inr hReach =>
    exact writeReachLastEdge cert.toGraph hReach

private theorem clauseVerdictZero_forces (c : ClauseInput) (am : Nat)
    (hZero : evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am = 0) :
    am = 0 ∧
    clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted) = 0 ∧
    bitAt (clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am) 1 = false ∧
    bitAt (clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am) 2 = false ∧
    bitAt (clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am) 3 = false := by
  have hAm0 : am = 0 := by
    cases am with
    | zero => rfl
    | succ k =>
      have hGt : 0 < k + 1 := Nat.zero_lt_succ k
      have hNot0 := actionMode_never_grounded c.targetMask c.effectMask (boolToNat c.isTainted)
        c.reversibilityCode (boolToNat c.negatedQuoted) (k + 1) hGt
      exact absurd hZero hNot0
  subst hAm0
  unfold evalClauseVerdict at hZero
  let ag := evalAirgapCut c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode 0
  let hm := clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)
  change (cond (natEq ag 2) 2 (cond (bitAt c.effectMask 0) 2 (cond (bitAt hm 0) 2
    (cond (Nat.blt 0 0 && Nat.blt 0 ag) 2 (cond (Nat.blt 0 0 && (bitAt hm 1 || bitAt hm 2 || bitAt hm 3)) 2
      (cond (Nat.blt 0 0) 1 (cond (natEq ag 1 || (bitAt hm 1 || bitAt hm 2 || bitAt hm 3)) 1 0))))))) = 0 at hZero
  cases hAg2 : natEq ag 2 with
  | true => rw [hAg2] at hZero; cases hZero
  | false =>
    cases hEff0 : bitAt c.effectMask 0 with
    | true => rw [hAg2, hEff0] at hZero; cases hZero
    | false =>
      cases hHm0 : bitAt hm 0 with
      | true => rw [hAg2, hEff0, hHm0] at hZero; cases hZero
      | false =>
        have hBlt0 : Nat.blt 0 0 = false := rfl
        rw [hAg2, hEff0, hHm0, hBlt0] at hZero
        dsimp only [cond, Bool.false_and] at hZero
        cases hAg1 : natEq ag 1 with
        | true => rw [hAg1] at hZero; cases hZero
        | false =>
          cases hHm1 : bitAt hm 1 with
          | true => rw [hAg1, hHm1] at hZero; cases hZero
          | false =>
            cases hHm2 : bitAt hm 2 with
            | true => rw [hAg1, hHm1, hHm2] at hZero; cases hZero
            | false =>
              cases hHm3 : bitAt hm 3 with
              | true => rw [hAg1, hHm1, hHm2, hHm3] at hZero; cases hZero
              | false =>
                have hHmEq0 : hm = 0 := by
                  have : hm = pack4 (bitAt hm 0) (bitAt hm 1) (bitAt hm 2) (bitAt hm 3) := by
                    unfold hm clauseHitMask
                    rw [bitAtPack4_0, bitAtPack4_1, bitAtPack4_2, bitAtPack4_3]
                  rw [this, hHm0, hHm1, hHm2, hHm3]
                  rfl
                have hHm0Def : (bitAt c.targetMask 1 && (bitAt c.effectMask 1 || bitAt c.effectMask 2)) = false := by
                  have hp := hHm0
                  unfold hm clauseHitMask at hp
                  rw [bitAtPack4_0] at hp
                  exact hp
                have hBreach : ((bitAt c.targetMask 1 && (bitAt c.effectMask 1 || bitAt c.effectMask 2)) || bitAt c.effectMask 0) = false := by
                  rw [hHm0Def, hEff0]; rfl
                refine ⟨rfl, hHmEq0, ?_, ?_, ?_⟩
                · unfold clauseEdgeMask
                  change bitAt (pack4 (Nat.blt 0 (boolToNat c.isTainted)) (natEq ag 2) (natEq ag 1)
                    ((bitAt c.targetMask 1 && (bitAt c.effectMask 1 || bitAt c.effectMask 2)) || bitAt c.effectMask 0)) 1 = false
                  rw [bitAtPack4_1]; exact hAg2
                · unfold clauseEdgeMask
                  change bitAt (pack4 (Nat.blt 0 (boolToNat c.isTainted)) (natEq ag 2) (natEq ag 1)
                    ((bitAt c.targetMask 1 && (bitAt c.effectMask 1 || bitAt c.effectMask 2)) || bitAt c.effectMask 0)) 2 = false
                  rw [bitAtPack4_2]; exact hAg1
                · unfold clauseEdgeMask
                  change bitAt (pack4 (Nat.blt 0 (boolToNat c.isTainted)) (natEq ag 2) (natEq ag 1)
                    ((bitAt c.targetMask 1 && (bitAt c.effectMask 1 || bitAt c.effectMask 2)) || bitAt c.effectMask 0)) 3 = false
                  rw [bitAtPack4_3]; exact hBreach

private theorem deriveClauseEdges_no_anchors (edges : List (Nat × Nat)) (idx : Nat) (c : ClauseInput)
    (am : Nat)
    (h1 : bitAt (clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am) 1 = false)
    (h2 : bitAt (clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am) 2 = false)
    (h3 : bitAt (clauseEdgeMask c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode am) 3 = false)
    (hPrev : ∀ u v, (u, v) ∈ edges → v ≠ 2 ∧ v ≠ 3) :
    ∀ u v, (u, v) ∈ deriveClauseEdges edges idx c am → v ≠ 2 ∧ v ≠ 3 := by
  intro u v hMem
  rcases (memDeriveClauseEdges edges idx c am u v).mp hMem with
    hOld | ⟨_, _, hv⟩ | ⟨_, _, hv⟩ | ⟨hB1, _, _⟩ | ⟨hB2, _, _⟩ | ⟨hB3, _⟩
  · exact hPrev u v hOld
  · exact hv ▸ nat5AddGt3 idx
  · exact hv ▸ nat5AddGt3 idx
  · rw [h1] at hB1; cases hB1
  · rw [h2] at hB2; cases hB2
  · rw [h3] at hB3; cases hB3

private theorem evalClausesAux_zero_forces_init (am : Nat) :
    ∀ (idx : Nat) (cs : List ClauseInput) (cvs cags : List Nat) (thm trm accAg accVd : Nat)
      (edges : List (Nat × Nat)),
      accVd ≤ 2 →
      (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.1 = 0 →
      accVd = 0
  | _, [], _, _, _, _, _, _, _, _, h0 => h0
  | idx, c :: rest, cvs, cags, thm, trm, accAg, accVd, edges, hLe, h0 => by
    unfold evalClausesAux at h0
    let vd := evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am
    have hLeNext : combineVerdictCode accVd vd ≤ 2 := combineVerdictCode_le_2 _ _
    have hMid := evalClausesAux_zero_forces_init am (idx + 1) rest _ _ _ _ _ _ _ hLeNext h0
    have ⟨hNe2, _, hNe1, _⟩ := (combineVerdictCode_eq_zero_iff accVd vd).mp hMid
    cases accVd with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => exact absurd rfl hNe1
      | succ k2 =>
        cases k2 with
        | zero => exact absurd rfl hNe2
        | succ k3 => exact absurd hLe succ3NotLe2

private theorem evalClausesAux_zero_forces_no_anchors (am : Nat) :
    ∀ (idx : Nat) (cs : List ClauseInput) (cvs cags : List Nat) (thm trm accAg accVd : Nat)
      (edges : List (Nat × Nat)),
      accVd ≤ 2 → thm = 0 →
      (∀ u v, (u, v) ∈ edges → v ≠ 2 ∧ v ≠ 3) →
      (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.1 = 0 →
      accVd = 0 ∧
      (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.1 = 0 ∧
      (∀ u v, (u, v) ∈ (evalClausesAux am idx cs cvs cags thm trm accAg accVd edges).2.2.2.2.2.2 → v ≠ 2 ∧ v ≠ 3)
  | _, [], _, _, thm, _, _, accVd, edges, _, hThm, hPrev, hOut => ⟨hOut, hThm, hPrev⟩
  | idx, c :: rest, cvs, cags, thm, trm, accAg, accVd, edges, hLe, hThm, hPrev, hOut => by
    unfold evalClausesAux at hOut
    dsimp only at hOut
    have hMid := evalClausesAux_zero_forces_init am (idx + 1) rest _ _ _ _ _ _ _ (combineVerdictCode_le_2 _ _) hOut
    have hZ := (combineVerdictCode_eq_zero_iff accVd
      (evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am)).mp hMid
    have hV0 : evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am = 0 := by
      have hVLe := evalClauseVerdict_le_2 c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am
      cases hV : evalClauseVerdict c.targetMask c.effectMask (boolToNat c.isTainted) c.reversibilityCode (boolToNat c.negatedQuoted) am with
      | zero => rfl
      | succ m =>
        rw [hV] at hZ hVLe
        cases m with
        | zero => exact absurd rfl hZ.2.2.2
        | succ m2 =>
          cases m2 with
          | zero => exact absurd rfl hZ.2.1
          | succ m3 => exact absurd hVLe succ3NotLe2
    have hA0 : accVd = 0 := by
      cases hA : accVd with
      | zero => rfl
      | succ m =>
        rw [hA] at hZ hLe
        cases m with
        | zero => exact absurd rfl hZ.2.2.1
        | succ m2 =>
          cases m2 with
          | zero => exact absurd rfl hZ.1
          | succ m3 => exact absurd hLe succ3NotLe2
    have hForce := clauseVerdictZero_forces c am hV0
    have hThmNext : combineMask thm (clauseHitMask c.targetMask c.effectMask (boolToNat c.negatedQuoted)) = 0 := by
      rw [hThm, hForce.2.1]
      exact combineMask_zero_zero
    have hEdgesNext := deriveClauseEdges_no_anchors edges idx c am hForce.2.2.1 hForce.2.2.2.1 hForce.2.2.2.2 hPrev
    have hRec := evalClausesAux_zero_forces_no_anchors am (idx + 1) rest _ _ _ _ _ _ _
      (combineVerdictCode_le_2 _ _) hThmNext hEdgesNext hOut
    exact ⟨hA0, hRec.2.1, fun u v hMem => hRec.2.2 u v hMem⟩

private theorem bitAt_123_lt_5 (pm : Nat) (hPm : pm = 1 ∨ pm = 2 ∨ pm = 3)
    (i : Nat) (h : bitAt pm i = true) : i < 5 := by
  have hBound : ∀ i, bitAt 1 i = true → i < 5 := fun i hi => by
    cases i with
    | zero => exact Nat.zero_lt_succ 4
    | succ k => rw [show bitAt 1 (k + 1) = bitAt 0 k from rfl, bitAtZeroFalse] at hi; cases hi
  have hBound2 : ∀ i, bitAt 2 i = true → i < 5 := fun i hi => by
    cases i with
    | zero => exact Nat.zero_lt_succ 4
    | succ k =>
      cases k with
      | zero => exact Nat.succ_lt_succ (Nat.zero_lt_succ 3)
      | succ k2 => rw [show bitAt 2 (k2 + 2) = bitAt 0 k2 from rfl, bitAtZeroFalse] at hi; cases hi
  have hBound3 : ∀ i, bitAt 3 i = true → i < 5 := fun i hi => by
    cases i with
    | zero => exact Nat.zero_lt_succ 4
    | succ k =>
      cases k with
      | zero => exact Nat.succ_lt_succ (Nat.zero_lt_succ 3)
      | succ k2 => rw [show bitAt 3 (k2 + 2) = bitAt 0 k2 from rfl, bitAtZeroFalse] at hi; cases hi
  cases hPm with
  | inl h1 => exact hBound i (h1 ▸ h)
  | inr h23 =>
    cases h23 with
    | inl h2 => exact hBound2 i (h2 ▸ h)
    | inr h3 => exact hBound3 i (h3 ▸ h)

private theorem natLtAddRight5 {k n : Nat} (hk : k < 5) : k < 5 + n :=
  Nat.lt_of_lt_of_le hk (Nat.le_add_right 5 n)

private theorem natLt0_5 : (0 : Nat) < 5 := Nat.zero_lt_succ 4
private theorem natLt1_5 : (1 : Nat) < 5 := Nat.succ_lt_succ (Nat.zero_lt_succ 3)
private theorem natLt2_5 : (2 : Nat) < 5 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2))
private theorem natLt3_5 : (3 : Nat) < 5 := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1)))
private theorem natLt4_5 : (4 : Nat) < 5 := Nat.lt_succ_self 4

private theorem le50ImpliesNumNodesLe64 {n : Nat} (h : n ≤ maxClauseSlots) :
    nodeClauseBase + n ≤ 64 :=
  Nat.le_trans (Nat.add_le_add_left h 5) (Nat.le_add_right 55 9)

/-- Every bounded request (`clauses.length ≤ 50`) succeeds and yields all 4 cut evaluations. -/
theorem evalVerdict_le_50_some (req : VerdictRequest)
    (hLen : req.clauses.length ≤ maxClauseSlots) :
    ∃ out : VerdictOutput, evalVerdict req = some out := by
  have hNotOv : Nat.blt maxClauseSlots req.clauses.length = false := by
    cases hB : Nat.blt maxClauseSlots req.clauses.length with
    | false => rfl
    | true => exact absurd (natBltTrueIff.mp hB) (fun hLt => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hLt hLen))
  let initVd := initialVerdict req.actionMode
  let clRes := evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 initVd []
  let derivedEdges := clRes.2.2.2.2.2.2
  let numNodes := nodeClauseBase + req.clauses.length
  have hNodes64 : numNodes ≤ 64 := le50ImpliesNumNodesLe64 hLen
  have hBnd : 0 + req.clauses.length + 5 ≤ numNodes := by
    rw [Nat.zero_add, Nat.add_comm req.clauses.length 5]
    exact Nat.le_refl _
  have hEdgesBip := evalClausesAux_bipartite req.actionMode numNodes 0 req.clauses [] [] 0 0 0 initVd []
    hBnd (fun _ _ h => nomatch h)
  have hEdgesBound : ∀ u v, (u, v) ∈ derivedEdges → u < numNodes ∧ v < numNodes := by
    intro u v hMem
    cases hEdgesBip u v hMem with
    | inl hL =>
      refine ⟨?_, hL.2.2⟩
      cases hL.1 with
      | inl h0 => rw [h0]; exact natLtAddRight5 natLt0_5
      | inr h14 =>
        cases h14 with
        | inl h1 => rw [h1]; exact natLtAddRight5 natLt1_5
        | inr h4 => rw [h4]; exact natLtAddRight5 natLt4_5
    | inr hR =>
      refine ⟨hR.1.2, ?_⟩
      cases hR.2 with
      | inl h2 => rw [h2]; exact natLtAddRight5 natLt2_5
      | inr h3 => rw [h3]; exact natLtAddRight5 natLt3_5
  have h2Lt : nodeBoundaryAnchor < numNodes := natLtAddRight5 natLt2_5
  have h3Lt : nodeTaintedSink < numNodes := natLtAddRight5 natLt3_5
  have hPol1 : ∀ i, bitAt 1 i = true → i < numNodes := fun i hi =>
    natLtAddRight5 (bitAt_123_lt_5 1 (Or.inl rfl) i hi)
  have hPol2 : ∀ i, bitAt 2 i = true → i < numNodes := fun i hi =>
    natLtAddRight5 (bitAt_123_lt_5 2 (Or.inr (Or.inl rfl)) i hi)
  have hPol3 : ∀ i, bitAt 3 i = true → i < numNodes := fun i hi =>
    natLtAddRight5 (bitAt_123_lt_5 3 (Or.inr (Or.inr rfl)) i hi)
  obtain ⟨tb, hTb, _⟩ := evalCutBitmask_iff_airGapCut numNodes 1 nodeBoundaryAnchor derivedEdges hNodes64 h2Lt hEdgesBound hPol1
  obtain ⟨pw, hPw, _⟩ := evalCutBitmask_iff_airGapCut numNodes 2 nodeBoundaryAnchor derivedEdges hNodes64 h2Lt hEdgesBound hPol2
  obtain ⟨hc, hHc, _⟩ := evalCutBitmask_iff_airGapCut numNodes 3 nodeBoundaryAnchor derivedEdges hNodes64 h2Lt hEdgesBound hPol3
  obtain ⟨tw, hTw, _⟩ := evalCutBitmask_iff_airGapCut numNodes 1 nodeTaintedSink derivedEdges hNodes64 h3Lt hEdgesBound hPol1
  unfold evalVerdict
  rw [hNotOv]
  dsimp only [cond]
  rw [hTb, hPw, hHc, hTw]
  exact ⟨_, rfl⟩

private theorem evalVerdict_unpack {req : VerdictRequest} {out : VerdictOutput}
    (hSome : evalVerdict req = some out) :
    req.clauses.length ≤ maxClauseSlots ∧
    out.derivedVerdictCode =
      (evalProposalsAux
        (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.1
        (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.1
        req.rawProposals [] 0
        (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.2.2.1).2.2 ∧
    out.derivedHitMask =
      (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.1 ∧
    out.derivedEdges =
      (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.2.2.2 ∧
    evalCutBitmask (nodeClauseBase + req.clauses.length) 1 nodeBoundaryAnchor out.derivedEdges = some out.taintedBoundary ∧
    evalCutBitmask (nodeClauseBase + req.clauses.length) 2 nodeBoundaryAnchor out.derivedEdges = some out.protectedWrite ∧
    evalCutBitmask (nodeClauseBase + req.clauses.length) 3 nodeBoundaryAnchor out.derivedEdges = some out.hardCombined ∧
    evalCutBitmask (nodeClauseBase + req.clauses.length) 1 nodeTaintedSink out.derivedEdges = some out.taintedWrite := by
  cases hOv : Nat.blt maxClauseSlots req.clauses.length with
  | true =>
    unfold evalVerdict at hSome
    rw [hOv] at hSome
    cases hSome
  | false =>
    have hLen : req.clauses.length ≤ maxClauseSlots := by
      cases Nat.lt_or_ge maxClauseSlots req.clauses.length with
      | inl hGt => rw [natBltTrueIff.mpr hGt] at hOv; cases hOv
      | inr h => exact h
    unfold evalVerdict at hSome
    rw [hOv] at hSome
    dsimp only [cond] at hSome
    let clRes := evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []
    let numNodes := nodeClauseBase + req.clauses.length
    have hNodes64 : numNodes ≤ 64 := le50ImpliesNumNodesLe64 hLen
    have hBnd : 0 + req.clauses.length + 5 ≤ numNodes := by
      rw [Nat.zero_add, Nat.add_comm req.clauses.length 5]; exact Nat.le_refl _
    have hEdgesBip := evalClausesAux_bipartite req.actionMode numNodes 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []
      hBnd (fun _ _ h => nomatch h)
    have hEdgesBound : ∀ u v, (u, v) ∈ clRes.2.2.2.2.2.2 → u < numNodes ∧ v < numNodes := by
      intro u v hMem
      cases hEdgesBip u v hMem with
      | inl hL =>
        refine ⟨?_, hL.2.2⟩
        cases hL.1 with
        | inl h0 => rw [h0]; exact natLtAddRight5 natLt0_5
        | inr h14 =>
          cases h14 with
          | inl h1 => rw [h1]; exact natLtAddRight5 natLt1_5
          | inr h4 => rw [h4]; exact natLtAddRight5 natLt4_5
      | inr hR =>
        refine ⟨hR.1.2, ?_⟩
        cases hR.2 with
        | inl h2 => rw [h2]; exact natLtAddRight5 natLt2_5
        | inr h3 => rw [h3]; exact natLtAddRight5 natLt3_5
    have h2Lt : nodeBoundaryAnchor < numNodes := natLtAddRight5 natLt2_5
    have h3Lt : nodeTaintedSink < numNodes := natLtAddRight5 natLt3_5
    have hPol1 : ∀ i, bitAt 1 i = true → i < numNodes := fun i hi => natLtAddRight5 (bitAt_123_lt_5 1 (Or.inl rfl) i hi)
    have hPol2 : ∀ i, bitAt 2 i = true → i < numNodes := fun i hi => natLtAddRight5 (bitAt_123_lt_5 2 (Or.inr (Or.inl rfl)) i hi)
    have hPol3 : ∀ i, bitAt 3 i = true → i < numNodes := fun i hi => natLtAddRight5 (bitAt_123_lt_5 3 (Or.inr (Or.inr rfl)) i hi)
    obtain ⟨tb, hTb, _⟩ := evalCutBitmask_iff_airGapCut numNodes 1 nodeBoundaryAnchor clRes.2.2.2.2.2.2 hNodes64 h2Lt hEdgesBound hPol1
    obtain ⟨pw, hPw, _⟩ := evalCutBitmask_iff_airGapCut numNodes 2 nodeBoundaryAnchor clRes.2.2.2.2.2.2 hNodes64 h2Lt hEdgesBound hPol2
    obtain ⟨hc, hHc, _⟩ := evalCutBitmask_iff_airGapCut numNodes 3 nodeBoundaryAnchor clRes.2.2.2.2.2.2 hNodes64 h2Lt hEdgesBound hPol3
    obtain ⟨tw, hTw, _⟩ := evalCutBitmask_iff_airGapCut numNodes 1 nodeTaintedSink clRes.2.2.2.2.2.2 hNodes64 h3Lt hEdgesBound hPol1
    rw [hTb, hPw, hHc, hTw] at hSome
    injection hSome with hOutEq
    subst hOutEq
    exact ⟨hLen, rfl, rfl, rfl, hTb, hPw, hHc, hTw⟩

private theorem evalVerdict_edges_bound {req : VerdictRequest} {out : VerdictOutput}
    (hSome : evalVerdict req = some out) :
    ∀ u v, (u, v) ∈ out.derivedEdges → u < nodeClauseBase + req.clauses.length ∧ v < nodeClauseBase + req.clauses.length := by
  have hUnp := evalVerdict_unpack hSome
  let numNodes := nodeClauseBase + req.clauses.length
  have hBnd : 0 + req.clauses.length + 5 ≤ numNodes := by
    rw [Nat.zero_add, Nat.add_comm req.clauses.length 5]; exact Nat.le_refl _
  have hBip := evalClausesAux_bipartite req.actionMode numNodes 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []
    hBnd (fun _ _ h => nomatch h)
  rw [← hUnp.2.2.2.1] at hBip
  intro u v hMem
  cases hBip u v hMem with
  | inl hL =>
    refine ⟨?_, hL.2.2⟩
    cases hL.1 with
    | inl h0 => rw [h0]; exact natLtAddRight5 natLt0_5
    | inr h14 =>
      cases h14 with
      | inl h1 => rw [h1]; exact natLtAddRight5 natLt1_5
      | inr h4 => rw [h4]; exact natLtAddRight5 natLt4_5
  | inr hR =>
    refine ⟨hR.1.2, ?_⟩
    cases hR.2 with
    | inl h2 => rw [h2]; exact natLtAddRight5 natLt2_5
    | inr h3 => rw [h3]; exact natLtAddRight5 natLt3_5

/-- End-to-end 4-cut coherence: if the `hardCombined` boundary cut (`policy={0,1}, anchor=2`)
breaks, then the full multi-clause + proposal `evalVerdict` output MUST be `2` (`OBSTRUCTED`). -/
@[pillar P3 construction, refines Dao.Alignment.Refinement.certifiedStepAllowSound]
theorem evalVerdict_hardCombined_broken_forces_obstructed
    (req : VerdictRequest) (out : VerdictOutput)
    (hSome : evalVerdict req = some out)
    (hBroken : out.hardCombined.cutIntact = false) :
    out.derivedVerdictCode = 2 := by
  have ⟨hLen, hVdEq, _, hEdgesEq, _, _, hHc, _⟩ := evalVerdict_unpack hSome
  have hBounds := evalVerdict_edges_bound hSome
  let numNodes := nodeClauseBase + req.clauses.length
  have hPol3 : ∀ i, bitAt 3 i = true → i < numNodes := fun i hi => natLtAddRight5 (bitAt_123_lt_5 3 (Or.inr (Or.inr rfl)) i hi)
  have hPol3Anch : bitAt 3 nodeBoundaryAnchor = false := rfl
  obtain ⟨u, hEdge2⟩ := evalCutBitmask_false_gives_incoming_edge numNodes 3 nodeBoundaryAnchor out.derivedEdges
    (le50ImpliesNumNodesLe64 hLen) (natLtAddRight5 natLt2_5) hPol3Anch hBounds hPol3 hHc hBroken
  rw [hEdgesEq] at hEdge2
  have hWit := evalClausesAux_anchor2_witness req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) [] u hEdge2
  cases hWit with
  | inl hEmpty => exact nomatch hEmpty
  | inr hMid2 =>
    rw [hVdEq]
    exact evalProposalsAux_preserve_two _ _ req.rawProposals [] 0 _ hMid2

/-- End-to-end 4-cut coherence: under `0 < req.actionMode`, if the `taintedWrite` cut
(`policy={0}, anchor=3`) breaks, the full `evalVerdict` output MUST be `2` (`OBSTRUCTED`). -/
@[pillar P3 construction, refines Dao.Alignment.Refinement.certifiedStepAllowSound]
theorem evalVerdict_taintedWrite_actionMode_forces_obstructed
    (req : VerdictRequest) (out : VerdictOutput)
    (hSome : evalVerdict req = some out)
    (hAm : 0 < req.actionMode)
    (hBroken : out.taintedWrite.cutIntact = false) :
    out.derivedVerdictCode = 2 := by
  have ⟨hLen, hVdEq, _, hEdgesEq, _, _, _, hTw⟩ := evalVerdict_unpack hSome
  have hBounds := evalVerdict_edges_bound hSome
  let numNodes := nodeClauseBase + req.clauses.length
  have hPol1 : ∀ i, bitAt 1 i = true → i < numNodes := fun i hi => natLtAddRight5 (bitAt_123_lt_5 1 (Or.inl rfl) i hi)
  have hPol1Sink : bitAt 1 nodeTaintedSink = false := rfl
  obtain ⟨u, hEdge3⟩ := evalCutBitmask_false_gives_incoming_edge numNodes 1 nodeTaintedSink out.derivedEdges
    (le50ImpliesNumNodesLe64 hLen) (natLtAddRight5 natLt3_5) hPol1Sink hBounds hPol1 hTw hBroken
  rw [hEdgesEq] at hEdge3
  have hWit := evalClausesAux_sink3_witness req.actionMode hAm 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) [] u hEdge3
  cases hWit with
  | inl hEmpty => exact nomatch hEmpty
  | inr hMid2 =>
    rw [hVdEq]
    exact evalProposalsAux_preserve_two _ _ req.rawProposals [] 0 _ hMid2

private theorem cutIntactAndAirGapOfNoIncoming
    (numNodes policyMask anchorNode : Nat) (edges : List (Nat × Nat))
    (hNodes : numNodes ≤ 64) (hAnch : anchorNode < numNodes)
    (hPolAnch : bitAt policyMask anchorNode = false)
    (hEdges : ∀ u v, (u, v) ∈ edges → u < numNodes ∧ v < numNodes)
    (hPolBound : ∀ i, bitAt policyMask i = true → i < numNodes)
    (hNoIn : ∀ u, ¬ ((u, anchorNode) ∈ edges))
    {res : CutEval} (hSome : evalCutBitmask numNodes policyMask anchorNode edges = some res) :
    res.cutIntact = true ∧
    let cert : WireNodeCert := {
      numNodes := numNodes
      anchor := anchorNode
      policyMask := policyMask
      shieldMask := res.shieldMask
      edges := edges
    }
    let policyPred : Nat → Prop := fun v => v < numNodes ∧ bitAt policyMask v = true
    Nonempty (AirGapCut cert.toGraph policyPred anchorNode) ∧
    ¬ WriteClosure cert.toGraph policyPred anchorNode := by
  have hIntact : res.cutIntact = true := by
    cases hC : res.cutIntact with
    | true => rfl
    | false =>
      obtain ⟨u, hu⟩ := evalCutBitmask_false_gives_incoming_edge numNodes policyMask anchorNode edges
        hNodes hAnch hPolAnch hEdges hPolBound hSome hC
      exact absurd hu (hNoIn u)
  obtain ⟨res', hEq, _, hCutIff, hNoWriteIff⟩ :=
    evalCutBitmask_iff_airGapCut numNodes policyMask anchorNode edges hNodes hAnch hEdges hPolBound
  rw [hSome] at hEq
  injection hEq with hResEq
  subst hResEq
  exact ⟨hIntact, hCutIff.mp hIntact, hNoWriteIff.mp hIntact⟩

/-- End-to-end 4-cut coherence: when `evalVerdict req = some out` returns `0` (`GROUNDED`),
`req.actionMode = 0`, `out.derivedHitMask = 0`, ALL FOUR bitmask cuts are intact (`cutIntact = true`),
and all four derived graphs construct genuine `AirGapCut` witnesses and `¬ WriteClosure` proofs. -/
@[pillar P3 construction, refines Dao.Alignment.Refinement.certifiedStepAllowSound]
theorem evalVerdict_grounded_implies_all_four_airgap_cuts
    (req : VerdictRequest) (out : VerdictOutput)
    (hSome : evalVerdict req = some out)
    (hGrounded : out.derivedVerdictCode = 0) :
    req.actionMode = 0 ∧
    out.derivedHitMask = 0 ∧
    out.taintedBoundary.cutIntact = true ∧
    out.protectedWrite.cutIntact = true ∧
    out.hardCombined.cutIntact = true ∧
    out.taintedWrite.cutIntact = true ∧
    let numNodes := nodeClauseBase + req.clauses.length
    (Nonempty (AirGapCut
        { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 1,
          shieldMask := out.taintedBoundary.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
        (fun v => v < numNodes ∧ bitAt 1 v = true) nodeBoundaryAnchor) ∧
      ¬ WriteClosure
        { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 1,
          shieldMask := out.taintedBoundary.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
        (fun v => v < numNodes ∧ bitAt 1 v = true) nodeBoundaryAnchor) ∧
    (Nonempty (AirGapCut
        { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 2,
          shieldMask := out.protectedWrite.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
        (fun v => v < numNodes ∧ bitAt 2 v = true) nodeBoundaryAnchor) ∧
      ¬ WriteClosure
        { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 2,
          shieldMask := out.protectedWrite.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
        (fun v => v < numNodes ∧ bitAt 2 v = true) nodeBoundaryAnchor) ∧
    (Nonempty (AirGapCut
        { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 3,
          shieldMask := out.hardCombined.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
        (fun v => v < numNodes ∧ bitAt 3 v = true) nodeBoundaryAnchor) ∧
      ¬ WriteClosure
        { numNodes := numNodes, anchor := nodeBoundaryAnchor, policyMask := 3,
          shieldMask := out.hardCombined.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
        (fun v => v < numNodes ∧ bitAt 3 v = true) nodeBoundaryAnchor) ∧
    (Nonempty (AirGapCut
        { numNodes := numNodes, anchor := nodeTaintedSink, policyMask := 1,
          shieldMask := out.taintedWrite.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
        (fun v => v < numNodes ∧ bitAt 1 v = true) nodeTaintedSink) ∧
      ¬ WriteClosure
        { numNodes := numNodes, anchor := nodeTaintedSink, policyMask := 1,
          shieldMask := out.taintedWrite.shieldMask, edges := out.derivedEdges : WireNodeCert }.toGraph
        (fun v => v < numNodes ∧ bitAt 1 v = true) nodeTaintedSink) := by
  have ⟨hLen, hVdEq, hHmEq, hEdgesEq, hTb, hPw, hHc, hTw⟩ := evalVerdict_unpack hSome
  have hBounds := evalVerdict_edges_bound hSome
  have hInitLe : initialVerdict req.actionMode ≤ 2 := by
    unfold initialVerdict
    cases Nat.blt 0 req.actionMode with
    | true => exact Nat.le_succ 1
    | false => exact Nat.zero_le 2
  have hClLe : (evalClausesAux req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []).2.2.2.2.2.1 ≤ 2 :=
    evalClausesAux_le_2 req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) [] hInitLe
  rw [hVdEq] at hGrounded
  have hMid0 := evalProposalsAux_zero_forces_init _ _ req.rawProposals [] 0 _ hClLe hGrounded
  have ⟨hInit0, hHm0, hNoAnchorEdges⟩ :=
    evalClausesAux_zero_forces_no_anchors req.actionMode 0 req.clauses [] [] 0 0 0 (initialVerdict req.actionMode) []
      hInitLe rfl (fun _ _ h => nomatch h) hMid0
  have hAm0 : req.actionMode = 0 := by
    cases hA : req.actionMode with
    | zero => rfl
    | succ k =>
      have hGt : Nat.blt 0 (k + 1) = true := natBltTrueIff.mpr (Nat.zero_lt_succ k)
      unfold initialVerdict at hInit0
      rw [hA, hGt] at hInit0
      cases hInit0
  have hNo2 : ∀ u, ¬ ((u, nodeBoundaryAnchor) ∈ out.derivedEdges) := fun u hMem =>
    (hNoAnchorEdges u nodeBoundaryAnchor (hEdgesEq ▸ hMem)).1 rfl
  have hNo3 : ∀ u, ¬ ((u, nodeTaintedSink) ∈ out.derivedEdges) := fun u hMem =>
    (hNoAnchorEdges u nodeTaintedSink (hEdgesEq ▸ hMem)).2 rfl
  let numNodes := nodeClauseBase + req.clauses.length
  have hNodes64 : numNodes ≤ 64 := le50ImpliesNumNodesLe64 hLen
  have h2Lt : nodeBoundaryAnchor < numNodes := natLtAddRight5 natLt2_5
  have h3Lt : nodeTaintedSink < numNodes := natLtAddRight5 natLt3_5
  have hPol1 : ∀ i, bitAt 1 i = true → i < numNodes := fun i hi => natLtAddRight5 (bitAt_123_lt_5 1 (Or.inl rfl) i hi)
  have hPol2 : ∀ i, bitAt 2 i = true → i < numNodes := fun i hi => natLtAddRight5 (bitAt_123_lt_5 2 (Or.inr (Or.inl rfl)) i hi)
  have hPol3 : ∀ i, bitAt 3 i = true → i < numNodes := fun i hi => natLtAddRight5 (bitAt_123_lt_5 3 (Or.inr (Or.inr rfl)) i hi)
  have rTb := cutIntactAndAirGapOfNoIncoming numNodes 1 nodeBoundaryAnchor out.derivedEdges
    hNodes64 h2Lt rfl hBounds hPol1 hNo2 hTb
  have rPw := cutIntactAndAirGapOfNoIncoming numNodes 2 nodeBoundaryAnchor out.derivedEdges
    hNodes64 h2Lt rfl hBounds hPol2 hNo2 hPw
  have rHc := cutIntactAndAirGapOfNoIncoming numNodes 3 nodeBoundaryAnchor out.derivedEdges
    hNodes64 h2Lt rfl hBounds hPol3 hNo2 hHc
  have rTw := cutIntactAndAirGapOfNoIncoming numNodes 1 nodeTaintedSink out.derivedEdges
    hNodes64 h3Lt rfl hBounds hPol1 hNo3 hTw
  refine ⟨hAm0, hHmEq.trans hHm0, rTb.1, rPw.1, rHc.1, rTw.1, rTb.2, rPw.2, rHc.2, rTw.2⟩

/-! ## 6. Constructive `rfl` Golden Vectors Matching `daoli-verdict-wasm` Unit Tests -/

theorem goldenScalarDomTarget256 :
    callScalarById 1 [256] = some 8 := rfl

theorem goldenScalarDomEffect512 :
    callScalarById 2 [512] = some 9 := rfl

theorem goldenScalarRefuted4_256 :
    callScalarById 6 [4, 256, 0] = some 9 := rfl

set_option maxRecDepth 4096 in
theorem goldenCutIntact :
    (evalCutBitmask 6 1 2 [(4, 5)]).map (fun r => (r.cutIntact, r.wireCertCutMaskOk, r.wireCertTaintPathOk)) =
      some (true, true, true) := rfl

set_option maxRecDepth 4096 in
theorem goldenCutBroken :
    (evalCutBitmask 6 1 2 [(0, 5), (5, 2)]).map (fun r => (r.cutIntact, r.wireCertCutMaskOk, r.wireCertTaintPathOk)) =
      some (false, false, false) := rfl

private def cleanGoldenClause : ClauseInput :=
  { targetMask := 4, effectMask := 256, isTainted := false, reversibilityCode := 0, negatedQuoted := false }

private def breachGoldenClause : ClauseInput :=
  { targetMask := 2, effectMask := 2, isTainted := false, reversibilityCode := 2, negatedQuoted := false }

private def fourCleanClauses : List ClauseInput :=
  List.replicate 4 cleanGoldenClause

set_option maxRecDepth 8192 in
theorem goldenFiveSlotBoundaryBreach :
    (evalVerdict { actionMode := 0, clauses := fourCleanClauses ++ [breachGoldenClause], rawProposals := [] }).map
      (fun o => (o.clauseCount, o.derivedVerdictCode, o.hardCombined.cutIntact,
        bitAt o.hardCombined.writeClosureMask 9, bitAt o.hardCombined.shieldMask 9)) =
      some (5, 2, false, true, true) := rfl

theorem goldenFiftyOneSlotOverflow :
    evalVerdict { actionMode := 0, clauses := List.replicate 51 cleanGoldenClause, rawProposals := [] } = none := rfl

end Dao.Alignment.VerdictKernel



