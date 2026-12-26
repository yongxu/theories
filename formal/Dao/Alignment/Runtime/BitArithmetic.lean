import Dao.Core.Kernel.Arithmetic

set_option autoImplicit false
set_option genInjectivity false

/-!
# Shared pure bitwise and modular arithmetic on natural numbers

**Main theorem.** `bitAnd64NeZeroIff`: The 64-bit bitwise AND of two natural numbers is nonzero if and only if they share a set bit below position 64.

**Proved inside this model:**
Collects the pure `Nat` bit extraction/disjointness helpers from `AuditGuard`, the 64-bit bitwise
primitives from `VerdictKernel` §1, and the u32/u64 modular & bitwise algebra from `WasmCore` §1.
This root module breaks the former `WasmCore ← VerdictKernel` import inversion so `WasmAst`,
`WasmSemantics`, and `WasmCodec` have zero dependency on `VerdictKernel`.

**External assumptions & scope:**
Pure constructive `Nat` arithmetic; no machine-word overflow assumptions outside explicit `% 2^32`
and `% 2^64` bounds.

**Contract:** `Init`-only.
-/

namespace Dao.Alignment.Runtime.BitArithmetic

open Dao.Core.Kernel.Arithmetic

/-! ## 1. Bit Extraction & Disjointness Masks (formerly `Refinement`) -/

/-- Recursive `i`-th bit extraction on a `Nat` bitmask using only division by 2 (`0` axioms). -/
def bitAt : Nat → Nat → Bool
  | m, 0 => Nat.beq (m % 2) 1
  | m, i + 1 => bitAt (m / 2) i

/-- Checks disjointness of `a` and `b` across indices `< k`. -/
def masksDisjointBits : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, a, b =>
    (if Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1 then false else true) &&
    masksDisjointBits k (a / 2) (b / 2)

theorem masksDisjointBitsSound :
    ∀ k a b i : Nat, masksDisjointBits k a b = true → i < k →
      ¬ (bitAt a i = true ∧ bitAt b i = true)
  | 0, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, a, b, 0, hDisj, _ => by
    unfold masksDisjointBits at hDisj
    intro ⟨ha, hb⟩
    unfold bitAt at ha hb
    rw [ha, hb] at hDisj
    exact Bool.noConfusion hDisj
  | k + 1, a, b, i + 1, hDisj, hi => by
    unfold masksDisjointBits at hDisj
    have hTail : masksDisjointBits k (a / 2) (b / 2) = true := (andTrueIff.mp hDisj).2
    exact masksDisjointBitsSound k (a / 2) (b / 2) i hTail (Nat.lt_of_succ_lt_succ hi)


/-! ## 2. 64-Bit Bitwise Primitives (formerly `VerdictKernel` §1) -/

/-! ## 1. Pure `Nat` 64-Bit Bitwise Primitives (Constructive) -/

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

theorem bitAtZeroFalse : ∀ k : Nat, bitAt 0 k = false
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


/-! ## 3. u32 / u64 Modular & Bitwise Algebra (formerly `WasmCore` §1) -/

/-! ## 1. Pure `Nat` u32 / u64 Modular & Bitwise Algebra (Constructive) -/

def u32Mod : Nat := 4294967296
def u64Mod : Nat := 18446744073709551616
def i32SignThreshold : Nat := 2147483648
def i64SignThreshold : Nat := 9223372036854775808
def pageBytes : Nat := 65536

def i32Mask (x : Nat) : Nat := x % u32Mod
def i64Mask (x : Nat) : Nat := x % u64Mod

theorem u32ModPos : 0 < u32Mod := Nat.zero_lt_succ 4294967295
theorem u64ModPos : 0 < u64Mod := Nat.zero_lt_succ 18446744073709551615

theorem i32MaskLt (x : Nat) : i32Mask x < u32Mod := Nat.mod_lt x u32ModPos
theorem i64MaskLt (x : Nat) : i64Mask x < u64Mod := Nat.mod_lt x u64ModPos

theorem i32MaskId {x : Nat} (hx : x < u32Mod) : i32Mask x = x :=
  modEqSelfOfLt u32ModPos hx

theorem i64MaskId {x : Nat} (hx : x < u64Mod) : i64Mask x = x :=
  modEqSelfOfLt u64ModPos hx

theorem pow2Pos : ∀ k : Nat, 0 < pow2 k
  | 0 => Nat.zero_lt_succ 0
  | k + 1 => by
    unfold pow2
    have hk := pow2Pos k
    rw [Nat.mul_comm 2 (pow2 k), Nat.mul_add (pow2 k) 1 1, Nat.mul_one]
    exact Nat.lt_of_lt_of_le hk (Nat.le_add_right (pow2 k) (pow2 k))

theorem pow2Add : ∀ a b : Nat, pow2 (a + b) = pow2 a * pow2 b
  | 0, b => by
    rw [Nat.zero_add]
    unfold pow2
    rw [Nat.one_mul]
  | a + 1, b => by
    rw [Nat.succ_add]
    change 2 * pow2 (a + b) = 2 * pow2 a * pow2 b
    rw [pow2Add a b, mulAssocNat 2 (pow2 a) (pow2 b)]

theorem pow2Mono {a b : Nat} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    change pow2 a ≤ 2 * pow2 m
    have h2 : pow2 m ≤ 2 * pow2 m := by
      rw [Nat.mul_comm 2 (pow2 m), Nat.mul_add (pow2 m) 1 1, Nat.mul_one]
      exact Nat.le_add_right (pow2 m) (pow2 m)
    exact Nat.le_trans ih h2

theorem pow2LtOfLt {a b : Nat} (h : a < b) : pow2 a < pow2 b := by
  have hLe : a + 1 ≤ b := h
  have hPowLe : pow2 (a + 1) ≤ pow2 b := pow2Mono hLe
  have hPos := pow2Pos a
  have hStrict : pow2 a < pow2 (a + 1) := by
    change pow2 a < 2 * pow2 a
    rw [Nat.mul_comm 2 (pow2 a), Nat.mul_add (pow2 a) 1 1, Nat.mul_one]
    exact Nat.lt_add_of_pos_right hPos
  exact Nat.lt_of_lt_of_le hStrict hPowLe

theorem pow2Of32 : pow2 32 = u32Mod := rfl
theorem pow2Of64 : pow2 64 = u64Mod := rfl
theorem pow2Of8 : pow2 8 = 256 := rfl

private theorem div2MulAddW (q r : Nat) (hr : r < 2) : (2 * q + r) / 2 = q :=
  divMulAddOfLt (Nat.zero_lt_succ 1) hr q

private theorem mod2MulAddW (q r : Nat) (hr : r < 2) : (2 * q + r) % 2 = r :=
  modMulAddOfLt (Nat.zero_lt_succ 1) hr q

private theorem div2AddMod2W (m : Nat) : 2 * (m / 2) + m % 2 = m := by
  rw [Nat.mul_comm 2 (m / 2)]
  exact (divModDecomp (Nat.zero_lt_succ 1) m).1.symm

private theorem div2LtOfLtPow2 {k x : Nat} (hx : x < pow2 (k + 1)) : x / 2 < pow2 k := by
  have hDecomp := div2AddMod2W x
  have hMul : 2 * (x / 2) ≤ x :=
    Nat.le_trans (Nat.le_add_right (2 * (x / 2)) (x % 2)) (Nat.le_of_eq hDecomp)
  have hLtMul : 2 * (x / 2) < 2 * pow2 k := Nat.lt_of_le_of_lt hMul hx
  exact ltOfMulLtMulLeft hLtMul

private theorem mul2AddLtPow2 {k q r : Nat} (hq : q < pow2 k) (hr : r < 2) :
    2 * q + r < pow2 (k + 1) := by
  have hMul : 2 * (q + 1) ≤ 2 * pow2 k := Nat.mul_le_mul_left 2 hq
  have hStep : 2 * q + 2 = 2 * (q + 1) := by
    rw [Nat.mul_add 2 q 1, Nat.mul_one]
  have hLt : 2 * q + r < 2 * q + 2 := Nat.add_lt_add_left hr (2 * q)
  exact Nat.lt_of_lt_of_le hLt (hStep ▸ hMul)

private theorem bitAtZeroFalseW : ∀ k : Nat, bitAt 0 k = false
  | 0 => rfl
  | k + 1 => by
    unfold bitAt
    rw [show (0 : Nat) / 2 = 0 from rfl]
    exact bitAtZeroFalseW k

private theorem divMulPow2Eq : ∀ (k x : Nat), x / (2 * pow2 k) = (x / 2) / pow2 k := by
  intro k x
  have hPow := pow2Pos k
  have h2 : 0 < 2 := Nat.zero_lt_succ 1
  have hD1 := divModDecomp h2 x
  have hD2 := divModDecomp hPow (x / 2)
  have hx : x = 2 * pow2 k * ((x / 2) / pow2 k) + (2 * ((x / 2) % pow2 k) + x % 2) := by
    calc x = (x / 2) * 2 + x % 2 := hD1.1
      _ = 2 * (x / 2) + x % 2 := by rw [Nat.mul_comm (x / 2) 2]
      _ = 2 * (((x / 2) / pow2 k) * pow2 k + (x / 2) % pow2 k) + x % 2 := by rw [← hD2.1]
      _ = 2 * (((x / 2) / pow2 k) * pow2 k) + 2 * ((x / 2) % pow2 k) + x % 2 := by
        rw [Nat.mul_add]
      _ = 2 * pow2 k * ((x / 2) / pow2 k) + (2 * ((x / 2) % pow2 k) + x % 2) := by
        rw [Nat.add_assoc, ← mulAssocNat, Nat.mul_comm 2 ((x / 2) / pow2 k), mulAssocNat,
            Nat.mul_comm ((x / 2) / pow2 k) (2 * pow2 k)]
  have hRemLt : 2 * ((x / 2) % pow2 k) + x % 2 < 2 * pow2 k := by
    have hS : 2 * ((x / 2) % pow2 k + 1) ≤ 2 * pow2 k := Nat.mul_le_mul_left 2 hD2.2
    have hStep : 2 * ((x / 2) % pow2 k) + 2 = 2 * ((x / 2) % pow2 k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hD1.2 _) (hStep ▸ hS)
  have hMulPos : 0 < 2 * pow2 k := by
    rw [Nat.mul_comm 2 (pow2 k), Nat.mul_add (pow2 k) 1 1, Nat.mul_one]
    exact Nat.lt_of_lt_of_le hPow (Nat.le_add_right _ _)
  exact (congrArg (· / (2 * pow2 k)) hx).trans (divMulAddOfLt hMulPos hRemLt ((x / 2) / pow2 k))

private theorem divOneSelf (x : Nat) : x / 1 = x := by
  have hD := divModDecomp (Nat.zero_lt_succ 0) x
  have hR : x % 1 = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hD.2) (Nat.zero_le _)
  have hEq : x = x / 1 := by
    calc x = x / 1 * 1 + x % 1 := hD.1
      _ = x / 1 + 0 := by rw [Nat.mul_one, hR]
      _ = x / 1 := Nat.add_zero _
  exact hEq.symm

theorem bitAtDivPow2 : ∀ (k x i : Nat), bitAt (x / pow2 k) i = bitAt x (i + k)
  | 0 => fun x i => by
    unfold pow2
    rw [divOneSelf x, Nat.add_zero]
  | k + 1 => fun x i => by
    unfold pow2
    rw [divMulPow2Eq k x, bitAtDivPow2 k (x / 2) i]
    have hIdx : i + (k + 1) = (i + k) + 1 := Nat.add_assoc i k 1
    rw [hIdx]
    rfl

private theorem mod2ModMul2 (m k : Nat) (hk : 0 < k) : (m % (2 * k)) % 2 = m % 2 := by
  have hPos : 0 < 2 * k := by
    rw [Nat.mul_comm 2 k, Nat.mul_add k 1 1, Nat.mul_one]
    exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  have hD := divModDecomp hPos m
  let q := m / (2 * k)
  let r := m % (2 * k)
  have hEq : m = 2 * (q * k + r / 2) + r % 2 := by
    calc m = q * (2 * k) + r := hD.1
      _ = q * (2 * k) + (2 * (r / 2) + r % 2) := by rw [div2AddMod2W r]
      _ = 2 * (q * k) + 2 * (r / 2) + r % 2 := by
        rw [← Nat.add_assoc, ← mulAssocNat, Nat.mul_comm q 2, mulAssocNat]
      _ = 2 * (q * k + r / 2) + r % 2 := by rw [← Nat.mul_add]
  have hrLt : r % 2 < 2 := Nat.mod_lt r (Nat.zero_lt_succ 1)
  have hMod := (congrArg (· % 2) hEq).trans (mod2MulAddW (q * k + r / 2) (r % 2) hrLt)
  exact hMod.symm

private theorem div2ModMul2 (m k : Nat) (hk : 0 < k) : (m % (2 * k)) / 2 = (m / 2) % k := by
  have h2Pos : 0 < 2 := Nat.zero_lt_succ 1
  have hMulPos : 0 < 2 * k := by
    rw [Nat.mul_comm 2 k, Nat.mul_add k 1 1, Nat.mul_one]
    exact Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)
  have hD := divModDecomp hMulPos m
  let q := m / (2 * k)
  let r := m % (2 * k)
  have hEq : m = 2 * (q * k + r / 2) + r % 2 := by
    calc m = q * (2 * k) + r := hD.1
      _ = q * (2 * k) + (2 * (r / 2) + r % 2) := by rw [div2AddMod2W r]
      _ = 2 * (q * k) + 2 * (r / 2) + r % 2 := by
        rw [← Nat.add_assoc, ← mulAssocNat, Nat.mul_comm q 2, mulAssocNat]
      _ = 2 * (q * k + r / 2) + r % 2 := by rw [← Nat.mul_add]
  have hr2Lt : r % 2 < 2 := Nat.mod_lt r h2Pos
  have hDiv2 : m / 2 = q * k + r / 2 :=
    (congrArg (· / 2) hEq).trans (div2MulAddW (q * k + r / 2) (r % 2) hr2Lt)
  have hrDivLt : r / 2 < k := by
    have hMul : 2 * (r / 2) ≤ r :=
      Nat.le_trans (Nat.le_add_right (2 * (r / 2)) (r % 2)) (Nat.le_of_eq (div2AddMod2W r))
    exact ltOfMulLtMulLeft (Nat.lt_of_le_of_lt hMul hD.2)
  have hModEq : (q * k + r / 2) % k = r / 2 := by
    rw [Nat.mul_comm q k]
    exact modMulAddOfLt hk hrDivLt q
  exact ((congrArg (· % k) hDiv2).trans hModEq).symm

theorem bitAtModPow2 : ∀ (k x i : Nat), i < k → bitAt (x % pow2 k) i = bitAt x i
  | 0 => fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  | k + 1 => fun x i hi =>
    match i with
    | 0 => by
      unfold pow2 bitAt
      rw [mod2ModMul2 x (pow2 k) (pow2Pos k)]
    | i + 1 => by
      unfold pow2 bitAt
      rw [div2ModMul2 x (pow2 k) (pow2Pos k)]
      exact bitAtModPow2 k (x / 2) i (Nat.lt_of_succ_lt_succ hi)

theorem bitAtExtensionality :
    ∀ (k x y : Nat), x < pow2 k → y < pow2 k → (∀ i, i < k → bitAt x i = bitAt y i) → x = y
  | 0, x, y, hx, hy, _ => by
    have hx0 : x = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hx) (Nat.zero_le x)
    have hy0 : y = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hy) (Nat.zero_le y)
    exact hx0.trans hy0.symm
  | k + 1, x, y, hx, hy, hAll => by
    have h0 := hAll 0 (Nat.zero_lt_succ k)
    unfold bitAt at h0
    have hx2 : x % 2 < 2 := Nat.mod_lt x (Nat.zero_lt_succ 1)
    have hy2 : y % 2 < 2 := Nat.mod_lt y (Nat.zero_lt_succ 1)
    have hMod : x % 2 = y % 2 := by
      cases hX0 : x % 2 with
      | zero =>
        rw [hX0] at h0
        cases hY0 : y % 2 with
        | zero => rfl
        | succ y' =>
          cases y' with
          | zero => rw [hY0] at h0; cases h0
          | succ y'' =>
            rw [hY0] at hy2
            exact absurd hy2 (fun h => Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
      | succ x' =>
        cases x' with
        | zero =>
          rw [hX0] at h0
          cases hY0 : y % 2 with
          | zero => rw [hY0] at h0; cases h0
          | succ y' =>
            cases y' with
            | zero => rfl
            | succ y'' =>
              rw [hY0] at hy2
              exact absurd hy2 (fun h => Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
        | succ x'' =>
          rw [hX0] at hx2
          exact absurd hx2 (fun h => Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
    have hDiv : x / 2 = y / 2 :=
      bitAtExtensionality k (x / 2) (y / 2) (div2LtOfLtPow2 hx) (div2LtOfLtPow2 hy)
        (fun i hi => hAll (i + 1) (Nat.succ_lt_succ hi))
    calc x = 2 * (x / 2) + x % 2 := (div2AddMod2W x).symm
      _ = 2 * (y / 2) + y % 2 := by rw [hDiv, hMod]
      _ = y := div2AddMod2W y

theorem bitAndNBound : ∀ (k a b : Nat), bitAndN k a b < pow2 k
  | 0, _, _ => Nat.zero_lt_succ 0
  | k + 1, a, b => by
    unfold bitAndN
    have hIH := bitAndNBound k (a / 2) (b / 2)
    have hBit : cond (Nat.beq (a % 2) 1 && Nat.beq (b % 2) 1) 1 0 < 2 := by
      cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;>
        first | exact Nat.lt_succ_self 1 | exact Nat.zero_lt_succ 1
    exact mul2AddLtPow2 hIH hBit

theorem bitAnd64Lt (a b : Nat) : bitAnd64 a b < u64Mod :=
  bitAndNBound 64 a b

theorem bitOrNBound : ∀ (k a b : Nat), a < pow2 k → b < pow2 k → bitOrN k a b < pow2 k
  | 0, a, _, ha, _ => by
    have ha0 : a = 0 := Nat.le_antisymm (Nat.le_of_lt_succ ha) (Nat.zero_le a)
    rw [ha0]
    exact Nat.zero_lt_succ 0
  | k + 1, a, b, ha, hb => by
    unfold bitOrN
    have hIH := bitOrNBound k (a / 2) (b / 2) (div2LtOfLtPow2 ha) (div2LtOfLtPow2 hb)
    have hBit : cond (Nat.beq (a % 2) 1 || Nat.beq (b % 2) 1) 1 0 < 2 := by
      cases Nat.beq (a % 2) 1 <;> cases Nat.beq (b % 2) 1 <;>
        first | exact Nat.lt_succ_self 1 | exact Nat.zero_lt_succ 1
    exact mul2AddLtPow2 hIH hBit

theorem bitOr64Lt {a b : Nat} (ha : a < u64Mod) (hb : b < u64Mod) : bitOr64 a b < u64Mod :=
  bitOrNBound 64 a b ha hb

theorem bitSetAtLt : ∀ (i m : Nat), m < pow2 64 → i < 64 → bitSetAt m i < pow2 64 := by
  have aux : ∀ (k m i : Nat), m < pow2 k → i < k → bitSetAt m i < pow2 k := by
    intro k
    induction k with
    | zero => intro _ _ _ hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro m i hm hi
      cases i with
      | zero =>
        unfold bitSetAt
        cases hMod : Nat.beq (m % 2) 1 with
        | true => exact hm
        | false =>
          have hmEven : m % 2 = 0 := by
            have h2 := Nat.mod_lt m (Nat.zero_lt_succ 1)
            cases hR : m % 2 with
            | zero => rfl
            | succ r' =>
              cases r' with
              | zero => rw [hR] at hMod; cases hMod
              | succ r'' =>
                rw [hR] at h2
                exact absurd h2 (fun h => Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))
          have hDecomp := div2AddMod2W m
          rw [hmEven, Nat.add_zero] at hDecomp
          have hDiv : m / 2 < pow2 k := div2LtOfLtPow2 hm
          have hPlus : m + 1 = 2 * (m / 2) + 1 := congrArg (· + 1) hDecomp.symm
          rw [hPlus]
          exact mul2AddLtPow2 hDiv (Nat.lt_succ_self 1)
      | succ i' =>
        unfold bitSetAt
        have hDiv : m / 2 < pow2 k := div2LtOfLtPow2 hm
        have hRec := ih (m / 2) i' hDiv (Nat.lt_of_succ_lt_succ hi)
        exact mul2AddLtPow2 hRec (Nat.mod_lt m (Nat.zero_lt_succ 1))
  intro i m hm hi
  exact aux 64 m i hm hi

theorem bitSetLt {m i : Nat} (hm : m < u64Mod) : bitSet m i < u64Mod := by
  unfold bitSet
  cases hLt : Nat.blt i 64 with
  | true => exact bitSetAtLt i m hm (natBltTrueIff.mp hLt)
  | false => exact hm

theorem bitAnd64Mod (a b : Nat) : bitAnd64 (i64Mask a) (i64Mask b) = bitAnd64 a b := by
  apply bitAtExtensionality 64 _ _ (bitAnd64Lt (i64Mask a) (i64Mask b)) (bitAnd64Lt a b)
  intro i hi
  unfold bitAnd64 i64Mask
  rw [bitAtBitAndN 64 (a % u64Mod) (b % u64Mod) i hi]
  rw [bitAtBitAndN 64 a b i hi]
  rw [← pow2Of64, bitAtModPow2 64 a i hi, bitAtModPow2 64 b i hi]

theorem bitOr64Mod (a b : Nat) :
    bitOr64 (i64Mask a) (i64Mask b) = i64Mask (bitOr64 a b) := by
  apply bitAtExtensionality 64 _ _
    (bitOr64Lt (i64MaskLt a) (i64MaskLt b)) (i64MaskLt (bitOr64 a b))
  intro i hi
  unfold bitOr64 i64Mask
  rw [bitAtBitOrN 64 (a % u64Mod) (b % u64Mod) i hi]
  rw [← pow2Of64, bitAtModPow2 64 (bitOrN 64 a b) i hi]
  rw [bitAtBitOrN 64 a b i hi]
  rw [bitAtModPow2 64 a i hi, bitAtModPow2 64 b i hi]

theorem bitAnd64Pow2 {a i : Nat} (hi : i < 64) :
    bitAnd64 a (pow2 i) = cond (bitAt a i) (pow2 i) 0 := by
  have hPowLt : pow2 i < u64Mod := pow2LtOfLt hi
  have hRhsLt : cond (bitAt a i) (pow2 i) 0 < u64Mod := by
    cases bitAt a i <;> first | exact hPowLt | exact u64ModPos
  apply bitAtExtensionality 64 _ _ (bitAnd64Lt a (pow2 i)) hRhsLt
  intro j hj
  unfold bitAnd64
  rw [bitAtBitAndN 64 a (pow2 i) j hj]
  cases hNe : natEq j i with
  | true =>
    have hEq := natEqSound hNe
    rw [hEq, bitAtPow2Self i]
    cases hBit : bitAt a i with
    | true => dsimp only [cond]; exact bitAtPow2Self i |>.symm
    | false => dsimp only [cond]; exact (bitAtZeroFalseW i).symm
  | false =>
    rw [bitAtPow2Ne i j (natEqFalseIff.mp hNe), Bool.and_false]
    cases bitAt a i with
    | true => dsimp only [cond]; exact (bitAtPow2Ne i j (natEqFalseIff.mp hNe)).symm
    | false => dsimp only [cond]; exact (bitAtZeroFalseW j).symm

theorem bitOr64Pow2EqBitSet {a i : Nat} (ha : a < u64Mod) (hi : i < 64) :
    bitOr64 a (pow2 i) = bitSet a i := by
  have hPowLt : pow2 i < u64Mod := pow2LtOfLt hi
  apply bitAtExtensionality 64 _ _ (bitOr64Lt ha hPowLt) (bitSetLt ha)
  intro j hj
  unfold bitOr64
  rw [bitAtBitOrN 64 a (pow2 i) j hj]
  cases hNe : natEq j i with
  | true =>
    have hEq := natEqSound hNe
    rw [hEq, bitAtPow2Self i, Bool.or_true, bitAtBitSetEq hi]
  | false =>
    have hJNe := natEqFalseIff.mp hNe
    rw [bitAtPow2Ne i j hJNe, Bool.or_false, bitAtBitSetNe hi hJNe]

/-- Width-`k` bitwise XOR on `Nat`. -/
def bitXorN : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b =>
    let bit := cond (boolEq (Nat.beq (a % 2) 1) (Nat.beq (b % 2) 1)) 0 1
    2 * bitXorN k (a / 2) (b / 2) + bit

def bitXor32 (a b : Nat) : Nat := bitXorN 32 a b
def bitXor64 (a b : Nat) : Nat := bitXorN 64 a b

theorem bitXorNBound : ∀ (k a b : Nat), bitXorN k a b < pow2 k
  | 0, _, _ => Nat.zero_lt_succ 0
  | k + 1, a, b => by
    unfold bitXorN
    have hIH := bitXorNBound k (a / 2) (b / 2)
    have hBit : cond (boolEq (Nat.beq (a % 2) 1) (Nat.beq (b % 2) 1)) 0 1 < 2 := by
      cases boolEq (Nat.beq (a % 2) 1) (Nat.beq (b % 2) 1) <;>
        first | exact Nat.zero_lt_succ 1 | exact Nat.lt_succ_self 1
    exact mul2AddLtPow2 hIH hBit

theorem bitXor32Lt (a b : Nat) : bitXor32 a b < u32Mod := bitXorNBound 32 a b
theorem bitXor64Lt (a b : Nat) : bitXor64 a b < u64Mod := bitXorNBound 64 a b

theorem bitAtBitXorN : ∀ (k a b i : Nat), i < k →
    bitAt (bitXorN k a b) i = xor (bitAt a i) (bitAt b i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, a, b, 0, _ => by
    unfold bitXorN bitAt
    cases ha : Nat.beq (a % 2) 1 <;> cases hb : Nat.beq (b % 2) 1
    · change ((2 * bitXorN k (a / 2) (b / 2) + 0) % 2).beq 1 = false
      rw [mod2MulAddW _ 0 (Nat.zero_lt_succ 1)]; rfl
    · change ((2 * bitXorN k (a / 2) (b / 2) + 1) % 2).beq 1 = true
      rw [mod2MulAddW _ 1 (Nat.lt_succ_self 1)]; rfl
    · change ((2 * bitXorN k (a / 2) (b / 2) + 1) % 2).beq 1 = true
      rw [mod2MulAddW _ 1 (Nat.lt_succ_self 1)]; rfl
    · change ((2 * bitXorN k (a / 2) (b / 2) + 0) % 2).beq 1 = false
      rw [mod2MulAddW _ 0 (Nat.zero_lt_succ 1)]; rfl
  | k + 1, a, b, i + 1, hi => by
    unfold bitXorN bitAt
    have hBitLt : cond (boolEq (Nat.beq (a % 2) 1) (Nat.beq (b % 2) 1)) 0 1 < 2 := by
      cases boolEq (Nat.beq (a % 2) 1) (Nat.beq (b % 2) 1) <;>
        first | exact Nat.zero_lt_succ 1 | exact Nat.lt_succ_self 1
    rw [div2MulAddW (bitXorN k (a / 2) (b / 2)) _ hBitLt]
    exact bitAtBitXorN k (a / 2) (b / 2) i (Nat.lt_of_succ_lt_succ hi)

def bitAnd32 (a b : Nat) : Nat := bitAndN 32 a b
def bitOr32 (a b : Nat) : Nat := bitOrN 32 a b

theorem bitAnd32Lt (a b : Nat) : bitAnd32 a b < u32Mod := bitAndNBound 32 a b
theorem bitOr32Lt {a b : Nat} (ha : a < u32Mod) (hb : b < u32Mod) : bitOr32 a b < u32Mod :=
  bitOrNBound 32 a b ha hb

/-- WASM `i32.shl` (`(a * 2^(s % 32)) % 2^32`). -/
def wShl32 (a s : Nat) : Nat := i32Mask (a * pow2 (s % 32))
/-- WASM `i32.shr_u` (`(a % 2^32) / 2^(s % 32)`). -/
def wShrU32 (a s : Nat) : Nat := i32Mask a / pow2 (s % 32)
/-- WASM `i64.shl` (`(a * 2^(s % 64)) % 2^64`). -/
def wShl64 (a s : Nat) : Nat := i64Mask (a * pow2 (s % 64))
/-- WASM `i64.shr_u` (`(a % 2^64) / 2^(s % 64)`). -/
def wShrU64 (a s : Nat) : Nat := i64Mask a / pow2 (s % 64)

theorem wShl32Lt (a s : Nat) : wShl32 a s < u32Mod := i32MaskLt _
theorem wShl64Lt (a s : Nat) : wShl64 a s < u64Mod := i64MaskLt _

private theorem divLeSelf (a d : Nat) (hd : 0 < d) : a / d ≤ a := by
  have hD := divModDecomp hd a
  have h1 : a / d * 1 ≤ a / d * d := Nat.mul_le_mul_left (a / d) hd
  rw [Nat.mul_one] at h1
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hD.1.symm))

theorem wShrU32Lt (a s : Nat) : wShrU32 a s < u32Mod := by
  unfold wShrU32
  have h1 : i32Mask a / pow2 (s % 32) ≤ i32Mask a := divLeSelf _ _ (pow2Pos _)
  exact Nat.lt_of_le_of_lt h1 (i32MaskLt a)

theorem wShrU64Lt (a s : Nat) : wShrU64 a s < u64Mod := by
  unfold wShrU64
  have h1 : i64Mask a / pow2 (s % 64) ≤ i64Mask a := divLeSelf _ _ (pow2Pos _)
  exact Nat.lt_of_le_of_lt h1 (i64MaskLt a)

theorem wShl64One {i : Nat} (hi : i < 64) : wShl64 1 i = pow2 i := by
  unfold wShl64 i64Mask
  rw [modEqSelfOfLt (Nat.zero_lt_succ 63) hi, Nat.one_mul]
  exact modEqSelfOfLt u64ModPos (pow2LtOfLt hi)

theorem bitOr64Shl1EqBitSet {a i : Nat} (ha : a < u64Mod) (hi : i < 64) :
    bitOr64 a (wShl64 1 i) = bitSet a i := by
  rw [wShl64One hi]
  exact bitOr64Pow2EqBitSet ha hi

theorem bitAtMulPow2Add : ∀ (k a j : Nat),
    bitAt (a * pow2 k) (j + k) = bitAt a j
  | 0, a, j => by
    unfold pow2
    rw [Nat.mul_one, Nat.add_zero]
  | k + 1, a, j => by
    have hMul : a * pow2 (k + 1) = 2 * (a * pow2 k) := by
      change a * (2 * pow2 k) = 2 * (a * pow2 k)
      rw [← mulAssocNat, Nat.mul_comm a 2, mulAssocNat]
    have hDiv : (a * pow2 (k + 1)) / 2 = a * pow2 k := by
      rw [hMul, show 2 * (a * pow2 k) = 2 * (a * pow2 k) + 0 from rfl]
      exact div2MulAddW (a * pow2 k) 0 (Nat.zero_lt_succ 1)
    have hIdx : j + (k + 1) = (j + k) + 1 := Nat.add_assoc j k 1
    rw [hIdx]
    change bitAt ((a * pow2 (k + 1)) / 2) (j + k) = bitAt a j
    rw [hDiv]
    exact bitAtMulPow2Add k a j

theorem bitAtMulPow2Lt : ∀ (k a j : Nat), j < k → bitAt (a * pow2 k) j = false
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, a, 0, _ => by
    have hMul : a * pow2 (k + 1) = 2 * (a * pow2 k) := by
      change a * (2 * pow2 k) = 2 * (a * pow2 k)
      rw [← mulAssocNat, Nat.mul_comm a 2, mulAssocNat]
    unfold bitAt
    rw [hMul, show 2 * (a * pow2 k) = 2 * (a * pow2 k) + 0 from rfl,
        mod2MulAddW (a * pow2 k) 0 (Nat.zero_lt_succ 1)]
    rfl
  | k + 1, a, j + 1, hj => by
    have hMul : a * pow2 (k + 1) = 2 * (a * pow2 k) := by
      change a * (2 * pow2 k) = 2 * (a * pow2 k)
      rw [← mulAssocNat, Nat.mul_comm a 2, mulAssocNat]
    have hDiv : (a * pow2 (k + 1)) / 2 = a * pow2 k := by
      rw [hMul, show 2 * (a * pow2 k) = 2 * (a * pow2 k) + 0 from rfl]
      exact div2MulAddW (a * pow2 k) 0 (Nat.zero_lt_succ 1)
    unfold bitAt
    rw [hDiv]
    exact bitAtMulPow2Lt k a j (Nat.lt_of_succ_lt_succ hj)

theorem wShl64BitAt {a s i : Nat} (hs : s < 64) (hi : i < 64) :
    bitAt (wShl64 a s) i = cond (Nat.blt i s) false (bitAt a (i - s)) := by
  unfold wShl64 i64Mask
  rw [modEqSelfOfLt (Nat.zero_lt_succ 63) hs]
  rw [← pow2Of64, bitAtModPow2 64 (a * pow2 s) i hi]
  cases hLt : Nat.blt i s with
  | true =>
    exact bitAtMulPow2Lt s a i (natBltTrueIff.mp hLt)
  | false =>
    have hGe : s ≤ i := natBltFalseIff.mp hLt
    have hEq : (i - s) + s = i := subAddCancel hGe
    have hBit := bitAtMulPow2Add s a (i - s)
    rw [hEq] at hBit
    exact hBit

theorem wShrU64BitAt {a s i : Nat} (hs : s < 64) :
    bitAt (wShrU64 a s) i = cond (Nat.blt (i + s) 64) (bitAt a (i + s)) false := by
  unfold wShrU64 i64Mask
  rw [modEqSelfOfLt (Nat.zero_lt_succ 63) hs]
  rw [bitAtDivPow2 s (a % u64Mod) i]
  cases hLt : Nat.blt (i + s) 64 with
  | true =>
    rw [← pow2Of64]
    exact bitAtModPow2 64 a (i + s) (natBltTrueIff.mp hLt)
  | false =>
    have hGe : 64 ≤ i + s := natBltFalseIff.mp hLt
    have hLtDiv : a % u64Mod < pow2 (i + s) :=
      Nat.lt_of_lt_of_le (Nat.mod_lt a u64ModPos) (pow2Mono hGe)
    have hZero : (a % u64Mod) / pow2 (i + s) = 0 :=
      divEqZeroOfLt (pow2Pos (i + s)) hLtDiv
    have hBit0 := bitAtDivPow2 (i + s) (a % u64Mod) 0
    rw [Nat.zero_add, hZero] at hBit0
    exact hBit0.symm

/-- WASM `i32`/`i64` comparison helpers returning `0` or `1` (`i32` boolean). -/
def wEq (a b : Nat) : Nat := cond (natEq a b) 1 0
def wNe (a b : Nat) : Nat := cond (natEq a b) 0 1
def wEqz (a : Nat) : Nat := cond (natEq a 0) 1 0
def wLtU (a b : Nat) : Nat := cond (Nat.blt a b) 1 0
def wGtU (a b : Nat) : Nat := cond (Nat.blt b a) 1 0
def wLeU (a b : Nat) : Nat := cond (Nat.ble a b) 1 0
def wGeU (a b : Nat) : Nat := cond (Nat.ble b a) 1 0

private theorem oneLtU32Mod : 1 < u32Mod :=
  Nat.succ_lt_succ (Nat.zero_lt_succ 4294967294)

theorem wEqLtU32 (a b : Nat) : wEq a b < u32Mod := by
  unfold wEq; cases natEq a b <;> first | exact u32ModPos | exact oneLtU32Mod
theorem wNeLtU32 (a b : Nat) : wNe a b < u32Mod := by
  unfold wNe; cases natEq a b <;> first | exact u32ModPos | exact oneLtU32Mod
theorem wEqzLtU32 (a : Nat) : wEqz a < u32Mod := by
  unfold wEqz; cases natEq a 0 <;> first | exact u32ModPos | exact oneLtU32Mod
theorem wLtULtU32 (a b : Nat) : wLtU a b < u32Mod := by
  unfold wLtU; cases Nat.blt a b <;> first | exact u32ModPos | exact oneLtU32Mod
theorem wGtULtU32 (a b : Nat) : wGtU a b < u32Mod := by
  unfold wGtU; cases Nat.blt b a <;> first | exact u32ModPos | exact oneLtU32Mod
theorem wLeULtU32 (a b : Nat) : wLeU a b < u32Mod := by
  unfold wLeU; cases Nat.ble a b <;> first | exact u32ModPos | exact oneLtU32Mod
theorem wGeULtU32 (a b : Nat) : wGeU a b < u32Mod := by
  unfold wGeU; cases Nat.ble b a <;> first | exact u32ModPos | exact oneLtU32Mod

theorem wEqIff (a b : Nat) : wEq a b = 1 ↔ a = b := by
  unfold wEq
  cases h : natEq a b with
  | true => exact ⟨fun _ => natEqSound h, fun _ => rfl⟩
  | false => exact ⟨fun h1 => Nat.noConfusion h1, fun hEq => by
      have hT : natEq a b = true := hEq ▸ natEqRefl a
      rw [h] at hT
      exact Bool.noConfusion hT⟩

theorem wNeIff (a b : Nat) : wNe a b = 1 ↔ a ≠ b := by
  unfold wNe
  cases h : natEq a b with
  | true => exact ⟨fun h1 => Nat.noConfusion h1, fun hNe => absurd (natEqSound h) hNe⟩
  | false => exact ⟨fun _ => natEqFalseIff.mp h, fun _ => rfl⟩

theorem wEqzIff (a : Nat) : wEqz a = 1 ↔ a = 0 := wEqIff a 0
theorem wLtUIff (a b : Nat) : wLtU a b = 1 ↔ a < b := by
  unfold wLtU
  cases h : Nat.blt a b with
  | true => exact ⟨fun _ => natBltTrueIff.mp h, fun _ => rfl⟩
  | false => exact ⟨fun h1 => Nat.noConfusion h1, fun hLt => absurd hLt (Nat.not_lt_of_le (natBltFalseIff.mp h))⟩

theorem wGtUIff (a b : Nat) : wGtU a b = 1 ↔ b < a := wLtUIff b a

theorem wLeUIff (a b : Nat) : wLeU a b = 1 ↔ a ≤ b := by
  unfold wLeU
  cases h : Nat.ble a b with
  | true => exact ⟨fun _ => (natBleTrueIff a b).mp h, fun _ => rfl⟩
  | false => exact ⟨fun h1 => Nat.noConfusion h1, fun hLe => absurd hLe (Nat.not_le_of_gt ((natBleFalseIff a b).mp h))⟩

theorem wGeUIff (a b : Nat) : wGeU a b = 1 ↔ b ≤ a := wLeUIff b a

theorem wEqEqNatEq (a b : Nat) : Nat.blt 0 (wEq a b) = natEq a b := by
  unfold wEq
  cases natEq a b <;> rfl

theorem wNeEqNotNatEq (a b : Nat) : Nat.blt 0 (wNe a b) = !(natEq a b) := by
  unfold wNe
  cases natEq a b <;> rfl

theorem wEqzEqNatEqZero (a : Nat) : Nat.blt 0 (wEqz a) = natEq a 0 :=
  wEqEqNatEq a 0

theorem wLtUEqBlt (a b : Nat) : Nat.blt 0 (wLtU a b) = Nat.blt a b := by
  unfold wLtU
  cases Nat.blt a b <;> rfl

theorem wGtUEqBlt (a b : Nat) : Nat.blt 0 (wGtU a b) = Nat.blt b a :=
  wLtUEqBlt b a

theorem wLeUEqBle (a b : Nat) : Nat.blt 0 (wLeU a b) = Nat.ble a b := by
  unfold wLeU
  cases Nat.ble a b <;> rfl

theorem wGeUEqBle (a b : Nat) : Nat.blt 0 (wGeU a b) = Nat.ble b a :=
  wLeUEqBle b a

theorem wNeBitAnd64Pow2 {a i : Nat} (hi : i < 64) :
    wNe (bitAnd64 a (pow2 i)) 0 = cond (bitAt a i) 1 0 := by
  rw [bitAnd64Pow2 hi]
  cases bitAt a i with
  | false => rfl
  | true =>
    dsimp only [cond]
    have hPos : 0 < pow2 i := pow2Pos i
    have hNe : natEq (pow2 i) 0 = false := natEqFalseIff.mpr (Nat.ne_of_gt hPos)
    unfold wNe
    rw [hNe]
    rfl

theorem wEqzBitAnd64Pow2 {a i : Nat} (hi : i < 64) :
    wEqz (bitAnd64 a (pow2 i)) = cond (bitAt a i) 0 1 := by
  rw [bitAnd64Pow2 hi]
  cases bitAt a i with
  | false => rfl
  | true =>
    dsimp only [cond]
    have hPos : 0 < pow2 i := pow2Pos i
    have hNe : natEq (pow2 i) 0 = false := natEqFalseIff.mpr (Nat.ne_of_gt hPos)
    unfold wEqz
    rw [hNe]
    rfl

theorem bltZeroBitAnd64Pow2 {a i : Nat} (hi : i < 64) :
    Nat.blt 0 (bitAnd64 a (pow2 i)) = bitAt a i := by
  rw [bitAnd64Pow2 hi]
  cases bitAt a i with
  | false => rfl
  | true => exact natBltTrueIff.mpr (pow2Pos i)

theorem bitAnd64NeZeroIff (a b : Nat) :
    bitAnd64 a b ≠ 0 ↔ ∃ i, i < 64 ∧ bitAt a i = true ∧ bitAt b i = true := by
  constructor
  · intro hNe
    cases hAll : masksDisjointBits 64 a b with
    | true =>
      have hZ : bitAnd64 a b = 0 := by
        apply bitAtExtensionality 64 (bitAnd64 a b) 0 (bitAnd64Lt a b) u64ModPos
        intro i hi
        unfold bitAnd64
        rw [bitAtBitAndN 64 a b i hi, bitAtZeroFalseW i]
        have hDisj := masksDisjointBitsSound 64 a b i hAll hi
        cases ha : bitAt a i with
        | false => rfl
        | true =>
          cases hb : bitAt b i with
          | false => rfl
          | true => exact absurd ⟨ha, hb⟩ hDisj
      exact absurd hZ hNe
    | false =>
      have aux : ∀ k x y : Nat, masksDisjointBits k x y = false →
          ∃ i, i < k ∧ bitAt x i = true ∧ bitAt y i = true := by
        intro k
        induction k with
        | zero => intro _ _ h; cases h
        | succ k ih =>
          intro x y h
          unfold masksDisjointBits at h
          cases hx : Nat.beq (x % 2) 1 with
          | false =>
            rw [hx] at h
            obtain ⟨i, hi, hxi, hyi⟩ := ih (x / 2) (y / 2) h
            exact ⟨i + 1, Nat.succ_lt_succ hi, hxi, hyi⟩
          | true =>
            cases hy : Nat.beq (y % 2) 1 with
            | false =>
              rw [hx, hy] at h
              obtain ⟨i, hi, hxi, hyi⟩ := ih (x / 2) (y / 2) h
              exact ⟨i + 1, Nat.succ_lt_succ hi, hxi, hyi⟩
            | true =>
              exact ⟨0, Nat.zero_lt_succ k, hx, hy⟩
      exact aux 64 a b hAll
  · intro ⟨i, hi, ha, hb⟩ hZ
    have hBit : bitAt (bitAnd64 a b) i = true := by
      unfold bitAnd64
      rw [bitAtBitAndN 64 a b i hi, ha, hb]
      rfl
    rw [hZ, bitAtZeroFalseW i] at hBit
    exact Bool.noConfusion hBit

theorem bitAnd64PosBoolIff (a b : Nat) :
    Nat.blt 0 (bitAnd64 a b) = !(masksDisjointBits 64 a b) := by
  cases hD : masksDisjointBits 64 a b with
  | true =>
    have hZ : bitAnd64 a b = 0 := by
      apply bitAtExtensionality 64 (bitAnd64 a b) 0 (bitAnd64Lt a b) u64ModPos
      intro i hi
      unfold bitAnd64
      rw [bitAtBitAndN 64 a b i hi, bitAtZeroFalseW i]
      have hDisj := masksDisjointBitsSound 64 a b i hD hi
      cases ha : bitAt a i <;> cases hb : bitAt b i
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨ha, hb⟩ hDisj
    rw [hZ]
    rfl
  | false =>
    have hNe : bitAnd64 a b ≠ 0 := by
      intro hZ
      have aux : ∀ k x y : Nat, masksDisjointBits k x y = false →
          ∃ i, i < k ∧ bitAt x i = true ∧ bitAt y i = true := by
        intro k
        induction k with
        | zero => intro _ _ h; cases h
        | succ k ih =>
          intro x y h
          unfold masksDisjointBits at h
          cases hx : Nat.beq (x % 2) 1 with
          | false =>
            rw [hx] at h
            obtain ⟨i, hi, hxi, hyi⟩ := ih (x / 2) (y / 2) h
            exact ⟨i + 1, Nat.succ_lt_succ hi, hxi, hyi⟩
          | true =>
            cases hy : Nat.beq (y % 2) 1 with
            | false =>
              rw [hx, hy] at h
              obtain ⟨i, hi, hxi, hyi⟩ := ih (x / 2) (y / 2) h
              exact ⟨i + 1, Nat.succ_lt_succ hi, hxi, hyi⟩
            | true =>
              exact ⟨0, Nat.zero_lt_succ k, hx, hy⟩
      obtain ⟨i, hi, ha, hb⟩ := aux 64 a b hD
      have hBit : bitAt (bitAnd64 a b) i = true := by
        unfold bitAnd64
        rw [bitAtBitAndN 64 a b i hi, ha, hb]
        rfl
      rw [hZ, bitAtZeroFalseW i] at hBit
      exact Bool.noConfusion hBit
    cases hV : bitAnd64 a b with
    | zero => exact absurd hV hNe
    | succ k => exact natBltTrueIff.mpr (Nat.zero_lt_succ k)


end Dao.Alignment.Runtime.BitArithmetic
