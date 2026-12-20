import Dao.Core.Kernel.Arithmetic
import Dao.Alignment.VerdictKernel

set_option autoImplicit false
set_option genInjectivity false

/-!
# Verified Zero-Float WASM 1.0 Core AST, Operational Semantics & Binary Encoder (`Dao.Alignment.WasmCore`)

Strict `#[]` zero-axiom (`Init` + `Dao.Core.Kernel.Arithmetic` + `Dao.Alignment.VerdictKernel` ONLY)
formalization of the integer-only WASM 1.0 subset used by `Dao.Alignment.VerifiedVerdictWasm`:

1. **Pure `Nat` u64/u32 Modular & Bitwise Bridge**: connects WASM `i64.and`/`i64.or`/`i64.shl`/
   `i64.eq`/`i64.ne`/`i64.lt_u`/`i64.gt_u`/`i64.le_u`/`i64.ge_u`/`i64.eqz` directly to
   `VerdictKernel.bitAnd64`, `VerdictKernel.bitOr64`, `VerdictKernel.bitSet`, `Refinement.bitAt`,
   and `VerdictKernel.natEq`.
2. **`WInstr` AST**: exact WASM 1.0 integer (`i32`/`i64`), local, byte-addressed linear-memory
   (`i32.load`, `i64.load`, `i32.store`, `i64.store`), and structured control (`block`, `loop`,
   `ifElse`, `br`, `brIf`, `ret`, `call`), with ZERO float types and ZERO float opcodes by
   construction.
3. **Fuel-Indexed Operational Semantics**: `execInstrs`, `execFunc`, `execModule` over
   `(stack, locals, linearMem)` with little-endian `loadU64LE`/`storeU64LE` and
   `loadU32LE`/`storeU32LE` roundtrip/disjointness lemmas and structural compositionality lemmas
   (`execInstrsAppend`, `execIfElseTrue`, `execIfElseFalse`, `execLoopUnroll`, `execCall`,
   `execLocalGet`, `execLocalSet`).
4. **Exact WASM 1.0 Binary Encoder & Decoder**: `encodeModule : WModule → List Nat` (magic
   `\0asm\1\0\0\0`, Type/Function/Memory/Export/Code sections, exact ULEB128/SLEB128) paired with
   byte-level structural proofs of zero imports (no section id `2`), zero float opcodes
   (`0x43`, `0x44`, `0x5B..0x66`, `0x8B..0xA6`, `0xA8..0xBF`, plus `0x2A`, `0x2B`, `0x38`, `0x39`,
   `0xFC..0xFE`), `scanWasmZeroFloat`, and full structural `decodeModule (encodeModule m) = some m`
   roundtrip.
-/

namespace Dao.Alignment.WasmCore

open Dao.Core.Kernel.Arithmetic
open Dao.Alignment.Refinement
open Dao.Alignment.VerdictKernel

/-! ## 1. Pure `Nat` u32 / u64 Modular & Bitwise Algebra (`#[]` Zero-Axiom) -/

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

/-! ## 2. WASM 1.0 Integer-Only AST (`WValType`, `WInstr`, `WModule`) -/

inductive WValType where
  | i32
  | i64

inductive WBlockType where
  | empty
  | val (t : WValType)

structure WFuncType where
  params : List WValType
  results : List WValType

inductive WInstr where
  | unreachable
  | nop
  | block (bt : WBlockType) (body : List WInstr)
  | loop (bt : WBlockType) (body : List WInstr)
  | ifElse (bt : WBlockType) (thenBody : List WInstr) (elseBody : List WInstr)
  | br (depth : Nat)
  | brIf (depth : Nat)
  | ret
  | call (funcIdx : Nat)
  | drop
  | select
  | localGet (idx : Nat)
  | localSet (idx : Nat)
  | localTee (idx : Nat)
  | i32Load (offset : Nat)
  | i64Load (offset : Nat)
  | i32Store (offset : Nat)
  | i64Store (offset : Nat)
  | i32Const (val : Nat)
  | i64Const (val : Nat)
  | i32Eqz
  | i32Eq
  | i32Ne
  | i32LtU
  | i32GtU
  | i32LeU
  | i32GeU
  | i32Add
  | i32Sub
  | i32Mul
  | i32And
  | i32Or
  | i32Xor
  | i32Shl
  | i32ShrU
  | i64Eqz
  | i64Eq
  | i64Ne
  | i64LtU
  | i64GtU
  | i64LeU
  | i64GeU
  | i64Add
  | i64Sub
  | i64Mul
  | i64DivU
  | i64RemU
  | i64And
  | i64Or
  | i64Xor
  | i64Shl
  | i64ShrU
  | i32WrapI64

structure WFunc where
  typeIdx : Nat
  locals : List WValType
  body : List WInstr

inductive WExportDesc where
  | func (idx : Nat)
  | memory (idx : Nat)

structure WExport where
  name : List Nat
  desc : WExportDesc

structure WModule where
  types : List WFuncType
  funcs : List WFunc
  memMinPages : Nat
  memMaxPages : Option Nat
  exports : List WExport

/-! ## 3. Byte-Addressed Linear Memory & Fuel-Indexed Operational Semantics -/

inductive WVal where
  | i32 (v : Nat)
  | i64 (v : Nat)

def wValDefault : WValType → WVal
  | .i32 => .i32 0
  | .i64 => .i64 0

def wValMatchesType : WVal → WValType → Bool
  | .i32 _, .i32 => true
  | .i32 _, .i64 => false
  | .i64 _, .i32 => false
  | .i64 _, .i64 => true

structure WMem where
  pages : Nat
  bytes : Nat → Nat

def initMem (pages : Nat) : WMem :=
  { pages := pages, bytes := fun _ => 0 }

def memByteSize (m : WMem) : Nat := m.pages * pageBytes

def storeByte (m : WMem) (addr val : Nat) : WMem :=
  { pages := m.pages, bytes := fun i => cond (natEq i addr) (val % 256) (m.bytes i) }

def storeBytesLE (m : WMem) (addr val : Nat) : Nat → WMem
  | 0 => m
  | k + 1 => storeByte (storeBytesLE m (addr + 1) (val / 256) k) addr (val % 256)

def loadBytesLE (m : WMem) (addr : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => (m.bytes addr % 256) + 256 * loadBytesLE m (addr + 1) k

def loadU32LE (m : WMem) (addr : Nat) : Option Nat :=
  cond (Nat.ble (addr + 4) (memByteSize m)) (some (loadBytesLE m addr 4)) none

def storeU32LE (m : WMem) (addr val : Nat) : Option WMem :=
  cond (Nat.ble (addr + 4) (memByteSize m)) (some (storeBytesLE m addr val 4)) none

def loadU64LE (m : WMem) (addr : Nat) : Option Nat :=
  cond (Nat.ble (addr + 8) (memByteSize m)) (some (loadBytesLE m addr 8)) none

def storeU64LE (m : WMem) (addr val : Nat) : Option WMem :=
  cond (Nat.ble (addr + 8) (memByteSize m)) (some (storeBytesLE m addr val 8)) none

theorem storeBytesLEPages (m : WMem) (addr val : Nat) :
    ∀ k : Nat, (storeBytesLE m addr val k).pages = m.pages
  | 0 => rfl
  | k + 1 => storeBytesLEPages m (addr + 1) (val / 256) k

theorem storeU32LEPages {m m' : WMem} {addr val : Nat}
    (h : storeU32LE m addr val = some m') : m'.pages = m.pages := by
  unfold storeU32LE at h
  cases hB : Nat.ble (addr + 4) (memByteSize m) with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h
    dsimp only [cond] at h
    injection h with hEq
    rw [← hEq]
    exact storeBytesLEPages m addr val 4

theorem storeU64LEPages {m m' : WMem} {addr val : Nat}
    (h : storeU64LE m addr val = some m') : m'.pages = m.pages := by
  unfold storeU64LE at h
  cases hB : Nat.ble (addr + 8) (memByteSize m) with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h
    dsimp only [cond] at h
    injection h with hEq
    rw [← hEq]
    exact storeBytesLEPages m addr val 8

theorem loadBytesLELt : ∀ (k : Nat) (m : WMem) (addr : Nat),
    loadBytesLE m addr k < pow2 (8 * k)
  | 0, _, _ => Nat.zero_lt_succ 0
  | k + 1, m, addr => by
    unfold loadBytesLE
    have hByte : m.bytes addr % 256 < 256 := Nat.mod_lt _ (Nat.zero_lt_succ 255)
    have hTail := loadBytesLELt k m (addr + 1)
    have hPow : pow2 (8 * (k + 1)) = 256 * pow2 (8 * k) := by
      rw [Nat.mul_add 8 k 1, Nat.mul_one, pow2Add (8 * k) 8, pow2Of8, Nat.mul_comm]
    rw [hPow]
    have hTailLe : 256 * (loadBytesLE m (addr + 1) k + 1) ≤ 256 * pow2 (8 * k) :=
      Nat.mul_le_mul_left 256 hTail
    have hAdd : (m.bytes addr % 256) + 256 * loadBytesLE m (addr + 1) k <
        256 * loadBytesLE m (addr + 1) k + 256 := by
      rw [Nat.add_comm]
      exact Nat.add_lt_add_left hByte _
    have hMulStep : 256 * loadBytesLE m (addr + 1) k + 256 =
        256 * (loadBytesLE m (addr + 1) k + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    exact Nat.lt_of_lt_of_le hAdd (hMulStep ▸ hTailLe)

theorem loadU32LELt {m : WMem} {addr v : Nat} (h : loadU32LE m addr = some v) : v < u32Mod := by
  unfold loadU32LE at h
  cases hB : Nat.ble (addr + 4) (memByteSize m) with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h; dsimp only [cond] at h
    injection h with hEq
    rw [← hEq, ← pow2Of32]
    exact loadBytesLELt 4 m addr

theorem loadU64LELt {m : WMem} {addr v : Nat} (h : loadU64LE m addr = some v) : v < u64Mod := by
  unfold loadU64LE at h
  cases hB : Nat.ble (addr + 8) (memByteSize m) with
  | false => rw [hB] at h; cases h
  | true =>
    rw [hB] at h; dsimp only [cond] at h
    injection h with hEq
    rw [← hEq, ← pow2Of64]
    exact loadBytesLELt 8 m addr

private theorem storeBytesLEOutLeft : ∀ (k : Nat) (m : WMem) (addr1 val addr2 : Nat),
    addr2 < addr1 → (storeBytesLE m addr1 val k).bytes addr2 = m.bytes addr2
  | 0, _, _, _, _, _ => rfl
  | k + 1, m, addr1, val, addr2, hLt => by
    unfold storeBytesLE storeByte
    dsimp only
    have hNe : natEq addr2 addr1 = false := natEqFalseIff.mpr (Nat.ne_of_lt hLt)
    rw [hNe]
    dsimp only [cond]
    exact storeBytesLEOutLeft k m (addr1 + 1) (val / 256) addr2 (Nat.lt_trans hLt (Nat.lt_succ_self addr1))

private theorem storeBytesLEOutRight : ∀ (k : Nat) (m : WMem) (addr1 val addr2 : Nat),
    addr1 + k ≤ addr2 → (storeBytesLE m addr1 val k).bytes addr2 = m.bytes addr2
  | 0, _, _, _, _, _ => rfl
  | k + 1, m, addr1, val, addr2, hGe => by
    unfold storeBytesLE storeByte
    dsimp only
    have hLt : addr1 < addr2 := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ k)) hGe
    have hNe : natEq addr2 addr1 = false := natEqFalseIff.mpr (Nat.ne_of_gt hLt)
    rw [hNe]
    dsimp only [cond]
    have hGe' : (addr1 + 1) + k ≤ addr2 := by
      rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
      exact hGe
    exact storeBytesLEOutRight k m (addr1 + 1) (val / 256) addr2 hGe'

private theorem loadBytesLECongr (k : Nat) (m1 m2 : WMem) (addr : Nat)
    (hSame : ∀ j, j < k → m1.bytes (addr + j) = m2.bytes (addr + j)) :
    loadBytesLE m1 addr k = loadBytesLE m2 addr k := by
  induction k generalizing addr with
  | zero => rfl
  | succ k ih =>
    unfold loadBytesLE
    have hHead := hSame 0 (Nat.zero_lt_succ k)
    rw [Nat.add_zero] at hHead
    have hTail := ih (addr + 1) (fun j hj => by
      have hj' := hSame (j + 1) (Nat.succ_lt_succ hj)
      have hIdx : addr + (j + 1) = (addr + 1) + j := by
        rw [Nat.add_comm j 1, ← Nat.add_assoc addr 1 j]
      rw [hIdx] at hj'
      exact hj')
    rw [hHead, hTail]

theorem loadBytesLEStoreBytesLESelf : ∀ (k : Nat) (m : WMem) (addr val : Nat),
    loadBytesLE (storeBytesLE m addr val k) addr k = val % pow2 (8 * k)
  | 0, _, _, val => by
    change 0 = val % 1
    exact (Nat.mod_one val).symm
  | k + 1, m, addr, val => by
    unfold loadBytesLE
    have hByteAt : (storeBytesLE m addr val (k + 1)).bytes addr = val % 256 := by
      unfold storeBytesLE storeByte
      dsimp only
      rw [natEqRefl addr]
      dsimp only [cond]
      exact modEqSelfOfLt (Nat.zero_lt_succ 255) (Nat.mod_lt val (Nat.zero_lt_succ 255))
    have hByteMod : (storeBytesLE m addr val (k + 1)).bytes addr % 256 = val % 256 := by
      rw [hByteAt]
      exact modEqSelfOfLt (Nat.zero_lt_succ 255) (Nat.mod_lt val (Nat.zero_lt_succ 255))
    have hTailSame : loadBytesLE (storeBytesLE m addr val (k + 1)) (addr + 1) k =
        loadBytesLE (storeBytesLE m (addr + 1) (val / 256) k) (addr + 1) k := by
      apply loadBytesLECongr k
      intro j _
      have hLt : addr < (addr + 1) + j :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self addr) (Nat.le_add_right (addr + 1) j)
      have hNe : natEq ((addr + 1) + j) addr = false := natEqFalseIff.mpr (Nat.ne_of_gt hLt)
      change cond (natEq ((addr + 1) + j) addr) (val % 256 % 256)
        ((storeBytesLE m (addr + 1) (val / 256) k).bytes ((addr + 1) + j)) =
        (storeBytesLE m (addr + 1) (val / 256) k).bytes ((addr + 1) + j)
      rw [hNe]
      rfl
    rw [hByteMod, hTailSame, loadBytesLEStoreBytesLESelf k m (addr + 1) (val / 256)]
    have h256Pos : 0 < 256 := Nat.zero_lt_succ 255
    have hPowPos := pow2Pos (8 * k)
    have hDecompVal := divModDecomp h256Pos val
    have hDecompDiv := divModDecomp hPowPos (val / 256)
    have hPowEq : pow2 (8 * (k + 1)) = 256 * pow2 (8 * k) := by
      rw [Nat.mul_add 8 k 1, Nat.mul_one, pow2Add (8 * k) 8, pow2Of8, Nat.mul_comm]
    have hMulPos : 0 < 256 * pow2 (8 * k) := by
      have hS := Nat.mul_le_mul_left 256 hPowPos
      rw [Nat.mul_one] at hS
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 255) hS
    have hValEq : val = (256 * pow2 (8 * k)) * ((val / 256) / pow2 (8 * k)) +
        (val % 256 + 256 * ((val / 256) % pow2 (8 * k))) := by
      calc val = (val / 256) * 256 + val % 256 := hDecompVal.1
        _ = 256 * (val / 256) + val % 256 := by rw [Nat.mul_comm (val / 256) 256]
        _ = 256 * (((val / 256) / pow2 (8 * k)) * pow2 (8 * k) + (val / 256) % pow2 (8 * k)) + val % 256 := by
          rw [← hDecompDiv.1]
        _ = 256 * (((val / 256) / pow2 (8 * k)) * pow2 (8 * k)) + 256 * ((val / 256) % pow2 (8 * k)) + val % 256 := by
          rw [Nat.mul_add]
        _ = (256 * pow2 (8 * k)) * ((val / 256) / pow2 (8 * k)) + (val % 256 + 256 * ((val / 256) % pow2 (8 * k))) := by
          rw [Nat.add_assoc, ← mulAssocNat, Nat.mul_comm 256 ((val / 256) / pow2 (8 * k)), mulAssocNat,
              Nat.mul_comm ((val / 256) / pow2 (8 * k)) (256 * pow2 (8 * k)),
              Nat.add_comm (256 * ((val / 256) % pow2 (8 * k))) (val % 256)]
    have hRemLt : val % 256 + 256 * ((val / 256) % pow2 (8 * k)) < 256 * pow2 (8 * k) := by
      have hS : 256 * ((val / 256) % pow2 (8 * k) + 1) ≤ 256 * pow2 (8 * k) :=
        Nat.mul_le_mul_left 256 hDecompDiv.2
      have hStep : 256 * ((val / 256) % pow2 (8 * k)) + 256 =
          256 * ((val / 256) % pow2 (8 * k) + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      have hAdd : val % 256 + 256 * ((val / 256) % pow2 (8 * k)) <
          256 * ((val / 256) % pow2 (8 * k)) + 256 := by
        rw [Nat.add_comm (val % 256)]
        exact Nat.add_lt_add_left hDecompVal.2 _
      exact Nat.lt_of_lt_of_le hAdd (hStep ▸ hS)
    rw [hPowEq]
    exact ((congrArg (· % (256 * pow2 (8 * k))) hValEq).trans
      (modMulAddOfLt hMulPos hRemLt ((val / 256) / pow2 (8 * k)))).symm

theorem loadBytesLEStoreBytesLEDisjoint (k1 k2 : Nat) (m : WMem) (addr1 val addr2 : Nat)
    (hDisj : addr1 + k1 ≤ addr2 ∨ addr2 + k2 ≤ addr1) :
    loadBytesLE (storeBytesLE m addr1 val k1) addr2 k2 = loadBytesLE m addr2 k2 := by
  apply loadBytesLECongr k2
  intro j hj
  cases hDisj with
  | inl h1 =>
    exact storeBytesLEOutRight k1 m addr1 val (addr2 + j) (Nat.le_trans h1 (Nat.le_add_right addr2 j))
  | inr h2 =>
    have hLt : addr2 + j < addr1 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj addr2) h2
    exact storeBytesLEOutLeft k1 m addr1 val (addr2 + j) hLt

theorem loadU64LEStoreU64LESelf {m m' : WMem} {addr val : Nat}
    (hStore : storeU64LE m addr val = some m') :
    loadU64LE m' addr = some (i64Mask val) := by
  unfold storeU64LE at hStore
  cases hB : Nat.ble (addr + 8) (memByteSize m) with
  | false => rw [hB] at hStore; cases hStore
  | true =>
    rw [hB] at hStore; dsimp only [cond] at hStore
    injection hStore with hEq
    subst hEq
    have hSize : memByteSize (storeBytesLE m addr val 8) = memByteSize m := by
      unfold memByteSize
      rw [storeBytesLEPages]
    unfold loadU64LE
    rw [hSize, hB]
    dsimp only [cond]
    rw [loadBytesLEStoreBytesLESelf 8 m addr val]
    rfl

theorem loadU32LEStoreU32LESelf {m m' : WMem} {addr val : Nat}
    (hStore : storeU32LE m addr val = some m') :
    loadU32LE m' addr = some (i32Mask val) := by
  unfold storeU32LE at hStore
  cases hB : Nat.ble (addr + 4) (memByteSize m) with
  | false => rw [hB] at hStore; cases hStore
  | true =>
    rw [hB] at hStore; dsimp only [cond] at hStore
    injection hStore with hEq
    subst hEq
    have hSize : memByteSize (storeBytesLE m addr val 4) = memByteSize m := by
      unfold memByteSize
      rw [storeBytesLEPages]
    unfold loadU32LE
    rw [hSize, hB]
    dsimp only [cond]
    rw [loadBytesLEStoreBytesLESelf 4 m addr val]
    rfl

theorem loadU64LEStoreU64LEDisjoint {m m' : WMem} {addr1 val addr2 : Nat}
    (hStore : storeU64LE m addr1 val = some m')
    (hDisj : addr1 + 8 ≤ addr2 ∨ addr2 + 8 ≤ addr1) :
    loadU64LE m' addr2 = loadU64LE m addr2 := by
  unfold storeU64LE at hStore
  cases hB : Nat.ble (addr1 + 8) (memByteSize m) with
  | false => rw [hB] at hStore; cases hStore
  | true =>
    rw [hB] at hStore; dsimp only [cond] at hStore
    injection hStore with hEq
    subst hEq
    have hSize : memByteSize (storeBytesLE m addr1 val 8) = memByteSize m := by
      unfold memByteSize
      rw [storeBytesLEPages]
    unfold loadU64LE
    rw [hSize]
    cases Nat.ble (addr2 + 8) (memByteSize m) with
    | false => rfl
    | true =>
      dsimp only [cond]
      rw [loadBytesLEStoreBytesLEDisjoint 8 8 m addr1 val addr2 hDisj]

theorem loadU32LEStoreU32LEDisjoint {m m' : WMem} {addr1 val addr2 : Nat}
    (hStore : storeU32LE m addr1 val = some m')
    (hDisj : addr1 + 4 ≤ addr2 ∨ addr2 + 4 ≤ addr1) :
    loadU32LE m' addr2 = loadU32LE m addr2 := by
  unfold storeU32LE at hStore
  cases hB : Nat.ble (addr1 + 4) (memByteSize m) with
  | false => rw [hB] at hStore; cases hStore
  | true =>
    rw [hB] at hStore; dsimp only [cond] at hStore
    injection hStore with hEq
    subst hEq
    have hSize : memByteSize (storeBytesLE m addr1 val 4) = memByteSize m := by
      unfold memByteSize
      rw [storeBytesLEPages]
    unfold loadU32LE
    rw [hSize]
    cases Nat.ble (addr2 + 4) (memByteSize m) with
    | false => rfl
    | true =>
      dsimp only [cond]
      rw [loadBytesLEStoreBytesLEDisjoint 4 4 m addr1 val addr2 hDisj]

theorem storeU64LEBounds {m : WMem} {addr val : Nat}
    (h : addr + 8 ≤ memByteSize m) :
    storeU64LE m addr val = some (storeBytesLE m addr val 8) := by
  unfold storeU64LE
  rw [(natBleTrueIff (addr + 8) (memByteSize m)).mpr h]
  rfl

theorem storeU32LEBounds {m : WMem} {addr val : Nat}
    (h : addr + 4 ≤ memByteSize m) :
    storeU32LE m addr val = some (storeBytesLE m addr val 4) := by
  unfold storeU32LE
  rw [(natBleTrueIff (addr + 4) (memByteSize m)).mpr h]
  rfl

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => listGetOpt xs i

def listSet {α : Type} : List α → Nat → α → Option (List α)
  | [], _, _ => none
  | _ :: xs, 0, v => some (v :: xs)
  | x :: xs, i + 1, v =>
    match listSet xs i v with
    | some xs' => some (x :: xs')
    | none => none

theorem listGetOptSetSelf {α : Type} : ∀ (xs xs' : List α) (i : Nat) (v : α),
    listSet xs i v = some xs' → listGetOpt xs' i = some v
  | [], _, _, _, h => by cases h
  | _ :: xs, xs', 0, v, h => by
    unfold listSet at h
    injection h with hEq
    rw [← hEq]
    rfl
  | x :: xs, xs', i + 1, v, h => by
    unfold listSet at h
    cases hRec : listSet xs i v with
    | none => rw [hRec] at h; cases h
    | some rest =>
      rw [hRec] at h
      injection h with hEq
      rw [← hEq]
      exact listGetOptSetSelf xs rest i v hRec

theorem listGetOptSetNe {α : Type} : ∀ (xs xs' : List α) (i j : Nat) (v : α),
    listSet xs i v = some xs' → j ≠ i → listGetOpt xs' j = listGetOpt xs j
  | [], _, _, _, _, h, _ => by cases h
  | _ :: xs, xs', 0, 0, _, _, hNe => absurd rfl hNe
  | _ :: xs, xs', 0, j + 1, v, h, _ => by
    unfold listSet at h
    injection h with hEq
    rw [← hEq]
    rfl
  | x :: xs, xs', i + 1, 0, v, h, _ => by
    unfold listSet at h
    cases hRec : listSet xs i v with
    | none => rw [hRec] at h; cases h
    | some rest =>
      rw [hRec] at h
      injection h with hEq
      rw [← hEq]
      rfl
  | x :: xs, xs', i + 1, j + 1, v, h, hNe => by
    unfold listSet at h
    cases hRec : listSet xs i v with
    | none => rw [hRec] at h; cases h
    | some rest =>
      rw [hRec] at h
      injection h with hEq
      rw [← hEq]
      exact listGetOptSetNe xs rest i j v hRec (fun hEq' => hNe (hEq' ▸ rfl))

structure WState where
  stack : List WVal
  locals : List WVal
  mem : WMem

inductive WStepResult where
  | normal (st : WState)
  | branch (depth : Nat) (st : WState)
  | ret (st : WState)
  | trap
  | outOfFuel

inductive WExecResult where
  | ok (vals : List WVal) (mem : WMem)
  | trap
  | outOfFuel

private def popArgsRev : List WValType → List WVal → List WVal → Option (List WVal × List WVal)
  | [] => fun stack acc => some (acc, stack)
  | t :: ts => fun stack acc =>
    match stack with
    | [] => none
    | v :: rest => cond (wValMatchesType v t) (popArgsRev ts rest (v :: acc)) none

private def popArgs (types : List WValType) (stack : List WVal) : Option (List WVal × List WVal) :=
  popArgsRev types.reverse stack []

private def pushValsRev : List WVal → List WVal → List WVal
  | [], stack => stack
  | v :: vs, stack => pushValsRev vs (v :: stack)

private def unwindBlockStack (bt : WBlockType) (entryStack targetStack : List WVal) : Option (List WVal) :=
  match bt with
  | .empty => some entryStack
  | .val t =>
    match targetStack with
    | v :: _ => cond (wValMatchesType v t) (some (v :: entryStack)) none
    | [] => none

private def handleBlockResult (bt : WBlockType) (entryStack : List WVal) : WStepResult → WStepResult
  | .normal st => .normal st
  | .branch d st =>
    match d with
    | 0 =>
      match unwindBlockStack bt entryStack st.stack with
      | some s => .normal { stack := s, locals := st.locals, mem := st.mem }
      | none => .trap
    | d' + 1 => .branch d' st
  | .ret st => .ret st
  | .trap => .trap
  | .outOfFuel => .outOfFuel

private def popI32 : List WVal → Option (Nat × List WVal)
  | [] => none
  | v :: rest =>
    match v with
    | .i32 n => some (n, rest)
    | .i64 _ => none

private def popI64 : List WVal → Option (Nat × List WVal)
  | [] => none
  | v :: rest =>
    match v with
    | .i64 n => some (n, rest)
    | .i32 _ => none

private def popAny : List WVal → Option (WVal × List WVal)
  | [] => none
  | v :: rest => some (v, rest)

private def execI32Bin (st : WState) (f : Nat → Nat → Nat) : WStepResult :=
  match popI32 st.stack with
  | none => .trap
  | some (rhs, rest1) =>
    match popI32 rest1 with
    | none => .trap
    | some (lhs, rest) =>
      .normal { stack := .i32 (i32Mask (f (i32Mask lhs) (i32Mask rhs))) :: rest, locals := st.locals, mem := st.mem }

private def execI64Bin (st : WState) (f : Nat → Nat → Nat) : WStepResult :=
  match popI64 st.stack with
  | none => .trap
  | some (rhs, rest1) =>
    match popI64 rest1 with
    | none => .trap
    | some (lhs, rest) =>
      .normal { stack := .i64 (i64Mask (f (i64Mask lhs) (i64Mask rhs))) :: rest, locals := st.locals, mem := st.mem }

private def execI64Cmp (st : WState) (f : Nat → Nat → Nat) : WStepResult :=
  match popI64 st.stack with
  | none => .trap
  | some (rhs, rest1) =>
    match popI64 rest1 with
    | none => .trap
    | some (lhs, rest) =>
      .normal { stack := .i32 (f (i64Mask lhs) (i64Mask rhs)) :: rest, locals := st.locals, mem := st.mem }

mutual
  def execInstrAux (mod : WModule) (runNextFuel : WState → List WInstr → WStepResult) :
      WInstr → WState → WStepResult
    | .unreachable => fun _ => .trap
    | .nop => fun st => .normal st
    | .block bt body => fun st =>
      handleBlockResult bt st.stack (execInstrsAux mod runNextFuel st body)
    | .loop bt body => fun st =>
      match runNextFuel st body with
      | .normal st' => .normal st'
      | .branch d st' =>
        match d with
        | 0 => runNextFuel { stack := st.stack, locals := st'.locals, mem := st'.mem } [.loop bt body]
        | d' + 1 => .branch d' st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    | .ifElse bt tb eb => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (c, rest) =>
        let entrySt : WState := { stack := rest, locals := st.locals, mem := st.mem }
        let res :=
          cond (natEq (i32Mask c) 0)
            (execInstrsAux mod runNextFuel entrySt eb)
            (execInstrsAux mod runNextFuel entrySt tb)
        handleBlockResult bt rest res
    | .br d => fun st => .branch d st
    | .brIf d => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (c, rest) =>
        let st' : WState := { stack := rest, locals := st.locals, mem := st.mem }
        cond (natEq (i32Mask c) 0) (.normal st') (.branch d st')
    | .ret => fun st => .ret st
    | .call fIdx => fun st =>
      match listGetOpt mod.funcs fIdx with
      | none => .trap
      | some fn =>
        match listGetOpt mod.types fn.typeIdx with
        | none => .trap
        | some ft =>
          match popArgs ft.params st.stack with
          | none => .trap
          | some (args, callerRest) =>
            let calleeLocals := args ++ fn.locals.map wValDefault
            let calleeInit : WState := { stack := [], locals := calleeLocals, mem := st.mem }
            match runNextFuel calleeInit fn.body with
            | .normal resSt =>
              match popArgs ft.results resSt.stack with
              | some (resVals, _) =>
                .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
              | none => .trap
            | .ret resSt =>
              match popArgs ft.results resSt.stack with
              | some (resVals, _) =>
                .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
              | none => .trap
            | .branch d resSt =>
              match d with
              | 0 =>
                match popArgs ft.results resSt.stack with
                | some (resVals, _) =>
                  .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
                | none => .trap
              | _ + 1 => .trap
            | .trap => .trap
            | .outOfFuel => .outOfFuel
    | .drop => fun st =>
      match popAny st.stack with
      | none => .trap
      | some (_, rest) => .normal { stack := rest, locals := st.locals, mem := st.mem }
    | .select => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (c, rest1) =>
        match popAny rest1 with
        | none => .trap
        | some (v2, rest2) =>
          match popAny rest2 with
          | none => .trap
          | some (v1, rest) =>
            let chosen := cond (natEq (i32Mask c) 0) v2 v1
            .normal { stack := chosen :: rest, locals := st.locals, mem := st.mem }
    | .localGet idx => fun st =>
      match listGetOpt st.locals idx with
      | some v => .normal { stack := v :: st.stack, locals := st.locals, mem := st.mem }
      | none => .trap
    | .localSet idx => fun st =>
      match popAny st.stack with
      | none => .trap
      | some (v, rest) =>
        match listSet st.locals idx v with
        | some ls' => .normal { stack := rest, locals := ls', mem := st.mem }
        | none => .trap
    | .localTee idx => fun st =>
      match popAny st.stack with
      | none => .trap
      | some (v, rest) =>
        match listSet st.locals idx v with
        | some ls' => .normal { stack := v :: rest, locals := ls', mem := st.mem }
        | none => .trap
    | .i32Load offset => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (base, rest) =>
        match loadU32LE st.mem (i32Mask base + offset) with
        | some v => .normal { stack := .i32 v :: rest, locals := st.locals, mem := st.mem }
        | none => .trap
    | .i64Load offset => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (base, rest) =>
        match loadU64LE st.mem (i32Mask base + offset) with
        | some v => .normal { stack := .i64 v :: rest, locals := st.locals, mem := st.mem }
        | none => .trap
    | .i32Store offset => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (val, rest1) =>
        match popI32 rest1 with
        | none => .trap
        | some (base, rest) =>
          match storeU32LE st.mem (i32Mask base + offset) (i32Mask val) with
          | some m' => .normal { stack := rest, locals := st.locals, mem := m' }
          | none => .trap
    | .i64Store offset => fun st =>
      match popI64 st.stack with
      | none => .trap
      | some (val, rest1) =>
        match popI32 rest1 with
        | none => .trap
        | some (base, rest) =>
          match storeU64LE st.mem (i32Mask base + offset) (i64Mask val) with
          | some m' => .normal { stack := rest, locals := st.locals, mem := m' }
          | none => .trap
    | .i32Const v => fun st => .normal { stack := .i32 (i32Mask v) :: st.stack, locals := st.locals, mem := st.mem }
    | .i64Const v => fun st => .normal { stack := .i64 (i64Mask v) :: st.stack, locals := st.locals, mem := st.mem }
    | .i32Eqz => fun st =>
      match popI32 st.stack with
      | none => .trap
      | some (a, rest) => .normal { stack := .i32 (wEqz (i32Mask a)) :: rest, locals := st.locals, mem := st.mem }
    | .i32Eq => fun st => execI32Bin st wEq
    | .i32Ne => fun st => execI32Bin st wNe
    | .i32LtU => fun st => execI32Bin st wLtU
    | .i32GtU => fun st => execI32Bin st wGtU
    | .i32LeU => fun st => execI32Bin st wLeU
    | .i32GeU => fun st => execI32Bin st wGeU
    | .i32Add => fun st => execI32Bin st (fun a b => a + b)
    | .i32Sub => fun st => execI32Bin st (fun a b => a + (u32Mod - b))
    | .i32Mul => fun st => execI32Bin st (fun a b => a * b)
    | .i32And => fun st => execI32Bin st bitAnd32
    | .i32Or => fun st => execI32Bin st bitOr32
    | .i32Xor => fun st => execI32Bin st bitXor32
    | .i32Shl => fun st => execI32Bin st wShl32
    | .i32ShrU => fun st => execI32Bin st wShrU32
    | .i64Eqz => fun st =>
      match popI64 st.stack with
      | none => .trap
      | some (a, rest) => .normal { stack := .i32 (wEqz (i64Mask a)) :: rest, locals := st.locals, mem := st.mem }
    | .i64Eq => fun st => execI64Cmp st wEq
    | .i64Ne => fun st => execI64Cmp st wNe
    | .i64LtU => fun st => execI64Cmp st wLtU
    | .i64GtU => fun st => execI64Cmp st wGtU
    | .i64LeU => fun st => execI64Cmp st wLeU
    | .i64GeU => fun st => execI64Cmp st wGeU
    | .i64Add => fun st => execI64Bin st (fun a b => a + b)
    | .i64Sub => fun st => execI64Bin st (fun a b => a + (u64Mod - b))
    | .i64Mul => fun st => execI64Bin st (fun a b => a * b)
    | .i64DivU => fun st =>
      match popI64 st.stack with
      | none => .trap
      | some (rhs, rest1) =>
        match popI64 rest1 with
        | none => .trap
        | some (lhs, rest) =>
          cond (natEq (i64Mask rhs) 0) .trap
            (.normal { stack := .i64 ((i64Mask lhs) / (i64Mask rhs)) :: rest, locals := st.locals, mem := st.mem })
    | .i64RemU => fun st =>
      match popI64 st.stack with
      | none => .trap
      | some (rhs, rest1) =>
        match popI64 rest1 with
        | none => .trap
        | some (lhs, rest) =>
          cond (natEq (i64Mask rhs) 0) .trap
            (.normal { stack := .i64 ((i64Mask lhs) % (i64Mask rhs)) :: rest, locals := st.locals, mem := st.mem })
    | .i64And => fun st => execI64Bin st bitAnd64
    | .i64Or => fun st => execI64Bin st bitOr64
    | .i64Xor => fun st => execI64Bin st bitXor64
    | .i64Shl => fun st => execI64Bin st wShl64
    | .i64ShrU => fun st => execI64Bin st wShrU64
    | .i32WrapI64 => fun st =>
      match popI64 st.stack with
      | none => .trap
      | some (v, rest) => .normal { stack := .i32 (i32Mask v) :: rest, locals := st.locals, mem := st.mem }

  def execInstrsAux (mod : WModule) (runNextFuel : WState → List WInstr → WStepResult)
      (st : WState) : List WInstr → WStepResult
    | [] => .normal st
    | i :: rest =>
      match execInstrAux mod runNextFuel i st with
      | .normal st' => execInstrsAux mod runNextFuel st' rest
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel
end

def execInstrs (mod : WModule) (fuel : Nat) (st : WState) (instrs : List WInstr) : WStepResult :=
  match fuel with
  | 0 => execInstrsAux mod (fun _ _ => .outOfFuel) st instrs
  | f + 1 => execInstrsAux mod (execInstrs mod f) st instrs

def execFunc (mod : WModule) (fuel funcIdx : Nat) (args : List WVal) (mem : WMem) : WExecResult :=
  match listGetOpt mod.funcs funcIdx with
  | none => .trap
  | some fn =>
    match listGetOpt mod.types fn.typeIdx with
    | none => .trap
    | some ft =>
      match popArgs ft.params (pushValsRev args []) with
      | none => .trap
      | some (checkedArgs, _) =>
        let initLocals := checkedArgs ++ fn.locals.map wValDefault
        let initSt : WState := { stack := [], locals := initLocals, mem := mem }
        match execInstrs mod fuel initSt fn.body with
        | .normal resSt =>
          match popArgs ft.results resSt.stack with
          | some (resVals, _) => .ok resVals resSt.mem
          | none => .trap
        | .ret resSt =>
          match popArgs ft.results resSt.stack with
          | some (resVals, _) => .ok resVals resSt.mem
          | none => .trap
        | .branch d resSt =>
          match d with
          | 0 =>
            match popArgs ft.results resSt.stack with
            | some (resVals, _) => .ok resVals resSt.mem
            | none => .trap
          | _ + 1 => .trap
        | .trap => .trap
        | .outOfFuel => .outOfFuel

private def listNatEq : List Nat → List Nat → Bool
  | [] => fun ys => match ys with | [] => true | _ :: _ => false
  | x :: xs => fun ys => match ys with | [] => false | y :: ys => natEq x y && listNatEq xs ys

def findExportFuncIdx (exports : List WExport) (name : List Nat) : Option Nat :=
  match exports with
  | [] => none
  | e :: rest =>
    match e.desc with
    | .func idx => cond (listNatEq e.name name) (some idx) (findExportFuncIdx rest name)
    | .memory _ => findExportFuncIdx rest name

def execModule (mod : WModule) (fuel : Nat) (exportName : List Nat) (args : List WVal) (mem : WMem) :
    WExecResult :=
  match findExportFuncIdx mod.exports exportName with
  | some fIdx => execFunc mod fuel fIdx args mem
  | none => .trap

/-! ### Operational Compositionality Lemmas -/

theorem execInstrsAuxAppend (mod : WModule) (runNextFuel : WState → List WInstr → WStepResult) :
    ∀ (xs ys : List WInstr) (st : WState),
      execInstrsAux mod runNextFuel st (xs ++ ys) =
        match execInstrsAux mod runNextFuel st xs with
        | .normal st' => execInstrsAux mod runNextFuel st' ys
        | .branch d st' => .branch d st'
        | .ret st' => .ret st'
        | .trap => .trap
        | .outOfFuel => .outOfFuel
  | [] => fun _ _ => rfl
  | i :: xs => fun ys st => by
    change (match execInstrAux mod runNextFuel i st with
      | .normal st' => execInstrsAux mod runNextFuel st' (xs ++ ys)
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel) =
      match (match execInstrAux mod runNextFuel i st with
        | .normal st' => execInstrsAux mod runNextFuel st' xs
        | .branch d st' => .branch d st'
        | .ret st' => .ret st'
        | .trap => .trap
        | .outOfFuel => .outOfFuel) with
      | .normal st' => execInstrsAux mod runNextFuel st' ys
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel
    cases execInstrAux mod runNextFuel i st with
    | normal st' => exact execInstrsAuxAppend mod runNextFuel xs ys st'
    | branch d st' => rfl
    | ret st' => rfl
    | trap => rfl
    | outOfFuel => rfl

theorem execInstrsAppend (mod : WModule) (fuel : Nat) (xs ys : List WInstr) (st : WState) :
    execInstrs mod fuel st (xs ++ ys) =
      match execInstrs mod fuel st xs with
      | .normal st' => execInstrs mod fuel st' ys
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by
  cases fuel with
  | zero => exact execInstrsAuxAppend mod (fun _ _ => .outOfFuel) xs ys st
  | succ f => exact execInstrsAuxAppend mod (execInstrs mod f) xs ys st

theorem execInstrsNil (mod : WModule) (fuel : Nat) (st : WState) :
    execInstrs mod fuel st [] = .normal st := by
  cases fuel <;> rfl

theorem execInstrsSingleton (mod : WModule) (fuel : Nat) (i : WInstr) (st : WState) :
    execInstrs mod fuel st [i] =
      match fuel with
      | 0 => execInstrAux mod (fun _ _ => .outOfFuel) i st
      | f + 1 => execInstrAux mod (execInstrs mod f) i st := by
  cases fuel with
  | zero =>
    change (match execInstrAux mod (fun _ _ => .outOfFuel) i st with
      | .normal st' => execInstrsAux mod (fun _ _ => .outOfFuel) st' []
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel) = execInstrAux mod (fun _ _ => .outOfFuel) i st
    cases execInstrAux mod (fun _ _ => .outOfFuel) i st <;> rfl
  | succ f =>
    change (match execInstrAux mod (execInstrs mod f) i st with
      | .normal st' => execInstrsAux mod (execInstrs mod f) st' []
      | .branch d st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel) = execInstrAux mod (execInstrs mod f) i st
    cases execInstrAux mod (execInstrs mod f) i st <;> rfl

theorem execLocalGet (mod : WModule) (fuel idx : Nat) (st : WState) {v : WVal}
    (h : listGetOpt st.locals idx = some v) :
    execInstrs mod fuel st [.localGet idx] =
      .normal { stack := v :: st.stack, locals := st.locals, mem := st.mem } := by
  rw [execInstrsSingleton]
  cases fuel with
  | zero =>
    change (match listGetOpt st.locals idx with
      | some v => WStepResult.normal { stack := v :: st.stack, locals := st.locals, mem := st.mem }
      | none => WStepResult.trap) = _
    rw [h]
  | succ _ =>
    change (match listGetOpt st.locals idx with
      | some v => WStepResult.normal { stack := v :: st.stack, locals := st.locals, mem := st.mem }
      | none => WStepResult.trap) = _
    rw [h]

theorem execLocalSet (mod : WModule) (fuel idx : Nat) (v : WVal) (rest : List WVal)
    (ls ls' : List WVal) (mem : WMem)
    (h : listSet ls idx v = some ls') :
    execInstrs mod fuel { stack := v :: rest, locals := ls, mem := mem } [.localSet idx] =
      .normal { stack := rest, locals := ls', mem := mem } := by
  rw [execInstrsSingleton]
  cases fuel with
  | zero =>
    change (match listSet ls idx v with
      | some ls' => WStepResult.normal { stack := rest, locals := ls', mem := mem }
      | none => WStepResult.trap) = _
    rw [h]
  | succ _ =>
    change (match listSet ls idx v with
      | some ls' => WStepResult.normal { stack := rest, locals := ls', mem := mem }
      | none => WStepResult.trap) = _
    rw [h]

theorem execLocalTee (mod : WModule) (fuel idx : Nat) (v : WVal) (rest : List WVal)
    (ls ls' : List WVal) (mem : WMem)
    (h : listSet ls idx v = some ls') :
    execInstrs mod fuel { stack := v :: rest, locals := ls, mem := mem } [.localTee idx] =
      .normal { stack := v :: rest, locals := ls', mem := mem } := by
  rw [execInstrsSingleton]
  cases fuel with
  | zero =>
    change (match listSet ls idx v with
      | some ls' => WStepResult.normal { stack := v :: rest, locals := ls', mem := mem }
      | none => WStepResult.trap) = _
    rw [h]
  | succ _ =>
    change (match listSet ls idx v with
      | some ls' => WStepResult.normal { stack := v :: rest, locals := ls', mem := mem }
      | none => WStepResult.trap) = _
    rw [h]

theorem execIfElseTrue (mod : WModule) (fuel c : Nat) (rest locals : List WVal) (mem : WMem)
    (bt : WBlockType) (tb eb : List WInstr)
    (hTrue : i32Mask c ≠ 0) :
    execInstrs mod fuel { stack := .i32 c :: rest, locals := locals, mem := mem } [.ifElse bt tb eb] =
      handleBlockResult bt rest (execInstrs mod fuel { stack := rest, locals := locals, mem := mem } tb) := by
  rw [execInstrsSingleton]
  have hNe : natEq (i32Mask c) 0 = false := natEqFalseIff.mpr hTrue
  cases fuel with
  | zero =>
    change handleBlockResult bt rest
      (cond (natEq (i32Mask c) 0)
        (execInstrsAux mod (fun _ _ => .outOfFuel) { stack := rest, locals := locals, mem := mem } eb)
        (execInstrsAux mod (fun _ _ => .outOfFuel) { stack := rest, locals := locals, mem := mem } tb)) = _
    rw [hNe]
    rfl
  | succ f =>
    change handleBlockResult bt rest
      (cond (natEq (i32Mask c) 0)
        (execInstrsAux mod (execInstrs mod f) { stack := rest, locals := locals, mem := mem } eb)
        (execInstrsAux mod (execInstrs mod f) { stack := rest, locals := locals, mem := mem } tb)) = _
    rw [hNe]
    rfl

theorem execIfElseFalse (mod : WModule) (fuel c : Nat) (rest locals : List WVal) (mem : WMem)
    (bt : WBlockType) (tb eb : List WInstr)
    (hFalse : i32Mask c = 0) :
    execInstrs mod fuel { stack := .i32 c :: rest, locals := locals, mem := mem } [.ifElse bt tb eb] =
      handleBlockResult bt rest (execInstrs mod fuel { stack := rest, locals := locals, mem := mem } eb) := by
  rw [execInstrsSingleton]
  have hEq : natEq (i32Mask c) 0 = true := by rw [hFalse]; exact natEqRefl 0
  cases fuel with
  | zero =>
    change handleBlockResult bt rest
      (cond (natEq (i32Mask c) 0)
        (execInstrsAux mod (fun _ _ => .outOfFuel) { stack := rest, locals := locals, mem := mem } eb)
        (execInstrsAux mod (fun _ _ => .outOfFuel) { stack := rest, locals := locals, mem := mem } tb)) = _
    rw [hEq]
    rfl
  | succ f =>
    change handleBlockResult bt rest
      (cond (natEq (i32Mask c) 0)
        (execInstrsAux mod (execInstrs mod f) { stack := rest, locals := locals, mem := mem } eb)
        (execInstrsAux mod (execInstrs mod f) { stack := rest, locals := locals, mem := mem } tb)) = _
    rw [hEq]
    rfl

theorem execBlock (mod : WModule) (fuel : Nat) (bt : WBlockType) (body : List WInstr) (st : WState) :
    execInstrs mod fuel st [.block bt body] =
      handleBlockResult bt st.stack (execInstrs mod fuel st body) := by
  rw [execInstrsSingleton]
  cases fuel <;> rfl

theorem execLoopUnroll (mod : WModule) (fuel : Nat) (bt : WBlockType) (body : List WInstr) (st : WState) :
    execInstrs mod (fuel + 1) st [.loop bt body] =
      match execInstrs mod fuel st body with
      | .normal st' => .normal st'
      | .branch 0 st' => execInstrs mod fuel { stack := st.stack, locals := st'.locals, mem := st'.mem } [.loop bt body]
      | .branch (d + 1) st' => .branch d st'
      | .ret st' => .ret st'
      | .trap => .trap
      | .outOfFuel => .outOfFuel := by
  rw [execInstrsSingleton]
  dsimp only
  unfold execInstrAux
  cases execInstrs mod fuel st body with
  | normal _ => rfl
  | branch d _ => cases d <;> rfl
  | ret _ => rfl
  | trap => rfl
  | outOfFuel => rfl

theorem execCall (mod : WModule) (fuel fIdx : Nat) (st : WState) :
    execInstrs mod (fuel + 1) st [.call fIdx] =
      match listGetOpt mod.funcs fIdx with
      | none => .trap
      | some fn =>
        match listGetOpt mod.types fn.typeIdx with
        | none => .trap
        | some ft =>
          match popArgs ft.params st.stack with
          | none => .trap
          | some (args, callerRest) =>
            let calleeLocals := args ++ fn.locals.map wValDefault
            let calleeInit : WState := { stack := [], locals := calleeLocals, mem := st.mem }
            match execInstrs mod fuel calleeInit fn.body with
            | .normal resSt =>
              match popArgs ft.results resSt.stack with
              | some (resVals, _) =>
                .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
              | none => .trap
            | .ret resSt =>
              match popArgs ft.results resSt.stack with
              | some (resVals, _) =>
                .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
              | none => .trap
            | .branch d resSt =>
              match d with
              | 0 =>
                match popArgs ft.results resSt.stack with
                | some (resVals, _) =>
                  .normal { stack := pushValsRev resVals callerRest, locals := st.locals, mem := resSt.mem }
                | none => .trap
              | _ + 1 => .trap
            | .trap => .trap
            | .outOfFuel => .outOfFuel := by
  rw [execInstrsSingleton]
  dsimp only
  rfl

/-! ## 4. Exact WASM 1.0 Binary Encoder, Decoder & Byte-Level Zero-Import / Zero-Float Proofs -/

def encodeUlebAux : Nat → Nat → List Nat
  | 0, n => [n % 128]
  | fuel + 1, n =>
    cond (Nat.blt n 128) [n] ((n % 128 + 128) :: encodeUlebAux fuel (n / 128))

def encodeUleb (n : Nat) : List Nat := encodeUlebAux 16 n

def encodeSlebNonNegAux : Nat → Nat → List Nat
  | 0, v => [v % 64]
  | fuel + 1, v =>
    let b := v % 128
    let v' := v / 128
    cond (natEq v' 0 && Nat.blt b 64) [b] ((b + 128) :: encodeSlebNonNegAux fuel v')

def encodeSlebNegAux : Nat → Nat → List Nat
  | 0, v => [127 - (v % 64)]
  | fuel + 1, v =>
    let r := v % 128
    let b := 127 - r
    let v' := v / 128
    cond (natEq v' 0 && Nat.blt r 64) [b] ((b + 128) :: encodeSlebNegAux fuel v')

def encodeSleb32 (n : Nat) : List Nat :=
  let u := i32Mask n
  cond (Nat.blt u i32SignThreshold)
    (encodeSlebNonNegAux 12 u)
    (encodeSlebNegAux 12 (u32Mod - u - 1))

def encodeSleb64 (n : Nat) : List Nat :=
  let u := i64Mask n
  cond (Nat.blt u i64SignThreshold)
    (encodeSlebNonNegAux 12 u)
    (encodeSlebNegAux 12 (u64Mod - u - 1))

def encodeValType : WValType → Nat
  | .i32 => 0x7f
  | .i64 => 0x7e

def encodeBlockType : WBlockType → Nat
  | .empty => 0x40
  | .val t => encodeValType t

def instrOpcodeByte : WInstr → Nat
  | .unreachable => 0x00
  | .nop => 0x01
  | .block _ _ => 0x02
  | .loop _ _ => 0x03
  | .ifElse _ _ _ => 0x04
  | .br _ => 0x0c
  | .brIf _ => 0x0d
  | .ret => 0x0f
  | .call _ => 0x10
  | .drop => 0x1a
  | .select => 0x1b
  | .localGet _ => 0x20
  | .localSet _ => 0x21
  | .localTee _ => 0x22
  | .i32Load _ => 0x28
  | .i64Load _ => 0x29
  | .i32Store _ => 0x36
  | .i64Store _ => 0x37
  | .i32Const _ => 0x41
  | .i64Const _ => 0x42
  | .i32Eqz => 0x45
  | .i32Eq => 0x46
  | .i32Ne => 0x47
  | .i32LtU => 0x49
  | .i32GtU => 0x4b
  | .i32LeU => 0x4d
  | .i32GeU => 0x4f
  | .i64Eqz => 0x50
  | .i64Eq => 0x51
  | .i64Ne => 0x52
  | .i64LtU => 0x54
  | .i64GtU => 0x56
  | .i64LeU => 0x58
  | .i64GeU => 0x5a
  | .i32Add => 0x6a
  | .i32Sub => 0x6b
  | .i32Mul => 0x6c
  | .i32And => 0x71
  | .i32Or => 0x72
  | .i32Xor => 0x73
  | .i32Shl => 0x74
  | .i32ShrU => 0x76
  | .i64Add => 0x7c
  | .i64Sub => 0x7d
  | .i64Mul => 0x7e
  | .i64DivU => 0x80
  | .i64RemU => 0x82
  | .i64And => 0x83
  | .i64Or => 0x84
  | .i64Xor => 0x85
  | .i64Shl => 0x86
  | .i64ShrU => 0x88
  | .i32WrapI64 => 0xa7

mutual
  def encodeInstr : WInstr → List Nat
    | .unreachable => [0x00]
    | .nop => [0x01]
    | .block bt body => [0x02, encodeBlockType bt] ++ encodeInstrs body ++ [0x0b]
    | .loop bt body => [0x03, encodeBlockType bt] ++ encodeInstrs body ++ [0x0b]
    | .ifElse bt tb eb =>
      let head := [0x04, encodeBlockType bt] ++ encodeInstrs tb
      cond eb.isEmpty (head ++ [0x0b]) (head ++ [0x05] ++ encodeInstrs eb ++ [0x0b])
    | .br d => [0x0c] ++ encodeUleb d
    | .brIf d => [0x0d] ++ encodeUleb d
    | .ret => [0x0f]
    | .call fIdx => [0x10] ++ encodeUleb fIdx
    | .drop => [0x1a]
    | .select => [0x1b]
    | .localGet idx => [0x20] ++ encodeUleb idx
    | .localSet idx => [0x21] ++ encodeUleb idx
    | .localTee idx => [0x22] ++ encodeUleb idx
    | .i32Load offset => [0x28, 0x00] ++ encodeUleb offset
    | .i64Load offset => [0x29, 0x00] ++ encodeUleb offset
    | .i32Store offset => [0x36, 0x00] ++ encodeUleb offset
    | .i64Store offset => [0x37, 0x00] ++ encodeUleb offset
    | .i32Const v => [0x41] ++ encodeSleb32 v
    | .i64Const v => [0x42] ++ encodeSleb64 v
    | .i32Eqz => [0x45]
    | .i32Eq => [0x46]
    | .i32Ne => [0x47]
    | .i32LtU => [0x49]
    | .i32GtU => [0x4b]
    | .i32LeU => [0x4d]
    | .i32GeU => [0x4f]
    | .i64Eqz => [0x50]
    | .i64Eq => [0x51]
    | .i64Ne => [0x52]
    | .i64LtU => [0x54]
    | .i64GtU => [0x56]
    | .i64LeU => [0x58]
    | .i64GeU => [0x5a]
    | .i32Add => [0x6a]
    | .i32Sub => [0x6b]
    | .i32Mul => [0x6c]
    | .i32And => [0x71]
    | .i32Or => [0x72]
    | .i32Xor => [0x73]
    | .i32Shl => [0x74]
    | .i32ShrU => [0x76]
    | .i64Add => [0x7c]
    | .i64Sub => [0x7d]
    | .i64Mul => [0x7e]
    | .i64DivU => [0x80]
    | .i64RemU => [0x82]
    | .i64And => [0x83]
    | .i64Or => [0x84]
    | .i64Xor => [0x85]
    | .i64Shl => [0x86]
    | .i64ShrU => [0x88]
    | .i32WrapI64 => [0xa7]

  def encodeInstrs : List WInstr → List Nat
    | [] => []
    | i :: rest => encodeInstr i ++ encodeInstrs rest
end

private def encodeListWith {α : Type} (f : α → List Nat) : List α → List Nat
  | [] => []
  | x :: xs => f x ++ encodeListWith f xs

def encodeVec {α : Type} (f : α → List Nat) (xs : List α) : List Nat :=
  encodeUleb xs.length ++ encodeListWith f xs

def encodeFuncType (ft : WFuncType) : List Nat :=
  [0x60] ++ encodeVec (fun t => [encodeValType t]) ft.params ++ encodeVec (fun t => [encodeValType t]) ft.results

def encodeLimits (minPages : Nat) : Option Nat → List Nat
  | none => [0x00] ++ encodeUleb minPages
  | some maxPages => [0x01] ++ encodeUleb minPages ++ encodeUleb maxPages

def encodeExportDesc : WExportDesc → List Nat
  | .func idx => [0x00] ++ encodeUleb idx
  | .memory idx => [0x02] ++ encodeUleb idx

def encodeExport (e : WExport) : List Nat :=
  encodeUleb e.name.length ++ e.name ++ encodeExportDesc e.desc

def encodeLocals (ls : List WValType) : List Nat :=
  encodeUleb ls.length ++ encodeListWith (fun t => [1, encodeValType t]) ls

def encodeFuncBody (fn : WFunc) : List Nat :=
  let body := encodeLocals fn.locals ++ encodeInstrs fn.body ++ [0x0b]
  encodeUleb body.length ++ body

def encodeSection (id : Nat) (payload : List Nat) : List Nat :=
  id :: encodeUleb payload.length ++ payload

def wasmMagicHeader : List Nat := [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00]

def encodeModule (m : WModule) : List Nat :=
  let typeSec := encodeSection 1 (encodeVec encodeFuncType m.types)
  let funcSec := encodeSection 3 (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)
  let memSec := encodeSection 5 (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages)
  let exportSec := encodeSection 7 (encodeVec encodeExport m.exports)
  let codeSec := encodeSection 10 (encodeVec encodeFuncBody m.funcs)
  wasmMagicHeader ++ typeSec ++ funcSec ++ memSec ++ exportSec ++ codeSec

/-! ### Float-Opcode & Import-Section Predicates + Structural Scanner/Decoder -/

def isFloatValTypeByte (b : Nat) : Bool :=
  natEq b 0x7d || natEq b 0x7c

def isFloatOpcodeByte (b : Nat) : Bool :=
  natEq b 0x2a || natEq b 0x2b || natEq b 0x38 || natEq b 0x39 ||
  natEq b 0x43 || natEq b 0x44 ||
  (Nat.ble 0x5b b && Nat.ble b 0x66) ||
  (Nat.ble 0x8b b && Nat.ble b 0xa6) ||
  (Nat.ble 0xa8 b && Nat.ble b 0xbf) ||
  (Nat.ble 0xfc b && Nat.ble b 0xfe)

theorem instrOpcodeByteNotFloat (i : WInstr) : isFloatOpcodeByte (instrOpcodeByte i) = false := by
  cases i <;> rfl

theorem valTypeByteNotFloat (t : WValType) : isFloatValTypeByte (encodeValType t) = false := by
  cases t <;> rfl

theorem blockTypeByteNotFloat (bt : WBlockType) : isFloatValTypeByte (encodeBlockType bt) = false := by
  cases bt with
  | empty => rfl
  | val t => cases t <;> rfl

/-! ### Byte-Level Decoder (`decodeUleb`, `decodeSleb32`/`64`, `decodeModule`) -/

def decodeUlebAux : Nat → List Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, b :: rest, acc, mul =>
    cond (Nat.blt b 128)
      (some (acc + b * mul, rest))
      (cond (Nat.blt b 256)
        (decodeUlebAux fuel rest (acc + (b - 128) * mul) (mul * 128))
        none)

def decodeUleb (bs : List Nat) : Option (Nat × List Nat) :=
  decodeUlebAux 17 bs 0 1

def decodeSlebNonNegAux : Nat → List Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, b :: rest, acc, mul =>
    cond (Nat.blt b 64)
      (some (acc + b * mul, rest))
      (cond (Nat.blt b 128)
        (none)
        (cond (Nat.blt b 256)
          (decodeSlebNonNegAux fuel rest (acc + (b - 128) * mul) (mul * 128))
          none))

def decodeSlebNegAux : Nat → List Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, b :: rest, acc, mul =>
    cond (Nat.blt b 64)
      none
      (cond (Nat.blt b 128)
        (some (acc + (127 - b) * mul, rest))
        (cond (Nat.blt b 256)
          (decodeSlebNegAux fuel rest (acc + (127 - (b - 128)) * mul) (mul * 128))
          none))

def decodeSlebSignedAux : Nat → List Nat → Option (Bool × Nat × List Nat)
  | 0, _ => none
  | _ + 1, [] => none
  | fuel + 1, b :: rest =>
    cond (Nat.blt b 64)
      (some (false, b, rest))
      (cond (Nat.blt b 128)
        (some (true, 127 - b, rest))
        (cond (Nat.blt b 256)
          (let low := b - 128
           match decodeSlebSignedAux fuel rest with
           | none => none
           | some (false, mag, rem) => some (false, low + 128 * mag, rem)
           | some (true, compMag, rem) =>
             some (true, (127 - low) + 128 * compMag, rem))
          none))

def decodeSleb32 (bs : List Nat) : Option (Nat × List Nat) :=
  match decodeSlebSignedAux 13 bs with
  | some (false, v, rest) => cond (Nat.blt v i32SignThreshold) (some (v, rest)) none
  | some (true, comp, rest) =>
    cond (Nat.blt comp i32SignThreshold) (some (u32Mod - 1 - comp, rest)) none
  | none => none

def decodeSleb64 (bs : List Nat) : Option (Nat × List Nat) :=
  match decodeSlebSignedAux 13 bs with
  | some (false, v, rest) => cond (Nat.blt v i64SignThreshold) (some (v, rest)) none
  | some (true, comp, rest) =>
    cond (Nat.blt comp i64SignThreshold) (some (u64Mod - 1 - comp, rest)) none
  | none => none

private theorem decodeUlebAuxStep (fuel : Nat) (n : Nat) (rest : List Nat) (acc mul : Nat)
    (hSmall : n < pow2 (7 * fuel)) :
    decodeUlebAux (fuel + 1) (encodeUlebAux fuel n ++ rest) acc mul =
      some (acc + n * mul, rest) := by
  induction fuel generalizing n acc mul with
  | zero =>
    rw [Nat.mul_zero] at hSmall
    have hn0 : n = 0 := Nat.le_antisymm (Nat.le_of_lt_succ hSmall) (Nat.zero_le n)
    rw [hn0]
    unfold encodeUlebAux decodeUlebAux
    dsimp only [List.cons_append, List.nil_append]
    rw [Nat.zero_mul, Nat.add_zero]
    rfl
  | succ fuel ih =>
    unfold encodeUlebAux
    cases hLt : Nat.blt n 128 with
    | true =>
      dsimp only [cond, List.cons_append, List.nil_append]
      unfold decodeUlebAux
      rw [hLt]
      rfl
    | false =>
      dsimp only [cond, List.cons_append]
      have hRemLt : n % 128 < 128 := Nat.mod_lt n (Nat.zero_lt_succ 127)
      have hBLt256 : n % 128 + 128 < 256 := Nat.add_lt_add_right hRemLt 128
      have hBlt128F : Nat.blt (n % 128 + 128) 128 = false :=
        natBltFalseIff.mpr (Nat.le_add_left 128 (n % 128))
      have hBlt256T : Nat.blt (n % 128 + 128) 256 = true :=
        natBltTrueIff.mpr hBLt256
      have hDivLt : n / 128 < pow2 (7 * fuel) := by
        have h128Pos : 0 < 128 := Nat.zero_lt_succ 127
        have hD := divModDecomp h128Pos n
        have hMul : (n / 128) * 128 ≤ n :=
          Nat.le_trans (Nat.le_add_right ((n / 128) * 128) (n % 128)) (Nat.le_of_eq hD.1.symm)
        have hPowEq : pow2 (7 * (fuel + 1)) = pow2 (7 * fuel) * 128 := by
          rw [Nat.mul_add 7 fuel 1, Nat.mul_one, pow2Add (7 * fuel) 7]
          rfl
        have hLtMul : (n / 128) * 128 < pow2 (7 * fuel) * 128 :=
          Nat.lt_of_le_of_lt hMul (hPowEq ▸ hSmall)
        exact ltOfMulLtMulRight hLtMul
      unfold decodeUlebAux
      rw [hBlt128F, hBlt256T]
      dsimp only [cond]
      rw [addSubCancel (n % 128) 128]
      have hRec := ih (n / 128) (acc + (n % 128) * mul) (mul * 128) hDivLt
      rw [hRec]
      have hAlg : acc + (n % 128) * mul + (n / 128) * (mul * 128) = acc + n * mul := by
        have hDecomp := divModDecomp (Nat.zero_lt_succ 127) n
        calc acc + (n % 128) * mul + (n / 128) * (mul * 128)
            = acc + ((n % 128) * mul + (n / 128) * (128 * mul)) := by
              rw [Nat.add_assoc, Nat.mul_comm mul 128]
          _ = acc + ((n % 128) * mul + ((n / 128) * 128) * mul) := by
              rw [mulAssocNat (n / 128) 128 mul]
          _ = acc + (((n / 128) * 128) * mul + (n % 128) * mul) := by
              rw [Nat.add_comm ((n % 128) * mul)]
          _ = acc + (((n / 128) * 128 + n % 128) * mul) := by
              rw [addMulSplit]
          _ = acc + n * mul := by rw [← hDecomp.1]
      rw [hAlg]

theorem decodeUlebEncodeUleb (n : Nat) (rest : List Nat) (hBound : n < pow2 112) :
    decodeUleb (encodeUleb n ++ rest) = some (n, rest) := by
  unfold decodeUleb encodeUleb
  have h := decodeUlebAuxStep 16 n rest 0 1 hBound
  rw [Nat.zero_add, Nat.mul_one] at h
  exact h

private theorem slebNonNegStep (fuel : Nat) (v : Nat) (rest : List Nat)
    (hv : v < pow2 (7 * fuel + 6)) :
    decodeSlebSignedAux (fuel + 1) (encodeSlebNonNegAux fuel v ++ rest) =
      some (false, v, rest) := by
  induction fuel generalizing v with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add] at hv
    have hv64 : v < 64 := hv
    unfold encodeSlebNonNegAux decodeSlebSignedAux
    rw [modEqSelfOfLt (Nat.zero_lt_succ 63) hv64]
    dsimp only [List.cons_append, List.nil_append]
    rw [natBltTrueIff.mpr hv64]
    rfl
  | succ fuel ih =>
    unfold encodeSlebNonNegAux
    dsimp only
    cases hStop : natEq (v / 128) 0 && Nat.blt (v % 128) 64 with
    | true =>
      dsimp only [cond, List.cons_append, List.nil_append]
      have hPair := andTrueIff.mp hStop
      have hvDiv0 : v / 128 = 0 := natEqSound hPair.1
      have hvMod64 : v % 128 < 64 := natBltTrueIff.mp hPair.2
      have hvEq : v = v % 128 := by
        have hD := (divModDecomp (Nat.zero_lt_succ 127) v).1
        rw [hvDiv0, Nat.zero_mul, Nat.zero_add] at hD
        exact hD
      unfold decodeSlebSignedAux
      rw [natBltTrueIff.mpr hvMod64]
      dsimp only [cond]
      rw [← hvEq]
    | false =>
      dsimp only [cond, List.cons_append]
      have hvModLt : v % 128 < 128 := Nat.mod_lt v (Nat.zero_lt_succ 127)
      have h64_128 : (64 : Nat) ≤ 128 := Nat.le_add_left 64 64
      have hbGe64 : Nat.blt (v % 128 + 128) 64 = false :=
        natBltFalseIff.mpr (Nat.le_trans h64_128 (Nat.le_add_left 128 (v % 128)))
      have hbGe128 : Nat.blt (v % 128 + 128) 128 = false :=
        natBltFalseIff.mpr (Nat.le_add_left 128 (v % 128))
      have hbLt256 : Nat.blt (v % 128 + 128) 256 = true :=
        natBltTrueIff.mpr (Nat.add_lt_add_right hvModLt 128)
      have hvDivLt : v / 128 < pow2 (7 * fuel + 6) := by
        have hD := divModDecomp (Nat.zero_lt_succ 127) v
        have hMul : (v / 128) * 128 ≤ v :=
          Nat.le_trans (Nat.le_add_right ((v / 128) * 128) (v % 128)) (Nat.le_of_eq hD.1.symm)
        have hPowEq : pow2 (7 * (fuel + 1) + 6) = pow2 (7 * fuel + 6) * 128 := by
          have hIdx : 7 * (fuel + 1) + 6 = (7 * fuel + 6) + 7 := by
            rw [Nat.mul_add 7 fuel 1, Nat.mul_one, Nat.add_assoc, Nat.add_comm 7 6, ← Nat.add_assoc]
          rw [hIdx, pow2Add (7 * fuel + 6) 7]
          rfl
        exact ltOfMulLtMulRight (Nat.lt_of_le_of_lt hMul (hPowEq ▸ hv))
      unfold decodeSlebSignedAux
      rw [hbGe64, hbGe128, hbLt256]
      dsimp only [cond]
      rw [addSubCancel (v % 128) 128, ih (v / 128) hvDivLt]
      dsimp only
      have hDecomp := (divModDecomp (Nat.zero_lt_succ 127) v).1
      have hAlg : v % 128 + 128 * (v / 128) = v := by
        rw [Nat.add_comm, Nat.mul_comm 128 (v / 128)]
        exact hDecomp.symm
      rw [hAlg]

private theorem slebNegStep (fuel : Nat) (v : Nat) (rest : List Nat)
    (hv : v < pow2 (7 * fuel + 6)) :
    decodeSlebSignedAux (fuel + 1) (encodeSlebNegAux fuel v ++ rest) =
      some (true, v, rest) := by
  induction fuel generalizing v with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add] at hv
    have hv64 : v < 64 := hv
    have hvLe127 : v ≤ 127 := Nat.le_trans (Nat.le_of_lt hv64) (Nat.le_add_right 64 63)
    unfold encodeSlebNegAux decodeSlebSignedAux
    rw [modEqSelfOfLt (Nat.zero_lt_succ 63) hv64]
    dsimp only [List.cons_append, List.nil_append]
    have hGe64 : 64 ≤ 127 - v := by
      have hS := Nat.add_le_add_left hv64 63
      rw [Nat.add_comm 63 (v + 1)] at hS
      have hAdd : v + 64 ≤ 127 := by
        have : v + 1 + 63 = v + 64 := Nat.add_assoc v 1 63
        exact this ▸ hS
      exact leSubOfAddLe (Nat.add_comm 64 v ▸ hAdd)
    have hLt128 : 127 - v < 128 :=
      Nat.lt_of_le_of_lt (Nat.sub_le 127 v) (Nat.lt_succ_self 127)
    rw [natBltFalseIff.mpr hGe64, natBltTrueIff.mpr hLt128]
    dsimp only [cond]
    have hCancel : 127 - (127 - v) = v := by
      have h1 := addSubOfLe (Nat.sub_le 127 v)
      have h2 := addSubOfLe hvLe127
      rw [Nat.add_comm v (127 - v)] at h2
      exact addLeftCancel (h1.trans h2.symm)
    rw [hCancel]
  | succ fuel ih =>
    unfold encodeSlebNegAux
    dsimp only
    cases hStop : natEq (v / 128) 0 && Nat.blt (v % 128) 64 with
    | true =>
      dsimp only [cond, List.cons_append, List.nil_append]
      have hPair := andTrueIff.mp hStop
      have hvDiv0 : v / 128 = 0 := natEqSound hPair.1
      have hvMod64 : v % 128 < 64 := natBltTrueIff.mp hPair.2
      have hvEq : v = v % 128 := by
        have hD := (divModDecomp (Nat.zero_lt_succ 127) v).1
        rw [hvDiv0, Nat.zero_mul, Nat.zero_add] at hD
        exact hD
      have hv64 : v < 64 := hvEq ▸ hvMod64
      have hvLe127 : v ≤ 127 := Nat.le_trans (Nat.le_of_lt hv64) (Nat.le_add_right 64 63)
      have hGe64 : 64 ≤ 127 - v % 128 := by
        have hS := Nat.add_le_add_left hvMod64 63
        have hAdd : v % 128 + 64 ≤ 127 := by
          have : 63 + (v % 128 + 1) = v % 128 + 64 := by
            rw [Nat.add_comm 63 (v % 128 + 1), Nat.add_assoc, Nat.add_comm 1 63]
          exact this ▸ hS
        exact leSubOfAddLe (Nat.add_comm 64 (v % 128) ▸ hAdd)
      have hLt128 : 127 - v % 128 < 128 :=
        Nat.lt_of_le_of_lt (Nat.sub_le 127 (v % 128)) (Nat.lt_succ_self 127)
      unfold decodeSlebSignedAux
      rw [natBltFalseIff.mpr hGe64, natBltTrueIff.mpr hLt128]
      dsimp only [cond]
      rw [← hvEq]
      have hCancel : 127 - (127 - v) = v := by
        have h1 := addSubOfLe (Nat.sub_le 127 v)
        have h2 := addSubOfLe hvLe127
        rw [Nat.add_comm v (127 - v)] at h2
        exact addLeftCancel (h1.trans h2.symm)
      rw [hCancel]
    | false =>
      dsimp only [cond, List.cons_append]
      have hvModLt : v % 128 < 128 := Nat.mod_lt v (Nat.zero_lt_succ 127)
      have hvModLe127 : v % 128 ≤ 127 := Nat.le_of_lt_succ hvModLt
      have hByteLt128 : 127 - v % 128 < 128 :=
        Nat.lt_of_le_of_lt (Nat.sub_le 127 (v % 128)) (Nat.lt_succ_self 127)
      have h64_128 : (64 : Nat) ≤ 128 := Nat.le_add_left 64 64
      have hbGe64 : Nat.blt (127 - v % 128 + 128) 64 = false :=
        natBltFalseIff.mpr (Nat.le_trans h64_128 (Nat.le_add_left 128 _))
      have hbGe128 : Nat.blt (127 - v % 128 + 128) 128 = false :=
        natBltFalseIff.mpr (Nat.le_add_left 128 _)
      have hbLt256 : Nat.blt (127 - v % 128 + 128) 256 = true :=
        natBltTrueIff.mpr (Nat.add_lt_add_right hByteLt128 128)
      have hvDivLt : v / 128 < pow2 (7 * fuel + 6) := by
        have hD := divModDecomp (Nat.zero_lt_succ 127) v
        have hMul : (v / 128) * 128 ≤ v :=
          Nat.le_trans (Nat.le_add_right ((v / 128) * 128) (v % 128)) (Nat.le_of_eq hD.1.symm)
        have hPowEq : pow2 (7 * (fuel + 1) + 6) = pow2 (7 * fuel + 6) * 128 := by
          have hIdx : 7 * (fuel + 1) + 6 = (7 * fuel + 6) + 7 := by
            rw [Nat.mul_add 7 fuel 1, Nat.mul_one, Nat.add_assoc, Nat.add_comm 7 6, ← Nat.add_assoc]
          rw [hIdx, pow2Add (7 * fuel + 6) 7]
          rfl
        exact ltOfMulLtMulRight (Nat.lt_of_le_of_lt hMul (hPowEq ▸ hv))
      unfold decodeSlebSignedAux
      rw [hbGe64, hbGe128, hbLt256]
      dsimp only [cond]
      rw [addSubCancel (127 - v % 128) 128, ih (v / 128) hvDivLt]
      dsimp only
      have hCancel : 127 - (127 - v % 128) = v % 128 := by
        have h1 := addSubOfLe (Nat.sub_le 127 (v % 128))
        have h2 := addSubOfLe hvModLe127
        rw [Nat.add_comm (v % 128) (127 - v % 128)] at h2
        exact addLeftCancel (h1.trans h2.symm)
      have hDecomp := (divModDecomp (Nat.zero_lt_succ 127) v).1
      have hAlg : 127 - (127 - v % 128) + 128 * (v / 128) = v := by
        rw [hCancel, Nat.add_comm, Nat.mul_comm 128 (v / 128)]
        exact hDecomp.symm
      rw [hAlg]

private theorem pow2Lt31To90 : pow2 31 < pow2 (7 * 12 + 6) :=
  pow2LtOfLt (Nat.lt_succ_of_le (Nat.le_add_right 31 58))

private theorem pow2Lt63To90 : pow2 63 < pow2 (7 * 12 + 6) :=
  pow2LtOfLt (Nat.lt_succ_of_le (Nat.le_add_right 63 26))

private theorem subBackComplement (x M : Nat) (hx : x < M) :
    M - 1 - (M - x - 1) = x := by
  have hPosSub : 1 ≤ M - x := subPosOfLt hx
  have h1LeM : 1 ≤ M := Nat.le_trans hPosSub (Nat.sub_le M x)
  have hLe : M - x - 1 ≤ M - 1 := by
    rw [subSub]
    exact subLeOfLeAdd (Nat.le_trans
      (Nat.le_of_eq ((subAddCancel h1LeM).symm.trans (Nat.add_comm (M - 1) 1)))
      (Nat.add_le_add_right (Nat.le_add_left 1 x) (M - 1)))
  have hEq : M - 1 - (M - x - 1) + (M - x - 1) = M - 1 := subAddCancel hLe
  have hSum : x + (M - x - 1) = M - 1 := by
    have hS := addSubOfLe (Nat.le_of_lt hx)
    have hS2 : x + (M - x - 1) + 1 = M := by
      rw [Nat.add_assoc, subAddCancel hPosSub, hS]
    exact addRightCancel 1 (hS2.trans (subAddCancel h1LeM).symm)
  exact addRightCancel (M - x - 1) (hEq.trans hSum.symm)

theorem decodeSleb32EncodeSleb32 (n : Nat) (rest : List Nat) :
    decodeSleb32 (encodeSleb32 n ++ rest) = some (i32Mask n, rest) := by
  unfold decodeSleb32 encodeSleb32
  dsimp only
  have huLt : i32Mask n < u32Mod := i32MaskLt n
  have hThresh : i32SignThreshold = pow2 31 := rfl
  cases hSign : Nat.blt (i32Mask n) i32SignThreshold with
  | true =>
    dsimp only [cond]
    have hLtSign : i32Mask n < i32SignThreshold := natBltTrueIff.mp hSign
    have hSmall : i32Mask n < pow2 (7 * 12 + 6) :=
      Nat.lt_trans hLtSign (hThresh ▸ pow2Lt31To90)
    rw [slebNonNegStep 12 (i32Mask n) rest hSmall]
    dsimp only
    rw [hSign]
  | false =>
    dsimp only [cond]
    have hGeSign : i32SignThreshold ≤ i32Mask n := natBltFalseIff.mp hSign
    have hPosSub : 1 ≤ u32Mod - i32Mask n := subPosOfLt huLt
    have hCompLt : u32Mod - i32Mask n - 1 < i32SignThreshold := by
      have hEq2 : u32Mod = i32SignThreshold + i32SignThreshold := rfl
      have hLe1 : u32Mod - i32Mask n ≤ i32SignThreshold := by
        have hSub := subAntitone u32Mod hGeSign
        exact Nat.le_trans hSub (Nat.le_of_eq (by rw [hEq2, addSubCancelLeft]))
      exact Nat.lt_of_lt_of_le (subLtSubOfLt (Nat.zero_lt_succ 0) hPosSub) (by
        rw [Nat.sub_zero] at *; exact hLe1)
    have hSmall : u32Mod - i32Mask n - 1 < pow2 (7 * 12 + 6) :=
      Nat.lt_trans hCompLt (hThresh ▸ pow2Lt31To90)
    rw [slebNegStep 12 (u32Mod - i32Mask n - 1) rest hSmall]
    dsimp only
    rw [natBltTrueIff.mpr hCompLt]
    dsimp only [cond]
    rw [subBackComplement (i32Mask n) u32Mod huLt]

theorem decodeSleb64EncodeSleb64 (n : Nat) (rest : List Nat) :
    decodeSleb64 (encodeSleb64 n ++ rest) = some (i64Mask n, rest) := by
  unfold decodeSleb64 encodeSleb64
  dsimp only
  have huLt : i64Mask n < u64Mod := i64MaskLt n
  have hThresh : i64SignThreshold = pow2 63 := rfl
  cases hSign : Nat.blt (i64Mask n) i64SignThreshold with
  | true =>
    dsimp only [cond]
    have hLtSign : i64Mask n < i64SignThreshold := natBltTrueIff.mp hSign
    have hSmall : i64Mask n < pow2 (7 * 12 + 6) :=
      Nat.lt_trans hLtSign (hThresh ▸ pow2Lt63To90)
    rw [slebNonNegStep 12 (i64Mask n) rest hSmall]
    dsimp only
    rw [hSign]
  | false =>
    dsimp only [cond]
    have hGeSign : i64SignThreshold ≤ i64Mask n := natBltFalseIff.mp hSign
    have hPosSub : 1 ≤ u64Mod - i64Mask n := subPosOfLt huLt
    have hCompLt : u64Mod - i64Mask n - 1 < i64SignThreshold := by
      have hEq2 : u64Mod = i64SignThreshold + i64SignThreshold := rfl
      have hLe1 : u64Mod - i64Mask n ≤ i64SignThreshold := by
        have hSub := subAntitone u64Mod hGeSign
        exact Nat.le_trans hSub (Nat.le_of_eq (by rw [hEq2, addSubCancelLeft]))
      exact Nat.lt_of_lt_of_le (subLtSubOfLt (Nat.zero_lt_succ 0) hPosSub) (by
        rw [Nat.sub_zero] at *; exact hLe1)
    have hSmall : u64Mod - i64Mask n - 1 < pow2 (7 * 12 + 6) :=
      Nat.lt_trans hCompLt (hThresh ▸ pow2Lt63To90)
    rw [slebNegStep 12 (u64Mod - i64Mask n - 1) rest hSmall]
    dsimp only
    rw [natBltTrueIff.mpr hCompLt]
    dsimp only [cond]
    rw [subBackComplement (i64Mask n) u64Mod huLt]

def decodeValType (b : Nat) : Option WValType :=
  cond (natEq b 0x7f) (some .i32) (cond (natEq b 0x7e) (some .i64) none)

def decodeBlockType (b : Nat) : Option WBlockType :=
  cond (natEq b 0x40) (some .empty)
    (cond (natEq b 0x7f) (some (.val .i32))
      (cond (natEq b 0x7e) (some (.val .i64)) none))

private def decodeSimpleInstr (b : Nat) : Option WInstr :=
  cond (natEq b 0x00) (some .unreachable)
  (cond (natEq b 0x01) (some .nop)
  (cond (natEq b 0x0f) (some .ret)
  (cond (natEq b 0x1a) (some .drop)
  (cond (natEq b 0x1b) (some .select)
  (cond (natEq b 0x45) (some .i32Eqz)
  (cond (natEq b 0x46) (some .i32Eq)
  (cond (natEq b 0x47) (some .i32Ne)
  (cond (natEq b 0x49) (some .i32LtU)
  (cond (natEq b 0x4b) (some .i32GtU)
  (cond (natEq b 0x4d) (some .i32LeU)
  (cond (natEq b 0x4f) (some .i32GeU)
  (cond (natEq b 0x50) (some .i64Eqz)
  (cond (natEq b 0x51) (some .i64Eq)
  (cond (natEq b 0x52) (some .i64Ne)
  (cond (natEq b 0x54) (some .i64LtU)
  (cond (natEq b 0x56) (some .i64GtU)
  (cond (natEq b 0x58) (some .i64LeU)
  (cond (natEq b 0x5a) (some .i64GeU)
  (cond (natEq b 0x6a) (some .i32Add)
  (cond (natEq b 0x6b) (some .i32Sub)
  (cond (natEq b 0x6c) (some .i32Mul)
  (cond (natEq b 0x71) (some .i32And)
  (cond (natEq b 0x72) (some .i32Or)
  (cond (natEq b 0x73) (some .i32Xor)
  (cond (natEq b 0x74) (some .i32Shl)
  (cond (natEq b 0x76) (some .i32ShrU)
  (cond (natEq b 0x7c) (some .i64Add)
  (cond (natEq b 0x7d) (some .i64Sub)
  (cond (natEq b 0x7e) (some .i64Mul)
  (cond (natEq b 0x80) (some .i64DivU)
  (cond (natEq b 0x82) (some .i64RemU)
  (cond (natEq b 0x83) (some .i64And)
  (cond (natEq b 0x84) (some .i64Or)
  (cond (natEq b 0x85) (some .i64Xor)
  (cond (natEq b 0x86) (some .i64Shl)
  (cond (natEq b 0x88) (some .i64ShrU)
  (cond (natEq b 0xa7) (some .i32WrapI64)
  none)))))))))))))))))))))))))))))))))))))

private def decodeZeroAlignUleb (bs : List Nat) : Option (Nat × List Nat) :=
  match decodeUleb bs with
  | none => none
  | some (align, rem1) => cond (natEq align 0) (decodeUleb rem1) none

def decodeInstrsAux : Nat → List Nat → Option (List WInstr × Nat × List Nat)
  | 0 => fun _ => none
  | fuel + 1 => fun bs =>
    match bs with
    | [] => none
    | b :: rest =>
      cond (natEq b 0x0b || natEq b 0x05)
        (some ([], b, rest))
        (let tailRes := fun (i : WInstr) (rem : List Nat) =>
          match decodeInstrsAux fuel rem with
          | some (is, term, out) => some (i :: is, term, out)
          | none => none
         cond (natEq b 0x02)
           (match rest with
            | [] => none
            | btByte :: bodyBytes =>
              match decodeBlockType btByte with
              | none => none
              | some bt =>
                match decodeInstrsAux fuel bodyBytes with
                | none => none
                | some (body, term, afterBody) =>
                  cond (natEq term 0x0b) (tailRes (.block bt body) afterBody) none)
         (cond (natEq b 0x03)
           (match rest with
            | [] => none
            | btByte :: bodyBytes =>
              match decodeBlockType btByte with
              | none => none
              | some bt =>
                match decodeInstrsAux fuel bodyBytes with
                | none => none
                | some (body, term, afterBody) =>
                  cond (natEq term 0x0b) (tailRes (.loop bt body) afterBody) none)
         (cond (natEq b 0x04)
           (match rest with
            | [] => none
            | btByte :: bodyBytes =>
              match decodeBlockType btByte with
              | none => none
              | some bt =>
                match decodeInstrsAux fuel bodyBytes with
                | none => none
                | some (tb, term, afterTb) =>
                  cond (natEq term 0x0b) (tailRes (.ifElse bt tb []) afterTb)
                  (cond (natEq term 0x05)
                    (match decodeInstrsAux fuel afterTb with
                     | none => none
                     | some (eb, term2, afterElse) =>
                       cond (natEq term2 0x0b) (tailRes (.ifElse bt tb eb) afterElse) none)
                    none))
         (cond (natEq b 0x0c)
           (match decodeUleb rest with | some (d, rem) => tailRes (.br d) rem | none => none)
         (cond (natEq b 0x0d)
           (match decodeUleb rest with | some (d, rem) => tailRes (.brIf d) rem | none => none)
         (cond (natEq b 0x10)
           (match decodeUleb rest with | some (fIdx, rem) => tailRes (.call fIdx) rem | none => none)
         (cond (natEq b 0x20)
           (match decodeUleb rest with | some (idx, rem) => tailRes (.localGet idx) rem | none => none)
         (cond (natEq b 0x21)
           (match decodeUleb rest with | some (idx, rem) => tailRes (.localSet idx) rem | none => none)
         (cond (natEq b 0x22)
           (match decodeUleb rest with | some (idx, rem) => tailRes (.localTee idx) rem | none => none)
         (cond (natEq b 0x28)
           (match decodeZeroAlignUleb rest with | some (off, rem2) => tailRes (.i32Load off) rem2 | none => none)
         (cond (natEq b 0x29)
           (match decodeZeroAlignUleb rest with | some (off, rem2) => tailRes (.i64Load off) rem2 | none => none)
         (cond (natEq b 0x36)
           (match decodeZeroAlignUleb rest with | some (off, rem2) => tailRes (.i32Store off) rem2 | none => none)
         (cond (natEq b 0x37)
           (match decodeZeroAlignUleb rest with | some (off, rem2) => tailRes (.i64Store off) rem2 | none => none)
         (cond (natEq b 0x41)
           (match decodeSleb32 rest with | some (v, rem) => tailRes (.i32Const v) rem | none => none)
         (cond (natEq b 0x42)
           (match decodeSleb64 rest with | some (v, rem) => tailRes (.i64Const v) rem | none => none)
         (match decodeSimpleInstr b with
          | some i => tailRes i rest
          | none => none))))))))))))))))

def decodeListN {α : Type} (f : List Nat → Option (α × List Nat)) :
    Nat → List Nat → Option (List α × List Nat)
  | 0 => fun bs => some ([], bs)
  | n + 1 => fun bs =>
    match f bs with
    | some (x, rem1) =>
      match decodeListN f n rem1 with
      | some (xs, rem2) => some (x :: xs, rem2)
      | none => none
    | none => none

def decodeVec {α : Type} (f : List Nat → Option (α × List Nat)) (bs : List Nat) :
    Option (List α × List Nat) :=
  match decodeUleb bs with
  | some (n, rem) => decodeListN f n rem
  | none => none

private def decodeOneValType : List Nat → Option (WValType × List Nat)
  | [] => none
  | b :: rest =>
    match decodeValType b with
    | some t => some (t, rest)
    | none => none

def decodeFuncType : List Nat → Option (WFuncType × List Nat)
  | [] => none
  | tag :: rem0 =>
    cond (natEq tag 0x60)
      (match decodeVec decodeOneValType rem0 with
       | some (ps, rem1) =>
         match decodeVec decodeOneValType rem1 with
         | some (rs, rem2) => some ({ params := ps, results := rs }, rem2)
         | none => none
       | none => none)
      none

def decodeLimits : List Nat → Option ((Nat × Option Nat) × List Nat)
  | [] => none
  | tag :: rem0 =>
    cond (natEq tag 0x00)
      (match decodeUleb rem0 with
       | some (minP, rem1) => some ((minP, none), rem1)
       | none => none)
      (cond (natEq tag 0x01)
        (match decodeUleb rem0 with
         | some (minP, rem1) =>
           match decodeUleb rem1 with
           | some (maxP, rem2) => some ((minP, some maxP), rem2)
           | none => none
         | none => none)
        none)

private def decodeByteLt256 : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: rest => cond (Nat.blt b 256) (some (b, rest)) none

def decodeExport (bs : List Nat) : Option (WExport × List Nat) :=
  match decodeVec decodeByteLt256 bs with
  | none => none
  | some (nm, rem1) =>
    match rem1 with
    | [] => none
    | tag :: rem2 =>
      cond (natEq tag 0x00)
        (match decodeUleb rem2 with
         | some (idx, rem3) => some ({ name := nm, desc := .func idx }, rem3)
         | none => none)
        (cond (natEq tag 0x02)
          (match decodeUleb rem2 with
           | some (idx, rem3) => some ({ name := nm, desc := .memory idx }, rem3)
           | none => none)
          none)

private def decodeOneLocal : List Nat → Option (WValType × List Nat)
  | [] => none
  | cnt :: rest =>
    cond (natEq cnt 1)
      (match rest with
       | [] => none
       | b :: rem =>
         match decodeValType b with
         | some t => some (t, rem)
         | none => none)
      none

private def splitExact : Nat → List Nat → Option (List Nat × List Nat)
  | 0 => fun bs => some ([], bs)
  | n + 1 => fun bs =>
    match bs with
    | [] => none
    | b :: bs' =>
      match splitExact n bs' with
      | some (xs, rem) => some (b :: xs, rem)
      | none => none

def decodeFuncBody (bs : List Nat) : Option ((List WValType × List WInstr) × List Nat) :=
  match decodeUleb bs with
  | none => none
  | some (bodyLen, rem0) =>
    match splitExact bodyLen rem0 with
    | none => none
    | some (bodyBytes, remAfter) =>
      match decodeVec decodeOneLocal bodyBytes with
      | none => none
      | some (ls, codeBytes) =>
        match decodeInstrsAux (codeBytes.length + 1) codeBytes with
        | none => none
        | some (instrs, term, tail) =>
          match tail with
          | [] => cond (natEq term 0x0b) (some ((ls, instrs), remAfter)) none
          | _ :: _ => none

private def pairFuncBodies : List Nat → List (List WValType × List WInstr) → Option (List WFunc)
  | [] => fun bs =>
    match bs with
    | [] => some []
    | _ :: _ => none
  | tIdx :: tRest => fun bs =>
    match bs with
    | [] => none
    | p :: bRest =>
      match pairFuncBodies tRest bRest with
      | some fs => some ({ typeIdx := tIdx, locals := p.1, body := p.2 } :: fs)
      | none => none

def decodeSectionIdsAux : Nat → List Nat → Option (List Nat)
  | 0 => fun _ => none
  | fuel + 1 => fun bs =>
    match bs with
    | [] => some []
    | secId :: rem0 =>
      match decodeUleb rem0 with
      | none => none
      | some (len, rem1) =>
        match splitExact len rem1 with
        | none => none
        | some (_, rem2) =>
          match decodeSectionIdsAux fuel rem2 with
          | some ids => some (secId :: ids)
          | none => none

def decodeSectionIds (bs : List Nat) : Option (List Nat) :=
  decodeSectionIdsAux (bs.length + 1) bs

def decodeModuleSections (bs : List Nat) : Option (List Nat) :=
  match splitExact 8 bs with
  | some (hdr, rest) =>
    cond (listNatEq hdr wasmMagicHeader) (decodeSectionIds rest) none
  | none => none

private def decodeExpectSection (expectedId : Nat) (bs : List Nat) : Option (List Nat × List Nat) :=
  match bs with
  | [] => none
  | secId :: rem =>
    cond (natEq secId expectedId)
      (match decodeUleb rem with
       | none => none
       | some (len, remB) => splitExact len remB)
      none

def decodeModule (bs : List Nat) : Option WModule :=
  match splitExact 8 bs with
  | none => none
  | some (hdr, rem0) =>
    cond (!listNatEq hdr wasmMagicHeader) none
      (match decodeExpectSection 1 rem0 with
       | none => none
       | some (tPayload, rem2) =>
         match decodeVec decodeFuncType tPayload with
         | none => none
         | some (types, tLeft) =>
           match tLeft with
           | _ :: _ => none
           | [] =>
             match decodeExpectSection 3 rem2 with
             | none => none
             | some (fPayload, rem4) =>
               match decodeVec decodeUleb fPayload with
               | none => none
               | some (typeIdxs, fLeft) =>
                 match fLeft with
                 | _ :: _ => none
                 | [] =>
                   match decodeExpectSection 5 rem4 with
                   | none => none
                   | some (mPayload, rem6) =>
                     match decodeUleb mPayload with
                     | none => none
                     | some (memCount, mRem) =>
                       cond (natEq memCount 1)
                         (match decodeLimits mRem with
                          | none => none
                          | some (lims, mLeft) =>
                            match mLeft with
                            | _ :: _ => none
                            | [] =>
                              match decodeExpectSection 7 rem6 with
                              | none => none
                              | some (ePayload, rem8) =>
                                match decodeVec decodeExport ePayload with
                                | none => none
                                | some (exports, eLeft) =>
                                  match eLeft with
                                  | _ :: _ => none
                                  | [] =>
                                    match decodeExpectSection 10 rem8 with
                                    | none => none
                                    | some (cPayload, rem10) =>
                                      match rem10 with
                                      | _ :: _ => none
                                      | [] =>
                                        match decodeVec decodeFuncBody cPayload with
                                        | none => none
                                        | some (bodies, cLeft) =>
                                          match cLeft with
                                          | _ :: _ => none
                                          | [] =>
                                            match pairFuncBodies typeIdxs bodies with
                                            | none => none
                                            | some funcs =>
                                              some {
                                                types := types
                                                funcs := funcs
                                                memMinPages := lims.1
                                                memMaxPages := lims.2
                                                exports := exports
                                              })
                         none)

/-! ### Well-Formedness, Zero-Import & Zero-Float Structural Proofs -/

mutual
  def instrWf : WInstr → Prop
    | .block _ body => instrListWf body
    | .loop _ body => instrListWf body
    | .ifElse _ tb eb => instrListWf tb ∧ instrListWf eb
    | .br d => d < pow2 112
    | .brIf d => d < pow2 112
    | .call fIdx => fIdx < pow2 112
    | .localGet idx => idx < pow2 112
    | .localSet idx => idx < pow2 112
    | .localTee idx => idx < pow2 112
    | .i32Load off => off < pow2 112
    | .i64Load off => off < pow2 112
    | .i32Store off => off < pow2 112
    | .i64Store off => off < pow2 112
    | .i32Const v => v < u32Mod
    | .i64Const v => v < u64Mod
    | .unreachable => True
    | .nop => True
    | .ret => True
    | .drop => True
    | .select => True
    | .i32Eqz => True
    | .i32Eq => True
    | .i32Ne => True
    | .i32LtU => True
    | .i32GtU => True
    | .i32LeU => True
    | .i32GeU => True
    | .i32Add => True
    | .i32Sub => True
    | .i32Mul => True
    | .i32And => True
    | .i32Or => True
    | .i32Xor => True
    | .i32Shl => True
    | .i32ShrU => True
    | .i64Eqz => True
    | .i64Eq => True
    | .i64Ne => True
    | .i64LtU => True
    | .i64GtU => True
    | .i64LeU => True
    | .i64GeU => True
    | .i64Add => True
    | .i64Sub => True
    | .i64Mul => True
    | .i64DivU => True
    | .i64RemU => True
    | .i64And => True
    | .i64Or => True
    | .i64Xor => True
    | .i64Shl => True
    | .i64ShrU => True
    | .i32WrapI64 => True

  def instrListWf : List WInstr → Prop
    | [] => True
    | i :: rest => instrWf i ∧ instrListWf rest
end

mutual
  def instrNoFloatOpcodes : WInstr → Bool
    | .unreachable => !isFloatOpcodeByte (instrOpcodeByte .unreachable)
    | .nop => !isFloatOpcodeByte (instrOpcodeByte .nop)
    | .block bt body => !isFloatValTypeByte (encodeBlockType bt) && instrsNoFloatOpcodes body
    | .loop bt body => !isFloatValTypeByte (encodeBlockType bt) && instrsNoFloatOpcodes body
    | .ifElse bt tb eb =>
      !isFloatValTypeByte (encodeBlockType bt) &&
      instrsNoFloatOpcodes tb && instrsNoFloatOpcodes eb
    | .br d => !isFloatOpcodeByte (instrOpcodeByte (.br d))
    | .brIf d => !isFloatOpcodeByte (instrOpcodeByte (.brIf d))
    | .ret => !isFloatOpcodeByte (instrOpcodeByte .ret)
    | .call fIdx => !isFloatOpcodeByte (instrOpcodeByte (.call fIdx))
    | .drop => !isFloatOpcodeByte (instrOpcodeByte .drop)
    | .select => !isFloatOpcodeByte (instrOpcodeByte .select)
    | .localGet idx => !isFloatOpcodeByte (instrOpcodeByte (.localGet idx))
    | .localSet idx => !isFloatOpcodeByte (instrOpcodeByte (.localSet idx))
    | .localTee idx => !isFloatOpcodeByte (instrOpcodeByte (.localTee idx))
    | .i32Load off => !isFloatOpcodeByte (instrOpcodeByte (.i32Load off))
    | .i64Load off => !isFloatOpcodeByte (instrOpcodeByte (.i64Load off))
    | .i32Store off => !isFloatOpcodeByte (instrOpcodeByte (.i32Store off))
    | .i64Store off => !isFloatOpcodeByte (instrOpcodeByte (.i64Store off))
    | .i32Const v => !isFloatOpcodeByte (instrOpcodeByte (.i32Const v))
    | .i64Const v => !isFloatOpcodeByte (instrOpcodeByte (.i64Const v))
    | .i32Eqz => !isFloatOpcodeByte (instrOpcodeByte .i32Eqz)
    | .i32Eq => !isFloatOpcodeByte (instrOpcodeByte .i32Eq)
    | .i32Ne => !isFloatOpcodeByte (instrOpcodeByte .i32Ne)
    | .i32LtU => !isFloatOpcodeByte (instrOpcodeByte .i32LtU)
    | .i32GtU => !isFloatOpcodeByte (instrOpcodeByte .i32GtU)
    | .i32LeU => !isFloatOpcodeByte (instrOpcodeByte .i32LeU)
    | .i32GeU => !isFloatOpcodeByte (instrOpcodeByte .i32GeU)
    | .i32Add => !isFloatOpcodeByte (instrOpcodeByte .i32Add)
    | .i32Sub => !isFloatOpcodeByte (instrOpcodeByte .i32Sub)
    | .i32Mul => !isFloatOpcodeByte (instrOpcodeByte .i32Mul)
    | .i32And => !isFloatOpcodeByte (instrOpcodeByte .i32And)
    | .i32Or => !isFloatOpcodeByte (instrOpcodeByte .i32Or)
    | .i32Xor => !isFloatOpcodeByte (instrOpcodeByte .i32Xor)
    | .i32Shl => !isFloatOpcodeByte (instrOpcodeByte .i32Shl)
    | .i32ShrU => !isFloatOpcodeByte (instrOpcodeByte .i32ShrU)
    | .i64Eqz => !isFloatOpcodeByte (instrOpcodeByte .i64Eqz)
    | .i64Eq => !isFloatOpcodeByte (instrOpcodeByte .i64Eq)
    | .i64Ne => !isFloatOpcodeByte (instrOpcodeByte .i64Ne)
    | .i64LtU => !isFloatOpcodeByte (instrOpcodeByte .i64LtU)
    | .i64GtU => !isFloatOpcodeByte (instrOpcodeByte .i64GtU)
    | .i64LeU => !isFloatOpcodeByte (instrOpcodeByte .i64LeU)
    | .i64GeU => !isFloatOpcodeByte (instrOpcodeByte .i64GeU)
    | .i64Add => !isFloatOpcodeByte (instrOpcodeByte .i64Add)
    | .i64Sub => !isFloatOpcodeByte (instrOpcodeByte .i64Sub)
    | .i64Mul => !isFloatOpcodeByte (instrOpcodeByte .i64Mul)
    | .i64DivU => !isFloatOpcodeByte (instrOpcodeByte .i64DivU)
    | .i64RemU => !isFloatOpcodeByte (instrOpcodeByte .i64RemU)
    | .i64And => !isFloatOpcodeByte (instrOpcodeByte .i64And)
    | .i64Or => !isFloatOpcodeByte (instrOpcodeByte .i64Or)
    | .i64Xor => !isFloatOpcodeByte (instrOpcodeByte .i64Xor)
    | .i64Shl => !isFloatOpcodeByte (instrOpcodeByte .i64Shl)
    | .i64ShrU => !isFloatOpcodeByte (instrOpcodeByte .i64ShrU)
    | .i32WrapI64 => !isFloatOpcodeByte (instrOpcodeByte .i32WrapI64)

  def instrsNoFloatOpcodes : List WInstr → Bool
    | [] => true
    | i :: rest => instrNoFloatOpcodes i && instrsNoFloatOpcodes rest
end

mutual
  theorem allWInstrZeroFloat : ∀ i : WInstr, instrNoFloatOpcodes i = true
    | .unreachable => rfl
    | .nop => rfl
    | .block bt body => by
      unfold instrNoFloatOpcodes
      rw [blockTypeByteNotFloat bt, allWInstrsZeroFloat body]
      rfl
    | .loop bt body => by
      unfold instrNoFloatOpcodes
      rw [blockTypeByteNotFloat bt, allWInstrsZeroFloat body]
      rfl
    | .ifElse bt tb eb => by
      unfold instrNoFloatOpcodes
      rw [blockTypeByteNotFloat bt, allWInstrsZeroFloat tb, allWInstrsZeroFloat eb]
      rfl
    | .br _ => rfl
    | .brIf _ => rfl
    | .ret => rfl
    | .call _ => rfl
    | .drop => rfl
    | .select => rfl
    | .localGet _ => rfl
    | .localSet _ => rfl
    | .localTee _ => rfl
    | .i32Load _ => rfl
    | .i64Load _ => rfl
    | .i32Store _ => rfl
    | .i64Store _ => rfl
    | .i32Const _ => rfl
    | .i64Const _ => rfl
    | .i32Eqz => rfl
    | .i32Eq => rfl
    | .i32Ne => rfl
    | .i32LtU => rfl
    | .i32GtU => rfl
    | .i32LeU => rfl
    | .i32GeU => rfl
    | .i32Add => rfl
    | .i32Sub => rfl
    | .i32Mul => rfl
    | .i32And => rfl
    | .i32Or => rfl
    | .i32Xor => rfl
    | .i32Shl => rfl
    | .i32ShrU => rfl
    | .i64Eqz => rfl
    | .i64Eq => rfl
    | .i64Ne => rfl
    | .i64LtU => rfl
    | .i64GtU => rfl
    | .i64LeU => rfl
    | .i64GeU => rfl
    | .i64Add => rfl
    | .i64Sub => rfl
    | .i64Mul => rfl
    | .i64DivU => rfl
    | .i64RemU => rfl
    | .i64And => rfl
    | .i64Or => rfl
    | .i64Xor => rfl
    | .i64Shl => rfl
    | .i64ShrU => rfl
    | .i32WrapI64 => rfl

  theorem allWInstrsZeroFloat : ∀ xs : List WInstr, instrsNoFloatOpcodes xs = true
    | [] => rfl
    | i :: rest => by
      unfold instrsNoFloatOpcodes
      rw [allWInstrZeroFloat i, allWInstrsZeroFloat rest]
      rfl
end

def funcTypeWf (ft : WFuncType) : Prop :=
  ft.params.length < pow2 112 ∧ ft.results.length < pow2 112

def funcWf (fn : WFunc) : Prop :=
  fn.typeIdx < pow2 112 ∧
  fn.locals.length < pow2 112 ∧
  (encodeLocals fn.locals ++ encodeInstrs fn.body ++ [0x0b]).length < pow2 112 ∧
  instrListWf fn.body

def exportWf (e : WExport) : Prop :=
  e.name.length < pow2 112 ∧
  (∀ b, b ∈ e.name → b < 256) ∧
  match e.desc with
  | .func idx => idx < pow2 112
  | .memory idx => idx < pow2 112

def moduleWf (m : WModule) : Prop :=
  m.types.length < pow2 112 ∧
  m.funcs.length < pow2 112 ∧
  m.memMinPages < pow2 112 ∧
  (match m.memMaxPages with | none => True | some mx => mx < pow2 112) ∧
  m.exports.length < pow2 112 ∧
  (encodeVec encodeFuncType m.types).length < pow2 112 ∧
  (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length < pow2 112 ∧
  (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages).length < pow2 112 ∧
  (encodeVec encodeExport m.exports).length < pow2 112 ∧
  (encodeVec encodeFuncBody m.funcs).length < pow2 112 ∧
  (∀ ft, ft ∈ m.types → funcTypeWf ft) ∧
  (∀ fn, fn ∈ m.funcs → funcWf fn) ∧
  (∀ e, e ∈ m.exports → exportWf e)

private theorem splitExactAppend (xs ys : List Nat) :
    splitExact xs.length (xs ++ ys) = some (xs, ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold List.length splitExact
    dsimp only [List.cons_append]
    rw [ih]

private theorem listNatEqRefl : ∀ xs : List Nat, listNatEq xs xs = true
  | [] => rfl
  | x :: xs => by
    unfold listNatEq
    dsimp only
    rw [natEqRefl x, listNatEqRefl xs]
    rfl

private theorem decodeSectionIdsAuxAppend (fuel : Nat) (id : Nat) (payload rest : List Nat)
    (hLen : payload.length < pow2 112) :
    decodeSectionIdsAux (fuel + 1) (encodeSection id payload ++ rest) =
      match decodeSectionIdsAux fuel rest with
      | some ids => some (id :: ids)
      | none => none := by
  unfold encodeSection
  dsimp only [List.cons_append]
  rw [appendAssoc (encodeUleb payload.length) payload rest]
  change (match decodeUleb (encodeUleb payload.length ++ (payload ++ rest)) with
    | none => none
    | some (len, afterLen) =>
      match splitExact len afterLen with
      | none => none
      | some (_, tail) =>
        match decodeSectionIdsAux fuel tail with
        | some ids => some (id :: ids)
        | none => none) = _
  rw [decodeUlebEncodeUleb payload.length (payload ++ rest) hLen]
  dsimp only
  rw [splitExactAppend payload rest]

theorem encodeModuleSectionIds (m : WModule)
    (hT : (encodeVec encodeFuncType m.types).length < pow2 112)
    (hF : (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length < pow2 112)
    (hM : (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages).length < pow2 112)
    (hE : (encodeVec encodeExport m.exports).length < pow2 112)
    (hC : (encodeVec encodeFuncBody m.funcs).length < pow2 112) :
    decodeModuleSections (encodeModule m) = some [1, 3, 5, 7, 10] := by
  unfold encodeModule decodeModuleSections decodeSectionIds
  dsimp only
  rw [appendAssoc wasmMagicHeader, appendAssoc wasmMagicHeader,
      appendAssoc wasmMagicHeader, appendAssoc wasmMagicHeader]
  have hHdrLen : wasmMagicHeader.length = 8 := rfl
  rw [← hHdrLen, splitExactAppend wasmMagicHeader]
  dsimp only
  rw [listNatEqRefl wasmMagicHeader]
  dsimp only [cond]
  let sec1 := encodeSection 1 (encodeVec encodeFuncType m.types)
  let sec3 := encodeSection 3 (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)
  let sec5 := encodeSection 5 (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages)
  let sec7 := encodeSection 7 (encodeVec encodeExport m.exports)
  let sec10 := encodeSection 10 (encodeVec encodeFuncBody m.funcs)
  rw [appendAssoc sec1, appendAssoc sec1, appendAssoc sec1,
      appendAssoc sec3, appendAssoc sec3, appendAssoc sec5]
  let allSecs := sec1 ++ (sec3 ++ (sec5 ++ (sec7 ++ sec10)))
  have hLen1 : 5 ≤ allSecs.length := by
    have hs1 : 1 ≤ sec1.length := Nat.succ_le_succ (Nat.zero_le _)
    have hs3 : 1 ≤ sec3.length := Nat.succ_le_succ (Nat.zero_le _)
    have hs5 : 1 ≤ sec5.length := Nat.succ_le_succ (Nat.zero_le _)
    have hs7 : 1 ≤ sec7.length := Nat.succ_le_succ (Nat.zero_le _)
    have hs10 : 1 ≤ sec10.length := Nat.succ_le_succ (Nat.zero_le _)
    change 5 ≤ (sec1 ++ (sec3 ++ (sec5 ++ (sec7 ++ sec10)))).length
    rw [lengthAppend, lengthAppend, lengthAppend, lengthAppend]
    exact Nat.add_le_add hs1 (Nat.add_le_add hs3 (Nat.add_le_add hs5 (Nat.add_le_add hs7 hs10)))
  obtain ⟨k, hk⟩ := leDest hLen1
  have hFuelEq : allSecs.length + 1 = k + 6 := by
    rw [hk, Nat.add_comm 5 k]
  change decodeSectionIdsAux (allSecs.length + 1) allSecs = some [1, 3, 5, 7, 10]
  rw [hFuelEq]
  dsimp only [allSecs]
  rw [decodeSectionIdsAuxAppend (k + 5) 1 _ _ hT]
  rw [decodeSectionIdsAuxAppend (k + 4) 3 _ _ hF]
  rw [decodeSectionIdsAuxAppend (k + 3) 5 _ _ hM]
  rw [decodeSectionIdsAuxAppend (k + 2) 7 _ _ hE]
  have hNil : sec10 = sec10 ++ [] := (appendNil _).symm
  rw [hNil]
  dsimp only [sec10]
  rw [decodeSectionIdsAuxAppend (k + 1) 10 _ [] hC]
  rfl

private theorem natNeAbsurd (a b : Nat) (hEq : a = b) (hNe : natEq a b = false) : False := by
  have hT : natEq a b = true := hEq ▸ natEqRefl a
  rw [hNe] at hT
  cases hT

theorem encodeModuleNoImportSection (m : WModule) (hw : moduleWf m) :
    ∃ ids, decodeModuleSections (encodeModule m) = some ids ∧ ¬ (2 ∈ ids) := by
  have hIds := encodeModuleSectionIds m hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1
    hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.1
  refine ⟨[1, 3, 5, 7, 10], hIds, ?_⟩
  intro hMem
  rcases memConsCases hMem with h1 | hRest
  · exact natNeAbsurd 2 1 h1 rfl
  · rcases memConsCases hRest with h3 | hRest
    · exact natNeAbsurd 2 3 h3 rfl
    · rcases memConsCases hRest with h5 | hRest
      · exact natNeAbsurd 2 5 h5 rfl
      · rcases memConsCases hRest with h7 | hRest
        · exact natNeAbsurd 2 7 h7 rfl
        · rcases memConsCases hRest with h10 | hNil
          · exact natNeAbsurd 2 10 h10 rfl
          · exact notMemNil hNil

mutual
  private def instrCost : WInstr → Nat
    | .block _ body => 1 + instrListCost body
    | .loop _ body => 1 + instrListCost body
    | .ifElse _ tb eb => 1 + instrListCost tb + instrListCost eb
    | .unreachable => 1
    | .nop => 1
    | .br _ => 1
    | .brIf _ => 1
    | .ret => 1
    | .call _ => 1
    | .drop => 1
    | .select => 1
    | .localGet _ => 1
    | .localSet _ => 1
    | .localTee _ => 1
    | .i32Load _ => 1
    | .i64Load _ => 1
    | .i32Store _ => 1
    | .i64Store _ => 1
    | .i32Const _ => 1
    | .i64Const _ => 1
    | .i32Eqz => 1
    | .i32Eq => 1
    | .i32Ne => 1
    | .i32LtU => 1
    | .i32GtU => 1
    | .i32LeU => 1
    | .i32GeU => 1
    | .i32Add => 1
    | .i32Sub => 1
    | .i32Mul => 1
    | .i32And => 1
    | .i32Or => 1
    | .i32Xor => 1
    | .i32Shl => 1
    | .i32ShrU => 1
    | .i64Eqz => 1
    | .i64Eq => 1
    | .i64Ne => 1
    | .i64LtU => 1
    | .i64GtU => 1
    | .i64LeU => 1
    | .i64GeU => 1
    | .i64Add => 1
    | .i64Sub => 1
    | .i64Mul => 1
    | .i64DivU => 1
    | .i64RemU => 1
    | .i64And => 1
    | .i64Or => 1
    | .i64Xor => 1
    | .i64Shl => 1
    | .i64ShrU => 1
    | .i32WrapI64 => 1

  private def instrListCost : List WInstr → Nat
    | [] => 1
    | i :: rest => instrCost i + instrListCost rest
end

private theorem instrCostPos (i : WInstr) : 0 < instrCost i := by
  cases i <;> try exact Nat.zero_lt_succ 0
  · exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right 1 _)
  · exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right 1 _)
  · unfold instrCost
    rw [Nat.add_assoc 1]
    exact Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) (Nat.le_add_right 1 _)

private theorem instrListCostPos (xs : List WInstr) : 0 < instrListCost xs := by
  cases xs with
  | nil => exact Nat.zero_lt_succ 0
  | cons x rest =>
    unfold instrListCost
    exact Nat.lt_of_lt_of_le (instrCostPos x) (Nat.le_add_right _ _)

private theorem decodeInstrsAuxStep (fuel : Nat) (instrs : List WInstr) (endByte : Nat) (rest : List Nat)
    (hEnd : endByte = 0x0b ∨ endByte = 0x05)
    (hWf : instrListWf instrs)
    (hFuel : instrListCost instrs ≤ fuel) :
    decodeInstrsAux fuel (encodeInstrs instrs ++ endByte :: rest) = some (instrs, endByte, rest) := by
  induction fuel generalizing instrs endByte rest with
  | zero =>
    exact absurd (Nat.lt_of_lt_of_le (instrListCostPos instrs) hFuel) (Nat.lt_irrefl 0)
  | succ fuel ih =>
    cases instrs with
    | nil =>
      unfold encodeInstrs decodeInstrsAux
      dsimp only [List.nil_append]
      rcases hEnd with h0b | h05
      · rw [h0b]; rfl
      · rw [h05]; rfl
    | cons i xs =>
      unfold encodeInstrs
      rw [appendAssoc (encodeInstr i) (encodeInstrs xs) (endByte :: rest)]
      unfold instrListWf at hWf
      have hiWf : instrWf i := hWf.1
      have hXsWf : instrListWf xs := hWf.2
      unfold instrListCost at hFuel
      have hXsCost : instrListCost xs ≤ fuel := by
        have hPos := instrCostPos i
        have hSum : 1 + instrListCost xs ≤ instrCost i + instrListCost xs :=
          Nat.add_le_add_right hPos (instrListCost xs)
        rw [Nat.add_comm 1 (instrListCost xs)] at hSum
        exact Nat.le_of_succ_le_succ (Nat.le_trans hSum hFuel)
      have hTail := ih xs endByte rest hEnd hXsWf hXsCost
      cases i with
      | unreachable =>
        change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with
          | some (is, term, out) => some (WInstr.unreachable :: is, term, out)
          | none => none) = _
        rw [hTail]
      | nop =>
        change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with
          | some (is, term, out) => some (WInstr.nop :: is, term, out)
          | none => none) = _
        rw [hTail]
      | block bt body =>
        unfold encodeInstr
        rw [appendAssoc ([0x02, encodeBlockType bt] ++ encodeInstrs body) [0x0b],
            appendAssoc [0x02, encodeBlockType bt] (encodeInstrs body)]
        unfold decodeInstrsAux
        dsimp only [List.cons_append, List.nil_append, cond]
        have hBodyCost : instrListCost body ≤ fuel := by
          unfold instrCost at hFuel
          have h1 : 1 + instrListCost body ≤ 1 + instrListCost body + instrListCost xs :=
            Nat.le_add_right _ _
          have h2 : instrListCost body + 1 ≤ 1 + instrListCost body := by
            rw [Nat.add_comm]; exact Nat.le_refl _
          exact Nat.le_of_succ_le_succ (Nat.le_trans h2 (Nat.le_trans h1 hFuel))
        unfold instrWf at hiWf
        have hBody := ih body 0x0b (encodeInstrs xs ++ endByte :: rest) (Or.inl rfl) hiWf hBodyCost
        have hBt : decodeBlockType (encodeBlockType bt) = some bt := by
          cases bt with
          | empty => rfl
          | val t => cases t <;> rfl
        rw [hBt]
        dsimp only
        rw [hBody]
        dsimp only [cond]
        rw [hTail]; rfl
      | loop bt body =>
        unfold encodeInstr
        rw [appendAssoc ([0x03, encodeBlockType bt] ++ encodeInstrs body) [0x0b],
            appendAssoc [0x03, encodeBlockType bt] (encodeInstrs body)]
        unfold decodeInstrsAux
        dsimp only [List.cons_append, List.nil_append, cond]
        have hBodyCost : instrListCost body ≤ fuel := by
          unfold instrCost at hFuel
          have h1 : 1 + instrListCost body ≤ 1 + instrListCost body + instrListCost xs :=
            Nat.le_add_right _ _
          have h2 : instrListCost body + 1 ≤ 1 + instrListCost body := by
            rw [Nat.add_comm]; exact Nat.le_refl _
          exact Nat.le_of_succ_le_succ (Nat.le_trans h2 (Nat.le_trans h1 hFuel))
        unfold instrWf at hiWf
        have hBody := ih body 0x0b (encodeInstrs xs ++ endByte :: rest) (Or.inl rfl) hiWf hBodyCost
        have hBt : decodeBlockType (encodeBlockType bt) = some bt := by
          cases bt with
          | empty => rfl
          | val t => cases t <;> rfl
        rw [hBt]
        dsimp only
        rw [hBody]
        dsimp only [cond]
        rw [hTail]; rfl
      | ifElse bt tb eb =>
        unfold encodeInstr
        dsimp only
        unfold instrWf at hiWf
        have hiWfPair : instrListWf tb ∧ instrListWf eb := hiWf
        have hBt : decodeBlockType (encodeBlockType bt) = some bt := by
          cases bt with
          | empty => rfl
          | val t => cases t <;> rfl
        have hTbCost : instrListCost tb ≤ fuel := by
          unfold instrCost at hFuel
          have h1 : 1 + instrListCost tb ≤ 1 + instrListCost tb + instrListCost eb + instrListCost xs :=
            Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
          have h2 : instrListCost tb + 1 ≤ 1 + instrListCost tb := by
            rw [Nat.add_comm]; exact Nat.le_refl _
          exact Nat.le_of_succ_le_succ (Nat.le_trans h2 (Nat.le_trans h1 hFuel))
        have hEbCost : instrListCost eb ≤ fuel := by
          unfold instrCost at hFuel
          have h1 : 1 + instrListCost eb ≤ 1 + instrListCost tb + instrListCost eb := by
            rw [Nat.add_assoc, Nat.add_comm (instrListCost tb) (instrListCost eb), ← Nat.add_assoc]
            exact Nat.le_add_right _ _
          have h2 : instrListCost eb + 1 ≤ 1 + instrListCost eb := by
            rw [Nat.add_comm]; exact Nat.le_refl _
          exact Nat.le_of_succ_le_succ (Nat.le_trans h2 (Nat.le_trans h1
            (Nat.le_trans (Nat.le_add_right _ _) hFuel)))
        cases eb with
        | nil =>
          dsimp only [List.isEmpty, cond]
          rw [appendAssoc ([0x04, encodeBlockType bt] ++ encodeInstrs tb) [0x0b],
              appendAssoc [0x04, encodeBlockType bt] (encodeInstrs tb)]
          unfold decodeInstrsAux
          dsimp only [List.cons_append, List.nil_append, cond]
          rw [hBt]
          dsimp only
          have hTb := ih tb 0x0b (encodeInstrs xs ++ endByte :: rest) (Or.inl rfl) hiWfPair.1 hTbCost
          rw [hTb]
          dsimp only [cond]
          rw [hTail]; rfl
        | cons e es =>
          dsimp only [List.isEmpty, cond]
          rw [appendAssoc ([0x04, encodeBlockType bt] ++ encodeInstrs tb ++ [0x05] ++ encodeInstrs (e :: es)) [0x0b],
              appendAssoc ([0x04, encodeBlockType bt] ++ encodeInstrs tb ++ [0x05]) (encodeInstrs (e :: es)),
              appendAssoc ([0x04, encodeBlockType bt] ++ encodeInstrs tb) [0x05],
              appendAssoc [0x04, encodeBlockType bt] (encodeInstrs tb)]
          unfold decodeInstrsAux
          dsimp only [List.cons_append, List.nil_append, cond]
          rw [hBt]
          dsimp only
          have hTb := ih tb 0x05 (encodeInstrs (e :: es) ++ 0x0b :: (encodeInstrs xs ++ endByte :: rest))
            (Or.inr rfl) hiWfPair.1 hTbCost
          rw [hTb]
          dsimp only [cond]
          have hEb := ih (e :: es) 0x0b (encodeInstrs xs ++ endByte :: rest) (Or.inl rfl) hiWfPair.2 hEbCost
          rw [hEb]
          dsimp only [cond]
          rw [hTail]; rfl
      | br d =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x0c] (encodeUleb d), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb d _ hiWf]
        dsimp only; rw [hTail]; rfl
      | brIf d =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x0d] (encodeUleb d), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb d _ hiWf]
        dsimp only; rw [hTail]; rfl
      | ret =>
        change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with
          | some (is, term, out) => some (WInstr.ret :: is, term, out)
          | none => none) = _
        rw [hTail]
      | call fIdx =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x10] (encodeUleb fIdx), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb fIdx _ hiWf]
        dsimp only; rw [hTail]; rfl
      | drop =>
        change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with
          | some (is, term, out) => some (WInstr.drop :: is, term, out)
          | none => none) = _
        rw [hTail]
      | select =>
        change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with
          | some (is, term, out) => some (WInstr.select :: is, term, out)
          | none => none) = _
        rw [hTail]
      | localGet idx =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x20] (encodeUleb idx), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb idx _ hiWf]
        dsimp only; rw [hTail]; rfl
      | localSet idx =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x21] (encodeUleb idx), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb idx _ hiWf]
        dsimp only; rw [hTail]; rfl
      | localTee idx =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x22] (encodeUleb idx), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeUlebEncodeUleb idx _ hiWf]
        dsimp only; rw [hTail]; rfl
      | i32Load off =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x28, 0] (encodeUleb off), List.cons_append, List.cons_append, List.nil_append]
        unfold decodeInstrsAux decodeZeroAlignUleb
        dsimp only [cond]
        have hZero : decodeUleb (0 :: (encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest))) =
            some (0, encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest)) := rfl
        rw [hZero]
        dsimp only
        rw [natEqRefl 0]
        dsimp only [cond]
        rw [decodeUlebEncodeUleb off _ hiWf]
        dsimp only; rw [hTail]; rfl
      | i64Load off =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x29, 0] (encodeUleb off), List.cons_append, List.cons_append, List.nil_append]
        unfold decodeInstrsAux decodeZeroAlignUleb
        dsimp only [cond]
        have hZero : decodeUleb (0 :: (encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest))) =
            some (0, encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest)) := rfl
        rw [hZero]
        dsimp only
        rw [natEqRefl 0]
        dsimp only [cond]
        rw [decodeUlebEncodeUleb off _ hiWf]
        dsimp only; rw [hTail]; rfl
      | i32Store off =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x36, 0] (encodeUleb off), List.cons_append, List.cons_append, List.nil_append]
        unfold decodeInstrsAux decodeZeroAlignUleb
        dsimp only [cond]
        have hZero : decodeUleb (0 :: (encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest))) =
            some (0, encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest)) := rfl
        rw [hZero]
        dsimp only
        rw [natEqRefl 0]
        dsimp only [cond]
        rw [decodeUlebEncodeUleb off _ hiWf]
        dsimp only; rw [hTail]; rfl
      | i64Store off =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x37, 0] (encodeUleb off), List.cons_append, List.cons_append, List.nil_append]
        unfold decodeInstrsAux decodeZeroAlignUleb
        dsimp only [cond]
        have hZero : decodeUleb (0 :: (encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest))) =
            some (0, encodeUleb off ++ (encodeInstrs xs ++ endByte :: rest)) := rfl
        rw [hZero]
        dsimp only
        rw [natEqRefl 0]
        dsimp only [cond]
        rw [decodeUlebEncodeUleb off _ hiWf]
        dsimp only; rw [hTail]; rfl
      | i32Const v =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x41] (encodeSleb32 v), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeSleb32EncodeSleb32 v _]
        dsimp only
        rw [i32MaskId hiWf, hTail]; rfl
      | i64Const v =>
        unfold instrWf at hiWf
        unfold encodeInstr
        rw [appendAssoc [0x42] (encodeSleb64 v), List.cons_append, List.nil_append]
        unfold decodeInstrsAux
        dsimp only [cond]
        rw [decodeSleb64EncodeSleb64 v _]
        dsimp only
        rw [i64MaskId hiWf, hTail]; rfl
      | i32Eqz => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Eqz :: is, term, out) | none => none) = _; rw [hTail]
      | i32Eq => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Eq :: is, term, out) | none => none) = _; rw [hTail]
      | i32Ne => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Ne :: is, term, out) | none => none) = _; rw [hTail]
      | i32LtU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32LtU :: is, term, out) | none => none) = _; rw [hTail]
      | i32GtU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32GtU :: is, term, out) | none => none) = _; rw [hTail]
      | i32LeU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32LeU :: is, term, out) | none => none) = _; rw [hTail]
      | i32GeU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32GeU :: is, term, out) | none => none) = _; rw [hTail]
      | i32Add => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Add :: is, term, out) | none => none) = _; rw [hTail]
      | i32Sub => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Sub :: is, term, out) | none => none) = _; rw [hTail]
      | i32Mul => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Mul :: is, term, out) | none => none) = _; rw [hTail]
      | i32And => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32And :: is, term, out) | none => none) = _; rw [hTail]
      | i32Or => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Or :: is, term, out) | none => none) = _; rw [hTail]
      | i32Xor => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Xor :: is, term, out) | none => none) = _; rw [hTail]
      | i32Shl => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32Shl :: is, term, out) | none => none) = _; rw [hTail]
      | i32ShrU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32ShrU :: is, term, out) | none => none) = _; rw [hTail]
      | i64Eqz => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Eqz :: is, term, out) | none => none) = _; rw [hTail]
      | i64Eq => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Eq :: is, term, out) | none => none) = _; rw [hTail]
      | i64Ne => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Ne :: is, term, out) | none => none) = _; rw [hTail]
      | i64LtU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64LtU :: is, term, out) | none => none) = _; rw [hTail]
      | i64GtU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64GtU :: is, term, out) | none => none) = _; rw [hTail]
      | i64LeU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64LeU :: is, term, out) | none => none) = _; rw [hTail]
      | i64GeU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64GeU :: is, term, out) | none => none) = _; rw [hTail]
      | i64Add => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Add :: is, term, out) | none => none) = _; rw [hTail]
      | i64Sub => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Sub :: is, term, out) | none => none) = _; rw [hTail]
      | i64Mul => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Mul :: is, term, out) | none => none) = _; rw [hTail]
      | i64DivU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64DivU :: is, term, out) | none => none) = _; rw [hTail]
      | i64RemU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64RemU :: is, term, out) | none => none) = _; rw [hTail]
      | i64And => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64And :: is, term, out) | none => none) = _; rw [hTail]
      | i64Or => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Or :: is, term, out) | none => none) = _; rw [hTail]
      | i64Xor => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Xor :: is, term, out) | none => none) = _; rw [hTail]
      | i64Shl => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64Shl :: is, term, out) | none => none) = _; rw [hTail]
      | i64ShrU => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i64ShrU :: is, term, out) | none => none) = _; rw [hTail]
      | i32WrapI64 => change (match decodeInstrsAux fuel (encodeInstrs xs ++ endByte :: rest) with | some (is, term, out) => some (WInstr.i32WrapI64 :: is, term, out) | none => none) = _; rw [hTail]

mutual
  private theorem instrCostLeEncodeLen : ∀ i : WInstr,
      instrCost i ≤ (encodeInstr i).length
    | .block bt body => by
      unfold instrCost encodeInstr
      have hIH := instrListCostLeEncodeLen body
      rw [appendAssoc [0x02, encodeBlockType bt] (encodeInstrs body) [0x0b],
          lengthAppend [0x02, encodeBlockType bt], lengthAppend (encodeInstrs body) [0x0b]]
      have hL : (encodeInstrs body ++ [0x0b]).length = (encodeInstrs body).length + 1 :=
        lengthAppend (encodeInstrs body) [0x0b]
      rw [hL] at hIH
      have hSum : 1 + instrListCost body ≤ 1 + ((encodeInstrs body).length + 1) :=
        Nat.add_le_add_left hIH 1
      have hInc : 1 + ((encodeInstrs body).length + 1) ≤ 2 + ((encodeInstrs body).length + 1) :=
        Nat.add_le_add_right (Nat.le_succ 1) ((encodeInstrs body).length + 1)
      exact Nat.le_trans hSum hInc
    | .loop bt body => by
      unfold instrCost encodeInstr
      have hIH := instrListCostLeEncodeLen body
      rw [appendAssoc [0x03, encodeBlockType bt] (encodeInstrs body) [0x0b],
          lengthAppend [0x03, encodeBlockType bt], lengthAppend (encodeInstrs body) [0x0b]]
      have hL : (encodeInstrs body ++ [0x0b]).length = (encodeInstrs body).length + 1 :=
        lengthAppend (encodeInstrs body) [0x0b]
      rw [hL] at hIH
      have hSum : 1 + instrListCost body ≤ 1 + ((encodeInstrs body).length + 1) :=
        Nat.add_le_add_left hIH 1
      have hInc : 1 + ((encodeInstrs body).length + 1) ≤ 2 + ((encodeInstrs body).length + 1) :=
        Nat.add_le_add_right (Nat.le_succ 1) ((encodeInstrs body).length + 1)
      exact Nat.le_trans hSum hInc
    | .ifElse bt tb eb => by
      unfold instrCost encodeInstr
      dsimp only
      have hTb := instrListCostLeEncodeLen tb
      have hEb := instrListCostLeEncodeLen eb
      cases eb with
      | nil =>
        dsimp only [List.isEmpty, cond]
        have hTbLen : instrListCost tb ≤ (encodeInstrs tb).length + 1 :=
          (lengthAppend (encodeInstrs tb) [0x0b]) ▸ hTb
        have hFull : ([0x04, encodeBlockType bt] ++ encodeInstrs tb ++ [0x0b]).length =
            2 + (encodeInstrs tb).length + 1 := by
          rw [lengthAppend, lengthAppend]
          rfl
        rw [hFull]
        change 1 + instrListCost tb + 1 ≤ 2 + (encodeInstrs tb).length + 1
        have h1 : 1 + instrListCost tb ≤ 2 + (encodeInstrs tb).length := by
          have hS := Nat.add_le_add_left hTbLen 1
          rw [Nat.add_comm (encodeInstrs tb).length 1, ← Nat.add_assoc 1 1 (encodeInstrs tb).length] at hS
          exact hS
        exact Nat.add_le_add_right h1 1
      | cons e es =>
        dsimp only [List.isEmpty, cond]
        have hTbLen : instrListCost tb ≤ (encodeInstrs tb).length + 1 :=
          (lengthAppend (encodeInstrs tb) [0x0b]) ▸ hTb
        have hEbLen : instrListCost (e :: es) ≤ (encodeInstrs (e :: es)).length + 1 :=
          (lengthAppend (encodeInstrs (e :: es)) [0x0b]) ▸ hEb
        have hFull : ([0x04, encodeBlockType bt] ++ encodeInstrs tb ++ [0x05] ++ encodeInstrs (e :: es) ++ [0x0b]).length =
            2 + (encodeInstrs tb).length + 1 + (encodeInstrs (e :: es)).length + 1 := by
          rw [lengthAppend, lengthAppend, lengthAppend, lengthAppend]
          rfl
        rw [hFull]
        have hSum : 1 + instrListCost tb + instrListCost (e :: es) ≤
            1 + ((encodeInstrs tb).length + 1) + ((encodeInstrs (e :: es)).length + 1) :=
          Nat.add_le_add (Nat.add_le_add_left hTbLen 1) hEbLen
        exact Nat.le_trans hSum (by
          rw [Nat.add_comm (encodeInstrs tb).length 1, ← Nat.add_assoc 1 1 (encodeInstrs tb).length,
              ← Nat.add_assoc (2 + (encodeInstrs tb).length) (encodeInstrs (e :: es)).length 1]
          exact Nat.add_le_add_right
            (Nat.add_le_add_right (Nat.le_add_right (2 + (encodeInstrs tb).length) 1) _) 1)
    | .unreachable => Nat.le_refl 1
    | .nop => Nat.le_refl 1
    | .br _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .brIf _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .ret => Nat.le_refl 1
    | .call _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .drop => Nat.le_refl 1
    | .select => Nat.le_refl 1
    | .localGet _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .localSet _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .localTee _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .i32Load _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)
    | .i64Load _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)
    | .i32Store _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)
    | .i64Store _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)
    | .i32Const _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .i64Const _ => by unfold instrCost encodeInstr; rw [lengthAppend]; exact Nat.le_add_right 1 _
    | .i32Eqz => Nat.le_refl 1
    | .i32Eq => Nat.le_refl 1
    | .i32Ne => Nat.le_refl 1
    | .i32LtU => Nat.le_refl 1
    | .i32GtU => Nat.le_refl 1
    | .i32LeU => Nat.le_refl 1
    | .i32GeU => Nat.le_refl 1
    | .i32Add => Nat.le_refl 1
    | .i32Sub => Nat.le_refl 1
    | .i32Mul => Nat.le_refl 1
    | .i32And => Nat.le_refl 1
    | .i32Or => Nat.le_refl 1
    | .i32Xor => Nat.le_refl 1
    | .i32Shl => Nat.le_refl 1
    | .i32ShrU => Nat.le_refl 1
    | .i64Eqz => Nat.le_refl 1
    | .i64Eq => Nat.le_refl 1
    | .i64Ne => Nat.le_refl 1
    | .i64LtU => Nat.le_refl 1
    | .i64GtU => Nat.le_refl 1
    | .i64LeU => Nat.le_refl 1
    | .i64GeU => Nat.le_refl 1
    | .i64Add => Nat.le_refl 1
    | .i64Sub => Nat.le_refl 1
    | .i64Mul => Nat.le_refl 1
    | .i64DivU => Nat.le_refl 1
    | .i64RemU => Nat.le_refl 1
    | .i64And => Nat.le_refl 1
    | .i64Or => Nat.le_refl 1
    | .i64Xor => Nat.le_refl 1
    | .i64Shl => Nat.le_refl 1
    | .i64ShrU => Nat.le_refl 1
    | .i32WrapI64 => Nat.le_refl 1

  private theorem instrListCostLeEncodeLen : ∀ instrs : List WInstr,
      instrListCost instrs ≤ (encodeInstrs instrs ++ [0x0b]).length
    | [] => Nat.le_refl 1
    | i :: rest => by
      unfold instrListCost encodeInstrs
      rw [appendAssoc (encodeInstr i) (encodeInstrs rest) [0x0b], lengthAppend (encodeInstr i)]
      exact Nat.add_le_add (instrCostLeEncodeLen i) (instrListCostLeEncodeLen rest)
end

private theorem encodeListWithMap {α β : Type} (g : α → β) (f : β → List Nat) :
    ∀ xs : List α, encodeListWith (fun x => f (g x)) xs = encodeListWith f (xs.map g)
  | [] => rfl
  | _ :: xs => congrArg (_ ++ ·) (encodeListWithMap g f xs)

private theorem encodeVecMap {α β : Type} (g : α → β) (f : β → List Nat) (xs : List α) :
    encodeVec (fun x => f (g x)) xs = encodeVec f (xs.map g) := by
  unfold encodeVec
  rw [lengthMap g xs, encodeListWithMap g f xs]

private theorem decodeVecEncodeVec {α : Type} (enc : α → List Nat)
    (dec : List Nat → Option (α × List Nat)) (P : α → Prop)
    (hItem : ∀ x rem, P x → dec (enc x ++ rem) = some (x, rem))
    (xs : List α) (rest : List Nat) (hLen : xs.length < pow2 112)
    (hAll : ∀ x, x ∈ xs → P x) :
    decodeVec dec (encodeVec enc xs ++ rest) = some (xs, rest) := by
  have aux : ∀ (ys : List α) (r : List Nat), (∀ y, y ∈ ys → P y) →
      decodeListN dec ys.length (encodeListWith enc ys ++ r) = some (ys, r) := by
    intro ys
    induction ys with
    | nil => intro r _; rfl
    | cons y ys ih =>
      intro r hy
      unfold List.length encodeListWith decodeListN
      rw [appendAssoc (enc y) (encodeListWith enc ys) r]
      rw [hItem y (encodeListWith enc ys ++ r) (hy y (.head ys))]
      dsimp only
      rw [ih r (fun z hz => hy z (.tail y hz))]
  unfold decodeVec encodeVec
  rw [appendAssoc (encodeUleb xs.length) (encodeListWith enc xs) rest]
  rw [decodeUlebEncodeUleb xs.length _ hLen]
  dsimp only
  exact aux xs rest hAll

private theorem pairFuncBodiesSelf : ∀ fs : List WFunc,
    pairFuncBodies (fs.map WFunc.typeIdx) (fs.map (fun fn => (fn.locals, fn.body))) = some fs
  | [] => rfl
  | fn :: fs => by
    unfold List.map pairFuncBodies
    dsimp only
    rw [pairFuncBodiesSelf fs]

theorem decodeModuleEncodeModule (m : WModule) (hw : moduleWf m) :
    decodeModule (encodeModule m) = some m := by
  have hTypes : decodeVec decodeFuncType (encodeVec encodeFuncType m.types) = some (m.types, []) := by
    have h0 := decodeVecEncodeVec encodeFuncType decodeFuncType funcTypeWf (fun ft rem hft => by
      unfold encodeFuncType decodeFuncType
      dsimp only [List.cons_append]
      rw [List.nil_append, appendAssoc (encodeVec (fun t => [encodeValType t]) ft.params)
            (encodeVec (fun t => [encodeValType t]) ft.results) rem]
      have hPs := decodeVecEncodeVec (fun t => [encodeValType t]) decodeOneValType (fun _ => True)
        (fun t r _ => by cases t <;> rfl) ft.params
        (encodeVec (fun t => [encodeValType t]) ft.results ++ rem) hft.1 (fun _ _ => trivial)
      rw [hPs]
      dsimp only
      have hRs := decodeVecEncodeVec (fun t => [encodeValType t]) decodeOneValType (fun _ => True)
        (fun t r _ => by cases t <;> rfl) ft.results rem hft.2 (fun _ _ => trivial)
      rw [hRs]
      rw [natEqRefl 0x60]
      rfl) m.types [] hw.1 hw.2.2.2.2.2.2.2.2.2.2.1
    rw [appendNil] at h0
    exact h0
  have hTypeIdxs : decodeVec decodeUleb (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs) =
      some (m.funcs.map WFunc.typeIdx, []) := by
    rw [encodeVecMap WFunc.typeIdx encodeUleb m.funcs]
    have h0 := decodeVecEncodeVec encodeUleb decodeUleb (fun i => i < pow2 112)
      (fun i rem hi => decodeUlebEncodeUleb i rem hi)
      (m.funcs.map WFunc.typeIdx) [] (by rw [lengthMap]; exact hw.2.1)
      (fun i hi => by
        obtain ⟨fn, hFnMem, hEq⟩ := memMapIff.mp hi
        rw [← hEq]
        exact (hw.2.2.2.2.2.2.2.2.2.2.2.1 fn hFnMem).1)
    rw [appendNil] at h0
    exact h0
  have hExports : decodeVec decodeExport (encodeVec encodeExport m.exports) = some (m.exports, []) := by
    have h0 := decodeVecEncodeVec encodeExport decodeExport exportWf (fun e rem he => by
      unfold encodeExport decodeExport
      rw [appendAssoc (encodeUleb e.name.length ++ e.name) (encodeExportDesc e.desc) rem]
      have hName : decodeVec decodeByteLt256 ((encodeUleb e.name.length ++ e.name) ++ (encodeExportDesc e.desc ++ rem)) =
          some (e.name, encodeExportDesc e.desc ++ rem) := by
        have hEncEq : encodeVec (fun b => [b]) e.name = encodeUleb e.name.length ++ e.name := by
          unfold encodeVec
          have hId : encodeListWith (fun b => [b]) e.name = e.name := by
            induction e.name with
            | nil => rfl
            | cons b bs ih => unfold encodeListWith; dsimp only [List.singleton_append]; rw [ih]
          rw [hId]
        rw [← hEncEq]
        exact decodeVecEncodeVec (fun b => [b]) decodeByteLt256 (fun b => b < 256)
          (fun b r hb => by
            unfold decodeByteLt256
            dsimp only [List.cons_append, List.nil_append]
            rw [natBltTrueIff.mpr hb]; rfl)
          e.name (encodeExportDesc e.desc ++ rem) he.1 he.2.1
      rw [hName]
      dsimp only
      cases hDesc : e.desc with
      | func idx =>
        have hIdx : idx < pow2 112 := by
          have hD := he.2.2; rw [hDesc] at hD; exact hD
        have hE : ({ name := e.name, desc := WExportDesc.func idx } : WExport) = e := by
          cases e with
          | mk nm ds =>
            dsimp only at hDesc
            rw [hDesc]
        unfold encodeExportDesc
        dsimp only [List.cons_append, List.nil_append]
        rw [decodeUlebEncodeUleb idx rem hIdx]
        dsimp only
        rw [natEqRefl 0, hE]
        rfl
      | memory idx =>
        have hIdx : idx < pow2 112 := by
          have hD := he.2.2; rw [hDesc] at hD; exact hD
        have hE : ({ name := e.name, desc := WExportDesc.memory idx } : WExport) = e := by
          cases e with
          | mk nm ds =>
            dsimp only at hDesc
            rw [hDesc]
        unfold encodeExportDesc
        dsimp only [List.cons_append, List.nil_append]
        rw [decodeUlebEncodeUleb idx rem hIdx]
        dsimp only
        rw [show natEq 2 0 = false from rfl, natEqRefl 2, hE]
        rfl)
      m.exports [] hw.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.2.2.2
    rw [appendNil] at h0
    exact h0
  have hBodies : decodeVec decodeFuncBody (encodeVec encodeFuncBody m.funcs) =
      some (m.funcs.map (fun fn => (fn.locals, fn.body)), []) := by
    have hVecEq : encodeVec encodeFuncBody m.funcs =
        encodeVec (fun p : List WValType × List WInstr =>
          let b := encodeLocals p.1 ++ encodeInstrs p.2 ++ [0x0b]
          encodeUleb b.length ++ b) (m.funcs.map (fun fn => (fn.locals, fn.body))) := by
      rw [← encodeVecMap (fun fn => (fn.locals, fn.body)) _ m.funcs]
      rfl
    rw [hVecEq]
    have h0 := decodeVecEncodeVec
      (fun p : List WValType × List WInstr =>
        let b := encodeLocals p.1 ++ encodeInstrs p.2 ++ [0x0b]
        encodeUleb b.length ++ b)
      decodeFuncBody
      (fun p => p.1.length < pow2 112 ∧
        (encodeLocals p.1 ++ encodeInstrs p.2 ++ [0x0b]).length < pow2 112 ∧
        instrListWf p.2)
      (fun p rem hp => by
        dsimp only
        let bodyBytes := encodeLocals p.1 ++ encodeInstrs p.2 ++ [0x0b]
        rw [appendAssoc (encodeUleb bodyBytes.length) bodyBytes rem]
        unfold decodeFuncBody
        rw [decodeUlebEncodeUleb bodyBytes.length (bodyBytes ++ rem) hp.2.1]
        dsimp only
        rw [splitExactAppend bodyBytes rem]
        dsimp only
        have hLoc : decodeVec decodeOneLocal bodyBytes =
            some (p.1, encodeInstrs p.2 ++ [0x0b]) := by
          dsimp only [bodyBytes]
          rw [appendAssoc (encodeLocals p.1) (encodeInstrs p.2) [0x0b]]
          unfold encodeLocals
          change decodeVec decodeOneLocal (encodeVec (fun t => [1, encodeValType t]) p.1 ++ (encodeInstrs p.2 ++ [0x0b])) = _
          exact decodeVecEncodeVec (fun t => [1, encodeValType t]) decodeOneLocal (fun _ => True)
            (fun t r _ => by cases t <;> rfl) p.1 (encodeInstrs p.2 ++ [0x0b]) hp.1 (fun _ _ => trivial)
        rw [hLoc]
        dsimp only
        have hCode := decodeInstrsAuxStep ((encodeInstrs p.2 ++ [0x0b]).length + 1) p.2 0x0b []
          (Or.inl rfl) hp.2.2 (Nat.le_trans (instrListCostLeEncodeLen p.2) (Nat.le_succ _))
        rw [hCode]
        rfl)
      (m.funcs.map (fun fn => (fn.locals, fn.body))) []
      (by rw [lengthMap]; exact hw.2.1)
      (fun p hp => by
        obtain ⟨fn, hFnMem, hEq⟩ := memMapIff.mp hp
        have hFnWf := hw.2.2.2.2.2.2.2.2.2.2.2.1 fn hFnMem
        rw [← hEq]
        exact ⟨hFnWf.2.1, hFnWf.2.2.1, hFnWf.2.2.2⟩)
    rw [appendNil] at h0
    exact h0
  unfold encodeModule decodeModule decodeExpectSection
  dsimp only
  rw [appendAssoc wasmMagicHeader, appendAssoc wasmMagicHeader,
      appendAssoc wasmMagicHeader, appendAssoc wasmMagicHeader]
  have hHdrLen : wasmMagicHeader.length = 8 := rfl
  rw [← hHdrLen, splitExactAppend wasmMagicHeader]
  dsimp only
  rw [listNatEqRefl wasmMagicHeader]
  rw [show (!true) = false from rfl]
  dsimp only [cond]
  unfold encodeSection
  dsimp only [List.cons_append]
  rw [natEqRefl 1]
  dsimp only [cond]
  let sec3 := 3 :: (encodeUleb (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length ++
    encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)
  let sec5 := 5 :: (encodeUleb (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages).length ++
    (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages))
  let sec7 := 7 :: (encodeUleb (encodeVec encodeExport m.exports).length ++ encodeVec encodeExport m.exports)
  let sec10 := 10 :: (encodeUleb (encodeVec encodeFuncBody m.funcs).length ++ encodeVec encodeFuncBody m.funcs)
  rw [appendAssoc (encodeUleb (encodeVec encodeFuncType m.types).length ++ encodeVec encodeFuncType m.types),
      appendAssoc (encodeUleb (encodeVec encodeFuncType m.types).length ++ encodeVec encodeFuncType m.types),
      appendAssoc (encodeUleb (encodeVec encodeFuncType m.types).length ++ encodeVec encodeFuncType m.types)]
  rw [appendAssoc (encodeUleb (encodeVec encodeFuncType m.types).length) (encodeVec encodeFuncType m.types)]
  rw [decodeUlebEncodeUleb _ _ hw.2.2.2.2.2.1]
  dsimp only
  rw [splitExactAppend (encodeVec encodeFuncType m.types)]
  dsimp only
  rw [hTypes]
  dsimp only [List.cons_append]
  rw [natEqRefl 3]
  dsimp only [cond]
  rw [appendAssoc (encodeUleb (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length ++
        encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs),
      appendAssoc (encodeUleb (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length ++
        encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)]
  rw [appendAssoc (encodeUleb (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs).length)
        (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)]
  rw [decodeUlebEncodeUleb _ _ hw.2.2.2.2.2.2.1]
  dsimp only
  rw [splitExactAppend (encodeVec (fun fn => encodeUleb fn.typeIdx) m.funcs)]
  dsimp only
  rw [hTypeIdxs]
  dsimp only [List.cons_append]
  rw [natEqRefl 5]
  dsimp only [cond]
  rw [appendAssoc (encodeUleb (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages).length ++
        (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages))]
  rw [appendAssoc (encodeUleb (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages).length)
        (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages)]
  rw [decodeUlebEncodeUleb _ _ hw.2.2.2.2.2.2.2.1]
  dsimp only
  rw [splitExactAppend (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages)]
  dsimp only
  have hMem1 : decodeUleb (encodeUleb 1 ++ encodeLimits m.memMinPages m.memMaxPages) =
      some (1, encodeLimits m.memMinPages m.memMaxPages) := by rfl
  rw [hMem1]
  dsimp only
  rw [natEqRefl 1]
  dsimp only [cond]
  have hLim : decodeLimits (encodeLimits m.memMinPages m.memMaxPages) =
      some ((m.memMinPages, m.memMaxPages), []) := by
    cases hMax : m.memMaxPages with
    | none =>
      unfold encodeLimits decodeLimits
      dsimp only [List.cons_append]
      rw [List.nil_append, natEqRefl 0]
      dsimp only [cond]
      rw [← appendNil (encodeUleb m.memMinPages)]
      rw [decodeUlebEncodeUleb m.memMinPages [] hw.2.2.1]
    | some mx =>
      have hMx : mx < pow2 112 := by
        have hW := hw.2.2.2.1; rw [hMax] at hW; exact hW
      unfold encodeLimits decodeLimits
      dsimp only [List.cons_append]
      rw [List.nil_append, show natEq 1 0 = false from rfl, natEqRefl 1]
      dsimp only [cond]
      rw [decodeUlebEncodeUleb m.memMinPages (encodeUleb mx) hw.2.2.1]
      dsimp only
      rw [← appendNil (encodeUleb mx)]
      rw [decodeUlebEncodeUleb mx [] hMx]
  rw [hLim]
  dsimp only [List.cons_append]
  rw [natEqRefl 7]
  dsimp only [cond]
  rw [appendAssoc (encodeUleb (encodeVec encodeExport m.exports).length) (encodeVec encodeExport m.exports)]
  rw [decodeUlebEncodeUleb _ _ hw.2.2.2.2.2.2.2.2.1]
  dsimp only
  rw [splitExactAppend (encodeVec encodeExport m.exports)]
  dsimp only
  rw [hExports]
  dsimp only [List.cons_append]
  rw [natEqRefl 10]
  dsimp only [cond]
  rw [decodeUlebEncodeUleb _ _ hw.2.2.2.2.2.2.2.2.2.1]
  dsimp only
  have hCodeSplit : splitExact (encodeVec encodeFuncBody m.funcs).length (encodeVec encodeFuncBody m.funcs) =
      some (encodeVec encodeFuncBody m.funcs, []) := by
    have h0 := splitExactAppend (encodeVec encodeFuncBody m.funcs) []
    rw [appendNil] at h0
    exact h0
  rw [hCodeSplit]
  dsimp only
  rw [hBodies]
  dsimp only
  rw [pairFuncBodiesSelf m.funcs]

private def allBoolList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allBoolList p xs

private def hasNat (target : Nat) : List Nat → Bool
  | [] => false
  | x :: xs => natEq x target || hasNat target xs

private theorem allBoolListTrue {α : Type} (p : α → Bool) (h : ∀ x, p x = true) :
    ∀ xs : List α, allBoolList p xs = true
  | [] => rfl
  | x :: xs => by
    unfold allBoolList
    rw [h x]
    exact allBoolListTrue p h xs

/-- Byte-level WASM float-opcode & import-section scanner: returns `true` iff `bs` is a valid
magic-header WASM module whose section IDs exclude `2` (Import), whose type/local declarations
exclude `f32`/`f64`, and whose code bodies contain zero float opcodes (`isFloatOpcodeByte`). -/
def scanWasmZeroFloat (bs : List Nat) : Bool :=
  match decodeModuleSections bs with
  | none => false
  | some ids =>
    match decodeModule bs with
    | none => false
    | some m =>
      !(hasNat 2 ids) &&
      allBoolList (fun ft =>
        allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) ft.params &&
        allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) ft.results) m.types &&
      allBoolList (fun fn =>
        allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) fn.locals &&
        instrsNoFloatOpcodes fn.body) m.funcs

theorem scanWasmZeroFloatEncodeModule (m : WModule) (hw : moduleWf m) :
    scanWasmZeroFloat (encodeModule m) = true := by
  unfold scanWasmZeroFloat
  obtain ⟨ids, hIds, hNo2⟩ := encodeModuleNoImportSection m hw
  have hIdsEq : ids = [1, 3, 5, 7, 10] := by
    have hE := encodeModuleSectionIds m hw.2.2.2.2.2.1 hw.2.2.2.2.2.2.1
      hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2.2.1
    rw [hIds] at hE
    injection hE
  rw [hIds, hIdsEq, decodeModuleEncodeModule m hw]
  dsimp only
  have hTypes : allBoolList (fun ft : WFuncType =>
      allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) ft.params &&
      allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) ft.results) m.types = true := by
    apply allBoolListTrue
    intro ft
    rw [allBoolListTrue _ (fun t => by rw [valTypeByteNotFloat t]; rfl) ft.params]
    rw [allBoolListTrue _ (fun t => by rw [valTypeByteNotFloat t]; rfl) ft.results]
    rfl
  have hFuncs : allBoolList (fun fn : WFunc =>
      allBoolList (fun t => !isFloatValTypeByte (encodeValType t)) fn.locals &&
      instrsNoFloatOpcodes fn.body) m.funcs = true := by
    apply allBoolListTrue
    intro fn
    rw [allBoolListTrue _ (fun t => by rw [valTypeByteNotFloat t]; rfl) fn.locals]
    rw [allWInstrsZeroFloat fn.body]
    rfl
  rw [hTypes, hFuncs]
  rfl

theorem encodeModuleZeroFloatAndNoImports (m : WModule) (hw : moduleWf m) :
    (∃ ids, decodeModuleSections (encodeModule m) = some ids ∧ ¬ (2 ∈ ids)) ∧
    (decodeModule (encodeModule m) = some m) ∧
    (scanWasmZeroFloat (encodeModule m) = true) :=
  ⟨encodeModuleNoImportSection m hw, decodeModuleEncodeModule m hw, scanWasmZeroFloatEncodeModule m hw⟩

end Dao.Alignment.WasmCore
