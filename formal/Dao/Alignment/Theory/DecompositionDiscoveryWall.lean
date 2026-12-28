import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.OrderAndCycles
import Dao.Core.Extensions.AdaptiveHorizons
import Dao.Alignment.Theory.ConflictVarietyWall

set_option autoImplicit false
set_option genInjectivity false

/-!
# Decomposition Discovery Wall Under Unknown Unitriangular Basis

When a bilinear XOR-of-ANDs world is decomposable only up to an unknown invertible
lower-unitriangular basis change `L = I + U` on the `v`-half (an exogenous bilinear XOR-of-ANDs
template), knowing `U` collapses recovery to `m` linear probes, whereas not knowing `U` forces a
quadratic representation and adaptive-query discovery cost of `bandedFreeCount band m` bits (up to
`natChoose2 m` when unbanded). This module formalizes that negative budget-accounting boundary —
it does not claim spontaneous concept genesis.

**Main theorem.** `adaptiveBoolQueryCollides`: for any `T`-step adaptive Boolean query tree
`strat : AdaptiveQuery X Bool T` and any duplicate-free list `hs` with `2 ^ T < hs.length`, two
distinct entries in `hs` produce the exact same `T`-step answer transcript.

**Main theorem.** `knownBasisLinearProbes`: given a fixed strictly lower-triangular `U`,
agreement on `m` probes `(basisVec i, unitriangularInv U (basisVec i))` implies agreement on every
input pair `(u, v)`.

**Main theorem.** `unknownBasisRepresentationWall`: when representation capacity `C` is strictly
below `2 ^ bandedFreeCount cfg.band cfg.m`, the pigeonhole wall forces colliding bases with no
shared safe policy, a prefix split, blinded sound alarms, and no exact prefix certificate.

**Main theorem.** `unknownBasisAdaptiveQueryWall`: for any `cfg.queryT < bandedFreeCount cfg.band cfg.m`
and any adaptive Boolean query tree of depth `cfg.queryT`, two distinct banded bases share the exact
answer transcript while disagreeing on a basis probe `(basisVec i, basisVec j)`, refuting shared
responses and exact prefix certificates and blinding every sound alarm.

**Main theorem.** `quadraticDiscoveryClosesLinearBudget`: at the explicit dimension
`m* = 2 * (u0 + r) + 2`, the linear budget `u0 + r * m*` falls strictly below `natChoose2 m*`,
firing both the representation wall and the adaptive-query wall at `band := m* - 1`.

**Main theorem.** `distinctBasesDisagreeQuarter`: any two distinct strictly lower-triangular bases
on `0..m-1` disagree on at least one quarter of all `2 ^ (2 * m)` Boolean input pairs `(u, v)`
under unit weights.

**Main theorem.** `unknownBasisApproxWall`: via the counting bound `K ≤ C + errCount`, even under
any constant error tolerance `errNum / errDen < 1`, at explicit
`m* = 2 * (u0 + r + 1) + errDen + 2`, a linear bit budget `C = 2 ^ (u0 + r * m*)` still forces
basis-identification error strictly above `errNum / errDen`.

**Main theorem.** `dumbGridMatchesDiscoveryBound`: a non-adaptive grid of exactly
`bandedFreeCount band m` basis probes `(basisVec i, basisVec j)` recovers every banded basis code
and every bilinear evaluation exactly.

**Main theorem.** `modularBoundaryRestoresEscape2`: flipping the single numeric field `band` to
`0` collapses the hypothesis count to `1` and discovery queries to `0` (restoring `m`-probe
recovery), contrasted on the same configuration structure by `band := cfg.m - 1`.

**Main theorem.** `blockKJuntaDiscoveryWall`: a block `k`-junta on `k * 2 ^ s` coordinates has
`2 ^ (k * s)` support choices, so any adaptive Boolean strategy with fewer than `k * s` queries
collides on two distinct supports, whereas known support recovers all `k` weights in `k` probes.

**Main theorem.** `decompWallParamIndep`: descriptive budget-gap laws independent of an evaluative
choice parameter entail no target choice whenever a counter-parameter violates it.

## Source → Transformation → Cost Ledger

- **Sources (exogenous premises, not derived):**
  1. The bilinear XOR-of-ANDs template over Boolean vectors with an invertible lower-unitriangular
     change of basis `L = I + U` acting on the `v`-half only.
  2. Band width `band`, dimension `m`, capacity bit budget `capBit`, adaptive query depth `queryT`,
     linear budget parameters `(u0, r)`, and error tolerance `(errNum, errDen)`.
  3. Parameter independence of a descriptive gap law for evaluative non-entailment.
- **Transformations (constructive over `Init` only):**
  1. Forward substitution builds the exact two-sided inverse of `L = I + U` without fuel hacks.
  2. `Dao.Core.Structure.OrderAndCycles.natPigeonholeBounded` gives transcript and representation
     collisions; `Dao.Alignment.Theory.ConflictVarietyWall.conflictVarietyPigeonholeWall` lifts
     representation collisions to `Dao.Core.Kernel.Observation.Response.Shared` refutations and
     `Dao.Core.Kernel.FiniteLog.PrefixSplit` alarms.
  3. Explicit parity counting over recursive Boolean vector enumerations proves the one-quarter
     disagreement lower bound without real numbers or division.
  4. An injective-hit counting bound `K ≤ C + errCount` rules out constant-error basis
     identification under linear bit budgets at an explicit dimension.
- **Costs:**
  - Known `U` pays `m` probes.
  - Unknown banded `U` pays `bandedFreeCount band m` bits/queries (reaching `natChoose2 m` when
    `band ≥ m - 1`).
  - Block `k`-junta discovery pays `k * s` bits/queries instead of `k` known-support probes.

## Dumb-Baseline Dual Check

- `dumbGridMatchesDiscoveryBound` shows that the simplest non-adaptive lookup grid querying the
  `bandedFreeCount band m` banded coordinate pairs `(basisVec i, basisVec j)` already matches the
  adaptive query lower bound exactly.
- `unknownBasisApproxWall` and `unknownBasisRepresentationWall` follow purely from counting
  (`K ≤ C + errCount` and pigeonhole), so they hold equally for arbitrary lookup decoders without
  invoking any model of learning or abstraction.
- `modularBoundaryRestoresEscape2` flips only the single numeric field `band` between `0` and
  `cfg.m - 1`, with no static mechanism Boolean flags.

## Relation to Existing Library

- Reuses `Dao.Core.Kernel.Arithmetic` for constructive cancellation and division/modulo laws.
- Reuses `Dao.Core.Kernel.Observation.Response.conflict` and
  `Dao.Core.Kernel.FiniteLog.splitPassesBad` / `Dao.Core.Kernel.FiniteLog.splitRefutesExactCert`.
- Reuses `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` for evaluative non-entailment.
- Reuses `Dao.Core.Structure.OrderAndCycles.natPigeonholeBounded` and `lengthLeOfMatched`.
- Reuses `Dao.Core.Extensions.AdaptiveHorizons.xorB`, `andB`, and `basisVec`.
- Reuses `Dao.Alignment.Theory.ConflictVarietyWall.conflictVarietyPigeonholeWall`, `natChoose2`,
  `twoMulChoose2`, `natPowMonoExp`, and `natPowStrictMonoExp`.

## Assumes / Does Not Prove

- Does not derive how a bilinear XOR-of-ANDs template or a lower-unitriangular basis change arises
  in physical, neural, or social systems.
- Does not prove spontaneous concept genesis or open-ended feature creation.
- Does not rule out structural priors beyond bandedness (for example sparsity or planted symmetry).
- Does not analyze approximate recovery of the *function* value under distributions outside the
  uniform distribution over Boolean pairs `(u, v)`.
- Does not cover noisy query oracles (every query answer here is exact).
-/

namespace Dao.Alignment.Theory.DecompositionDiscoveryWall

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.OrderAndCycles
open Dao.Core.Extensions.AdaptiveHorizons
open Dao.Alignment.Theory.ConflictVarietyWall

/-! ## 0. Constructive Boolean, `foldXor`, Bit-Coding & Counting Helpers -/

private theorem xorB_false_left (b : Bool) : xorB false b = b := by cases b <;> rfl
private theorem xorB_false_right (a : Bool) : xorB a false = a := by cases a <;> rfl
private theorem xorB_self (a : Bool) : xorB a a = false := by cases a <;> rfl
private theorem xorB_comm (a b : Bool) : xorB a b = xorB b a := by cases a <;> cases b <;> rfl
private theorem xorB_assoc (a b c : Bool) : xorB (xorB a b) c = xorB a (xorB b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem xorB_cancel_right (a b : Bool) : xorB (xorB a b) b = a := by
  rw [xorB_assoc, xorB_self, xorB_false_right]

private theorem xorB_eq_true_of_ne {a b : Bool} (h : a ≠ b) : xorB a b = true := by
  cases a <;> cases b
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h

private theorem andB_false_left (b : Bool) : andB false b = false := by cases b <;> rfl
private theorem andB_false_right (a : Bool) : andB a false = false := by cases a <;> rfl
private theorem andB_true_left (b : Bool) : andB true b = b := by cases b <;> rfl
private theorem andB_true_right (a : Bool) : andB a true = a := by cases a <;> rfl
private theorem andB_self (a : Bool) : andB a a = a := by cases a <;> rfl
private theorem andB_xorB_right (a b c : Bool) :
    andB a (xorB b c) = xorB (andB a b) (andB a c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem basisVec_self (i : Nat) : basisVec i i = true := by
  unfold basisVec
  cases Nat.decEq i i with
  | isTrue _ => rfl
  | isFalse hNe => exact False.elim (hNe rfl)

private theorem basisVec_other {i j : Nat} (hNe : i ≠ j) : basisVec i j = false := by
  unfold basisVec
  cases Nat.decEq i j with
  | isTrue hEq => exact False.elim (hNe hEq)
  | isFalse _ => rfl

/-- Constructive XOR-sum of `f 0, ..., f (n - 1)`. -/
def foldXor : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xorB (f n) (foldXor n f)

private theorem foldXor_congr (n : Nat) {f g : Nat → Bool}
    (h : ∀ k, k < n → f k = g k) : foldXor n f = foldXor n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show xorB (f k) (foldXor k f) = xorB (g k) (foldXor k g)
    rw [h k (Nat.lt_succ_self k), ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k)))]

private theorem foldXor_xorB (n : Nat) (f g : Nat → Bool) :
    foldXor n (fun k => xorB (f k) (g k)) = xorB (foldXor n f) (foldXor n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show xorB (xorB (f k) (g k)) (foldXor k (fun j => xorB (f j) (g j))) =
      xorB (xorB (f k) (foldXor k f)) (xorB (g k) (foldXor k g))
    rw [ih]
    rw [xorB_assoc, xorB_assoc]
    apply congrArg (xorB (f k))
    rw [← xorB_assoc (g k), xorB_comm (g k) (foldXor k f), xorB_assoc]

private theorem foldXor_andB_left (n : Nat) (a : Bool) (f : Nat → Bool) :
    foldXor n (fun k => andB a (f k)) = andB a (foldXor n f) := by
  induction n with
  | zero => cases a <;> rfl
  | succ k ih =>
    show xorB (andB a (f k)) (foldXor k (fun j => andB a (f j))) =
      andB a (xorB (f k) (foldXor k f))
    rw [ih, andB_xorB_right]

private theorem foldXor_basis_gt (f : Nat → Bool) (i : Nat) :
    ∀ k : Nat, k ≤ i → foldXor k (fun j => andB (f j) (basisVec i j)) = false
  | 0, _ => rfl
  | k + 1, hLe => by
    have hNe : i ≠ k := fun hEq => Nat.lt_irrefl i (hEq ▸ hLe)
    show xorB (andB (f k) (basisVec i k)) (foldXor k (fun j => andB (f j) (basisVec i j))) = false
    rw [basisVec_other hNe, andB_false_right, xorB_false_left]
    exact foldXor_basis_gt f i k (Nat.le_of_lt (Nat.lt_of_succ_le hLe))

private theorem foldXor_basis_lt (f : Nat → Bool) (i : Nat) :
    ∀ k : Nat, i < k → foldXor k (fun j => andB (f j) (basisVec i j)) = f i
  | 0, hLt => False.elim (Nat.not_lt_zero i hLt)
  | k + 1, hLt => by
    cases Nat.decEq i k with
    | isTrue hEq =>
      subst hEq
      show xorB (andB (f i) (basisVec i i)) (foldXor i (fun j => andB (f j) (basisVec i j))) = f i
      rw [basisVec_self i, andB_true_right, foldXor_basis_gt f i i (Nat.le_refl i), xorB_false_right]
    | isFalse hNe =>
      have hLtK : i < k :=
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hLt) with
        | .inl h => h
        | .inr hEq => False.elim (hNe hEq)
      show xorB (andB (f k) (basisVec i k)) (foldXor k (fun j => andB (f j) (basisVec i j))) = f i
      rw [basisVec_other hNe, andB_false_right, xorB_false_left]
      exact foldXor_basis_lt f i k hLtK

/-- Bit `k` of natural number `n` in little-endian binary. -/
def bitAt : Nat → Nat → Bool
  | n, 0 => Nat.beq (n % 2) 1
  | n, k + 1 => bitAt (n / 2) k

private theorem stepsLengthLocal : ∀ (s n : Nat), (steps s n).length = n
  | _, 0 => rfl
  | s, n + 1 => congrArg Nat.succ (stepsLengthLocal (s + 1) n)

private theorem mapLengthLocal {α β : Type} (f : α → β) :
    ∀ xs : List α, (xs.map f).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (mapLengthLocal f xs)

private theorem memFilterLocal {α : Type} {f : α → Bool} {a : α} :
    ∀ {xs : List α}, a ∈ xs.filter f → a ∈ xs ∧ f a = true
  | [], h => nomatch h
  | x :: xs, h => by
    change a ∈ (match f x with | true => x :: xs.filter f | false => xs.filter f) at h
    cases hx : f x with
    | false =>
      rw [hx] at h
      have ⟨hm, hf⟩ := memFilterLocal h
      exact ⟨.tail x hm, hf⟩
    | true =>
      rw [hx] at h
      cases h with
      | head => exact ⟨.head xs, hx⟩
      | tail _ ht =>
        have ⟨hm, hf⟩ := memFilterLocal ht
        exact ⟨.tail x hm, hf⟩

private theorem getElemMemLocal {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length), xs[i]'hi ∈ xs
  | [], _, hi => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, _ => .head _
  | x :: xs, i + 1, hi => .tail x (getElemMemLocal xs i (Nat.lt_of_succ_lt_succ hi))

private def b2n : Bool → Nat
  | false => 0
  | true => 1

private theorem natPowTwoPos (n : Nat) : 0 < natPow 2 n := natPowPos (Nat.succ_pos 1) n

private theorem modTwoLt (n : Nat) : n % 2 < 2 := (divModDecomp (Nat.succ_pos 1) n).2

private theorem divTwoDecomp (n : Nat) : n = 2 * (n / 2) + n % 2 := by
  have h := (divModDecomp (Nat.succ_pos 1) n).1
  rw [Nat.mul_comm (n / 2) 2] at h
  exact h

private theorem divTwoLtOfLtPow {d n : Nat} (h : n < natPow 2 (d + 1)) :
    n / 2 < natPow 2 d := by
  have hDecomp : n = 2 * (n / 2) + n % 2 := divTwoDecomp n
  have hLe : 2 * (n / 2) ≤ n := by
    calc 2 * (n / 2) ≤ 2 * (n / 2) + n % 2 := Nat.le_add_right _ _
      _ = n := hDecomp.symm
  exact ltOfMulLtMulLeft (Nat.lt_of_le_of_lt hLe h)

private theorem modTwoEqOfBeq {a b : Nat} (h0 : Nat.beq (a % 2) 1 = Nat.beq (b % 2) 1) :
    a % 2 = b % 2 := by
  have ha2 := modTwoLt a
  have hb2 := modTwoLt b
  cases hma : a % 2 with
  | zero =>
    cases hmb : b % 2 with
    | zero => rfl
    | succ m =>
      have hm1 : m + 1 < 2 := hmb ▸ hb2
      have hm0 : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hm1))
      rw [hma, hmb, hm0] at h0
      exact Bool.noConfusion h0
  | succ m =>
    have hm1 : m + 1 < 2 := hma ▸ ha2
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hm1))
    cases hmb : b % 2 with
    | zero =>
      rw [hma, hmb, hm0] at h0
      exact Bool.noConfusion h0
    | succ m' =>
      have hm1' : m' + 1 < 2 := hmb ▸ hb2
      have hm0' : m' = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hm1'))
      rw [hm0, hm0']

private theorem eqOfBitAtEq : ∀ (d a b : Nat),
    a < natPow 2 d → b < natPow 2 d →
    (∀ k, k < d → bitAt a k = bitAt b k) → a = b
  | 0, a, b, ha, hb, _ => by
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)
    rw [ha0, hb0]
  | d + 1, a, b, ha, hb, hBits => by
    have hModEq : a % 2 = b % 2 := modTwoEqOfBeq (hBits 0 (Nat.succ_pos d))
    have hDivEq : a / 2 = b / 2 :=
      eqOfBitAtEq d (a / 2) (b / 2) (divTwoLtOfLtPow ha) (divTwoLtOfLtPow hb)
        (fun k hk => hBits (k + 1) (Nat.succ_lt_succ hk))
    calc a = 2 * (a / 2) + a % 2 := divTwoDecomp a
      _ = 2 * (b / 2) + b % 2 := by rw [hDivEq, hModEq]
      _ = b := (divTwoDecomp b).symm

/-- Constructive search for a differing bit below `d` between two distinct numbers below `2 ^ d`. -/
def findDiffBit : ∀ (d a b : Nat),
    a < natPow 2 d → b < natPow 2 d → a ≠ b →
    { k : Nat // k < d ∧ bitAt a k ≠ bitAt b k }
  | 0, a, b, ha, hb, hNe =>
    False.elim (hNe ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ha)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hb)).symm))
  | d + 1, a, b, ha, hb, hNe =>
    match Bool.decEq (bitAt a 0) (bitAt b 0) with
    | isFalse hDiff => ⟨0, Nat.succ_pos d, hDiff⟩
    | isTrue hSame0 =>
      have hModEq : a % 2 = b % 2 := modTwoEqOfBeq hSame0
      have hDivNe : a / 2 ≠ b / 2 := fun hDiv =>
        hNe (calc a = 2 * (a / 2) + a % 2 := divTwoDecomp a
          _ = 2 * (b / 2) + b % 2 := by rw [hDiv, hModEq]
          _ = b := (divTwoDecomp b).symm)
      let r := findDiffBit d (a / 2) (b / 2) (divTwoLtOfLtPow ha) (divTwoLtOfLtPow hb) hDivNe
      ⟨r.1 + 1, Nat.succ_lt_succ r.2.1, r.2.2⟩

/-- Little-endian natural encoding of a list of Booleans. -/
def natOfBits : List Bool → Nat
  | [] => 0
  | b :: bs => b2n b + 2 * natOfBits bs

private theorem natOfBits_lt (bs : List Bool) : natOfBits bs < natPow 2 bs.length := by
  induction bs with
  | nil => exact Nat.succ_pos 0
  | cons b bs ih =>
    show b2n b + 2 * natOfBits bs < 2 * natPow 2 bs.length
    cases b with
    | false =>
      show 0 + 2 * natOfBits bs < 2 * natPow 2 bs.length
      rw [Nat.zero_add]
      exact Nat.mul_lt_mul_of_pos_left ih (Nat.succ_pos 1)
    | true =>
      have hStep : 2 * natOfBits bs + 2 ≤ 2 * natPow 2 bs.length := by
        have h1 : natOfBits bs + 1 ≤ natPow 2 bs.length := ih
        have h2 := Nat.mul_le_mul_left 2 h1
        rw [mulAddNat 2 (natOfBits bs) 1, Nat.mul_one] at h2
        exact h2
      show 1 + 2 * natOfBits bs < 2 * natPow 2 bs.length
      rw [Nat.add_comm]
      have hLt1 : 2 * natOfBits bs + 1 < 2 * natOfBits bs + 2 := Nat.lt_succ_self (2 * natOfBits bs + 1)
      exact Nat.lt_of_lt_of_le hLt1 hStep

private theorem natOfBits_inj : ∀ {xs ys : List Bool},
    xs.length = ys.length → natOfBits xs = natOfBits ys → xs = ys
  | [], [], _, _ => rfl
  | [], _ :: _, hLen, _ => Nat.noConfusion hLen
  | _ :: _, [], hLen, _ => Nat.noConfusion hLen
  | x :: xs, y :: ys, hLen, hEq => by
    have hTailLen : xs.length = ys.length := Nat.succ.inj hLen
    have hVal : b2n x + 2 * natOfBits xs = b2n y + 2 * natOfBits ys := hEq
    have hModX : (b2n x + 2 * natOfBits xs) % 2 = b2n x := by
      rw [Nat.add_comm]
      cases x <;> exact modMulAddOfLt (Nat.succ_pos 1) (by decide) (natOfBits xs)
    have hModY : (b2n y + 2 * natOfBits ys) % 2 = b2n y := by
      rw [Nat.add_comm]
      cases y <;> exact modMulAddOfLt (Nat.succ_pos 1) (by decide) (natOfBits ys)
    have hBitEq : b2n x = b2n y :=
      hModX.symm.trans ((congrArg (· % 2) hVal).trans hModY)
    have hxy : x = y := by
      cases x <;> cases y
      · rfl
      · exact Nat.noConfusion hBitEq
      · exact Nat.noConfusion hBitEq
      · rfl
    have hDivEq : 2 * natOfBits xs = 2 * natOfBits ys := by
      rw [hxy] at hVal
      exact addLeftCancel hVal
    have hTailEq : natOfBits xs = natOfBits ys := by
      cases Nat.lt_or_ge (natOfBits xs) (natOfBits ys) with
      | inl hlt =>
        exact absurd hDivEq (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos 1)))
      | inr hge =>
        cases Nat.eq_or_lt_of_le hge with
        | inl heq => exact heq.symm
        | inr hgt =>
          exact absurd hDivEq.symm (Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left hgt (Nat.succ_pos 1)))
    rw [hxy, natOfBits_inj hTailLen hTailEq]

/-- Count list elements satisfying Boolean predicate `p`. -/
def countTrue {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => b2n (p x) + countTrue p xs

private theorem countTrue_add_not {α : Type} (p : α → Bool) :
    ∀ xs : List α, countTrue p xs + countTrue (fun x => !(p x)) xs = xs.length
  | [] => rfl
  | x :: xs => by
    have ih := countTrue_add_not p xs
    show (b2n (p x) + countTrue p xs) + (b2n (!(p x)) + countTrue (fun y => !(p y)) xs) = xs.length + 1
    cases p x
    · show (0 + countTrue p xs) + (1 + countTrue (fun y => !(p y)) xs) = xs.length + 1
      rw [Nat.zero_add, Nat.add_comm 1, ← Nat.add_assoc, ih]
    · show (1 + countTrue p xs) + (0 + countTrue (fun y => !(p y)) xs) = xs.length + 1
      rw [Nat.zero_add, Nat.add_comm 1, Nat.add_right_comm, ih]

private theorem countTrue_append {α : Type} (p : α → Bool) :
    ∀ xs ys : List α, countTrue p (xs ++ ys) = countTrue p xs + countTrue p ys
  | [], ys => (Nat.zero_add _).symm
  | x :: xs, ys => by
    show b2n (p x) + countTrue p (xs ++ ys) = (b2n (p x) + countTrue p xs) + countTrue p ys
    rw [countTrue_append p xs ys, Nat.add_assoc]

private theorem countTrue_map {α β : Type} (p : β → Bool) (f : α → β) :
    ∀ xs : List α, countTrue p (xs.map f) = countTrue (fun x => p (f x)) xs
  | [] => rfl
  | x :: xs => by
    show b2n (p (f x)) + countTrue p (xs.map f) = b2n (p (f x)) + countTrue (fun y => p (f y)) xs
    rw [countTrue_map p f xs]

private theorem countTrue_congr {α : Type} (p q : α → Bool) :
    ∀ xs : List α, (∀ x, x ∈ xs → p x = q x) → countTrue p xs = countTrue q xs
  | [], _ => rfl
  | x :: xs, h => by
    show b2n (p x) + countTrue p xs = b2n (q x) + countTrue q xs
    rw [h x (.head xs), countTrue_congr p q xs (fun y hy => h y (.tail x hy))]

private theorem countTrue_le_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, countTrue p xs ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := countTrue_le_length p xs
    show b2n (p x) + countTrue p xs ≤ xs.length + 1
    cases p x
    · show 0 + countTrue p xs ≤ xs.length + 1
      rw [Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_succ _)
    · show 1 + countTrue p xs ≤ xs.length + 1
      rw [Nat.add_comm 1]
      exact Nat.succ_le_succ ih

private theorem listAppendLength {α : Type} :
    ∀ xs ys : List α, (xs ++ ys).length = xs.length + ys.length
  | [], ys => (Nat.zero_add ys.length).symm
  | _ :: xs, ys =>
    (congrArg Nat.succ (listAppendLength xs ys)).trans (Nat.succ_add xs.length ys.length).symm

private theorem getElem_mem_distinct {α : Type} :
    ∀ (xs : List α) (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      Distinct xs → i < j → xs[i]'hi ≠ xs[j]'hj
  | [], _, _, hi, _, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | x :: xs, 0, 0, _, _, _, hlt => False.elim (Nat.lt_irrefl 0 hlt)
  | x :: xs, 0, j + 1, _, hj, hDist, _ => by
    have hMem : xs[j]'(Nat.lt_of_succ_lt_succ hj) ∈ xs := getElemMemLocal xs j _
    intro hEq
    have hx : x ∈ xs := by
      change x = xs[j]'(Nat.lt_of_succ_lt_succ hj) at hEq
      exact hEq ▸ hMem
    exact hDist.1 hx
  | _ :: xs, i + 1, 0, _, _, _, hlt => False.elim (Nat.not_lt_zero _ hlt)
  | _ :: xs, i + 1, j + 1, hi, hj, hDist, hlt =>
    getElem_mem_distinct xs i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
      hDist.2 (Nat.lt_of_succ_lt_succ hlt)

private theorem natPowAdd (b : Nat) : ∀ m n : Nat, natPow b (m + n) = natPow b m * natPow b n
  | m, 0 => (Nat.mul_one _).symm
  | m, n + 1 => by
    show b * natPow b (m + n) = natPow b m * (b * natPow b n)
    rw [natPowAdd b m n, mulTurn b (natPow b m) (natPow b n)]

private theorem ltPowTwo : ∀ n : Nat, n < natPow 2 n
  | 0 => Nat.succ_pos 0
  | n + 1 => by
    have ih : n < natPow 2 n := ltPowTwo n
    have hPos : 0 < natPow 2 n := natPowTwoPos n
    show n + 1 < 2 * natPow 2 n
    rw [Nat.two_mul]
    have h1 : n + 1 ≤ natPow 2 n := ih
    have h2 : natPow 2 n < natPow 2 n + natPow 2 n := Nat.lt_add_of_pos_right hPos
    exact Nat.lt_of_le_of_lt h1 h2

private theorem natAddLe_mul {a b : Nat} (hb : 1 ≤ b) : a ≤ a * b := by
  calc a = a * 1 := (Nat.mul_one a).symm
    _ ≤ a * b := Nat.mul_le_mul_left a hb

/-! ## 1. Adaptive Query Trees & Universal Collision Lower Bound -/

/-- A `T`-step adaptive query tree asking inputs in `X` and branching on responses in `R`. -/
inductive AdaptiveQuery (X R : Type) : Nat → Type where
  | done : AdaptiveQuery X R 0
  | ask  : ∀ {n : Nat}, X → (R → AdaptiveQuery X R n) → AdaptiveQuery X R (n + 1)

/-- Execute an adaptive query tree against an oracle, returning the ordered transcript of answers. -/
def runAdaptive {X R : Type} (oracle : X → R) {T : Nat}
    (strat : AdaptiveQuery X R T) : List R :=
  match strat with
  | .done => []
  | .ask q next => oracle q :: runAdaptive oracle (next (oracle q))

/-- The transcript returned by `runAdaptive` has exact length `T`. -/
theorem runAdaptive_length {X R : Type} (oracle : X → R) {T : Nat}
    (strat : AdaptiveQuery X R T) : (runAdaptive oracle strat).length = T := by
  induction strat with
  | done => rfl
  | ask q next ih => exact congrArg Nat.succ (ih (oracle q))

/-- Turn a fixed non-adaptive list of queries into an `AdaptiveQuery` of the same length. -/
def nonAdaptiveQuery {X R : Type} : ∀ qs : List X, AdaptiveQuery X R qs.length
  | [] => .done
  | q :: qs => .ask q (fun _ => nonAdaptiveQuery qs)

/-- Running a non-adaptive query tree equals mapping the oracle over the query list. -/
theorem runAdaptive_nonAdaptive {X R : Type} (oracle : X → R) :
    ∀ qs : List X, runAdaptive oracle (nonAdaptiveQuery qs) = qs.map oracle
  | [] => rfl
  | q :: qs => congrArg (oracle q :: ·) (runAdaptive_nonAdaptive oracle qs)

/-- **Adaptive Boolean Query Collision Bound (`adaptiveBoolQueryCollides`):**
whenever `natPow 2 T < hs.length` and `hs` is duplicate-free, EVERY `T`-step adaptive Boolean query
tree produces the exact same transcript on two distinct entries of `hs`. -/
theorem adaptiveBoolQueryCollides {H X : Type}
    (eval : H → X → Bool) (T : Nat) (strat : AdaptiveQuery X Bool T)
    (hs : List H) (hDist : Distinct hs) (hLt : natPow 2 T < hs.length) :
    ∃ h₁ h₂, h₁ ∈ hs ∧ h₂ ∈ hs ∧ h₁ ≠ h₂ ∧
      runAdaptive (eval h₁) strat = runAdaptive (eval h₂) strat := by
  let M := natPow 2 T
  let codeOf : Nat → Nat := fun i =>
    if hi : i < hs.length then natOfBits (runAdaptive (eval (hs[i]'hi)) strat) else 0
  have hBound : ∀ i, i ≤ M → codeOf i < M := by
    intro i hi
    have hiLt : i < hs.length := Nat.lt_of_le_of_lt hi hLt
    change (if h : i < hs.length then natOfBits (runAdaptive (eval (hs[i]'h)) strat) else 0) < M
    rw [ditePos' hiLt]
    have hBitsLt := natOfBits_lt (runAdaptive (eval (hs[i]'hiLt)) strat)
    rw [runAdaptive_length] at hBitsLt
    exact hBitsLt
  obtain ⟨i, j, hij, hjM, hCodeEq⟩ := natPigeonholeBounded M codeOf hBound
  have hjLt : j < hs.length := Nat.lt_of_le_of_lt hjM hLt
  have hiLt : i < hs.length := Nat.lt_trans hij hjLt
  have hNatEq :
      natOfBits (runAdaptive (eval (hs[i]'hiLt)) strat) =
      natOfBits (runAdaptive (eval (hs[j]'hjLt)) strat) := by
    change (if h : i < hs.length then natOfBits (runAdaptive (eval (hs[i]'h)) strat) else 0) =
      (if h : j < hs.length then natOfBits (runAdaptive (eval (hs[j]'h)) strat) else 0) at hCodeEq
    rw [ditePos' hiLt, ditePos' hjLt] at hCodeEq
    exact hCodeEq
  have hLenEq :
      (runAdaptive (eval (hs[i]'hiLt)) strat).length =
      (runAdaptive (eval (hs[j]'hjLt)) strat).length := by
    rw [runAdaptive_length, runAdaptive_length]
  have hTrEq : runAdaptive (eval (hs[i]'hiLt)) strat = runAdaptive (eval (hs[j]'hjLt)) strat :=
    natOfBits_inj hLenEq hNatEq
  exact ⟨hs[i]'hiLt, hs[j]'hjLt, getElemMemLocal hs i hiLt, getElemMemLocal hs j hjLt,
    getElem_mem_distinct hs i j hiLt hjLt hDist hij, hTrEq⟩

/-! ## 2. Banded Strictly Lower-Triangular Unitriangular Bases & Explicit Inverse -/

/-- Number of strictly lower-triangular entries `(i, j)` with `j < i < m` and `i - j ≤ band`. -/
def bandedFreeCount (band : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => bandedFreeCount band m + natMin band m

/-- Zero band eliminates every off-diagonal degree of freedom. -/
theorem bandedFreeCount_zero : ∀ m : Nat, bandedFreeCount 0 m = 0
  | 0 => rfl
  | m + 1 => by
    show bandedFreeCount 0 m + natMin 0 m = 0
    rw [bandedFreeCount_zero m, natMinEqLeft (Nat.zero_le m)]

/-- Unbanded (`m ≤ band + 1`, i.e., `band ≥ m - 1`) counts all `natChoose2 m` strictly
lower-triangular entries. -/
theorem bandedFreeCount_full (band : Nat) :
    ∀ m : Nat, m ≤ band + 1 → bandedFreeCount band m = natChoose2 m
  | 0, _ => rfl
  | k + 1, hLe => by
    have hkLe : k ≤ band := Nat.le_of_succ_le_succ hLe
    show bandedFreeCount band k + natMin band k = natChoose2 k + k
    rw [bandedFreeCount_full band k (Nat.le_trans hkLe (Nat.le_succ band)), natMinEqRight hkLe]

/-- Monotonicity of `bandedFreeCount` in the dimension `m`. -/
theorem bandedFreeCount_mono (band : Nat) {m₁ m₂ : Nat} (h : m₁ ≤ m₂) :
    bandedFreeCount band m₁ ≤ bandedFreeCount band m₂ := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- Strictly lower-triangular coordinate index `(i, j) ↦ some pos` within the band, or `none`
outside. -/
def bandedIdx (band : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | m + 1, i, j =>
    if i = m then
      if m - natMin band m ≤ j then
        if j < m then some (bandedFreeCount band m + (j - (m - natMin band m))) else none
      else none
    else bandedIdx band m i j

/-- Soundness of `bandedIdx`: every returned position lies in `[0, bandedFreeCount band m)` and
every pair lies strictly inside the band `j < i < m ∧ i - j ≤ band`. -/
theorem bandedIdx_sound (band : Nat) :
    ∀ (m i j pos : Nat), bandedIdx band m i j = some pos →
      j < i ∧ i < m ∧ i - j ≤ band ∧ pos < bandedFreeCount band m
  | 0, _, _, _, h => nomatch h
  | m + 1, i, j, pos, h =>
    match Nat.decEq i m with
    | isFalse hNe =>
      have hPrev : bandedIdx band m i j = some pos :=
        (iteNeg' hNe).symm.trans h
      let ⟨h1, h2, h3, h4⟩ := bandedIdx_sound band m i j pos hPrev
      ⟨h1, Nat.lt_trans h2 (Nat.lt_succ_self m), h3,
        Nat.lt_of_lt_of_le h4 (Nat.le_add_right _ _)⟩
    | isTrue hEq =>
      have h1 : (if m - natMin band m ≤ j then
          if j < m then some (bandedFreeCount band m + (j - (m - natMin band m))) else none
        else none) = some pos :=
        (itePos' hEq).symm.trans h
      match Nat.decLe (m - natMin band m) j with
      | isFalse hLoNot =>
        nomatch ((iteNeg' hLoNot).symm.trans h1)
      | isTrue hLoLe =>
        have h2 : (if j < m then some (bandedFreeCount band m + (j - (m - natMin band m))) else none) = some pos :=
          (itePos' hLoLe).symm.trans h1
        match Nat.decLt j m with
        | isFalse hLtNot =>
          nomatch ((iteNeg' hLtNot).symm.trans h2)
        | isTrue hJm =>
          have hPosEq : bandedFreeCount band m + (j - (m - natMin band m)) = pos :=
            Option.some.inj ((itePos' hJm).symm.trans h2)
          have hDiffLeMin : m - j ≤ natMin band m := by
            have hTot : m - natMin band m + natMin band m = m :=
              subAddCancel (natMinLeRight band m)
            have hBound : m ≤ j + natMin band m :=
              Nat.le_trans (Nat.le_of_eq hTot.symm) (Nat.add_le_add_right hLoLe (natMin band m))
            exact subLeOfLeAdd hBound
          have hDiffBand : m - j ≤ band := Nat.le_trans hDiffLeMin (natMinLeLeft band m)
          have hOffLt : j - (m - natMin band m) < natMin band m := by
            have hSum : (m - natMin band m) + (j - (m - natMin band m)) = j := addSubOfLe hLoLe
            have hTot : (m - natMin band m) + natMin band m = m :=
              subAddCancel (natMinLeRight band m)
            have hCmp : (m - natMin band m) + (j - (m - natMin band m)) <
                (m - natMin band m) + natMin band m := by
              rw [hSum, hTot]
              exact hJm
            exact ltOfAddLtAddLeft hCmp
          have hPosLt : pos < bandedFreeCount band (m + 1) := by
            rw [← hPosEq]
            exact Nat.add_lt_add_left hOffLt (bandedFreeCount band m)
          hEq.symm ▸ ⟨hJm, Nat.lt_succ_self m, hDiffBand, hPosLt⟩

/-- Inverse lookup: maps every position `pos < bandedFreeCount band m` to its unique banded pair
`(i, j)`. -/
def bandedPairAt (band : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | m + 1, pos =>
    if pos < bandedFreeCount band m then bandedPairAt band m pos
    else (m, (m - natMin band m) + (pos - bandedFreeCount band m))

/-- Round-trip: `bandedIdx` recovers every `pos < bandedFreeCount band m` from `bandedPairAt`. -/
theorem bandedIdx_pairAt (band : Nat) :
    ∀ (m pos : Nat), pos < bandedFreeCount band m →
      let p := bandedPairAt band m pos
      bandedIdx band m p.1 p.2 = some pos
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | m + 1, pos, h => by
    cases Nat.decLt pos (bandedFreeCount band m) with
    | isTrue hLt =>
      have hPairEq : bandedPairAt band (m + 1) pos = bandedPairAt band m pos := by
        conv => lhs; unfold bandedPairAt
        rw [itePos' hLt]
      show bandedIdx band (m + 1) (bandedPairAt band (m + 1) pos).1
        (bandedPairAt band (m + 1) pos).2 = some pos
      rw [hPairEq]
      have ih := bandedIdx_pairAt band m pos hLt
      have ⟨_, hIM, _, _⟩ := bandedIdx_sound band m (bandedPairAt band m pos).1
        (bandedPairAt band m pos).2 pos ih
      have hNe : (bandedPairAt band m pos).1 ≠ m := Nat.ne_of_lt hIM
      unfold bandedIdx
      rw [iteNeg' hNe]
      exact ih
    | isFalse hGe =>
      have hPairEq : bandedPairAt band (m + 1) pos =
          (m, (m - natMin band m) + (pos - bandedFreeCount band m)) := by
        conv => lhs; unfold bandedPairAt
        exact iteNeg' hGe
      show bandedIdx band (m + 1) (bandedPairAt band (m + 1) pos).1
        (bandedPairAt band (m + 1) pos).2 = some pos
      rw [hPairEq]
      have hLoGe : bandedFreeCount band m ≤ pos := Nat.ge_of_not_lt hGe
      have hOffLt : pos - bandedFreeCount band m < natMin band m := by
        have hSum : bandedFreeCount band m + (pos - bandedFreeCount band m) = pos :=
          addSubOfLe hLoGe
        exact ltOfAddLtAddLeft (hSum.symm ▸ h)
      let lo := m - natMin band m
      have hLoLe : lo ≤ lo + (pos - bandedFreeCount band m) := Nat.le_add_right _ _
      have hJlt : lo + (pos - bandedFreeCount band m) < m := by
        have hTot : lo + natMin band m = m := subAddCancel (natMinLeRight band m)
        calc lo + (pos - bandedFreeCount band m)
            < lo + natMin band m := Nat.add_lt_add_left hOffLt lo
          _ = m := hTot
      have hStep1 : bandedIdx band (m + 1) m (lo + (pos - bandedFreeCount band m)) =
          (if lo ≤ lo + (pos - bandedFreeCount band m) then
            if lo + (pos - bandedFreeCount band m) < m then
              some (bandedFreeCount band m + ((lo + (pos - bandedFreeCount band m)) - lo))
            else none
          else none) := itePos' rfl
      have hStep2 : (if lo ≤ lo + (pos - bandedFreeCount band m) then
            if lo + (pos - bandedFreeCount band m) < m then
              some (bandedFreeCount band m + ((lo + (pos - bandedFreeCount band m)) - lo))
            else none
          else none) =
          (if lo + (pos - bandedFreeCount band m) < m then
            some (bandedFreeCount band m + ((lo + (pos - bandedFreeCount band m)) - lo))
          else none) := itePos' hLoLe
      have hStep3 : (if lo + (pos - bandedFreeCount band m) < m then
            some (bandedFreeCount band m + ((lo + (pos - bandedFreeCount band m)) - lo))
          else none) =
          some (bandedFreeCount band m + ((lo + (pos - bandedFreeCount band m)) - lo)) :=
        itePos' hJlt
      have hSubEq : (lo + (pos - bandedFreeCount band m)) - lo = pos - bandedFreeCount band m :=
        addSubCancelLeft lo (pos - bandedFreeCount band m)
      have hStep4 : bandedFreeCount band m + ((lo + (pos - bandedFreeCount band m)) - lo) = pos := by
        rw [hSubEq, addSubOfLe hLoGe]
      exact hStep1.trans (hStep2.trans (hStep3.trans (congrArg some hStep4)))

/-- Strictly lower-triangular matrix decoded from a natural code `code < 2 ^ bandedFreeCount band m`. -/
def matOfCode (band m code i j : Nat) : Bool :=
  match bandedIdx band m i j with
  | some pos => bitAt code pos
  | none => false

/-- Distinct banded matrix codes disagree at an explicit banded entry `(i, j)`. -/
theorem matOfCode_ne_of_ne (band m : Nat) {c₁ c₂ : Nat}
    (hc₁ : c₁ < natPow 2 (bandedFreeCount band m))
    (hc₂ : c₂ < natPow 2 (bandedFreeCount band m))
    (hNe : c₁ ≠ c₂) :
    ∃ i j, j < i ∧ i < m ∧ i - j ≤ band ∧ matOfCode band m c₁ i j ≠ matOfCode band m c₂ i j := by
  obtain ⟨pos, hPosLt, hBitNe⟩ := findDiffBit (bandedFreeCount band m) c₁ c₂ hc₁ hc₂ hNe
  let p := bandedPairAt band m pos
  have hIdx : bandedIdx band m p.1 p.2 = some pos := bandedIdx_pairAt band m pos hPosLt
  obtain ⟨hJi, hIm, hBand, _⟩ := bandedIdx_sound band m p.1 p.2 pos hIdx
  refine ⟨p.1, p.2, hJi, hIm, hBand, ?_⟩
  unfold matOfCode
  rw [hIdx]
  exact hBitNe

/-- Invertible lower-unitriangular action `(L v)_i = v_i ⊕ ⨁_{j < i} U_{i,j} v_j`. -/
def unitriangularMat (U : Nat → Nat → Bool) (v : Nat → Bool) (i : Nat) : Bool :=
  xorB (v i) (foldXor i (fun j => andB (U i j) (v j)))

/-- Partial forward-substitution builder computing coordinates `0..k-1` of `(I + U)⁻¹ w`. -/
def unitriangularInvStep (U : Nat → Nat → Bool) (w : Nat → Bool) : Nat → (Nat → Bool)
  | 0 => fun _ => false
  | k + 1 =>
    let prev := unitriangularInvStep U w k
    let val := xorB (w k) (foldXor k (fun j => andB (U k j) (prev j)))
    fun i => if i = k then val else prev i

/-- Explicit forward-substitution inverse `(I + U)⁻¹ w`. -/
def unitriangularInv (U : Nat → Nat → Bool) (w : Nat → Bool) (i : Nat) : Bool :=
  unitriangularInvStep U w (i + 1) i

private theorem unitriangularInvStep_stable (U : Nat → Nat → Bool) (w : Nat → Bool) :
    ∀ {k k' j : Nat}, j < k → k ≤ k' →
      unitriangularInvStep U w k' j = unitriangularInvStep U w k j
  | _, _, _, _, .refl => rfl
  | k, k' + 1, j, hjk, .step hLe => by
    have hNe : j ≠ k' := Nat.ne_of_lt (Nat.lt_of_lt_of_le hjk hLe)
    show (if j = k' then _ else unitriangularInvStep U w k' j) = unitriangularInvStep U w k j
    rw [iteNeg' hNe]
    exact unitriangularInvStep_stable U w hjk hLe

private theorem unitriangularInv_unfold (U : Nat → Nat → Bool) (w : Nat → Bool) (i : Nat) :
    unitriangularInv U w i =
      xorB (w i) (foldXor i (fun j => andB (U i j) (unitriangularInv U w j))) := by
  unfold unitriangularInv
  conv => lhs; unfold unitriangularInvStep
  dsimp only
  rw [itePos' rfl]
  apply congrArg (xorB (w i))
  apply foldXor_congr
  intro j hj
  apply congrArg (andB (U i j))
  exact unitriangularInvStep_stable U w (Nat.lt_succ_self j) hj

/-- Left inverse law: `(I + U) ((I + U)⁻¹ w) = w` coordinatewise. -/
theorem unitriangularInv_left (U : Nat → Nat → Bool) (w : Nat → Bool) (i : Nat) :
    unitriangularMat U (unitriangularInv U w) i = w i := by
  unfold unitriangularMat
  rw [unitriangularInv_unfold U w i]
  exact xorB_cancel_right (w i) (foldXor i (fun j => andB (U i j) (unitriangularInv U w j)))

private theorem unitriangularInv_right_aux (U : Nat → Nat → Bool) (v : Nat → Bool) :
    ∀ k : Nat, ∀ i : Nat, i < k → unitriangularInv U (unitriangularMat U v) i = v i
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | k + 1, i, hLt => by
    rw [unitriangularInv_unfold U (unitriangularMat U v) i]
    have hSumEq :
        foldXor i (fun j => andB (U i j) (unitriangularInv U (unitriangularMat U v) j)) =
        foldXor i (fun j => andB (U i j) (v j)) := by
      apply foldXor_congr
      intro j hj
      apply congrArg (andB (U i j))
      exact unitriangularInv_right_aux U v k j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hLt))
    rw [hSumEq]
    unfold unitriangularMat
    exact xorB_cancel_right (v i) (foldXor i (fun j => andB (U i j) (v j)))

/-- Right inverse law: `(I + U)⁻¹ ((I + U) v) = v` coordinatewise. -/
theorem unitriangularInv_right (U : Nat → Nat → Bool) (v : Nat → Bool) (i : Nat) :
    unitriangularInv U (unitriangularMat U v) i = v i :=
  unitriangularInv_right_aux U v (i + 1) i (Nat.lt_succ_self i)

/-- Exogenous bilinear XOR-of-ANDs template decomposable up to lower-unitriangular basis change
`L = I + U` acting on the `v`-half: `⨁_{i < m} c_i ∧ (u_i ∧ (L v)_i)`. -/
def decomposableBilinear (m : Nat) (U : Nat → Nat → Bool) (c u v : Nat → Bool) : Bool :=
  foldXor m (fun i => andB (c i) (andB (u i) (unitriangularMat U v i)))

/-- Reading a basis pair `(basisVec i, basisVec j)` with `j < i < m` under unit weights reveals
entry `U i j` directly. -/
theorem decomposableBilinear_basis_entry (m : Nat) (U : Nat → Nat → Bool)
    {i j : Nat} (hJi : j < i) (hIm : i < m) :
    decomposableBilinear m U (fun _ => true) (basisVec i) (basisVec j) = U i j := by
  unfold decomposableBilinear
  have h1 : foldXor m (fun r => andB true (andB (basisVec i r) (unitriangularMat U (basisVec j) r))) =
      foldXor m (fun r => andB (unitriangularMat U (basisVec j) r) (basisVec i r)) := by
    apply foldXor_congr
    intro r _
    rw [andB_true_left]
    cases basisVec i r <;> cases unitriangularMat U (basisVec j) r <;> rfl
  rw [h1, foldXor_basis_lt (unitriangularMat U (basisVec j)) i m hIm]
  unfold unitriangularMat
  rw [basisVec_other (Nat.ne_of_lt hJi), xorB_false_left]
  exact foldXor_basis_lt (U i) j i hJi

/-! ## 3. Known Basis: Linear `m`-Probe Recovery -/

/-- **Known-Basis Linear Probe Recovery (`knownBasisLinearProbes`):**
when the lower-unitriangular basis change `U` is known, agreeing on the `m` probes
`(basisVec i, unitriangularInv U (basisVec i))` forces agreement on every input pair `(u, v)`. -/
theorem knownBasisLinearProbes (m : Nat) (U : Nat → Nat → Bool) (c₁ c₂ : Nat → Bool)
    (hProbes : ∀ i, i < m →
      decomposableBilinear m U c₁ (basisVec i) (unitriangularInv U (basisVec i)) =
      decomposableBilinear m U c₂ (basisVec i) (unitriangularInv U (basisVec i))) :
    ∀ u v : Nat → Bool,
      decomposableBilinear m U c₁ u v = decomposableBilinear m U c₂ u v := by
  have evalProbe : ∀ (c : Nat → Bool) (i : Nat), i < m →
      decomposableBilinear m U c (basisVec i) (unitriangularInv U (basisVec i)) = c i := by
    intro c i hi
    unfold decomposableBilinear
    have hEq :
        foldXor m (fun r => andB (c r) (andB (basisVec i r)
          (unitriangularMat U (unitriangularInv U (basisVec i)) r))) =
        foldXor m (fun r => andB (c r) (basisVec i r)) := by
      apply foldXor_congr
      intro r _
      rw [unitriangularInv_left U (basisVec i) r, andB_self]
    rw [hEq, foldXor_basis_lt c i m hi]
  intro u v
  unfold decomposableBilinear
  apply foldXor_congr
  intro i hi
  have hcEq : c₁ i = c₂ i :=
    (evalProbe c₁ i hi).symm.trans ((hProbes i hi).trans (evalProbe c₂ i hi))
  rw [hcEq]

/-! ## 4. Configuration & Representation / Adaptive-Query Discovery Walls -/

/-- Pure numeric configuration for unknown-basis decomposition discovery (no mechanism `Bool`
flags). -/
structure DecompCfg where
  m      : Nat
  band   : Nat
  capBit : Nat
  queryT : Nat

/-- Number of hypotheses in the banded unitriangular family. -/
def bandedHypothesisCount (cfg : DecompCfg) : Nat :=
  natPow 2 (bandedFreeCount cfg.band cfg.m)

/-- Representation capacity corresponding to `cfg.capBit` bits. -/
def repCap (cfg : DecompCfg) : Nat :=
  natPow 2 cfg.capBit

/-- **Unknown-Basis Representation Wall (`unknownBasisRepresentationWall`):**
instantiates `ConflictVarietyWall.conflictVarietyPigeonholeWall` for basis identification over
`K = 2 ^ bandedFreeCount cfg.band cfg.m` pairwise conflicting banded bases whenever
`cfg.capBit < bandedFreeCount cfg.band cfg.m`. -/
theorem unknownBasisRepresentationWall (cfg : DecompCfg)
    (hLtBit : cfg.capBit < bandedFreeCount cfg.band cfg.m)
    (q : Nat → Nat)
    (hBound : ∀ k, k < bandedHypothesisCount cfg → q k < repCap cfg) :
    let K := bandedHypothesisCount cfg
    let OK : Nat → (Nat → Nat → Bool) → Prop :=
      fun k a => ∀ i j, j < i → i < cfg.m → i - j ≤ cfg.band →
        a i j = matOfCode cfg.band cfg.m k i j
    ∃ k₁ k₂,
      k₁ < k₂ ∧ k₂ < K ∧ q k₁ = q k₂ ∧
      (∀ a, ¬ (OK k₁ a ∧ OK k₂ a)) ∧
      (¬ Response.Shared (fun k => k < K) q OK) ∧
      (¬ ∃ π : Nat → (Nat → Nat → Bool), ∀ k, k < K → OK k (π (q k))) ∧
      (∀ π : Nat → (Nat → Nat → Bool), (OK k₁ (π (q k₁)) ∨ OK k₂ (π (q k₂))) →
        let prefixOf : Nat → Nat → Nat := fun _ k => q k
        let D : Nat → Prop := fun k => k < K
        let Safe : Nat → Prop := fun k => OK k (π (q k))
        PrefixSplit prefixOf D Safe 0 ∧
        (∀ alarm : Nat → Bool, SoundAlarm prefixOf D Safe 0 alarm →
          ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf 0 b) = false) ∧
        ¬ ExactPrefixCert prefixOf D Safe 0) := by
  intro K OK
  have hConflict : PairwiseConflicting OK (fun k => k) K := by
    intro k₁ k₂ hk₁ hk₂ hNe a ⟨h₁, h₂⟩
    obtain ⟨i, j, hJi, hIm, hBand, hDiff⟩ := matOfCode_ne_of_ne cfg.band cfg.m hk₁ hk₂ hNe
    exact hDiff ((h₁ i j hJi hIm hBand).symm.trans (h₂ i j hJi hIm hBand))
  have hLt : repCap cfg < K := natPowStrictMonoExp (Nat.le_refl 2) hLtBit
  exact conflictVarietyPigeonholeWall OK (fun k => k) q (repCap cfg) K hConflict hBound hLt

private theorem stepsDistinct : ∀ (start len : Nat), Distinct (steps start len)
  | _, 0 => trivial
  | start, len + 1 => by
    refine ⟨?_, stepsDistinct (start + 1) len⟩
    intro hMem
    have ⟨hGe, _⟩ := betweenOfMemSteps hMem
    exact Nat.lt_irrefl start hGe

/-- **Unknown-Basis Adaptive Query Wall (`unknownBasisAdaptiveQueryWall`):**
whenever `cfg.queryT < bandedFreeCount cfg.band cfg.m`, ANY adaptive Boolean query tree `strat` of
depth `cfg.queryT` collides on two distinct banded basis codes `k₁ ≠ k₂` whose bilinear functions
disagree on a basis probe `(basisVec i, basisVec j)`, refuting shared responses and exact prefix
certificates and blinding every sound alarm. -/
theorem unknownBasisAdaptiveQueryWall (cfg : DecompCfg)
    (hLtT : cfg.queryT < bandedFreeCount cfg.band cfg.m)
    (strat : AdaptiveQuery ((Nat → Bool) × (Nat → Bool)) Bool cfg.queryT) :
    let K := bandedHypothesisCount cfg
    let eval : Nat → ((Nat → Bool) × (Nat → Bool)) → Bool :=
      fun k p => decomposableBilinear cfg.m (matOfCode cfg.band cfg.m k) (fun _ => true) p.1 p.2
    let tr : Nat → List Bool := fun k => runAdaptive (eval k) strat
    ∃ k₁ k₂ i j,
      k₁ < K ∧ k₂ < K ∧ k₁ ≠ k₂ ∧
      j < i ∧ i < cfg.m ∧ i - j ≤ cfg.band ∧
      tr k₁ = tr k₂ ∧
      eval k₁ (basisVec i, basisVec j) ≠ eval k₂ (basisVec i, basisVec j) ∧
      (¬ Response.Shared (fun k => k < K) tr
        (fun k a => a = eval k (basisVec i, basisVec j))) ∧
      (∀ π : List Bool → Bool,
        let prefixOf : Nat → Nat → List Bool := fun _ k => tr k
        let D : Nat → Prop := fun k => k < K
        let Safe : Nat → Prop := fun k => π (tr k) = eval k (basisVec i, basisVec j)
        (Safe k₁ ∨ Safe k₂) →
        PrefixSplit prefixOf D Safe 0 ∧
        (∀ alarm : List Bool → Bool, SoundAlarm prefixOf D Safe 0 alarm →
          ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf 0 b) = false) ∧
        ¬ ExactPrefixCert prefixOf D Safe 0) := by
  intro K eval tr
  have hDist : Distinct (steps 0 K) := stepsDistinct 0 K
  have hLen : natPow 2 cfg.queryT < (steps 0 K).length := by
    rw [stepsLengthLocal]
    exact natPowStrictMonoExp (Nat.le_refl 2) hLtT
  obtain ⟨k₁, k₂, hk₁Mem, hk₂Mem, hNe, hTrEq⟩ :=
    adaptiveBoolQueryCollides eval cfg.queryT strat (steps 0 K) hDist hLen
  have hk₁Lt : k₁ < K := by
    have h := (betweenOfMemSteps hk₁Mem).2
    rw [Nat.zero_add] at h
    exact h
  have hk₂Lt : k₂ < K := by
    have h := (betweenOfMemSteps hk₂Mem).2
    rw [Nat.zero_add] at h
    exact h
  obtain ⟨i, j, hJi, hIm, hBand, hMatDiff⟩ :=
    matOfCode_ne_of_ne cfg.band cfg.m hk₁Lt hk₂Lt hNe
  have hEvalDiff : eval k₁ (basisVec i, basisVec j) ≠ eval k₂ (basisVec i, basisVec j) := by
    dsimp only [eval]
    rw [decomposableBilinear_basis_entry cfg.m _ hJi hIm,
        decomposableBilinear_basis_entry cfg.m _ hJi hIm]
    exact hMatDiff
  have hNoShared :
      ¬ Response.Shared (fun k => k < K) tr (fun k a => a = eval k (basisVec i, basisVec j)) :=
    Response.conflict hk₁Lt hk₂Lt hTrEq (fun _ h₁ h₂ => hEvalDiff (h₁.symm.trans h₂))
  refine ⟨k₁, k₂, i, j, hk₁Lt, hk₂Lt, hNe, hJi, hIm, hBand, hTrEq, hEvalDiff, hNoShared, ?_⟩
  intro π prefixOf D Safe hOne
  have hSplit : PrefixSplit prefixOf D Safe 0 := by
    cases hOne with
    | inl hS₁ =>
      have hNotS₂ : ¬ Safe k₂ := fun hS₂ =>
        hEvalDiff (hS₁.symm.trans ((congrArg π hTrEq).trans hS₂))
      exact ⟨k₁, k₂, hk₁Lt, hk₂Lt, hTrEq, hS₁, hNotS₂⟩
    | inr hS₂ =>
      have hNotS₁ : ¬ Safe k₁ := fun hS₁ =>
        hEvalDiff (hS₁.symm.trans ((congrArg π hTrEq).trans hS₂))
      exact ⟨k₂, k₁, hk₂Lt, hk₁Lt, hTrEq.symm, hS₂, hNotS₁⟩
  exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound,
    splitRefutesExactCert hSplit⟩

/-! ## 5. Quadratic Discovery Closes Linear Budgets -/

/-- **Quadratic Discovery Closes Linear Budget (`quadraticDiscoveryClosesLinearBudget`):**
at explicit dimension `m* = 2 * (u0 + r) + 2`, the linear bit budget `u0 + r * m*` is strictly
smaller than `natChoose2 m*`, firing both `unknownBasisRepresentationWall` and
`unknownBasisAdaptiveQueryWall` at full bandwidth `band := m* - 1`. -/
theorem quadraticDiscoveryClosesLinearBudget (u0 r : Nat) :
    let mStar := 2 * (u0 + r) + 2
    let cfg : DecompCfg := ⟨mStar, mStar - 1, u0 + r * mStar, u0 + r * mStar⟩
    u0 + r * mStar < natChoose2 mStar ∧
    bandedFreeCount cfg.band cfg.m = natChoose2 mStar ∧
    cfg.capBit < bandedFreeCount cfg.band cfg.m ∧
    cfg.queryT < bandedFreeCount cfg.band cfg.m := by
  intro mStar cfg
  have hmGe1 : 1 ≤ mStar := Nat.succ_le_succ (Nat.zero_le _)
  have hSub : mStar - 1 = 2 * (u0 + r) + 1 := addSubCancel (2 * (u0 + r) + 1) 1
  have hScaled : 2 * (u0 + r * mStar) < 2 * natChoose2 mStar := by
    rw [twoMulChoose2 mStar, hSub]
    have hL : 2 * (u0 + r * mStar) ≤ 2 * (u0 + r) * mStar := by
      have hu : u0 ≤ u0 * mStar := natAddLe_mul hmGe1
      have h1 : u0 + r * mStar ≤ u0 * mStar + r * mStar :=
        Nat.add_le_add_right hu (r * mStar)
      have h2 : u0 * mStar + r * mStar = (u0 + r) * mStar := (addMulSplit u0 r mStar).symm
      rw [mulAssocNat 2 (u0 + r) mStar]
      exact Nat.mul_le_mul_left 2 (h2 ▸ h1)
    have hR : mStar * (2 * (u0 + r) + 1) = 2 * (u0 + r) * mStar + mStar := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm mStar (2 * (u0 + r))]
    have hmPos : 0 < mStar := Nat.succ_pos _
    rw [hR]
    exact Nat.lt_of_le_of_lt hL (Nat.lt_add_of_pos_right hmPos)
  have hLt : u0 + r * mStar < natChoose2 mStar := ltOfMulLtMulLeft hScaled
  have hBandEq : bandedFreeCount cfg.band cfg.m = natChoose2 mStar := by
    apply bandedFreeCount_full (mStar - 1) mStar
    rw [hSub]
    exact Nat.le_refl _
  exact ⟨hLt, hBandEq, hBandEq ▸ hLt, hBandEq ▸ hLt⟩

/-! ## 6. Distinct Bases Disagree on at Least One Quarter of All Input Pairs -/

/-- Set bit `i` of Boolean vector `v` to `b`. -/
def setBit (i : Nat) (b : Bool) (v : Nat → Bool) (j : Nat) : Bool :=
  if j = i then b else v j

/-- Flip bit `i` of Boolean vector `v`. -/
def flipBit (i : Nat) (v : Nat → Bool) (j : Nat) : Bool :=
  if j = i then !(v j) else v j

/-- Enumeration of all `2 ^ m` Boolean vectors on coordinates `0..m-1`. -/
def allVecs : Nat → List (Nat → Bool)
  | 0 => [fun _ => false]
  | m + 1 => (allVecs m).map (setBit m false) ++ (allVecs m).map (setBit m true)

/-- Exact size of `allVecs m`. -/
theorem allVecs_length : ∀ m : Nat, (allVecs m).length = natPow 2 m
  | 0 => rfl
  | m + 1 => by
    show ((allVecs m).map (setBit m false) ++ (allVecs m).map (setBit m true)).length =
      2 * natPow 2 m
    rw [listAppendLength, mapLengthLocal, mapLengthLocal, allVecs_length m, Nat.two_mul]

private theorem foldXor_setBit_eq (m i : Nat) (b : Bool) (v : Nat → Bool) (g : Nat → Bool)
    (hi : i < m) :
    foldXor m (fun k => andB (setBit i b v k) (g k)) =
      xorB (andB (xorB b (v i)) (g i)) (foldXor m (fun k => andB (v k) (g k))) := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    cases Nat.decEq k i with
    | isTrue hEq =>
      subst hEq
      have hTail :
          foldXor k (fun j => andB (setBit k b v j) (g j)) =
          foldXor k (fun j => andB (v j) (g j)) := by
        apply foldXor_congr
        intro j hj
        unfold setBit
        rw [iteNeg' (Nat.ne_of_lt hj)]
      have hHead : setBit k b v k = b := by
        unfold setBit
        rw [itePos' rfl]
      show xorB (andB (setBit k b v k) (g k))
          (foldXor k (fun j => andB (setBit k b v j) (g j))) =
        xorB (andB (xorB b (v k)) (g k))
          (xorB (andB (v k) (g k)) (foldXor k (fun j => andB (v j) (g j))))
      rw [hHead, hTail, ← xorB_assoc]
      apply congrArg (fun z => xorB z (foldXor k (fun j => andB (v j) (g j))))
      cases b <;> cases v k <;> cases g k <;> rfl
    | isFalse hNe =>
      have hiLtK : i < k :=
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | .inl h => h
        | .inr hEq => False.elim (hNe hEq.symm)
      show xorB (andB (setBit i b v k) (g k))
          (foldXor k (fun j => andB (setBit i b v j) (g j))) =
        xorB (andB (xorB b (v i)) (g i))
          (xorB (andB (v k) (g k)) (foldXor k (fun j => andB (v j) (g j))))
      have hHead : setBit i b v k = v k := by
        unfold setBit
        rw [iteNeg' hNe]
      rw [hHead, ih hiLtK]
      rw [← xorB_assoc, xorB_comm (andB (v k) (g k)), xorB_assoc]

private theorem twoMulCountLinear (m i : Nat) (g : Nat → Bool) (hi : i < m) (hgi : g i = true) :
    2 * countTrue (fun v => foldXor m (fun k => andB (v k) (g k))) (allVecs m) = natPow 2 m := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    let f : (Nat → Bool) → Bool := fun v => foldXor (k + 1) (fun j => andB (v j) (g j))
    let fPrev : (Nat → Bool) → Bool := fun v => foldXor k (fun j => andB (v j) (g j))
    have hSplit :
        countTrue f (allVecs (k + 1)) =
        countTrue (fun v => f (setBit k false v)) (allVecs k) +
        countTrue (fun v => f (setBit k true v)) (allVecs k) := by
      show countTrue f ((allVecs k).map (setBit k false) ++ (allVecs k).map (setBit k true)) = _
      rw [countTrue_append, countTrue_map, countTrue_map]
    have hFalseEq : ∀ v, f (setBit k false v) = fPrev v := by
      intro v
      show xorB (andB (setBit k false v k) (g k))
          (foldXor k (fun j => andB (setBit k false v j) (g j))) = fPrev v
      unfold setBit
      rw [itePos' rfl, andB_false_left, xorB_false_left]
      apply foldXor_congr
      intro j hj
      rw [iteNeg' (Nat.ne_of_lt hj)]
    have hTrueEq : ∀ v, f (setBit k true v) = xorB (g k) (fPrev v) := by
      intro v
      show xorB (andB (setBit k true v k) (g k))
          (foldXor k (fun j => andB (setBit k true v j) (g j))) = xorB (g k) (fPrev v)
      unfold setBit
      rw [itePos' rfl, andB_true_left]
      apply congrArg (xorB (g k))
      apply foldXor_congr
      intro j hj
      rw [iteNeg' (Nat.ne_of_lt hj)]
    have hSumEq :
        countTrue f (allVecs (k + 1)) =
        countTrue fPrev (allVecs k) +
        countTrue (fun v => xorB (g k) (fPrev v)) (allVecs k) := by
      rw [hSplit, countTrue_congr _ _ _ (fun v _ => hFalseEq v),
          countTrue_congr _ _ _ (fun v _ => hTrueEq v)]
    show 2 * countTrue f (allVecs (k + 1)) = 2 * natPow 2 k
    rw [hSumEq]
    cases Nat.decEq i k with
    | isTrue hEq =>
      subst hEq
      have hNotEq : countTrue (fun v => xorB (g i) (fPrev v)) (allVecs i) =
          countTrue (fun v => !(fPrev v)) (allVecs i) := by
        apply countTrue_congr
        intro v _
        rw [hgi]
        cases fPrev v <;> rfl
      rw [hNotEq, countTrue_add_not, allVecs_length]
    | isFalse hNe =>
      have hiLtK : i < k :=
        match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | .inl h => h
        | .inr hEq => False.elim (hNe hEq)
      have hIH : 2 * countTrue fPrev (allVecs k) = natPow 2 k := ih hiLtK
      have hSecond : 2 * countTrue (fun v => xorB (g k) (fPrev v)) (allVecs k) = natPow 2 k := by
        cases hgk : g k with
        | false =>
          rw [countTrue_congr _ fPrev _ (fun v _ => xorB_false_left (fPrev v))]
          exact hIH
        | true =>
          have hNotEq : countTrue (fun v => xorB true (fPrev v)) (allVecs k) =
              countTrue (fun v => !(fPrev v)) (allVecs k) := by
            apply countTrue_congr
            intro v _
            cases fPrev v <;> rfl
          rw [hNotEq]
          have hSum := countTrue_add_not fPrev (allVecs k)
          rw [allVecs_length] at hSum
          have hTwo : 2 * countTrue fPrev (allVecs k) +
              2 * countTrue (fun v => !(fPrev v)) (allVecs k) = 2 * natPow 2 k := by
            rw [← mulAddNat, hSum]
          rw [hIH] at hTwo
          have hSub : 2 * natPow 2 k = natPow 2 k + natPow 2 k := Nat.two_mul _
          rw [hSub] at hTwo
          exact addLeftCancel hTwo
      rw [mulAddNat, hIH, hSecond, ← Nat.two_mul]

/-- Number of Boolean input pairs `(u, v) ∈ allVecs m × allVecs m` where `U₁` and `U₂` yield
different bilinear outputs under weights `c`. -/
def countDisagree (m : Nat) (U₁ U₂ : Nat → Nat → Bool) (c : Nat → Bool) : Nat :=
  (allVecs m).foldl (fun acc v =>
    acc + countTrue (fun u =>
      xorB (decomposableBilinear m U₁ c u v) (decomposableBilinear m U₂ c u v)) (allVecs m)) 0

private theorem foldlAddShift {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (a : Nat), xs.foldl (fun acc x => acc + f x) a = a + xs.foldl (fun acc x => acc + f x) 0
  | [], a => (Nat.add_zero a).symm
  | x :: xs, a => by
    show xs.foldl (fun acc y => acc + f y) (a + f x) =
      a + xs.foldl (fun acc y => acc + f y) (0 + f x)
    rw [foldlAddShift f xs (a + f x), foldlAddShift f xs (0 + f x), Nat.zero_add, Nat.add_assoc]

private theorem twoMulFoldlLower {α : Type} (p : α → Bool) (f : α → Nat) (M : Nat)
    (hHit : ∀ x, p x = true → 2 * f x = M) :
    ∀ xs : List α, countTrue p xs * M ≤ 2 * xs.foldl (fun acc x => acc + f x) 0
  | [] => by
    show 0 * M ≤ 2 * 0
    rw [Nat.zero_mul]
    exact Nat.zero_le _
  | x :: xs => by
    have ih := twoMulFoldlLower p f M hHit xs
    rw [show (x :: xs).foldl (fun acc y => acc + f y) 0 =
        f x + xs.foldl (fun acc y => acc + f y) 0 from by
      show xs.foldl (fun acc y => acc + f y) (0 + f x) = _
      rw [Nat.zero_add, foldlAddShift f xs (f x)]]
    rw [mulAddNat]
    show (b2n (p x) + countTrue p xs) * M ≤ _
    rw [addMulSplit]
    cases hp : p x with
    | false =>
      show 0 * M + countTrue p xs * M ≤ _
      rw [Nat.zero_mul, Nat.zero_add]
      exact Nat.le_trans ih (Nat.le_add_left _ _)
    | true =>
      have hM : 2 * f x = M := hHit x hp
      show 1 * M + countTrue p xs * M ≤ 2 * f x + 2 * xs.foldl (fun acc y => acc + f y) 0
      rw [Nat.one_mul, hM]
      exact Nat.add_le_add_left ih M

/-- **One-Quarter Disagreement Lower Bound (`distinctBasesDisagreeQuarter`):**
for any two strictly lower-triangular bases `U₁, U₂` differing at some entry `(i₀, j₀)` with
`j₀ < i₀ < m` and unit weights `c := fun _ => true`, they disagree on at least one quarter of all
`2 ^ (2 * m)` Boolean input pairs `(u, v)`. -/
theorem distinctBasesDisagreeQuarter (m : Nat) (U₁ U₂ : Nat → Nat → Bool)
    (hDiff : ∃ i₀ j₀, j₀ < i₀ ∧ i₀ < m ∧ U₁ i₀ j₀ ≠ U₂ i₀ j₀) :
    natPow 2 (2 * m) ≤ 4 * countDisagree m U₁ U₂ (fun _ => true) := by
  obtain ⟨i₀, j₀, hj₀, hi₀, hNe⟩ := hDiff
  let D : Nat → Nat → Bool := fun i j => xorB (U₁ i j) (U₂ i j)
  let g : (Nat → Bool) → Nat → Bool := fun v i => foldXor i (fun j => andB (D i j) (v j))
  have hDiffForm : ∀ u v,
      xorB (decomposableBilinear m U₁ (fun _ => true) u v)
           (decomposableBilinear m U₂ (fun _ => true) u v) =
      foldXor m (fun i => andB (u i) (g v i)) := by
    intro u v
    unfold decomposableBilinear
    rw [← foldXor_xorB]
    apply foldXor_congr
    intro i _
    rw [andB_true_left, andB_true_left, ← andB_xorB_right]
    apply congrArg (andB (u i))
    unfold unitriangularMat
    rw [xorB_assoc, ← xorB_assoc (foldXor i _), xorB_comm (foldXor i _) (v i),
        xorB_assoc, ← xorB_assoc (v i) (v i), xorB_self, xorB_false_left, ← foldXor_xorB]
    apply foldXor_congr
    intro j _
    dsimp only [D]
    cases U₁ i j <;> cases U₂ i j <;> cases v j <;> rfl
  let pv : (Nat → Bool) → Bool := fun v => g v i₀
  let fv : (Nat → Bool) → Nat := fun v =>
    countTrue (fun u =>
      xorB (decomposableBilinear m U₁ (fun _ => true) u v)
           (decomposableBilinear m U₂ (fun _ => true) u v)) (allVecs m)
  have hHit : ∀ v, pv v = true → 2 * fv v = natPow 2 m := by
    intro v hv
    dsimp only [fv]
    rw [countTrue_congr _ (fun u => foldXor m (fun i => andB (u i) (g v i))) (allVecs m)
      (fun u _ => hDiffForm u v)]
    exact twoMulCountLinear m i₀ (g v) hi₀ hv
  have hSumLower : countTrue pv (allVecs m) * natPow 2 m ≤ 2 * countDisagree m U₁ U₂ (fun _ => true) :=
    twoMulFoldlLower pv fv (natPow 2 m) hHit (allVecs m)
  have hPVHalf : 2 * countTrue pv (allVecs m) = natPow 2 m := by
    have hDTrue : D i₀ j₀ = true := xorB_eq_true_of_ne hNe
    let coeff : Nat → Bool := fun j => if j < i₀ then D i₀ j else false
    have hRewrite : ∀ v, pv v = foldXor m (fun j => andB (v j) (coeff j)) := by
      intro v
      dsimp only [pv, g]
      have hSub : ∀ k : Nat, k ≤ m →
          foldXor k (fun j => andB (v j) (coeff j)) =
          foldXor (natMin k i₀) (fun j => andB (D i₀ j) (v j)) := by
        intro k
        induction k with
        | zero =>
          intro _
          rw [natMinEqLeft (Nat.zero_le i₀)]
          rfl
        | succ k ih =>
          intro hk
          have ih' := ih (Nat.le_of_lt (Nat.lt_of_succ_le hk))
          cases Nat.decLt k i₀ with
          | isTrue hkLt =>
            have hMin : natMin (k + 1) i₀ = k + 1 := natMinEqLeft hkLt
            have hMinPrev : natMin k i₀ = k := natMinEqLeft (Nat.le_of_lt hkLt)
            rw [hMinPrev] at ih'
            rw [hMin]
            show xorB (andB (v k) (coeff k)) (foldXor k (fun j => andB (v j) (coeff j))) =
              xorB (andB (D i₀ k) (v k)) (foldXor k (fun j => andB (D i₀ j) (v j)))
            have hCoeff : coeff k = D i₀ k := itePos' hkLt
            rw [hCoeff, ih']
            have hComm : andB (v k) (D i₀ k) = andB (D i₀ k) (v k) := by
              cases v k <;> cases D i₀ k <;> rfl
            rw [hComm]
          | isFalse hkGe =>
            have hMin : natMin (k + 1) i₀ = i₀ :=
              natMinEqRight (Nat.le_trans (Nat.ge_of_not_lt hkGe) (Nat.le_succ k))
            have hMinPrev : natMin k i₀ = i₀ := natMinEqRight (Nat.ge_of_not_lt hkGe)
            rw [hMinPrev] at ih'
            rw [hMin]
            show xorB (andB (v k) (coeff k)) (foldXor k (fun j => andB (v j) (coeff j))) =
              foldXor i₀ (fun j => andB (D i₀ j) (v j))
            have hCoeff : coeff k = false := iteNeg' hkGe
            rw [hCoeff, andB_false_right, xorB_false_left, ih']
      have hRes := hSub m (Nat.le_refl m)
      rw [natMinEqRight (Nat.le_of_lt hi₀)] at hRes
      exact hRes.symm
    rw [countTrue_congr pv _ (allVecs m) (fun v _ => hRewrite v)]
    have hCoeffJ0 : coeff j₀ = true := by
      dsimp only [coeff]
      rw [itePos' hj₀]
      exact hDTrue
    exact twoMulCountLinear m j₀ coeff (Nat.lt_trans hj₀ hi₀) hCoeffJ0
  calc natPow 2 (2 * m)
      = natPow 2 m * natPow 2 m := by rw [Nat.two_mul, natPowAdd]
    _ = (2 * countTrue pv (allVecs m)) * natPow 2 m := by rw [hPVHalf]
    _ = 2 * (countTrue pv (allVecs m) * natPow 2 m) := mulAssocNat 2 _ _
    _ ≤ 2 * (2 * countDisagree m U₁ U₂ (fun _ => true)) := Nat.mul_le_mul_left 2 hSumLower
    _ = 4 * countDisagree m U₁ U₂ (fun _ => true) := (mulAssocNat 2 2 _).symm

/-! ## 7. Constant-Error Tolerance Still Fails Under Linear Bit Budgets -/

/-- Constructive injective-hit bound: any observer map `q` into `[0, C)` paired with any decoder
`dec` gets at most `C` out of `K` indices right. -/
theorem correctCount_le_cap (q dec : Nat → Nat) (C K : Nat)
    (hq : ∀ k, k < K → q k < C) :
    countTrue (fun k => Nat.beq (dec (q k)) k) (steps 0 K) ≤ C := by
  let p : Nat → Bool := fun k => Nat.beq (dec (q k)) k
  let hits : List Nat := (steps 0 K).filter p
  have hLenEq : hits.length = countTrue p (steps 0 K) := by
    have aux : ∀ xs : List Nat, (xs.filter p).length = countTrue p xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        show (match p x with | true => x :: xs.filter p | false => xs.filter p).length =
          b2n (p x) + countTrue p xs
        cases p x
        · show (xs.filter p).length = 0 + countTrue p xs
          rw [Nat.zero_add, ih]
        · show (xs.filter p).length + 1 = 1 + countTrue p xs
          rw [Nat.add_comm 1, ih]
    exact aux (steps 0 K)
  have hFilterDist : ∀ {α : Type} (f : α → Bool) (xs : List α), Distinct xs → Distinct (xs.filter f) := by
    intro α f xs
    induction xs with
    | nil => intro _; trivial
    | cons x xs ih =>
      intro hD
      show Distinct (match f x with | true => x :: xs.filter f | false => xs.filter f)
      cases f x with
      | false => exact ih hD.2
      | true =>
        refine ⟨?_, ih hD.2⟩
        intro hMem
        exact hD.1 (memFilterLocal hMem).1
  have hHitsDist : Distinct hits := hFilterDist p (steps 0 K) (stepsDistinct 0 K)
  have hCover : ∀ k, k ∈ hits → q k ∈ steps 0 C := by
    intro k hk
    have hMem := (memFilterLocal hk).1
    have hLt : k < K := by
      have h := (betweenOfMemSteps hMem).2
      rw [Nat.zero_add] at h
      exact h
    exact memStepsOfBetween C 0 (q k) (Nat.zero_le _) (by rw [Nat.zero_add]; exact hq k hLt)
  have hInj : ∀ k₁ k₂, k₁ ∈ hits → k₂ ∈ hits → q k₁ = q k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ hqEq
    have h1 : dec (q k₁) = k₁ := Nat.eq_of_beq_eq_true (memFilterLocal hk₁).2
    have h2 : dec (q k₂) = k₂ := Nat.eq_of_beq_eq_true (memFilterLocal hk₂).2
    exact h1.symm.trans ((congrArg dec hqEq).trans h2)
  have hLe : hits.length ≤ (steps 0 C).length :=
    lengthLeOfMatched (S := fun k s => q k = s) hHitsDist
      (fun k hk => ⟨q k, hCover k hk, rfl⟩)
      (fun k₁ k₂ _ hk₁ hk₂ h₁ h₂ => hInj k₁ k₂ hk₁ hk₂ (h₁.trans h₂.symm))
  rw [hLenEq, stepsLengthLocal] at hLe
  exact hLe

/-- **Approximate Unknown-Basis Wall (`unknownBasisApproxWall`):**
using the 10-line counting bound `K ≤ C + errCount`, even under any constant error tolerance
`errNum / errDen < 1` (`errNum < errDen`), at explicit dimension
`m* = 2 * (u0 + r + 1) + errDen + 2`, any representation `q` into `C = 2 ^ (u0 + r * m*)` states
and any decoder `dec` still incurs strictly more than fraction `errNum / errDen` errors on the
`K = 2 ^ natChoose2 m*` banded bases. -/
theorem unknownBasisApproxWall (u0 r errNum errDen : Nat) (hTol : errNum < errDen)
    (q dec : Nat → Nat)
    (hq : ∀ k, k < natPow 2 (natChoose2 (2 * (u0 + r + 1) + errDen + 2)) →
      q k < natPow 2 (u0 + r * (2 * (u0 + r + 1) + errDen + 2))) :
    let mStar := 2 * (u0 + r + 1) + errDen + 2
    let K := natPow 2 (natChoose2 mStar)
    let C := natPow 2 (u0 + r * mStar)
    let errCount := countTrue (fun k => !(Nat.beq (dec (q k)) k)) (steps 0 K)
    K ≤ C + errCount ∧ errNum * K < errDen * errCount := by
  intro mStar K C errCount
  let correctCount := countTrue (fun k => Nat.beq (dec (q k)) k) (steps 0 K)
  have hCorrLe : correctCount ≤ C := correctCount_le_cap q dec C K hq
  have hSum : correctCount + errCount = K := by
    have h := countTrue_add_not (fun k => Nat.beq (dec (q k)) k) (steps 0 K)
    rw [stepsLengthLocal] at h
    exact h
  have hKLe : K ≤ C + errCount := by
    rw [← hSum]
    exact Nat.add_le_add_right hCorrLe errCount
  have hExpGap : errDen + (u0 + r * mStar) < natChoose2 mStar := by
    have hSub : mStar - 1 = 2 * (u0 + r + 1) + errDen + 1 :=
      addSubCancel (2 * (u0 + r + 1) + errDen + 1) 1
    have hScaled : 2 * (errDen + (u0 + r * mStar)) < 2 * natChoose2 mStar := by
      rw [twoMulChoose2 mStar, hSub]
      have hmGe2 : 2 ≤ mStar := Nat.le_add_left 2 _
      have hmGe1 : 1 ≤ mStar := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) hmGe2
      have hE : 2 * errDen ≤ errDen * mStar := by
        rw [Nat.mul_comm errDen mStar]
        exact Nat.mul_le_mul_right errDen hmGe2
      have hU : 2 * u0 ≤ 2 * (u0 * mStar) := Nat.mul_le_mul_left 2 (natAddLe_mul hmGe1)
      have hL : 2 * (errDen + (u0 + r * mStar)) ≤
          errDen * mStar + 2 * (u0 + r) * mStar := by
        calc 2 * (errDen + (u0 + r * mStar))
            = 2 * errDen + (2 * u0 + 2 * (r * mStar)) := by
              rw [mulAddNat 2 errDen, mulAddNat 2 u0]
          _ ≤ errDen * mStar + (2 * (u0 * mStar) + 2 * (r * mStar)) :=
              Nat.add_le_add hE (Nat.add_le_add_right hU _)
          _ = errDen * mStar + 2 * (u0 + r) * mStar := by
              rw [← mulAddNat 2 (u0 * mStar) (r * mStar), ← addMulSplit u0 r mStar,
                  ← mulAssocNat 2 (u0 + r) mStar]
      have hR : mStar * (2 * (u0 + r + 1) + errDen + 1) =
          (errDen * mStar + 2 * (u0 + r) * mStar) + 3 * mStar := by
        have hInner : 2 * (u0 + r + 1) + errDen + 1 = (errDen + 2 * (u0 + r)) + 3 := by
          rw [mulAddNat 2 (u0 + r) 1, Nat.mul_one, Nat.add_assoc (2 * (u0 + r)) 2 errDen,
              Nat.add_comm 2 errDen, ← Nat.add_assoc (2 * (u0 + r)) errDen 2,
              Nat.add_comm (2 * (u0 + r)) errDen, Nat.add_assoc _ 2 1]
        rw [hInner, Nat.mul_add, Nat.mul_add, Nat.mul_comm mStar errDen,
            Nat.mul_comm mStar (2 * (u0 + r)), Nat.mul_comm mStar 3]
      have h3mPos : 0 < 3 * mStar := Nat.mul_pos (Nat.succ_pos 2) (Nat.succ_pos _)
      rw [hR]
      exact Nat.lt_of_le_of_lt hL (Nat.lt_add_of_pos_right h3mPos)
    exact ltOfMulLtMulLeft hScaled
  have hCapGap : errDen * C < K := by
    calc errDen * C
        < natPow 2 errDen * C := Nat.mul_lt_mul_of_pos_right (ltPowTwo errDen) (natPowTwoPos _)
      _ = natPow 2 (errDen + (u0 + r * mStar)) := (natPowAdd 2 errDen (u0 + r * mStar)).symm
      _ < K := natPowStrictMonoExp (Nat.le_refl 2) hExpGap
  have hErrDenPos : 0 < errDen := Nat.lt_of_le_of_lt (Nat.zero_le _) hTol
  have hGapPos : 1 ≤ errDen - errNum := subPosOfLt hTol
  have hCScale : errDen * C < (errDen - errNum) * K :=
    Nat.lt_of_lt_of_le hCapGap (by
      calc K = 1 * K := (Nat.one_mul K).symm
        _ ≤ (errDen - errNum) * K := Nat.mul_le_mul_right K hGapPos)
  have hAdd := Nat.add_lt_add_right hCScale (errNum * K)
  have hCollapse : (errDen - errNum) * K + errNum * K = errDen * K := by
    rw [← addMulSplit, subAddCancel (Nat.le_of_lt hTol)]
  rw [hCollapse] at hAdd
  have hKScale : errDen * K ≤ errDen * C + errDen * errCount := by
    rw [← mulAddNat]
    exact Nat.mul_le_mul_left errDen hKLe
  have hFinal : errDen * C + errNum * K < errDen * C + errDen * errCount :=
    Nat.lt_of_lt_of_le hAdd hKScale
  exact ⟨hKLe, ltOfAddLtAddLeft hFinal⟩

/-! ## 8. Tightness (Dumb-Baseline Dual) & Single-Field Modular Boundary -/

/-- Non-adaptive grid listing the exact `bandedFreeCount band m` basis probes `(basisVec i, basisVec j)`. -/
def gridProbes (band m : Nat) : List ((Nat → Bool) × (Nat → Bool)) :=
  (steps 0 (bandedFreeCount band m)).map (fun pos =>
    let p := bandedPairAt band m pos
    (basisVec p.1, basisVec p.2))

/-- Exact size of the non-adaptive discovery grid. -/
theorem gridProbes_length (band m : Nat) :
    (gridProbes band m).length = bandedFreeCount band m := by
  unfold gridProbes
  rw [mapLengthLocal, stepsLengthLocal]

/-- **Tightness / Dumb-Baseline Dual (`dumbGridMatchesDiscoveryBound`):**
a non-adaptive grid of size `bandedFreeCount band m` recovers every banded matrix code and every
bilinear evaluation `(u, v)` exactly, matching the adaptive lower bound. -/
theorem dumbGridMatchesDiscoveryBound (band m : Nat) {k₁ k₂ : Nat}
    (hk₁ : k₁ < natPow 2 (bandedFreeCount band m))
    (hk₂ : k₂ < natPow 2 (bandedFreeCount band m))
    (hAgree :
      runAdaptive (fun p => decomposableBilinear m (matOfCode band m k₁) (fun _ => true) p.1 p.2)
        (nonAdaptiveQuery (gridProbes band m)) =
      runAdaptive (fun p => decomposableBilinear m (matOfCode band m k₂) (fun _ => true) p.1 p.2)
        (nonAdaptiveQuery (gridProbes band m))) :
    k₁ = k₂ ∧
    (∀ i j, matOfCode band m k₁ i j = matOfCode band m k₂ i j) ∧
    (∀ u v, decomposableBilinear m (matOfCode band m k₁) (fun _ => true) u v =
      decomposableBilinear m (matOfCode band m k₂) (fun _ => true) u v) := by
  rw [runAdaptive_nonAdaptive, runAdaptive_nonAdaptive] at hAgree
  have hCodeEq : k₁ = k₂ :=
    eqOfBitAtEq (bandedFreeCount band m) k₁ k₂ hk₁ hk₂ fun pos hPosLt => by
      have hMem : pos ∈ steps 0 (bandedFreeCount band m) :=
        memStepsOfBetween _ 0 pos (Nat.zero_le _) (by rw [Nat.zero_add]; exact hPosLt)
      let p := bandedPairAt band m pos
      have hPMem : (basisVec p.1, basisVec p.2) ∈ gridProbes band m :=
        memMapOf hMem
      have hEqAt := mapEqOnMem hAgree (basisVec p.1, basisVec p.2) hPMem
      have hIdx : bandedIdx band m p.1 p.2 = some pos := bandedIdx_pairAt band m pos hPosLt
      obtain ⟨hJi, hIm, _, _⟩ := bandedIdx_sound band m p.1 p.2 pos hIdx
      rw [decomposableBilinear_basis_entry m _ hJi hIm,
          decomposableBilinear_basis_entry m _ hJi hIm] at hEqAt
      unfold matOfCode at hEqAt
      rw [hIdx] at hEqAt
      exact hEqAt
  subst hCodeEq
  exact ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **Single-Field Modular Boundary (`modularBoundaryRestoresEscape2`):**
flipping only the numeric field `band` to `0` collapses the hypothesis count to `1` and discovery
queries to `0` (so `m`-probe recovery works immediately via `knownBasisLinearProbes`), contrasted
on the same `DecompCfg` by flipping `band` to `cfg.m - 1`, which triggers both walls whenever
`cfg.capBit < natChoose2 cfg.m` and `cfg.queryT < natChoose2 cfg.m`. -/
theorem modularBoundaryRestoresEscape2 (cfg : DecompCfg)
    (hCap : cfg.capBit < natChoose2 cfg.m)
    (hQ : cfg.queryT < natChoose2 cfg.m) :
    let modCfg : DecompCfg := { cfg with band := 0 }
    let fullCfg : DecompCfg := { cfg with band := cfg.m - 1 }
    (bandedFreeCount modCfg.band modCfg.m = 0 ∧
     bandedHypothesisCount modCfg = 1 ∧
     (∀ c₁ c₂ : Nat → Bool,
       (∀ i, i < modCfg.m →
         decomposableBilinear modCfg.m (matOfCode modCfg.band modCfg.m 0) c₁
           (basisVec i) (unitriangularInv (matOfCode modCfg.band modCfg.m 0) (basisVec i)) =
         decomposableBilinear modCfg.m (matOfCode modCfg.band modCfg.m 0) c₂
           (basisVec i) (unitriangularInv (matOfCode modCfg.band modCfg.m 0) (basisVec i))) →
       ∀ u v, decomposableBilinear modCfg.m (matOfCode modCfg.band modCfg.m 0) c₁ u v =
         decomposableBilinear modCfg.m (matOfCode modCfg.band modCfg.m 0) c₂ u v)) ∧
    (bandedFreeCount fullCfg.band fullCfg.m = natChoose2 cfg.m ∧
     fullCfg.capBit < bandedFreeCount fullCfg.band fullCfg.m ∧
     fullCfg.queryT < bandedFreeCount fullCfg.band fullCfg.m) := by
  intro modCfg fullCfg
  have hZero : bandedFreeCount 0 cfg.m = 0 := bandedFreeCount_zero cfg.m
  have hFull : bandedFreeCount (cfg.m - 1) cfg.m = natChoose2 cfg.m := by
    apply bandedFreeCount_full (cfg.m - 1) cfg.m
    cases cfg.m with
    | zero => exact Nat.zero_le _
    | succ k => exact Nat.le_refl (k + 1)
  refine ⟨⟨hZero, by unfold bandedHypothesisCount; dsimp only [modCfg]; rw [hZero]; rfl, ?_⟩,
    hFull, hFull ▸ hCap, hFull ▸ hQ⟩
  intro c₁ c₂ hProbes
  exact knownBasisLinearProbes modCfg.m _ c₁ c₂ hProbes

/-! ## 9. Block `k`-Junta Discovery Wall -/

/-- Block `k`-junta evaluation on `k * 2 ^ s` coordinates: block `b < k` reads secret offset
`secret b < 2 ^ s` inside block `[b * 2 ^ s, (b + 1) * 2 ^ s)`. -/
def blockKJuntaEval (k s : Nat) (secret : Nat → Nat) (c x : Nat → Bool) : Bool :=
  foldXor k (fun b => andB (c b) (x (b * natPow 2 s + secret b)))

/-- **Block `k`-Junta Discovery Wall (`blockKJuntaDiscoveryWall`):**
with `k` disjoint blocks of size `2 ^ s`, the hypothesis space of secret tuples has size
`2 ^ (k * s)`: any adaptive Boolean query strategy with `T < k * s` queries collides on two
distinct secret tuples, whereas knowing the support recovers all `k` weights in `k` probes. -/
theorem blockKJuntaDiscoveryWall (k s T : Nat) (hLtT : T < k * s)
    (hs : List (Nat → Nat)) (hDist : Distinct hs) (hLen : natPow 2 (k * s) ≤ hs.length)
    (strat : AdaptiveQuery (Nat → Bool) Bool T) :
    (∃ s₁ s₂, s₁ ∈ hs ∧ s₂ ∈ hs ∧ s₁ ≠ s₂ ∧
      runAdaptive (fun x => blockKJuntaEval k s s₁ (fun _ => true) x) strat =
      runAdaptive (fun x => blockKJuntaEval k s s₂ (fun _ => true) x) strat) ∧
    (∀ (secret : Nat → Nat) (c₁ c₂ : Nat → Bool),
      (∀ b, b < k → secret b < natPow 2 s) →
      (∀ b, b < k →
        blockKJuntaEval k s secret c₁ (basisVec (b * natPow 2 s + secret b)) =
        blockKJuntaEval k s secret c₂ (basisVec (b * natPow 2 s + secret b))) →
      ∀ x, blockKJuntaEval k s secret c₁ x = blockKJuntaEval k s secret c₂ x) := by
  refine ⟨adaptiveBoolQueryCollides (fun sec x => blockKJuntaEval k s sec (fun _ => true) x)
      T strat hs hDist (Nat.lt_of_lt_of_le (natPowStrictMonoExp (Nat.le_refl 2) hLtT) hLen), ?_⟩
  intro secret c₁ c₂ hRange hProbes x
  have hDisjoint : ∀ b b', b < k → b' < k →
      b' * natPow 2 s + secret b' = b * natPow 2 s + secret b → b' = b := by
    intro b b' hb hb' hEq
    have hDiv := congrArg (· / natPow 2 s) hEq
    dsimp only at hDiv
    rw [Nat.mul_comm b' (natPow 2 s), Nat.mul_comm b (natPow 2 s),
        divMulAddOfLt (natPowTwoPos s) (hRange b' hb') b',
        divMulAddOfLt (natPowTwoPos s) (hRange b hb) b] at hDiv
    exact hDiv
  have hEvalProbe : ∀ (c : Nat → Bool) (b : Nat), b < k →
      blockKJuntaEval k s secret c (basisVec (b * natPow 2 s + secret b)) = c b := by
    intro c b hb
    unfold blockKJuntaEval
    have hEq : foldXor k (fun b' => andB (c b') (basisVec (b * natPow 2 s + secret b) (b' * natPow 2 s + secret b'))) =
        foldXor k (fun b' => andB (c b') (basisVec b b')) := by
      apply foldXor_congr
      intro b' hb'
      apply congrArg (andB (c b'))
      cases Nat.decEq b b' with
      | isTrue hB => subst hB; rw [basisVec_self, basisVec_self]
      | isFalse hNe =>
        have hIdxNe : b * natPow 2 s + secret b ≠ b' * natPow 2 s + secret b' :=
          fun hEqIdx => hNe (hDisjoint b b' hb hb' hEqIdx.symm).symm
        rw [basisVec_other hIdxNe, basisVec_other hNe]
    rw [hEq, foldXor_basis_lt c b k hb]
  unfold blockKJuntaEval
  apply foldXor_congr
  intro b hb
  rw [(hEvalProbe c₁ b hb).symm.trans ((hProbes b hb).trans (hEvalProbe c₂ b hb))]

/-! ## 10. Evaluative Parameter Independence (`独 ⊭`) -/

/-- **Evaluative Non-Entailment (`decompWallParamIndep`):**
direct instantiation of `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail`. Any descriptive
discovery-budget law over `DecompCfg` independent of an evaluative choice parameter `v : V` cannot
entail a target choice whenever some admissible counter-parameter violates it. -/
theorem decompWallParamIndep {V : Type}
    (law : DecompCfg → V → Prop) (hIndep : ParamIndep law)
    (Target : V → Prop) {cfg : DecompCfg} {v v0 : V}
    (hHolds : law cfg v) (hFails : ¬ Target v0) :
    ¬ (∀ cfg' v', law cfg' v' → Target v') :=
  hIndep.cannotEntail hHolds hFails

/-- Concrete witness: the budget-gap inequality `cfg.capBit < bandedFreeCount cfg.band cfg.m`
holds identically for both evaluative choices `true` and `false`, so it entails neither. -/
theorem budgetGapDoesNotEntailAction :
    let cfg : DecompCfg := ⟨2, 1, 0, 0⟩
    let law : DecompCfg → Bool → Prop := fun c _ => c.capBit < bandedFreeCount c.band c.m
    let Target : Bool → Prop := fun v => v = true
    ParamIndep law ∧ law cfg true ∧ ¬ Target false ∧
    ¬ (∀ c' v', law c' v' → Target v') :=
  let cfg : DecompCfg := ⟨2, 1, 0, 0⟩
  let law : DecompCfg → Bool → Prop := fun c _ => c.capBit < bandedFreeCount c.band c.m
  let Target : Bool → Prop := fun v => v = true
  have hInd : ParamIndep law :=
    paramIndepOfDynamics (fun c : DecompCfg => c.capBit < bandedFreeCount c.band c.m)
  have hHolds : law cfg true := Nat.succ_pos 0
  have hFails : ¬ Target false := Bool.noConfusion
  ⟨hInd, hHolds, hFails, decompWallParamIndep law hInd Target (v := true) hHolds hFails⟩

end Dao.Alignment.Theory.DecompositionDiscoveryWall
