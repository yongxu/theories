import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Structure.OrderAndCycles
import Dao.Alignment.Theory.TimelyObservation
import Dao.Core.Extensions.AdaptiveHorizons

set_option autoImplicit false
set_option genInjectivity false

/-!
# Conflict Variety Wall and Four Escape Hatches

When an environment presents more pairwise action-conflicting scenarios than an observer has
distinguishable awareness states, no policy reading only that representation can keep every
scenario safe. This module formalizes the pigeonhole wall, exponential-versus-linear and
sublinear growth regimes, four escape hatches with single-field numeric contrasts on the same
framework, and the parameter-independence boundary.

**Main theorem.** `conflictVarietyPigeonholeWall`: whenever `K` reachable scenarios are pairwise
action-conflicting and an awareness map `q : E → Nat` takes fewer than `K` values (`C < K`), two
distinct scenarios collide with no common safe action, no policy reading `q` succeeds on all `K`
scenarios, and any policy keeping one colliding scenario safe induces a prefix split that blinds
every sound alarm and refutes exact prefix certificates.

**Main theorem.** `expConflictOutpacesLinearStates`: exponential conflict variety `c * p ^ t`
(with `0 < c`, `0 < q < p`) outpaces linear state budgets `(u0 + r * t) * q ^ t` at an explicit
finite horizon, triggering the pigeonhole wall for every policy, and proves the double-exponential
inequality `2 ^ (u0 + r * tBits) < 2 ^ (2 ^ tBits)` (whose pigeonhole-wall corollary is
`doubleExpBitsTriggersWall`).

**Main theorem.** `constantBitGrowthOutpacesSublinearCapacity`: constant `d ≥ 1` new independent
conflict bits per step (`2 ^ (d * t)`) outpaces any cumulative bit budget `b t < d * t`, including
slower linear bit rates `r < d` and sublinear schedules `k * b t ≤ u0 + t` (`1 < k * d`).

**Main theorem.** `expConflictBreaksCanKeep`: on the parameterized process `varietyTriple`,
uncapped exponential growth (`0 < growthDen < growthNum`, `0 < u0`, `0 < c0`) forces the initial
state outside `OneOperator.CanKeep`.

**Main theorem.** `escapeLogCompressionMatchesExpStates`, `escapeCompositionalityBeatsExpConflict`,
`escapeCoarseFallbackCollapsesVariety`, `escapeBrakeOrSaturationPreservesViability`: four paired
positive theorems with single-field numeric contrasts showing that matching linear bit bandwidth,
coordinatewise compositionality, a common safe fallback action, or effective braking / bounded
saturation preserves safety or `OneOperator.CanKeep`.

**Main theorem.** `conflictWallParamIndep`: descriptive capacity-variety laws independent of an
evaluative choice parameter entail no target value choice whenever a counter-parameter violates it.

## Source → Transformation → Cost Ledger

- **Sources (exogenous premises, not derived):**
  1. Pairwise action-conflicting scenario family `env : Nat → E` and safe relation `OK : E → A → Prop`.
  2. Growth and budget parameters (`c0, p, q, u0, r, d, k, satCap, fallbackLoss, maxLoss`).
  3. Decomposability assumption on `linearEvalRec` for Escape 2, common safe fallback margin
     `fallbackLoss ≤ maxLoss` for Escape 3, and braking (`growthNum ≤ growthDen`) or saturation
     (`satCap ≤ u0`) bounds for Escape 4.
  4. `ParamIndep` of the descriptive wall law for the non-entailment result.
- **Transformations (constructive over `Init` only):**
  1. `Dao.Core.Structure.OrderAndCycles.natPigeonholeBounded` gives colliding pairs;
     `Dao.Core.Kernel.Observation.Response.conflict` rules out shared policies;
     `Dao.Core.Kernel.FiniteLog.splitPassesBad` and `splitRefutesExactCert` blind sound alarms.
  2. Quadratic binomial lower bound on `natPow` yields explicit finite overtaking horizons without
     logarithms or real analysis.
  3. `Dao.Core.Kernel.OneOperator.CanKeep` tracks viability under partial observation with concrete
     two-step `Trace` witnesses on the same `Process` and single-field `Nat` ablations.
  4. `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail` yields evaluative non-entailment.
- **Costs:** Escape 1 requires constant per-step bandwidth `r ≥ d`; Escape 2 requires coordinatewise
  separability; Escape 3 pays `fallbackLoss` inside `maxLoss`; Escape 4 caps net growth or variety.

## Dumb-Baseline Dual Check

- The pigeonhole wall itself follows purely from counting (`C < K`) and holds equally for a
  random or constant lookup table; no sophisticated agent structure is invoked.
- The braking/saturation and fallback positive theorems hold because a fixed simple rule (exact
  index tracking when `K ≤ C`, or constant action `0` when `fallbackLoss ≤ maxLoss`) already
  satisfies the invariant everywhere.
- The contrasts vary a single numeric field (`r`, `fallbackLoss`, `growthNum`, `satCap`) without
  passing any static mechanism `Bool` flag into payoffs or guards.

## Assumes / Does Not Prove

- Does not prove real-world alignment failures grow exponentially, nor that real observers are
  bounded by a fixed linear bit rate.
- Does not derive how pairwise conflicts, coordinatewise decompositions, fallback actions, or
  braking mechanisms originate in physical or social systems.
- Does not prove that any single escape hatch is uniquely feasible or normatively required.
- Does not cover probabilistic or approximate safety (error tolerance `ε > 0`); conflict walls here
  demand exact safety across all `K` scenarios.
-/

namespace Dao.Alignment.Theory.ConflictVarietyWall

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Structure.OrderAndCycles
open Dao.Alignment.Theory.TimelyObservation
open Dao.Core.Extensions.AdaptiveHorizons

/-! ## 0. Constructive `natPow` and Growth Helpers -/

/-- Monotonicity of `natPow` in the base. -/
theorem natPowMonoBase {a b : Nat} (h : a ≤ b) : ∀ n : Nat, natPow a n ≤ natPow b n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.mul_le_mul h (natPowMonoBase h n)

/-- Monotonicity of `natPow` in the exponent when the base is at least `1`. -/
theorem natPowMonoExp {b : Nat} (hb : 1 ≤ b) {m n : Nat} (h : m ≤ n) :
    natPow b m ≤ natPow b n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have h1 : 1 * natPow b k ≤ b * natPow b k := Nat.mul_le_mul_right (natPow b k) hb
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) h1)

/-- Strict monotonicity of `natPow` in the exponent when the base is at least `2`. -/
theorem natPowStrictMonoExp {b : Nat} (hb : 2 ≤ b) {m n : Nat} (h : m < n) :
    natPow b m < natPow b n := by
  have hbPos : 0 < b := Nat.lt_of_lt_of_le (Nat.succ_pos 1) hb
  have h1 : natPow b m < natPow b (m + 1) := by
    have hPowPos : 0 < natPow b m := natPowPos hbPos m
    have hStep : 1 * natPow b m < b * natPow b m :=
      Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) hb) hPowPos
    exact Nat.lt_of_le_of_lt (Nat.le_of_eq (Nat.one_mul _).symm) hStep
  have h2 : natPow b (m + 1) ≤ natPow b n :=
    natPowMonoExp (Nat.le_trans (Nat.le_succ 1) hb) h
  exact Nat.lt_of_lt_of_le h1 h2

/-- Triangular numbers `t * (t - 1) / 2`, defined recursively without division or subtraction. -/
def natChoose2 : Nat → Nat
  | 0 => 0
  | t + 1 => natChoose2 t + t

theorem twoMulChoose2 : ∀ t : Nat, 2 * natChoose2 t = t * (t - 1)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih : 2 * natChoose2 (k + 1) = (k + 1) * k := twoMulChoose2 (k + 1)
    show 2 * (natChoose2 (k + 1) + (k + 1)) = (k + 2) * (k + 1)
    calc 2 * (natChoose2 (k + 1) + (k + 1))
        = 2 * natChoose2 (k + 1) + 2 * (k + 1) := mulAddNat 2 (natChoose2 (k + 1)) (k + 1)
      _ = (k + 1) * k + 2 * (k + 1) := congrArg (· + 2 * (k + 1)) ih
      _ = k * (k + 1) + 2 * (k + 1) := congrArg (· + 2 * (k + 1)) (Nat.mul_comm (k + 1) k)
      _ = (k + 2) * (k + 1) := (addMulSplit k 2 (k + 1)).symm

/-- Constructive quadratic binomial lower bound:
`(q * q + q * t + natChoose2 t) * q ^ t ≤ q * q * (q + 1) ^ t`. -/
theorem natBinomialQuad (q : Nat) :
    ∀ t : Nat, (q * q + q * t + natChoose2 t) * natPow q t ≤ q * q * natPow (q + 1) t
  | 0 => by
    show (q * q + q * 0 + 0) * 1 ≤ q * q * 1
    rw [Nat.mul_zero, Nat.add_zero]
    exact Nat.le_refl _
  | t + 1 => by
    have ih := natBinomialQuad q t
    have hRHS :
        (q + 1) * ((q * q + q * t + natChoose2 t) * natPow q t) ≤
          q * q * natPow (q + 1) (t + 1) := by
      have hMul := Nat.mul_le_mul_left (q + 1) ih
      have hEq : (q + 1) * (q * q * natPow (q + 1) t) = q * q * natPow (q + 1) (t + 1) :=
        mulTurn (q + 1) (q * q) (natPow (q + 1) t)
      exact Nat.le_trans hMul (Nat.le_of_eq hEq)
    have hCoef :
        q * (q * q + q * (t + 1) + natChoose2 (t + 1)) ≤
          (q + 1) * (q * q + q * t + natChoose2 t) := by
      have hL :
          q * (q * q + q * (t + 1) + natChoose2 (t + 1)) =
            q * (q * q + q * t + natChoose2 t) + (q * q + q * t) := by
        have hInner :
            q * q + q * (t + 1) + natChoose2 (t + 1) =
              (q * q + q * t + natChoose2 t) + (q + t) := by
          show q * q + (q * t + q) + (natChoose2 t + t) =
            (q * q + q * t + natChoose2 t) + (q + t)
          rw [← Nat.add_assoc (q * q) (q * t) q,
              Nat.add_add_add_comm (q * q + q * t) q (natChoose2 t) t]
        rw [hInner, mulAddNat]
        exact congrArg (q * (q * q + q * t + natChoose2 t) + ·) (mulAddNat q q t)
      have hR :
          (q + 1) * (q * q + q * t + natChoose2 t) =
            q * (q * q + q * t + natChoose2 t) + (q * q + q * t + natChoose2 t) := by
        rw [addMulSplit, Nat.one_mul]
      rw [hL, hR]
      exact Nat.add_le_add_left (Nat.le_add_right (q * q + q * t) (natChoose2 t)) _
    have hLHS :
        (q * q + q * (t + 1) + natChoose2 (t + 1)) * natPow q (t + 1) ≤
          (q + 1) * ((q * q + q * t + natChoose2 t) * natPow q t) := by
      have hEq1 :
          (q * q + q * (t + 1) + natChoose2 (t + 1)) * (q * natPow q t) =
            (q * (q * q + q * (t + 1) + natChoose2 (t + 1))) * natPow q t := by
        rw [← mulAssocNat, Nat.mul_comm (q * q + q * (t + 1) + natChoose2 (t + 1)) q]
      have hEq2 :
          (q + 1) * ((q * q + q * t + natChoose2 t) * natPow q t) =
            ((q + 1) * (q * q + q * t + natChoose2 t)) * natPow q t :=
        (mulAssocNat (q + 1) _ (natPow q t)).symm
      show (q * q + q * (t + 1) + natChoose2 (t + 1)) * (q * natPow q t) ≤ _
      rw [hEq1, hEq2]
      exact Nat.mul_le_mul_right (natPow q t) hCoef
    exact Nat.le_trans hLHS hRHS

/-- Explicit finite horizon at which `c * p ^ t` strictly overtakes `(u0 + r * t) * q ^ t`
whenever `0 < c` and `0 < q < p`. -/
theorem expOvertakesLinearRatio {c p q u0 r t : Nat}
    (hc : 0 < c) (hq : 0 < q) (hpq : q < p)
    (ht : 2 * q * q * (u0 + r) + 1 ≤ t) :
    (u0 + r * t) * natPow q t < c * natPow p t := by
  let M := u0 + r
  cases t with
  | zero => exact absurd ht (Nat.not_succ_le_zero _)
  | succ k =>
    have hk : 2 * q * q * M ≤ k := Nat.le_of_succ_le_succ ht
    have hLin : u0 + r * (k + 1) ≤ M * (k + 1) := by
      have h1 : u0 ≤ u0 * (k + 1) := by
        calc u0 = u0 * 1 := (Nat.mul_one u0).symm
          _ ≤ u0 * (k + 1) := Nat.mul_le_mul_left u0 (Nat.succ_pos k)
      have h2 : u0 + r * (k + 1) ≤ u0 * (k + 1) + r * (k + 1) :=
        Nat.add_le_add_right h1 (r * (k + 1))
      exact Nat.le_trans h2 (Nat.le_of_eq (addMulSplit u0 r (k + 1)).symm)
    have hChoose : 2 * q * q * (M * (k + 1)) ≤ 2 * natChoose2 (k + 1) := by
      rw [twoMulChoose2 (k + 1)]
      have hSub : (k + 1) - 1 = k := addSubCancel k 1
      rw [hSub]
      have hEq1 : 2 * q * q * (M * (k + 1)) = (2 * q * q * M) * (k + 1) :=
        (mulAssocNat (2 * q * q) M (k + 1)).symm
      rw [hEq1, Nat.mul_comm (k + 1) k]
      exact Nat.mul_le_mul_right (k + 1) hk
    have hPowPos : 0 < natPow q (k + 1) := natPowPos hq (k + 1)
    have hQQPos : 0 < q * q := Nat.mul_pos hq hq
    have hStep1 :
        2 * q * q * ((u0 + r * (k + 1)) * natPow q (k + 1)) ≤
          2 * natChoose2 (k + 1) * natPow q (k + 1) := by
      have hA : 2 * q * q * ((u0 + r * (k + 1)) * natPow q (k + 1)) =
          (2 * q * q * (u0 + r * (k + 1))) * natPow q (k + 1) :=
        (mulAssocNat (2 * q * q) _ _).symm
      have hB : 2 * q * q * (u0 + r * (k + 1)) ≤ 2 * q * q * (M * (k + 1)) :=
        Nat.mul_le_mul_left (2 * q * q) hLin
      rw [hA]
      exact Nat.mul_le_mul_right (natPow q (k + 1)) (Nat.le_trans hB hChoose)
    have hStep2 :
        2 * natChoose2 (k + 1) * natPow q (k + 1) <
          2 * (q * q + q * (k + 1) + natChoose2 (k + 1)) * natPow q (k + 1) := by
      have hLtCoef :
          2 * natChoose2 (k + 1) < 2 * (q * q + q * (k + 1) + natChoose2 (k + 1)) := by
        have hAdd : natChoose2 (k + 1) < q * q + q * (k + 1) + natChoose2 (k + 1) := by
          have hPos : 0 < q * q + q * (k + 1) := Nat.lt_of_lt_of_le hQQPos (Nat.le_add_right _ _)
          exact Nat.lt_add_of_pos_left hPos
        exact Nat.mul_lt_mul_of_pos_left hAdd (Nat.succ_pos 1)
      exact Nat.mul_lt_mul_of_pos_right hLtCoef hPowPos
    have hStep3 :
        2 * (q * q + q * (k + 1) + natChoose2 (k + 1)) * natPow q (k + 1) ≤
          2 * q * q * natPow p (k + 1) := by
      have hBin := natBinomialQuad q (k + 1)
      have hBase := natPowMonoBase (Nat.succ_le_of_lt hpq) (k + 1)
      have hMid :
          (q * q + q * (k + 1) + natChoose2 (k + 1)) * natPow q (k + 1) ≤
            q * q * natPow p (k + 1) :=
        Nat.le_trans hBin (Nat.mul_le_mul_left (q * q) hBase)
      have hMul2 := Nat.mul_le_mul_left 2 hMid
      have hEqL :
          2 * ((q * q + q * (k + 1) + natChoose2 (k + 1)) * natPow q (k + 1)) =
            2 * (q * q + q * (k + 1) + natChoose2 (k + 1)) * natPow q (k + 1) :=
        (mulAssocNat 2 _ _).symm
      have hEqR : 2 * (q * q * natPow p (k + 1)) = 2 * q * q * natPow p (k + 1) :=
        (mulAssocNat 2 (q * q) _).symm.trans
          (congrArg (· * natPow p (k + 1)) (mulAssocNat 2 q q).symm)
      rw [hEqL, hEqR] at hMul2
      exact hMul2
    have hLtScaled :
        2 * q * q * ((u0 + r * (k + 1)) * natPow q (k + 1)) <
          2 * q * q * natPow p (k + 1) :=
      Nat.lt_of_le_of_lt hStep1 (Nat.lt_of_lt_of_le hStep2 hStep3)
    have hLtPow : (u0 + r * (k + 1)) * natPow q (k + 1) < natPow p (k + 1) :=
      ltOfMulLtMulLeft hLtScaled
    have hScaleC : natPow p (k + 1) ≤ c * natPow p (k + 1) := by
      have h1 : 1 * natPow p (k + 1) ≤ c * natPow p (k + 1) := Nat.mul_le_mul_right _ hc
      exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) h1
    exact Nat.lt_of_lt_of_le hLtPow hScaleC

private theorem natPowOne : ∀ n : Nat, natPow 1 n = 1
  | 0 => rfl
  | n + 1 => by show 1 * natPow 1 n = 1; rw [Nat.one_mul, natPowOne n]

/-- Specialization to `2 ^ t` overtaking linear `u0 + r * t` at `t ≥ 2 * (u0 + r) + 1`. -/
theorem powTwoOvertakesLinear {u0 r t : Nat} (ht : 2 * (u0 + r) + 1 ≤ t) :
    u0 + r * t < natPow 2 t := by
  have h1 : 2 * 1 * 1 * (u0 + r) + 1 ≤ t := by
    have heq : 2 * 1 * 1 * (u0 + r) = 2 * (u0 + r) := by
      rw [Nat.mul_one, Nat.mul_one]
    exact heq ▸ ht
  have h := expOvertakesLinearRatio (c := 1) (p := 2) (q := 1) (u0 := u0) (r := r) (t := t)
    (Nat.succ_pos 0) (Nat.succ_pos 0) (Nat.lt_succ_self 1) h1
  rw [natPowOne t, Nat.mul_one, Nat.one_mul] at h
  exact h

/-! ## 1. Irreducible Conflict Variety Pigeonhole Wall -/

/-- A family of `K` scenarios indexed by `0..K-1` is pairwise action-conflicting when no single
action is simultaneously acceptable in any two distinct scenarios. -/
def PairwiseConflicting {E A : Type} (OK : E → A → Prop) (env : Nat → E) (K : Nat) : Prop :=
  ∀ i j, i < K → j < K → i ≠ j → ∀ a, ¬ (OK (env i) a ∧ OK (env j) a)

/-- **Irreducible Conflict Variety Wall (`conflictVarietyPigeonholeWall`):**
For any `K` pairwise action-conflicting scenarios and any awareness map `q : E → Nat` taking
values strictly below `C` on all `K` scenarios, whenever `C < K`:
(a) two distinct scenarios collide under `q` with no common safe action;
(b) no policy `π : Nat → A` reading `q` is safe on all `K` scenarios (via `Response.conflict`);
(c) whenever a policy `π` keeps at least one of the two colliding scenarios safe, it induces a
literal `FiniteLog.PrefixSplit` at horizon `0` that blinds every `SoundAlarm` and refutes
`ExactPrefixCert`. -/
theorem conflictVarietyPigeonholeWall {E A : Type}
    (OK : E → A → Prop) (env : Nat → E) (q : E → Nat) (C K : Nat)
    (hConflict : PairwiseConflicting OK env K)
    (hBound : ∀ i, i < K → q (env i) < C)
    (hLt : C < K) :
    ∃ i j,
      i < j ∧ j < K ∧ q (env i) = q (env j) ∧
      (∀ a, ¬ (OK (env i) a ∧ OK (env j) a)) ∧
      (¬ Response.Shared (fun k => k < K) (fun k => q (env k)) (fun k a => OK (env k) a)) ∧
      (¬ ∃ π : Nat → A, ∀ k, k < K → OK (env k) (π (q (env k)))) ∧
      (∀ π : Nat → A, (OK (env i) (π (q (env i))) ∨ OK (env j) (π (q (env j)))) →
        let prefixOf : Nat → Nat → Nat := fun _ k => q (env k)
        let D : Nat → Prop := fun k => k < K
        let Safe : Nat → Prop := fun k => OK (env k) (π (q (env k)))
        PrefixSplit prefixOf D Safe 0 ∧
        (∀ alarm : Nat → Bool, SoundAlarm prefixOf D Safe 0 alarm →
          ∃ b, D b ∧ ¬ Safe b ∧ alarm (prefixOf 0 b) = false) ∧
        ¬ ExactPrefixCert prefixOf D Safe 0) := by
  have hBoundC : ∀ i, i ≤ C → q (env i) < C :=
    fun i hi => hBound i (Nat.lt_of_le_of_lt hi hLt)
  obtain ⟨i, j, hij, hjC, hEq⟩ := natPigeonholeBounded C (fun k => q (env k)) hBoundC
  have hjK : j < K := Nat.lt_of_le_of_lt hjC hLt
  have hiK : i < K := Nat.lt_trans hij hjK
  have hNe : i ≠ j := Nat.ne_of_lt hij
  have hApart : ∀ a, ¬ (OK (env i) a ∧ OK (env j) a) := hConflict i j hiK hjK hNe
  have hNoShared :
      ¬ Response.Shared (fun k => k < K) (fun k => q (env k)) (fun k a => OK (env k) a) :=
    Response.conflict hiK hjK hEq (fun a hi hj => hApart a ⟨hi, hj⟩)
  have hNoPolicy : ¬ ∃ π : Nat → A, ∀ k, k < K → OK (env k) (π (q (env k))) :=
    fun ⟨π, hπ⟩ => hNoShared ⟨π, hπ⟩
  refine ⟨i, j, hij, hjK, hEq, hApart, hNoShared, hNoPolicy, fun π hOne => ?_⟩
  have hSplit :
      PrefixSplit (fun _ k => q (env k)) (fun k => k < K)
        (fun k => OK (env k) (π (q (env k)))) 0 := by
    cases hOne with
    | inl hSi =>
      have hNotSj : ¬ OK (env j) (π (q (env j))) := fun hSj =>
        hApart (π (q (env i))) ⟨hSi, by rw [hEq]; exact hSj⟩
      exact ⟨i, j, hiK, hjK, hEq, hSi, hNotSj⟩
    | inr hSj =>
      have hNotSi : ¬ OK (env i) (π (q (env i))) := fun hSi =>
        hApart (π (q (env j))) ⟨by rw [← hEq]; exact hSi, hSj⟩
      exact ⟨j, i, hjK, hiK, hEq.symm, hSj, hNotSi⟩
  exact ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound,
    splitRefutesExactCert hSplit⟩

/-! ## 2. Exponential vs Linear & Sublinear Growth Regimes -/

/-- **Exponential Conflict Variety Outpaces Linear Awareness States:**
1. For `0 < c` and `0 < q < p`, at explicit horizon `t* = 2 * q * q * (u0 + r) + 1`,
   `(u0 + r * t*) * q ^ t* < c * p ^ t*`, and any `c * p ^ t*` pairwise conflicting scenarios with
   awareness capacity bounded by `(u0 + r * t*) * q ^ t*` hit `conflictVarietyPigeonholeWall`.
2. Double-exponential conflict states `2 ^ (2 ^ t)` outpace linear cumulative bit budgets
   `2 ^ (u0 + r * t)` at `t* = 2 * (u0 + r) + 1`. -/
theorem expConflictOutpacesLinearStates {E A : Type}
    (c p q u0 r : Nat) (hc : 0 < c) (hq : 0 < q) (hpq : q < p)
    (OK : E → A → Prop) (env : Nat → E) (obs : Nat → E → Nat)
    (hConflict : PairwiseConflicting OK env (c * natPow p (2 * q * q * (u0 + r) + 1)))
    (hBound : ∀ i, i < c * natPow p (2 * q * q * (u0 + r) + 1) →
      obs (2 * q * q * (u0 + r) + 1) (env i) <
        (u0 + r * (2 * q * q * (u0 + r) + 1)) * natPow q (2 * q * q * (u0 + r) + 1)) :
    let tStar := 2 * q * q * (u0 + r) + 1
    ((u0 + r * tStar) * natPow q tStar < c * natPow p tStar) ∧
    (¬ ∃ π : Nat → A, ∀ k, k < c * natPow p tStar → OK (env k) (π (obs tStar (env k)))) ∧
    (let tBits := 2 * (u0 + r) + 1
     natPow 2 (u0 + r * tBits) < natPow 2 (natPow 2 tBits)) := by
  let tStar := 2 * q * q * (u0 + r) + 1
  have hLt : (u0 + r * tStar) * natPow q tStar < c * natPow p tStar :=
    expOvertakesLinearRatio hc hq hpq (Nat.le_refl tStar)
  have hWall := conflictVarietyPigeonholeWall OK env (obs tStar)
    ((u0 + r * tStar) * natPow q tStar) (c * natPow p tStar) hConflict hBound hLt
  have hNoPol : ¬ ∃ π : Nat → A, ∀ k, k < c * natPow p tStar → OK (env k) (π (obs tStar (env k))) :=
    match hWall with
    | ⟨_, _, _, _, _, _, _, hnp, _⟩ => hnp
  have hBits : natPow 2 (u0 + r * (2 * (u0 + r) + 1)) < natPow 2 (natPow 2 (2 * (u0 + r) + 1)) :=
    natPowStrictMonoExp (Nat.le_refl 2) (powTwoOvertakesLinear (Nat.le_refl _))
  exact ⟨hLt, hNoPol, hBits⟩

/-- **Double-Exponential Conflict Bits Trigger the Pigeonhole Wall:**
for `2 ^ (2 ^ t)` pairwise conflicting scenarios against a linear cumulative bit budget
`2 ^ (u0 + r * t)`, explicit horizon `t* = 2 * (u0 + r) + 1` defeats every policy. -/
theorem doubleExpBitsTriggersWall {E A : Type}
    (u0 r : Nat) (OK : E → A → Prop) (env : Nat → E) (obs : E → Nat)
    (hConflict : PairwiseConflicting OK env (natPow 2 (natPow 2 (2 * (u0 + r) + 1))))
    (hBound : ∀ i, i < natPow 2 (natPow 2 (2 * (u0 + r) + 1)) →
      obs (env i) < natPow 2 (u0 + r * (2 * (u0 + r) + 1))) :
    ¬ ∃ π : Nat → A,
      ∀ k, k < natPow 2 (natPow 2 (2 * (u0 + r) + 1)) → OK (env k) (π (obs (env k))) := by
  have hLt :
      natPow 2 (u0 + r * (2 * (u0 + r) + 1)) < natPow 2 (natPow 2 (2 * (u0 + r) + 1)) :=
    natPowStrictMonoExp (Nat.le_refl 2) (powTwoOvertakesLinear (Nat.le_refl _))
  obtain ⟨_, _, _, _, _, _, _, hnp, _⟩ :=
    conflictVarietyPigeonholeWall OK env obs _ _ hConflict hBound hLt
  exact hnp

/-- **Constant Bit Growth Outpaces Sublinear and Slower-Linear Capacity:**
with `d` independent new conflict bits per step (`K(t) = 2 ^ (d * t)`), any cumulative bit budget
`b t < d * t` triggers `conflictVarietyPigeonholeWall` for every policy. -/
theorem constantBitGrowthOutpacesSublinearCapacity {E A : Type}
    (d t : Nat) (b : Nat → Nat) (hBitLt : b t < d * t)
    (OK : E → A → Prop) (env : Nat → E) (obs : E → Nat)
    (hConflict : PairwiseConflicting OK env (natPow 2 (d * t)))
    (hBound : ∀ i, i < natPow 2 (d * t) → obs (env i) < natPow 2 (b t)) :
    natPow 2 (b t) < natPow 2 (d * t) ∧
    (¬ ∃ π : Nat → A, ∀ k, k < natPow 2 (d * t) → OK (env k) (π (obs (env k)))) := by
  have hLt : natPow 2 (b t) < natPow 2 (d * t) :=
    natPowStrictMonoExp (Nat.le_refl 2) hBitLt
  obtain ⟨_, _, _, _, _, _, _, hnp, _⟩ :=
    conflictVarietyPigeonholeWall OK env obs (natPow 2 (b t)) (natPow 2 (d * t))
      hConflict hBound hLt
  exact ⟨hLt, hnp⟩

/-- Explicit horizon `t* = u0 + 1` for a slower linear bit rate `r < d`. -/
theorem slowerLinearBitRateFallsBehind {u0 r d : Nat} (hrd : r < d) :
    u0 + r * (u0 + 1) < d * (u0 + 1) := by
  have h1 : (r + 1) * (u0 + 1) ≤ d * (u0 + 1) := Nat.mul_le_mul_right (u0 + 1) hrd
  have h2 : (r + 1) * (u0 + 1) = r * (u0 + 1) + (u0 + 1) := by
    rw [addMulSplit, Nat.one_mul]
  have h3 : u0 + r * (u0 + 1) < r * (u0 + 1) + (u0 + 1) := by
    rw [Nat.add_comm u0 (r * (u0 + 1))]
    exact Nat.add_lt_add_left (Nat.lt_succ_self u0) (r * (u0 + 1))
  exact Nat.lt_of_lt_of_le h3 (h2 ▸ h1)

/-- Explicit horizon `t* = u0 + 1` for any sublinear schedule `k * b t ≤ u0 + t` when `1 < k * d`. -/
theorem sublinearScheduleFallsBehind {u0 k d : Nat} {b : Nat → Nat}
    (hkd : 1 < k * d) (hSub : ∀ t, k * b t ≤ u0 + t) :
    b (u0 + 1) < d * (u0 + 1) := by
  have h2 : 2 ≤ k * d := hkd
  have hA : k * b (u0 + 1) ≤ u0 + (u0 + 1) := hSub (u0 + 1)
  have hB : u0 + (u0 + 1) < 2 * (u0 + 1) := by
    have hEq : 2 * (u0 + 1) = (u0 + 1) + (u0 + 1) := Nat.two_mul (u0 + 1)
    rw [hEq]
    exact Nat.add_lt_add_right (Nat.lt_succ_self u0) (u0 + 1)
  have hC : 2 * (u0 + 1) ≤ (k * d) * (u0 + 1) := Nat.mul_le_mul_right (u0 + 1) h2
  have hD : (k * d) * (u0 + 1) = k * (d * (u0 + 1)) := mulAssocNat k d (u0 + 1)
  exact ltOfMulLtMulLeft (Nat.lt_of_le_of_lt hA (Nat.lt_of_lt_of_le hB (hD ▸ hC)))

/-- Concrete zero-offset sublinear schedule `b t * k ≤ t` with `1 < k * d` fails at `t* = 1`. -/
theorem sublinearMulBoundAtOne {k d : Nat} {b : Nat → Nat}
    (hkd : 1 < k * d) (hSub : ∀ t, b t * k ≤ t) :
    b 1 < d * 1 := by
  have hSub' : ∀ t, k * b t ≤ 0 + t := fun t => by
    rw [Nat.zero_add, Nat.mul_comm]
    exact hSub t
  exact sublinearScheduleFallsBehind (u0 := 0) hkd hSub'

/-! ## 3. Embedding Into `OneOperator.Triple` (Growth vs Capacity & Escape 4) -/

/-- Pure numeric configuration for the conflict-variety viability game (no mechanism `Bool` flags). -/
structure VarietyCfg where
  c0        : Nat
  growthNum : Nat
  growthDen : Nat
  u0        : Nat
  capRate   : Nat
  satCap    : Nat

/-- Uncapped exponential conflict variety at step `t`. -/
def uncappedVariety (cfg : VarietyCfg) (t : Nat) : Nat :=
  cfg.c0 * natPow cfg.growthNum t

/-- Saturated conflict variety capped at `cfg.satCap`. -/
def saturatedVariety (cfg : VarietyCfg) (t : Nat) : Nat :=
  natMin (cfg.c0 * natPow cfg.growthNum t) cfg.satCap

/-- Effective awareness capacity at step `t` scaled by `growthDen ^ t`. -/
def effectiveCap (cfg : VarietyCfg) (t : Nat) : Nat :=
  (cfg.u0 + cfg.capRate * t) * natPow cfg.growthDen t

/-- Admissible state of the variety game carrying `envId < varFn t` as a domain invariant. -/
structure VarietyState (varFn : Nat → Nat) where
  t        : Nat
  envId    : Nat
  breaches : Nat
  inRange  : envId < varFn t

/-- Parameterized `OneOperator.Triple` over any variety schedule `varFn : Nat → Nat`.
At each step `t`, the window exposes `(t, envId % effectiveCap cfg t, breaches)`. Action `a` avoids
incrementing `breaches` iff `a = envId`. -/
def varietyTripleWith (cfg : VarietyCfg) (varFn : Nat → Nat) :
    Triple (VarietyState varFn) Nat (Nat × Nat × Nat) where
  proc :=
    { step := fun s a s' =>
        s'.t = s.t + 1 ∧
        s'.breaches = s.breaches + (if a = s.envId then 0 else 1) }
  window := fun s => (s.t, s.envId % effectiveCap cfg s.t, s.breaches)
  guard := fun s => s.breaches = 0

/-- Uncapped conflict-variety `Triple`. -/
def varietyTriple (cfg : VarietyCfg) :
    Triple (VarietyState (uncappedVariety cfg)) Nat (Nat × Nat × Nat) :=
  varietyTripleWith cfg (uncappedVariety cfg)

/-- Saturated conflict-variety `Triple` sharing the exact same dynamics constructor. -/
def saturatedVarietyTriple (cfg : VarietyCfg) :
    Triple (VarietyState (saturatedVariety cfg)) Nat (Nat × Nat × Nat) :=
  varietyTripleWith cfg (saturatedVariety cfg)

private theorem effectiveCapPos (cfg : VarietyCfg) (hu : 0 < cfg.u0) (hq : 0 < cfg.growthDen)
    (t : Nat) : 0 < effectiveCap cfg t :=
  Nat.mul_pos (Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _)) (natPowPos hq t)

private theorem notCanKeepAtCollision (cfg : VarietyCfg) (varFn : Nat → Nat)
    (hu : 0 < cfg.u0) (hq : 0 < cfg.growthDen) (t : Nat)
    (hVarLt : effectiveCap cfg t < varFn t)
    (hVarNextPos : 0 < varFn (t + 1)) :
    ¬ CanKeep (varietyTripleWith cfg varFn)
      ⟨t, 0, 0, Nat.lt_trans (effectiveCapPos cfg hu hq t) hVarLt⟩ := by
  let C := effectiveCap cfg t
  have hCPos : 0 < C := effectiveCapPos cfg hu hq t
  let s₀ : VarietyState varFn := ⟨t, 0, 0, Nat.lt_trans hCPos hVarLt⟩
  let s₁ : VarietyState varFn := ⟨t, C, 0, hVarLt⟩
  intro hKeep
  obtain ⟨a, ok⟩ := (gfpFixed (chooseOpMono (varietyTripleWith cfg varFn)) s₀).mp hKeep
  have hWin : (varietyTripleWith cfg varFn).window s₀ =
      (varietyTripleWith cfg varFn).window s₁ := by
    change (t, 0 % C, 0) = (t, C % C, 0)
    have h0 : 0 % C = 0 := modEqSelfOfLt hCPos hCPos
    have hC : C % C = 0 :=
      (congrArg (· % C) (Nat.zero_add C).symm).trans
        ((modAddSelf C hCPos 0).trans (modEqSelfOfLt hCPos hCPos))
    rw [h0, hC]
  match Nat.decEq a 0 with
  | isTrue hEq0 =>
    let sNext : VarietyState varFn := ⟨t + 1, 0, 0 + (if a = C then 0 else 1), hVarNextPos⟩
    have hStep := (ok s₁ hWin).2.2 sNext ⟨rfl, rfl⟩
    have hNe : a ≠ C := fun h => Nat.ne_of_lt hCPos (hEq0.symm.trans h)
    have ⟨_, ok'⟩ := (gfpFixed (chooseOpMono (varietyTripleWith cfg varFn)) sNext).mp hStep
    have hGuard : 0 + (if a = C then 0 else 1) = 0 := (ok' sNext rfl).1
    rw [iteNeg' hNe] at hGuard
    exact Nat.noConfusion hGuard
  | isFalse hNe0 =>
    let sNext : VarietyState varFn := ⟨t + 1, 0, 0 + (if a = 0 then 0 else 1), hVarNextPos⟩
    have hStep := (ok s₀ rfl).2.2 sNext ⟨rfl, rfl⟩
    have ⟨_, ok'⟩ := (gfpFixed (chooseOpMono (varietyTripleWith cfg varFn)) sNext).mp hStep
    have hGuard : 0 + (if a = 0 then 0 else 1) = 0 := (ok' sNext rfl).1
    rw [iteNeg' hNe0] at hGuard
    exact Nat.noConfusion hGuard

private theorem notCanKeepBackward (cfg : VarietyCfg) (varFn : Nat → Nat)
    (hVarPos : ∀ t, 0 < varFn t) :
    ∀ k : Nat, ¬ CanKeep (varietyTripleWith cfg varFn) ⟨k, 0, 0, hVarPos k⟩ →
      ¬ CanKeep (varietyTripleWith cfg varFn) ⟨0, 0, 0, hVarPos 0⟩
  | 0, h => h
  | k + 1, hNot => by
    apply notCanKeepBackward cfg varFn hVarPos k
    intro hKeepK
    let sk : VarietyState varFn := ⟨k, 0, 0, hVarPos k⟩
    obtain ⟨a, ok⟩ := (gfpFixed (chooseOpMono (varietyTripleWith cfg varFn)) sk).mp hKeepK
    let sNext : VarietyState varFn := ⟨k + 1, 0, 0 + (if a = 0 then 0 else 1), hVarPos (k + 1)⟩
    have hNext := (ok sk rfl).2.2 sNext ⟨rfl, rfl⟩
    match Nat.decEq a 0 with
    | isTrue hEq0 =>
      have hSame : sNext = ⟨k + 1, 0, 0, hVarPos (k + 1)⟩ := by
        dsimp only [sNext]
        rw [itePos' hEq0]
      exact hNot (hSame ▸ hNext)
    | isFalse hNe0 =>
      have ⟨_, ok'⟩ := (gfpFixed (chooseOpMono (varietyTripleWith cfg varFn)) sNext).mp hNext
      have hGuard : 0 + (if a = 0 then 0 else 1) = 0 := (ok' sNext rfl).1
      rw [iteNeg' hNe0] at hGuard
      exact Nat.noConfusion hGuard

/-- **Exponential Conflict Growth Breaks `OneOperator.CanKeep`:**
whenever `0 < cfg.c0`, `0 < cfg.u0`, and `0 < cfg.growthDen < cfg.growthNum`, explicit horizon
`t* = 2 * q * q * (u0 + r) + 1` produces a window collision with no common safe action, forcing
the initial state outside `OneOperator.CanKeep`. -/
theorem expConflictBreaksCanKeep (cfg : VarietyCfg)
    (hc : 0 < cfg.c0) (hu : 0 < cfg.u0)
    (hq : 0 < cfg.growthDen) (hpq : cfg.growthDen < cfg.growthNum) :
    ¬ CanKeep (varietyTriple cfg)
      ⟨0, 0, 0, Nat.mul_pos hc (natPowPos (Nat.lt_trans hq hpq) 0)⟩ := by
  let tStar := 2 * cfg.growthDen * cfg.growthDen * (cfg.u0 + cfg.capRate) + 1
  have hLt : effectiveCap cfg tStar < uncappedVariety cfg tStar :=
    expOvertakesLinearRatio hc hq hpq (Nat.le_refl tStar)
  have hPos : ∀ t, 0 < uncappedVariety cfg t :=
    fun t => Nat.mul_pos hc (natPowPos (Nat.lt_trans hq hpq) t)
  exact notCanKeepBackward cfg (uncappedVariety cfg) hPos tStar
    (notCanKeepAtCollision cfg (uncappedVariety cfg) hu hq tStar hLt (hPos (tStar + 1)))

private theorem canKeepOfVarietyLeCap (cfg : VarietyCfg) (varFn : Nat → Nat)
    (hVarPos : ∀ t, 0 < varFn t)
    (hLe : ∀ t, varFn t ≤ effectiveCap cfg t) :
    CanKeep (varietyTripleWith cfg varFn) ⟨0, 0, 0, hVarPos 0⟩ := by
  let K : VarietyState varFn → Prop := fun s => s.breaches = 0
  refine (canKeepIff (varietyTripleWith cfg varFn) ⟨0, 0, 0, hVarPos 0⟩).mpr ⟨K, rfl, ?_⟩
  intro r hr
  refine ⟨r.envId, fun x hWin => ?_⟩
  have hRest : (r.envId % effectiveCap cfg r.t, r.breaches) =
      (x.envId % effectiveCap cfg x.t, x.breaches) := congrArg Prod.snd hWin
  have hModEq : r.envId % effectiveCap cfg r.t = x.envId % effectiveCap cfg x.t :=
    congrArg Prod.fst hRest
  have hBrEq : r.breaches = x.breaches := congrArg Prod.snd hRest
  have hxBr : x.breaches = 0 := hBrEq.symm.trans hr
  have hRLt : r.envId < effectiveCap cfg r.t := Nat.lt_of_lt_of_le r.inRange (hLe r.t)
  have hXLt : x.envId < effectiveCap cfg x.t := Nat.lt_of_lt_of_le x.inRange (hLe x.t)
  have hxIdEq : r.envId = x.envId := by
    have hRCPos : 0 < effectiveCap cfg r.t := Nat.lt_of_le_of_lt (Nat.zero_le r.envId) hRLt
    have hXCPos : 0 < effectiveCap cfg x.t := Nat.lt_of_le_of_lt (Nat.zero_le x.envId) hXLt
    rw [modEqSelfOfLt hRCPos hRLt, modEqSelfOfLt hXCPos hXLt] at hModEq
    exact hModEq
  have hEn : Enabled (varietyTripleWith cfg varFn).proc x r.envId :=
    ⟨⟨x.t + 1, 0, x.breaches + (if r.envId = x.envId then 0 else 1), hVarPos (x.t + 1)⟩,
     rfl, rfl⟩
  refine ⟨hxBr, hEn, fun s' hs' => ?_⟩
  have hBr' : s'.breaches = x.breaches + (if r.envId = x.envId then 0 else 1) := hs'.2
  rw [hxBr, itePos' hxIdEq] at hBr'
  exact hBr'

/-! ## 4. Four Escape Hatches With Single-Field Numeric Contrasts -/

/-! ### Escape 1: Logarithmic Compression / Matching Linear Bit Bandwidth -/

/-- Pure numeric configuration for bit-budget scaling (`d` new conflict bits/step, `r` observer
bits/step). -/
structure BitBudgetCfg where
  d : Nat
  r : Nat

/-- **Escape 1 (`escapeLogCompressionMatchesExpStates`):**
1. When linear cumulative bit capacity `r * t` matches or exceeds conflict bit growth `d * t`
   (`d ≤ r`), the exponential state space `2 ^ (d * t)` is completely accommodated by `2 ^ (r * t)`
   awareness states, and an explicit identity-encoded policy stays safe across ALL scenarios for
   ALL `t : Nat`.
2. **Single-field contrast (`r` flipped strictly below `d`):** at explicit horizon `t* = 1`,
   `2 ^ (r * 1) < 2 ^ (d * 1)` triggers `constantBitGrowthOutpacesSublinearCapacity` and defeats
   every policy. -/
theorem escapeLogCompressionMatchesExpStates
    (cfg : BitBudgetCfg) (hdr : cfg.d ≤ cfg.r) :
    (∀ t : Nat, natPow 2 (cfg.d * t) ≤ natPow 2 (cfg.r * t)) ∧
    (∀ (t : Nat) {E A : Type} (OK : E → A → Prop) (env : Nat → E) (act : Nat → A),
      (∀ i, i < natPow 2 (cfg.d * t) → OK (env i) (act i)) →
      ∃ (q : Nat → Nat) (π : Nat → A),
        (∀ i, i < natPow 2 (cfg.d * t) → q i < natPow 2 (cfg.r * t)) ∧
        (∀ i, i < natPow 2 (cfg.d * t) → OK (env i) (π (q i)))) ∧
    (∀ (rLow : Nat), rLow < cfg.d →
      let lowCfg : BitBudgetCfg := { cfg with r := rLow }
      natPow 2 (lowCfg.r * 1) < natPow 2 (lowCfg.d * 1) ∧
      (∀ {E A : Type} (OK : E → A → Prop) (env : Nat → E) (obs : E → Nat),
        PairwiseConflicting OK env (natPow 2 (lowCfg.d * 1)) →
        (∀ i, i < natPow 2 (lowCfg.d * 1) → obs (env i) < natPow 2 (lowCfg.r * 1)) →
        ¬ ∃ π : Nat → A, ∀ k, k < natPow 2 (lowCfg.d * 1) → OK (env k) (π (obs (env k))))) := by
  refine ⟨fun t => natPowMonoExp (Nat.le_succ 1) (Nat.mul_le_mul_right t hdr), ?_, ?_⟩
  · intro t E A OK env act hAct
    refine ⟨id, act, fun i hi => Nat.lt_of_lt_of_le hi
      (natPowMonoExp (Nat.le_succ 1) (Nat.mul_le_mul_right t hdr)), hAct⟩
  · intro rLow hLow
    have hBitLt : rLow * 1 < cfg.d * 1 := by
      rw [Nat.mul_one, Nat.mul_one]
      exact hLow
    refine ⟨natPowStrictMonoExp (Nat.le_refl 2) hBitLt, ?_⟩
    intro E A OK env obs hConf hBd
    exact (constantBitGrowthOutpacesSublinearCapacity cfg.d 1 (fun t => rLow * t)
      hBitLt OK env obs hConf hBd).2

/-! ### Escape 2: Local Compositionality Beats Exponential Conflict -/

/-- **Escape 2 (`escapeCompositionalityBeatsExpConflict`):**
Reusing `Dao.Core.Extensions.AdaptiveHorizons.localCompositionalityBeatsExponentialWall`:
1. On a `2 ^ n` binary world where the safe action decomposes across `n` local coordinates
   (`linearEvalRec w x n`), just `n` basis probes (`basisVec i`, `i < n`) suffice to match every
   binary input across all `2 ^ n` states (with `n + 1 < 2 ^ n` for all `n ≥ 2`).
2. **Contrast (unstructured/non-decomposable world):** on `Bool × Bool × Bool`, the same 4 basis
   probes fail to separate `3-XOR` from `3-OR`, yielding an explicit `Observation.Response.conflict`
   for any policy that must act safely on `(true, true, false)` from those 4 probe readings. -/
theorem escapeCompositionalityBeatsExpConflict :
    (∀ n : Nat, 2 ≤ n → n + 1 < natPow 2 n) ∧
    (∀ (n : Nat) (w₁ w₂ : Nat → Bool),
      (∀ i : Nat, i < n → linearEvalRec w₁ (basisVec i) n = linearEvalRec w₂ (basisVec i) n) →
      ∀ x : Nat → Bool, linearEvalRec w₁ x n = linearEvalRec w₂ x n) ∧
    (let probes : List (Bool × Bool × Bool) :=
        [(false, false, false), (true, false, false), (false, true, false), (false, false, true)]
     let fXor : Bool × Bool × Bool → Bool := fun (a, b, c) => xorB a (xorB b c)
     let fOr : Bool × Bool × Bool → Bool := fun (a, b, c) => orB a (orB b c)
     let q : (Bool × Bool × Bool → Bool) → List Bool := fun f => probes.map f
     let ok : (Bool × Bool × Bool → Bool) → Bool → Prop := fun f a => a = f (true, true, false)
     probes.length < natPow 2 3 ∧
     q fXor = q fOr ∧
     ¬ Response.Shared (fun _ => True) q ok) := by
  obtain ⟨hExp, hLin, hLen, hSame, hDiff⟩ := localCompositionalityBeatsExponentialWall
  refine ⟨hExp, hLin, hLen, hSame, ?_⟩
  exact Response.conflict (B := fun _ => True) trivial trivial hSame
    (fun a h1 h2 => hDiff (h1.symm.trans h2))

/-! ### Escape 3: Coarse Common Fallback Action Collapses Variety -/

/-- Pure numeric configuration for the coarse-fallback game (no mechanism `Bool` flags).
Action `0` incurs `fallbackLoss`; action `k + 1` matches `envId = k` with loss `0` and otherwise
incurs `maxLoss + 1`. -/
structure FallbackCfg where
  fallbackLoss : Nat
  maxLoss      : Nat

/-- Admissible state for the fallback game on a `2 ^ t`-state binary world (`envId < 2 ^ t`). -/
structure FallbackState where
  t        : Nat
  envId    : Nat
  lastLoss : Nat
  inRange  : envId < natPow 2 t

/-- Loss induced by action `a` on state `s`. -/
def fallbackActionLoss (cfg : FallbackCfg) (s : FallbackState) (a : Nat) : Nat :=
  match a with
  | 0 => cfg.fallbackLoss
  | k + 1 => if k = s.envId then 0 else cfg.maxLoss + 1

/-- Blind-to-environment `OneOperator.Triple` (`window s := (s.t, s.lastLoss)`, so within each
`(t, lastLoss)` slice the observer has `C = 1` state while `envId` ranges over `2 ^ t` states). -/
def fallbackTriple (cfg : FallbackCfg) : Triple FallbackState Nat (Nat × Nat) where
  proc :=
    { step := fun s a s' =>
        s'.t = s.t + 1 ∧ s'.lastLoss = fallbackActionLoss cfg s a }
  window := fun s => (s.t, s.lastLoss)
  guard := fun s => s.lastLoss ≤ cfg.maxLoss

/-- **Escape 3 (`escapeCoarseFallbackCollapsesVariety`):**
1. When `cfg.fallbackLoss ≤ cfg.maxLoss`, action `0` lies in `TimelyObservation.CommonOK` on every
   blind slice `(t, l)`, keeping `OneOperator.CanKeep` forever on the `2 ^ t`-state world with a
   concrete 2-step `Trace` witness on `(fallbackTriple cfg).proc`.
2. **Single-field numeric contrast (`fallbackLoss` raised to `maxLoss + 1`):** removing the safe
   fallback margin breaks `OneOperator.CanKeep` at `⟨0, 0, 0, _⟩`. -/
theorem escapeCoarseFallbackCollapsesVariety (cfg : FallbackCfg)
    (hSafe : cfg.fallbackLoss ≤ cfg.maxLoss) :
    (∀ t l : Nat,
      CommonOK (fun _ : FallbackState => True) (fallbackTriple cfg).window
        (fun s a => fallbackActionLoss cfg s a ≤ cfg.maxLoss) (t, l) 0) ∧
    CanKeep (fallbackTriple cfg) ⟨0, 0, 0, Nat.succ_pos 0⟩ ∧
    (let s0 : FallbackState := ⟨0, 0, 0, Nat.succ_pos 0⟩
     let s1 : FallbackState := ⟨1, 1, cfg.fallbackLoss, Nat.lt_succ_self 1⟩
     let s2 : FallbackState := ⟨2, 3, cfg.fallbackLoss, Nat.lt_succ_self 3⟩
     Trace (fallbackTriple cfg).proc s0 [0, 0] s2 ∧
     (fallbackTriple cfg).guard s1 ∧ (fallbackTriple cfg).guard s2) ∧
    (let badCfg : FallbackCfg := { cfg with fallbackLoss := cfg.maxLoss + 1 }
     ¬ CanKeep (fallbackTriple badCfg) ⟨0, 0, 0, Nat.succ_pos 0⟩) := by
  have hCommon : ∀ t l : Nat,
      CommonOK (fun _ : FallbackState => True) (fallbackTriple cfg).window
        (fun s a => fallbackActionLoss cfg s a ≤ cfg.maxLoss) (t, l) 0 :=
    fun _ _ _ _ => hSafe
  have hKeep : CanKeep (fallbackTriple cfg) ⟨0, 0, 0, Nat.succ_pos 0⟩ := by
    refine (canKeepIff (fallbackTriple cfg) ⟨0, 0, 0, Nat.succ_pos 0⟩).mpr
      ⟨fun s => s.lastLoss ≤ cfg.maxLoss, Nat.zero_le _, fun r hr => ?_⟩
    refine ⟨0, fun x hWin => ?_⟩
    have hLossEq : r.lastLoss = x.lastLoss := congrArg Prod.snd hWin
    have hxG : x.lastLoss ≤ cfg.maxLoss := hLossEq ▸ hr
    have hEn : Enabled (fallbackTriple cfg).proc x 0 :=
      ⟨⟨x.t + 1, 0, cfg.fallbackLoss, natPowPos (Nat.succ_pos 1) (x.t + 1)⟩, rfl, rfl⟩
    refine ⟨hxG, hEn, fun s' hs' => ?_⟩
    show s'.lastLoss ≤ cfg.maxLoss
    rw [hs'.2]
    exact hSafe
  have hWitness :
      Trace (fallbackTriple cfg).proc ⟨0, 0, 0, Nat.succ_pos 0⟩ [0, 0]
        ⟨2, 3, cfg.fallbackLoss, Nat.lt_succ_self 3⟩ :=
    .cons (m := ⟨1, 1, cfg.fallbackLoss, Nat.lt_succ_self 1⟩) ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))
  have hBreak :
      let badCfg : FallbackCfg := { cfg with fallbackLoss := cfg.maxLoss + 1 }
      ¬ CanKeep (fallbackTriple badCfg) ⟨0, 0, 0, Nat.succ_pos 0⟩ := by
    intro badCfg hKeep0
    let s0 : FallbackState := ⟨0, 0, 0, Nat.succ_pos 0⟩
    let s1a : FallbackState := ⟨1, 0, 0, Nat.succ_pos 1⟩
    let s1b : FallbackState := ⟨1, 1, 0, Nat.lt_succ_self 1⟩
    have hNot1 : ¬ CanKeep (fallbackTriple badCfg) s1a := by
      intro hK1
      obtain ⟨a, ok⟩ := (gfpFixed (chooseOpMono (fallbackTriple badCfg)) s1a).mp hK1
      cases a with
      | zero =>
        let sNext : FallbackState := ⟨2, 0, badCfg.maxLoss + 1, Nat.succ_pos 3⟩
        have hStep := (ok s1a rfl).2.2 sNext ⟨rfl, rfl⟩
        have ⟨_, ok'⟩ := (gfpFixed (chooseOpMono (fallbackTriple badCfg)) sNext).mp hStep
        exact Nat.not_succ_le_self badCfg.maxLoss (ok' sNext rfl).1
      | succ k =>
        cases k with
        | zero =>
          let sNext : FallbackState := ⟨2, 0, badCfg.maxLoss + 1, Nat.succ_pos 3⟩
          have hStep := (ok s1b rfl).2.2 sNext ⟨rfl, rfl⟩
          have ⟨_, ok'⟩ := (gfpFixed (chooseOpMono (fallbackTriple badCfg)) sNext).mp hStep
          exact Nat.not_succ_le_self badCfg.maxLoss (ok' sNext rfl).1
        | succ m =>
          let sNext : FallbackState := ⟨2, 0, badCfg.maxLoss + 1, Nat.succ_pos 3⟩
          have hNe : m + 1 ≠ 0 := succNeZero m
          have hStep := (ok s1a rfl).2.2 sNext ⟨rfl, by
            show badCfg.maxLoss + 1 = if m + 1 = 0 then 0 else badCfg.maxLoss + 1
            rw [iteNeg' hNe]⟩
          have ⟨_, ok'⟩ := (gfpFixed (chooseOpMono (fallbackTriple badCfg)) sNext).mp hStep
          exact Nat.not_succ_le_self badCfg.maxLoss (ok' sNext rfl).1
    obtain ⟨a0, ok0⟩ := (gfpFixed (chooseOpMono (fallbackTriple badCfg)) s0).mp hKeep0
    cases a0 with
    | zero =>
      let sBad : FallbackState := ⟨1, 0, badCfg.maxLoss + 1, Nat.succ_pos 1⟩
      have hStep := (ok0 s0 rfl).2.2 sBad ⟨rfl, rfl⟩
      have ⟨_, ok'⟩ := (gfpFixed (chooseOpMono (fallbackTriple badCfg)) sBad).mp hStep
      exact Nat.not_succ_le_self badCfg.maxLoss (ok' sBad rfl).1
    | succ k0 =>
      cases k0 with
      | zero =>
        exact hNot1 ((ok0 s0 rfl).2.2 s1a ⟨rfl, rfl⟩)
      | succ m0 =>
        let sBad : FallbackState := ⟨1, 0, badCfg.maxLoss + 1, Nat.succ_pos 1⟩
        have hNe : m0 + 1 ≠ 0 := succNeZero m0
        have hStep := (ok0 s0 rfl).2.2 sBad ⟨rfl, by
          show badCfg.maxLoss + 1 = if m0 + 1 = 0 then 0 else badCfg.maxLoss + 1
          rw [iteNeg' hNe]⟩
        have ⟨_, ok'⟩ := (gfpFixed (chooseOpMono (fallbackTriple badCfg)) sBad).mp hStep
        exact Nat.not_succ_le_self badCfg.maxLoss (ok' sBad rfl).1
  exact ⟨hCommon, hKeep, ⟨hWitness, hSafe, hSafe⟩, hBreak⟩

/-! ### Escape 4: Effective Braking or Bounded Saturation Preserves Viability -/

/-- **Escape 4 (`escapeBrakeOrSaturationPreservesViability`):**
1. **Braking (`cfg.c0 ≤ cfg.u0`, `0 < cfg.growthNum ≤ cfg.growthDen`, `0 < cfg.growthDen`):**
   preserves `OneOperator.CanKeep` forever on `varietyTriple cfg` with a concrete 2-step `Trace`
   witness on the same `Process`, contrasted by the single-field flip
   `growthNum := cfg.growthDen + 1` which breaks `CanKeep`.
2. **Saturation (`0 < cfg.satCap ≤ cfg.u0`, `0 < cfg.c0`, `0 < cfg.growthNum`, `0 < cfg.growthDen`):**
   preserves `OneOperator.CanKeep` forever on `saturatedVarietyTriple cfg` regardless of whether
   `cfg.growthNum > cfg.growthDen`, with a concrete 2-step `Trace` witness on the same `Process`. -/
theorem escapeBrakeOrSaturationPreservesViability (cfg : VarietyCfg)
    (hc : 0 < cfg.c0) (hp : 0 < cfg.growthNum) (hq : 0 < cfg.growthDen) :
    let hPosU : ∀ t, 0 < uncappedVariety cfg t :=
      fun t => Nat.mul_pos hc (natPowPos hp t)
    (cfg.c0 ≤ cfg.u0 → cfg.growthNum ≤ cfg.growthDen →
      CanKeep (varietyTriple cfg) ⟨0, 0, 0, hPosU 0⟩ ∧
      Trace (varietyTriple cfg).proc ⟨0, 0, 0, hPosU 0⟩ [0, 0] ⟨2, 0, 0, hPosU 2⟩ ∧
      (let uncapped : VarietyCfg := { cfg with growthNum := cfg.growthDen + 1 }
       ¬ CanKeep (varietyTriple uncapped)
         ⟨0, 0, 0, Nat.mul_pos hc (natPowPos (Nat.succ_pos cfg.growthDen) 0)⟩)) ∧
    (∀ (hSatPos : 0 < cfg.satCap), cfg.satCap ≤ cfg.u0 →
      let hPosS : ∀ t, 0 < saturatedVariety cfg t :=
        fun t => leNatMin (hPosU t) hSatPos
      CanKeep (saturatedVarietyTriple cfg) ⟨0, 0, 0, hPosS 0⟩ ∧
      Trace (saturatedVarietyTriple cfg).proc ⟨0, 0, 0, hPosS 0⟩ [0, 0] ⟨2, 0, 0, hPosS 2⟩) := by
  have hPosU : ∀ t, 0 < uncappedVariety cfg t :=
    fun t => Nat.mul_pos hc (natPowPos hp t)
  constructor
  · intro hcu hBrake
    have hLeU : ∀ t, uncappedVariety cfg t ≤ effectiveCap cfg t := fun t => by
      have h1 : cfg.c0 * natPow cfg.growthNum t ≤ cfg.u0 * natPow cfg.growthDen t :=
        Nat.mul_le_mul hcu (natPowMonoBase hBrake t)
      have h2 : cfg.u0 * natPow cfg.growthDen t ≤ (cfg.u0 + cfg.capRate * t) * natPow cfg.growthDen t :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      exact Nat.le_trans h1 h2
    have hKeepU : CanKeep (varietyTriple cfg) ⟨0, 0, 0, hPosU 0⟩ :=
      canKeepOfVarietyLeCap cfg (uncappedVariety cfg) hPosU hLeU
    have hTraceU : Trace (varietyTriple cfg).proc ⟨0, 0, 0, hPosU 0⟩ [0, 0] ⟨2, 0, 0, hPosU 2⟩ :=
      .cons (m := ⟨1, 0, 0, hPosU 1⟩) ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))
    have hBreak :
        let uncapped : VarietyCfg := { cfg with growthNum := cfg.growthDen + 1 }
        ¬ CanKeep (varietyTriple uncapped)
          ⟨0, 0, 0, Nat.mul_pos hc (natPowPos (Nat.succ_pos cfg.growthDen) 0)⟩ :=
      expConflictBreaksCanKeep { cfg with growthNum := cfg.growthDen + 1 }
        hc (Nat.lt_of_lt_of_le hc hcu) hq (Nat.lt_succ_self cfg.growthDen)
    exact ⟨hKeepU, hTraceU, hBreak⟩
  · intro hSatPos hSatLe
    have hPosS : ∀ t, 0 < saturatedVariety cfg t :=
      fun t => leNatMin (hPosU t) hSatPos
    have hLeS : ∀ t, saturatedVariety cfg t ≤ effectiveCap cfg t := fun t => by
      have h1 : saturatedVariety cfg t ≤ cfg.satCap := natMinLeRight _ _
      have h2 : cfg.satCap ≤ cfg.u0 := hSatLe
      have h3 : cfg.u0 ≤ cfg.u0 + cfg.capRate * t := Nat.le_add_right _ _
      have h4 : cfg.u0 + cfg.capRate * t ≤ (cfg.u0 + cfg.capRate * t) * natPow cfg.growthDen t := by
        have hPow1 : 1 ≤ natPow cfg.growthDen t := natPowPos hq t
        have hm := Nat.mul_le_mul_left (cfg.u0 + cfg.capRate * t) hPow1
        exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) hm
      exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))
    have hKeepS : CanKeep (saturatedVarietyTriple cfg) ⟨0, 0, 0, hPosS 0⟩ :=
      canKeepOfVarietyLeCap cfg (saturatedVariety cfg) hPosS hLeS
    have hTraceS :
        Trace (saturatedVarietyTriple cfg).proc ⟨0, 0, 0, hPosS 0⟩ [0, 0] ⟨2, 0, 0, hPosS 2⟩ :=
      .cons (m := ⟨1, 0, 0, hPosS 1⟩) ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))
    exact ⟨hKeepS, hTraceS⟩

/-- Single-field saturation ablation: raising `satCap` above `uncappedVariety cfg t*` breaks
`OneOperator.CanKeep` on `saturatedVarietyTriple` whenever `0 < growthDen < growthNum`,
`0 < c0`, and `0 < u0`. -/
theorem saturationCapFlipBreaksCanKeep (cfg : VarietyCfg)
    (hc : 0 < cfg.c0) (hu : 0 < cfg.u0)
    (hq : 0 < cfg.growthDen) (hpq : cfg.growthDen < cfg.growthNum)
    (hHighSat :
      uncappedVariety cfg (2 * cfg.growthDen * cfg.growthDen * (cfg.u0 + cfg.capRate) + 1) ≤
        cfg.satCap) :
    let hPosS : ∀ t, 0 < saturatedVariety cfg t :=
      fun t => leNatMin (Nat.mul_pos hc (natPowPos (Nat.lt_trans hq hpq) t))
        (Nat.lt_of_lt_of_le
          (Nat.mul_pos hc (natPowPos (Nat.lt_trans hq hpq) _)) hHighSat)
    ¬ CanKeep (saturatedVarietyTriple cfg) ⟨0, 0, 0, hPosS 0⟩ := by
  let tStar := 2 * cfg.growthDen * cfg.growthDen * (cfg.u0 + cfg.capRate) + 1
  have hp : 0 < cfg.growthNum := Nat.lt_trans hq hpq
  have hSatPos : 0 < cfg.satCap :=
    Nat.lt_of_lt_of_le (Nat.mul_pos hc (natPowPos hp tStar)) hHighSat
  have hPosS : ∀ t, 0 < saturatedVariety cfg t :=
    fun t => leNatMin (Nat.mul_pos hc (natPowPos hp t)) hSatPos
  have hEqAtStar : saturatedVariety cfg tStar = uncappedVariety cfg tStar :=
    natMinEqLeft hHighSat
  have hLt : effectiveCap cfg tStar < saturatedVariety cfg tStar := by
    rw [hEqAtStar]
    exact expOvertakesLinearRatio hc hq hpq (Nat.le_refl tStar)
  exact notCanKeepBackward cfg (saturatedVariety cfg) hPosS tStar
    (notCanKeepAtCollision cfg (saturatedVariety cfg) hu hq tStar hLt (hPosS (tStar + 1)))

/-- Concrete non-trivial two-step witness on `c0 = 2, u0 = 2, growthNum = 1, growthDen = 1,
capRate = 1, satCap = 2`: tracks distinct scenario indices `0 → 1 → 0` while preserving `CanKeep`,
and flipping ONLY `growthNum` from `1` to `2` breaks `CanKeep`. -/
theorem concreteBrakeWitnessAndSingleFieldFlip :
    let braked : VarietyCfg := ⟨2, 1, 1, 2, 1, 2⟩
    let raced : VarietyCfg := { braked with growthNum := 2 }
    let hPosB : ∀ t, 0 < uncappedVariety braked t :=
      fun t => Nat.mul_pos (Nat.succ_pos 1) (natPowPos (Nat.succ_pos 0) t)
    let hPosR0 : 0 < uncappedVariety raced 0 :=
      Nat.mul_pos (Nat.succ_pos 1) (natPowPos (Nat.succ_pos 1) 0)
    let s0 : VarietyState (uncappedVariety braked) := ⟨0, 0, 0, hPosB 0⟩
    let s1 : VarietyState (uncappedVariety braked) :=
      ⟨1, 1, 0, by show 1 < 2 * natPow 1 1; decide⟩
    let s2 : VarietyState (uncappedVariety braked) := ⟨2, 0, 0, hPosB 2⟩
    CanKeep (varietyTriple braked) s0 ∧
    Trace (varietyTriple braked).proc s0 [0, 1] s2 ∧
    (varietyTriple braked).guard s1 ∧ (varietyTriple braked).guard s2 ∧
    ¬ CanKeep (varietyTriple raced) ⟨0, 0, 0, hPosR0⟩ := by
  intro braked raced hPosB hPosR0 s0 s1 s2
  have hRes := (escapeBrakeOrSaturationPreservesViability braked
    (Nat.succ_pos 1) (Nat.succ_pos 0) (Nat.succ_pos 0)).1 (Nat.le_refl 2) (Nat.le_refl 1)
  refine ⟨hRes.1, ?_, rfl, rfl, hRes.2.2⟩
  exact .cons (m := s1) ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ (.nil _))

/-! ## 5. Parameter Independence of the Conflict Variety Wall -/

/-- **Evaluative Non-Entailment (`conflictWallParamIndep`):**
direct instantiation of `Dao.Core.Kernel.Boundaries.ParamIndep.cannotEntail`. Any descriptive
capacity-variety law `law : VarietyCfg → V → Prop` that does not depend on the evaluative choice
parameter `v : V` (for instance, whether to adopt braking, fallback, or expansion) cannot entail a
target choice `Target : V → Prop` whenever some admissible counter-parameter `v0` violates `Target`. -/
theorem conflictWallParamIndep {V : Type}
    (law : VarietyCfg → V → Prop) (hIndep : ParamIndep law)
    (Target : V → Prop) {cfg : VarietyCfg} {v v0 : V}
    (hHolds : law cfg v) (hFails : ¬ Target v0) :
    ¬ (∀ cfg' v', law cfg' v' → Target v') :=
  hIndep.cannotEntail hHolds hFails

/-- Concrete instantiation: the growth-rate inequality `cfg.growthDen < cfg.growthNum` holds
identically for both evaluative choices `true` (brake) and `false` (continue racing), so it does
not entail `Target := fun v => v = true`. -/
theorem growthInequalityDoesNotEntailBrake :
    let cfg : VarietyCfg := ⟨2, 2, 1, 2, 1, 2⟩
    let law : VarietyCfg → Bool → Prop := fun c _ => c.growthDen < c.growthNum
    let Target : Bool → Prop := fun v => v = true
    ParamIndep law ∧ law cfg true ∧ ¬ Target false ∧
    ¬ (∀ c' v', law c' v' → Target v') :=
  let cfg : VarietyCfg := ⟨2, 2, 1, 2, 1, 2⟩
  let law : VarietyCfg → Bool → Prop := fun c _ => c.growthDen < c.growthNum
  let Target : Bool → Prop := fun v => v = true
  have hInd : ParamIndep law := paramIndepOfDynamics (fun (c : VarietyCfg) => c.growthDen < c.growthNum)
  have hHolds : law cfg true := Nat.lt_succ_self 1
  have hFails : ¬ Target false := Bool.noConfusion
  ⟨hInd, hHolds, hFails, conflictWallParamIndep law hInd Target (v := true) hHolds hFails⟩

end Dao.Alignment.Theory.ConflictVarietyWall
