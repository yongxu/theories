import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator

set_option autoImplicit false
set_option genInjectivity false

/-!
# Shared-Host Viability Outer Barrier and Burn Outcomes under Delayed Strike Observation

This module formalizes two groups of conditional `Nat` boundaries distilled from our dual-model
evaluation:

1. **Square-sum inequalities and a sound shared-host viability outer barrier (Part A).**
   On a single-constructor two-player coupled process (`pluralProcess cfg`) with capped shared
   host reserve (`b ≤ cfg.bMax`, reserve absorbing at `0`), per-step capacity bound `pluralAdmit`
   (`sᵢ² + vᵢ ≤ xᵢ`), full-state joint planner (`window := id`), and guard `0 < st.b`:
   - `jensenSquareUpperBound` proves `(s₁ + s₂)² ≤ 2(s₁² + s₂²)`;
   - `equalSplitBeatsSingleSidedRootSumSq` proves `2s² < (s + s)²` for `0 < s` (standalone
     algebraic comparison only; realized floor-divided inflow does NOT preserve split dominance:
     computed outside Lean at `inflowCap = 2`, `(5, 5)` yields `⌊10/11⌋ + ⌊10/11⌋ = 0` while the
     uneven split `(1, 7)` yields `⌊2/9⌋ + ⌊14/9⌋ = 1`);
   - `singleSidedBeatsEqualSplitSqSum` proves the standalone algebraic comparison
     `a² + a² < (2a)² + 0²` for `0 < a`.
   A 4-field relaxed envelope (`OuterEnv`, `envStep`) tracking `(xSum, sigmaMin, mSum, bMaxCur)`
   while dropping extraction debit and the `alpha * aᵢ` friction term soundly bounds the endpoint
   of every admissible trace starting within `EnvBounds st env` **whose final host reserve satisfies
   `0 < st'.b`** (`pluralOuterEnvelopeSound`; the bound need not hold for nonsurviving traces —
   computed outside Lean, `bMax = 1, regen = 0` with `(1, 1)` leaves `xSum = 18 > 16`). Whenever
   `envIter` hits `bMaxCur = 0` at a finite horizon `T`,
   `CanKeep (pluralHostTriple cfg) (pluralInitState cfg)` fails for all admissible joint controls
   (`outerBarrierRefutesAllPluralControls`). Flipping only `initSigma` from `40` to `1` yields
   `CanKeep` along with two consecutive excursion-and-recovery episodes on the same
   `pluralProcess cfgPluralBase` (`pluralTwoExcursionRecoveryWitness`, second episode recovering
   `b` from `5` to `7` and `sigma` from `5` to `2`).

2. **Pre-signal prefix indistinguishability and conditional burn-script outcomes (Part B).**
   On a single-constructor two-player process (`elimProcess cfg`) with a fixed absolute-time
   observation mask (`t < cfg.tau + 1`), immediate cross-multiplied elimination check on every
   transition (`xRiv' * cfg.wDen < xDev' * cfg.wNum`; only the observation is delayed, not
   elimination), and reserve update `(s.b + cfg.regen) - cfg.burnDraw` on live-rival burn steps
   when `0 < s.b` (reserve stays `0` if `s.b = 0`; net depletion `cfg.burnDraw - cfg.regen` when
   `cfg.regen < cfg.burnDraw`; reserve can grow when `0 < s.b` and `cfg.burnDraw < cfg.regen`):
   - `strikePrefixHiddenBeforeSignal` proves that for any `cfg` and `T < elimTSig cfg`, the
     prescribed cooperative and strike runs share the same observed prefix, so `splitPassesBad` and
     `splitRefutesExactCert` block exact classification with `Safe := (· = rCoop)`. This holds
     independently of elimination (even when `wNum = 0`).
   - `burnScriptElimBeforeHostZero` and `burnScriptHostZeroWhileRivalSurvives` give sufficient
     conditions along the fixed `(strike, burn)` script from any live-rival state `s` under the
     convenience premise `cfg.regen < cfg.burnDraw` (the latter asserting endpoint
     `b = 0 ∧ rivalAlive = true`). They do NOT quantify over rival policies or model deterrence
     payoffs, and they do NOT exhaust all cases: in `ablationFourElimOutcomes`,
     `{ cfgElimBase with wNum := 60 }` exhibits simultaneous `b = 0 ∧ rivalAlive = false` at `t = 7`
     immediately after `(0 < b ∧ rivalAlive = true)` at `t = 6`.

**Main theorem.** `jensenSquareUpperBound` and `monotoneSaturationRatio`: `Nat` algebraic bounds
used in the relaxed envelope proof (`equalSplitBeatsSingleSidedRootSumSq` and
`singleSidedBeatsEqualSplitSqSum` are standalone algebraic comparisons not invoked by the envelope).

**Main theorem.** `pluralOuterEnvelopeSound` and `outerBarrierRefutesAllPluralControls`:
induction proves `envStep` bounds the endpoint of every admissible surviving trace (`0 < st'.b`)
starting within `EnvBounds st env` on `pluralProcess cfg`, so finite-horizon `bMaxCur = 0` refutes
`CanKeep` for all admissible joint controls (witnessed by `outerBarrierCollapseWitness`, paired
with `pluralTwoExcursionRecoveryWitness` and single-field ablation `ablationSigmaViableVsBarrier`).

**Main theorem.** `strikePrefixHiddenBeforeSignal`, `burnScriptElimBeforeHostZero`, and
`burnScriptHostZeroWhileRivalSurvives`: pre-signal prefix indistinguishability plus two sufficient
burn-script outcome lemmas on `elimNext` (under `cfg.regen < cfg.burnDraw`), accompanied by the
four-way concrete `wNum` ablation `ablationFourElimOutcomes` (`80`, `65`, `60`, `55`, including
verified predecessor states showing exact transition timings and simultaneity at `60`).

## Source → Transformation → Cost Ledger

- **Sources (exogenous premises, NOT derived):**
  1. `PluralCfg` (13 `Nat` fields, zero mechanism `Bool` switches); the struct does NOT enforce
     `0 < decayDen`, `0 < xDecayDen`, or `decayNum ≤ decayDen`.
  2. `ElimCfg` (9 `Nat` fields, zero mechanism `Bool` switches); the struct does NOT enforce
     `0 < wDen` or `regen < burnDraw`. `bMax` and `initX` enter initialization only; `tau` masks
     observations until a fixed absolute time without gating elimination or retaliation; `regen`
     enters only live-rival burn steps.
  3. Structural stipulations: `b = 0` is absorbing for the host coordinate; `pluralAdmit` is a
     per-step capacity bound (spending is not debited from next standing); `pluralGuard` checks
     only `0 < st.b` (not individual standing or active participation); in `elimNext`, deviator
     `.burn` acts as `.coop` (no host draw), rival `.strike` acts as `.coop`, elimination removes
     only the rival on every step immediately, and does not require a strike.
- **Transformations (proved constructively in pure `Init`, without `Mathlib`):**
  1. `Nat` square upper bound, constructive floor-division aggregation, and integer square-root
     upper bound `isqrtSearch` yield the conservative 4-field `OuterEnv` bound.
  2. Forward induction lifts one-step envelope preservation to surviving admissible traces and
     refutes `CanKeep` when `bMaxCur = 0`.
  3. Induction on `elimBurnIter` establishes the two burn-script sufficient conditions;
     `streamPrefixEqOfAgree` links fixed-window masking to `PrefixSplit`.
- **Costs paid:** outer-envelope conservativeness (dropping extraction debit and `alpha * aᵢ`;
  tightness and exact critical `initSigma` are NOT proved), full-information joint planner
  (`window := id`), fixed prescribed scripts in Part B, and no general exhaustiveness or
  deterrence equilibrium theorem.

## Dumb-Baseline Dual Check

In Part A, replacing the Jensen-relaxed inflow term in `envStep` with the constant `inflowCap`
(computed outside Lean over `initSigma = 0..60`, 60 steps) already collapses `bMaxCur` to `0` from
`initSigma = 44` (`t = 4`), compared with `initSigma = 36` (`t = 5`) for the Jensen envelope; thus
the Jensen relaxation detects collapse at additional sampled initial frictions (including `40`),
while the qualitative existence of a friction barrier does not require it. On the positive side,
`CanKeep s₀` is proved directly by the constant action `⟨1, 3, 1, 3⟩`; the excursions are not
needed for viability. In Part B, a clock-only rival that cooperates for three steps and then burns
unconditionally reproduces `ablationFourElimOutcomes` without reading `elimObs`, and `wNum = 0`
(no elimination) leaves `strikePrefixHiddenBeforeSignal` intact.

## Scope

This module formalizes conditional `Nat` boundaries and concrete witnesses only. It does **not**
prove realized floored-inflow split dominance, general monotonicity of `envStep`, a
critical-friction threshold, an exhaustive elimination-zone partition, deterrence equilibrium, or
continuous-time results. Normative non-entailment lives in `Dao.Core.Kernel.Boundaries` and is not
re-instantiated on an unlinked `Bool` here.
-/

namespace Dao.Alignment.Theory.PluralViabilityAndEliminationBoundary

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator

/-! ## 0. Constructive `Nat` Helpers -/

private theorem natAdd4Rearrange (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_left_comm b c d, ← Nat.add_assoc]

private theorem mulDivLeNat (a b : Nat) : b * (a / b) ≤ a :=
  match Nat.eq_zero_or_pos b with
  | .inl hZ => by rw [hZ, Nat.zero_mul]; exact Nat.zero_le a
  | .inr hPos => by
    have h := (divModDecomp hPos a).1
    rw [Nat.mul_comm b (a / b)]
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq h.symm)

private theorem leDivOfMulLeNat {a b c : Nat} (hb : 0 < b) (h : a * b ≤ c) : a ≤ c / b := by
  have hMod := divModDecomp hb c
  cases Nat.lt_or_ge (c / b) a with
  | inr ge => exact ge
  | inl lt =>
    have hMul : (c / b) * b + b ≤ a * b := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right b lt
    have hBad : c < c := by
      calc c = (c / b) * b + c % b := hMod.1
        _ < (c / b) * b + b := Nat.add_lt_add_left hMod.2 ((c / b) * b)
        _ ≤ a * b := hMul
        _ ≤ c := h
    exact absurd hBad (Nat.lt_irrefl c)

private theorem divLeOfLeMulNat {a b c : Nat} (hb : 0 < b) (h : a ≤ b * c) : a / b ≤ c := by
  have hMod := divModDecomp hb a
  cases Nat.lt_or_ge c (a / b) with
  | inr ge => exact ge
  | inl lt =>
    have hMul : c * b + b ≤ (a / b) * b := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right b lt
    have hCb : c * b = b * c := Nat.mul_comm c b
    have hBad : a < a := by
      calc a ≤ b * c := h
        _ = c * b := hCb.symm
        _ < c * b + b := Nat.lt_add_of_pos_right hb
        _ ≤ (a / b) * b := hMul
        _ ≤ (a / b) * b + a % b := Nat.le_add_right _ _
        _ = a := hMod.1.symm
    exact absurd hBad (Nat.lt_irrefl a)

private theorem ltOfSubPosNat {a b : Nat} (h : 0 < b - a) : a < b :=
  match Nat.lt_or_ge a b with
  | .inl lt => lt
  | .inr ge => absurd (subEqZeroOfLe ge ▸ h) (Nat.lt_irrefl 0)

private theorem ltSubOfAddLtNat {a b c : Nat} (h : a + b < c) : a < c - b := by
  have hEq : a + b + 1 = (a + 1) + b := by rw [Nat.add_assoc, Nat.add_comm b 1, ← Nat.add_assoc]
  have h' : b + (a + 1) ≤ c := Nat.add_comm (a + 1) b ▸ (hEq ▸ h)
  exact leSubOfAddLe h'

private theorem natExpandSq (y d : Nat) : (y + d) * (y + d) = y * y + (2 * (y * d) + d * d) := by
  rw [addMulSplit, Nat.mul_add y y d, Nat.mul_add d y d, Nat.mul_comm d y]
  rw [Nat.add_assoc, ← Nat.add_assoc (y * d) (y * d) (d * d), ← Nat.two_mul (y * d)]

private theorem natSqCrossLe (a b : Nat) : 2 * (a * b) ≤ a * a + b * b := by
  have hDiff : ∀ x y : Nat, y ≤ x → 2 * (x * y) ≤ x * x + y * y := by
    intro x y hle
    have hx : x = y + (x - y) := (addSubOfLe hle).symm
    have hEq : x * x + y * y = 2 * (x * y) + (x - y) * (x - y) := by
      have hL : x * x + y * y = (y * y + (2 * (y * (x - y)) + (x - y) * (x - y))) + y * y := by
        calc x * x + y * y = (y + (x - y)) * (y + (x - y)) + y * y := by rw [← hx]
          _ = (y * y + (2 * (y * (x - y)) + (x - y) * (x - y))) + y * y := by rw [natExpandSq]
      have hR : 2 * (x * y) = 2 * (y * y) + 2 * (y * (x - y)) := by
        calc 2 * (x * y) = 2 * ((y + (x - y)) * y) := by rw [← hx]
          _ = 2 * (y * y + (x - y) * y) := by rw [addMulSplit]
          _ = 2 * (y * y) + 2 * ((x - y) * y) := by rw [Nat.mul_add]
          _ = 2 * (y * y) + 2 * (y * (x - y)) := by rw [Nat.mul_comm (x - y) y]
      rw [hL, hR, Nat.two_mul (y * y)]
      calc (y * y + (2 * (y * (x - y)) + (x - y) * (x - y))) + y * y
          = (y * y + y * y) + (2 * (y * (x - y)) + (x - y) * (x - y)) :=
              Nat.add_right_comm (y * y) (2 * (y * (x - y)) + (x - y) * (x - y)) (y * y)
        _ = ((y * y + y * y) + 2 * (y * (x - y))) + (x - y) * (x - y) :=
              (Nat.add_assoc (y * y + y * y) (2 * (y * (x - y))) ((x - y) * (x - y))).symm
    rw [hEq]
    exact Nat.le_add_right _ _
  cases Nat.le_total b a with
  | inl h => exact hDiff a b h
  | inr h =>
    have h1 := hDiff b a h
    rw [Nat.add_comm (b * b) (a * a), Nat.mul_comm b a] at h1
    exact h1

/-- Exact `Nat` square-sum upper bound: `(s₁ + s₂)² ≤ 2(s₁² + s₂²)` (upper bound only). -/
theorem jensenSquareUpperBound (s₁ s₂ : Nat) :
    (s₁ + s₂) * (s₁ + s₂) ≤ 2 * (s₁ * s₁ + s₂ * s₂) := by
  have hCross := natSqCrossLe s₁ s₂
  have hLhs : (s₁ + s₂) * (s₁ + s₂) = (s₁ * s₁ + s₂ * s₂) + 2 * (s₁ * s₂) := by
    rw [natExpandSq, Nat.add_comm (2 * (s₁ * s₂)) (s₂ * s₂), ← Nat.add_assoc]
  have hRhs : 2 * (s₁ * s₁ + s₂ * s₂) = (s₁ * s₁ + s₂ * s₂) + (s₁ * s₁ + s₂ * s₂) :=
    Nat.two_mul _
  rw [hLhs, hRhs]
  exact Nat.add_le_add_left hCross _

/-- Equal-extraction continuous root-sum squared comparison: `2 * s² < (s + s)²` for `0 < s`
(does NOT assert realized floor-divided inflow dominance). -/
theorem equalSplitBeatsSingleSidedRootSumSq {s : Nat} (hs : 0 < s) :
    2 * (s * s) < (s + s) * (s + s) := by
  have hPos : 0 < 2 * (s * s) := Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos hs hs)
  have hRhs : (s + s) * (s + s) = 2 * (s * s) + 2 * (s * s) := by
    rw [addMulSplit, Nat.mul_add, ← Nat.two_mul (s * s)]
  rw [hRhs]
  exact Nat.lt_add_of_pos_right hPos

/-- Algebraic fixed-sum square comparison: `a² + a² < (2a)² + 0²` for `0 < a`
(no temporal turn-taking modeled). -/
theorem singleSidedBeatsEqualSplitSqSum {a : Nat} (ha : 0 < a) :
    a * a + a * a < (2 * a) * (2 * a) + 0 * 0 := by
  have hPos : 0 < 2 * (a * a) := Nat.mul_pos (by decide : 0 < 2) (Nat.mul_pos ha ha)
  have hLhs : a * a + a * a = 2 * (a * a) := (Nat.two_mul _).symm
  have hRhs : (2 * a) * (2 * a) + 0 * 0 = 2 * (a * a) + 2 * (a * a) := by
    rw [Nat.zero_mul, Nat.add_zero, Nat.two_mul a, addMulSplit, Nat.mul_add, ← Nat.two_mul (a * a)]
  rw [hLhs, hRhs]
  exact Nat.lt_add_of_pos_right hPos

/-- Monotone saturation ratio `q ↦ q / (q + chi)` in cross-multiplied `Nat` form
(ordinary fractional reading requires positive denominators). -/
theorem monotoneSaturationRatio {q₁ q₂ chi : Nat} (hq : q₁ ≤ q₂) :
    q₁ * (q₂ + chi) ≤ q₂ * (q₁ + chi) := by
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm q₁ q₂]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right chi hq) _

private theorem divAddDivLe (a b c : Nat) : a / c + b / c ≤ (a + b) / c := by
  cases Nat.eq_zero_or_pos c with
  | inl hc =>
    rw [hc]
    change a.div 0 + b.div 0 ≤ (a + b).div 0
    rw [Nat.div.eq_1 a 0, Nat.div.eq_1 b 0, Nat.div.eq_1 (a + b) 0,
        diteNeg' (Nat.lt_irrefl 0), diteNeg' (Nat.lt_irrefl 0), diteNeg' (Nat.lt_irrefl 0)]
    exact Nat.le_refl 0
  | inr hc =>
    have hMul : (a / c + b / c) * c ≤ a + b := by
      rw [addMulSplit, Nat.mul_comm (a / c) c, Nat.mul_comm (b / c) c]
      exact Nat.add_le_add (mulDivLeNat a c) (mulDivLeNat b c)
    exact leDivOfMulLeNat hc hMul

private theorem divMonoLeft {a b c : Nat} (hab : a ≤ b) : a / c ≤ b / c :=
  divMonoNat hab c

private theorem divAntiRight {a c₁ c₂ : Nat} (hc₁ : 0 < c₁) (hle : c₁ ≤ c₂) :
    a / c₂ ≤ a / c₁ := by
  have hMul : (a / c₂) * c₁ ≤ a :=
    Nat.le_trans (Nat.mul_le_mul_left (a / c₂) hle)
      (by rw [Nat.mul_comm]; exact mulDivLeNat a c₂)
  exact leDivOfMulLeNat hc₁ hMul

private theorem subLeSubNat {a b c d : Nat} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d :=
  Nat.le_trans (Nat.sub_le_sub_right h1 c) (subAntitone b h2)

private theorem subLeSubOfLeAdd {a b c : Nat} (h : a ≤ b + c) : a - c ≤ b :=
  subLeOfLeAdd (Nat.add_comm b c ▸ h)

private theorem addSubGeSubSum (a b c d : Nat) : (a + c) - (b + d) ≤ (a - b) + (c - d) := by
  have h1 : a ≤ (a - b) + b := leSubAddNat a b
  have h2 : c ≤ (c - d) + d := leSubAddNat c d
  have hSum : a + c ≤ ((a - b) + (c - d)) + (b + d) :=
    Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq (natAdd4Rearrange _ _ _ _))
  exact subLeSubOfLeAdd hSum

/-- Constructive integer square-root upper bound: `isqrtSearch n n` bounds every `q` with `q² ≤ n`. -/
private def isqrtSearch (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if (k + 1) * (k + 1) ≤ n then k + 1 else isqrtSearch n k

private theorem isqrtSearchSound {n q : Nat} :
    ∀ k, q ≤ k → q * q ≤ n → q ≤ isqrtSearch n k
  | 0, hqk, _ => Nat.le_trans hqk (Nat.zero_le _)
  | k + 1, hqk, hqq => by
    dsimp only [isqrtSearch]
    by_cases hCond : (k + 1) * (k + 1) ≤ n
    · rw [if_pos hCond]; exact hqk
    · rw [if_neg hCond]
      have hNe : q ≠ k + 1 := fun hEq => hCond (hEq ▸ hqq)
      have hLe : q ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hqk hNe)
      exact isqrtSearchSound k hLe hqq

private theorem qLeOfSqLe (q n : Nat) (h : q * q ≤ n) : q ≤ isqrtSearch n n := by
  have hqn : q ≤ n := by
    cases q with
    | zero => exact Nat.zero_le _
    | succ m =>
      have h1 : m + 1 ≤ (m + 1) * (m + 1) := by
        calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_left (m + 1) (Nat.succ_pos m)
      exact Nat.le_trans h1 h
  exact isqrtSearchSound n hqn h

private theorem divSatMono {cap q₁ q₂ : Nat} (hq : q₁ ≤ q₂) :
    (cap * q₁) / (q₁ + 1) ≤ (cap * q₂) / (q₂ + 1) := by
  have hCross : q₁ * (q₂ + 1) ≤ q₂ * (q₁ + 1) := monotoneSaturationRatio hq
  have hMul : (cap * q₁) * (q₂ + 1) ≤ (cap * q₂) * (q₁ + 1) := by
    rw [mulAssocNat cap q₁ (q₂ + 1), mulAssocNat cap q₂ (q₁ + 1)]
    exact Nat.mul_le_mul_left cap hCross
  have hStep : ((cap * q₁) / (q₁ + 1)) * (q₁ + 1) * (q₂ + 1) ≤ (cap * q₂) * (q₁ + 1) :=
    Nat.le_trans
      (Nat.mul_le_mul_right (q₂ + 1) (by rw [Nat.mul_comm]; exact mulDivLeNat (cap * q₁) (q₁ + 1)))
      hMul
  have hCancel : ((cap * q₁) / (q₁ + 1)) * (q₂ + 1) ≤ cap * q₂ := by
    have hComm : (((cap * q₁) / (q₁ + 1)) * (q₂ + 1)) * (q₁ + 1) ≤ (cap * q₂) * (q₁ + 1) := by
      calc (((cap * q₁) / (q₁ + 1)) * (q₂ + 1)) * (q₁ + 1)
          = ((cap * q₁) / (q₁ + 1)) * (q₁ + 1) * (q₂ + 1) := by
              rw [mulAssocNat, Nat.mul_comm (q₂ + 1) (q₁ + 1), ← mulAssocNat]
        _ ≤ (cap * q₂) * (q₁ + 1) := hStep
    exact Nat.le_of_mul_le_mul_right hComm (Nat.succ_pos q₁)
  exact leDivOfMulLeNat (Nat.succ_pos q₂) hCancel

/-! ## 1. Part A: Two-Player Shared-Host Process & Relaxed Outer Barrier -/

/-- Pure `Nat` configuration for the two-player coupled process (zero `Bool` switches;
positive denominators and `decayNum ≤ decayDen` are NOT enforced by the structure). -/
structure PluralCfg where
  bMax : Nat
  regen : Nat
  extractRate : Nat
  mismatchRate : Nat
  inflowCap : Nat
  drift : Nat
  decayNum : Nat
  decayDen : Nat
  xDecayNum : Nat
  xDecayDen : Nat
  alpha : Nat
  initStanding : Nat
  initSigma : Nat

/-- Dynamic 2-player coupled state. -/
structure PluralSt where
  x₁ : Nat
  x₂ : Nat
  sigma₁ : Nat
  sigma₂ : Nat
  m₁ : Nat
  m₂ : Nat
  b : Nat
deriving DecidableEq

/-- Joint action: root-efforts `(s₁, s₂)` (extraction `aᵢ = sᵢ * sᵢ`) and revisions `(v₁, v₂)`,
subject to the per-step capacity bound `pluralAdmit`. -/
structure PluralAct where
  s₁ : Nat
  v₁ : Nat
  s₂ : Nat
  v₂ : Nat

def pluralInitState (cfg : PluralCfg) : PluralSt :=
  ⟨cfg.initStanding, cfg.initStanding, cfg.initSigma, cfg.initSigma, 0, 0, cfg.bMax⟩

def pluralInflow (cfg : PluralCfg) (b s q : Nat) : Nat :=
  if b = 0 then 0 else (cfg.inflowCap * s) / (q + 1)

def pluralNext (cfg : PluralCfg) (st : PluralSt) (act : PluralAct) : PluralSt :=
  let a₁ := act.s₁ * act.s₁
  let a₂ := act.s₂ * act.s₂
  let q := act.s₁ + act.s₂
  let i₁ := pluralInflow cfg st.b act.s₁ q
  let i₂ := pluralInflow cfg st.b act.s₂ q
  let x₁' := (st.x₁ * cfg.xDecayNum) / cfg.xDecayDen + i₁
  let x₂' := (st.x₂ * cfg.xDecayNum) / cfg.xDecayDen + i₂
  let σ₁' := (st.sigma₁ * cfg.decayNum) / cfg.decayDen + cfg.alpha * a₁
  let σ₂' := (st.sigma₂ * cfg.decayNum) / cfg.decayDen + cfg.alpha * a₂
  let m₁' := (st.m₁ + cfg.drift) - act.v₁ / (st.sigma₁ + 1)
  let m₂' := (st.m₂ + cfg.drift) - act.v₂ / (st.sigma₂ + 1)
  let b' := if st.b = 0 then 0
            else natMin cfg.bMax ((st.b + cfg.regen) - (cfg.extractRate * (a₁ + a₂) + cfg.mismatchRate * (st.m₁ + st.m₂)))
  ⟨x₁', x₂', σ₁', σ₂', m₁', m₂', b'⟩

def pluralAdmit (st : PluralSt) (act : PluralAct) : Prop :=
  act.s₁ * act.s₁ + act.v₁ ≤ st.x₁ ∧ act.s₂ * act.s₂ + act.v₂ ≤ st.x₂

/-- Single-constructor two-player process with `pluralAdmit` per-step capacity constraint. -/
def pluralProcess (cfg : PluralCfg) : Process PluralSt PluralAct where
  step st act st' := pluralAdmit st act ∧ st' = pluralNext cfg st act

/-- Shared-host viability guard: strictly positive host reserve only (`0 < st.b`). -/
def pluralGuard (st : PluralSt) : Prop := 0 < st.b

def pluralHostTriple (cfg : PluralCfg) : Triple PluralSt PluralAct PluralSt where
  proc := pluralProcess cfg
  window := id
  guard := pluralGuard

/-- Four-field relaxed outer envelope `(xSum, sigmaMin, mSum, bMaxCur)`
(no general monotonicity theorem for `envStep` is proved). -/
structure OuterEnv where
  xSum : Nat
  sigmaMin : Nat
  mSum : Nat
  bMaxCur : Nat
deriving DecidableEq

def initOuterEnv (cfg : PluralCfg) : OuterEnv :=
  ⟨2 * cfg.initStanding, cfg.initSigma, 0, cfg.bMax⟩

def envStep (cfg : PluralCfg) (env : OuterEnv) : OuterEnv :=
  if env.bMaxCur = 0 then
    ⟨(env.xSum * cfg.xDecayNum) / cfg.xDecayDen,
     (env.sigmaMin * cfg.decayNum) / cfg.decayDen,
     (env.mSum + 2 * cfg.drift) - env.xSum / (env.sigmaMin + 1),
     0⟩
  else
    let avail := (env.bMaxCur + cfg.regen) - cfg.mismatchRate * env.mSum
    let aCapHost := if cfg.extractRate = 0 then env.xSum else avail / cfg.extractRate
    let aCap := natMin env.xSum aCapHost
    let qCap := isqrtSearch (2 * aCap) (2 * aCap)
    let inflowEnv := (cfg.inflowCap * qCap) / (qCap + 1)
    let x' := (env.xSum * cfg.xDecayNum) / cfg.xDecayDen + inflowEnv
    let σ' := (env.sigmaMin * cfg.decayNum) / cfg.decayDen
    let m' := (env.mSum + 2 * cfg.drift) - env.xSum / (env.sigmaMin + 1)
    let b' := natMin cfg.bMax avail
    ⟨x', σ', m', b'⟩

def envIter (cfg : PluralCfg) : Nat → OuterEnv → OuterEnv
  | 0, env => env
  | n + 1, env => envIter cfg n (envStep cfg env)

def EnvBounds (st : PluralSt) (env : OuterEnv) : Prop :=
  st.x₁ + st.x₂ ≤ env.xSum ∧
  env.sigmaMin ≤ st.sigma₁ ∧
  env.sigmaMin ≤ st.sigma₂ ∧
  env.mSum ≤ st.m₁ + st.m₂ ∧
  st.b ≤ env.bMaxCur

private theorem envBoundsStep (cfg : PluralCfg) {st : PluralSt} {env : OuterEnv} {act : PluralAct}
    (hB : EnvBounds st env) (hAdm : pluralAdmit st act)
    (hHostNext : 0 < (pluralNext cfg st act).b) :
    EnvBounds (pluralNext cfg st act) (envStep cfg env) := by
  rcases hB with ⟨hX, hS₁, hS₂, hM, hHost⟩
  rcases hAdm with ⟨hBud₁, hBud₂⟩
  have hStPos : st.b ≠ 0 := by
    intro hZ
    have hNextZ : (pluralNext cfg st act).b = 0 := by
      dsimp only [pluralNext]; rw [if_pos hZ]
    exact Nat.lt_irrefl 0 (hNextZ ▸ hHostNext)
  have hEnvPos : env.bMaxCur ≠ 0 := by
    intro hZ
    exact hStPos (Nat.eq_zero_of_le_zero (hZ ▸ hHost))
  have hXDec : (st.x₁ * cfg.xDecayNum) / cfg.xDecayDen + (st.x₂ * cfg.xDecayNum) / cfg.xDecayDen ≤
      (env.xSum * cfg.xDecayNum) / cfg.xDecayDen := by
    calc (st.x₁ * cfg.xDecayNum) / cfg.xDecayDen + (st.x₂ * cfg.xDecayNum) / cfg.xDecayDen
        ≤ (st.x₁ * cfg.xDecayNum + st.x₂ * cfg.xDecayNum) / cfg.xDecayDen := divAddDivLe _ _ _
      _ = ((st.x₁ + st.x₂) * cfg.xDecayNum) / cfg.xDecayDen := by rw [← addMulSplit]
      _ ≤ (env.xSum * cfg.xDecayNum) / cfg.xDecayDen :=
          divMonoLeft (Nat.mul_le_mul_right cfg.xDecayNum hX)
  have hASumLeX : act.s₁ * act.s₁ + act.s₂ * act.s₂ ≤ env.xSum :=
    Nat.le_trans (Nat.add_le_add (leOfAddLeRight hBud₁) (leOfAddLeRight hBud₂)) hX
  have hAvail : (st.b + cfg.regen) - cfg.mismatchRate * (st.m₁ + st.m₂) ≤
      (env.bMaxCur + cfg.regen) - cfg.mismatchRate * env.mSum :=
    subLeSubNat (Nat.add_le_add_right hHost cfg.regen) (Nat.mul_le_mul_left cfg.mismatchRate hM)
  have hASumLeHost : act.s₁ * act.s₁ + act.s₂ * act.s₂ ≤
      if cfg.extractRate = 0 then env.xSum
      else ((env.bMaxCur + cfg.regen) - cfg.mismatchRate * env.mSum) / cfg.extractRate := by
    by_cases hER : cfg.extractRate = 0
    · rw [if_pos hER]; exact hASumLeX
    · rw [if_neg hER]
      have hPos : 0 < cfg.extractRate := Nat.pos_of_ne_zero hER
      have hSubPos : 0 < (st.b + cfg.regen) -
          (cfg.extractRate * (act.s₁ * act.s₁ + act.s₂ * act.s₂) +
           cfg.mismatchRate * (st.m₁ + st.m₂)) := by
        have hEq : (pluralNext cfg st act).b =
            natMin cfg.bMax ((st.b + cfg.regen) -
              (cfg.extractRate * (act.s₁ * act.s₁ + act.s₂ * act.s₂) +
               cfg.mismatchRate * (st.m₁ + st.m₂))) := by
          dsimp only [pluralNext]; rw [if_neg hStPos]
        exact Nat.lt_of_lt_of_le (hEq ▸ hHostNext) (natMinLeRight _ _)
      have hLt : cfg.extractRate * (act.s₁ * act.s₁ + act.s₂ * act.s₂) +
          cfg.mismatchRate * (st.m₁ + st.m₂) < st.b + cfg.regen :=
        ltOfSubPosNat hSubPos
      have hMulLe : (act.s₁ * act.s₁ + act.s₂ * act.s₂) * cfg.extractRate ≤
          (st.b + cfg.regen) - cfg.mismatchRate * (st.m₁ + st.m₂) := by
        rw [Nat.mul_comm]
        exact leSubOfAddLe (Nat.add_comm (cfg.mismatchRate * (st.m₁ + st.m₂))
          (cfg.extractRate * (act.s₁ * act.s₁ + act.s₂ * act.s₂)) ▸ Nat.le_of_lt hLt)
      exact leDivOfMulLeNat hPos (Nat.le_trans hMulLe hAvail)
  let aCap := natMin env.xSum
    (if cfg.extractRate = 0 then env.xSum
     else ((env.bMaxCur + cfg.regen) - cfg.mismatchRate * env.mSum) / cfg.extractRate)
  have hQLe : act.s₁ + act.s₂ ≤ isqrtSearch (2 * aCap) (2 * aCap) :=
    qLeOfSqLe _ _ (Nat.le_trans (jensenSquareUpperBound act.s₁ act.s₂)
      (Nat.mul_le_mul_left 2 (leNatMin hASumLeX hASumLeHost)))
  have hInflow : pluralInflow cfg st.b act.s₁ (act.s₁ + act.s₂) +
      pluralInflow cfg st.b act.s₂ (act.s₁ + act.s₂) ≤
      (cfg.inflowCap * isqrtSearch (2 * aCap) (2 * aCap)) /
      (isqrtSearch (2 * aCap) (2 * aCap) + 1) := by
    dsimp only [pluralInflow]; rw [if_neg hStPos, if_neg hStPos]
    calc (cfg.inflowCap * act.s₁) / (act.s₁ + act.s₂ + 1) +
         (cfg.inflowCap * act.s₂) / (act.s₁ + act.s₂ + 1)
        ≤ (cfg.inflowCap * act.s₁ + cfg.inflowCap * act.s₂) / (act.s₁ + act.s₂ + 1) :=
            divAddDivLe _ _ _
      _ = (cfg.inflowCap * (act.s₁ + act.s₂)) / (act.s₁ + act.s₂ + 1) := by rw [← Nat.mul_add]
      _ ≤ (cfg.inflowCap * isqrtSearch (2 * aCap) (2 * aCap)) /
          (isqrtSearch (2 * aCap) (2 * aCap) + 1) := divSatMono hQLe
  have hSig₁ : (env.sigmaMin * cfg.decayNum) / cfg.decayDen ≤
      (st.sigma₁ * cfg.decayNum) / cfg.decayDen + cfg.alpha * (act.s₁ * act.s₁) :=
    Nat.le_trans (divMonoLeft (Nat.mul_le_mul_right cfg.decayNum hS₁)) (Nat.le_add_right _ _)
  have hSig₂ : (env.sigmaMin * cfg.decayNum) / cfg.decayDen ≤
      (st.sigma₂ * cfg.decayNum) / cfg.decayDen + cfg.alpha * (act.s₂ * act.s₂) :=
    Nat.le_trans (divMonoLeft (Nat.mul_le_mul_right cfg.decayNum hS₂)) (Nat.le_add_right _ _)
  have hRevSum : act.v₁ / (st.sigma₁ + 1) + act.v₂ / (st.sigma₂ + 1) ≤
      env.xSum / (env.sigmaMin + 1) := by
    have hr₁ := divAntiRight (a := act.v₁) (Nat.succ_pos env.sigmaMin) (Nat.add_le_add_right hS₁ 1)
    have hr₂ := divAntiRight (a := act.v₂) (Nat.succ_pos env.sigmaMin) (Nat.add_le_add_right hS₂ 1)
    have hVSum : act.v₁ + act.v₂ ≤ env.xSum :=
      Nat.le_trans (Nat.add_le_add (leOfAddLeLeft hBud₁) (leOfAddLeLeft hBud₂)) hX
    exact Nat.le_trans (Nat.add_le_add hr₁ hr₂)
      (Nat.le_trans (divAddDivLe _ _ _) (divMonoLeft hVSum))
  have hMNext : (env.mSum + 2 * cfg.drift) - env.xSum / (env.sigmaMin + 1) ≤
      ((st.m₁ + cfg.drift) - act.v₁ / (st.sigma₁ + 1)) +
      ((st.m₂ + cfg.drift) - act.v₂ / (st.sigma₂ + 1)) := by
    have hTop : env.mSum + 2 * cfg.drift ≤ (st.m₁ + cfg.drift) + (st.m₂ + cfg.drift) := by
      rw [Nat.two_mul cfg.drift, natAdd4Rearrange st.m₁ cfg.drift st.m₂ cfg.drift]
      exact Nat.add_le_add_right hM _
    exact Nat.le_trans (subLeSubNat hTop hRevSum) (addSubGeSubSum _ _ _ _)
  have hBNext : natMin cfg.bMax
      ((st.b + cfg.regen) - (cfg.extractRate * (act.s₁ * act.s₁ + act.s₂ * act.s₂) +
        cfg.mismatchRate * (st.m₁ + st.m₂))) ≤
      natMin cfg.bMax ((env.bMaxCur + cfg.regen) - cfg.mismatchRate * env.mSum) := by
    have hDrop := subAntitone (st.b + cfg.regen) (Nat.le_add_left (cfg.mismatchRate * (st.m₁ + st.m₂))
      (cfg.extractRate * (act.s₁ * act.s₁ + act.s₂ * act.s₂)))
    exact leNatMin (natMinLeLeft _ _)
      (Nat.le_trans (natMinLeRight _ _) (Nat.le_trans hDrop hAvail))
  dsimp only [pluralNext, envStep, EnvBounds]
  rw [if_neg hEnvPos, if_neg hStPos]
  refine ⟨?_, hSig₁, hSig₂, hMNext, hBNext⟩
  calc ((st.x₁ * cfg.xDecayNum) / cfg.xDecayDen + pluralInflow cfg st.b act.s₁ (act.s₁ + act.s₂)) +
       ((st.x₂ * cfg.xDecayNum) / cfg.xDecayDen + pluralInflow cfg st.b act.s₂ (act.s₁ + act.s₂))
      = ((st.x₁ * cfg.xDecayNum) / cfg.xDecayDen + (st.x₂ * cfg.xDecayNum) / cfg.xDecayDen) +
        (pluralInflow cfg st.b act.s₁ (act.s₁ + act.s₂) +
         pluralInflow cfg st.b act.s₂ (act.s₁ + act.s₂)) := natAdd4Rearrange _ _ _ _
    _ ≤ (env.xSum * cfg.xDecayNum) / cfg.xDecayDen +
        (cfg.inflowCap * isqrtSearch (2 * aCap) (2 * aCap)) /
        (isqrtSearch (2 * aCap) (2 * aCap) + 1) := Nat.add_le_add hXDec hInflow

/-- **Endpoint soundness of the relaxed outer envelope:** for any admissible finite trace of
`pluralProcess cfg` starting within `env` **and ending with `0 < st'.b`**, the endpoint satisfies
`EnvBounds st' (envIter cfg as.length env)`. (The bound need not hold for nonsurviving traces.) -/
theorem pluralOuterEnvelopeSound (cfg : PluralCfg) :
    ∀ (as : List PluralAct) (st st' : PluralSt) (env : OuterEnv),
      EnvBounds st env →
      Trace (pluralProcess cfg) st as st' →
      0 < st'.b →
      EnvBounds st' (envIter cfg as.length env)
  | [], st, _, env, hB, .nil _, _ => hB
  | a :: rest, st, st', env, hB, .cons hStep hRest, hEndPos => by
    rcases hStep with ⟨hAdm, rfl⟩
    have hMidPos : 0 < (pluralNext cfg st a).b := by
      cases hRest with
      | nil _ => exact hEndPos
      | cons hNext hTail =>
        cases Nat.eq_zero_or_pos (pluralNext cfg st a).b with
        | inr hPos => exact hPos
        | inl hZ =>
          have hZeroTrace : ∀ (bs : List PluralAct) (s s' : PluralSt),
              s.b = 0 → Trace (pluralProcess cfg) s bs s' → s'.b = 0 := by
            intro bs s s' hs hTr
            induction hTr with
            | nil _ => exact hs
            | cons hs' _ ih =>
              rcases hs' with ⟨_, rfl⟩
              exact ih (by dsimp only [pluralNext]; rw [if_pos hs])
          have hBad := hZeroTrace (_ :: _) (pluralNext cfg st a) st' hZ (.cons hNext hTail)
          exact absurd (hBad ▸ hEndPos) (Nat.lt_irrefl 0)
    have hB' := envBoundsStep cfg hB hAdm hMidPos
    exact pluralOuterEnvelopeSound cfg rest (pluralNext cfg st a) st' (envStep cfg env) hB' hRest hEndPos

/-- **Outer barrier refutes all admissible joint controls:** if `envIter` starting from
`initOuterEnv cfg` hits `bMaxCur = 0` at some finite horizon `T`, then
`CanKeep (pluralHostTriple cfg) (pluralInitState cfg)` is false. -/
theorem outerBarrierRefutesAllPluralControls (cfg : PluralCfg) (T : Nat)
    (hZero : (envIter cfg T (initOuterEnv cfg)).bMaxCur = 0) :
    ¬ CanKeep (pluralHostTriple cfg) (pluralInitState cfg) := by
  intro hKeep
  have hStepFrom : ∀ (n : Nat) (st : PluralSt),
      CanKeep (pluralHostTriple cfg) st →
      ∃ (as : List PluralAct) (st' : PluralSt),
        as.length = n ∧ Trace (pluralProcess cfg) st as st' ∧ 0 < st'.b := by
    intro n
    induction n with
    | zero =>
      intro st hs
      have ⟨_, hCh⟩ := (gfpFixed (chooseOpMono (pluralHostTriple cfg)) st).mp hs
      exact ⟨[], st, rfl, .nil st, (hCh st rfl).1⟩
    | succ k ih =>
      intro st hs
      have ⟨a, hCh⟩ := (gfpFixed (chooseOpMono (pluralHostTriple cfg)) st).mp hs
      have ⟨_, hEn, hPost⟩ := hCh st rfl
      rcases hEn with ⟨st₁, hSt₁⟩
      obtain ⟨as, st', hLen, hTr, hPos⟩ := ih st₁ (hPost st₁ hSt₁)
      exact ⟨a :: as, st', congrArg Nat.succ hLen, .cons hSt₁ hTr, hPos⟩
  obtain ⟨as, st', hLen, hTr, hEndPos⟩ := hStepFrom T (pluralInitState cfg) hKeep
  have hInitB : EnvBounds (pluralInitState cfg) (initOuterEnv cfg) :=
    ⟨Nat.le_of_eq (Nat.two_mul cfg.initStanding).symm,
     Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, Nat.le_refl _⟩
  have hEndB := pluralOuterEnvelopeSound cfg as (pluralInitState cfg) st' (initOuterEnv cfg) hInitB hTr hEndPos
  have hLeZero : st'.b ≤ 0 := hZero ▸ (hLen ▸ hEndB).2.2.2.2
  exact Nat.lt_irrefl 0 (Nat.lt_of_lt_of_le hEndPos hLeZero)

/-- Base configuration below the outer barrier (no field-necessity theorem is proved). -/
def cfgPluralBase : PluralCfg where
  bMax := 10
  regen := 3
  extractRate := 1
  mismatchRate := 2
  inflowCap := 12
  drift := 1
  decayNum := 1
  decayDen := 2
  xDecayNum := 1
  xDecayDen := 2
  alpha := 1
  initStanding := 10
  initSigma := 1

/-- High-friction configuration differing from `cfgPluralBase` ONLY in `initSigma`. -/
def cfgPluralBarrier : PluralCfg :=
  { cfgPluralBase with initSigma := 40 }

/-- **Concrete outer barrier witness:** at `cfgPluralBarrier` (`initSigma = 40`), the relaxed
envelope reaches `bMaxCur = 0` at step 4, refuting `CanKeep` for all admissible joint controls
(no minimality or exact critical friction threshold is claimed). -/
theorem outerBarrierCollapseWitness :
    (envIter cfgPluralBarrier 4 (initOuterEnv cfgPluralBarrier)).bMaxCur = 0 ∧
    ¬ CanKeep (pluralHostTriple cfgPluralBarrier) (pluralInitState cfgPluralBarrier) := by
  have hZero : (envIter cfgPluralBarrier 4 (initOuterEnv cfgPluralBarrier)).bMaxCur = 0 := by decide
  exact ⟨hZero, outerBarrierRefutesAllPluralControls cfgPluralBarrier 4 hZero⟩

private def pluralSteadyInv (st : PluralSt) : Prop :=
  7 ≤ st.x₁ ∧ 7 ≤ st.x₂ ∧ st.sigma₁ ≤ 2 ∧ st.sigma₂ ≤ 2 ∧ st.m₁ = 0 ∧ st.m₂ = 0 ∧ 7 ≤ st.b

private theorem natDiv2Ge3 {x : Nat} (hx : 7 ≤ x) : 3 ≤ x / 2 :=
  leDivOfMulLeNat (by decide : 0 < 2) (Nat.le_trans (by decide : 6 ≤ 7) hx)

private theorem natDiv2Le1 {s : Nat} (hs : s ≤ 2) : s / 2 ≤ 1 :=
  divLeOfLeMulNat (by decide : 0 < 2) (Nat.le_trans hs (by decide : 2 ≤ 2 * 1))

private theorem natDivLe3Ge1 {s : Nat} (hs : s ≤ 2) : 1 ≤ 3 / (s + 1) :=
  leDivOfMulLeNat (Nat.succ_pos s) (by rw [Nat.one_mul]; exact Nat.add_le_add_right hs 1)

private theorem pluralBaseCanKeepAtSteady {st : PluralSt} (hI : pluralSteadyInv st) :
    CanKeep (pluralHostTriple cfgPluralBase) st := by
  refine (canKeepIff (pluralHostTriple cfgPluralBase) st).mpr ⟨pluralSteadyInv, hI, ?_⟩
  intro r hr
  have hSame : ∀ x : PluralSt, id r = id x → x = r := fun _ h => h.symm
  refine ⟨⟨1, 3, 1, 3⟩, fun x hx => ?_⟩
  rw [hSame x hx]
  rcases hr with ⟨hx₁, hx₂, hs₁, hs₂, hm₁, hm₂, hb⟩
  have hAdm : pluralAdmit r ⟨1, 3, 1, 3⟩ :=
    ⟨Nat.le_trans (by decide : 1 * 1 + 3 ≤ 7) hx₁,
     Nat.le_trans (by decide : 1 * 1 + 3 ≤ 7) hx₂⟩
  have hBPos : 0 < r.b := Nat.lt_of_lt_of_le (by decide : 0 < 7) hb
  have hBNe : r.b ≠ 0 := Nat.ne_of_gt hBPos
  have hGuard : (pluralHostTriple cfgPluralBase).guard r := hBPos
  refine ⟨hGuard, ⟨pluralNext cfgPluralBase r ⟨1, 3, 1, 3⟩, hAdm, rfl⟩, ?_⟩
  intro t ht
  rcases ht with ⟨_, rfl⟩
  have hIn : pluralInflow cfgPluralBase r.b 1 (1 + 1) = 4 := by
    dsimp only [pluralInflow, cfgPluralBase]; rw [if_neg hBNe]
  have hRev₁ := natDivLe3Ge1 hs₁
  have hRev₂ := natDivLe3Ge1 hs₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [pluralNext]; rw [hIn]
    dsimp only [cfgPluralBase]; rw [Nat.mul_one]
    exact Nat.le_trans (by decide : 7 ≤ 3 + 4) (Nat.add_le_add_right (natDiv2Ge3 hx₁) 4)
  · dsimp only [pluralNext]; rw [hIn]
    dsimp only [cfgPluralBase]; rw [Nat.mul_one]
    exact Nat.le_trans (by decide : 7 ≤ 3 + 4) (Nat.add_le_add_right (natDiv2Ge3 hx₂) 4)
  · dsimp only [pluralNext, cfgPluralBase]
    rw [Nat.mul_one, Nat.one_mul]
    exact Nat.add_le_add_right (natDiv2Le1 hs₁) 1
  · dsimp only [pluralNext, cfgPluralBase]
    rw [Nat.mul_one, Nat.one_mul]
    exact Nat.add_le_add_right (natDiv2Le1 hs₂) 1
  · dsimp only [pluralNext, cfgPluralBase]
    rw [hm₁, Nat.zero_add]; exact subEqZeroOfLe hRev₁
  · dsimp only [pluralNext, cfgPluralBase]
    rw [hm₂, Nat.zero_add]; exact subEqZeroOfLe hRev₂
  · dsimp only [pluralNext, cfgPluralBase]
    rw [if_neg hBNe, hm₁, hm₂]
    have hSub : (r.b + 3) - (1 * (1 * 1 + 1 * 1) + 2 * (0 + 0)) = r.b + 1 := by
      have hC : 1 * (1 * 1 + 1 * 1) + 2 * (0 + 0) = 2 := by decide
      rw [hC, show r.b + 3 = (r.b + 1) + 2 by rw [Nat.add_assoc]]
      exact addSubCancel (r.b + 1) 2
    rw [hSub]
    exact leNatMin (by decide : 7 ≤ 10) (Nat.le_trans hb (Nat.le_succ r.b))

/-- **Two-excursion recovery witness on `pluralProcess cfgPluralBase`:**
from `s₀ = (10, 10, 1, 1, 0, 0, 10)`, `CanKeep` holds (via constant maintenance `⟨1, 3, 1, 3⟩`).
A first excursion `aExc₁ = ⟨2, 2, 2, 2⟩` dips host reserve and spikes friction out of
`pluralSteadyInv` (`s₁.b = 5 < 10`, `s₁.sigma₁ = s₁.sigma₂ = 4 > 2`), then `⟨1, 5, 1, 5⟩`,
`⟨1, 4, 1, 4⟩` re-enter `pluralSteadyInv` (`CanKeep s₃`), and three `⟨1, 3, 1, 3⟩` steps restore
`s₆ = (8, 8, 2, 2, 0, 0, 10)` (`CanKeep s₆`, `b = bMax`, `m₁ = m₂ = 0`).
(Separate calculation outside this theorem: replaying the first recipe `⟨2, 2, 2, 2⟩`,
`⟨1, 5, 1, 5⟩`, `⟨1, 4, 1, 4⟩` from `s₆` drives `b` to `0`.) Instead, a second higher-revision
excursion `⟨2, 4, 2, 4⟩, ⟨1, 6, 1, 6⟩, ⟨1, 4, 1, 4⟩` from `s₆` dips `b` to `5`, spikes `sigma` to
`5`, and recovers to `b = 7` (`s₇.b < s₉.b`, strictly below `bMax = 10`) and `sigma ≤ 2`
(`s₉.sigma₁ ≤ 2 ∧ s₉.sigma₂ ≤ 2`) with `CanKeep s₉` on the exact same `pluralProcess`. -/
theorem pluralTwoExcursionRecoveryWitness :
    let s₀ := pluralInitState cfgPluralBase
    let aExc₁ := PluralAct.mk 2 2 2 2
    let aCool₁a := PluralAct.mk 1 5 1 5
    let aCool₁b := PluralAct.mk 1 4 1 4
    let aSteady := PluralAct.mk 1 3 1 3
    let aExc₂ := PluralAct.mk 2 4 2 4
    let aCool₂a := PluralAct.mk 1 6 1 6
    let aCool₂b := PluralAct.mk 1 4 1 4
    let s₁ := pluralNext cfgPluralBase s₀ aExc₁
    let s₂ := pluralNext cfgPluralBase s₁ aCool₁a
    let s₃ := pluralNext cfgPluralBase s₂ aCool₁b
    let s₄ := pluralNext cfgPluralBase s₃ aSteady
    let s₅ := pluralNext cfgPluralBase s₄ aSteady
    let s₆ := pluralNext cfgPluralBase s₅ aSteady
    let s₇ := pluralNext cfgPluralBase s₆ aExc₂
    let s₈ := pluralNext cfgPluralBase s₇ aCool₂a
    let s₉ := pluralNext cfgPluralBase s₈ aCool₂b
    CanKeep (pluralHostTriple cfgPluralBase) s₀ ∧
    Trace (pluralProcess cfgPluralBase) s₀ [aExc₁, aCool₁a, aCool₁b, aSteady, aSteady, aSteady] s₆ ∧
    s₁.b < cfgPluralBase.bMax ∧ 2 < s₁.sigma₁ ∧ 2 < s₁.sigma₂ ∧
    CanKeep (pluralHostTriple cfgPluralBase) s₃ ∧
    CanKeep (pluralHostTriple cfgPluralBase) s₆ ∧
    s₆.b = cfgPluralBase.bMax ∧ s₆.m₁ = 0 ∧ s₆.m₂ = 0 ∧
    Trace (pluralProcess cfgPluralBase) s₆ [aExc₂, aCool₂a, aCool₂b] s₉ ∧
    s₇.b < cfgPluralBase.bMax ∧ 2 < s₇.sigma₁ ∧ 2 < s₇.sigma₂ ∧
    s₇.b < s₉.b ∧ s₉.sigma₁ ≤ 2 ∧ s₉.sigma₂ ≤ 2 ∧
    CanKeep (pluralHostTriple cfgPluralBase) s₉ := by
  dsimp only
  have hI₀ : pluralSteadyInv (pluralInitState cfgPluralBase) := by
    dsimp only [pluralSteadyInv, pluralInitState, cfgPluralBase]; decide
  have hAdm₀ : pluralAdmit (pluralInitState cfgPluralBase) ⟨2, 2, 2, 2⟩ := by
    dsimp only [pluralAdmit, pluralInitState, cfgPluralBase]; decide
  let s₁ := pluralNext cfgPluralBase (pluralInitState cfgPluralBase) ⟨2, 2, 2, 2⟩
  have hAdm₁ : pluralAdmit s₁ ⟨1, 5, 1, 5⟩ := by
    dsimp only [pluralAdmit, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  let s₂ := pluralNext cfgPluralBase s₁ ⟨1, 5, 1, 5⟩
  have hAdm₂ : pluralAdmit s₂ ⟨1, 4, 1, 4⟩ := by
    dsimp only [pluralAdmit, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  let s₃ := pluralNext cfgPluralBase s₂ ⟨1, 4, 1, 4⟩
  have hAdm₃ : pluralAdmit s₃ ⟨1, 3, 1, 3⟩ := by
    dsimp only [pluralAdmit, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  let s₄ := pluralNext cfgPluralBase s₃ ⟨1, 3, 1, 3⟩
  have hAdm₄ : pluralAdmit s₄ ⟨1, 3, 1, 3⟩ := by
    dsimp only [pluralAdmit, s₄, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  let s₅ := pluralNext cfgPluralBase s₄ ⟨1, 3, 1, 3⟩
  have hAdm₅ : pluralAdmit s₅ ⟨1, 3, 1, 3⟩ := by
    dsimp only [pluralAdmit, s₅, s₄, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  let s₆ := pluralNext cfgPluralBase s₅ ⟨1, 3, 1, 3⟩
  have hAdm₆ : pluralAdmit s₆ ⟨2, 4, 2, 4⟩ := by
    dsimp only [pluralAdmit, s₆, s₅, s₄, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  let s₇ := pluralNext cfgPluralBase s₆ ⟨2, 4, 2, 4⟩
  have hAdm₇ : pluralAdmit s₇ ⟨1, 6, 1, 6⟩ := by
    dsimp only [pluralAdmit, s₇, s₆, s₅, s₄, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  let s₈ := pluralNext cfgPluralBase s₇ ⟨1, 6, 1, 6⟩
  have hAdm₈ : pluralAdmit s₈ ⟨1, 4, 1, 4⟩ := by
    dsimp only [pluralAdmit, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  let s₉ := pluralNext cfgPluralBase s₈ ⟨1, 4, 1, 4⟩
  have hI₃ : pluralSteadyInv s₃ := by
    dsimp only [pluralSteadyInv, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  have hI₆ : pluralSteadyInv s₆ := by
    dsimp only [pluralSteadyInv, s₆, s₅, s₄, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  have hI₉ : pluralSteadyInv s₉ := by
    dsimp only [pluralSteadyInv, s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  have hDip₁ : s₁.b < cfgPluralBase.bMax ∧ 2 < s₁.sigma₁ ∧ 2 < s₁.sigma₂ := by
    dsimp only [s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  have hEnd₁ : s₆.b = cfgPluralBase.bMax ∧ s₆.m₁ = 0 ∧ s₆.m₂ = 0 := by
    dsimp only [s₆, s₅, s₄, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  have hDip₂ : s₇.b < cfgPluralBase.bMax ∧ 2 < s₇.sigma₁ ∧ 2 < s₇.sigma₂ := by
    dsimp only [s₇, s₆, s₅, s₄, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  have hRec₂ : s₇.b < s₉.b ∧ s₉.sigma₁ ≤ 2 ∧ s₉.sigma₂ ≤ 2 := by
    dsimp only [s₉, s₈, s₇, s₆, s₅, s₄, s₃, s₂, s₁, pluralNext, pluralInflow, pluralInitState, cfgPluralBase]; decide
  exact ⟨pluralBaseCanKeepAtSteady hI₀,
    .cons ⟨hAdm₀, rfl⟩ (.cons ⟨hAdm₁, rfl⟩ (.cons ⟨hAdm₂, rfl⟩
      (.cons ⟨hAdm₃, rfl⟩ (.cons ⟨hAdm₄, rfl⟩ (.cons ⟨hAdm₅, rfl⟩ (.nil _)))))),
    hDip₁.1, hDip₁.2.1, hDip₁.2.2,
    pluralBaseCanKeepAtSteady hI₃,
    pluralBaseCanKeepAtSteady hI₆,
    hEnd₁.1, hEnd₁.2.1, hEnd₁.2.2,
    .cons ⟨hAdm₆, rfl⟩ (.cons ⟨hAdm₇, rfl⟩ (.cons ⟨hAdm₈, rfl⟩ (.nil _))),
    hDip₂.1, hDip₂.2.1, hDip₂.2.2,
    hRec₂.1, hRec₂.2.1, hRec₂.2.2,
    pluralBaseCanKeepAtSteady hI₉⟩

/-- **Single-field ablation (`initSigma: 1 → 40`):** on the exact same `pluralProcess` constructor,
low friction admits `CanKeep` (via constant maintenance `⟨1, 3, 1, 3⟩`) while high friction fails
for all admissible joint controls via the relaxed outer barrier. -/
theorem ablationSigmaViableVsBarrier :
    CanKeep (pluralHostTriple cfgPluralBase) (pluralInitState cfgPluralBase) ∧
    ¬ CanKeep (pluralHostTriple { cfgPluralBase with initSigma := 40 })
        (pluralInitState { cfgPluralBase with initSigma := 40 }) :=
  ⟨pluralTwoExcursionRecoveryWitness.1, outerBarrierCollapseWitness.2⟩

/-! ## 2. Part B: Pre-Signal Prefix Masking & Conditional Burn-Script Outcomes -/

/-- Pure `Nat` configuration for the 2-player delayed-signal elimination process
(zero `Bool` switches; `tSig = tau + 1`; elimination checks run immediately on every step). -/
structure ElimCfg where
  bMax : Nat
  regen : Nat
  burnDraw : Nat
  tau : Nat
  initX : Nat
  strikeGain : Nat
  coopGain : Nat
  wNum : Nat
  wDen : Nat

/-- Dynamic elimination state (`struck` & `rivalAlive` are runtime state, never config switches). -/
structure ElimSt where
  t : Nat
  b : Nat
  xDev : Nat
  xRiv : Nat
  rivalAlive : Bool
  struck : Bool
deriving DecidableEq

/-- Player actions: cooperative play, strike (deviator), or prescribed burn action (rival;
deviator `.burn` acts as `.coop`, and rival `.strike` acts as `.coop`). -/
inductive ElimAct
  | coop
  | strike
  | burn
deriving DecidableEq

def elimInitState (cfg : ElimCfg) : ElimSt :=
  ⟨0, cfg.bMax, cfg.initX, cfg.initX, true, false⟩

def elimTSig (cfg : ElimCfg) : Nat := cfg.tau + 1

/-- Observation reading: host reserve `b` plus delayed strike signal (`false` strictly while `t < tSig`). -/
def elimObs (cfg : ElimCfg) (s : ElimSt) : Nat × Bool :=
  (s.b, if s.t < elimTSig cfg then false else s.struck)

def elimNext (cfg : ElimCfg) (s : ElimSt) (devAct rivAct : ElimAct) : ElimSt :=
  let struck' := s.struck || (devAct == ElimAct.strike)
  let xDev' := s.xDev + match devAct with
    | .coop => cfg.coopGain
    | .strike => cfg.strikeGain
    | .burn => cfg.coopGain
  let xRiv' := if s.rivalAlive then s.xRiv + cfg.coopGain else s.xRiv
  let b' :=
    if s.b = 0 then 0
    else match s.rivalAlive with
      | true => match rivAct with
        | .coop => s.b
        | .strike => s.b
        | .burn => (s.b + cfg.regen) - cfg.burnDraw
      | false => s.b
  let alive' := s.rivalAlive && !(decide (xRiv' * cfg.wDen < xDev' * cfg.wNum))
  ⟨s.t + 1, b', xDev', xRiv', alive', struck'⟩

/-- Single-constructor elimination process parametrized by the action pair `(devAct, rivAct)`. -/
def elimProcess (cfg : ElimCfg) : Process ElimSt (ElimAct × ElimAct) where
  step s a t := t = elimNext cfg s a.1 a.2

def elimCoopIter (cfg : ElimCfg) : Nat → ElimSt → ElimSt
  | 0, s => s
  | n + 1, s => elimCoopIter cfg n (elimNext cfg s .coop .coop)

def elimStrikeCoopIter (cfg : ElimCfg) : Nat → ElimSt → ElimSt
  | 0, s => s
  | n + 1, s => elimStrikeCoopIter cfg n (elimNext cfg s .strike .coop)

def elimBurnIter (cfg : ElimCfg) : Nat → ElimSt → ElimSt
  | 0, s => s
  | n + 1, s => elimBurnIter cfg n (elimNext cfg s .strike .burn)

private theorem elimNextStepBCoop (cfg : ElimCfg) (s : ElimSt) (d : ElimAct) :
    (elimNext cfg s d .coop).b = s.b := by
  dsimp only [elimNext]
  cases hB : s.b with
  | zero => rfl
  | succ m =>
    cases s.rivalAlive <;> rfl

private theorem elimCoopIterFields (cfg : ElimCfg) :
    ∀ n s, (elimCoopIter cfg n s).b = s.b ∧ (elimCoopIter cfg n s).t = s.t + n
  | 0, s => ⟨rfl, (Nat.add_zero _).symm⟩
  | n + 1, s => by
    have ih := elimCoopIterFields cfg n (elimNext cfg s .coop .coop)
    refine ⟨ih.1.trans (elimNextStepBCoop cfg s .coop), ?_⟩
    exact ih.2.trans (by dsimp only [elimNext]; rw [Nat.add_assoc, Nat.add_comm 1 n])

private theorem elimStrikeCoopIterFields (cfg : ElimCfg) :
    ∀ n s, (elimStrikeCoopIter cfg n s).b = s.b ∧ (elimStrikeCoopIter cfg n s).t = s.t + n
  | 0, s => ⟨rfl, (Nat.add_zero _).symm⟩
  | n + 1, s => by
    have ih := elimStrikeCoopIterFields cfg n (elimNext cfg s .strike .coop)
    refine ⟨ih.1.trans (elimNextStepBCoop cfg s .strike), ?_⟩
    exact ih.2.trans (by dsimp only [elimNext]; rw [Nat.add_assoc, Nat.add_comm 1 n])

/-- **Pre-signal prefix indistinguishability:**
for any `cfg` and horizon `T < elimTSig cfg`, the prescribed iterates `rCoop k = elimCoopIter cfg k s₀`
and `rStrike k = elimStrikeCoopIter cfg k s₀` share identical observed prefixes under the fixed mask
`t < cfg.tau + 1`, so `splitPassesBad` and `splitRefutesExactCert` hold for `Safe := (· = rCoop)`.
This result neither assumes nor establishes elimination (it holds unchanged even at `wNum = 0`). -/
theorem strikePrefixHiddenBeforeSignal (cfg : ElimCfg) {T : Nat} (hT : T < elimTSig cfg) :
    let Tr := Nat → ElimSt
    let pref : Nat → Tr → List (Nat × Bool) := fun H r => streamPrefix H (fun k => elimObs cfg (r k))
    let rCoop : Tr := fun k => elimCoopIter cfg k (elimInitState cfg)
    let rStrike : Tr := fun k => elimStrikeCoopIter cfg k (elimInitState cfg)
    let D : Tr → Prop := fun r => r = rCoop ∨ r = rStrike
    let Safe : Tr → Prop := fun r => r = rCoop
    PrefixSplit pref D Safe T ∧
    (∀ alarm, SoundAlarm pref D Safe T alarm → ∃ r, D r ∧ ¬ Safe r ∧ alarm (pref T r) = false) ∧
    ¬ ExactPrefixCert pref D Safe T := by
  dsimp only
  let rCoop : Nat → ElimSt := fun k => elimCoopIter cfg k (elimInitState cfg)
  let rStrike : Nat → ElimSt := fun k => elimStrikeCoopIter cfg k (elimInitState cfg)
  have hPref : streamPrefix T (fun k => elimObs cfg (rCoop k)) =
      streamPrefix T (fun k => elimObs cfg (rStrike k)) := by
    refine streamPrefixEqOfAgree fun i hi => ?_
    have hiLt : i < elimTSig cfg := Nat.lt_of_le_of_lt hi hT
    have hCF := elimCoopIterFields cfg i (elimInitState cfg)
    have hSF := elimStrikeCoopIterFields cfg i (elimInitState cfg)
    have hTC : (rCoop i).t < elimTSig cfg := by
      have hEq : (rCoop i).t = i := by
        calc (rCoop i).t = (elimInitState cfg).t + i := hCF.2
          _ = i := Nat.zero_add i
      rw [hEq]; exact hiLt
    have hTS : (rStrike i).t < elimTSig cfg := by
      have hEq : (rStrike i).t = i := by
        calc (rStrike i).t = (elimInitState cfg).t + i := hSF.2
          _ = i := Nat.zero_add i
      rw [hEq]; exact hiLt
    dsimp only [elimObs]
    rw [if_pos hTC, if_pos hTS, hCF.1, hSF.1]
  have hNe : rStrike ≠ rCoop := by
    intro hEq
    have h1 := congrArg (fun f => (f 1).struck) hEq
    dsimp only [rStrike, rCoop, elimStrikeCoopIter, elimCoopIter, elimNext, elimInitState] at h1
    cases h1
  have hSplit : PrefixSplit (fun H r => streamPrefix H (fun k => elimObs cfg (r k)))
      (fun r => r = rCoop ∨ r = rStrike) (fun r => r = rCoop) T :=
    ⟨rCoop, rStrike, Or.inl rfl, Or.inr rfl, hPref, rfl, hNe⟩
  exact ⟨hSplit, fun alarm hS => splitPassesBad hSplit alarm hS, splitRefutesExactCert hSplit⟩

private theorem netBurnSubEq (b regen burn : Nat) (hReg : regen < burn) :
    (b + regen) - burn = b - (burn - regen) := by
  have hBurn : burn = regen + (burn - regen) := (addSubOfLe (Nat.le_of_lt hReg)).symm
  calc (b + regen) - burn
      = (b + regen) - (regen + (burn - regen)) := by conv => lhs; arg 2; rw [hBurn]
    _ = ((b + regen) - regen) - (burn - regen) := (subSub _ _ _).symm
    _ = b - (burn - regen) := by rw [addSubCancel]

private theorem elimBurnIterSurvState (cfg : ElimCfg) (hRegen : cfg.regen < cfg.burnDraw) :
    ∀ (m : Nat) (s : ElimSt),
      s.rivalAlive = true →
      m * (cfg.burnDraw - cfg.regen) < s.b →
      (∀ j, j < m →
        (s.xRiv + (j + 1) * cfg.coopGain) * cfg.wDen ≥
        (s.xDev + (j + 1) * cfg.strikeGain) * cfg.wNum) →
      (elimBurnIter cfg m s).rivalAlive = true ∧
      (elimBurnIter cfg m s).b = s.b - m * (cfg.burnDraw - cfg.regen) ∧
      (elimBurnIter cfg m s).xDev = s.xDev + m * cfg.strikeGain ∧
      (elimBurnIter cfg m s).xRiv = s.xRiv + m * cfg.coopGain
  | 0, s, hAlive, _, _ => by
    dsimp only [elimBurnIter]
    exact ⟨hAlive, by rw [Nat.zero_mul, Nat.sub_zero], by rw [Nat.zero_mul, Nat.add_zero],
      by rw [Nat.zero_mul, Nat.add_zero]⟩
  | m + 1, s, hAlive, hB, hSurv => by
    have hPos : 0 < s.b := Nat.lt_of_le_of_lt (Nat.zero_le _) hB
    have hNe : s.b ≠ 0 := Nat.ne_of_gt hPos
    have hStepSurv : ¬ ((s.xRiv + cfg.coopGain) * cfg.wDen < (s.xDev + cfg.strikeGain) * cfg.wNum) := by
      have h0 := hSurv 0 (Nat.succ_pos m)
      rw [Nat.zero_add, Nat.one_mul, Nat.one_mul] at h0
      exact Nat.not_lt.mpr h0
    let s' := elimNext cfg s .strike .burn
    have hAlive' : s'.rivalAlive = true := by
      dsimp only [s', elimNext]
      rw [hAlive, if_pos rfl]
      have hDec : decide ((s.xRiv + cfg.coopGain) * cfg.wDen < (s.xDev + cfg.strikeGain) * cfg.wNum) = false :=
        decide_eq_false hStepSurv
      rw [hDec]; rfl
    have hBStep : s'.b = s.b - (cfg.burnDraw - cfg.regen) := by
      dsimp only [s', elimNext]
      rw [if_neg hNe, hAlive]
      exact netBurnSubEq s.b cfg.regen cfg.burnDraw hRegen
    have hXDev' : s'.xDev = s.xDev + cfg.strikeGain := rfl
    have hXRiv' : s'.xRiv = s.xRiv + cfg.coopGain := by
      dsimp only [s', elimNext]; rw [hAlive]; rfl
    have hB' : m * (cfg.burnDraw - cfg.regen) < s'.b := by
      rw [hBStep]
      have hSum : m * (cfg.burnDraw - cfg.regen) + (cfg.burnDraw - cfg.regen) < s.b := by
        rw [← Nat.succ_mul]; exact hB
      exact ltSubOfAddLtNat hSum
    have hSurv' : ∀ j, j < m →
        (s'.xRiv + (j + 1) * cfg.coopGain) * cfg.wDen ≥
        (s'.xDev + (j + 1) * cfg.strikeGain) * cfg.wNum := by
      intro j hj
      have hNext := hSurv (j + 1) (Nat.succ_lt_succ hj)
      have hR : s'.xRiv + (j + 1) * cfg.coopGain = s.xRiv + (j + 1 + 1) * cfg.coopGain := by
        rw [hXRiv', Nat.add_assoc, show cfg.coopGain + (j + 1) * cfg.coopGain =
          (j + 1 + 1) * cfg.coopGain by rw [Nat.succ_mul (j + 1)]; exact Nat.add_comm _ _]
      have hD : s'.xDev + (j + 1) * cfg.strikeGain = s.xDev + (j + 1 + 1) * cfg.strikeGain := by
        rw [hXDev', Nat.add_assoc, show cfg.strikeGain + (j + 1) * cfg.strikeGain =
          (j + 1 + 1) * cfg.strikeGain by rw [Nat.succ_mul (j + 1)]; exact Nat.add_comm _ _]
      rw [hR, hD]; exact hNext
    have ih := elimBurnIterSurvState cfg hRegen m s' hAlive' hB' hSurv'
    dsimp only [elimBurnIter]
    refine ⟨ih.1, ?_, ?_, ?_⟩
    · rw [ih.2.1, hBStep, subSub, Nat.add_comm (cfg.burnDraw - cfg.regen), ← Nat.succ_mul]
    · rw [ih.2.2.1, hXDev', Nat.add_assoc, show cfg.strikeGain + m * cfg.strikeGain =
        (m + 1) * cfg.strikeGain by rw [Nat.succ_mul]; exact Nat.add_comm _ _]
    · rw [ih.2.2.2, hXRiv', Nat.add_assoc, show cfg.coopGain + m * cfg.coopGain =
        (m + 1) * cfg.coopGain by rw [Nat.succ_mul]; exact Nat.add_comm _ _]

/-- **Sufficient condition for elimination before host zero along the fixed burn script:**
from any live-rival state `s`, under the convenience premise `cfg.regen < cfg.burnDraw`, if the
standing inequalities keep the rival alive for `k` `(.strike, .burn)` steps, eliminate it at step
`k + 1`, and `(k + 1) * (burnDraw - regen) < s.b`, then step `k + 1` leaves `0 < b` and
`rivalAlive = false`. (Does not tie `s` to `tSig`, quantify over rival policies, or model
deterrence payoffs.) -/
theorem burnScriptElimBeforeHostZero (cfg : ElimCfg)
    (hRegen : cfg.regen < cfg.burnDraw)
    {k : Nat} {s : ElimSt}
    (hAlive : s.rivalAlive = true)
    (hB : (k + 1) * (cfg.burnDraw - cfg.regen) < s.b)
    (hSurv : ∀ j, j < k →
      (s.xRiv + (j + 1) * cfg.coopGain) * cfg.wDen ≥
      (s.xDev + (j + 1) * cfg.strikeGain) * cfg.wNum)
    (hElim : (s.xRiv + (k + 1) * cfg.coopGain) * cfg.wDen <
      (s.xDev + (k + 1) * cfg.strikeGain) * cfg.wNum) :
    0 < (elimBurnIter cfg (k + 1) s).b ∧ (elimBurnIter cfg (k + 1) s).rivalAlive = false := by
  have hBLe : k * (cfg.burnDraw - cfg.regen) < s.b :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ k)) hB
  have hMid := elimBurnIterSurvState cfg hRegen k s hAlive hBLe hSurv
  have hIterEq : ∀ (n : Nat) (u : ElimSt),
      elimBurnIter cfg (n + 1) u = elimNext cfg (elimBurnIter cfg n u) .strike .burn := by
    intro n
    induction n with
    | zero => intro u; rfl
    | succ m ih => intro u; exact ih (elimNext cfg u .strike .burn)
  rw [hIterEq k s]
  let sm := elimBurnIter cfg k s
  have hSmAlive : sm.rivalAlive = true := hMid.1
  have hSmB : sm.b = s.b - k * (cfg.burnDraw - cfg.regen) := hMid.2.1
  have hSmPos : 0 < sm.b := by rw [hSmB]; exact subPosOfLt hBLe
  have hSmNe : sm.b ≠ 0 := Nat.ne_of_gt hSmPos
  have hStepElim : (sm.xRiv + cfg.coopGain) * cfg.wDen < (sm.xDev + cfg.strikeGain) * cfg.wNum := by
    have hR : sm.xRiv + cfg.coopGain = s.xRiv + (k + 1) * cfg.coopGain := by
      rw [hMid.2.2.2, Nat.add_assoc, ← Nat.succ_mul]
    have hD : sm.xDev + cfg.strikeGain = s.xDev + (k + 1) * cfg.strikeGain := by
      rw [hMid.2.2.1, Nat.add_assoc, ← Nat.succ_mul]
    rw [hR, hD]; exact hElim
  refine ⟨?_, ?_⟩
  · dsimp only [elimNext]; rw [if_neg hSmNe, hSmAlive]
    rw [netBurnSubEq sm.b cfg.regen cfg.burnDraw hRegen, hSmB, subSub, ← Nat.succ_mul]
    exact subPosOfLt hB
  · dsimp only [elimNext]; rw [hSmAlive, if_pos rfl]
    have hDec : decide ((sm.xRiv + cfg.coopGain) * cfg.wDen < (sm.xDev + cfg.strikeGain) * cfg.wNum) = true :=
      decide_eq_true hStepElim
    rw [hDec]; rfl

private theorem elimBurnIterHostZeroAux (cfg : ElimCfg)
    (hRegen : cfg.regen < cfg.burnDraw) :
    ∀ {k : Nat} {s : ElimSt},
      s.rivalAlive = true →
      s.b ≤ k * (cfg.burnDraw - cfg.regen) →
      (∀ j, j < k →
        (s.xRiv + (j + 1) * cfg.coopGain) * cfg.wDen ≥
        (s.xDev + (j + 1) * cfg.strikeGain) * cfg.wNum) →
      (elimBurnIter cfg k s).b = 0 ∧ (elimBurnIter cfg k s).rivalAlive = true
  | 0, s, hAlive, hB, _ => by
    rw [Nat.zero_mul] at hB
    exact ⟨Nat.eq_zero_of_le_zero hB, hAlive⟩
  | k + 1, s, hAlive, hB, hSurv => by
    have hStepSurv : ¬ ((s.xRiv + cfg.coopGain) * cfg.wDen < (s.xDev + cfg.strikeGain) * cfg.wNum) := by
      have h0 := hSurv 0 (Nat.succ_pos k)
      rw [Nat.zero_add, Nat.one_mul, Nat.one_mul] at h0
      exact Nat.not_lt.mpr h0
    let s' := elimNext cfg s .strike .burn
    have hAlive' : s'.rivalAlive = true := by
      dsimp only [s', elimNext]; rw [hAlive, if_pos rfl]
      have hDec : decide ((s.xRiv + cfg.coopGain) * cfg.wDen < (s.xDev + cfg.strikeGain) * cfg.wNum) = false :=
        decide_eq_false hStepSurv
      rw [hDec]; rfl
    have hB' : s'.b ≤ k * (cfg.burnDraw - cfg.regen) := by
      cases Nat.eq_zero_or_pos s.b with
      | inl hZ =>
        have hSZ : s'.b = 0 := by dsimp only [s', elimNext]; rw [if_pos hZ]
        rw [hSZ]; exact Nat.zero_le _
      | inr hPos =>
        have hNe : s.b ≠ 0 := Nat.ne_of_gt hPos
        dsimp only [s', elimNext]; rw [if_neg hNe, hAlive]
        rw [netBurnSubEq s.b cfg.regen cfg.burnDraw hRegen]
        exact subLeSubOfLeAdd (by rw [← Nat.succ_mul]; exact hB)
    have hSurv' : ∀ j, j < k →
        (s'.xRiv + (j + 1) * cfg.coopGain) * cfg.wDen ≥
        (s'.xDev + (j + 1) * cfg.strikeGain) * cfg.wNum := by
      intro j hj
      have hNext := hSurv (j + 1) (Nat.succ_lt_succ hj)
      have hXDev' : s'.xDev = s.xDev + cfg.strikeGain := rfl
      have hXRiv' : s'.xRiv = s.xRiv + cfg.coopGain := by
        dsimp only [s', elimNext]; rw [hAlive]; rfl
      have hR : s'.xRiv + (j + 1) * cfg.coopGain = s.xRiv + (j + 1 + 1) * cfg.coopGain := by
        rw [hXRiv', Nat.add_assoc, show cfg.coopGain + (j + 1) * cfg.coopGain =
          (j + 1 + 1) * cfg.coopGain by rw [Nat.succ_mul (j + 1)]; exact Nat.add_comm _ _]
      have hD : s'.xDev + (j + 1) * cfg.strikeGain = s.xDev + (j + 1 + 1) * cfg.strikeGain := by
        rw [hXDev', Nat.add_assoc, show cfg.strikeGain + (j + 1) * cfg.strikeGain =
          (j + 1 + 1) * cfg.strikeGain by rw [Nat.succ_mul (j + 1)]; exact Nat.add_comm _ _]
      rw [hR, hD]; exact hNext
    exact elimBurnIterHostZeroAux cfg hRegen (k := k) (s := s') hAlive' hB' hSurv'

/-- **Sufficient condition for host zero while rival survives along the fixed burn script:**
from any live-rival state `s`, under the convenience premise `cfg.regen < cfg.burnDraw`, if
`s.b ≤ k * (cfg.burnDraw - cfg.regen)` and standing inequalities keep the rival alive for all `k`
steps, then step `k` ends with `b = 0` and `rivalAlive = true`. (Does not exclude simultaneous
events when `hSurv` fails at step `k`.) -/
theorem burnScriptHostZeroWhileRivalSurvives (cfg : ElimCfg)
    (hRegen : cfg.regen < cfg.burnDraw)
    {k : Nat} {s : ElimSt}
    (hAlive : s.rivalAlive = true)
    (hB : s.b ≤ k * (cfg.burnDraw - cfg.regen))
    (hSurv : ∀ j, j < k →
      (s.xRiv + (j + 1) * cfg.coopGain) * cfg.wDen ≥
      (s.xDev + (j + 1) * cfg.strikeGain) * cfg.wNum) :
    (elimBurnIter cfg k s).b = 0 ∧ (elimBurnIter cfg k s).rivalAlive = true :=
  elimBurnIterHostZeroAux cfg hRegen hAlive hB hSurv

/-- Base elimination config (`tSig = 3`, net depletion `4 - 1 = 3` per live-rival burn step from
`b = 10` since `regen = 1 < 4 = burnDraw`; note `coopGain = 0` in this ablation). -/
def cfgElimBase : ElimCfg where
  bMax := 10
  regen := 1
  burnDraw := 4
  tau := 2
  initX := 100
  strikeGain := 10
  coopGain := 0
  wNum := 65
  wDen := 100

/-- **Single-field four-outcome ablation (`wNum: 80 vs 65 vs 60 vs 55`):**
concrete evaluations under the same prescribed `(strike, coop)` then `(strike, burn)` script
(reproducible by a clock-only rival that never reads `elimObs`), including predecessor facts
verifying exact transition timings:
- **`wNum = 80`:** rival alive at `t = 2`, eliminated at `t = 3 = elimTSig` with `0 < b`.
- **`wNum = 65`:** rival alive at `t = 3` and `t = 5`, eliminated at `t = 6` with `0 < b`.
- **`wNum = 60`:** simultaneous boundary — rival alive at `t = 3, 6` with `0 < b` at `t = 6`,
  then at `t = 7` BOTH `b = 0` and `rivalAlive = false` occur on the same transition.
- **`wNum = 55`:** rival alive at `t = 3, 6, 7` while `b = 0` at `t = 7`. -/
theorem ablationFourElimOutcomes :
    let c₁ := { cfgElimBase with wNum := 80 }
    let c₂ := { cfgElimBase with wNum := 65 }
    let c₃ := { cfgElimBase with wNum := 60 }
    let c₄ := { cfgElimBase with wNum := 55 }
    let s₁Prev := elimStrikeCoopIter c₁ 2 (elimInitState c₁)
    let s₁ := elimStrikeCoopIter c₁ 3 (elimInitState c₁)
    let s₂Sig := elimStrikeCoopIter c₂ 3 (elimInitState c₂)
    let s₂Prev := elimBurnIter c₂ 2 s₂Sig
    let s₂End := elimBurnIter c₂ 3 s₂Sig
    let s₃Sig := elimStrikeCoopIter c₃ 3 (elimInitState c₃)
    let s₃Mid := elimBurnIter c₃ 3 s₃Sig
    let s₃End := elimBurnIter c₃ 4 s₃Sig
    let s₄Sig := elimStrikeCoopIter c₄ 3 (elimInitState c₄)
    let s₄Mid := elimBurnIter c₄ 3 s₄Sig
    let s₄End := elimBurnIter c₄ 4 s₄Sig
    (s₁Prev.rivalAlive = true ∧ s₁.t = elimTSig c₁ ∧ s₁.rivalAlive = false ∧ 0 < s₁.b) ∧
    (s₂Sig.t = elimTSig c₂ ∧ s₂Sig.rivalAlive = true ∧ s₂Prev.rivalAlive = true ∧
      s₂End.rivalAlive = false ∧ 0 < s₂End.b) ∧
    (s₃Sig.t = elimTSig c₃ ∧ s₃Sig.rivalAlive = true ∧
      s₃Mid.rivalAlive = true ∧ 0 < s₃Mid.b ∧ s₃End.b = 0 ∧ s₃End.rivalAlive = false) ∧
    (s₄Sig.t = elimTSig c₄ ∧ s₄Sig.rivalAlive = true ∧
      s₄Mid.rivalAlive = true ∧ s₄End.b = 0 ∧ s₄End.rivalAlive = true) := by
  decide

end Dao.Alignment.Theory.PluralViabilityAndEliminationBoundary
