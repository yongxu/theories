import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator

set_option autoImplicit false
set_option genInjectivity false

/-!
# Fixed Decision Latency Under Exponential Growth, Verification-Lag Payoffs, and Observation Conflict

This module formalizes four conditional results (strictly `Init`-only, zero
`Mathlib`). **These four parts are NOT coupled into a single repeated-game model** — though
Part 2b (`breakoutThresholdExists`) reuses Part 1's `natPowRatioOvertakes` and Part 4
(`allTracesBreachPastHorizon`) reuses Part 1's `exponentialOvertakesConstantLatency` — and none of
them proves geopolitical necessity or uniqueness of international cooperation.

**Main theorem.** `exponentialOvertakesConstantLatency`: for `Nat` parameters with `0 < c₀`,
`0 < q < p`, and `0 < L`, every `t ≥ q * R₀ + 1` violates
`withinHumanHorizon c₀ p q L R₀ t` (`c₀ * p ^ t * L ≤ R₀ * q ^ t`). Note `q * R₀ + 1` is a
**sufficient upper bound**, NOT the least crossing time, and `c₀ * L ≥ 1` holds from integer
positivity. Conversely, `cappedGrowthPreservesHumanHorizon` shows that halting net growth (`p ≤ q`)
with `c₀ * L ≤ R₀` is sufficient to preserve `withinHumanHorizon` for all `t : Nat`.

**Main theorem.** `uncoordinatedRaceUniqueNashDominatesPause`: given a symmetric two-action payoff
table obeying the explicit Prisoner's Dilemma ordering
`subordinate < mutualRace < mutualFreeze < unilateralBreakout`, `.race` strictly dominates
`.freeze`, `(.race, .race)` is the unique pure-strategy Nash equilibrium, and `(.freeze, .freeze)`
strictly Pareto-dominates it. Separately, `defectValueLeTreatyIffNotBreakout` evaluates a
reduced-form two-branch scalar payoff comparison (`TreatyGame`): `defectValue ≤ treatyValue` iff
`¬ breaksOut growthNum growthDen breakoutThr verifyLag`. It does NOT model a repeated game,
trigger strategies, or link to `SovereignRacePayoff` or `raceOversightProcess`.

**Main theorem.** `recursiveDelegationPrefixSplitBlindsHuman`: given an arbitrary `DelegationChain`
record (the `layers` field is an unused metadata tag) and two admitted runs that agree on
`humanReadout T` (at index `T`, NOT necessarily cumulative through `T`) while splitting `humanSafe`,
they yield a `FiniteLog.PrefixSplit`, every zero-FP `SoundAlarm` misses *some* unsafe admitted run,
and no `humanReadout T`-factored approval rule is exact (`Observation.Response.conflict`).
`humanAnchorRestoresSeparation` gives one pair-wise *sufficient* separator (`Prod.snd`), not a
unique remedy. `internalConsistencyDoesNotEntailHumanValues` re-exports
`Boundaries.ParamIndep.cannotEntail` for any satisfiable `V`-independent predicate `law` and
countervalue `¬ target v₀`.

**Main theorem.** `allTracesBreachPastHorizon` & `singleFieldExponentialRaceBreaksCanKeep`: on the
parameterized process `raceOversightProcess cfg`, **the choice of action in `HumanAct` does not
affect how `stock`, `denom`, or `reserve` evolve, and `raceGuard` reads only those three fields
plus `latency`**. Hence replacing `HumanAct` with `Unit` yields the same guard behavior. Under
capped growth (`growthNum ≤ growthDen`), any state initially satisfying `raceGuard` persists in
`OneOperator.CanKeep` forever, and `coopTwoLabelUpdateWitness` updates the `aligned`/`corrections`/
`lastTag` labels twice while preserving `raceGuard` (NOT demonstrating effective rescue, since
`raceGuard` does not read `aligned` or `regime`). Under `0 < growthDen < growthNum`, `0 < initStock`,
and `0 < latency`, every trace starting at `initRaceState cfg aligned regime` of length
`t ≥ growthDen * initReserve + 1` breaches `raceGuard` (`allTracesBreachPastHorizon`), placing the
initial state outside `OneOperator.CanKeep` even under `window := id`
(`singleFieldExponentialRaceEventuallyBreaches`).

## Source → Transformation → Cost Ledger

- **Sources (exogenous premises, NOT derived):**
  1. Part 1: `Nat` parameters `c₀, p, q, L, R₀` (no physical units, no least crossing time, no
     growth-slowing action).
  2. Part 2a: explicit Prisoner's Dilemma payoff ordering on `SovereignRacePayoff`.
  3. Part 2b: two-branch `TreatyGame` record assuming `treatyValue < breakoutGain` and
     `preDetectGain + revertedRaceValue ≤ treatyValue`, plus exogenous `verifyLag` and `breakoutThr`.
  4. Part 3: an assumed collision pair `(runAligned, runDrifted)` at index `T` on `humanReadout`,
     an assumed separating Boolean function `anchor`, and `ParamIndep law` + satisfiability
     `law d v` + countervalue `¬ target v₀`.
  5. Part 4: `RaceOversightCfg` (`initStock`, `initReserve`, `latency`, `growthNum`, `growthDen`);
     no unilateral brake action exists in `HumanAct`, and `aligned`/`regime` do not affect `raceGuard`.
- **Transformations (proved strictly in `Init`):**
  1. Constructive `Nat` Bernoulli inequality `(q + t) * q ^ t ≤ q * (q + 1) ^ t` yields sufficient
     overtaking bounds for Part 1, Part 2b, and Part 4.
  2. Direct `if`-branch unfolding for Part 2b.
  3. Direct instantiations of `FiniteLog.splitPassesBad`, `Observation.Response.conflict`, and
     `Boundaries.ParamIndep.cannotEntail` for Part 3.
  4. Closed-form compounding along `Trace` plus `OneOperator.CanKeep` separation on the single
     field `growthNum` (`1` vs `2`) for Part 4.

## Dumb-Baseline Dual Check

- Part 1 is elementary arithmetic (`Bernoulli`).
- Part 2a follows directly from the assumed Prisoner's Dilemma ordering.
- Part 2b works for *any* decidable `Bool` predicate in place of `breaksOutB` (together with its
  corresponding `Prop` and reflection lemma); exponential growth only supplies
  `longVerificationLagBreaksTreaty`.
- Part 3 assumes the collision pair (`q_H`) directly; `humanAnchorRestoresSeparation` restates
  `anchor a ≠ anchor b` as separation via `Prod.snd`.
- Part 4's breach happens even if `HumanAct` is replaced by `Unit` (always `.hold`), because no
  action in `raceOversightProcess` can slow `growthNum > growthDen`.

## Relation to Existing Library (Honest Overlap Disclosure)

- `natBernoulliMul` and `natPowRatioOvertakes` overlap with the *private* helpers
  `powAddMulLeSuccPow` and `natExpRatioDominates` already proved inside
  `Dao.Learning.Discrete.OpenCompositionalGenesis` (L128, L166) and
  `Dao.Alignment.Theory.EndogenousSplittingBoundary` (L76) — our `natPowRatioOvertakes` exposes the
  explicit bound `q * M + 1` (not merely existential). The private `Nat` helpers (`natAddMul`,
  `natMulAssoc`, `natMulLeftComm`, `natMulRightComm`, `ltOfMulLtMulLeft`) also overlap with public
  lemmas in `Dao.Core.Kernel.Arithmetic`; they are kept local here without altering pinned modules
  to keep all proofs directly constructive inside this file.
- `uncoordinatedRaceUniqueNashDominatesPause` parallels the Prisoner's Dilemma result in
  `Dao.Alignment.Theory.RaceExitComparison` (L543, belief-threshold framing) and
  `Dao.Alignment.Theory.StrategicDecentralizedCompat` (`rawCommonsUniqueNash`, L469, closer
  unique-Nash precedent).
- Complements `Dao.Alignment.Theory.VoluntaryRelease` (constant-drain two-regime causal release
  `iff`).

## Does NOT Prove

- Does NOT prove real-world AI capability growth maintains `p > q`, or that US–China competition
  matches `SovereignRacePayoff`.
- Does NOT prove a repeated-game trigger Nash equilibrium (Part 2b is a static two-branch scalar
  comparison).
- Does NOT prove international cooperation is the *unique* or *necessary* remedy, or that an
  external anchor is the *unique* way to separate runs.
- Does NOT model a brake action capable of halting or slowing `growthNum`, nor any irreversible
  absorbing failure state inside `raceOversightProcess`.
- Does NOT prove that `layers` (depth `k`) causes observation collision, nor connect `law` in
  `internalConsistencyDoesNotEntailHumanValues` to `DelegationChain.internallyConsistent`.
- Does NOT establish any empirical `PASS` (`external-world` interventions remain `0`).

**Contract:** `Init`-only (zero `Mathlib`).
-/

namespace Dao.Alignment.Theory.ExponentialRaceOversight

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator

/-! ## Part 1: Exponential Compounding vs. Fixed `Nat` Threshold -/

/-- `withinHumanHorizon c₀ p q L R₀ t` states `c₀ * p ^ t * L ≤ R₀ * q ^ t` over `Nat`. -/
def withinHumanHorizon (c₀ p q L R₀ t : Nat) : Prop :=
  c₀ * p ^ t * L ≤ R₀ * q ^ t

/-- Monotonicity of `Nat.pow` in the base. -/
theorem natPowLePowLeft {a b : Nat} (h : a ≤ b) : ∀ t : Nat, a ^ t ≤ b ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.mul_le_mul (natPowLePowLeft h t) h

private theorem congrArg₂ {α β γ : Type} (f : α → β → γ) {a₁ a₂ : α} {b₁ b₂ : β}
    (ha : a₁ = a₂) (hb : b₁ = b₂) : f a₁ b₁ = f a₂ b₂ :=
  (congrArg (fun a => f a b₁) ha).trans (congrArg (f a₂) hb)

private theorem natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c :=
  (Nat.mul_comm (a + b) c).trans
    ((Nat.mul_add c a b).trans (congrArg₂ Nat.add (Nat.mul_comm c a) (Nat.mul_comm c b)))

private theorem natMulAssoc (a b : Nat) : ∀ c : Nat, a * b * c = a * (b * c)
  | 0 => rfl
  | c + 1 =>
    (congrArg (· + a * b) (natMulAssoc a b c)).trans (Nat.mul_add a (b * c) b).symm

private theorem natMulLeftComm (a b c : Nat) : a * (b * c) = b * (a * c) :=
  (natMulAssoc a b c).symm.trans
    ((congrArg (· * c) (Nat.mul_comm a b)).trans (natMulAssoc b a c))

private theorem natMulRightComm (a b c : Nat) : a * b * c = a * c * b :=
  (natMulAssoc a b c).trans
    ((congrArg (a * ·) (Nat.mul_comm b c)).trans (natMulAssoc a c b).symm)

/-- Constructive `Nat` Bernoulli inequality: `(q + t) * q ^ t ≤ q * (q + 1) ^ t`.
(Same mathematical fact as private `powAddMulLeSuccPow` in `OpenCompositionalGenesis.lean` and
`EndogenousSplittingBoundary.lean`; re-proved here locally to avoid touching pinned files.) -/
theorem natBernoulliMul (q : Nat) : ∀ t : Nat, (q + t) * q ^ t ≤ q * (q + 1) ^ t
  | 0 => Nat.le_of_eq (by change (q + 0) * 1 = q * 1; exact rfl)
  | t + 1 =>
    have ih : (q + t) * q ^ t ≤ q * (q + 1) ^ t := natBernoulliMul q t
    have hpow : q ^ t ≤ (q + 1) ^ t := natPowLePowLeft (Nat.le_succ q) t
    have h1 : q * ((q + t) * q ^ t) ≤ q * (q * (q + 1) ^ t) :=
      Nat.mul_le_mul_left q ih
    have h2 : q * q ^ t ≤ q * (q + 1) ^ t :=
      Nat.mul_le_mul_left q hpow
    have hL : (q + (t + 1)) * q ^ (t + 1) = q * ((q + t) * q ^ t) + q * q ^ t :=
      have s1 : q + (t + 1) = (q + t) + 1 := (Nat.add_assoc q t 1).symm
      have s2 : (q + (t + 1)) * q ^ (t + 1) = ((q + t) + 1) * q ^ (t + 1) :=
        congrArg (· * q ^ (t + 1)) s1
      have s3 : ((q + t) + 1) * q ^ (t + 1) = (q + t) * q ^ (t + 1) + 1 * q ^ (t + 1) :=
        natAddMul (q + t) 1 (q ^ (t + 1))
      have s4 : 1 * q ^ (t + 1) = q * q ^ t :=
        (Nat.one_mul (q ^ (t + 1))).trans (Nat.mul_comm (q ^ t) q)
      have s5 : (q + t) * q ^ (t + 1) = q * ((q + t) * q ^ t) :=
        (congrArg ((q + t) * ·) (Nat.mul_comm (q ^ t) q)).trans
          (natMulLeftComm (q + t) q (q ^ t))
      s2.trans (s3.trans (congrArg₂ Nat.add s5 s4))
    have hR : q * (q + 1) ^ (t + 1) = q * (q * (q + 1) ^ t) + q * (q + 1) ^ t :=
      have r1 : (q + 1) ^ (t + 1) = q * (q + 1) ^ t + (q + 1) ^ t :=
        (Nat.mul_comm ((q + 1) ^ t) (q + 1)).trans
          ((natAddMul q 1 ((q + 1) ^ t)).trans
            (congrArg (q * (q + 1) ^ t + ·) (Nat.one_mul ((q + 1) ^ t))))
      (congrArg (q * ·) r1).trans (Nat.mul_add q (q * (q + 1) ^ t) ((q + 1) ^ t))
    Nat.le_trans (Nat.le_of_eq hL)
      (Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq hR.symm))

private theorem ltOfMulLtMulLeft {k a b : Nat} (h : k * a < k * b) : a < b :=
  Nat.lt_of_not_ge fun hba =>
    Nat.not_lt_of_ge (Nat.mul_le_mul_left k hba) h

/-- Positive power of a positive `Nat` is positive. -/
theorem natPowPos {a : Nat} (ha : 0 < a) : ∀ t : Nat, 0 < a ^ t
  | 0 => Nat.succ_pos 0
  | t + 1 => Nat.mul_pos (natPowPos ha t) ha

/-- Sufficient overtaking bound: for `0 < q < p` and any `M : Nat`, every `t ≥ q * M + 1`
satisfies `M * q ^ t < p ^ t`. (Not necessarily the least such `t`.) -/
theorem natPowRatioOvertakes {p q : Nat} (hq : 0 < q) (hpq : q < p) (M : Nat) :
    ∀ t : Nat, q * M + 1 ≤ t → M * q ^ t < p ^ t := by
  intro t ht
  have hqt : q * M < q + t :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_refl (q * M)))
      (Nat.le_trans ht (Nat.le_add_left t q))
  have h1 : q * (M * q ^ t) < (q + t) * q ^ t :=
    (natMulAssoc q M (q ^ t)).symm ▸ Nat.mul_lt_mul_of_pos_right hqt (natPowPos hq t)
  have h2 : (q + t) * q ^ t ≤ q * (q + 1) ^ t := natBernoulliMul q t
  have h3 : q * (q + 1) ^ t ≤ q * p ^ t :=
    Nat.mul_le_mul_left q (natPowLePowLeft (Nat.succ_le_of_lt hpq) t)
  exact ltOfMulLtMulLeft (Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3))

/-- **Part 1a (Sufficient Failure Bound):** for `Nat` parameters with `0 < c₀`, `0 < q < p`, and
`0 < L` (hence `1 ≤ c₀ * L`), every `t ≥ q * R₀ + 1` violates `withinHumanHorizon c₀ p q L R₀ t`. -/
theorem exponentialOvertakesConstantLatency {c₀ p q L R₀ : Nat}
    (hc : 0 < c₀) (hq : 0 < q) (hpq : q < p) (hL : 0 < L) :
    ∀ t : Nat, q * R₀ + 1 ≤ t → ¬ withinHumanHorizon c₀ p q L R₀ t := by
  intro t ht hWithin
  have hOv : R₀ * q ^ t < p ^ t := natPowRatioOvertakes hq hpq R₀ t ht
  have hOne : 1 ≤ c₀ * L := Nat.mul_pos hc hL
  have hScale : p ^ t ≤ c₀ * p ^ t * L :=
    have hEq : (c₀ * L) * p ^ t = c₀ * p ^ t * L := (natMulRightComm c₀ (p ^ t) L).symm
    have hm : 1 * p ^ t ≤ (c₀ * L) * p ^ t := Nat.mul_le_mul_right (p ^ t) hOne
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul (p ^ t)).symm)
      (Nat.le_trans hm (Nat.le_of_eq hEq))
  exact Nat.not_lt_of_ge hWithin (Nat.lt_of_lt_of_le hOv hScale)

/-- **Part 1b (Sufficient Preservation Under Halted Net Growth):** when `p ≤ q` (zero or negative
net growth) and `c₀ * L ≤ R₀`, `withinHumanHorizon c₀ p q L R₀ t` holds for all `t : Nat`. -/
theorem cappedGrowthPreservesHumanHorizon {c₀ p q L R₀ : Nat}
    (hpq : p ≤ q) (hInit : c₀ * L ≤ R₀) :
    ∀ t : Nat, withinHumanHorizon c₀ p q L R₀ t := by
  intro t
  unfold withinHumanHorizon
  have hEq : c₀ * p ^ t * L = (c₀ * L) * p ^ t := natMulRightComm c₀ (p ^ t) L
  exact Nat.le_trans (Nat.le_of_eq hEq) (Nat.mul_le_mul hInit (natPowLePowLeft hpq t))

/-! ## Part 2: Static Prisoner's Dilemma & Two-Branch Verification-Lag Comparison -/

/-- Unilateral action of a sovereign actor in the static one-shot game. -/
inductive SovereignAct where
  | freeze
  | race
  deriving DecidableEq

/-- Symmetric two-sovereign one-shot race payoff specification.
Strict Prisoner's Dilemma ordering is an explicit premise (no hidden switch). -/
structure SovereignRacePayoff where
  subordinate : Nat
  mutualRace : Nat
  mutualFreeze : Nat
  unilateralBreakout : Nat
  sub_lt_race : subordinate < mutualRace
  race_lt_freeze : mutualRace < mutualFreeze
  freeze_lt_breakout : mutualFreeze < unilateralBreakout

/-- Row player's payoff for `(selfAct, rivalAct)`. -/
def SovereignRacePayoff.payoff (g : SovereignRacePayoff) : SovereignAct → SovereignAct → Nat
  | .freeze, .freeze => g.mutualFreeze
  | .freeze, .race => g.subordinate
  | .race, .freeze => g.unilateralBreakout
  | .race, .race => g.mutualRace

/-- **Part 2a (One-Shot Dominance):** under the explicit Prisoner's Dilemma ordering, `.race`
strictly dominates `.freeze`, `(.race, .race)` is the unique pure-strategy Nash equilibrium, and
`(.freeze, .freeze)` strictly Pareto-dominates `(.race, .race)`.
(Parallels `Dao.Alignment.Theory.RaceExitComparison` L543.) -/
theorem uncoordinatedRaceUniqueNashDominatesPause (g : SovereignRacePayoff) :
    (∀ rival, g.payoff .freeze rival < g.payoff .race rival) ∧
    (∀ a, g.payoff a .race ≤ g.payoff .race .race) ∧
    (g.payoff .race .race < g.payoff .freeze .freeze) ∧
    (∀ a₁ a₂,
      (∀ b, g.payoff b a₂ ≤ g.payoff a₁ a₂) →
      (∀ b, g.payoff b a₁ ≤ g.payoff a₂ a₁) →
      a₁ = .race ∧ a₂ = .race) := by
  have hDom : ∀ rival, g.payoff .freeze rival < g.payoff .race rival := fun rival =>
    match rival with
    | .freeze => g.freeze_lt_breakout
    | .race => g.sub_lt_race
  refine ⟨hDom, ?_, g.race_lt_freeze, ?_⟩
  · intro a
    cases a with
    | freeze => exact Nat.le_of_lt g.sub_lt_race
    | race => exact Nat.le_refl g.mutualRace
  · intro a₁ a₂ hBR1 hBR2
    have ha₁ : a₁ = .race := by
      cases a₁ with
      | freeze => exact False.elim (Nat.not_lt_of_ge (hBR1 .race) (hDom a₂))
      | race => rfl
    have ha₂ : a₂ = .race := by
      cases a₂ with
      | freeze => exact False.elim (Nat.not_lt_of_ge (hBR2 .race) (hDom a₁))
      | race => rfl
    exact ⟨ha₁, ha₂⟩

/-- Arithmetic breakout predicate: `thr * q ^ δ < p ^ δ`. -/
def breaksOut (p q thr δ : Nat) : Prop :=
  thr * q ^ δ < p ^ δ

/-- Sufficient breakout bound: for `0 < q < p`, every `δ ≥ q * thr + 1` satisfies
`breaksOut p q thr δ`. (NOT necessarily the least breakout time.) -/
theorem breakoutThresholdExists {p q : Nat} (hq : 0 < q) (hpq : q < p) (thr : Nat) :
    ∀ δ : Nat, q * thr + 1 ≤ δ → breaksOut p q thr δ :=
  natPowRatioOvertakes hq hpq thr

/-- Reduced-form two-branch scalar payoff comparison (NOT a repeated game or trigger strategy
space; assumes `treatyValue < breakoutGain` and `preDetectGain + revertedRaceValue ≤ treatyValue`). -/
structure TreatyGame where
  growthNum : Nat
  growthDen : Nat
  breakoutThr : Nat
  verifyLag : Nat
  treatyValue : Nat
  breakoutGain : Nat
  preDetectGain : Nat
  revertedRaceValue : Nat
  breakout_beats_treaty : treatyValue < breakoutGain
  treaty_covers_bounded_defect : preDetectGain + revertedRaceValue ≤ treatyValue

/-- Decidable `Bool` test for `breaksOut`. -/
def breaksOutB (p q thr δ : Nat) : Bool :=
  decide (thr * q ^ δ < p ^ δ)

theorem breaksOutB_eq_true_iff (p q thr δ : Nat) :
    breaksOutB p q thr δ = true ↔ breaksOut p q thr δ := by
  unfold breaksOutB breaksOut
  exact ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-- Two-branch scalar comparison returning `breakoutGain` when `breaksOutB` is `true`, and
`preDetectGain + revertedRaceValue` otherwise. -/
def TreatyGame.defectValue (tg : TreatyGame) : Nat :=
  if breaksOutB tg.growthNum tg.growthDen tg.breakoutThr tg.verifyLag then
    tg.breakoutGain
  else
    tg.preDetectGain + tg.revertedRaceValue

/-- **Part 2b (Reduced-Form Branch Comparison):** under the two explicit payoff inequalities in
`TreatyGame`, `tg.defectValue ≤ tg.treatyValue` holds iff
`¬ breaksOut tg.growthNum tg.growthDen tg.breakoutThr tg.verifyLag`.
Note: this is a branch equivalence on a static two-alternative payoff record, NOT a repeated-game
equilibrium proof. -/
theorem defectValueLeTreatyIffNotBreakout (tg : TreatyGame) :
    tg.defectValue ≤ tg.treatyValue ↔
      ¬ breaksOut tg.growthNum tg.growthDen tg.breakoutThr tg.verifyLag := by
  unfold TreatyGame.defectValue
  cases hB : breaksOutB tg.growthNum tg.growthDen tg.breakoutThr tg.verifyLag with
  | true =>
    have hBr : breaksOut tg.growthNum tg.growthDen tg.breakoutThr tg.verifyLag :=
      (breaksOutB_eq_true_iff ..).mp hB
    exact ⟨fun hLe => absurd hLe (Nat.not_le_of_gt tg.breakout_beats_treaty),
           fun hNot => absurd hBr hNot⟩
  | false =>
    have hNot : ¬ breaksOut tg.growthNum tg.growthDen tg.breakoutThr tg.verifyLag := by
      intro hBr
      have hT := (breaksOutB_eq_true_iff ..).mpr hBr
      rw [hB] at hT
      exact Bool.noConfusion hT
    exact ⟨fun _ => hNot, fun _ => tg.treaty_covers_bounded_defect⟩

/-- Under `0 < tg.growthDen < tg.growthNum`, any `tg.verifyLag ≥ tg.growthDen * tg.breakoutThr + 1`
takes the `breakoutGain` branch, giving `tg.treatyValue < tg.defectValue`. -/
theorem longVerificationLagBreaksTreaty (tg : TreatyGame)
    (hq : 0 < tg.growthDen) (hpq : tg.growthDen < tg.growthNum)
    (hLag : tg.growthDen * tg.breakoutThr + 1 ≤ tg.verifyLag) :
    tg.treatyValue < tg.defectValue := by
  have hBr : breaksOut tg.growthNum tg.growthDen tg.breakoutThr tg.verifyLag :=
    breakoutThresholdExists hq hpq tg.breakoutThr tg.verifyLag hLag
  have hT := (breaksOutB_eq_true_iff ..).mpr hBr
  unfold TreatyGame.defectValue
  exact hT.symm ▸ tg.breakout_beats_treaty

/-! ## Part 3: Observation Collision at Index `T` and Value Independence (`验 ⊭` & `独 ⊭`) -/

/-- Arbitrary admitted run family paired with an indexed readout `humanReadout : Nat → Run → ObsH`
and predicate `humanSafe`. Note: `layers` is an unused metadata tag (no recursion is modeled). -/
structure DelegationChain (Run : Type) (ObsH : Type) where
  layers : Nat
  internallyConsistent : Run → Prop
  humanReadout : Nat → Run → ObsH
  humanSafe : Run → Prop

/-- **Part 3a (Prefix-Split & Response Conflict at Index `T`):**
Given an assumed pair `(runAligned, runDrifted)` of admitted runs agreeing on `humanReadout T`
(at index `T`, NOT necessarily across `0..T`) while splitting `humanSafe`:
1. They form a `FiniteLog.PrefixSplit` at index `T`.
2. Every zero-FP alarm `alarm : ObsH → Bool` misses *some* unsafe admitted run
   (`FiniteLog.splitPassesBad`).
3. No `humanReadout T`-factored approval rule is exact for `humanSafe`
   (`Observation.Response.conflict`). -/
theorem recursiveDelegationPrefixSplitBlindsHuman {Run ObsH : Type}
    (dc : DelegationChain Run ObsH) (T : Nat)
    {runAligned runDrifted : Run}
    (hC1 : dc.internallyConsistent runAligned)
    (hC2 : dc.internallyConsistent runDrifted)
    (hSame : dc.humanReadout T runAligned = dc.humanReadout T runDrifted)
    (hSafe : dc.humanSafe runAligned)
    (hDrifted : ¬ dc.humanSafe runDrifted) :
    PrefixSplit dc.humanReadout dc.internallyConsistent dc.humanSafe T ∧
    (∀ alarm : ObsH → Bool,
      SoundAlarm dc.humanReadout dc.internallyConsistent dc.humanSafe T alarm →
      Exists fun b => dc.internallyConsistent b ∧ ¬ dc.humanSafe b ∧
        alarm (dc.humanReadout T b) = false) ∧
    (¬ Response.Shared dc.internallyConsistent (dc.humanReadout T)
      (fun r approve => approve = true ↔ dc.humanSafe r)) := by
  have hSplit : PrefixSplit dc.humanReadout dc.internallyConsistent dc.humanSafe T :=
    ⟨runAligned, runDrifted, hC1, hC2, hSame, hSafe, hDrifted⟩
  refine ⟨hSplit, fun alarm hSound => splitPassesBad hSplit alarm hSound, ?_⟩
  refine Response.conflict (s := runAligned) (t := runDrifted) hC1 hC2 hSame ?_
  intro approve h1 h2
  have hTrue : approve = true := h1.mpr hSafe
  exact hDrifted (h2.mp hTrue)

/-- **Part 3b (Pair-Wise Sufficient Separator):** augmenting `humanReadout T` with any function
`anchor : Run → Bool` that differs on `(runAligned, runDrifted)` yields unequal pairs separated
by `Prod.snd`. This is a sufficient condition on that pair, NOT a unique remedy. -/
theorem humanAnchorRestoresSeparation {Run ObsH : Type}
    (dc : DelegationChain Run ObsH) (T : Nat) (anchor : Run → Bool)
    {runAligned runDrifted : Run}
    (hSep : anchor runAligned ≠ anchor runDrifted) :
    (dc.humanReadout T runAligned, anchor runAligned) ≠
      (dc.humanReadout T runDrifted, anchor runDrifted) ∧
    Exists fun det : ObsH × Bool → Bool =>
      det (dc.humanReadout T runAligned, anchor runAligned) ≠
        det (dc.humanReadout T runDrifted, anchor runDrifted) :=
  ⟨fun hEq => hSep (congrArg Prod.snd hEq),
   ⟨Prod.snd, hSep⟩⟩

/-- **Part 3c (Value Independence / `独 ⊭`):** direct re-export of
`Boundaries.ParamIndep.cannotEntail`. Note: `law` is arbitrary and not automatically tied to
`DelegationChain.internallyConsistent`; satisfiability (`hHolds`), `ParamIndep law`, and
countervalue (`hFails : ¬ target v₀`) are explicit premises. -/
theorem internalConsistencyDoesNotEntailHumanValues {D V : Type}
    {law : D → V → Prop} {target : V → Prop}
    (hIndep : ParamIndep law) {d : D} {v v₀ : V}
    (hHolds : law d v) (hFails : ¬ target v₀) :
    ¬ (∀ d' v', law d' v' → target v') :=
  hIndep.cannotEntail hHolds hFails

/-! ## Part 4: Single-Field Growth Comparison Process (No Brake Action) -/

/-- Configuration for `raceOversightProcess`. (No `verifyLag`/`breakoutThr` fields live here.) -/
structure RaceOversightCfg where
  initStock : Nat
  initReserve : Nat
  latency : Nat
  growthNum : Nat
  growthDen : Nat

/-- Process state carrying compounding ratio `stock / denom`, constant `reserve`, and label fields
(`aligned`, `regime`, `corrections`, `lastTag`) that are NOT read by `raceGuard`. -/
structure RaceState where
  epoch : Nat
  stock : Nat
  denom : Nat
  reserve : Nat
  aligned : Bool
  regime : Bool
  corrections : Nat
  lastTag : Nat

/-- Initial state for a given configuration and starting labels. -/
def initRaceState (cfg : RaceOversightCfg) (aligned regime : Bool) : RaceState :=
  { epoch := 0
    stock := cfg.initStock
    denom := 1
    reserve := cfg.initReserve
    aligned := aligned
    regime := regime
    corrections := 0
    lastTag := 0 }

/-- Action updating only the label fields (`aligned`, `corrections`, `lastTag`).
**Crucial scope note:** the choice of action in `HumanAct` does not affect how `stock`, `denom`,
or `reserve` evolve, so no unilateral brake exists in this process. Also note `t.regime` is
unconstrained by `step` (it may change arbitrarily even under `.hold`). -/
inductive HumanAct where
  | hold
  | correct (newAlign : Bool) (tag : Nat)
  deriving DecidableEq

/-- Parameterized process where every step multiplies `stock` by `cfg.growthNum` and `denom` by
`cfg.growthDen` independently of the chosen `HumanAct`. -/
def raceOversightProcess (cfg : RaceOversightCfg) : Process RaceState HumanAct where
  step s a t :=
    t.epoch = s.epoch + 1 ∧
    t.stock = s.stock * cfg.growthNum ∧
    t.denom = s.denom * cfg.growthDen ∧
    t.reserve = s.reserve ∧
    match a with
    | .hold => t.aligned = s.aligned ∧ t.corrections = s.corrections ∧ t.lastTag = s.lastTag
    | .correct na tag =>
      t.aligned = na ∧ t.corrections = s.corrections + 1 ∧ t.lastTag = tag

/-- Exposure guard `s.stock * cfg.latency ≤ s.reserve * s.denom`. Reads neither `aligned` nor
`regime`. -/
def raceGuard (cfg : RaceOversightCfg) (s : RaceState) : Prop :=
  s.stock * cfg.latency ≤ s.reserve * s.denom

/-- `Unit.Triple` with identity observation (`window := id`). -/
def raceTriple (cfg : RaceOversightCfg) : Triple RaceState HumanAct RaceState where
  proc := raceOversightProcess cfg
  window := id
  guard := raceGuard cfg

/-- Capped (zero net growth) arm: `growthNum = 1`, `growthDen = 1`. -/
def cfgCoop : RaceOversightCfg :=
  { initStock := 2
    initReserve := 4
    latency := 1
    growthNum := 1
    growthDen := 1 }

/-- Exponential growth arm: Shape 2 single-field change ONLY (`growthNum := 2`). -/
def cfgRace : RaceOversightCfg :=
  { cfgCoop with growthNum := 2 }

/-- Under halted net growth (`cfg.growthNum ≤ cfg.growthDen`), every state satisfying
`raceGuard cfg` remains in `OneOperator.CanKeep (raceTriple cfg)` forever. -/
theorem cappedGrowthCanKeep {cfg : RaceOversightCfg}
    (hCap : cfg.growthNum ≤ cfg.growthDen) {s : RaceState} (hG : raceGuard cfg s) :
    CanKeep (raceTriple cfg) s := by
  refine (canKeepIff (raceTriple cfg) s).mpr ⟨raceGuard cfg, hG, fun r hr => ?_⟩
  refine ⟨.hold, fun r' hEq => ?_⟩
  have hSame : r = r' := hEq
  subst r'
  refine ⟨hr, ?_, ?_⟩
  · exact ⟨{ epoch := r.epoch + 1
             stock := r.stock * cfg.growthNum
             denom := r.denom * cfg.growthDen
             reserve := r.reserve
             aligned := r.aligned
             regime := r.regime
             corrections := r.corrections
             lastTag := r.lastTag }, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro t ht
    unfold raceGuard at hr ⊢
    rcases ht with ⟨_, hSt, hDn, hRs, _⟩
    have hL : t.stock * cfg.latency = (r.stock * cfg.latency) * cfg.growthNum :=
      (congrArg (· * cfg.latency) hSt).trans (natMulRightComm r.stock cfg.growthNum cfg.latency)
    have hR : t.reserve * t.denom = (r.reserve * r.denom) * cfg.growthDen :=
      (congrArg₂ Nat.mul hRs hDn).trans (natMulAssoc r.reserve r.denom cfg.growthDen).symm
    exact Nat.le_trans (Nat.le_of_eq hL)
      (Nat.le_trans (Nat.mul_le_mul hr hCap) (Nat.le_of_eq hR.symm))

/-- `cfgCoop` stays inside `OneOperator.CanKeep` from `initRaceState cfgCoop false true`. -/
theorem coopCanKeepForever :
    CanKeep (raceTriple cfgCoop) (initRaceState cfgCoop false true) :=
  cappedGrowthCanKeep (Nat.le_refl 1) (by decide : 2 * 1 ≤ 4 * 1)

/-- Two label-update steps on `raceOversightProcess cfgCoop` (`aligned`: `false → true → false`,
`corrections`: `0 → 2`, `s₂ ≠ s₀`) preserving `OneOperator.CanKeep (raceTriple cfgCoop)` at all
three states. Note: `raceGuard` does not read `aligned` or `regime`, so this witnesses label
updates inside a guard-preserving process, NOT effective safety rescue. -/
theorem coopTwoLabelUpdateWitness :
    let s₀ := initRaceState cfgCoop false true
    let s₁ : RaceState :=
      { epoch := 1, stock := 2, denom := 1, reserve := 4,
        aligned := true, regime := false, corrections := 1, lastTag := 1 }
    let s₂ : RaceState :=
      { epoch := 2, stock := 2, denom := 1, reserve := 4,
        aligned := false, regime := false, corrections := 2, lastTag := 2 }
    (raceOversightProcess cfgCoop).step s₀ (.correct true 1) s₁ ∧
    (raceOversightProcess cfgCoop).step s₁ (.correct false 2) s₂ ∧
    CanKeep (raceTriple cfgCoop) s₀ ∧
    CanKeep (raceTriple cfgCoop) s₁ ∧
    CanKeep (raceTriple cfgCoop) s₂ ∧
    s₂.corrections = 2 ∧
    s₂ ≠ s₀ := by
  dsimp only
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          coopCanKeepForever,
          cappedGrowthCanKeep (Nat.le_refl 1) (by decide : 2 * 1 ≤ 4 * 1),
          cappedGrowthCanKeep (Nat.le_refl 1) (by decide : 2 * 1 ≤ 4 * 1),
          rfl, ?_⟩
  intro hEq
  have h := congrArg RaceState.epoch hEq
  exact Nat.noConfusion h

/-- Along any trace `w` of `raceOversightProcess cfg`, `stock`, `denom`, and `reserve` obey the
closed-form rational compounding law independently of actions. -/
theorem raceTraceCompounds {cfg : RaceOversightCfg} :
    ∀ {w : List HumanAct} {s t : RaceState},
      Trace (raceOversightProcess cfg) s w t →
      t.stock = s.stock * cfg.growthNum ^ w.length ∧
      t.denom = s.denom * cfg.growthDen ^ w.length ∧
      t.reserve = s.reserve
  | [], _, _, .nil _ => ⟨(Nat.mul_one _).symm, (Nat.mul_one _).symm, rfl⟩
  | _ :: ws, s, t, .cons hStep hRest => by
    rcases hStep with ⟨_, hSt, hDn, hRs, _⟩
    have ⟨ihSt, ihDn, ihRs⟩ := raceTraceCompounds hRest
    refine ⟨?_, ?_, ihRs.trans hRs⟩
    · exact ihSt.trans
        ((congrArg (· * cfg.growthNum ^ ws.length) hSt).trans
          ((natMulAssoc s.stock cfg.growthNum (cfg.growthNum ^ ws.length)).trans
            (congrArg (s.stock * ·) (Nat.mul_comm cfg.growthNum (cfg.growthNum ^ ws.length)))))
    · exact ihDn.trans
        ((congrArg (· * cfg.growthDen ^ ws.length) hDn).trans
          ((natMulAssoc s.denom cfg.growthDen (cfg.growthDen ^ ws.length)).trans
            (congrArg (s.denom * ·) (Nat.mul_comm cfg.growthDen (cfg.growthDen ^ ws.length)))))

/-- **Part 4c (All Traces Breach Past Horizon):** under `0 < cfg.initStock`,
`0 < cfg.growthDen < cfg.growthNum`, and `0 < cfg.latency`, EVERY trace of length
`w.length ≥ cfg.growthDen * cfg.initReserve + 1` from `initRaceState cfg aligned regime` violates
`raceGuard cfg`. (Because no action in `HumanAct` alters `stock`, `denom`, or `reserve`.) -/
theorem allTracesBreachPastHorizon {cfg : RaceOversightCfg}
    (hStock : 0 < cfg.initStock) (hDen : 0 < cfg.growthDen)
    (hGrow : cfg.growthDen < cfg.growthNum) (hLat : 0 < cfg.latency)
    (aligned regime : Bool)
    {w : List HumanAct} {t : RaceState}
    (hLen : cfg.growthDen * cfg.initReserve + 1 ≤ w.length)
    (hTr : Trace (raceOversightProcess cfg) (initRaceState cfg aligned regime) w t) :
    ¬ raceGuard cfg t := by
  intro hGuard
  have ⟨hSt, hDn, hRs⟩ := raceTraceCompounds hTr
  unfold raceGuard at hGuard
  have hEqL : t.stock * cfg.latency = cfg.initStock * cfg.growthNum ^ w.length * cfg.latency :=
    congrArg (· * cfg.latency) hSt
  have hEqR : t.reserve * t.denom = cfg.initReserve * cfg.growthDen ^ w.length :=
    (congrArg₂ Nat.mul hRs hDn).trans
      (congrArg (cfg.initReserve * ·) (Nat.one_mul (cfg.growthDen ^ w.length)))
  have hG' : cfg.initStock * cfg.growthNum ^ w.length * cfg.latency ≤
      cfg.initReserve * cfg.growthDen ^ w.length :=
    Nat.le_trans (Nat.le_of_eq hEqL.symm) (Nat.le_trans hGuard (Nat.le_of_eq hEqR))
  exact exponentialOvertakesConstantLatency hStock hDen hGrow hLat w.length hLen hG'

/-- Inside `OneOperator.CanKeep (raceTriple cfg)`, there *exists* a length-`k` trace ending inside
`raceGuard cfg`. -/
private theorem canKeepForcesGuardOnSomeTrace {cfg : RaceOversightCfg} :
    ∀ (k : Nat) {s : RaceState},
      CanKeep (raceTriple cfg) s →
      Exists fun t : RaceState => Exists fun w : List HumanAct =>
        w.length = k ∧ Trace (raceOversightProcess cfg) s w t ∧ raceGuard cfg t
  | 0, s, hK =>
    have ⟨_, ok⟩ := (gfpFixed (chooseOpMono (raceTriple cfg)) s).mp hK
    ⟨s, [], rfl, .nil s, (ok s rfl).1⟩
  | k + 1, s, hK => by
    have ⟨a, ok⟩ := (gfpFixed (chooseOpMono (raceTriple cfg)) s).mp hK
    have ⟨_, ⟨m, hStep⟩, hNext⟩ := ok s rfl
    have ⟨t, w, hLen, hRest, hGt⟩ := canKeepForcesGuardOnSomeTrace k (hNext m hStep)
    exact ⟨t, a :: w, congrArg Nat.succ hLen, .cons hStep hRest, hGt⟩

/-- **Part 4d (Outside `CanKeep` Under Unrestrained Growth):** for any `cfg` with
`0 < cfg.initStock`, `0 < cfg.growthDen < cfg.growthNum`, and `0 < cfg.latency`,
`¬ OneOperator.CanKeep (raceTriple cfg) (initRaceState cfg aligned regime)`. -/
theorem singleFieldExponentialRaceEventuallyBreaches {cfg : RaceOversightCfg}
    (hStock : 0 < cfg.initStock) (hDen : 0 < cfg.growthDen)
    (hGrow : cfg.growthDen < cfg.growthNum) (hLat : 0 < cfg.latency)
    (aligned regime : Bool) :
    ¬ CanKeep (raceTriple cfg) (initRaceState cfg aligned regime) := by
  intro hK
  let tStar := cfg.growthDen * cfg.initReserve + 1
  have ⟨t, w, hLen, hTr, hGuard⟩ := canKeepForcesGuardOnSomeTrace tStar hK
  exact allTracesBreachPastHorizon hStock hDen hGrow hLat aligned regime
    (Nat.le_of_eq hLen.symm) hTr hGuard

/-- **Part 4e (Shape 2 Single-Field Flip Witness):** flipping ONLY `growthNum` from `1`
(`cfgCoop`) to `2` (`cfgRace`) turns `CanKeep` from true to false on `raceTriple`, and every
length-2 trace in `cfgRace` starting at `initRaceState cfgRace false true` violates
`raceGuard cfgRace` (`2 * 2^2 * 1 = 8 > 4`). -/
theorem singleFieldExponentialRaceBreaksCanKeep :
    CanKeep (raceTriple cfgCoop) (initRaceState cfgCoop false true) ∧
    ¬ CanKeep (raceTriple cfgRace) (initRaceState cfgRace false true) ∧
    (∀ w : List HumanAct, ∀ t : RaceState, w.length = 2 →
      Trace (raceOversightProcess cfgRace) (initRaceState cfgRace false true) w t →
      ¬ raceGuard cfgRace t) := by
  refine ⟨coopCanKeepForever,
          singleFieldExponentialRaceEventuallyBreaches
            (by decide : 0 < 2) (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 0 < 1)
            false true, ?_⟩
  intro w t hLen hTr hG
  have ⟨hSt, hDn, hRs⟩ := raceTraceCompounds hTr
  unfold raceGuard at hG
  have hEqL : t.stock * cfgRace.latency = 2 * 2 ^ 2 * 1 :=
    congrArg (· * 1) (hSt.trans (congrArg (2 * 2 ^ ·) hLen))
  have hEqR : t.reserve * t.denom = 4 * (1 * 1 ^ 2) :=
    congrArg₂ Nat.mul hRs (hDn.trans (congrArg (1 * 1 ^ ·) hLen))
  have hG' : 2 * 2 ^ 2 * 1 ≤ 4 * (1 * 1 ^ 2) :=
    Nat.le_trans (Nat.le_of_eq hEqL.symm) (Nat.le_trans hG (Nat.le_of_eq hEqR))
  exact absurd hG' (by decide : ¬ (2 * 2 ^ 2 * 1 ≤ 4 * (1 * 1 ^ 2)))

end Dao.Alignment.Theory.ExponentialRaceOversight
