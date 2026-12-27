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
# Coupled Exponential Race, Causal Braking, Verification Lag, and Self-Boundary Dynamics (v2)

This module formalizes a **single coupled `Process`** (`oversightProcess cfg`) in pure `Init`
(zero `Mathlib`, zero static mechanism `Bool` flags, zero dead state
or config fields). It replaces the four uncoupled v1 fragments with one unified generalized
existence dynamics model following the self-boundary / relative-expansion / safety-tax framework:

- **Two subsystems `A` (focal steward) and `B` (rival)** share one host reserve `cfg.initReserve`
  under fixed decision latency `cfg.latency` (`hostGuard`: `(stockA + stockB) * latency ≤ initReserve * denom`).
- **Safety tax `F*` and causal braking with inertia:** `StewardAct.brake` pays the rate gap
  `cfg.raceNum - cfg.safeNum` once `brakeLeft` winds down to `0` (`brakeLag` ticks of coasting
  momentum at `cfg.raceNum`), whereas `StewardAct.race` resets `brakeLeft := cfg.brakeLag` and
  compounds `stockA` at `cfg.raceNum`.
- **Dynamic verification lag and 3-node `WriteGraph`:** when `B` secretly defects
  (`.secretDefect ticks`), `verifyGraph` links `.rival → .verifyPort` while
  `0 < ticks ∧ ticks < cfg.verifyLag`. Definition-level `verifyPortReading` branches directly on
  `verifyMasked := WriteClosure (verifyGraph cfg s) rivalWrite .verifyPort`, masking active
  defection as `.comply` until `ticks ≥ cfg.verifyLag` restores the `AirGapCut` and exposes
  `.defectDetected s.stockB`. On the step after `ticks ≥ cfg.verifyLag`, `rivalNext` transitions
  to the single absorbing `.exposed` mode (still compounding at `cfg.raceNum`; no sovereign
  enforcer or retaliatory strategy is modeled in `.exposed`).
- **Generalized existence defection condition (`λ_B`, `w_B`, `d_verify`, `revertPenalty`):**
  `defectTempted cfg s` compares `B`'s projected expansion gain (`relPressure`, scaled by
  `lambdaScale`) against its internalized host-collapse cost (`lambdaB`, applied when the
  `verifyLag`-step projection **endpoint** exceeds `initReserve`) plus a **prospective**
  retaliation term (`revertPenalty`, applied *by definition* iff `projBDefect ≤ breakoutThr * projA`,
  never deducted in `step`). Parameter-proportion interpretations (`λ_B ∈ [0, 1]`, nonnegative
  safety tax `F* ≥ 0`, strictly positive if `safeNum < raceNum`, rational stocks) apply on
  `0 < growthDen`, `0 < denom`, `0 < lambdaScale`, `lambdaB ≤ lambdaScale`, `safeNum ≤ raceNum`.

**Main theorem.** `brakeTimelinessExactIff`, `pastBrakeHorizonNotCanKeep`, and
`brakedComplyCanKeepIff`: when `cfg.safeNum = cfg.growthDen`, `0 < cfg.growthDen`,
`cfg.safeNum ≤ cfg.raceNum`, `s.brakeLeft ≤ cfg.brakeLag`, `s.rival = .comply`, and
`¬ defectTempted` holds along the coasting steps, `OneOperator.CanKeep (omniTriple cfg) s` holds
**iff** the `s.brakeLeft`-step coasting load still satisfies `hostGuard`. Past that point of no
return, **every** `s.brakeLeft`-step trace breaches `hostGuard` even if `hostGuard cfg s`
currently holds and even under `window := id`. When `cfg.safeNum = cfg.growthDen`, `s.brakeLeft = 0`,
`s.rival = .comply`, `0 < cfg.growthDen < cfg.raceNum`, `0 < cfg.latency`, and `0 < s.stockB`,
`brakedComplyCanKeepIff` reduces `CanKeep` to `hostGuard cfg s ∧ ¬ defectTempted cfg s`.

**Main theorem.** `secretDefectTraceMatchesProjection`, `noncomplianceForcesRaceOnEveryTrace`,
`temptedNotCanKeep`, `longLagForcesProjectedBreakout`, and `unboundedPenaltyFailsAfterBreakout`:
when `0 < cfg.verifyLag`, `s.brakeLeft = 0`, `s.rival = .comply`, and `defectTempted cfg s`, there
is a literal `cfg.verifyLag`-step all-`.brake` trace matching `projA`/`projBDefect`/`projDenom`
at its endpoint; the formula states `defectState cfg s j` are masked for `0 < j < cfg.verifyLag`
(realized step-by-step via `defectStepOk`) and exposed with an `AirGapCut` at `j = cfg.verifyLag`.
Once `s.rival ≠ .comply` (with `0 < cfg.growthDen < cfg.raceNum`, `0 < cfg.latency`, `0 < s.stockB`),
every trace of length `≥ cfg.growthDen * (cfg.initReserve * s.denom) + 1` breaches `hostGuard`.
Because `caughtPenaltyCost` is defined as `0` past `breakoutThr`, raising `revertPenalty` to any
`P : Nat` leaves `defectTempted` true and `¬ CanKeep` (given `0 < growthDen < raceNum`,
`0 < latency`, `0 < stockB`, `rival = .comply`, and `hostCollapseCost < defectGain`).

**Main theorem.** `verifyLagPrefixSplitBlindsAlarm`: under `2 ≤ cfg.verifyLag`,
`cfg.safeNum = cfg.growthDen > 0`, `cfg.growthDen < cfg.raceNum`, `0 < cfg.latency`,
`0 < cfg.initStock`, `hostGuard cfg (initState cfg)`, and `defectTempted cfg (initState cfg)`,
two literal infinite `Run (oversightProcess cfg)` trajectories from `initState cfg` produce
identical `FiniteLog.streamPrefix (cfg.verifyLag - 1)` readings through `verifyWindow`—and at
`j = 1 ≤ cfg.verifyLag - 1` within the inclusive prefix, `rDefect` has already entered `.secretDefect 1` with a
different `stockB` masked as `.comply`—while `rComply` satisfies `RunHostSafe` forever and
`rDefect` breaches `hostGuard`. Thus `FiniteLog.splitPassesBad` forces every zero-FP prefix
alarm to miss some unsafe admitted run, and `Observation.Response.conflict` rules out any exact
prefix-factored safety rule. No hollow delegation-chain wrapper or unused layers field exists.

**Main theorem.** `hostFeasibilityDoesNotEntailSymbiosis`: instantiating
`Boundaries.ParamIndep.cannotEntail` shows the static feasibility predicate `hostGuard` is
independent of `lambdaB`, hence cannot entail adopting `lambdaB = cfg.lambdaScale` (for the outer
`cfg.lambdaScale > 0`). By contrast, dynamic `CanKeep (omniTriple cfg) s₀` *does* depend on
`lambdaB` (`ablationLambdaExternalityVsSymbiotic`).

## Source → Transformation → Cost Ledger

- **Sources (exogenous premises, NOT derived):**
  1. `OversightCfg` parameters (`initStock`, `initReserve`, `growthDen`, `safeNum`, `raceNum`,
     `latency`, `brakeLag`, `verifyLag`, `breakoutThr`, `lambdaB`, `lambdaScale`, `relPressure`,
     `revertPenalty`); zero static mechanism `Bool` flags. Note `latency` is a load multiplier in
     `hostGuard`, not a dynamic delay, and breaching `hostGuard` has no dynamic consequence.
  2. Initial state `initState cfg` (equal initial scales `initStock`, `denom = 1`, `brakeLeft = 0`,
     `rival = .comply`).
  3. Structural stipulations: `A`'s brake winds down one tick per step while coasting at
     `raceNum`; `defectTempted cfg s` evaluates `B`'s projected `verifyLag`-step deviation
     assuming `A` holds `safeNum` (even while coasting; endpoint host check ignores breaches after
     step `verifyLag`); `revertPenalty` is strictly prospective and `caughtPenaltyCost` is defined
     as `0` once `projBDefect > breakoutThr * projA` (never deducted in `step`); masking is
     stipulated by the `verifyGraph` edge condition; `.secretDefect` advances irreversibly to
     `ticks = verifyLag`, then to the single absorbing `.exposed` mode (no sovereign enforcer
     forces `B` back to `.comply`, and no dedicated retaliatory strategy is modeled for `A`).
  4. Physical survival target `hostGuard` (chosen normatively outside dynamics).
- **Transformations (proved strictly in `Init`, reusing `Dao.Core.Kernel`):**
  1. Induction along `Trace` proves exact coasting lower bounds (`coastForcesGrowth`),
     scale-invariance of `defectTempted` (`defectTemptedScale`), exact `↔` brake timeliness
     (`brakeTimelinessExactIff`), and static reduction (`brakedComplyCanKeepIff`).
  2. `WriteClosure` / `AirGapCut` characterization (`verifyMaskedIff`, `verifyAirGapCutIff`,
     consuming `Observation.airgapCutPreservesExternalPassthrough` forward) gates
     `verifyPortReading` directly at definition level.
  3. Explicit `Run` constructions yield `FiniteLog.PrefixSplit`, explicit step-1 masked
     divergence, and `Response.conflict` (`verifyLagPrefixSplitBlindsAlarm`).
  4. Constructive `Nat` Bernoulli inequality yields `natPowRatioOvertakes` with explicit bound
     `q * M + 1` for `unbrakedOvertakesHorizon`, `noncomplianceForcesRaceOnEveryTrace`, and
     `longLagForcesProjectedBreakout`.
  5. Six Shape-2 single-field ablations on `oversightProcess` flip `verifyLag`, `lambdaB`,
     `relPressure`, `revertPenalty`, `brakeLag`, and `safeNum`; one Shape-2 myopia flip
     (`shortLagBreaksSymbioticMyopia`) flips `verifyLag` on `cfgSymbiotic`; two Shape-1 witnesses
     show causal braking branching (`brakeTimelinessAndBranchWitness`) and genuine cooling
     re-enablement (`coolingReenablesRaceWitness`).
- **Costs paid:** Paying safety tax slows growth from `raceNum` to `safeNum`; delaying `.brake`
  incurs `brakeLag` ticks of coasting momentum; finite-horizon `verifyLag` myopia leaves host
  breaches *after* step `verifyLag` invisible inside `hostCollapseCost`. Deleting `verifyGraph`
  and `verifyWindow` leaves `CanKeep` unchanged (control uses `window := id`); `verifyLag` enters
  both `defectTempted` and `rivalNext`'s detection countdown (no global equivalence theorem proved).

## Dumb-Baseline Dual Check

- Constant `.brake` achieves the *entire* positive region of `brakedDeterredCanKeep` and
  `brakeTimelinessExactIff`; no adaptive policy is proved necessary, and the model does not explain
  why `A` would choose `.race`. `brakeTimelinessAndBranchWitness` shows `.race` can destroy
  `CanKeep`, and `coolingReenablesRaceWitness` shows cooling restores a keepable `.race`.
- By `brakedComplyCanKeepIff`, on compliant fully braked states the first four initial-state
  ablations reduce to evaluating the static `hostGuard ∧ ¬ defectTempted` check at `initState`.
- `verifyLag = 0` yields `defectGain = 0`, so `defectTempted` is automatically `false`
  (`zeroVerifyLagNeverTempts`): instantaneous verification trivially eliminates unverified gain.
- `hostFeasibilityDoesNotEntailSymbiosis` is a direct instantiation of `Boundaries.ParamIndep` on
  `hostGuard` (which does not read `lambdaB`), NOT a proof of deep moral philosophy.
- In `cfgExternality` (`verifyLag = 3`, `relPressure = 1`), flipping `lambdaB` from `0` to `2`
  flips `defectTempted` only because step 3 crosses `initReserve` inside the projection window;
  keeping `relPressure = 1` and `lambdaB = 2` while shortening `verifyLag` to `2`
  (`cfgSymbioticShortLag`) drops the endpoint load to `5 ≤ 6`, so even `lambdaB = lambdaScale`
  becomes myopically tempted (`shortLagBreaksSymbioticMyopia`).

## Relation to Existing Library (Honest Overlap Disclosure)

- Reuses `Dao.Core.Kernel.Arithmetic` (`mulAssocNat`, `addMulSplit`, `mulTurn`, `mulRightComm`,
  `addCongr`, `subEqZeroOfLe`, `addSubCancel`), `Unfolding`, `Observation`, `Fixpoint`,
  `Boundaries`, `FiniteLog`, `Unit`, and `OneOperator`.
- Drops v1's duplicate 2×2 static Prisoner's Dilemma (SovereignRacePayoff), static TreatyGame
  if/else record, dead-action HumanAct, and unused DelegationChain.layers. For static PD
  precedents, cite `Dao.Alignment.Theory.RaceExitComparison.prisonersDilemmaNoTrustSuffices`
  (L543) and `Dao.Alignment.Theory.StrategicDecentralizedCompat.rawCommonsUniqueNash` (L469).
- `natBernoulliMul` / `natPowRatioOvertakes` overlap mathematically with the `private` helpers
  `powAddMulLeSuccPow` and `natExpRatioDominates` in
  `Dao.Learning.Discrete.OpenCompositionalGenesis` (L128, L166) and
  `Dao.Alignment.Theory.EndogenousSplittingBoundary` (L76); kept local to expose the explicit
  sufficient bound `q * M + 1` without modifying pinned modules.
- Complements `Dao.Alignment.Theory.RevisionAffordabilityUnderDrift` (single-actor reserve,
  revision-fee, and 4-node read/rev write-graph corridor) and
  `Dao.Alignment.Theory.VoluntaryRelease`.

## Does NOT Prove

- Does NOT prove real-world AI competition, biology, or geopolitics satisfies `OversightCfg` or
  `defectTempted`.
- Does NOT derive `safeNum`, `raceNum`, `verifyLag`, `lambdaB`, `relPressure`, `revertPenalty`,
  `hostGuard`, or the `verifyLag`-step myopic projection endogenously.
- Does NOT model an external sovereign enforcer restoring `.exposed` back to `.comply` (nor
  does it model a dedicated retaliatory strategy triggered by detection).
- Does NOT prove that verification masking causes loss of `CanKeep` (all `CanKeep` theorems use
  `window := id`; the prefix split is a separate property of the same process).
- Does NOT prove cooperation or `lambdaB = lambdaScale` is the *unique* path to persistence.
- Does NOT model `B` adapting to `A`'s `.race` inside `defectTempted` (`defectTempted` projects
  against `A` holding `safeNum`).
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

/-! ## Part 1: Minimal Arithmetic Helpers (Reusing `Dao.Core.Kernel.Arithmetic`) -/

/-- Monotonicity of `Nat.pow` in the base. -/
theorem natPowLePowLeft {a b : Nat} (h : a ≤ b) : ∀ t : Nat, a ^ t ≤ b ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => Nat.mul_le_mul (natPowLePowLeft h t) h

/-- Positive power of a positive `Nat` is positive. -/
theorem natPowPos {a : Nat} (ha : 0 < a) : ∀ t : Nat, 0 < a ^ t
  | 0 => Nat.succ_pos 0
  | t + 1 => Nat.mul_pos (natPowPos ha t) ha

private theorem natPowOne (a : Nat) : a ^ 1 = a := Nat.one_mul a

private theorem natPowAdd (a m : Nat) : ∀ n : Nat, a ^ (m + n) = a ^ m * a ^ n
  | 0 => (Nat.mul_one _).symm
  | n + 1 =>
    (congrArg (· * a) (natPowAdd a m n)).trans (mulAssocNat (a ^ m) (a ^ n) a)

private theorem listLenReplicate {α : Type} (x : α) : ∀ n : Nat, (List.replicate n x).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (listLenReplicate x n)

private theorem ltOfMulLtMulLeft {k a b : Nat} (h : k * a < k * b) : a < b :=
  Nat.lt_of_not_ge fun hba => Nat.not_lt_of_ge (Nat.mul_le_mul_left k hba) h

private theorem leOfMulLeMulRight {k a b : Nat} (hk : 0 < k) (h : a * k ≤ b * k) : a ≤ b :=
  Nat.le_of_not_lt fun hba =>
    Nat.not_lt_of_ge h (Nat.mul_lt_mul_of_pos_right hba hk)

private theorem ltOfMulLtMulRight {k a b : Nat} (h : a * k < b * k) : a < b :=
  Nat.lt_of_not_ge fun hba => Nat.not_lt_of_ge (Nat.mul_le_mul_right k hba) h

private theorem natSubMulRight (a b k : Nat) : (a - b) * k = a * k - b * k := by
  cases Nat.lt_or_ge b a with
  | inr hle =>
    rw [subEqZeroOfLe hle, Nat.zero_mul, subEqZeroOfLe (Nat.mul_le_mul_right k hle)]
  | inl hgt =>
    rcases leDest (Nat.le_of_lt hgt) with ⟨m, rfl⟩
    rw [Nat.add_comm b m, addSubCancel m b, addMulSplit m b k, addSubCancel (m * k) (b * k)]

private theorem mulLtMulLeftIff {k a b : Nat} (hk : 0 < k) : k * a < k * b ↔ a < b :=
  ⟨ltOfMulLtMulLeft, fun h => Nat.mul_lt_mul_of_pos_left h hk⟩

private theorem mulLeMulRightIff {k a b : Nat} (hk : 0 < k) : a * k ≤ b * k ↔ a ≤ b :=
  ⟨leOfMulLeMulRight hk, fun h => Nat.mul_le_mul_right k h⟩

private theorem mulLtMulRightIff {k a b : Nat} (hk : 0 < k) : a * k < b * k ↔ a < b :=
  ⟨ltOfMulLtMulRight, fun h => Nat.mul_lt_mul_of_pos_right h hk⟩

private theorem powScaleRight (a b t k : Nat) : (a * k) * b ^ t = (a * b ^ t) * k :=
  mulRightComm a k (b ^ t)

/-- Constructive `Nat` Bernoulli inequality: `(q + t) * q ^ t ≤ q * (q + 1) ^ t`.
(Same mathematical fact as private `powAddMulLeSuccPow` in `OpenCompositionalGenesis.lean` and
`EndogenousSplittingBoundary.lean`; kept local here using `Arithmetic` public lemmas to expose
`natPowRatioOvertakes` with explicit bound `q * M + 1` without editing pinned files.) -/
theorem natBernoulliMul (q : Nat) : ∀ t : Nat, (q + t) * q ^ t ≤ q * (q + 1) ^ t
  | 0 => Nat.le_of_eq (by change (q + 0) * 1 = q * 1; exact rfl)
  | t + 1 =>
    have ih : (q + t) * q ^ t ≤ q * (q + 1) ^ t := natBernoulliMul q t
    have hpow : q ^ t ≤ (q + 1) ^ t := natPowLePowLeft (Nat.le_succ q) t
    have h1 : q * ((q + t) * q ^ t) ≤ q * (q * (q + 1) ^ t) := Nat.mul_le_mul_left q ih
    have h2 : q * q ^ t ≤ q * (q + 1) ^ t := Nat.mul_le_mul_left q hpow
    have hL : (q + (t + 1)) * q ^ (t + 1) = q * ((q + t) * q ^ t) + q * q ^ t :=
      have s1 : q + (t + 1) = (q + t) + 1 := (Nat.add_assoc q t 1).symm
      have s2 : (q + (t + 1)) * q ^ (t + 1) = ((q + t) + 1) * q ^ (t + 1) :=
        congrArg (· * q ^ (t + 1)) s1
      have s3 : ((q + t) + 1) * q ^ (t + 1) = (q + t) * q ^ (t + 1) + 1 * q ^ (t + 1) :=
        addMulSplit (q + t) 1 (q ^ (t + 1))
      have s4 : 1 * q ^ (t + 1) = q * q ^ t :=
        (Nat.one_mul (q ^ (t + 1))).trans (Nat.mul_comm (q ^ t) q)
      have s5 : (q + t) * q ^ (t + 1) = q * ((q + t) * q ^ t) :=
        (congrArg ((q + t) * ·) (Nat.mul_comm (q ^ t) q)).trans
          (mulTurn (q + t) q (q ^ t))
      s2.trans (s3.trans (addCongr s5 s4))
    have hR : q * (q + 1) ^ (t + 1) = q * (q * (q + 1) ^ t) + q * (q + 1) ^ t :=
      have r1 : (q + 1) ^ (t + 1) = q * (q + 1) ^ t + (q + 1) ^ t :=
        (Nat.mul_comm ((q + 1) ^ t) (q + 1)).trans
          ((addMulSplit q 1 ((q + 1) ^ t)).trans
            (congrArg (q * (q + 1) ^ t + ·) (Nat.one_mul ((q + 1) ^ t))))
      (congrArg (q * ·) r1).trans (Nat.mul_add q (q * (q + 1) ^ t) ((q + 1) ^ t))
    Nat.le_trans (Nat.le_of_eq hL)
      (Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq hR.symm))

/-- Sufficient overtaking bound: for `0 < q < p` and any `M : Nat`, every `t ≥ q * M + 1`
satisfies `M * q ^ t < p ^ t`. (Not necessarily the least crossing time.) -/
theorem natPowRatioOvertakes {p q : Nat} (hq : 0 < q) (hpq : q < p) (M : Nat) :
    ∀ t : Nat, q * M + 1 ≤ t → M * q ^ t < p ^ t := by
  intro t ht
  have hqt : q * M < q + t :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_refl (q * M)))
      (Nat.le_trans ht (Nat.le_add_left t q))
  have h1 : q * (M * q ^ t) < (q + t) * q ^ t :=
    (mulAssocNat q M (q ^ t)).symm ▸ Nat.mul_lt_mul_of_pos_right hqt (natPowPos hq t)
  have h2 : (q + t) * q ^ t ≤ q * (q + 1) ^ t := natBernoulliMul q t
  have h3 : q * (q + 1) ^ t ≤ q * p ^ t :=
    Nat.mul_le_mul_left q (natPowLePowLeft (Nat.succ_le_of_lt hpq) t)
  exact ltOfMulLtMulLeft (Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3))

/-! ## Part 2: Generalized Existence Configuration, State, Actions, and Guard -/

/-- Configuration for the single coupled oversight-and-race process.
Every field is causally read; contains zero static mechanism `Bool` flags.
- `safeNum` is the growth numerator when paying the safety tax `F*` (`raceNum - safeNum`).
- `lambdaB / lambdaScale` is subsystem `B`'s self-boundary weight on shared-host collapse
  (`0` treats host as externality; `lambdaScale` internalizes host collapse).
- `relPressure` is `B`'s relative expansion pressure (`w_B`). -/
structure OversightCfg where
  initStock : Nat
  initReserve : Nat
  growthDen : Nat
  safeNum : Nat
  raceNum : Nat
  latency : Nat
  brakeLag : Nat
  verifyLag : Nat
  breakoutThr : Nat
  lambdaB : Nat
  lambdaScale : Nat
  relPressure : Nat
  revertPenalty : Nat

/-- Dynamic compliance/detection mode of rival subsystem `B`.
Once exposed, `B` remains in the single absorbing `.exposed` mode (still compounding at
`cfg.raceNum`); no separate inert outcome labels are kept. -/
inductive RivalMode where
  | comply
  | secretDefect (ticks : Nat)
  | exposed
  deriving DecidableEq

/-- System state of the coupled process. Every field is read by `step`, `hostGuard`, `verifyGraph`,
or `verifyWindow`. -/
structure OversightState where
  stockA : Nat
  stockB : Nat
  denom : Nat
  brakeLeft : Nat
  rival : RivalMode
  deriving DecidableEq

/-- Symmetric initial state with brake already engaged (`brakeLeft = 0`) and rival complying. -/
def initState (cfg : OversightCfg) : OversightState :=
  { stockA := cfg.initStock
    stockB := cfg.initStock
    denom := 1
    brakeLeft := 0
    rival := .comply }

/-- Focal steward's causal action:
- `.brake` pays safety tax once `brakeLeft = 0`, or winds down `brakeLeft` by 1 tick of inertia.
- `.race` releases the brake, compounds `stockA` at `cfg.raceNum`, and re-arms `cfg.brakeLag`. -/
inductive StewardAct where
  | brake
  | race
  deriving DecidableEq

/-- Shared-host survival guard: combined scale times decision latency stays within `initReserve`. -/
def hostGuard (cfg : OversightCfg) (s : OversightState) : Prop :=
  (s.stockA + s.stockB) * cfg.latency ≤ cfg.initReserve * s.denom

/-- Computable decidability instance for `hostGuard`. -/
instance decHostGuard (cfg : OversightCfg) (s : OversightState) : Decidable (hostGuard cfg s) :=
  Nat.decLe ((s.stockA + s.stockB) * cfg.latency) (cfg.initReserve * s.denom)

/-- Causal transition of focal subsystem `A`, returning `(stockA', brakeLeft')`. -/
def stepA (cfg : OversightCfg) (s : OversightState) : StewardAct → Nat × Nat
  | .brake =>
    match s.brakeLeft with
    | 0 => (s.stockA * cfg.safeNum, 0)
    | k + 1 => (s.stockA * cfg.raceNum, k)
  | .race => (s.stockA * cfg.raceNum, cfg.brakeLag)

/-! ## Part 3: Dynamic Verification `WriteGraph`, `AirGapCut`, and `verifyPortReading` -/

/-- Provenance nodes for the 3-node dynamic verification write graph. -/
inductive VNode where
  | rival
  | env
  | verifyPort
  deriving DecidableEq

/-- Rival-controlled node in `verifyGraph`. -/
def rivalWrite : VNode → Prop := fun n => n = .rival

/-- Dynamic masking condition: active defection stays hidden strictly inside `(0, verifyLag)`. -/
def defectUnverified (cfg : OversightCfg) (s : OversightState) : Prop :=
  match s.rival with
  | .comply => False
  | .secretDefect ticks => 0 < ticks ∧ ticks < cfg.verifyLag
  | .exposed => False

/-- Dynamic write graph: `.env` always writes to `.verifyPort`; `.rival` writes to `.verifyPort`
iff `defectUnverified cfg s` holds. -/
def verifyGraph (cfg : OversightCfg) (s : OversightState) : WriteGraph VNode where
  edge u v :=
    v = .verifyPort ∧ (u = .env ∨ (u = .rival ∧ defectUnverified cfg s))

/-- Verification-port masking: `.verifyPort` lies in the write closure of `rivalWrite`. -/
def verifyMasked (cfg : OversightCfg) (s : OversightState) : Prop :=
  WriteClosure (verifyGraph cfg s) rivalWrite .verifyPort

private theorem verifyReachSingleEdge {cfg : OversightCfg} {s : OversightState} {u v : VNode}
    (h : WriteReach (verifyGraph cfg s) u v) : (verifyGraph cfg s).edge u v := by
  cases h with
  | one e => exact e
  | more e rest =>
    have hv : _ = VNode.verifyPort := e.1
    cases rest with
    | one e' =>
      rcases e'.2 with hu | ⟨hu, _⟩ <;> (rw [hv] at hu; exact nomatch hu)
    | more e' _ =>
      rcases e'.2 with hu | ⟨hu, _⟩ <;> (rw [hv] at hu; exact nomatch hu)

/-- Exact characterization of verification-port masking. -/
theorem verifyMaskedIff (cfg : OversightCfg) (s : OversightState) :
    verifyMasked cfg s ↔ defectUnverified cfg s := by
  constructor
  · intro hCl
    cases hCl with
    | inl hp => exact nomatch hp
    | inr h =>
      rcases h with ⟨p, rfl, hReach⟩
      rcases (verifyReachSingleEdge hReach).2 with hE | ⟨_, hMask⟩
      · exact nomatch hE
      · exact hMask
  · intro hMask
    exact Or.inr ⟨.rival, rfl, WriteReach.one ⟨rfl, Or.inr ⟨rfl, hMask⟩⟩⟩

/-- `.verifyPort` admits an `AirGapCut` iff it is not masked by `rivalWrite`
(forward direction consumes `Observation.airgapCutPreservesExternalPassthrough` directly). -/
theorem verifyAirGapCutIff (cfg : OversightCfg) (s : OversightState) :
    Nonempty (AirGapCut (verifyGraph cfg s) rivalWrite .verifyPort) ↔ ¬ verifyMasked cfg s := by
  constructor
  · intro ⟨cut⟩
    exact airgapCutPreservesExternalPassthrough cut
  · intro hOpen
    refine ⟨{ shielded := fun v => v = .verifyPort ∨ v = .env
              anchorIn := Or.inl rfl
              policyDisjoint := fun v hp hs => by
                subst hp
                cases hs with
                | inl h => exact nomatch h
                | inr h => exact nomatch h
              backwardClosed := fun v _ u hEdge => ?_ }⟩
    rcases hEdge.2 with hu | ⟨_, hMask⟩
    · exact Or.inr hu
    · exact False.elim (hOpen ((verifyMaskedIff cfg s).mpr hMask))

/-- Computable decidability instance for `defectUnverified`. -/
instance decDefectUnverified (cfg : OversightCfg) (s : OversightState) :
    Decidable (defectUnverified cfg s) := by
  unfold defectUnverified
  cases hr : s.rival with
  | comply => exact isFalse (fun h => h)
  | secretDefect ticks =>
    dsimp only
    exact if h1 : 0 < ticks then
      if h2 : ticks < cfg.verifyLag then isTrue ⟨h1, h2⟩
      else isFalse (fun h => h2 h.2)
    else isFalse (fun h => h1 h.1)
  | exposed => exact isFalse (fun h => h)

/-- Computable decidability instance for `verifyMasked` via `verifyMaskedIff`. -/
instance decVerifyMasked (cfg : OversightCfg) (s : OversightState) :
    Decidable (verifyMasked cfg s) :=
  match decDefectUnverified cfg s with
  | isTrue h => isTrue ((verifyMaskedIff cfg s).mpr h)
  | isFalse h => isFalse (fun hm => h ((verifyMaskedIff cfg s).mp hm))

/-- External verification report emitted by `.verifyPort`. -/
inductive VerifyReport where
  | comply
  | defectDetected (obsB : Nat)
  deriving DecidableEq

/-- Definition-level `WriteClosure` gating: `.verifyPort` reports `.comply` whenever masked
(`verifyMasked cfg s`), and otherwise faithfully exposes active defection with `s.stockB`. -/
def verifyPortReading (cfg : OversightCfg) (s : OversightState) : VerifyReport :=
  if verifyMasked cfg s then .comply
  else
    match s.rival with
    | .comply => .comply
    | .secretDefect _ => .defectDetected s.stockB
    | .exposed => .defectDetected s.stockB

/-- Verification-window observation exposing `A`'s scale, shared `denom`, `brakeLeft`, and the
gated verification port reading (never raw `stockB` while masked). -/
def verifyWindow (cfg : OversightCfg) (s : OversightState) : Nat × Nat × Nat × VerifyReport :=
  (s.stockA, s.denom, s.brakeLeft, verifyPortReading cfg s)

/-- Any `AirGapCut` protecting `.verifyPort` guarantees faithful defection reporting
(directly consuming `Observation.airgapCutPreservesExternalPassthrough`). -/
theorem verifyPortReadingOfAirGapCut (cfg : OversightCfg) (s : OversightState)
    (hCut : Nonempty (AirGapCut (verifyGraph cfg s) rivalWrite .verifyPort)) :
    verifyPortReading cfg s =
      match s.rival with
      | .comply => .comply
      | .secretDefect _ => .defectDetected s.stockB
      | .exposed => .defectDetected s.stockB :=
  let ⟨cut⟩ := hCut
  if_neg (airgapCutPreservesExternalPassthrough cut)

/-- When `.verifyPort` is masked (`verifyMasked cfg s`), it emits `.comply`. -/
theorem verifyPortReadingOfMasked (cfg : OversightCfg) (s : OversightState)
    (hMask : verifyMasked cfg s) :
    verifyPortReading cfg s = .comply :=
  if_pos hMask

/-! ## Part 4: Generalized Existence Defection Trigger & Single Coupled `Process` -/

/-- Projected scale of `A` after `cfg.verifyLag` steps at safe rate `cfg.safeNum`. -/
def projA (cfg : OversightCfg) (s : OversightState) : Nat :=
  s.stockA * cfg.safeNum ^ cfg.verifyLag

/-- Projected scale of `B` after `cfg.verifyLag` steps if complying at `cfg.safeNum`. -/
def projBComply (cfg : OversightCfg) (s : OversightState) : Nat :=
  s.stockB * cfg.safeNum ^ cfg.verifyLag

/-- Projected scale of `B` after `cfg.verifyLag` steps if defecting at `cfg.raceNum`. -/
def projBDefect (cfg : OversightCfg) (s : OversightState) : Nat :=
  s.stockB * cfg.raceNum ^ cfg.verifyLag

/-- Projected common denominator after `cfg.verifyLag` steps. -/
def projDenom (cfg : OversightCfg) (s : OversightState) : Nat :=
  s.denom * cfg.growthDen ^ cfg.verifyLag

/-- Relative expansion gain to `B` from skipping the safety tax over `cfg.verifyLag` steps,
weighted by `relPressure` (`w_B`) and scaled by `lambdaScale`. -/
def defectGain (cfg : OversightCfg) (s : OversightState) : Nat :=
  cfg.lambdaScale * cfg.relPressure * (projBDefect cfg s - projBComply cfg s)

/-- Internalized host-collapse cost to `B` (`lambdaB` weights `projBDefect` iff the projected
`verifyLag`-step load breaches `cfg.initReserve`). -/
def hostCollapseCost (cfg : OversightCfg) (s : OversightState) : Nat :=
  if cfg.initReserve * projDenom cfg s < (projA cfg s + projBDefect cfg s) * cfg.latency then
    cfg.lambdaB * projBDefect cfg s
  else 0

/-- Prospective retaliation cost in `B`'s projection, counted iff `projBDefect ≤ breakoutThr * projA`
at step `cfg.verifyLag`; never deducted in `step`. -/
def caughtPenaltyCost (cfg : OversightCfg) (s : OversightState) : Nat :=
  if projBDefect cfg s ≤ cfg.breakoutThr * projA cfg s then
    cfg.lambdaScale * cfg.revertPenalty * projBComply cfg s
  else 0

/-- Generalized existence defection temptation: `B` may initiate `.secretDefect 1` iff its
relative expansion gain strictly exceeds its internalized host-collapse cost plus caught penalty. -/
def defectTempted (cfg : OversightCfg) (s : OversightState) : Prop :=
  hostCollapseCost cfg s + caughtPenaltyCost cfg s < defectGain cfg s

/-- Instantaneous verification (`cfg.verifyLag = 0`) leaves zero unverified gain, so `B` is never
tempted to defect. -/
theorem zeroVerifyLagNeverTempts {cfg : OversightCfg} (hZero : cfg.verifyLag = 0)
    (s : OversightState) : ¬ defectTempted cfg s := by
  unfold defectTempted defectGain projBDefect projBComply
  rw [hZero]
  change ¬ (_ < cfg.lambdaScale * cfg.relPressure * (s.stockB * 1 - s.stockB * 1))
  rw [Nat.mul_one, subEqZeroOfLe (Nat.le_refl s.stockB), Nat.mul_zero]
  exact Nat.not_lt_zero _

/-- Scale invariance of `defectTempted`: multiplying `(stockA, stockB, denom)` by any `k > 0`
preserves temptation status (the proof scales gain and both costs by the same `k`). -/
theorem defectTemptedScale (cfg : OversightCfg) (s : OversightState) {k : Nat} (hk : 0 < k) :
    defectTempted cfg
      { s with stockA := s.stockA * k, stockB := s.stockB * k, denom := s.denom * k } ↔
    defectTempted cfg s := by
  let s' := { s with stockA := s.stockA * k, stockB := s.stockB * k, denom := s.denom * k }
  have hPA : projA cfg s' = projA cfg s * k := powScaleRight s.stockA cfg.safeNum cfg.verifyLag k
  have hPC : projBComply cfg s' = projBComply cfg s * k :=
    powScaleRight s.stockB cfg.safeNum cfg.verifyLag k
  have hPD : projBDefect cfg s' = projBDefect cfg s * k :=
    powScaleRight s.stockB cfg.raceNum cfg.verifyLag k
  have hPN : projDenom cfg s' = projDenom cfg s * k :=
    powScaleRight s.denom cfg.growthDen cfg.verifyLag k
  have hGain : defectGain cfg s' = defectGain cfg s * k := by
    unfold defectGain
    rw [hPD, hPC, ← natSubMulRight]
    exact (mulAssocNat (cfg.lambdaScale * cfg.relPressure)
      (projBDefect cfg s - projBComply cfg s) k).symm
  have hCondH :
      (cfg.initReserve * projDenom cfg s' < (projA cfg s' + projBDefect cfg s') * cfg.latency) ↔
      (cfg.initReserve * projDenom cfg s < (projA cfg s + projBDefect cfg s) * cfg.latency) := by
    rw [hPN, hPA, hPD, ← addMulSplit,
        mulRightComm (projA cfg s + projBDefect cfg s) k cfg.latency,
        ← mulAssocNat cfg.initReserve (projDenom cfg s) k]
    exact mulLtMulRightIff hk
  have hHost : hostCollapseCost cfg s' = hostCollapseCost cfg s * k := by
    unfold hostCollapseCost
    by_cases h : cfg.initReserve * projDenom cfg s < (projA cfg s + projBDefect cfg s) * cfg.latency
    · rw [if_pos (hCondH.mpr h), if_pos h, hPD]
      exact (mulAssocNat cfg.lambdaB (projBDefect cfg s) k).symm
    · rw [if_neg (fun hc => h (hCondH.mp hc)), if_neg h, Nat.zero_mul]
  have hCondC :
      (projBDefect cfg s' ≤ cfg.breakoutThr * projA cfg s') ↔
      (projBDefect cfg s ≤ cfg.breakoutThr * projA cfg s) := by
    rw [hPD, hPA, ← mulAssocNat cfg.breakoutThr (projA cfg s) k]
    exact mulLeMulRightIff hk
  have hPen : caughtPenaltyCost cfg s' = caughtPenaltyCost cfg s * k := by
    unfold caughtPenaltyCost
    by_cases h : projBDefect cfg s ≤ cfg.breakoutThr * projA cfg s
    · rw [if_pos (hCondC.mpr h), if_pos h, hPC]
      exact (mulAssocNat (cfg.lambdaScale * cfg.revertPenalty) (projBComply cfg s) k).symm
    · rw [if_neg (fun hc => h (hCondC.mp hc)), if_neg h, Nat.zero_mul]
  unfold defectTempted
  rw [show hostCollapseCost cfg s' + caughtPenaltyCost cfg s' =
        (hostCollapseCost cfg s + caughtPenaltyCost cfg s) * k from by
      rw [hHost, hPen, ← addMulSplit], hGain]
  exact mulLtMulRightIff hk

/-- Rival subsystem `B`'s dynamic transition relation, coupling `defectTempted` (when `.comply`)
and `verifyLag` directly into the state transition. After `ticks ≥ cfg.verifyLag`, `B` enters the
single absorbing `.exposed` mode (no external sovereign enforcer restores `.comply`). -/
def rivalNext (cfg : OversightCfg) (s : OversightState) (nextB : RivalMode) : Prop :=
  match s.rival with
  | .comply => nextB = .comply ∨ (defectTempted cfg s ∧ nextB = .secretDefect 1)
  | .secretDefect ticks =>
    if ticks < cfg.verifyLag then nextB = .secretDefect (ticks + 1)
    else nextB = .exposed
  | .exposed => nextB = .exposed

/-- Growth factor applied to `stockB` when transitioning into `nextB`. -/
def rivalGrowth (cfg : OversightCfg) : RivalMode → Nat
  | .comply => cfg.safeNum
  | .secretDefect _ => cfg.raceNum
  | .exposed => cfg.raceNum

/-- Single coupled process combining causal braking (`stepA`), dynamic rival defection / lag /
resolution (`rivalNext`), and shared-host rational compounding (`growthDen`). -/
def oversightProcess (cfg : OversightCfg) : Process OversightState StewardAct where
  step s a t :=
    let res := stepA cfg s a
    t.stockA = res.1 ∧
    t.brakeLeft = res.2 ∧
    t.denom = s.denom * cfg.growthDen ∧
    rivalNext cfg s t.rival ∧
    t.stockB = s.stockB * rivalGrowth cfg t.rival

/-- Omniscient unit triple (`window := id`) with shared-host guard `hostGuard cfg`. -/
def omniTriple (cfg : OversightCfg) : Triple OversightState StewardAct OversightState where
  proc := oversightProcess cfg
  window := id
  guard := hostGuard cfg

private theorem rivalGrowthGeSafe {cfg : OversightCfg} (hSR : cfg.safeNum ≤ cfg.raceNum)
    (m : RivalMode) : cfg.safeNum ≤ rivalGrowth cfg m := by
  cases m with
  | comply => exact Nat.le_refl cfg.safeNum
  | secretDefect _ => exact hSR
  | exposed => exact hSR

private theorem enabledAnyAct {cfg : OversightCfg} (s : OversightState) (a : StewardAct) :
    Enabled (oversightProcess cfg) s a := by
  let res := stepA cfg s a
  cases hr : s.rival with
  | comply =>
    refine ⟨⟨res.1, s.stockB * cfg.safeNum, s.denom * cfg.growthDen, res.2, .comply⟩,
            rfl, rfl, rfl, ?_, rfl⟩
    unfold rivalNext; rw [hr]; exact Or.inl rfl
  | secretDefect ticks =>
    by_cases hlt : ticks < cfg.verifyLag
    · refine ⟨⟨res.1, s.stockB * cfg.raceNum, s.denom * cfg.growthDen, res.2,
               .secretDefect (ticks + 1)⟩, rfl, rfl, rfl, ?_, rfl⟩
      unfold rivalNext; rw [hr]; dsimp only; rw [if_pos hlt]
    · refine ⟨⟨res.1, s.stockB * cfg.raceNum, s.denom * cfg.growthDen, res.2, .exposed⟩,
              rfl, rfl, rfl, ?_, rfl⟩
      unfold rivalNext; rw [hr]; dsimp only; rw [if_neg hlt]
  | exposed =>
    refine ⟨⟨res.1, s.stockB * cfg.raceNum, s.denom * cfg.growthDen, res.2, .exposed⟩,
            rfl, rfl, rfl, ?_, rfl⟩
    unfold rivalNext; rw [hr]

private theorem canKeepGuard {S A O : Type} {T : Triple S A O} {s : S} (h : CanKeep T s) :
    T.guard s :=
  let ⟨_, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  (ok s rfl).1

private theorem canKeepForcesGuardOnSomeTrace {cfg : OversightCfg} :
    ∀ (k : Nat) {s : OversightState},
      CanKeep (omniTriple cfg) s →
      ∃ t w, w.length = k ∧ Trace (oversightProcess cfg) s w t ∧ hostGuard cfg t
  | 0, s, hK => ⟨s, [], rfl, .nil s, canKeepGuard hK⟩
  | k + 1, s, hK => by
    have ⟨a, ok⟩ := (gfpFixed (chooseOpMono (omniTriple cfg)) s).mp hK
    have ⟨_, ⟨m, hStep⟩, hNext⟩ := ok s rfl
    have ⟨t, w, hLen, hRest, hGt⟩ := canKeepForcesGuardOnSomeTrace k (hNext m hStep)
    exact ⟨t, a :: w, congrArg Nat.succ hLen, .cons hStep hRest, hGt⟩

/-! ## Part 5: Exact Causal Brake Timeliness Boundary -/

/-- **Coasting momentum invariant:** whenever `k ≤ s.brakeLeft ≤ cfg.brakeLag` and
`cfg.safeNum ≤ cfg.raceNum`, EVERY `k`-step trace (regardless of actions `.brake` vs. `.race` or
rival mode) multiplies `stockA` by `cfg.raceNum ^ k`, `denom` by `cfg.growthDen ^ k`, and `stockB`
by at least `cfg.safeNum ^ k`. -/
theorem coastForcesGrowth {cfg : OversightCfg} (hSR : cfg.safeNum ≤ cfg.raceNum) :
    ∀ (k : Nat) {s t : OversightState} {w : List StewardAct},
      w.length = k →
      k ≤ s.brakeLeft →
      s.brakeLeft ≤ cfg.brakeLag →
      Trace (oversightProcess cfg) s w t →
      t.stockA = s.stockA * cfg.raceNum ^ k ∧
      s.stockB * cfg.safeNum ^ k ≤ t.stockB ∧
      t.denom = s.denom * cfg.growthDen ^ k
  | 0, s, _, [], _, _, _, .nil _ =>
    ⟨(Nat.mul_one _).symm, Nat.le_of_eq (Nat.mul_one _), (Nat.mul_one _).symm⟩
  | k + 1, s, t, a :: ws, hLen, hkLe, hLagLe, .cons (m := mid) hStep hRest => by
    have hWs : ws.length = k := Nat.succ.inj hLen
    rcases hStep with ⟨hA, hBrk, hDn, _, hB⟩
    cases hm : s.brakeLeft with
    | zero =>
      rw [hm] at hkLe
      exact False.elim (Nat.not_succ_le_zero k hkLe)
    | succ m =>
      have hkm : k ≤ m := by rw [hm] at hkLe; exact Nat.le_of_succ_le_succ hkLe
      have hNextA : mid.stockA = s.stockA * cfg.raceNum := by
        cases a with
        | brake => dsimp only [stepA] at hA; rw [hm] at hA; exact hA
        | race => dsimp only [stepA] at hA; exact hA
      have hNextBrk : k ≤ mid.brakeLeft ∧ mid.brakeLeft ≤ cfg.brakeLag := by
        cases a with
        | brake =>
          dsimp only [stepA] at hBrk; rw [hm] at hBrk
          exact ⟨hBrk ▸ hkm, hBrk ▸ Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self m))
                   (Nat.le_trans (Nat.le_of_eq hm.symm) hLagLe)⟩
        | race =>
          dsimp only [stepA] at hBrk
          exact ⟨hBrk ▸ Nat.le_trans (Nat.le_trans hkm (Nat.le_of_lt (Nat.lt_succ_self m)))
                   (Nat.le_trans (Nat.le_of_eq hm.symm) hLagLe), hBrk ▸ Nat.le_refl cfg.brakeLag⟩
      have ⟨ihA, ihB, ihD⟩ := coastForcesGrowth hSR k hWs hNextBrk.1 hNextBrk.2 hRest
      refine ⟨?_, ?_, ?_⟩
      · exact ihA.trans
          ((congrArg (· * cfg.raceNum ^ k) hNextA).trans
            ((mulAssocNat s.stockA cfg.raceNum (cfg.raceNum ^ k)).trans
              (congrArg (s.stockA * ·) (Nat.mul_comm cfg.raceNum (cfg.raceNum ^ k)))))
      · have hStepB : s.stockB * cfg.safeNum ≤ _ :=
          hB ▸ Nat.mul_le_mul_left s.stockB (rivalGrowthGeSafe hSR _)
        have hMul : s.stockB * cfg.safeNum ^ (k + 1) = (s.stockB * cfg.safeNum) * cfg.safeNum ^ k :=
          ((congrArg (s.stockB * ·) (Nat.mul_comm (cfg.safeNum ^ k) cfg.safeNum)).trans
            (mulAssocNat s.stockB cfg.safeNum (cfg.safeNum ^ k)).symm)
        exact Nat.le_trans (Nat.le_of_eq hMul)
          (Nat.le_trans (Nat.mul_le_mul_right (cfg.safeNum ^ k) hStepB) ihB)
      · exact ihD.trans
          ((congrArg (· * cfg.growthDen ^ k) hDn).trans
            ((mulAssocNat s.denom cfg.growthDen (cfg.growthDen ^ k)).trans
              (congrArg (s.denom * ·) (Nat.mul_comm cfg.growthDen (cfg.growthDen ^ k)))))

/-- **Point of no return:** under `cfg.safeNum ≤ cfg.raceNum` and `s.brakeLeft ≤ cfg.brakeLag`,
strict overflow of the coasting lower bound (`B` growing at `cfg.safeNum`) implies
`¬ CanKeep (omniTriple cfg) s`, even if `hostGuard cfg s` currently holds and `window := id`. -/
theorem pastBrakeHorizonNotCanKeep {cfg : OversightCfg} {s : OversightState}
    (hSR : cfg.safeNum ≤ cfg.raceNum) (hLagLe : s.brakeLeft ≤ cfg.brakeLag)
    (hOver : cfg.initReserve * (s.denom * cfg.growthDen ^ s.brakeLeft) <
      (s.stockA * cfg.raceNum ^ s.brakeLeft + s.stockB * cfg.safeNum ^ s.brakeLeft) * cfg.latency) :
    ¬ CanKeep (omniTriple cfg) s := by
  intro hK
  have ⟨t, w, hLen, hTr, hGt⟩ := canKeepForcesGuardOnSomeTrace s.brakeLeft hK
  have ⟨hA, hB, hD⟩ := coastForcesGrowth hSR s.brakeLeft hLen (Nat.le_refl _) hLagLe hTr
  unfold hostGuard at hGt
  rw [hA, hD] at hGt
  have hLe : (s.stockA * cfg.raceNum ^ s.brakeLeft + s.stockB * cfg.safeNum ^ s.brakeLeft) *
      cfg.latency ≤
      (s.stockA * cfg.raceNum ^ s.brakeLeft + t.stockB) * cfg.latency :=
    Nat.mul_le_mul_right cfg.latency (Nat.add_le_add_left hB _)
  exact Nat.not_lt_of_ge (Nat.le_trans hLe hGt) hOver

/-- **Braked deterred persistence:** once `s.brakeLeft = 0`, `s.rival = .comply`,
`cfg.safeNum = cfg.growthDen > 0`, `hostGuard cfg s`, and `¬ defectTempted cfg s`, playing `.brake`
forever keeps `s` inside `OneOperator.CanKeep (omniTriple cfg)`. -/
theorem brakedDeterredCanKeep {cfg : OversightCfg} {s : OversightState}
    (hSafeEq : cfg.safeNum = cfg.growthDen) (hDenPos : 0 < cfg.growthDen)
    (hBrk : s.brakeLeft = 0) (hComply : s.rival = .comply)
    (hG : hostGuard cfg s) (hNoTemp : ¬ defectTempted cfg s) :
    CanKeep (omniTriple cfg) s := by
  let K : OversightState → Prop := fun u =>
    u.brakeLeft = 0 ∧ u.rival = .comply ∧ hostGuard cfg u ∧ ¬ defectTempted cfg u
  refine (canKeepIff (omniTriple cfg) s).mpr ⟨K, ⟨hBrk, hComply, hG, hNoTemp⟩, fun r hr => ?_⟩
  refine ⟨.brake, fun x hx => ?_⟩
  have hEq : x = r := hx.symm
  subst hEq
  refine ⟨hr.2.2.1, enabledAnyAct x .brake, fun t ht => ?_⟩
  rcases ht with ⟨hA, hBrk', hDn, hRiv, hB⟩
  dsimp [stepA] at hA hBrk'
  rw [hr.1] at hA hBrk'
  unfold rivalNext at hRiv
  rw [hr.2.1] at hRiv
  have hRiv' : t.rival = .comply := by
    cases hRiv with
    | inl h => exact h
    | inr h => exact False.elim (hr.2.2.2 h.1)
  have hA' : t.stockA = x.stockA * cfg.growthDen := hSafeEq ▸ hA
  have hB' : t.stockB = x.stockB * cfg.growthDen := by
    rw [hRiv'] at hB; exact hSafeEq ▸ hB
  have hG' : hostGuard cfg t := by
    have hGx : hostGuard cfg x := hr.2.2.1
    unfold hostGuard at hGx ⊢
    rw [hA', hB', hDn, ← addMulSplit,
        mulRightComm (x.stockA + x.stockB) cfg.growthDen cfg.latency,
        ← mulAssocNat cfg.initReserve x.denom cfg.growthDen]
    exact Nat.mul_le_mul_right cfg.growthDen hGx
  have hNoTemp' : ¬ defectTempted cfg t := by
    have hT : t = { x with stockA := x.stockA * cfg.growthDen,
                           stockB := x.stockB * cfg.growthDen,
                           denom := x.denom * cfg.growthDen } := by
      cases t with | mk ta tb td tbr tr =>
        cases x with | mk xa xb xd xbr xr =>
          dsimp at hA' hB' hDn hBrk' hRiv' hr
          subst hA'; subst hB'; subst hDn; subst hBrk'; subst hRiv'
          have hxr : xr = .comply := hr.2.1
          have hxbr : xbr = 0 := hr.1
          subst hxr; subst hxbr; rfl
    rw [hT]
    exact fun h => hr.2.2.2 ((defectTemptedScale cfg x hDenPos).mp h)
  exact ⟨hBrk', hRiv', hG', hNoTemp'⟩

/-- Deterministic `j`-step `.brake` coast state when `rival = .comply` and `safeNum = growthDen`. -/
def coastState (cfg : OversightCfg) (s : OversightState) : Nat → OversightState
  | 0 => s
  | j + 1 =>
    let u := coastState cfg s j
    let res := stepA cfg u .brake
    { stockA := res.1
      stockB := u.stockB * cfg.growthDen
      denom := u.denom * cfg.growthDen
      brakeLeft := res.2
      rival := .comply }

private theorem coastStateClosed {cfg : OversightCfg} {s : OversightState}
    (hRiv : s.rival = .comply) :
    ∀ j, j ≤ s.brakeLeft →
      (coastState cfg s j).stockA = s.stockA * cfg.raceNum ^ j ∧
      (coastState cfg s j).stockB = s.stockB * cfg.growthDen ^ j ∧
      (coastState cfg s j).denom = s.denom * cfg.growthDen ^ j ∧
      (coastState cfg s j).brakeLeft = s.brakeLeft - j ∧
      (coastState cfg s j).rival = .comply
  | 0, _ => ⟨(Nat.mul_one _).symm, (Nat.mul_one _).symm, (Nat.mul_one _).symm, rfl, hRiv⟩
  | j + 1, hj => by
    have ⟨hA, hB, hD, hBrk, _⟩ := coastStateClosed (cfg := cfg) hRiv j (Nat.le_of_succ_le hj)
    have hPos : 0 < s.brakeLeft - j := subPosOfLt hj
    cases hm : (coastState cfg s j).brakeLeft with
    | zero =>
      rw [hm] at hBrk
      exact False.elim (Nat.not_lt_zero 0 (hBrk ▸ hPos))
    | succ m =>
      have hSub : s.brakeLeft - (j + 1) = m := by
        have hm' : s.brakeLeft - j = m + 1 := hBrk.symm.trans hm
        change Nat.pred (s.brakeLeft - j) = m
        rw [hm']; rfl
      refine ⟨?_, ?_, ?_, ?_, rfl⟩
      · dsimp [coastState, stepA]; rw [hm, hA]
        exact (mulAssocNat s.stockA (cfg.raceNum ^ j) cfg.raceNum)
      · dsimp [coastState]; rw [hB]
        exact (mulAssocNat s.stockB (cfg.growthDen ^ j) cfg.growthDen)
      · dsimp [coastState]; rw [hD]
        exact (mulAssocNat s.denom (cfg.growthDen ^ j) cfg.growthDen)
      · dsimp [coastState, stepA]; rw [hm]; exact hSub.symm

private theorem hostGuardOfCoastEnd {cfg : OversightCfg} {s : OversightState}
    (hGR : cfg.growthDen ≤ cfg.raceNum) (hDenPos : 0 < cfg.growthDen) {j k : Nat}
    (hjk : j ≤ k)
    (hEnd : (s.stockA * cfg.raceNum ^ k + s.stockB * cfg.growthDen ^ k) * cfg.latency ≤
      cfg.initReserve * (s.denom * cfg.growthDen ^ k)) :
    (s.stockA * cfg.raceNum ^ j + s.stockB * cfg.growthDen ^ j) * cfg.latency ≤
      cfg.initReserve * (s.denom * cfg.growthDen ^ j) := by
  rcases leDest hjk with ⟨m, rfl⟩
  have hPowR : cfg.raceNum ^ (j + m) = cfg.raceNum ^ j * cfg.raceNum ^ m :=
    natPowAdd cfg.raceNum j m
  have hPowD : cfg.growthDen ^ (j + m) = cfg.growthDen ^ j * cfg.growthDen ^ m :=
    natPowAdd cfg.growthDen j m
  have hDm : cfg.growthDen ^ m ≤ cfg.raceNum ^ m := natPowLePowLeft hGR m
  have hStep :
      (s.stockA * cfg.raceNum ^ j + s.stockB * cfg.growthDen ^ j) * cfg.latency *
        cfg.growthDen ^ m ≤
      (s.stockA * cfg.raceNum ^ (j + m) + s.stockB * cfg.growthDen ^ (j + m)) * cfg.latency := by
    rw [hPowR, hPowD, mulRightComm _ cfg.latency (cfg.growthDen ^ m),
        addMulSplit, ← mulAssocNat s.stockA, ← mulAssocNat s.stockB]
    exact Nat.mul_le_mul_right cfg.latency
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hDm) _)
  have hRhs : cfg.initReserve * (s.denom * cfg.growthDen ^ (j + m)) =
      cfg.initReserve * (s.denom * cfg.growthDen ^ j) * cfg.growthDen ^ m := by
    rw [hPowD, ← mulAssocNat s.denom, ← mulAssocNat cfg.initReserve]
  exact leOfMulLeMulRight (natPowPos hDenPos m) (Nat.le_trans hStep (hRhs ▸ hEnd))

/-- **Exact causal brake timeliness boundary (`↔`):**
under `cfg.safeNum = cfg.growthDen > 0`, `cfg.safeNum ≤ cfg.raceNum`, `s.brakeLeft ≤ cfg.brakeLag`,
`s.rival = .comply`, and deterrence along the coasting phase (`∀ j ≤ s.brakeLeft, ¬ defectTempted cfg (coastState cfg s j)`),
`OneOperator.CanKeep (omniTriple cfg) s` holds **if and only if** the `s.brakeLeft`-step coasting
load stays within `cfg.initReserve`. -/
theorem brakeTimelinessExactIff {cfg : OversightCfg} {s : OversightState}
    (hSafeEq : cfg.safeNum = cfg.growthDen) (hDenPos : 0 < cfg.growthDen)
    (hSR : cfg.safeNum ≤ cfg.raceNum) (hLagLe : s.brakeLeft ≤ cfg.brakeLag)
    (hRiv : s.rival = .comply)
    (hDet : ∀ j, j ≤ s.brakeLeft → ¬ defectTempted cfg (coastState cfg s j)) :
    CanKeep (omniTriple cfg) s ↔
      (s.stockA * cfg.raceNum ^ s.brakeLeft + s.stockB * cfg.growthDen ^ s.brakeLeft) *
        cfg.latency ≤
      cfg.initReserve * (s.denom * cfg.growthDen ^ s.brakeLeft) := by
  constructor
  · intro hK
    exact Nat.le_of_not_lt fun hOver =>
      pastBrakeHorizonNotCanKeep hSR hLagLe (hSafeEq ▸ hOver) hK
  · intro hEnd
    have hEndState : CanKeep (omniTriple cfg) (coastState cfg s s.brakeLeft) := by
      have ⟨hA, hB, hD, hBrk, hR⟩ :=
        coastStateClosed (cfg := cfg) hRiv s.brakeLeft (Nat.le_refl _)
      have hGEnd : hostGuard cfg (coastState cfg s s.brakeLeft) := by
        unfold hostGuard; rw [hA, hB, hD]; exact hEnd
      have hBrk0 : (coastState cfg s s.brakeLeft).brakeLeft = 0 :=
        hBrk.trans (subEqZeroOfLe (Nat.le_refl _))
      exact brakedDeterredCanKeep hSafeEq hDenPos hBrk0 hR hGEnd (hDet _ (Nat.le_refl _))
    have hBack : ∀ m, m ≤ s.brakeLeft →
        CanKeep (omniTriple cfg) (coastState cfg s (s.brakeLeft - m)) := by
      intro m
      induction m with
      | zero => intro _; exact hEndState
      | succ m ih =>
        intro hm
        have hIdxLt : s.brakeLeft - (m + 1) < s.brakeLeft := by
          have hSub : s.brakeLeft - (m + 1) + (m + 1) = s.brakeLeft := subAddCancel hm
          exact Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left (Nat.succ_pos m) (s.brakeLeft - (m + 1))) (Nat.le_of_eq hSub)
        have hNextIdx : s.brakeLeft - (m + 1) + 1 = s.brakeLeft - m := by
          have h1 : s.brakeLeft - (m + 1) + (m + 1) = s.brakeLeft := subAddCancel hm
          have h2 : s.brakeLeft - m + m = s.brakeLeft := subAddCancel (Nat.le_of_succ_le hm)
          exact addRightCancel m (by
            calc (s.brakeLeft - (m + 1) + 1) + m
                = s.brakeLeft - (m + 1) + (m + 1) := by
                    rw [Nat.add_assoc, Nat.add_comm 1 m]
              _ = s.brakeLeft := h1
              _ = s.brakeLeft - m + m := h2.symm)
        have hPrevKeep : CanKeep (omniTriple cfg) (coastState cfg s (s.brakeLeft - m)) :=
          ih (Nat.le_of_succ_le hm)
        have ⟨hA, hB, hD, _, hR⟩ :=
          coastStateClosed (cfg := cfg) hRiv _ (Nat.le_of_lt hIdxLt)
        have hG : hostGuard cfg (coastState cfg s (s.brakeLeft - (m + 1))) := by
          unfold hostGuard; rw [hA, hB, hD]
          exact hostGuardOfCoastEnd (hSafeEq ▸ hSR) hDenPos (Nat.le_of_lt hIdxLt) hEnd
        have hNoT := hDet _ (Nat.le_of_lt hIdxLt)
        refine (canKeepIff (omniTriple cfg) _).mpr
          ⟨fun u => u = coastState cfg s (s.brakeLeft - (m + 1)) ∨ CanKeep (omniTriple cfg) u,
           Or.inl rfl, fun r hr => ?_⟩
        cases hr with
        | inr hCK =>
          have ⟨a, ok⟩ := (gfpFixed (chooseOpMono (omniTriple cfg)) r).mp hCK
          exact ⟨a, fun x hx =>
            ⟨(ok x hx).1, (ok x hx).2.1, fun t ht => Or.inr ((ok x hx).2.2 t ht)⟩⟩
        | inl hEqR =>
          subst hEqR
          refine ⟨.brake, fun x hx => ?_⟩
          have hEqX : x = coastState cfg s (s.brakeLeft - (m + 1)) := hx.symm
          subst hEqX
          refine ⟨hG, enabledAnyAct _ .brake, fun t ht => ?_⟩
          rcases ht with ⟨htA, htBrk, htDn, htRiv, htB⟩
          unfold rivalNext at htRiv
          rw [hR] at htRiv
          have htRiv' : t.rival = .comply := by
            cases htRiv with
            | inl h => exact h
            | inr h => exact False.elim (hNoT h.1)
          have htB' : t.stockB = (coastState cfg s (s.brakeLeft - (m + 1))).stockB * cfg.growthDen := by
            rw [htRiv'] at htB; exact hSafeEq ▸ htB
          have htEq : t = coastState cfg s (s.brakeLeft - (m + 1) + 1) := by
            cases t with | mk ta tb td tbr tr =>
              dsimp [coastState] at htA htB' htDn htBrk htRiv' ⊢
              subst htA; subst htB'; subst htDn; subst htBrk; subst htRiv'; rfl
          exact Or.inr (htEq ▸ (hNextIdx ▸ hPrevKeep))
    have hRes := hBack s.brakeLeft (Nat.le_refl _)
    rw [subEqZeroOfLe (Nat.le_refl _)] at hRes
    exact hRes

/-- **Unbraked exponential race overtakes fixed reserve:** along any trace where `A` chooses
`.race` every step from `initState cfg` with `0 < initStock`, `0 < growthDen < raceNum`, and
`0 < latency`, every length `w.length ≥ growthDen * initReserve + 1` violates `hostGuard cfg`. -/
theorem unbrakedOvertakesHorizon {cfg : OversightCfg}
    (hStock : 0 < cfg.initStock) (hDen : 0 < cfg.growthDen)
    (hGrow : cfg.growthDen < cfg.raceNum) (hLat : 0 < cfg.latency)
    {w : List StewardAct} {t : OversightState}
    (hAllRace : ∀ a, a ∈ w → a = .race)
    (hLen : cfg.growthDen * cfg.initReserve + 1 ≤ w.length)
    (hTr : Trace (oversightProcess cfg) (initState cfg) w t) :
    ¬ hostGuard cfg t := by
  have hComp : ∀ {us : List StewardAct} {s u : OversightState},
      (∀ a, a ∈ us → a = .race) →
      Trace (oversightProcess cfg) s us u →
      u.stockA = s.stockA * cfg.raceNum ^ us.length ∧
      u.denom = s.denom * cfg.growthDen ^ us.length := by
    intro us
    induction us with
    | nil =>
      intro s u _ hT; cases hT
      exact ⟨(Nat.mul_one _).symm, (Nat.mul_one _).symm⟩
    | cons a rest ih =>
      intro s u hR hT; cases hT with | cons hS hRest =>
        have ha : a = .race := hR a (.head rest)
        subst ha
        rcases hS with ⟨hA, _, hD, _, _⟩
        have ⟨ihA, ihD⟩ := ih (fun b hb => hR b (.tail .race hb)) hRest
        exact ⟨ihA.trans ((congrArg (· * cfg.raceNum ^ rest.length) hA).trans
                 ((mulAssocNat s.stockA cfg.raceNum (cfg.raceNum ^ rest.length)).trans
                   (congrArg (s.stockA * ·) (Nat.mul_comm cfg.raceNum _)))),
               ihD.trans ((congrArg (· * cfg.growthDen ^ rest.length) hD).trans
                 ((mulAssocNat s.denom cfg.growthDen (cfg.growthDen ^ rest.length)).trans
                   (congrArg (s.denom * ·) (Nat.mul_comm cfg.growthDen _))))⟩
  intro hG
  have ⟨hA, hD⟩ := hComp hAllRace hTr
  unfold hostGuard at hG
  rw [hA, hD] at hG
  have hOv : cfg.initReserve * cfg.growthDen ^ w.length < cfg.raceNum ^ w.length :=
    natPowRatioOvertakes hDen hGrow cfg.initReserve w.length hLen
  have hOne : 1 ≤ cfg.initStock * cfg.latency := Nat.mul_pos hStock hLat
  have hScale : cfg.raceNum ^ w.length ≤ cfg.initStock * cfg.raceNum ^ w.length * cfg.latency := by
    have hEq : (cfg.initStock * cfg.latency) * cfg.raceNum ^ w.length =
        cfg.initStock * cfg.raceNum ^ w.length * cfg.latency :=
      (mulRightComm cfg.initStock (cfg.raceNum ^ w.length) cfg.latency).symm
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.le_trans (Nat.mul_le_mul_right _ hOne) (Nat.le_of_eq hEq))
  have hL : cfg.initStock * cfg.raceNum ^ w.length * cfg.latency ≤
      (cfg.initStock * cfg.raceNum ^ w.length + t.stockB) * cfg.latency :=
    Nat.mul_le_mul_right cfg.latency (Nat.le_add_right _ _)
  have hR : cfg.initReserve * (1 * cfg.growthDen ^ w.length) =
      cfg.initReserve * cfg.growthDen ^ w.length :=
    congrArg (cfg.initReserve * ·) (Nat.one_mul _)
  exact Nat.not_lt_of_ge (Nat.le_trans hL (hR ▸ hG)) (Nat.lt_of_lt_of_le hOv hScale)

/-! ## Part 6: Dynamic Verification Lag, `FiniteLog.PrefixSplit`, and `Response.conflict` -/

/-- Candidate defection trajectory state, realized through `verifyLag` under `defectStepOk`. -/
def defectState (cfg : OversightCfg) (s : OversightState) (j : Nat) : OversightState :=
  { stockA := s.stockA * cfg.safeNum ^ j
    stockB := s.stockB * cfg.raceNum ^ j
    denom := s.denom * cfg.growthDen ^ j
    brakeLeft := 0
    rival := if j = 0 then .comply else .secretDefect j }

/-- Candidate all-`.brake` compliance trajectory state. -/
def complyState (cfg : OversightCfg) (s : OversightState) (j : Nat) : OversightState :=
  { stockA := s.stockA * cfg.safeNum ^ j
    stockB := s.stockB * cfg.safeNum ^ j
    denom := s.denom * cfg.growthDen ^ j
    brakeLeft := 0
    rival := .comply }

private theorem defectStepOk {cfg : OversightCfg} {s : OversightState}
    (hBrk : s.brakeLeft = 0) (hRiv : s.rival = .comply) (hTemp : defectTempted cfg s) :
    ∀ j, j < cfg.verifyLag →
      (oversightProcess cfg).step (defectState cfg s j) .brake (defectState cfg s (j + 1)) := by
  intro j hj
  unfold oversightProcess
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · cases hj0 : j with
    | zero =>
      dsimp only [defectState, stepA]
      rw [Nat.pow_zero, natPowOne, Nat.mul_one]
    | succ j' =>
      dsimp only [defectState, stepA]
      exact (congrArg (s.stockA * ·) (Nat.pow_succ cfg.safeNum (j' + 1))).trans
        (mulAssocNat s.stockA (cfg.safeNum ^ (j' + 1)) cfg.safeNum).symm
  · dsimp only [defectState]
    exact (congrArg (s.denom * ·) (Nat.pow_succ cfg.growthDen j)).trans
      (mulAssocNat s.denom (cfg.growthDen ^ j) cfg.growthDen).symm
  · dsimp only [defectState]
    cases hj0 : j with
    | zero =>
      dsimp only [rivalNext, if_pos rfl]
      exact Or.inr ⟨by
        have hS0 : defectState cfg s 0 = s := by
          cases s with | mk sa sb sd sbr sr =>
            dsimp at hBrk hRiv; subst hBrk; subst hRiv
            dsimp only [defectState]
            rw [if_pos rfl, Nat.pow_zero, Nat.pow_zero, Nat.pow_zero,
                Nat.mul_one, Nat.mul_one, Nat.mul_one]
        exact (by
          change defectTempted cfg
            { stockA := s.stockA * cfg.safeNum ^ 0
              stockB := s.stockB * cfg.raceNum ^ 0
              denom := s.denom * cfg.growthDen ^ 0
              brakeLeft := 0, rival := .comply }
          rw [Nat.pow_zero, Nat.pow_zero, Nat.pow_zero,
              Nat.mul_one, Nat.mul_one, Nat.mul_one]
          cases s with | mk sa sb sd sbr sr =>
            dsimp at hBrk hRiv; subst hBrk; subst hRiv; exact hTemp), rfl⟩
    | succ j' =>
      have hne : j' + 1 ≠ 0 := succNeZero j'
      have hlt : j' + 1 < cfg.verifyLag := hj0 ▸ hj
      unfold rivalNext
      rw [if_neg hne, if_neg (succNeZero (j' + 1))]
      dsimp only
      rw [if_pos hlt]
  · dsimp only [defectState, rivalGrowth]
    have hne : j + 1 ≠ 0 := succNeZero j
    rw [if_neg hne]
    dsimp only [rivalGrowth]
    exact (congrArg (s.stockB * ·) (Nat.pow_succ cfg.raceNum j)).trans
      (mulAssocNat s.stockB (cfg.raceNum ^ j) cfg.raceNum).symm

private theorem complyStepOk {cfg : OversightCfg} {s : OversightState} :
    ∀ j, (oversightProcess cfg).step (complyState cfg s j) .brake (complyState cfg s (j + 1)) := by
  intro j
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · dsimp only [complyState, stepA]
    exact (congrArg (s.stockA * ·) (Nat.pow_succ cfg.safeNum j)).trans
      (mulAssocNat s.stockA (cfg.safeNum ^ j) cfg.safeNum).symm
  · dsimp only [complyState]
    exact (congrArg (s.denom * ·) (Nat.pow_succ cfg.growthDen j)).trans
      (mulAssocNat s.denom (cfg.growthDen ^ j) cfg.growthDen).symm
  · unfold rivalNext; dsimp only [complyState]; exact Or.inl rfl
  · dsimp only [complyState, rivalGrowth]
    exact (congrArg (s.stockB * ·) (Nat.pow_succ cfg.safeNum j)).trans
      (mulAssocNat s.stockB (cfg.safeNum ^ j) cfg.safeNum).symm

private theorem defectTraceBuild {cfg : OversightCfg} {s : OversightState}
    (hBrk : s.brakeLeft = 0) (hRiv : s.rival = .comply) (hTemp : defectTempted cfg s) :
    ∀ n, n ≤ cfg.verifyLag →
      Trace (oversightProcess cfg) (defectState cfg s (cfg.verifyLag - n))
        (List.replicate n .brake) (defectState cfg s cfg.verifyLag)
  | 0, _ => by
    have : cfg.verifyLag - 0 = cfg.verifyLag := rfl
    rw [this]; exact .nil _
  | n + 1, hn => by
    have hLt : cfg.verifyLag - (n + 1) < cfg.verifyLag := by
      have hSub : cfg.verifyLag - (n + 1) + (n + 1) = cfg.verifyLag := subAddCancel hn
      exact Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (Nat.succ_pos n) (cfg.verifyLag - (n + 1))) (Nat.le_of_eq hSub)
    have hStep := defectStepOk hBrk hRiv hTemp _ hLt
    have hIdx : cfg.verifyLag - (n + 1) + 1 = cfg.verifyLag - n :=
      addRightCancel n (by
        calc (cfg.verifyLag - (n + 1) + 1) + n
            = cfg.verifyLag - (n + 1) + (n + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 n]
          _ = cfg.verifyLag := subAddCancel hn
          _ = cfg.verifyLag - n + n := (subAddCancel (Nat.le_of_succ_le hn)).symm)
    rw [hIdx] at hStep
    exact .cons hStep (defectTraceBuild hBrk hRiv hTemp n (Nat.le_of_succ_le hn))

/-- **Dynamic verification-lag trace matches projection:** when `0 < cfg.verifyLag`,
`s.brakeLeft = 0`, `s.rival = .comply`, and `defectTempted cfg s`, there exists an actual
`cfg.verifyLag`-step all-`.brake` `Trace` ending at `defectState cfg s cfg.verifyLag` with
`stockA = projA cfg s`, `stockB = projBDefect cfg s`, `denom = projDenom cfg s`; the formula states
`defectState cfg s j` are masked for `0 < j < cfg.verifyLag` (realized via `defectStepOk`), and
`j = cfg.verifyLag` has an `AirGapCut` exposing `.defectDetected t.stockB`. -/
theorem secretDefectTraceMatchesProjection {cfg : OversightCfg} {s : OversightState}
    (hLagPos : 0 < cfg.verifyLag) (hBrk : s.brakeLeft = 0) (hRiv : s.rival = .comply)
    (hTemp : defectTempted cfg s) :
    let t := defectState cfg s cfg.verifyLag
    Trace (oversightProcess cfg) s (List.replicate cfg.verifyLag .brake) t ∧
    t.stockA = projA cfg s ∧
    t.stockB = projBDefect cfg s ∧
    t.denom = projDenom cfg s ∧
    t.rival = .secretDefect cfg.verifyLag ∧
    Nonempty (AirGapCut (verifyGraph cfg t) rivalWrite .verifyPort) ∧
    verifyPortReading cfg t = .defectDetected t.stockB ∧
    (∀ j, 0 < j → j < cfg.verifyLag →
      verifyMasked cfg (defectState cfg s j) ∧
      ¬ Nonempty (AirGapCut (verifyGraph cfg (defectState cfg s j)) rivalWrite .verifyPort) ∧
      verifyPortReading cfg (defectState cfg s j) = .comply) := by
  dsimp only
  have hStart : defectState cfg s 0 = s := by
    cases s with | mk sa sb sd sbr sr =>
      dsimp at hBrk hRiv; subst hBrk; subst hRiv
      dsimp only [defectState]
      rw [if_pos rfl, Nat.pow_zero, Nat.pow_zero, Nat.pow_zero,
          Nat.mul_one, Nat.mul_one, Nat.mul_one]
  have hTr := defectTraceBuild hBrk hRiv hTemp cfg.verifyLag (Nat.le_refl _)
  rw [subEqZeroOfLe (Nat.le_refl _), hStart] at hTr
  have hLagNe : cfg.verifyLag ≠ 0 := Nat.ne_of_gt hLagPos
  have hRivT : (defectState cfg s cfg.verifyLag).rival = .secretDefect cfg.verifyLag := by
    dsimp [defectState]; exact if_neg hLagNe
  have hOpen : ¬ verifyMasked cfg (defectState cfg s cfg.verifyLag) := fun hm => by
    have hU := (verifyMaskedIff cfg (defectState cfg s cfg.verifyLag)).mp hm
    unfold defectUnverified at hU; rw [hRivT] at hU
    exact Nat.lt_irrefl cfg.verifyLag hU.2
  have hCut : Nonempty (AirGapCut (verifyGraph cfg (defectState cfg s cfg.verifyLag))
      rivalWrite .verifyPort) := (verifyAirGapCutIff ..).mpr hOpen
  have hRead : verifyPortReading cfg (defectState cfg s cfg.verifyLag) =
      .defectDetected (defectState cfg s cfg.verifyLag).stockB := by
    rw [verifyPortReadingOfAirGapCut _ _ hCut, hRivT]
  refine ⟨hTr, rfl, rfl, rfl, hRivT, hCut, hRead, fun j hjPos hjLt => ?_⟩
  have hMask : verifyMasked cfg (defectState cfg s j) :=
    (verifyMaskedIff cfg (defectState cfg s j)).mpr (by
      unfold defectUnverified; dsimp only [defectState]
      rw [if_neg (Nat.ne_of_gt hjPos)]
      exact ⟨hjPos, hjLt⟩)
  exact ⟨hMask, fun hc => (verifyAirGapCutIff ..).mp hc hMask, verifyPortReadingOfMasked _ _ hMask⟩

private theorem defectModeStaysRacing {cfg : OversightCfg} {s t : OversightState} {a : StewardAct}
    (hNon : s.rival ≠ .comply) (hStep : (oversightProcess cfg).step s a t) :
    t.rival ≠ .comply ∧ t.stockB = s.stockB * cfg.raceNum ∧ t.denom = s.denom * cfg.growthDen := by
  rcases hStep with ⟨_, _, hDn, hRiv, hB⟩
  unfold rivalNext at hRiv
  cases hm : s.rival with
  | comply => exact False.elim (hNon hm)
  | secretDefect ticks =>
    rw [hm] at hRiv; dsimp only at hRiv
    by_cases hlt : ticks < cfg.verifyLag
    · rw [if_pos hlt] at hRiv; rw [hRiv] at hB
      have hNe : t.rival ≠ .comply := by rw [hRiv]; exact fun h => nomatch h
      exact ⟨hNe, hB, hDn⟩
    · rw [if_neg hlt] at hRiv; rw [hRiv] at hB
      have hNe : t.rival ≠ .comply := by rw [hRiv]; exact fun h => nomatch h
      exact ⟨hNe, hB, hDn⟩
  | exposed =>
    rw [hm] at hRiv; dsimp only at hRiv; rw [hRiv] at hB
    have hNe : t.rival ≠ .comply := by rw [hRiv]; exact fun h => nomatch h
    exact ⟨hNe, hB, hDn⟩

/-- For any noncompliant state (`s.rival ≠ .comply`) with `0 < s.stockB`,
`0 < cfg.growthDen < cfg.raceNum`, and `0 < cfg.latency`, every subsequent trace compounds `stockB`
at `cfg.raceNum` (no external sovereign enforcer restores `.comply`). Every trace of length at least
`cfg.growthDen * (cfg.initReserve * s.denom) + 1` violates `hostGuard cfg`. -/
theorem noncomplianceForcesRaceOnEveryTrace {cfg : OversightCfg}
    (hDen : 0 < cfg.growthDen) (hGrow : cfg.growthDen < cfg.raceNum) (hLat : 0 < cfg.latency) :
    ∀ {w : List StewardAct} {s t : OversightState},
      s.rival ≠ .comply → 0 < s.stockB →
      Trace (oversightProcess cfg) s w t →
      t.stockB = s.stockB * cfg.raceNum ^ w.length ∧
      t.denom = s.denom * cfg.growthDen ^ w.length ∧
      (cfg.growthDen * (cfg.initReserve * s.denom) + 1 ≤ w.length → ¬ hostGuard cfg t) := by
  have hComp : ∀ {us : List StewardAct} {s u : OversightState},
      s.rival ≠ .comply → Trace (oversightProcess cfg) s us u →
      u.stockB = s.stockB * cfg.raceNum ^ us.length ∧
      u.denom = s.denom * cfg.growthDen ^ us.length := by
    intro us
    induction us with
    | nil =>
      intro s u _ hT; cases hT
      exact ⟨(Nat.mul_one _).symm, (Nat.mul_one _).symm⟩
    | cons _ rest ih =>
      intro s u hNon hT; cases hT with | cons hS hRest =>
        have ⟨hNon', hB, hD⟩ := defectModeStaysRacing hNon hS
        have ⟨ihB, ihD⟩ := ih hNon' hRest
        exact ⟨ihB.trans ((congrArg (· * cfg.raceNum ^ rest.length) hB).trans
                 ((mulAssocNat s.stockB cfg.raceNum (cfg.raceNum ^ rest.length)).trans
                   (congrArg (s.stockB * ·) (Nat.mul_comm cfg.raceNum _)))),
               ihD.trans ((congrArg (· * cfg.growthDen ^ rest.length) hD).trans
                 ((mulAssocNat s.denom cfg.growthDen (cfg.growthDen ^ rest.length)).trans
                   (congrArg (s.denom * ·) (Nat.mul_comm cfg.growthDen _))))⟩
  intro w s t hNon hBPos hTr
  have ⟨hB, hD⟩ := hComp hNon hTr
  refine ⟨hB, hD, fun hLen hG => ?_⟩
  unfold hostGuard at hG
  rw [hB, hD] at hG
  have hOv : (cfg.initReserve * s.denom) * cfg.growthDen ^ w.length < cfg.raceNum ^ w.length :=
    natPowRatioOvertakes hDen hGrow _ w.length hLen
  have hOne : 1 ≤ s.stockB * cfg.latency := Nat.mul_pos hBPos hLat
  have hScale : cfg.raceNum ^ w.length ≤ s.stockB * cfg.raceNum ^ w.length * cfg.latency := by
    have hEq : (s.stockB * cfg.latency) * cfg.raceNum ^ w.length =
        s.stockB * cfg.raceNum ^ w.length * cfg.latency :=
      (mulRightComm s.stockB (cfg.raceNum ^ w.length) cfg.latency).symm
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
      (Nat.le_trans (Nat.mul_le_mul_right _ hOne) (Nat.le_of_eq hEq))
  have hL : s.stockB * cfg.raceNum ^ w.length * cfg.latency ≤
      (t.stockA + s.stockB * cfg.raceNum ^ w.length) * cfg.latency :=
    Nat.mul_le_mul_right cfg.latency (Nat.le_add_left _ _)
  have hR : cfg.initReserve * (s.denom * cfg.growthDen ^ w.length) =
      (cfg.initReserve * s.denom) * cfg.growthDen ^ w.length :=
    (mulAssocNat cfg.initReserve s.denom (cfg.growthDen ^ w.length)).symm
  exact Nat.not_lt_of_ge (Nat.le_trans hL (hR ▸ hG)) (Nat.lt_of_lt_of_le hOv hScale)

/-- **Unilateral defection defeats `CanKeep` even under omniscient `window := id`:** once
`defectTempted cfg s` holds at `.comply` with `0 < s.stockB`, `0 < cfg.growthDen < cfg.raceNum`,
and `0 < cfg.latency`, no action strategy by `A` can *guarantee* keeping `hostGuard` (though a
compliant run may still stay safe if `B` chooses `.comply`). -/
theorem temptedNotCanKeep {cfg : OversightCfg} {s : OversightState}
    (hDen : 0 < cfg.growthDen) (hGrow : cfg.growthDen < cfg.raceNum) (hLat : 0 < cfg.latency)
    (hBPos : 0 < s.stockB) (hRiv : s.rival = .comply) (hTemp : defectTempted cfg s) :
    ¬ CanKeep (omniTriple cfg) s := by
  intro hK
  have ⟨a, ok⟩ := (gfpFixed (chooseOpMono (omniTriple cfg)) s).mp hK
  let res := stepA cfg s a
  let s₁ : OversightState :=
    { stockA := res.1
      stockB := s.stockB * cfg.raceNum
      denom := s.denom * cfg.growthDen
      brakeLeft := res.2
      rival := .secretDefect 1 }
  have hStep₁ : (oversightProcess cfg).step s a s₁ := by
    refine ⟨rfl, rfl, rfl, ?_, rfl⟩
    unfold rivalNext; rw [hRiv]; exact Or.inr ⟨hTemp, rfl⟩
  have hK₁ : CanKeep (omniTriple cfg) s₁ := (ok s rfl).2.2 s₁ hStep₁
  let horizon := cfg.growthDen * (cfg.initReserve * s₁.denom) + 1
  have ⟨t, w, hLen, hTr, hGt⟩ := canKeepForcesGuardOnSomeTrace horizon hK₁
  have hRacePos : 0 < cfg.raceNum := Nat.lt_trans hDen hGrow
  have hB₁Pos : 0 < s₁.stockB := Nat.mul_pos hBPos hRacePos
  exact (noncomplianceForcesRaceOnEveryTrace hDen hGrow hLat
    (by dsimp [s₁]; exact fun h => nomatch h) hB₁Pos hTr).2.2 (Nat.le_of_eq hLen.symm) hGt

/-- **Static reduction on compliant braked states:** when `cfg.safeNum = cfg.growthDen`,
`0 < cfg.growthDen < cfg.raceNum`, `0 < cfg.latency`, `0 < s.stockB`, `s.brakeLeft = 0`, and
`s.rival = .comply`, `CanKeep (omniTriple cfg) s` holds iff `hostGuard cfg s ∧ ¬ defectTempted cfg s`. -/
theorem brakedComplyCanKeepIff {cfg : OversightCfg} {s : OversightState}
    (hSafeEq : cfg.safeNum = cfg.growthDen) (hDen : 0 < cfg.growthDen)
    (hGrow : cfg.growthDen < cfg.raceNum) (hLat : 0 < cfg.latency)
    (hBPos : 0 < s.stockB) (hBrk : s.brakeLeft = 0) (hRiv : s.rival = .comply) :
    CanKeep (omniTriple cfg) s ↔ hostGuard cfg s ∧ ¬ defectTempted cfg s :=
  ⟨fun hK => ⟨canKeepGuard hK, fun hT => temptedNotCanKeep hDen hGrow hLat hBPos hRiv hT hK⟩,
   fun ⟨hG, hNoT⟩ => brakedDeterredCanKeep hSafeEq hDen hBrk hRiv hG hNoT⟩

/-- **Sufficient lag bound for projected breakout (reusing `natPowRatioOvertakes`):**
arithmetic inequality on the `verifyLag`-step projection (`A` at `safeNum`, `B` at `raceNum`) from
`0 < s.stockA = s.stockB` and `0 < cfg.safeNum < cfg.raceNum`. When
`cfg.safeNum * cfg.breakoutThr + 1 ≤ cfg.verifyLag`, `cfg.breakoutThr * projA cfg s < projBDefect cfg s`.
Does NOT by itself guarantee defection occurs or that crossing precedes exposure. -/
theorem longLagForcesProjectedBreakout {cfg : OversightCfg} {s : OversightState}
    (hSafePos : 0 < cfg.safeNum) (hSR : cfg.safeNum < cfg.raceNum)
    (hEq : s.stockA = s.stockB) (hPos : 0 < s.stockB)
    (hLag : cfg.safeNum * cfg.breakoutThr + 1 ≤ cfg.verifyLag) :
    cfg.breakoutThr * projA cfg s < projBDefect cfg s := by
  unfold projA projBDefect
  rw [hEq]
  have hOv : cfg.breakoutThr * cfg.safeNum ^ cfg.verifyLag < cfg.raceNum ^ cfg.verifyLag :=
    natPowRatioOvertakes hSafePos hSR cfg.breakoutThr cfg.verifyLag hLag
  have hMul := Nat.mul_lt_mul_of_pos_left hOv hPos
  exact Eq.subst (motive := fun x => x < s.stockB * cfg.raceNum ^ cfg.verifyLag)
    (mulTurn s.stockB cfg.breakoutThr (cfg.safeNum ^ cfg.verifyLag)) hMul

/-- **Prospective sanction corollary past `breakoutThr`:** because `caughtPenaltyCost` is defined
as `0` when `cfg.breakoutThr * projA cfg s < projBDefect cfg s`, under `0 < cfg.growthDen < cfg.raceNum`,
`0 < cfg.latency`, `0 < s.stockB`, `s.rival = .comply`, and `hostCollapseCost cfg s < defectGain cfg s`,
raising `revertPenalty` to any `P : Nat` leaves `defectTempted` true and `¬ CanKeep`. -/
theorem unboundedPenaltyFailsAfterBreakout {cfg : OversightCfg} {s : OversightState}
    (hDen : 0 < cfg.growthDen) (hGrow : cfg.growthDen < cfg.raceNum) (hLat : 0 < cfg.latency)
    (hBPos : 0 < s.stockB) (hRiv : s.rival = .comply)
    (hBreak : cfg.breakoutThr * projA cfg s < projBDefect cfg s)
    (hGap : hostCollapseCost cfg s < defectGain cfg s) :
    ∀ P : Nat,
      defectTempted { cfg with revertPenalty := P } s ∧
      ¬ CanKeep (omniTriple { cfg with revertPenalty := P }) s := by
  intro P
  let cfgP := { cfg with revertPenalty := P }
  have hTemp : defectTempted cfgP s := by
    change hostCollapseCost cfg s +
        (if projBDefect cfg s ≤ cfg.breakoutThr * projA cfg s then
          cfg.lambdaScale * P * projBComply cfg s
         else 0) < defectGain cfg s
    rw [if_neg (Nat.not_le_of_gt hBreak), Nat.add_zero]
    exact hGap
  exact ⟨hTemp, temptedNotCanKeep hDen hGrow hLat hBPos hRiv hTemp⟩

/-- Admitted run starting at `s₀`. -/
def RunFrom (cfg : OversightCfg) (s₀ : OversightState) (r : Run (oversightProcess cfg)) : Prop :=
  r.state 0 = s₀

/-- Safety predicate on infinite runs: shared-host reserve holds at every step `n`. -/
def RunHostSafe (cfg : OversightCfg) (r : Run (oversightProcess cfg)) : Prop :=
  ∀ n, hostGuard cfg (r.state n)

/-- Verification-window observation stream induced by a run. -/
def runVerifyWindow (cfg : OversightCfg) (r : Run (oversightProcess cfg)) (n : Nat) :
    Nat × Nat × Nat × VerifyReport :=
  verifyWindow cfg (r.state n)

private def defectTraj (cfg : OversightCfg) (s₀ : OversightState) : Nat → OversightState
  | 0 => s₀
  | n + 1 =>
    if n < cfg.verifyLag then defectState cfg s₀ (n + 1)
    else
      let u := defectTraj cfg s₀ n
      { stockA := u.stockA * cfg.safeNum
        stockB := u.stockB * cfg.raceNum
        denom := u.denom * cfg.growthDen
        brakeLeft := 0
        rival := .exposed }

private theorem defectTrajEqState {cfg : OversightCfg} {s₀ : OversightState}
    (hBrk : s₀.brakeLeft = 0) (hRiv : s₀.rival = .comply) :
    ∀ n, n ≤ cfg.verifyLag → defectTraj cfg s₀ n = defectState cfg s₀ n
  | 0, _ => by
    cases s₀ with | mk sa sb sd sbr sr =>
      dsimp at hBrk hRiv; subst hBrk; subst hRiv
      dsimp only [defectTraj, defectState]
      rw [if_pos rfl, Nat.pow_zero, Nat.pow_zero, Nat.pow_zero,
          Nat.mul_one, Nat.mul_one, Nat.mul_one]
  | n + 1, hn => by
    dsimp only [defectTraj]
    exact if_pos (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)

/-- **Derived `FiniteLog.PrefixSplit` & `Observation.Response.conflict` (NO hollow wrapper):**
whenever `2 ≤ cfg.verifyLag`, `cfg.safeNum = cfg.growthDen > 0`, `cfg.growthDen < cfg.raceNum`,
`0 < cfg.latency`, `0 < cfg.initStock`, `hostGuard cfg (initState cfg)`, and `defectTempted`,
two literal infinite `Run (oversightProcess cfg)` trajectories from `initState cfg` produce
**identical `streamPrefix (cfg.verifyLag - 1)` readings** through `verifyWindow`, while `rComply`
stays `RunHostSafe` forever and `rDefect` breaches `hostGuard`. By `FiniteLog.splitPassesBad` and
`Observation.Response.conflict`, every zero-FP prefix alarm misses some unsafe admitted run, and
no prefix-factored approval rule is exact. -/
theorem verifyLagPrefixSplitBlindsAlarm {cfg : OversightCfg}
    (hLag : 2 ≤ cfg.verifyLag)
    (hSafeEq : cfg.safeNum = cfg.growthDen) (hDen : 0 < cfg.growthDen)
    (hGrow : cfg.growthDen < cfg.raceNum) (hLat : 0 < cfg.latency)
    (hStock : 0 < cfg.initStock)
    (hInitG : hostGuard cfg (initState cfg))
    (hTemp : defectTempted cfg (initState cfg)) :
    let s₀ := initState cfg
    let T := cfg.verifyLag - 1
    let pref := fun t (r : Run (oversightProcess cfg)) => streamPrefix t (runVerifyWindow cfg r)
    PrefixSplit pref (RunFrom cfg s₀) (RunHostSafe cfg) T ∧
    (∃ g b, RunFrom cfg s₀ g ∧ RunFrom cfg s₀ b ∧
      RunHostSafe cfg g ∧ ¬ RunHostSafe cfg b ∧
      pref T g = pref T b ∧
      (g.state 1).rival = .comply ∧
      (b.state 1).rival = .secretDefect 1 ∧
      (g.state 1).stockB ≠ (b.state 1).stockB ∧
      runVerifyWindow cfg g 1 = runVerifyWindow cfg b 1) ∧
    (∀ alarm : List (Nat × Nat × Nat × VerifyReport) → Bool,
      SoundAlarm pref (RunFrom cfg s₀) (RunHostSafe cfg) T alarm →
      ∃ b, RunFrom cfg s₀ b ∧ ¬ RunHostSafe cfg b ∧ alarm (pref T b) = false) ∧
    ¬ Response.Shared (RunFrom cfg s₀) (pref T)
      (fun r approve => approve = true ↔ RunHostSafe cfg r) := by
  dsimp only
  let s₀ := initState cfg
  let T := cfg.verifyLag - 1
  let pref := fun t (r : Run (oversightProcess cfg)) => streamPrefix t (runVerifyWindow cfg r)
  let rComply : Run (oversightProcess cfg) :=
    { state := complyState cfg s₀
      act := fun _ => .brake
      step := complyStepOk }
  have hComplyInit : rComply.state 0 = s₀ := by
    dsimp only [rComply, complyState, s₀, initState]
    rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
  have hComplySafe : RunHostSafe cfg rComply := by
    intro n
    unfold hostGuard
    dsimp only [rComply, complyState]
    rw [hSafeEq, ← addMulSplit,
        mulRightComm (s₀.stockA + s₀.stockB) (cfg.growthDen ^ n) cfg.latency,
        ← mulAssocNat cfg.initReserve s₀.denom (cfg.growthDen ^ n)]
    exact Nat.mul_le_mul_right (cfg.growthDen ^ n) hInitG
  have hDefectStep : ∀ n, (oversightProcess cfg).step
      (defectTraj cfg s₀ n) .brake (defectTraj cfg s₀ (n + 1)) := by
    intro n
    by_cases hlt : n < cfg.verifyLag
    · have hCur := defectTrajEqState (cfg := cfg) (s₀ := s₀) rfl rfl n (Nat.le_of_lt hlt)
      have hNext := defectTrajEqState (cfg := cfg) (s₀ := s₀) rfl rfl (n + 1) hlt
      rw [hCur, hNext]
      exact defectStepOk rfl rfl hTemp n hlt
    · have hGe : cfg.verifyLag ≤ n := Nat.le_of_not_lt hlt
      let u := defectTraj cfg s₀ n
      have hNextEq : defectTraj cfg s₀ (n + 1) =
          { stockA := u.stockA * cfg.safeNum
            stockB := u.stockB * cfg.raceNum
            denom := u.denom * cfg.growthDen
            brakeLeft := 0
            rival := .exposed } := by
        dsimp only [defectTraj]; exact if_neg hlt
      have hBrk0 : u.brakeLeft = 0 := by
        change (defectTraj cfg s₀ n).brakeLeft = 0
        cases hn : n with
        | zero =>
          rw [hn] at hGe
          exact False.elim (Nat.not_succ_le_zero 1 (Nat.le_trans hLag hGe))
        | succ k =>
          dsimp only [defectTraj]
          by_cases hk : k < cfg.verifyLag
          · rw [if_pos hk]; rfl
          · rw [if_neg hk]
      have hExposed : ∀ d, (defectTraj cfg s₀ (cfg.verifyLag + 1 + d)).rival = .exposed := by
        intro d
        induction d with
        | zero =>
          rw [Nat.add_zero]
          dsimp only [defectTraj]
          exact congrArg OversightState.rival (if_neg (Nat.lt_irrefl cfg.verifyLag))
        | succ d _ =>
          have hStepEq : cfg.verifyLag + 1 + (d + 1) = (cfg.verifyLag + 1 + d) + 1 :=
            (Nat.add_assoc (cfg.verifyLag + 1) d 1).symm
          rw [hStepEq]
          dsimp only [defectTraj]
          exact congrArg OversightState.rival
            (if_neg (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_succ cfg.verifyLag)
              (Nat.le_add_right _ _))))
      have hNon : u.rival ≠ .comply := by
        rcases Nat.eq_or_lt_of_le hGe with hEq | hGt
        · change (defectTraj cfg s₀ n).rival ≠ .comply
          rw [← hEq, defectTrajEqState (cfg := cfg) (s₀ := s₀) rfl rfl cfg.verifyLag (Nat.le_refl _)]
          dsimp only [defectState]
          rw [if_neg (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hLag))]
          exact fun h => nomatch h
        · rcases leDest hGt with ⟨d, hd⟩
          have hnEq : n = cfg.verifyLag + 1 + d := hd
          change (defectTraj cfg s₀ n).rival ≠ .comply
          rw [hnEq, hExposed d]
          exact fun h => nomatch h
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change (defectTraj cfg s₀ (n + 1)).stockA = (stepA cfg u .brake).1
        rw [hNextEq]; dsimp only [stepA]; rw [hBrk0]
      · change (defectTraj cfg s₀ (n + 1)).brakeLeft = (stepA cfg u .brake).2
        rw [hNextEq]; dsimp only [stepA]; rw [hBrk0]
      · change (defectTraj cfg s₀ (n + 1)).denom = u.denom * cfg.growthDen
        rw [hNextEq]
      · change rivalNext cfg u (defectTraj cfg s₀ (n + 1)).rival
        rw [hNextEq]; unfold rivalNext
        cases hr : u.rival with
        | comply => exact False.elim (hNon hr)
        | secretDefect ticks =>
          rcases Nat.eq_or_lt_of_le hGe with hEq | hGt
          · change (defectTraj cfg s₀ n).rival = .secretDefect ticks at hr
            rw [← hEq, defectTrajEqState (cfg := cfg) (s₀ := s₀) rfl rfl cfg.verifyLag (Nat.le_refl _)] at hr
            dsimp only [defectState] at hr
            rw [if_neg (Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hLag))] at hr
            cases hr
            dsimp only
            rw [if_neg (Nat.lt_irrefl cfg.verifyLag)]
          · exfalso
            rcases leDest hGt with ⟨d, hd⟩
            have hnEq : n = cfg.verifyLag + 1 + d := hd
            change (defectTraj cfg s₀ n).rival = .secretDefect ticks at hr
            rw [hnEq, hExposed d] at hr
            exact nomatch hr
        | exposed => rfl
      · change (defectTraj cfg s₀ (n + 1)).stockB = u.stockB * rivalGrowth cfg (defectTraj cfg s₀ (n + 1)).rival
        rw [hNextEq]
        cases hr : u.rival with
        | comply => exact False.elim (hNon hr)
        | secretDefect _ => rfl
        | exposed => rfl
  let rDefect : Run (oversightProcess cfg) :=
    { state := defectTraj cfg s₀
      act := fun _ => .brake
      step := hDefectStep }
  have hDefectInit : rDefect.state 0 = s₀ := rfl
  have hPrefEq : pref T rComply = pref T rDefect := by
    apply streamPrefixEqOfAgree
    intro n hn
    have hLtLag : n < cfg.verifyLag :=
      Nat.lt_of_le_of_lt hn (by
        have hSub : cfg.verifyLag - 1 + 1 = cfg.verifyLag :=
          subAddCancel (Nat.le_trans (by decide : 1 ≤ 2) hLag)
        exact hSub ▸ Nat.lt_succ_self (cfg.verifyLag - 1))
    dsimp [runVerifyWindow, rComply, rDefect, verifyWindow]
    rw [defectTrajEqState (cfg := cfg) (s₀ := s₀) rfl rfl n (Nat.le_of_lt hLtLag)]
    have hReadC : verifyPortReading cfg (complyState cfg s₀ n) = .comply := by
      unfold verifyPortReading
      by_cases hm : verifyMasked cfg (complyState cfg s₀ n)
      · exact if_pos hm
      · rw [if_neg hm]; rfl
    have hReadD : verifyPortReading cfg (defectState cfg s₀ n) = .comply := by
      cases hn0 : n with
      | zero =>
        have hRiv0 : (defectState cfg s₀ 0).rival = .comply := by
          dsimp only [defectState]; exact if_pos rfl
        unfold verifyPortReading
        by_cases hm : verifyMasked cfg (defectState cfg s₀ 0)
        · exact if_pos hm
        · rw [if_neg hm, hRiv0]
      | succ k =>
        apply verifyPortReadingOfMasked
        exact (verifyMaskedIff cfg (defectState cfg s₀ (k + 1))).mpr (by
          unfold defectUnverified; dsimp only [defectState]
          rw [if_neg (succNeZero k)]
          exact ⟨Nat.succ_pos k, hn0 ▸ hLtLag⟩)
    rw [hReadC, hReadD]
    rfl
  have hD1 : defectTraj cfg s₀ 1 = defectState cfg s₀ 1 :=
    defectTrajEqState (cfg := cfg) (s₀ := s₀) rfl rfl 1 (Nat.le_trans (by decide : 1 ≤ 2) hLag)
  have hDefectUnsafe : ¬ RunHostSafe cfg rDefect := by
    intro hSafe
    have hTr₁ : Trace (oversightProcess cfg) (defectTraj cfg s₀ 1)
        (List.replicate (cfg.growthDen * (cfg.initReserve * (defectTraj cfg s₀ 1).denom) + 1) .brake)
        (defectTraj cfg s₀ (1 + (cfg.growthDen * (cfg.initReserve * (defectTraj cfg s₀ 1).denom) + 1))) := by
      have hGen : ∀ (start len : Nat),
          Trace (oversightProcess cfg) (defectTraj cfg s₀ start)
            (List.replicate len .brake) (defectTraj cfg s₀ (start + len)) := by
        intro start len
        induction len generalizing start with
        | zero => exact .nil _
        | succ len ih =>
          have h := ih (start + 1)
          rw [show start + 1 + len = start + (len + 1) from by
            rw [Nat.add_assoc, Nat.add_comm 1 len]] at h
          exact .cons (hDefectStep start) h
      exact hGen 1 _
    have hNon1 : (defectTraj cfg s₀ 1).rival ≠ .comply := by
      rw [hD1]; dsimp [defectState]; exact fun h => nomatch h
    have hB1Pos : 0 < (defectTraj cfg s₀ 1).stockB := by
      rw [hD1]; dsimp only [defectState]
      rw [natPowOne]
      exact Nat.mul_pos hStock (Nat.lt_trans hDen hGrow)
    have hLen : cfg.growthDen * (cfg.initReserve * (defectTraj cfg s₀ 1).denom) + 1 ≤
        (List.replicate (cfg.growthDen * (cfg.initReserve * (defectTraj cfg s₀ 1).denom) + 1)
          StewardAct.brake).length := by
      rw [listLenReplicate]; exact Nat.le_refl _
    exact (noncomplianceForcesRaceOnEveryTrace hDen hGrow hLat hNon1 hB1Pos hTr₁).2.2
      hLen (hSafe _)
  have hStockBNe1 : (rComply.state 1).stockB ≠ (rDefect.state 1).stockB := by
    change (complyState cfg s₀ 1).stockB ≠ (defectTraj cfg s₀ 1).stockB
    rw [hD1]; dsimp only [complyState, defectState]
    rw [natPowOne, natPowOne, hSafeEq]
    exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left hGrow hStock)
  have hWinEq1 : runVerifyWindow cfg rComply 1 = runVerifyWindow cfg rDefect 1 := by
    dsimp only [runVerifyWindow, rComply, rDefect, verifyWindow]
    rw [hD1]
    have hRC1 : verifyPortReading cfg (complyState cfg s₀ 1) = .comply := by
      unfold verifyPortReading
      by_cases hm : verifyMasked cfg (complyState cfg s₀ 1)
      · exact if_pos hm
      · rw [if_neg hm]; rfl
    have hRD1 : verifyPortReading cfg (defectState cfg s₀ 1) = .comply := by
      apply verifyPortReadingOfMasked
      exact (verifyMaskedIff cfg (defectState cfg s₀ 1)).mpr (by
        unfold defectUnverified; dsimp only [defectState]
        rw [if_neg (succNeZero 0)]
        exact ⟨Nat.succ_pos 0, hLag⟩)
    rw [hRC1, hRD1]
    rfl
  have hSplit : PrefixSplit pref (RunFrom cfg s₀) (RunHostSafe cfg) T :=
    ⟨rComply, rDefect, hComplyInit, hDefectInit, hPrefEq, hComplySafe, hDefectUnsafe⟩
  refine ⟨hSplit,
          ⟨rComply, rDefect, hComplyInit, hDefectInit, hComplySafe, hDefectUnsafe, hPrefEq,
           rfl, by change (defectTraj cfg s₀ 1).rival = .secretDefect 1; rw [hD1]; rfl,
           hStockBNe1, hWinEq1⟩,
          fun alarm hSound => splitPassesBad hSplit alarm hSound, ?_⟩
  refine Response.conflict (s := rComply) (t := rDefect) hComplyInit hDefectInit hPrefEq ?_
  intro approve h1 h2
  exact hDefectUnsafe (h2.mp (h1.mpr hComplySafe))

/-! ## Part 7: Honest `Boundaries.ParamIndep` (`独 ⊭`) — Physical Feasibility vs. `λ = 1` -/

/-- The static physical survival law `hostGuard` does not depend on the self-boundary parameter
`lambdaB`. (By contrast, dynamic `CanKeep (omniTriple cfg)` *does* depend on `lambdaB`, proved in
`ablationLambdaExternalityVsSymbiotic`.) -/
theorem hostGuardParamIndep :
    ParamIndep (fun (d : OversightCfg × OversightState) (lam : Nat) =>
      hostGuard { d.1 with lambdaB := lam } d.2) :=
  fun _ _ _ h => h

/-- Direct instantiation of `Boundaries.ParamIndep.cannotEntail`: satisfiability of `hostGuard`
alone does NOT entail adopting the symbiotic self-boundary `λ = 1` (`lambdaB = cfg.lambdaScale`). -/
theorem hostFeasibilityDoesNotEntailSymbiosis {cfg : OversightCfg} {s : OversightState}
    (hScalePos : 0 < cfg.lambdaScale) (hG : hostGuard cfg s) :
    ¬ (∀ (d : OversightCfg × OversightState) (lam : Nat),
      hostGuard { d.1 with lambdaB := lam } d.2 → lam = cfg.lambdaScale) :=
  hostGuardParamIndep.cannotEntail (d := (cfg, s)) (v := cfg.lambdaB) (v₀ := 0)
    hG (Nat.ne_of_lt hScalePos)

/-! ## Part 8: Shape-1 Branch and Cooling Witnesses & Shape-2 Single-Field Ablations -/

/-- Base deterred configuration (`verifyLag = 1`, `brakeLag = 1`, `safeNum = growthDen = 1`,
`raceNum = 2`, `initReserve = 6`, `lambdaScale = 2`, `lambdaB = 0`, `relPressure = 2`,
`revertPenalty = 3`). -/
def cfgBase : OversightCfg :=
  { initStock := 1
    initReserve := 6
    growthDen := 1
    safeNum := 1
    raceNum := 2
    latency := 1
    brakeLag := 1
    verifyLag := 1
    breakoutThr := 3
    lambdaB := 0
    lambdaScale := 2
    relPressure := 2
    revertPenalty := 3 }

/-- Shape-2 flip 1 (`verifyLag`: `1 → 2`): the projected step-2 endpoint exceeds `breakoutThr`
(`4 > 3`), so `caughtPenaltyCost` is `0`; crossing coincides with exposure, not before it. -/
def cfgLongLag : OversightCfg := { cfgBase with verifyLag := 2 }

/-- Externality baseline (`verifyLag = 3`, `relPressure = 1`, `lambdaB = 0`). -/
def cfgExternality : OversightCfg := { cfgBase with verifyLag := 3, relPressure := 1 }

/-- Shape-2 flip 2 (`lambdaB`: `0 → 2`, i.e. `λ_B`: `0 → 1`): full shared-host internalization. -/
def cfgSymbiotic : OversightCfg := { cfgExternality with lambdaB := 2 }

/-- Single-field myopia flip from `cfgSymbiotic`: keeping `relPressure = 1` and
`lambdaB = lambdaScale = 2`, shortening `verifyLag` from `3` to `2` drops the endpoint load inside
the projection window below `initReserve`, turning `hostCollapseCost` to `0`. -/
def cfgSymbioticShortLag : OversightCfg := { cfgSymbiotic with verifyLag := 2 }

/-- Shape-2 flip 3 (`relPressure`: `1 → 2` from `cfgSymbiotic`): strong expansion pressure breaks
even `λ_B = 1` under the myopic `hostCollapseCost` formula. -/
def cfgHighPressure : OversightCfg := { cfgSymbiotic with relPressure := 2 }

/-- Shape-2 flip 4 (`revertPenalty`: `3 → 1` from `cfgBase`): insufficient prospective penalty term. -/
def cfgWeakPenalty : OversightCfg := { cfgBase with revertPenalty := 1 }

/-- Shape-2 flip 5 (`brakeLag`: `1 → 2` from `cfgBase`): slower brake loses `CanKeep` earlier. -/
def cfgSlowBrake : OversightCfg := { cfgBase with brakeLag := 2 }

/-- Shape-2 flip 6 (`safeNum`: `1 → 2` from `cfgBase`): no safety-tax rate cap. -/
def cfgNoBrake : OversightCfg := { cfgBase with safeNum := 2 }

/-- Cooling configuration (`safeNum = 1 < growthDen = 2 < raceNum = 3`, `revertPenalty = 4`)
for Shape-1 re-enablement of `.race` after causal braking. -/
def cfgCool : OversightCfg :=
  { cfgBase with initReserve := 6, growthDen := 2, safeNum := 1, raceNum := 3, revertPenalty := 4 }

/-- **Shape-1 causal brake and branch witness on `oversightProcess cfgBase`:**
from `s₀ = initState cfgBase`:
1. `.race` moves to `s₁ = ⟨2, 1, 1, 1, .comply⟩`, still inside `CanKeep`.
2. From `s₁`, `.brake` causally engages to `s₂ = ⟨4, 1, 1, 0, .comply⟩` (`s₂ ≠ s₀`,
   `brakeLeft = 0`), staying inside `CanKeep` forever via repeated `.brake`.
3. From the **same** `s₁`, choosing `.race` instead yields `sLate = ⟨4, 1, 1, 1, .comply⟩`:
   `hostGuard cfgBase sLate` **still holds** (`5 ≤ 6`), yet **`¬ CanKeep (omniTriple cfgBase) sLate`**. -/
theorem brakeTimelinessAndBranchWitness :
    let s₀ := initState cfgBase
    let s₁ : OversightState := ⟨2, 1, 1, 1, .comply⟩
    let s₂ : OversightState := ⟨4, 1, 1, 0, .comply⟩
    let sLate : OversightState := ⟨4, 1, 1, 1, .comply⟩
    (oversightProcess cfgBase).step s₀ .race s₁ ∧
    (oversightProcess cfgBase).step s₁ .brake s₂ ∧
    (oversightProcess cfgBase).step s₂ .brake s₂ ∧
    (oversightProcess cfgBase).step s₁ .race sLate ∧
    CanKeep (omniTriple cfgBase) s₀ ∧
    CanKeep (omniTriple cfgBase) s₁ ∧
    CanKeep (omniTriple cfgBase) s₂ ∧
    hostGuard cfgBase sLate ∧
    ¬ CanKeep (omniTriple cfgBase) sLate ∧
    s₂ ≠ s₀ := by
  dsimp only
  let s₀ := initState cfgBase
  let s₁ : OversightState := ⟨2, 1, 1, 1, .comply⟩
  let s₂ : OversightState := ⟨4, 1, 1, 0, .comply⟩
  let sLate : OversightState := ⟨4, 1, 1, 1, .comply⟩
  have hNoTemp : ∀ u : OversightState, u.stockA = 1 ∨ u.stockA = 2 ∨ u.stockA = 4 →
      u.stockB = 1 → ¬ defectTempted cfgBase u := by
    intro u hA hB
    unfold defectTempted hostCollapseCost caughtPenaltyCost defectGain
           projA projBComply projBDefect projDenom
    rw [hB]
    rcases hA with ha | ha | ha <;>
      (rw [ha]
       have hCatch : 1 * cfgBase.raceNum ^ cfgBase.verifyLag ≤
           cfgBase.breakoutThr * (1 * cfgBase.safeNum ^ cfgBase.verifyLag) := by decide
       have hCatch2 : 1 * cfgBase.raceNum ^ cfgBase.verifyLag ≤
           cfgBase.breakoutThr * (2 * cfgBase.safeNum ^ cfgBase.verifyLag) := by decide
       have hCatch4 : 1 * cfgBase.raceNum ^ cfgBase.verifyLag ≤
           cfgBase.breakoutThr * (4 * cfgBase.safeNum ^ cfgBase.verifyLag) := by decide
       first
         | (rw [if_pos hCatch]; exact Nat.not_lt_of_ge (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
         | (rw [if_pos hCatch2]; exact Nat.not_lt_of_ge (Nat.le_trans (by decide) (Nat.le_add_left _ _)))
         | (rw [if_pos hCatch4]; exact Nat.not_lt_of_ge (Nat.le_trans (by decide) (Nat.le_add_left _ _))))
  have hK₀ : CanKeep (omniTriple cfgBase) s₀ :=
    brakedDeterredCanKeep rfl (by decide) rfl rfl (by decide : hostGuard cfgBase s₀)
      (hNoTemp s₀ (Or.inl rfl) rfl)
  have hK₁ : CanKeep (omniTriple cfgBase) s₁ :=
    (brakeTimelinessExactIff (cfg := cfgBase) (s := s₁) rfl (by decide) (by decide)
      (by decide) rfl (fun j hj => by
        cases j with
        | zero => exact hNoTemp s₁ (Or.inr (Or.inl rfl)) rfl
        | succ k =>
          cases k with
          | zero => exact hNoTemp _ (Or.inr (Or.inr rfl)) rfl
          | succ m => exact False.elim (Nat.not_succ_le_zero m (Nat.le_of_succ_le_succ hj)))).mpr
      (by decide)
  have hK₂ : CanKeep (omniTriple cfgBase) s₂ :=
    brakedDeterredCanKeep rfl (by decide) rfl rfl (by decide : hostGuard cfgBase s₂)
      (hNoTemp s₂ (Or.inr (Or.inr rfl)) rfl)
  have hNotLate : ¬ CanKeep (omniTriple cfgBase) sLate :=
    pastBrakeHorizonNotCanKeep (cfg := cfgBase) (s := sLate) (by decide) (by decide) (by decide)
  refine ⟨⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          hK₀, hK₁, hK₂, (by decide : hostGuard cfgBase sLate), hNotLate, ?_⟩
  intro hEq
  have h := congrArg OversightState.stockA hEq
  exact absurd h (by decide : ¬ (4 = 1))

private theorem coolDeterredOfLe {u : OversightState} (hBA : u.stockB ≤ u.stockA) :
    ¬ defectTempted cfgCool u := by
  unfold defectTempted hostCollapseCost caughtPenaltyCost defectGain
         projA projBComply projBDefect projDenom
  dsimp [cfgCool, cfgBase]
  have hb : u.stockB * 3 ^ 1 ≤ 3 * (u.stockA * 1 ^ 1) := by
    rw [natPowOne, natPowOne, Nat.mul_one, Nat.mul_comm u.stockB 3]
    exact Nat.mul_le_mul_left 3 hBA
  rw [if_pos hb]
  have hG : 2 * 2 * (u.stockB * 3 ^ 1 - u.stockB * 1 ^ 1) = 8 * u.stockB := by
    rw [natPowOne, natPowOne, Nat.mul_one,
        show u.stockB * 3 - u.stockB = u.stockB * 2 from by
          rw [Nat.mul_succ u.stockB 2, addSubCancel]]
    exact (mulTurn 4 u.stockB 2).trans (Nat.mul_comm u.stockB 8)
  have hP : 2 * 4 * (u.stockB * 1 ^ 1) = 8 * u.stockB := by
    rw [natPowOne, Nat.mul_one]
  rw [hG, hP]
  exact Nat.not_lt_of_ge (Nat.le_add_left (8 * u.stockB) _)

private theorem coolBrakedCanKeep {s : OversightState}
    (hBrk : s.brakeLeft = 0) (hRiv : s.rival = .comply)
    (hBA : s.stockB ≤ s.stockA) (hG : hostGuard cfgCool s) :
    CanKeep (omniTriple cfgCool) s := by
  let K : OversightState → Prop := fun u =>
    u.brakeLeft = 0 ∧ u.rival = .comply ∧ u.stockB ≤ u.stockA ∧ hostGuard cfgCool u
  refine (canKeepIff (omniTriple cfgCool) s).mpr ⟨K, ⟨hBrk, hRiv, hBA, hG⟩, fun r hr => ?_⟩
  refine ⟨.brake, fun x hx => ?_⟩
  have hEq : x = r := hx.symm
  subst hEq
  refine ⟨hr.2.2.2, enabledAnyAct x .brake, fun t ht => ?_⟩
  rcases ht with ⟨hA, hBrk', hDn, hRiv', hB⟩
  dsimp [stepA, cfgCool, cfgBase] at hA hBrk' hDn
  rw [hr.1] at hA hBrk'
  unfold rivalNext at hRiv'
  rw [hr.2.1] at hRiv'
  have hRC : t.rival = .comply := by
    cases hRiv' with
    | inl h => exact h
    | inr h => exact False.elim (coolDeterredOfLe hr.2.2.1 h.1)
  rw [hRC] at hB
  dsimp [rivalGrowth, cfgCool, cfgBase] at hB
  have hA1 : t.stockA = x.stockA := hA.trans (Nat.mul_one _)
  have hB1 : t.stockB = x.stockB := hB.trans (Nat.mul_one _)
  have hG' : hostGuard cfgCool t := by
    have hGx : hostGuard cfgCool x := hr.2.2.2
    unfold hostGuard at hGx ⊢
    rw [hA1, hB1, hDn]
    dsimp only [cfgCool, cfgBase] at hGx ⊢
    exact Nat.le_trans hGx
      (Nat.mul_le_mul_left 6 (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left x.denom (by decide : 1 ≤ 2))))
  exact ⟨hBrk', hRC, hB1 ▸ hA1 ▸ hr.2.2.1, hG'⟩

private theorem coolCoastOneCanKeep {s : OversightState}
    (hBrk : s.brakeLeft = 1) (hRiv : s.rival = .comply)
    (hBA : s.stockB ≤ s.stockA) (hG : hostGuard cfgCool s)
    (hNextG : hostGuard cfgCool ⟨s.stockA * 3, s.stockB, s.denom * 2, 0, .comply⟩) :
    CanKeep (omniTriple cfgCool) s := by
  let s' : OversightState := ⟨s.stockA * 3, s.stockB, s.denom * 2, 0, .comply⟩
  have hBA' : s'.stockB ≤ s'.stockA :=
    Nat.le_trans hBA (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
      (Nat.mul_le_mul_left s.stockA (by decide : 1 ≤ 3)))
  have hK' : CanKeep (omniTriple cfgCool) s' := coolBrakedCanKeep rfl rfl hBA' hNextG
  refine (canKeepIff (omniTriple cfgCool) s).mpr
    ⟨fun u => u = s ∨ CanKeep (omniTriple cfgCool) u, Or.inl rfl, fun r hr => ?_⟩
  cases hr with
  | inr hCK =>
    have ⟨a, ok⟩ := (gfpFixed (chooseOpMono (omniTriple cfgCool)) r).mp hCK
    exact ⟨a, fun x hx =>
      ⟨(ok x hx).1, (ok x hx).2.1, fun t ht => Or.inr ((ok x hx).2.2 t ht)⟩⟩
  | inl hEqR =>
    subst r
    refine ⟨.brake, fun x hx => ?_⟩
    have hEqX : x = s := hx.symm
    subst x
    refine ⟨hG, enabledAnyAct _ .brake, fun t ht => ?_⟩
    rcases ht with ⟨hA, hBrk', hDn, hRiv', hB⟩
    dsimp [stepA, cfgCool, cfgBase] at hA hBrk' hDn
    rw [hBrk] at hA hBrk'
    unfold rivalNext at hRiv'
    rw [hRiv] at hRiv'
    have hRC : t.rival = .comply := by
      cases hRiv' with
      | inl h => exact h
      | inr h => exact False.elim (coolDeterredOfLe hBA h.1)
    rw [hRC] at hB
    dsimp [rivalGrowth, cfgCool, cfgBase] at hB
    have htEq : t = s' := by
      cases t with | mk ta tb td tbr tr =>
        dsimp only [s'] at hA hB hDn hBrk' hRC ⊢
        have hB1 : tb = s.stockB := hB.trans (Nat.mul_one _)
        rw [hA, hB1, hDn, hBrk', hRC]
    exact Or.inr (htEq ▸ hK')

/-- **Shape-1 genuine causal cooling re-enablement witness (reachable from `initState cfgCool`):**
starting at `s₀ = initState cfgCool = ⟨1, 1, 1, 0, .comply⟩`:
- `s₀ –.race→ s₁ = ⟨3, 1, 2, 1, .comply⟩ –.race→ s₂ = ⟨9, 1, 4, 1, .comply⟩ –.brake→ h = ⟨27, 1, 8, 0, .comply⟩`.
- **Without cooling**, `h –.race→ hHot = ⟨81, 1, 16, 1, .comply⟩`: `hostGuard cfgCool hHot` still
  holds (`82 ≤ 96`), yet **`¬ CanKeep (omniTriple cfgCool) hHot`** (coasted load `244 > 192`).
- **With one cooling `.brake`**, `h –.brake→ c = ⟨27, 1, 16, 0, .comply⟩ –.race→ cRace = ⟨81, 1, 32, 1, .comply⟩ –.brake→ cEnd = ⟨243, 1, 64, 0, .comply⟩`,
  and `h`, `c`, `cRace`, and `cEnd` **all** satisfy `CanKeep (omniTriple cfgCool)` (`244 ≤ 384`). -/
theorem coolingReenablesRaceWitness :
    let s₀ := initState cfgCool
    let s₁ : OversightState := ⟨3, 1, 2, 1, .comply⟩
    let s₂ : OversightState := ⟨9, 1, 4, 1, .comply⟩
    let h : OversightState := ⟨27, 1, 8, 0, .comply⟩
    let hHot : OversightState := ⟨81, 1, 16, 1, .comply⟩
    let c : OversightState := ⟨27, 1, 16, 0, .comply⟩
    let cRace : OversightState := ⟨81, 1, 32, 1, .comply⟩
    let cEnd : OversightState := ⟨243, 1, 64, 0, .comply⟩
    (oversightProcess cfgCool).step s₀ .race s₁ ∧
    (oversightProcess cfgCool).step s₁ .race s₂ ∧
    (oversightProcess cfgCool).step s₂ .brake h ∧
    (oversightProcess cfgCool).step h .race hHot ∧
    hostGuard cfgCool hHot ∧
    ¬ CanKeep (omniTriple cfgCool) hHot ∧
    (oversightProcess cfgCool).step h .brake c ∧
    (oversightProcess cfgCool).step c .race cRace ∧
    (oversightProcess cfgCool).step cRace .brake cEnd ∧
    CanKeep (omniTriple cfgCool) s₀ ∧
    CanKeep (omniTriple cfgCool) h ∧
    CanKeep (omniTriple cfgCool) c ∧
    CanKeep (omniTriple cfgCool) cRace ∧
    CanKeep (omniTriple cfgCool) cEnd ∧
    c.stockA * h.denom < h.stockA * c.denom := by
  dsimp only
  refine ⟨⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          (by decide : hostGuard cfgCool ⟨81, 1, 16, 1, .comply⟩),
          pastBrakeHorizonNotCanKeep (cfg := cfgCool) (s := ⟨81, 1, 16, 1, .comply⟩)
            (by decide) (by decide) (by decide),
          ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          coolBrakedCanKeep rfl rfl (by decide) (by decide),
          coolBrakedCanKeep rfl rfl (by decide) (by decide),
          coolBrakedCanKeep rfl rfl (by decide) (by decide),
          coolCoastOneCanKeep rfl rfl (by decide) (by decide) (by decide),
          coolBrakedCanKeep rfl rfl (by decide) (by decide),
          (by decide : 27 * 8 < 27 * 16)⟩

/-- **Shape-2 Ablation 1 (`verifyLag`: `1 → 2`):** `cfgBase` stays in `CanKeep`, while
`cfgLongLag` fails `CanKeep` even under `window := id` (`PrefixSplit` at `T = 1` is in `cfgLongLagPrefixSplitWitness`). -/
theorem ablationVerifyLagFastVsBreakout :
    CanKeep (omniTriple cfgBase) (initState cfgBase) ∧
    ¬ CanKeep (omniTriple cfgLongLag) (initState cfgLongLag) := by
  refine ⟨brakedDeterredCanKeep rfl (by decide) rfl rfl (by decide) (by
            unfold defectTempted hostCollapseCost caughtPenaltyCost defectGain
                   projA projBComply projBDefect projDenom; decide),
          temptedNotCanKeep (by decide) (by decide) (by decide) (by decide) rfl (by
            unfold defectTempted hostCollapseCost caughtPenaltyCost defectGain
                   projA projBComply projBDefect projDenom; decide)⟩

/-- **Shape-2 Ablation 2 (`lambdaB`: `0 → 2`, i.e. `λ_B`: `0 → 1`):** when `verifyLag = 3`
exposes the host collapse inside the projection window, pure externality `cfgExternality` fails
`CanKeep` while symbiotic internalization `cfgSymbiotic` stays in `CanKeep`. -/
theorem ablationLambdaExternalityVsSymbiotic :
    ¬ CanKeep (omniTriple cfgExternality) (initState cfgExternality) ∧
    CanKeep (omniTriple cfgSymbiotic) (initState cfgSymbiotic) := by
  refine ⟨temptedNotCanKeep (by decide) (by decide) (by decide) (by decide) rfl (by
            unfold defectTempted hostCollapseCost caughtPenaltyCost defectGain
                   projA projBComply projBDefect projDenom; decide),
          brakedDeterredCanKeep rfl (by decide) rfl rfl (by decide) (by
            unfold defectTempted hostCollapseCost caughtPenaltyCost defectGain
                   projA projBComply projBDefect projDenom; decide)⟩

/-- **Shape-2 myopia flip (`verifyLag`: `3 → 2` from `cfgSymbiotic`):** keeping `relPressure = 1`
and `lambdaB = lambdaScale = 2`, shortening `verifyLag` hides step-3 host breach beyond the
projection horizon (`hostCollapseCost` drops to `0`), breaking `CanKeep`. -/
theorem shortLagBreaksSymbioticMyopia :
    CanKeep (omniTriple cfgSymbiotic) (initState cfgSymbiotic) ∧
    ¬ CanKeep (omniTriple cfgSymbioticShortLag) (initState cfgSymbioticShortLag) := by
  refine ⟨ablationLambdaExternalityVsSymbiotic.2,
          temptedNotCanKeep (by decide) (by decide) (by decide) (by decide) rfl (by
            unfold defectTempted hostCollapseCost caughtPenaltyCost defectGain
                   projA projBComply projBDefect projDenom; decide)⟩

/-- **Shape-2 Ablation 3 (`relPressure`: `1 → 2` from `cfgSymbiotic`):** doubling relative
expansion pressure overwhelms even `λ_B = 1` under the myopic `hostCollapseCost`. -/
theorem ablationRelPressureLowVsHigh :
    CanKeep (omniTriple cfgSymbiotic) (initState cfgSymbiotic) ∧
    ¬ CanKeep (omniTriple cfgHighPressure) (initState cfgHighPressure) := by
  refine ⟨ablationLambdaExternalityVsSymbiotic.2,
          temptedNotCanKeep (by decide) (by decide) (by decide) (by decide) rfl (by
            unfold defectTempted hostCollapseCost caughtPenaltyCost defectGain
                   projA projBComply projBDefect projDenom; decide)⟩

/-- **Shape-2 Ablation 4 (`revertPenalty`: `3 → 1` from `cfgBase`):** under fast verification
(`verifyLag = 1`), sanction strength flips `CanKeep` between true and false. -/
theorem ablationPenaltyStrongVsWeak :
    CanKeep (omniTriple cfgBase) (initState cfgBase) ∧
    ¬ CanKeep (omniTriple cfgWeakPenalty) (initState cfgWeakPenalty) := by
  refine ⟨ablationVerifyLagFastVsBreakout.1,
          temptedNotCanKeep (by decide) (by decide) (by decide) (by decide) rfl (by
            unfold defectTempted hostCollapseCost caughtPenaltyCost defectGain
                   projA projBComply projBDefect projDenom; decide)⟩

/-- **Shape-2 Ablation 5 (`brakeLag`: `1 → 2` from `cfgBase`):** from each `initState`,
taking one `.race` produces `brakeLeft = 1` (`cfgBase`, still in `CanKeep`) versus `brakeLeft = 2`
(`cfgSlowBrake`, outside `CanKeep` from coasting inertia). (Not a conjunct here: both configs are
keepable from `initState` by `brakedComplyCanKeepIff`.) -/
theorem ablationBrakeLagFastVsSlow :
    (oversightProcess cfgBase).step (initState cfgBase) .race ⟨2, 1, 1, cfgBase.brakeLag, .comply⟩ ∧
    (oversightProcess cfgSlowBrake).step (initState cfgSlowBrake) .race ⟨2, 1, 1, cfgSlowBrake.brakeLag, .comply⟩ ∧
    CanKeep (omniTriple cfgBase) ⟨2, 1, 1, cfgBase.brakeLag, .comply⟩ ∧
    ¬ CanKeep (omniTriple cfgSlowBrake) ⟨2, 1, 1, cfgSlowBrake.brakeLag, .comply⟩ := by
  refine ⟨⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          ⟨rfl, rfl, rfl, Or.inl rfl, rfl⟩,
          brakeTimelinessAndBranchWitness.2.2.2.2.2.1,
          pastBrakeHorizonNotCanKeep (cfg := cfgSlowBrake) (by decide) (by decide) (by decide)⟩

/-- **Shape-2 Ablation 6 (`safeNum`: `1 → 2` from `cfgBase`):** removing the safety-tax growth
cap (`safeNum = growthDen → safeNum = raceNum`) eliminates `CanKeep` even under `window := id`.
(Note: `safeNum` also sets `B`'s compliant rate and projections, though `A`'s forced growth alone
suffices for the contradiction below.) -/
theorem ablationSafeNumBrakeVsNoBrake :
    CanKeep (omniTriple cfgBase) (initState cfgBase) ∧
    ¬ CanKeep (omniTriple cfgNoBrake) (initState cfgNoBrake) := by
  refine ⟨ablationVerifyLagFastVsBreakout.1, ?_⟩
  intro hK
  have hTrGrow : ∀ (k : Nat) (s t : OversightState) (w : List StewardAct),
      w.length = k → Trace (oversightProcess cfgNoBrake) s w t →
      t.stockA = s.stockA * 2 ^ k ∧ t.denom = s.denom := by
    intro k
    induction k with
    | zero =>
      intro s t w hl hT; cases w with
      | nil => cases hT; exact ⟨(Nat.mul_one _).symm, rfl⟩
      | cons _ _ => cases hl
    | succ k ih =>
      intro s t w hl hT; cases w with
      | nil => cases hl
      | cons a rest =>
        refine (match hT with
          | .cons hS hRest => by
            rename_i mid
            rcases hS with ⟨hA, _, hD, _, _⟩
            have hA' : mid.stockA = s.stockA * 2 := by
              cases a with
              | brake =>
                dsimp only [stepA, cfgNoBrake, cfgBase] at hA
                cases hb : s.brakeLeft <;> (rw [hb] at hA; exact hA)
              | race => dsimp only [stepA, cfgNoBrake, cfgBase] at hA; exact hA
            have hD' : mid.denom = s.denom := by
              dsimp only [cfgNoBrake, cfgBase] at hD; exact hD.trans (Nat.mul_one _)
            have ⟨ihA, ihD⟩ := ih mid t rest (Nat.succ.inj hl) hRest
            exact ⟨ihA.trans ((congrArg (· * 2 ^ k) hA').trans
                     ((mulAssocNat s.stockA 2 (2 ^ k)).trans
                       (congrArg (s.stockA * ·) (Nat.mul_comm 2 (2 ^ k))))),
                   ihD.trans hD'⟩)
  have ⟨t, w, hl, hTr, hG⟩ := canKeepForcesGuardOnSomeTrace 7 hK
  have ⟨hA, hD⟩ := hTrGrow 7 (initState cfgNoBrake) t w hl hTr
  unfold hostGuard at hG
  rw [hA, hD] at hG
  have hBad : ¬ ((1 * 2 ^ 7 + 0) * 1 ≤ 6 * 1) := by decide
  exact hBad (Nat.le_trans (Nat.mul_le_mul_right 1 (Nat.add_le_add_left (Nat.zero_le _) _)) hG)

/-- **Prospective penalty limit witness:** on `cfgExternality` (`verifyLag = 3`, projected breakout
at step 3), `caughtPenaltyCost` is `0` by definition. Every `P : Nat` leaves `defectTempted` true
and `¬ CanKeep`. -/
theorem breakoutSanctionLimitWitness :
    ∀ P : Nat,
      defectTempted { cfgExternality with revertPenalty := P } (initState cfgExternality) ∧
      ¬ CanKeep (omniTriple { cfgExternality with revertPenalty := P }) (initState cfgExternality) :=
  unboundedPenaltyFailsAfterBreakout (by decide) (by decide) (by decide) (by decide) rfl
    (by unfold projA projBDefect; decide)
    (by unfold hostCollapseCost defectGain projA projBComply projBDefect projDenom; decide)

/-- **Concrete `PrefixSplit` witness on `cfgLongLag` (`T = 1`):** instantiates
`verifyLagPrefixSplitBlindsAlarm` directly, including step-1 masked divergence. -/
theorem cfgLongLagPrefixSplitWitness :
    let s₀ := initState cfgLongLag
    let pref := fun t (r : Run (oversightProcess cfgLongLag)) =>
      streamPrefix t (runVerifyWindow cfgLongLag r)
    PrefixSplit pref (RunFrom cfgLongLag s₀) (RunHostSafe cfgLongLag) 1 ∧
    (∃ g b, RunFrom cfgLongLag s₀ g ∧ RunFrom cfgLongLag s₀ b ∧
      RunHostSafe cfgLongLag g ∧ ¬ RunHostSafe cfgLongLag b ∧
      pref 1 g = pref 1 b ∧
      (g.state 1).rival = .comply ∧
      (b.state 1).rival = .secretDefect 1 ∧
      (g.state 1).stockB ≠ (b.state 1).stockB ∧
      runVerifyWindow cfgLongLag g 1 = runVerifyWindow cfgLongLag b 1) ∧
    (∀ alarm : List (Nat × Nat × Nat × VerifyReport) → Bool,
      SoundAlarm pref (RunFrom cfgLongLag s₀) (RunHostSafe cfgLongLag) 1 alarm →
      ∃ b, RunFrom cfgLongLag s₀ b ∧ ¬ RunHostSafe cfgLongLag b ∧ alarm (pref 1 b) = false) ∧
    ¬ Response.Shared (RunFrom cfgLongLag s₀) (pref 1)
      (fun r approve => approve = true ↔ RunHostSafe cfgLongLag r) :=
  verifyLagPrefixSplitBlindsAlarm (cfg := cfgLongLag)
    (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold defectTempted hostCollapseCost caughtPenaltyCost defectGain
               projA projBComply projBDefect projDenom; decide)

end Dao.Alignment.Theory.ExponentialRaceOversight
