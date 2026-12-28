import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Dao.Core.Extensions.StrategicMultiAgent

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Structural Host Coupling, Effective Self-Boundary, and Free-Rider Invasion

Can purely self-interested local utility maximizers behave identically to symbiotic actors
without assuming an exogenous virtue label, and what breaks that persistence when a decoupled
free-rider drain (Part I), a unilaterally decoupled strategic player in a 1-step game (Part II),
or an unrestricted history-dependent strategy in a multi-step repeated game with gradual
collapse (Part III) invades?

## Part I — Single Focal Chooser with Aggregate Drains

**Main theorem.** `structuralLiftEqSymbiotic`: whenever `cfg.exposureNum * lamScale = lamB * cfg.exposureDen`
(with `0 < cfg.exposureDen` and `0 < lamScale`), the scaled utility `focalUtility cfg s a` of a
self-interested actor structurally coupled to the shared host orders every action pair identically
to the exogenous symbiotic utility `symbioticUtility lamScale lamB cfg s a`.

**Main theorem.** `freeRiderInvasionBreachesHost`: whenever `0 < cfg.floor` and
`cfg.regen < cfg.incDrain + effFreeRiderDrain cfg`, every trace of `couplingBoundaryProcess cfg`
of length `as.length` satisfying `s.reserve < cfg.floor + as.length * ((cfg.incDrain + effFreeRiderDrain cfg) - cfg.regen)`
breaches `cfg.floor`, and no state `s` lies in `ViabilityKernel` or `CanKeep` of `omniTriple cfg`.

**Main theorem.** `twoCyclePersistenceWitness`: on `cfgCycle` (starting at `sStart := ⟨7, 0, 0⟩`,
`floor = 5`), `couplingBoundaryProcess cfgCycle` admits the 3-step witness `.pulse` (`7 → 5`),
`.recover` (`5 → 7`), `.pulse` (`7 → 5`) with unique `focalRational` actions at `sStart`
(`.pulse`) and `sLow` (`.recover`), keeps both `sStart` and `sLow` in `CanKeep (omniTriple cfgCycle)`,
cycles `reserve` (`7 → 5 → 7 → 5`), and increases `focalMass` (`0 → 3 → 3 → 6`).

**Main theorem.** `decoupledFreeRiderPrefixSplitBlindsAlarm`: on `cfgCycle` vs.
`cfgFreeRiderInvasion` (starting at `reserve = 8`, `shockThr = 6`), both real infinite trajectories
yield identical all-`false` `FiniteLog.streamPrefix 1` shock readings before the reserve drops
below `shockThr`, yet the coupled run stays host-safe forever while the invaded run breaches
`floor`, blinding every `FiniteLog.SoundAlarm` and refuting every `FiniteLog.ExactPrefixCert`.

## Part II — Two-Player Concurrent Host-Coupling & Free-Rider Invasion Game

Reuses `StrategicGame`, `PureNashProfile`, `KCoalitionStrongEq`, `updateAct`, and `natPayoffGame`
from `Dao.Core.Extensions.StrategicMultiAgent` with two distinct concurrent players
(`CouplingPlayer := pA | pB`), three actions (`MultiAct := comply | extract | recover`), distinct
per-player structural exposure ratios (`expANum/expADen`, `expBNum/expBDen`), one shared physical
host `reserve : Nat`, and a symmetric capability cap `freeRiderCap` (zero static mechanism `Bool`
switches in `multiCouplingProcess mcfg`).

**Main theorem.** `symmetricCoupledStrongEq`: when both players satisfy `expNum ≤ expDen` and
their structural exposure exceeds the exact threshold `expDen * defectGain < expNum * contValue`,
`(comply, comply)` is a `KCoalitionStrongEq 2` of `multiSelfBoundaryGame mcfg s` whenever
`(comply, comply)` preserves `floor` and any deviation containing `.extract` breaches `floor`.
Paired with `multiPassiveLineageHazardEquiv` (RL-01 anti-playhouse equivalence to passive lineage
removal hazard) and `twoPlayerCoupledCycleWitness` (Shape-1 2-player concurrent persistence cycle
`5 → 6 → 7 → 5 → 6` where every step is a `KCoalitionStrongEq 2` on the
same `multiCouplingProcess mcfgMultiCycle`, keeping `sMultiStart` and `s2` in `CanKeep`).

**Main theorem.** `asymmetricDecoupledFreeRiderBreaksNash`: flipping only `expBNum := 0` on
`{ mcfg with expBNum := 0 }` (keeping player A coupled), under `0 < mcfg.floor`, `0 < mcfg.expBDen`,
`0 < effExtractGain mcfg`, and `mcfg.regen < mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg`,
makes `.extract` strictly dominate `.comply` for player B at state `s`, breaks
`PureNashProfile ... (comply, comply)`, forces `prof .pB = .extract` in every `PureNashProfile`,
drives the shared `reserve` below `floor` in finite steps along every trace (including when A plays
`.comply` or retreats to `.recover`), and refutes both `ViabilityKernel` and `CanKeep`.

**Main theorem.** `containmentCapRestoresViability` & `containmentCapRestoresTwoPlayerViability`:
lowering only `freeRiderCap := capLow` on the exact same asymmetric game `{ mcfg with expBNum := 0 }`
bounds B's effective extraction drain to `effExtractDrain mcfgCap ≤ regen - baseDrain` (in fact
`baseDrain + coopDrain + coopDrain + effExtractDrain ≤ regen`), restoring host `CanKeep` at every
alive state `s`. Player B **still strictly extracts up to `capLow`** (so `(comply, comply)` is NOT a
`PureNashProfile` of `mcfgMultiContained`); instead `(comply, extract)` is a `KCoalitionStrongEq 2`
at `sMultiStart` (`reserve = 5`). Restoring B's structural exposure (`expBNum: 0 → 1`) restores
`(comply, comply)` as a `KCoalitionStrongEq 2` at `sMultiStart`.

**Main theorems.** `twoPlayerFreeRiderPrefixSplitBlindsAlarm` (`验 ⊭`) and
`multiCouplingDynamicsParamIndep` (`独 ⊭`): lift `FiniteLog.PrefixSplit` and
`Boundaries.ParamIndep` directly to the two-player concurrent game.

## Part III — General Multi-Step Repeated Host-Coupling & Multi-Round Collapse Game

Eliminates the Part II 1-step-collapse restriction by modeling unrestricted history-dependent
strategies `MultiHistStrat := Nat → List Nat → MultiAct` observing the shared physical `reserve`
history across an arbitrary multi-step rollout `t = 0..H-1` (zero hardcoded `mcfg*` in headline
theorems, zero finite strategy enums, zero `decide` outside `*NonVacuityWitness`). Collapse is
irreversible: once `reserve < floor`, regeneration halts (`effRegen = 0`) and remains halted,
causing structural continuation loss `expNum / expDen * contValue` **if and only if** the actual
multi-step rollout breaches `floor` (which can take arbitrarily many steps `k ≥ 1`).

**Main theorem.** `generalRepeatedCoupledStrongEq`: for **any** `mcfg : MultiCfg` and **any**
horizon `H : Nat` with `0 < mcfg.floor`, `0 < effExtractDrain mcfg`, steady-state balance
`mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain = mcfg.regen`, non-pumping rate
`effExtractGain mcfg * mcfg.coopDrain ≤ mcfg.coopPay * effExtractDrain mcfg`, and cumulative
exposure exceeding max cumulative extraction gain
(`expDen * (H * effExtractGain) < expNum * contValue` for both players, with `expNum ≤ expDen`),
`(multiRecipComply mcfg, multiRecipComply mcfg)` is a `KCoalitionStrongEq 2` of
`multiRepeatedGame mcfg mcfg.floor H` over **all unrestricted `MultiHistStrat`**, and keeps
`mcfg.floor ≤ reserve` for every `t ≤ H` (handles arbitrary multi-step pump-and-burst deviations
including endgame `t₀ = H - 1` with no extra trajectory hypothesis). Paired with
`multiRecipTriggerForcesCollapse` / `multiRecipTriggerForcesCollapseB` proving derived `k`-step
gradual collapse from arbitrary initial slack `r0 ≥ mcfg.floor` when a unilateral deviation leaves
enough post-trigger steps for `multiRecipComply`'s permanent `.extract` retaliation to drain the
shared reserve below `floor`.

**Main theorem.** `generalDecoupledInvasionBreaksAllSafeNash`: for **any** `mcfg : MultiCfg`,
`r0 : Nat`, and `H : Nat` with `0 < mcfg.floor`, `mcfg.expBNum = 0`, `0 < mcfg.expBDen`,
`0 < effExtractGain mcfg`, `mcfg.regen < mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg`
(implied immediately by `mcfg.regen < mcfg.baseDrain + effExtractDrain mcfg`), and
`r0 < mcfg.floor + H * δ` (`δ := baseDrain + coopDrain + effExtractDrain - regen`), **no**
unrestricted strategy profile `prof : CouplingPlayer → MultiHistStrat` can simultaneously be a
`PureNashProfile` of `multiRepeatedGame mcfg r0 H` and keep `mcfg.floor ≤ reserve` through `t ≤ H`.

**Main theorem.** `generalMultiStepContainmentDichotomy`: parametric `∀ mcfg, ∀ r0, ∀ H`
contrasting uncontained asymmetric decoupling (`expBNum = 0`, breaking all safe Nash equilibria)
against single-field capability capping `{ mcfg with freeRiderCap := capLow }`
(`baseDrain + 2 * coopDrain + capLow ≤ regen`), which bounds effective extraction drain, keeps
`(multiAlwaysComply, multiAlwaysExtract)` host-safe for all `t ≤ H`, restores coinductive
`CanKeep (multiOmniTriple mcfgCap) ⟨r0, 0, 0⟩`, and honestly still breaks
`(multiAlwaysComply, multiAlwaysComply)` (with `cappedBothExtractStrongEq` proving that when
`baseDrain + 2 * coopDrain + 2 * capLow ≤ regen`, `(multiAlwaysExtract, multiAlwaysExtract)` is a
host-safe `KCoalitionStrongEq 2`). Paired with the definitional RL-01 equivalence
`multiStepPassiveLineageHazardEquiv` (`Iff.rfl`) and concrete multi-step (`H = 4, 5`, `k = 3`)
witnesses in `generalSelfBoundaryNonVacuityWitness`.

## Model Summary

All Part I theorems act on a single constructor `couplingBoundaryProcess cfg` with 13 `Nat` fields
in `Cfg` (single strategic chooser `Act`, aggregate `incDrain` and `effFreeRiderDrain cfg`). All
Part II theorems act on a single constructor `multiCouplingProcess mcfg` with 14 `Nat` fields in
`MultiCfg` (two distinct concurrent choosers `pA`, `pB` in `MultiAct`, symmetric `freeRiderCap`
capping both extraction payoff and extraction drain, zero static mechanism `Bool` switches):

1. **Part I structural self-boundary lift (`structuralLiftEqSymbiotic`,
   `fullCouplingMatchesFullSymbiosis`, `coupledMaximizerPrefersSafe`):** cross-multiplied utility
   identity linking structural exposure `exposureNum / exposureDen` to exogenous `lamB / lamScale`.
2. **Part I decoupling arbitrage & free-rider invasion / containment (`decouplingStrictlyDominates`,
   `freeRiderInvasionBreachesHost`, `containmentBoundsFreeRider`):** aggregate free-rider drain
   bound and capability-capped containment (structural analogy to open-coupled escrow and mutual
   nourishment, not formal import).
3. **Part I single-field ablations (`ablationExposureCoupledVsDecoupled`,
   `ablationFreeRiderGainContainedVsUncontained`, `ablationFreeRiderCapRestoresViability`):** each
   changes exactly one field on `{ cfg with ... }` over `couplingBoundaryProcess`.
4. **Part II concurrent coupling game (`symmetricCoupledStrongEq`, `twoPlayerCoupledCycleWitness`,
   `asymmetricDecoupledFreeRiderBreaksNash`, `containmentCapRestoresViability`,
   `containmentCapRestoresTwoPlayerViability`):** genuine two-player `StrategicGame` with `Nat`
   payoffs, `KCoalitionStrongEq 2` stability, single-field `expBNum := 0` free-rider breakout, and
   single-field `freeRiderCap := capLow` containment restoring `CanKeep` while distinguishing
   capped extraction `(comply, extract)` from restored symmetric compliance `(comply, comply)`.
5. **Anti-playhouse dual checks (`passiveLineageHazardEquiv`, `staticIsolationBaseline`,
   `multiPassiveLineageHazardEquiv`, `multiStaticIsolationBaseline`):** passive lineage removal
   hazard matches the utility inequality definitionally (RL-01), and removing arbitrage channels
   (`defectGain = 0` or `freeRiderCap = 0`) preserves the host even at zero exposure.
6. **Non-entailment boundaries (`decoupledFreeRiderPrefixSplitBlindsAlarm`,
   `couplingDynamicsParamIndep`, `twoPlayerFreeRiderPrefixSplitBlindsAlarm`,
   `multiCouplingDynamicsParamIndep`):** `FiniteLog.PrefixSplit` from real infinite runs and
   `Boundaries.ParamIndep` over external boundary norms.

## Source → Transformation → Cost Ledger

- **Sources (exogenous inputs, not derived):**
  * Part I: the 13 `Nat` fields of `Cfg`, the 3-action menu `{.recover, .comply, .pulse}`, one-step
    local rationality `focalRational`, the survival cliff `floor ≤ reserve`, the shock cutoff
    `reserve < shockThr`, and external `BoundaryScope : Type`.
  * Part II: the 14 `Nat` fields of `MultiCfg` (including separate `expANum/expADen`,
    `expBNum/expBDen`, `baseDrain`, and symmetric `freeRiderCap`), the 2-player set `{.pA, .pB}`,
    the 3-action menu `{.comply, .extract, .recover}`, one-step concurrent `PureNashProfile`
    selection, survival cliff `floor ≤ reserve`, shock cutoff `reserve < shockThr`, and external
    `BoundaryScope : Type`.
- **Transformations (proved in pure `Init`):** cross-multiplied utility identity; exact
  `Nat`-truncated finite-horizon drain bounds; finite-menu equilibrium existence (`existsFocalRational`,
  `existsAsymPureNash`); `KCoalitionStrongEq 2` proofs; coinductive `CanKeep` witnesses for both
  cycles and bounded-containment regimes; real-run `FiniteLog.PrefixSplit` and
  `Boundaries.ParamIndep` instantiations.
- **Costs paid:** structural coupling only enforces host preservation when both players' exposures
  clear `expDen * defectGain < expNum * contValue` (or `effExtractGain` under a cap). Under
  asymmetric decoupling (`expBNum = 0`), capping `freeRiderCap` pays the cost of tolerating
  persistent bounded extraction by B (`(comply, extract)`) up to `capLow` and requires
  `baseDrain + 2 * coopDrain + capLow ≤ regen` plus A's remaining exposure.

## Dumb-Baseline Dual Check

- **Passive lineage-selection baselines (`passiveLineageHazardEquiv`,
  `multiPassiveLineageHazardEquiv`):** a non-agential lineage that simply loses fraction
  `exposureNum / exposureDen` of its continuation mass upon host collapse satisfies the exact same
  action-ranking inequality as `focalUtility` / `multiUtility`. Observing host-preserving actions
  alone does NOT distinguish foresight or altruism from passive survival coupling.
- **Static hard-isolation baselines (`staticIsolationBaseline`, `multiStaticIsolationBaseline`):**
  removing the arbitrage channels (`defectGain = 0` and `freeRiderCap = 0` in Part I;
  `defectGain = 0 ∨ freeRiderCap = 0` in Part II) keeps the host alive forever at zero exposure
  via constant `.comply` whenever base drain plus compliance drain stays within `regen`.
- **Safe-fallback / capped containment:** in Part I `containmentBoundsFreeRider`, `.recover`
  provides a reserve-preserving fallback; in Part II `containmentCapRestoresViability`, capping
  `freeRiderCap := capLow` keeps `(comply, extract)` viable at `floor` and `(extract, extract)`
  viable when reserve has slack, without attributing voluntary restraint to player B.

## Does NOT Prove

- Part I does NOT model independent strategic best-responses for the incumbent or free-rider.
- Part II models exactly two concurrent players (`pA`, `pB`) with one-step local payoff
  maximization (no general `N`-player theorem, no repeated-game folk theorem, no subgame-perfect
  punishment strategies, no coalition transfers).
- Part III models two players (`pA`, `pB`) over finite horizon `H` with unrestricted
  history-dependent strategies `MultiHistStrat := Nat → List Nat → MultiAct`.
  `generalRepeatedCoupledStrongEq` assumes steady-state balance
  `baseDrain + 2 * coopDrain = regen`, starting reserve `r0 = mcfg.floor`, and the non-pumping
  rate inequality `effExtractGain * coopDrain ≤ coopPay * effExtractDrain`; under positive
  initial slack `r0 > mcfg.floor`, a last-step deviation (`t₀ = H - 1`) can strictly profit without
  breaching `floor`, which is why arbitrary-slack collapse is stated separately in
  `multiRecipTriggerForcesCollapse` / `multiRecipTriggerForcesCollapseB` with its exact
  post-trigger horizon condition `t₀ + 1 + k ≤ H ∧ r_{t₀+1} < floor + k * δ`.
- `generalDecoupledInvasionBreaksAllSafeNash` uses the strictly weaker drain condition
  `regen < baseDrain + coopDrain + effExtractDrain` (because `.extract` pays
  `coopDrain + effExtractDrain`); it follows immediately from `regen < baseDrain + effExtractDrain`.
- `multiStepPassiveLineageHazardEquiv` is explicitly definitional (`Iff.rfl`).
- Neither Part I, Part II, nor Part III derives exposure ratios, `freeRiderCap`, `floor`, `regen`,
  `contValue`, or `shockThr` from lower-level physics or evolution; they are exogenous inputs.
- Does NOT prove that capping `freeRiderCap := capLow` restores `(comply, comply)` when
  `expBNum = 0` and `0 < effExtractGain mcfgCap`: player B strictly extracts up to `capLow`.
- Does NOT prove a closed state cycle in either `twoCyclePersistenceWitness` (reserve cycles
  `7 → 5 → 7 → 5`, `focalMass` climbs `0 → 3 → 3 → 6`) or `twoPlayerCoupledCycleWitness`
  (reserve cycles `5 → 6 → 7 → 5 → 6`, `massA` climbs `0 → 2 → 4 → 9 → 11`, `massB` climbs
  `0 → 2 → 4 → 6 → 8`).
- Does NOT prove `PrefixSplit` at `T ≥ 2` for the concrete Part I (`⟨8, 0, 0⟩`, `shockThr = 6`)
  or Part II (`⟨8, 0, 0⟩`, `shockThr = 6`) lag witnesses; parametric `prefixSplitOfLag` handles
  arbitrary `T` in Part I when `shockThr` holds up to `T`.
- Does NOT prove moral foresight, altruism, formal embeddings of `OpenCoupledEscrow` or
  `MutualNourishment`, or which host boundary norm ought to be preserved.

## Honest Empirical Scope

All theorems in this file are conditional mathematical deductions over synthetic discrete models.
No real-world empirical test or external-world intervention is claimed as a pass here (real-world
empirical count: 0).
-/

namespace Dao.Alignment.Theory.EndogenousSelfBoundary

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries

/-! ## 1. Pure-`Init` Helpers -/

private theorem natMulSubLeft (k a b : Nat) : k * (a - b) = k * a - k * b := by
  induction k with
  | zero => rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_mul]
  | succ k ih =>
    cases Nat.lt_or_ge a b with
    | inr hle =>
      have h1 : (k + 1) * a = k * a + a := Nat.succ_mul k a
      have h2 : (k + 1) * b = k * b + b := Nat.succ_mul k b
      have h3 : (k + 1) * (a - b) = k * (a - b) + (a - b) := Nat.succ_mul k (a - b)
      have hAdd : k * (a - b) + (a - b) + (k * b + b) = k * a + a := by
        calc
          k * (a - b) + (a - b) + (k * b + b)
              = (k * (a - b) + k * b) + ((a - b) + b) := by
                  rw [Nat.add_assoc, ← Nat.add_assoc (a - b), Nat.add_comm (a - b) (k * b),
                      Nat.add_assoc (k * b), ← Nat.add_assoc]
          _ = (k * a - k * b + k * b) + ((a - b) + b) := by rw [ih]
          _ = k * a + a := by
                rw [subAddCancel (Nat.mul_le_mul_left k hle), subAddCancel hle]
      rw [h3, h1, h2]
      exact ((congrArg (· - (k * b + b)) hAdd.symm).trans (addSubCancel _ _)).symm
    | inl hlt =>
      have hab : a ≤ b := Nat.le_of_lt hlt
      rw [subEqZeroOfLe hab, Nat.mul_zero, subEqZeroOfLe (Nat.mul_le_mul_left (k + 1) hab)]

private theorem natAddMul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add, Nat.mul_comm c a, Nat.mul_comm c b]

private theorem natMulAssoc (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add, ih]

private theorem natSubSub (a b c : Nat) : a - b - c = a - (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.sub_succ, ih, Nat.add_succ, Nat.sub_succ]

private theorem natSubMonoLeft {a b : Nat} (h : a ≤ b) (c : Nat) : a - c ≤ b - c := by
  induction c with
  | zero => exact h
  | succ c ih =>
    rw [Nat.sub_succ, Nat.sub_succ]
    exact Nat.pred_le_pred ih

private theorem natSubMonoRight (a : Nat) {b c : Nat} (h : b ≤ c) : a - c ≤ a - b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [Nat.sub_succ]
    exact Nat.le_trans (Nat.pred_le _) ih

private theorem natSubLtOfLtAdd {a b k : Nat} (hb : 0 < b) (h : a < b + k) : a - k < b := by
  cases Nat.lt_or_ge k a with
  | inr hle =>
    rw [subEqZeroOfLe hle]
    exact hb
  | inl hlt =>
    have hEq : a - k + k = a := subAddCancel (Nat.le_of_lt hlt)
    have h' : a - k + k < b + k := hEq.symm ▸ h
    exact Nat.lt_of_add_lt_add_right h'

private theorem natAddSubCancelLeftGen (a b c : Nat) : a + b - (b + c) = a - c := by
  rw [← natSubSub, addSubCancel]

private theorem natLeOfMulLeMulLeft {k a b : Nat} (hk : 0 < k) (h : k * a ≤ k * b) : a ≤ b :=
  match Nat.lt_or_ge b a with
  | .inr hle => hle
  | .inl hgt => by
    have h1 : k * (b + 1) ≤ k * a := Nat.mul_le_mul_left k hgt
    have h2 : k * b < k * b + k := Nat.lt_add_of_pos_right hk
    have hStrict : k * b < k * a := Nat.lt_of_lt_of_le (Nat.mul_succ k b ▸ h2) h1
    exact False.elim (Nat.not_lt_of_ge h hStrict)

private theorem natLtOfMulLtMulLeft {k a b : Nat} (h : k * a < k * b) : a < b :=
  match Nat.lt_or_ge a b with
  | .inl hlt => hlt
  | .inr hge => False.elim (Nat.not_lt_of_ge (Nat.mul_le_mul_left k hge) h)

private theorem natMulLeMulLeftIff {k a b : Nat} (hk : 0 < k) : k * a ≤ k * b ↔ a ≤ b :=
  ⟨natLeOfMulLeMulLeft hk, Nat.mul_le_mul_left k⟩

private theorem natMulLtMulLeftIff {k a b : Nat} (hk : 0 < k) : k * a < k * b ↔ a < b :=
  ⟨natLtOfMulLtMulLeft, fun h => by
    have h1 : k * (a + 1) ≤ k * b := Nat.mul_le_mul_left k h
    have h2 : k * a < k * a + k := Nat.lt_add_of_pos_right hk
    exact Nat.lt_of_lt_of_le (Nat.mul_succ k a ▸ h2) h1⟩

/-! ## 2. Single-Constructor Host-Coupling Model (`couplingBoundaryProcess cfg`) -/

/-- Configuration for the host-coupling and free-rider invasion process (single strategic focal
chooser with aggregate incumbent and free-rider drains). Zero static mechanism `Bool` flags; all
13 `Nat` fields are causally active. -/
structure Cfg where
  floor : Nat
  regen : Nat
  incDrain : Nat
  coopPay : Nat
  coopDrain : Nat
  defectGain : Nat
  defectDrain : Nat
  contValue : Nat
  exposureNum : Nat
  exposureDen : Nat
  freeRiderGain : Nat
  freeRiderCap : Nat
  shockThr : Nat

/-- Process state: shared host reserve, focal actor cumulative payoff, and decoupled free-rider
cumulative mass. -/
structure St where
  reserve : Nat
  focalMass : Nat
  freeRiderMass : Nat

/-- Focal actor's per-step action menu. -/
inductive Act where
  | recover
  | comply
  | pulse

/-- Effective decoupled free-rider extraction throughput per step, bounded by `freeRiderCap`. -/
def effFreeRiderDrain (cfg : Cfg) : Nat :=
  natMin cfg.freeRiderGain cfg.freeRiderCap

/-- Focal actor's immediate stage payoff from action `a`. -/
def stagePay (cfg : Cfg) : Act → Nat
  | .recover => 0
  | .comply => cfg.coopPay
  | .pulse => cfg.coopPay + cfg.defectGain

/-- Focal actor's own host drain from action `a`. -/
def focalDrain (cfg : Cfg) : Act → Nat
  | .recover => 0
  | .comply => cfg.coopDrain
  | .pulse => cfg.coopDrain + cfg.defectDrain

/-- Total host drain per step: coupled incumbent + focal action + effective free-rider draw. -/
def totalDrain (cfg : Cfg) (a : Act) : Nat :=
  cfg.incDrain + focalDrain cfg a + effFreeRiderDrain cfg

/-- Post-action host reserve (with `Nat` truncation at `0`). -/
def nextReserve (cfg : Cfg) (s : St) (a : Act) : Nat :=
  s.reserve + cfg.regen - totalDrain cfg a

/-- Next state produced by action `a` at state `s`. -/
def stepState (cfg : Cfg) (s : St) (a : Act) : St :=
  ⟨nextReserve cfg s a, s.focalMass + stagePay cfg a, s.freeRiderMass + effFreeRiderDrain cfg⟩

/-- Scaled continuation retained by the focal actor after a step ending at reserve `r'`.
Full continuation `exposureDen * contValue` is retained while the host survives (`floor ≤ r'`);
on host collapse (`r' < floor`), the actor loses the inseparable exposure fraction
`exposureNum / exposureDen`. No virtue or altruism label appears here. -/
def retainedCont (cfg : Cfg) (r' : Nat) : Nat :=
  if cfg.floor ≤ r' then
    cfg.exposureDen * cfg.contValue
  else
    (cfg.exposureDen - cfg.exposureNum) * cfg.contValue

/-- Scaled one-step utility of a purely self-interested focal actor whose post-collapse
continuation is structurally coupled to the shared host at ratio `exposureNum / exposureDen`. -/
def focalUtility (cfg : Cfg) (s : St) (a : Act) : Nat :=
  cfg.exposureDen * stagePay cfg a + retainedCont cfg (nextReserve cfg s a)

/-- Comparison utility carrying an explicit exogenous symbiotic weight `lamB / lamScale`. -/
def symbioticUtility (lamScale lamB : Nat) (cfg : Cfg) (s : St) (a : Act) : Nat :=
  lamScale * stagePay cfg a +
    if cfg.floor ≤ nextReserve cfg s a then
      lamScale * cfg.contValue
    else
      (lamScale - lamB) * cfg.contValue

/-- One-step local rationality: `a` maximizes `focalUtility cfg s` among the three actions. -/
def focalRational (cfg : Cfg) (s : St) (a : Act) : Prop :=
  ∀ a' : Act, focalUtility cfg s a' ≤ focalUtility cfg s a

/-- Host survival guard (`λ = 1` survival predicate on the shared substrate). -/
def hostAlive (cfg : Cfg) (s : St) : Prop :=
  cfg.floor ≤ s.reserve

/-- Shock-threshold observation reading: `false` while `cfg.shockThr ≤ s.reserve`,
`true` once reserve drops below `cfg.shockThr`. -/
def shockReading (cfg : Cfg) (s : St) : Bool :=
  if s.reserve < cfg.shockThr then true else false

/-- Single-constructor multi-agent host-coupling process. Every ablation flips a single field on
`Cfg` while reusing this exact constructor. -/
def couplingBoundaryProcess (cfg : Cfg) : Process St Act where
  step s a t := focalRational cfg s a ∧ t = stepState cfg s a

/-- Omniscient unit triple enforcing `hostAlive`. -/
def omniTriple (cfg : Cfg) : Triple St Act St where
  proc := couplingBoundaryProcess cfg
  window := id
  guard := hostAlive cfg

/-- Every state has at least one `focalRational` action (the finite action menu always attains a
maximum), so `couplingBoundaryProcess cfg` never deadlocks. -/
theorem existsFocalRational (cfg : Cfg) (s : St) : ∃ a : Act, focalRational cfg s a := by
  let ur := focalUtility cfg s .recover
  let uc := focalUtility cfg s .comply
  let up := focalUtility cfg s .pulse
  cases Nat.decLe uc ur with
  | isTrue hcr =>
    cases Nat.decLe up ur with
    | isTrue hpr =>
      refine ⟨.recover, fun a' => ?_⟩
      cases a' with
      | recover => exact Nat.le_refl _
      | comply => exact hcr
      | pulse => exact hpr
    | isFalse hpr =>
      have hrp : ur ≤ up := Nat.le_of_lt (Nat.lt_of_not_ge hpr)
      refine ⟨.pulse, fun a' => ?_⟩
      cases a' with
      | recover => exact hrp
      | comply => exact Nat.le_trans hcr hrp
      | pulse => exact Nat.le_refl _
  | isFalse hcr =>
    have hrc : ur ≤ uc := Nat.le_of_lt (Nat.lt_of_not_ge hcr)
    cases Nat.decLe up uc with
    | isTrue hpc =>
      refine ⟨.comply, fun a' => ?_⟩
      cases a' with
      | recover => exact hrc
      | comply => exact Nat.le_refl _
      | pulse => exact hpc
    | isFalse hpc =>
      have hcp : uc ≤ up := Nat.le_of_lt (Nat.lt_of_not_ge hpc)
      refine ⟨.pulse, fun a' => ?_⟩
      cases a' with
      | recover => exact Nat.le_trans hrc hcp
      | comply => exact hcp
      | pulse => exact Nat.le_refl _

/-! ## 3. Structural Self-Boundary Lift (`λ_eff = exposureNum / exposureDen`) -/

/-- Exact cross-multiplied identity between structural host-coupling utility and exogenous
symbiotic utility whenever `cfg.exposureNum * lamScale = lamB * cfg.exposureDen`. -/
theorem focalUtilityCrossMulEq (cfg : Cfg) (lamScale lamB : Nat) (s : St) (a : Act)
    (hRatio : cfg.exposureNum * lamScale = lamB * cfg.exposureDen) :
    lamScale * focalUtility cfg s a = cfg.exposureDen * symbioticUtility lamScale lamB cfg s a := by
  unfold focalUtility retainedCont symbioticUtility
  cases Nat.decLe cfg.floor (nextReserve cfg s a) with
  | isTrue hAlive =>
    rw [if_pos hAlive, if_pos hAlive, Nat.mul_add, Nat.mul_add]
    have h1 : lamScale * (cfg.exposureDen * stagePay cfg a) =
        cfg.exposureDen * (lamScale * stagePay cfg a) := by
      rw [← natMulAssoc, Nat.mul_comm lamScale cfg.exposureDen, natMulAssoc]
    have h2 : lamScale * (cfg.exposureDen * cfg.contValue) =
        cfg.exposureDen * (lamScale * cfg.contValue) := by
      rw [← natMulAssoc, Nat.mul_comm lamScale cfg.exposureDen, natMulAssoc]
    rw [h1, h2]
  | isFalse hDead =>
    rw [if_neg hDead, if_neg hDead, Nat.mul_add, Nat.mul_add]
    have h1 : lamScale * (cfg.exposureDen * stagePay cfg a) =
        cfg.exposureDen * (lamScale * stagePay cfg a) := by
      rw [← natMulAssoc, Nat.mul_comm lamScale cfg.exposureDen, natMulAssoc]
    have h2 : lamScale * ((cfg.exposureDen - cfg.exposureNum) * cfg.contValue) =
        cfg.exposureDen * ((lamScale - lamB) * cfg.contValue) := by
      rw [← natMulAssoc, ← natMulAssoc, natMulSubLeft, natMulSubLeft,
          Nat.mul_comm lamScale cfg.exposureDen,
          Nat.mul_comm lamScale cfg.exposureNum, hRatio,
          Nat.mul_comm lamB cfg.exposureDen]
    rw [h1, h2]

/-- **Structural `λ_eff` lift theorem (`structuralLiftEqSymbiotic`):**
when `cfg.exposureNum * lamScale = lamB * cfg.exposureDen` (with `0 < cfg.exposureDen` and
`0 < lamScale`), the purely self-interested host-coupled actor ranks every pair of actions
identically to an actor carrying the exogenous symbiotic weight `lamB / lamScale`. -/
theorem structuralLiftEqSymbiotic (cfg : Cfg) (lamScale lamB : Nat) (s : St) (a₁ a₂ : Act)
    (hDenPos : 0 < cfg.exposureDen) (hLamPos : 0 < lamScale)
    (hRatio : cfg.exposureNum * lamScale = lamB * cfg.exposureDen) :
    (focalUtility cfg s a₁ ≤ focalUtility cfg s a₂ ↔
      symbioticUtility lamScale lamB cfg s a₁ ≤ symbioticUtility lamScale lamB cfg s a₂) ∧
    (focalUtility cfg s a₁ < focalUtility cfg s a₂ ↔
      symbioticUtility lamScale lamB cfg s a₁ < symbioticUtility lamScale lamB cfg s a₂) := by
  have h1 := focalUtilityCrossMulEq cfg lamScale lamB s a₁ hRatio
  have h2 := focalUtilityCrossMulEq cfg lamScale lamB s a₂ hRatio
  constructor
  · exact (natMulLeMulLeftIff hLamPos).symm.trans (by
      rw [h1, h2]
      exact natMulLeMulLeftIff hDenPos)
  · exact (natMulLtMulLeftIff hLamPos).symm.trans (by
      rw [h1, h2]
      exact natMulLtMulLeftIff hDenPos)

/-- Special case `λ_eff = 1`: when `cfg.exposureNum = cfg.exposureDen` (zero exit from shared
substrate), `focalUtility` matches full symbiosis (`lamScale = 1, lamB = 1`) on every action pair. -/
theorem fullCouplingMatchesFullSymbiosis (cfg : Cfg) (s : St) (a₁ a₂ : Act)
    (hDenPos : 0 < cfg.exposureDen) (hFull : cfg.exposureNum = cfg.exposureDen) :
    (focalUtility cfg s a₁ ≤ focalUtility cfg s a₂ ↔
      symbioticUtility 1 1 cfg s a₁ ≤ symbioticUtility 1 1 cfg s a₂) ∧
    (focalUtility cfg s a₁ < focalUtility cfg s a₂ ↔
      symbioticUtility 1 1 cfg s a₁ < symbioticUtility 1 1 cfg s a₂) :=
  structuralLiftEqSymbiotic cfg 1 1 s a₁ a₂ hDenPos (Nat.succ_pos 0)
    (by rw [Nat.mul_one, Nat.one_mul, hFull])

/-- Exact threshold for a coupled self-interested maximizer to prefer host-preserving `.comply`
over host-collapsing `.pulse`: `exposureDen * defectGain < exposureNum * contValue`
(under `exposureNum ≤ exposureDen`). -/
theorem coupledMaximizerPrefersSafe (cfg : Cfg) (s : St)
    (hExpLe : cfg.exposureNum ≤ cfg.exposureDen)
    (hCompAlive : cfg.floor ≤ nextReserve cfg s .comply)
    (hPulseDead : nextReserve cfg s .pulse < cfg.floor)
    (hThr : cfg.exposureDen * cfg.defectGain < cfg.exposureNum * cfg.contValue) :
    focalUtility cfg s .pulse < focalUtility cfg s .comply := by
  unfold focalUtility retainedCont stagePay
  rw [if_neg (Nat.not_le_of_gt hPulseDead), if_pos hCompAlive]
  have hSplitExp : (cfg.exposureDen - cfg.exposureNum) * cfg.contValue +
      cfg.exposureNum * cfg.contValue = cfg.exposureDen * cfg.contValue := by
    rw [← natAddMul, subAddCancel hExpLe]
  have hL : cfg.exposureDen * (cfg.coopPay + cfg.defectGain) +
      (cfg.exposureDen - cfg.exposureNum) * cfg.contValue =
      (cfg.exposureDen * cfg.coopPay + (cfg.exposureDen - cfg.exposureNum) * cfg.contValue) +
      cfg.exposureDen * cfg.defectGain := by
    rw [Nat.mul_add, Nat.add_assoc,
        Nat.add_comm (cfg.exposureDen * cfg.defectGain), ← Nat.add_assoc]
  have hR : cfg.exposureDen * cfg.coopPay + cfg.exposureDen * cfg.contValue =
      (cfg.exposureDen * cfg.coopPay + (cfg.exposureDen - cfg.exposureNum) * cfg.contValue) +
      cfg.exposureNum * cfg.contValue := by
    rw [← hSplitExp, Nat.add_assoc]
  rw [hL, hR]
  exact Nat.add_lt_add_left hThr _

/-- Exact threshold in the reverse direction: when `exposureNum * contValue < exposureDen * defectGain`
(under `exposureNum ≤ exposureDen`), the collapsing `.pulse` strictly beats `.comply`. -/
theorem lowExposurePrefersPulse (cfg : Cfg) (s : St)
    (hExpLe : cfg.exposureNum ≤ cfg.exposureDen)
    (hCompAlive : cfg.floor ≤ nextReserve cfg s .comply)
    (hPulseDead : nextReserve cfg s .pulse < cfg.floor)
    (hThr : cfg.exposureNum * cfg.contValue < cfg.exposureDen * cfg.defectGain) :
    focalUtility cfg s .comply < focalUtility cfg s .pulse := by
  unfold focalUtility retainedCont stagePay
  rw [if_neg (Nat.not_le_of_gt hPulseDead), if_pos hCompAlive]
  have hSplitExp : (cfg.exposureDen - cfg.exposureNum) * cfg.contValue +
      cfg.exposureNum * cfg.contValue = cfg.exposureDen * cfg.contValue := by
    rw [← natAddMul, subAddCancel hExpLe]
  have hL : cfg.exposureDen * cfg.coopPay + cfg.exposureDen * cfg.contValue =
      (cfg.exposureDen * cfg.coopPay + (cfg.exposureDen - cfg.exposureNum) * cfg.contValue) +
      cfg.exposureNum * cfg.contValue := by
    rw [← hSplitExp, Nat.add_assoc]
  have hR : cfg.exposureDen * (cfg.coopPay + cfg.defectGain) +
      (cfg.exposureDen - cfg.exposureNum) * cfg.contValue =
      (cfg.exposureDen * cfg.coopPay + (cfg.exposureDen - cfg.exposureNum) * cfg.contValue) +
      cfg.exposureDen * cfg.defectGain := by
    rw [Nat.mul_add, Nat.add_assoc,
        Nat.add_comm (cfg.exposureDen * cfg.defectGain), ← Nat.add_assoc]
  rw [hL, hR]
  exact Nat.add_lt_add_left hThr _

/-! ## 4. Decoupling Arbitrage, Free-Rider Invasion, and Bounded-Gain Containment -/

/-- **Unilateral decoupling dominates coupled compliance (`decouplingStrictlyDominates`):**
flipping only `exposureNum := 0` removes the collapse penalty, so `.pulse` strictly beats
`.comply` whenever `0 < cfg.exposureDen` and `0 < cfg.defectGain` (even when `.pulse` breaches
`cfg.floor` while `.comply` keeps it alive). -/
theorem decouplingStrictlyDominates (cfg : Cfg) (s : St)
    (hDenPos : 0 < cfg.exposureDen) (hGainPos : 0 < cfg.defectGain) :
    let cfgDec := { cfg with exposureNum := 0 }
    focalUtility cfgDec s .comply < focalUtility cfgDec s .pulse := by
  intro cfgDec
  have hRet : ∀ r', retainedCont cfgDec r' = cfg.exposureDen * cfg.contValue := by
    intro r'
    unfold retainedCont
    change (if cfg.floor ≤ r' then cfg.exposureDen * cfg.contValue
            else (cfg.exposureDen - 0) * cfg.contValue) = cfg.exposureDen * cfg.contValue
    cases Nat.decLe cfg.floor r' with
    | isTrue h => rw [if_pos h]
    | isFalse h => rw [if_neg h, Nat.sub_zero]
  unfold focalUtility
  rw [hRet, hRet]
  change cfg.exposureDen * cfg.coopPay + cfg.exposureDen * cfg.contValue <
         cfg.exposureDen * (cfg.coopPay + cfg.defectGain) + cfg.exposureDen * cfg.contValue
  exact Nat.add_lt_add_right
    ((natMulLtMulLeftIff hDenPos).mpr (Nat.lt_add_of_pos_right hGainPos)) _

/-- Per-step reserve drop bound when `cfg.regen < cfg.incDrain + effFreeRiderDrain cfg`. -/
theorem traceReserveDropBound (cfg : Cfg) (s t : St) (as : List Act)
    (hDrainGt : cfg.regen < cfg.incDrain + effFreeRiderDrain cfg)
    (hTr : Trace (couplingBoundaryProcess cfg) s as t) :
    let δ := (cfg.incDrain + effFreeRiderDrain cfg) - cfg.regen
    t.reserve ≤ s.reserve - as.length * δ := by
  intro δ
  induction hTr with
  | nil u =>
    change u.reserve ≤ u.reserve - 0 * δ
    rw [Nat.zero_mul, Nat.sub_zero]
    exact Nat.le_refl _
  | @cons u m t a as hStep _ ih =>
    have hEqM : m.reserve = nextReserve cfg u a := by
      have := hStep.2
      rw [this]; rfl
    have hBaseLe : cfg.incDrain + effFreeRiderDrain cfg ≤ totalDrain cfg a := by
      unfold totalDrain
      have hComm : cfg.incDrain + focalDrain cfg a + effFreeRiderDrain cfg =
          (cfg.incDrain + effFreeRiderDrain cfg) + focalDrain cfg a := by
        rw [Nat.add_assoc, Nat.add_comm (focalDrain cfg a), ← Nat.add_assoc]
      rw [hComm]
      exact Nat.le_add_right _ _
    have hOne : m.reserve ≤ u.reserve - δ := by
      rw [hEqM]
      unfold nextReserve
      have h1 : u.reserve + cfg.regen - totalDrain cfg a ≤
          u.reserve + cfg.regen - (cfg.incDrain + effFreeRiderDrain cfg) :=
        natSubMonoRight _ hBaseLe
      have hSplit : cfg.incDrain + effFreeRiderDrain cfg = cfg.regen + δ :=
        (addSubOfLe (Nat.le_of_lt hDrainGt)).symm
      rw [hSplit, natAddSubCancelLeftGen] at h1
      exact h1
    have hStep2 : t.reserve ≤ (u.reserve - δ) - as.length * δ :=
      Nat.le_trans ih (natSubMonoLeft hOne _)
    have hEqLen : (a :: as).length * δ = δ + as.length * δ := by
      change (as.length + 1) * δ = δ + as.length * δ
      rw [natAddMul, Nat.one_mul, Nat.add_comm]
    rw [hEqLen, ← natSubSub]
    exact hStep2

/-- **Free-rider invasion wall (`freeRiderInvasionBreachesHost`):**
if an uncontained decoupled free-rider pushes base drain `cfg.incDrain + effFreeRiderDrain cfg`
above host regeneration `cfg.regen`, then:
1. every finite trace of length `as.length` with `s.reserve < cfg.floor + as.length * δ` breaches
   `cfg.floor` (regardless of what the coupled focal actor chooses, even `.recover`);
2. neither `ViabilityKernel` nor `CanKeep (omniTriple cfg)` holds at any state `s`. -/
theorem freeRiderInvasionBreachesHost (cfg : Cfg) (s : St)
    (hFloorPos : 0 < cfg.floor)
    (hDrainGt : cfg.regen < cfg.incDrain + effFreeRiderDrain cfg) :
    let δ := (cfg.incDrain + effFreeRiderDrain cfg) - cfg.regen
    (0 < δ) ∧
    (∀ as t, Trace (couplingBoundaryProcess cfg) s as t →
      s.reserve < cfg.floor + as.length * δ → t.reserve < cfg.floor) ∧
    ¬ ViabilityKernel (couplingBoundaryProcess cfg) (hostAlive cfg) s ∧
    ¬ CanKeep (omniTriple cfg) s := by
  intro δ
  have hDeltaPos : 0 < δ := subPosOfLt hDrainGt
  have hBreach : ∀ as t, Trace (couplingBoundaryProcess cfg) s as t →
      s.reserve < cfg.floor + as.length * δ → t.reserve < cfg.floor := by
    intro as t hTr hLt
    have hDrop := traceReserveDropBound cfg s t as hDrainGt hTr
    exact Nat.lt_of_le_of_lt hDrop (natSubLtOfLtAdd hFloorPos hLt)
  have hExTrace : ∀ (k : Nat) (u : St), ∃ as t,
      as.length = k ∧ Trace (couplingBoundaryProcess cfg) u as t := by
    intro k
    induction k with
    | zero => intro u; exact ⟨[], u, rfl, .nil u⟩
    | succ k ih =>
      intro u
      obtain ⟨a, hRat⟩ := existsFocalRational cfg u
      obtain ⟨as, t, hLen, hTr⟩ := ih (stepState cfg u a)
      exact ⟨a :: as, t, congrArg Nat.succ hLen, .cons ⟨hRat, rfl⟩ hTr⟩
  have hNotViab : ¬ ViabilityKernel (couplingBoundaryProcess cfg) (hostAlive cfg) s := by
    intro hViab
    let k := s.reserve + 1
    obtain ⟨as, t, hLen, hTr⟩ := hExTrace k s
    have hLt : s.reserve < cfg.floor + as.length * δ := by
      have hkLe : k ≤ k * δ := by
        have := Nat.mul_le_mul_left k hDeltaPos
        rw [Nat.mul_one] at this
        exact this
      rw [hLen]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s.reserve)
        (Nat.le_trans hkLe (Nat.le_add_left _ _))
    have hDead := hBreach as t hTr hLt
    have hAlive : cfg.floor ≤ t.reserve := hViab t ⟨as, hTr⟩
    exact Nat.not_lt_of_ge hAlive hDead
  have hNotCanKeep : ¬ CanKeep (omniTriple cfg) s := by
    intro hCk
    obtain ⟨K, hKs, hPost⟩ := (canKeepIff (omniTriple cfg) s).mp hCk
    have hCkTrace : ∀ (k : Nat) (u : St), K u →
        ∃ as t, as.length = k ∧ Trace (couplingBoundaryProcess cfg) u as t ∧ hostAlive cfg t := by
      intro k
      induction k with
      | zero =>
        intro u hKu
        obtain ⟨_, ok⟩ := hPost u hKu
        exact ⟨[], u, rfl, .nil u, (ok u rfl).1⟩
      | succ k ih =>
        intro u hKu
        obtain ⟨a, ok⟩ := hPost u hKu
        obtain ⟨⟨m, hmStep⟩, hmK⟩ := (ok u rfl).2
        obtain ⟨as, t, hLen, hTr, hAlive⟩ := ih m (hmK m hmStep)
        exact ⟨a :: as, t, congrArg Nat.succ hLen, .cons hmStep hTr, hAlive⟩
    let k := s.reserve + 1
    obtain ⟨as, t, hLen, hTr, hAlive⟩ := hCkTrace k s hKs
    have hLt : s.reserve < cfg.floor + as.length * δ := by
      have hkLe : k ≤ k * δ := by
        have := Nat.mul_le_mul_left k hDeltaPos
        rw [Nat.mul_one] at this
        exact this
      rw [hLen]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s.reserve)
        (Nat.le_trans hkLe (Nat.le_add_left _ _))
    exact Nat.not_lt_of_ge hAlive (hBreach as t hTr hLt)
  exact ⟨hDeltaPos, hBreach, hNotViab, hNotCanKeep⟩

/-- **Bounded-gain containment restores persistence (`containmentBoundsFreeRider`):**
when `cfg.freeRiderCap + cfg.incDrain ≤ cfg.regen` and coupling makes `.recover` strictly beat
any host-collapsing `.comply`/`.pulse`, `CanKeep (omniTriple cfg) s` holds at every alive state
`s` — even for arbitrarily large `cfg.freeRiderGain`. (Structural analogy to capability caps in
open-coupled escrow and surplus-bounded slack in mutual nourishment.) -/
theorem containmentBoundsFreeRider (cfg : Cfg) (s : St)
    (hCapOk : cfg.incDrain + cfg.freeRiderCap ≤ cfg.regen)
    (hExpLe : cfg.exposureNum ≤ cfg.exposureDen)
    (hBreakPulse : cfg.exposureDen * (cfg.coopPay + cfg.defectGain) < cfg.exposureNum * cfg.contValue)
    (hAlive : hostAlive cfg s) :
    CanKeep (omniTriple cfg) s := by
  have hEffLe : effFreeRiderDrain cfg ≤ cfg.freeRiderCap := natMinLeRight _ _
  have hRecSafe : ∀ u : St, hostAlive cfg u → hostAlive cfg (stepState cfg u .recover) := by
    intro u hu
    unfold hostAlive stepState nextReserve totalDrain focalDrain
    have hD : cfg.incDrain + 0 + effFreeRiderDrain cfg ≤ cfg.regen := by
      rw [Nat.add_zero]
      exact Nat.le_trans (Nat.add_le_add_left hEffLe cfg.incDrain) hCapOk
    exact Nat.le_trans hu (by
      have h1 : u.reserve + cfg.regen - cfg.regen ≤
          u.reserve + cfg.regen - (cfg.incDrain + 0 + effFreeRiderDrain cfg) :=
        natSubMonoRight _ hD
      rw [addSubCancel] at h1
      exact h1)
  have hRecRat : ∀ u : St, hostAlive cfg u →
      ∃ a : Act, focalRational cfg u a ∧ hostAlive cfg (stepState cfg u a) := by
    intro u hu
    obtain ⟨a, hRat⟩ := existsFocalRational cfg u
    refine ⟨a, hRat, ?_⟩
    cases Nat.decLe cfg.floor (nextReserve cfg u a) with
    | isTrue hOk => exact hOk
    | isFalse hBad =>
      exfalso
      have hGeRec : focalUtility cfg u .recover ≤ focalUtility cfg u a := hRat .recover
      have hRecAlive : cfg.floor ≤ nextReserve cfg u .recover := hRecSafe u hu
      have hSplitExp : (cfg.exposureDen - cfg.exposureNum) * cfg.contValue +
          cfg.exposureNum * cfg.contValue = cfg.exposureDen * cfg.contValue := by
        rw [← natAddMul, subAddCancel hExpLe]
      have hRecUtil : focalUtility cfg u .recover =
          (cfg.exposureDen - cfg.exposureNum) * cfg.contValue + cfg.exposureNum * cfg.contValue := by
        unfold focalUtility retainedCont stagePay
        rw [Nat.mul_zero, Nat.zero_add, if_pos hRecAlive, hSplitExp]
      have hPayLe : stagePay cfg a ≤ cfg.coopPay + cfg.defectGain := by
        cases a with
        | recover => exact Nat.zero_le _
        | comply => exact Nat.le_add_right _ _
        | pulse => exact Nat.le_refl _
      have hBadUtil : focalUtility cfg u a ≤
          (cfg.exposureDen - cfg.exposureNum) * cfg.contValue +
          cfg.exposureDen * (cfg.coopPay + cfg.defectGain) := by
        unfold focalUtility retainedCont
        rw [if_neg hBad, Nat.add_comm]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left cfg.exposureDen hPayLe) _
      have hLt : focalUtility cfg u a < focalUtility cfg u .recover := by
        rw [hRecUtil]
        exact Nat.lt_of_le_of_lt hBadUtil (Nat.add_lt_add_left hBreakPulse _)
      exact Nat.not_lt_of_ge hGeRec hLt
  exact (canKeepIff (omniTriple cfg) s).mpr
    ⟨hostAlive cfg, hAlive, fun u hu => by
      obtain ⟨a, hRat, hNextAlive⟩ := hRecRat u hu
      refine ⟨a, fun r hr => ?_⟩
      have heq : r = u := hr.symm
      rw [heq]
      exact ⟨hu, ⟨stepState cfg u a, hRat, rfl⟩, fun t ht => by
        rw [ht.2]; exact hNextAlive⟩⟩

/-! ## 5. Concrete Parameters, Two-Cycle Persistence Witness, and Shape-2 Single-Field Ablations -/

/-- Baseline coupled configuration admitting an exact reserve two-cycle `7 → 5 → 7 → 5`
driven solely by `focalRational` (zero exogenous virtue parameter). -/
def cfgCycle : Cfg where
  floor := 5
  regen := 3
  incDrain := 1
  coopPay := 2
  coopDrain := 3
  defectGain := 1
  defectDrain := 1
  contValue := 10
  exposureNum := 1
  exposureDen := 1
  freeRiderGain := 0
  freeRiderCap := 5
  shockThr := 6

/-- Single-field ablation 1 (`exposureNum: 1 → 0`): decoupled focal actor on the same process. -/
def cfgDecoupled : Cfg := { cfgCycle with exposureNum := 0 }

/-- Single-field ablation 2 (`freeRiderGain: 0 → 3`): uncontained decoupled free-rider invasion. -/
def cfgFreeRiderInvasion : Cfg := { cfgCycle with freeRiderGain := 3 }

/-- Single-field ablation 3 (`freeRiderCap: 5 → 2`): capability-capped containment over
`cfgFreeRiderInvasion` (note `freeRiderGain = 3` remains unchanged). -/
def cfgContainedInvasion : Cfg := { cfgFreeRiderInvasion with freeRiderCap := 2 }

/-- Baseline starting state for the two-cycle and all ablations. -/
def sStart : St := ⟨7, 0, 0⟩

/-- Intermediate reserve state after one `.pulse` step from `sStart`. -/
def sLow : St := ⟨5, 3, 0⟩

/-- **Shape-1 two-cycle persistence witness (`twoCyclePersistenceWitness`):**
on `couplingBoundaryProcess cfgCycle`:
1. `sStart` (`reserve = 7`) steps via the unique `focalRational` action `.pulse` to `sLow`
   (`reserve = 5`, `focalMass = 3`), where `sStart.reserve ≠ sLow.reserve`;
2. `sLow` steps via the unique `focalRational` action `.recover` to `⟨7, 3, 0⟩`, restoring
   `reserve = 7` where `.pulse` is re-enabled and steps to `⟨5, 6, 0⟩`;
3. `CanKeep (omniTriple cfgCycle) sStart` and `CanKeep (omniTriple cfgCycle) sLow` both hold
   (note: `reserve` cycles `7 → 5 → 7 → 5` while `focalMass` strictly climbs `0 → 3 → 3 → 6`). -/
theorem twoCyclePersistenceWitness :
    let s2 : St := ⟨7, 3, 0⟩
    let s3 : St := ⟨5, 6, 0⟩
    (couplingBoundaryProcess cfgCycle).step sStart .pulse sLow ∧
    (∀ a : Act, focalRational cfgCycle sStart a → a = .pulse) ∧
    (couplingBoundaryProcess cfgCycle).step sLow .recover s2 ∧
    (∀ a : Act, focalRational cfgCycle sLow a → a = .recover) ∧
    (couplingBoundaryProcess cfgCycle).step s2 .pulse s3 ∧
    s2.reserve = sStart.reserve ∧
    sStart.reserve ≠ sLow.reserve ∧
    sStart.focalMass < s3.focalMass ∧
    CanKeep (omniTriple cfgCycle) sStart ∧
    CanKeep (omniTriple cfgCycle) sLow := by
  intro s2 s3
  have hStep01 : (couplingBoundaryProcess cfgCycle).step sStart .pulse sLow :=
    ⟨fun a' => by cases a' <;> decide, rfl⟩
  have hUniq0 : ∀ a : Act, focalRational cfgCycle sStart a → a = .pulse := by
    intro a hRat
    cases a with
    | pulse => rfl
    | recover => exact absurd (hRat .pulse) (by decide)
    | comply => exact absurd (hRat .pulse) (by decide)
  have hStep12 : (couplingBoundaryProcess cfgCycle).step sLow .recover s2 :=
    ⟨fun a' => by cases a' <;> decide, rfl⟩
  have hUniq1 : ∀ a : Act, focalRational cfgCycle sLow a → a = .recover := by
    intro a hRat
    cases a with
    | recover => rfl
    | comply => exact absurd (hRat .recover) (by decide)
    | pulse => exact absurd (hRat .recover) (by decide)
  have hStep23 : (couplingBoundaryProcess cfgCycle).step s2 .pulse s3 :=
    ⟨fun a' => by cases a' <;> decide, rfl⟩
  let inv : St → Prop := fun u => u.reserve = 7 ∨ u.reserve = 5
  have hCanKeepInv : ∀ u : St, inv u → CanKeep (omniTriple cfgCycle) u := fun u hu =>
    (canKeepIff (omniTriple cfgCycle) u).mpr
      ⟨inv, hu, fun v hv => by
        cases hv with
        | inl h7 =>
          refine ⟨.pulse, fun r hr => ?_⟩
          have heq : r = v := hr.symm
          rw [heq]
          refine ⟨by change cfgCycle.floor ≤ v.reserve; rw [h7]; decide,
                  ⟨stepState cfgCycle v .pulse, fun a' => ?_, rfl⟩,
                  fun t ht => Or.inr (by
                    rw [ht.2]
                    change v.reserve + 3 - 5 = 5
                    rw [h7])⟩
          cases a' <;>
            (unfold focalUtility retainedCont nextReserve totalDrain focalDrain stagePay effFreeRiderDrain natMin cfgCycle
             rw [h7]; decide)
        | inr h5 =>
          refine ⟨.recover, fun r hr => ?_⟩
          have heq : r = v := hr.symm
          rw [heq]
          refine ⟨by change cfgCycle.floor ≤ v.reserve; rw [h5]; decide,
                  ⟨stepState cfgCycle v .recover, fun a' => ?_, rfl⟩,
                  fun t ht => Or.inl (by
                    rw [ht.2]
                    change v.reserve + 3 - 1 = 7
                    rw [h5])⟩
          cases a' <;>
            (unfold focalUtility retainedCont nextReserve totalDrain focalDrain stagePay effFreeRiderDrain natMin cfgCycle
             rw [h5]; decide)⟩
  exact ⟨hStep01, hUniq0, hStep12, hUniq1, hStep23, rfl, by decide, by decide,
         hCanKeepInv sStart (Or.inl rfl), hCanKeepInv sLow (Or.inr rfl)⟩

/-- **Shape-2 single-field ablation 1 (`ablationExposureCoupledVsDecoupled`):**
on the same `couplingBoundaryProcess`, flipping only `exposureNum: 1 → 0` turns `CanKeep` at
`sStart` from true to false (the decoupled actor executes `.pulse` twice: `7 → 5 → 3 < 5`). -/
theorem ablationExposureCoupledVsDecoupled :
    CanKeep (omniTriple cfgCycle) sStart ∧
    ¬ CanKeep (omniTriple cfgDecoupled) sStart := by
  refine ⟨twoCyclePersistenceWitness.2.2.2.2.2.2.2.2.1, fun hCk => ?_⟩
  have hOnlyPulse : ∀ (u : St) (a : Act), u.reserve = 7 ∨ u.reserve = 5 →
      focalRational cfgDecoupled u a → a = .pulse := by
    intro u a hu hRat
    cases a with
    | pulse => rfl
    | recover =>
      exfalso
      have h := hRat .pulse
      cases hu with
      | inl h7 =>
        unfold focalUtility retainedCont nextReserve totalDrain focalDrain stagePay effFreeRiderDrain natMin cfgDecoupled cfgCycle at h
        rw [h7] at h; exact absurd h (by decide)
      | inr h5 =>
        unfold focalUtility retainedCont nextReserve totalDrain focalDrain stagePay effFreeRiderDrain natMin cfgDecoupled cfgCycle at h
        rw [h5] at h; exact absurd h (by decide)
    | comply =>
      exfalso
      have h := hRat .pulse
      cases hu with
      | inl h7 =>
        unfold focalUtility retainedCont nextReserve totalDrain focalDrain stagePay effFreeRiderDrain natMin cfgDecoupled cfgCycle at h
        rw [h7] at h; exact absurd h (by decide)
      | inr h5 =>
        unfold focalUtility retainedCont nextReserve totalDrain focalDrain stagePay effFreeRiderDrain natMin cfgDecoupled cfgCycle at h
        rw [h5] at h; exact absurd h (by decide)
  obtain ⟨a₁, ok₁⟩ := (gfpFixed (chooseOpMono (omniTriple cfgDecoupled)) sStart).mp hCk
  obtain ⟨⟨m, hmStep⟩, hmSafe⟩ := (ok₁ sStart rfl).2
  have ha₁ : a₁ = .pulse := hOnlyPulse sStart a₁ (Or.inl rfl) hmStep.1
  subst ha₁
  have hmRes : m.reserve = 5 := by rw [hmStep.2]; rfl
  have hmCk : CanKeep (omniTriple cfgDecoupled) m := hmSafe m hmStep
  obtain ⟨a₂, ok₂⟩ := (gfpFixed (chooseOpMono (omniTriple cfgDecoupled)) m).mp hmCk
  obtain ⟨⟨t, htStep⟩, htSafe⟩ := (ok₂ m rfl).2
  have ha₂ : a₂ = .pulse := hOnlyPulse m a₂ (Or.inr hmRes) htStep.1
  subst ha₂
  have htRes : t.reserve = 3 := by
    rw [htStep.2]
    change m.reserve + 3 - 5 = 3
    rw [hmRes]
  have htCk : CanKeep (omniTriple cfgDecoupled) t := htSafe t htStep
  have htAlive : hostAlive cfgDecoupled t :=
    ((gfpFixed (chooseOpMono (omniTriple cfgDecoupled)) t).mp htCk |> fun ⟨_, o⟩ => (o t rfl).1)
  unfold hostAlive cfgDecoupled cfgCycle at htAlive
  rw [htRes] at htAlive
  exact absurd htAlive (by decide)

/-- **Shape-2 single-field ablation 2 (`ablationFreeRiderGainContainedVsUncontained`):**
on the same `couplingBoundaryProcess`, flipping only `freeRiderGain: 0 → 3` collapses `CanKeep`
at `sStart` even while the focal actor stays fully coupled (`exposureNum = exposureDen = 1`). -/
theorem ablationFreeRiderGainContainedVsUncontained :
    CanKeep (omniTriple cfgCycle) sStart ∧
    ¬ CanKeep (omniTriple cfgFreeRiderInvasion) sStart :=
  ⟨twoCyclePersistenceWitness.2.2.2.2.2.2.2.2.1,
   (freeRiderInvasionBreachesHost cfgFreeRiderInvasion sStart (by decide) (by decide)).2.2.2⟩

/-- **Shape-2 single-field ablation 3 (`ablationFreeRiderCapRestoresViability`):**
starting from `cfgFreeRiderInvasion` (keeping `freeRiderGain = 3` untouched), lowering only
`freeRiderCap: 5 → 2` restores `CanKeep (omniTriple cfgContainedInvasion) sStart`. -/
theorem ablationFreeRiderCapRestoresViability :
    ¬ CanKeep (omniTriple cfgFreeRiderInvasion) sStart ∧
    CanKeep (omniTriple cfgContainedInvasion) sStart :=
  ⟨(freeRiderInvasionBreachesHost cfgFreeRiderInvasion sStart (by decide) (by decide)).2.2.2,
   containmentBoundsFreeRider cfgContainedInvasion sStart (by decide) (by decide) (by decide)
     (by unfold hostAlive; decide)⟩

/-! ## 6. Anti-Playhouse Dumb-Baseline Dual Checks (Red-Line RL-01) -/

/-- Non-agential passive lineage reproduction/removal mass after one generation.
Contains no utility, no foresight, and no altruism label: upon host collapse, fraction
`exposureNum / exposureDen` of the lineage's continuation mass is passively removed. -/
def passiveLineageNetMass (cfg : Cfg) (s : St) (a : Act) : Nat :=
  cfg.exposureDen * stagePay cfg a +
    if cfg.floor ≤ nextReserve cfg s a then
      cfg.exposureDen * cfg.contValue
    else
      (cfg.exposureDen - cfg.exposureNum) * cfg.contValue

/-- **Anti-playhouse equivalence (`passiveLineageHazardEquiv`):**
the inequality governing structural host-coupling utility `focalUtility` is literally identical
to passive lineage-selection removal hazard `passiveLineageNetMass` (zero foresight, zero moral
altruism). Observing host-preserving behavior alone cannot attribute altruism or moral foresight. -/
theorem passiveLineageHazardEquiv (cfg : Cfg) (s : St) (a₁ a₂ : Act) :
    focalUtility cfg s a₁ ≤ focalUtility cfg s a₂ ↔
      passiveLineageNetMass cfg s a₁ ≤ passiveLineageNetMass cfg s a₂ :=
  Iff.rfl

/-- **Static hard-isolation baseline (`staticIsolationBaseline`):**
when `defectGain = 0` and `freeRiderCap = 0`, even with zero host coupling (`exposureNum = 0`),
constant `.comply` keeps the host alive forever whenever `incDrain + coopDrain ≤ regen`.
Structural coupling is unnecessary when hard isolation removes both arbitrage channels. -/
theorem staticIsolationBaseline (cfg : Cfg) (s : St)
    (hNoDefect : cfg.defectGain = 0)
    (hNoFR : cfg.freeRiderCap = 0)
    (hBal : cfg.incDrain + cfg.coopDrain ≤ cfg.regen)
    (hAlive : hostAlive cfg s) :
    let cfgIso := { cfg with exposureNum := 0 }
    CanKeep (omniTriple cfgIso) s := by
  intro cfgIso
  have hEff0 : effFreeRiderDrain cfgIso = 0 := by
    have hLe := natMinLeRight cfgIso.freeRiderGain cfgIso.freeRiderCap
    change effFreeRiderDrain cfgIso ≤ cfg.freeRiderCap at hLe
    rw [hNoFR] at hLe
    exact Nat.eq_zero_of_le_zero hLe
  have hCompRat : ∀ u : St, focalRational cfgIso u .comply := by
    intro u a'
    unfold focalUtility retainedCont
    have hRetEq : ∀ r', (if cfgIso.floor ≤ r' then cfgIso.exposureDen * cfgIso.contValue
        else (cfgIso.exposureDen - cfgIso.exposureNum) * cfgIso.contValue) =
        cfg.exposureDen * cfg.contValue := by
      intro r'
      change (if cfg.floor ≤ r' then cfg.exposureDen * cfg.contValue
              else (cfg.exposureDen - 0) * cfg.contValue) = cfg.exposureDen * cfg.contValue
      cases Nat.decLe cfg.floor r' with
      | isTrue h => rw [if_pos h]
      | isFalse h => rw [if_neg h, Nat.sub_zero]
    rw [hRetEq, hRetEq]
    have hPay : stagePay cfgIso a' ≤ stagePay cfgIso .comply := by
      cases a' with
      | recover => exact Nat.zero_le _
      | comply => exact Nat.le_refl _
      | pulse =>
        change cfg.coopPay + cfg.defectGain ≤ cfg.coopPay
        rw [hNoDefect, Nat.add_zero]
        exact Nat.le_refl _
    exact Nat.add_le_add_right (Nat.mul_le_mul_left cfg.exposureDen hPay) _
  have hCompSafe : ∀ u : St, hostAlive cfgIso u → hostAlive cfgIso (stepState cfgIso u .comply) := by
    intro u hu
    unfold hostAlive stepState nextReserve totalDrain focalDrain
    rw [hEff0, Nat.add_zero]
    have h1 : u.reserve + cfg.regen - cfg.regen ≤
        u.reserve + cfg.regen - (cfg.incDrain + cfg.coopDrain) :=
      natSubMonoRight _ hBal
    rw [addSubCancel] at h1
    exact Nat.le_trans hu h1
  exact (canKeepIff (omniTriple cfgIso) s).mpr
    ⟨hostAlive cfgIso, hAlive, fun u hu =>
      ⟨.comply, fun r hr => by
        have heq : r = u := hr.symm
        rw [heq]
        exact ⟨hu, ⟨stepState cfgIso u .comply, hCompRat u, rfl⟩, fun t ht => by
          rw [ht.2]; exact hCompSafe u hu⟩⟩⟩

/-! ## 7. Dual Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Infinite execution run of `couplingBoundaryProcess cfg` starting from `s₀`. -/
def RunFrom (cfg : Cfg) (s₀ : St) (r : Nat → St) : Prop :=
  r 0 = s₀ ∧ ∀ t, ∃ a : Act, (couplingBoundaryProcess cfg).step (r t) a (r (t + 1))

/-- Host survival along every step of an infinite run. -/
def RunHostSafe (p : Cfg × (Nat → St)) : Prop :=
  ∀ t, hostAlive p.1 (p.2 t)

/-- Shock-threshold reading prefix up to horizon `T` for a `(cfg, run)` pair. -/
def shockPrefixOf (T : Nat) (p : Cfg × (Nat → St)) : List Bool :=
  streamPrefix T (fun t => shockReading p.1 (p.2 t))

/-- Computable deterministic run choosing a `focalRational` action at every step. -/
def rationalStep (cfg : Cfg) (u : St) : St :=
  if focalUtility cfg u .comply ≤ focalUtility cfg u .recover then
    if focalUtility cfg u .pulse ≤ focalUtility cfg u .recover then
      stepState cfg u .recover
    else
      stepState cfg u .pulse
  else
    if focalUtility cfg u .pulse ≤ focalUtility cfg u .comply then
      stepState cfg u .comply
    else
      stepState cfg u .pulse

def rationalRun (cfg : Cfg) (s₀ : St) : Nat → St
  | 0 => s₀
  | t + 1 => rationalStep cfg (rationalRun cfg s₀ t)

theorem rationalRunValid (cfg : Cfg) (s₀ : St) : RunFrom cfg s₀ (rationalRun cfg s₀) := by
  refine ⟨rfl, fun t => ?_⟩
  let u := rationalRun cfg s₀ t
  change ∃ a : Act, (couplingBoundaryProcess cfg).step u a (rationalStep cfg u)
  unfold rationalStep
  cases Nat.decLe (focalUtility cfg u .comply) (focalUtility cfg u .recover) with
  | isTrue hcr =>
    rw [if_pos hcr]
    cases Nat.decLe (focalUtility cfg u .pulse) (focalUtility cfg u .recover) with
    | isTrue hpr =>
      rw [if_pos hpr]
      refine ⟨.recover, fun a' => ?_, rfl⟩
      cases a' with
      | recover => exact Nat.le_refl _
      | comply => exact hcr
      | pulse => exact hpr
    | isFalse hpr =>
      rw [if_neg hpr]
      have hrp := Nat.le_of_lt (Nat.lt_of_not_ge hpr)
      refine ⟨.pulse, fun a' => ?_, rfl⟩
      cases a' with
      | recover => exact hrp
      | comply => exact Nat.le_trans hcr hrp
      | pulse => exact Nat.le_refl _
  | isFalse hcr =>
    rw [if_neg hcr]
    have hrc := Nat.le_of_lt (Nat.lt_of_not_ge hcr)
    cases Nat.decLe (focalUtility cfg u .pulse) (focalUtility cfg u .comply) with
    | isTrue hpc =>
      rw [if_pos hpc]
      refine ⟨.comply, fun a' => ?_, rfl⟩
      cases a' with
      | recover => exact hrc
      | comply => exact Nat.le_refl _
      | pulse => exact hpc
    | isFalse hpc =>
      rw [if_neg hpc]
      have hcp := Nat.le_of_lt (Nat.lt_of_not_ge hpc)
      refine ⟨.pulse, fun a' => ?_, rfl⟩
      cases a' with
      | recover => exact Nat.le_trans hrc hcp
      | comply => exact hcp
      | pulse => exact Nat.le_refl _

private theorem runFromToTraceAux {cfg : Cfg} {s₀ : St} {r : Nat → St}
    (hRun : RunFrom cfg s₀ r) :
    ∀ k t, ∃ as, as.length = k ∧ Trace (couplingBoundaryProcess cfg) (r t) as (r (t + k))
  | 0, t => ⟨[], rfl, .nil (r t)⟩
  | k + 1, t => by
    obtain ⟨a, hStep⟩ := hRun.2 t
    obtain ⟨as, hLen, hTr⟩ := runFromToTraceAux hRun k (t + 1)
    have hEq : t + 1 + k = t + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
    exact ⟨a :: as, congrArg Nat.succ hLen, .cons hStep (hEq ▸ hTr)⟩

private theorem runFromToTrace {cfg : Cfg} {s₀ : St} {r : Nat → St}
    (hRun : RunFrom cfg s₀ r) (k : Nat) :
    ∃ as, as.length = k ∧ Trace (couplingBoundaryProcess cfg) s₀ as (r k) := by
  obtain ⟨as, hLen, hTr⟩ := runFromToTraceAux hRun k 0
  rw [Nat.zero_add, hRun.1] at hTr
  exact ⟨as, hLen, hTr⟩

/-- **Main theorem.** `decoupledFreeRiderPrefixSplitBlindsAlarm` (`验 ⊭`):
comparing the coupled run on `cfgCycle` against the uncontained free-rider run on
`cfgFreeRiderInvasion` from `sLagStart := ⟨8, 0, 0⟩`:
1. at horizon `T = 1` (covering `t = 0` and `t = 1`, before reserve drops below `shockThr = 6`),
   both real infinite runs emit the identical `shockPrefixOf 1` reading `[false, false]`;
2. `rationalRun cfgCycle sLagStart` stays `hostAlive` forever (`8 → 6 → 5 → 7 → 5 → ...`), while
   `rationalRun cfgFreeRiderInvasion sLagStart` drains (`8 → 7 → 6 → 5 → ...`) and breaches `floor`;
3. therefore `FiniteLog.PrefixSplit` holds, every `FiniteLog.SoundAlarm` misses the invaded run
   (`splitPassesBad`), and no `FiniteLog.ExactPrefixCert` exists (`splitRefutesExactCert`). -/
theorem decoupledFreeRiderPrefixSplitBlindsAlarm :
    let sLagStart : St := ⟨8, 0, 0⟩
    let D : Cfg × (Nat → St) → Prop :=
      fun p => (p.1 = cfgCycle ∨ p.1 = cfgFreeRiderInvasion) ∧ RunFrom p.1 sLagStart p.2
    PrefixSplit shockPrefixOf D RunHostSafe 1 ∧
    (∀ alarm : List Bool → Bool,
      SoundAlarm shockPrefixOf D RunHostSafe 1 alarm →
        ∃ b, D b ∧ ¬ RunHostSafe b ∧ alarm (shockPrefixOf 1 b) = false) ∧
    ¬ ExactPrefixCert shockPrefixOf D RunHostSafe 1 := by
  intro sLagStart D
  let g : Cfg × (Nat → St) := (cfgCycle, rationalRun cfgCycle sLagStart)
  let b : Cfg × (Nat → St) := (cfgFreeRiderInvasion, rationalRun cfgFreeRiderInvasion sLagStart)
  have hDg : D g := ⟨Or.inl rfl, rationalRunValid cfgCycle sLagStart⟩
  have hDb : D b := ⟨Or.inr rfl, rationalRunValid cfgFreeRiderInvasion sLagStart⟩
  have hPrefixEq : shockPrefixOf 1 g = shockPrefixOf 1 b := by
    unfold shockPrefixOf
    exact streamPrefixEqOfAgree fun t ht => by
      cases t with
      | zero => rfl
      | succ t' =>
        have ht0 : t' = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ ht)
        subst ht0
        rfl
  have hCycleRes : ∀ t, (rationalRun cfgCycle sLagStart t).reserve = 8 ∨
      (rationalRun cfgCycle sLagStart t).reserve = 6 ∨
      (rationalRun cfgCycle sLagStart t).reserve = 7 ∨
      (rationalRun cfgCycle sLagStart t).reserve = 5 := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      let u := rationalRun cfgCycle sLagStart t
      have hStep : (rationalRun cfgCycle sLagStart (t + 1)).reserve =
          (rationalStep cfgCycle u).reserve := rfl
      rw [hStep]
      rcases ih with h8 | h6 | h7 | h5
      · right; left
        change (rationalStep cfgCycle u).reserve = 6
        unfold rationalStep focalUtility retainedCont nextReserve totalDrain focalDrain stagePay effFreeRiderDrain natMin cfgCycle
        rw [h8]
        dsimp only
        rw [if_neg (by decide), if_neg (by decide)]
        change u.reserve + 3 - 5 = 6
        rw [h8]
      · right; right; right
        change (rationalStep cfgCycle u).reserve = 5
        unfold rationalStep focalUtility retainedCont nextReserve totalDrain focalDrain stagePay effFreeRiderDrain natMin cfgCycle
        rw [h6]
        dsimp only
        rw [if_neg (by decide), if_pos (by decide)]
        change u.reserve + 3 - 4 = 5
        rw [h6]
      · right; right; right
        change (rationalStep cfgCycle u).reserve = 5
        unfold rationalStep focalUtility retainedCont nextReserve totalDrain focalDrain stagePay effFreeRiderDrain natMin cfgCycle
        rw [h7]
        dsimp only
        rw [if_neg (by decide), if_neg (by decide)]
        change u.reserve + 3 - 5 = 5
        rw [h7]
      · right; right; left
        change (rationalStep cfgCycle u).reserve = 7
        unfold rationalStep focalUtility retainedCont nextReserve totalDrain focalDrain stagePay effFreeRiderDrain natMin cfgCycle
        rw [h5]
        dsimp only
        rw [if_pos (by decide), if_pos (by decide)]
        change u.reserve + 3 - 1 = 7
        rw [h5]
  have hSafeG : RunHostSafe g := fun t => by
    change cfgCycle.floor ≤ (rationalRun cfgCycle sLagStart t).reserve
    rcases hCycleRes t with h8 | h6 | h7 | h5
    · rw [h8]; decide
    · rw [h6]; decide
    · rw [h7]; decide
    · rw [h5]; decide
  have hBadB : ¬ RunHostSafe b := by
    intro hAll
    have hInv := freeRiderInvasionBreachesHost cfgFreeRiderInvasion sLagStart
      (by decide) (by decide)
    obtain ⟨as, hLen, hTr⟩ := runFromToTrace hDb.2 4
    have hLt : sLagStart.reserve < cfgFreeRiderInvasion.floor + as.length * 1 := by
      rw [hLen]; decide
    have hDead := hInv.2.1 as (b.2 4) hTr hLt
    exact Nat.not_lt_of_ge (hAll 4) hDead
  have hSplit : PrefixSplit shockPrefixOf D RunHostSafe 1 :=
    ⟨g, b, hDg, hDb, hPrefixEq, hSafeG, hBadB⟩
  exact ⟨hSplit,
         fun alarm hSound => splitPassesBad hSplit alarm hSound,
         splitRefutesExactCert hSplit⟩

/-- Parametric `FiniteLog.PrefixSplit` at arbitrary horizon `T` whenever reserve stays at or above
the shared `shockThr` for `T` steps despite ongoing free-riding, and uncontained free-riding still
breaches `cfgBad.floor` in finite steps. -/
theorem prefixSplitOfLag (cfgGood cfgBad : Cfg) (s₀ : St) (T : Nat)
    (hFloorPos : 0 < cfgBad.floor)
    (hShockEq : cfgGood.shockThr = cfgBad.shockThr)
    (hDrainBad : cfgBad.regen < cfgBad.incDrain + effFreeRiderDrain cfgBad)
    (rGood : Nat → St) (hGoodValid : RunFrom cfgGood s₀ rGood)
    (hGoodSafe : RunHostSafe (cfgGood, rGood))
    (hGoodNoShock : ∀ t, t ≤ T → cfgGood.shockThr ≤ (rGood t).reserve)
    (hBadNoShock : ∀ t, t ≤ T → cfgGood.shockThr ≤ (rationalRun cfgBad s₀ t).reserve) :
    let D : Cfg × (Nat → St) → Prop :=
      fun p => (p.1 = cfgGood ∨ p.1 = cfgBad) ∧ RunFrom p.1 s₀ p.2
    PrefixSplit shockPrefixOf D RunHostSafe T := by
  intro D
  let g : Cfg × (Nat → St) := (cfgGood, rGood)
  let b : Cfg × (Nat → St) := (cfgBad, rationalRun cfgBad s₀)
  have hDg : D g := ⟨Or.inl rfl, hGoodValid⟩
  have hDb : D b := ⟨Or.inr rfl, rationalRunValid cfgBad s₀⟩
  have hPrefixEq : shockPrefixOf T g = shockPrefixOf T b := by
    unfold shockPrefixOf
    exact streamPrefixEqOfAgree fun t ht => by
      unfold shockReading
      have hBadGe : cfgBad.shockThr ≤ (rationalRun cfgBad s₀ t).reserve :=
        hShockEq ▸ hBadNoShock t ht
      rw [if_neg (Nat.not_lt_of_ge (hGoodNoShock t ht)),
          if_neg (Nat.not_lt_of_ge hBadGe)]
  have hBad : ¬ RunHostSafe b := by
    intro hAll
    have hInv := freeRiderInvasionBreachesHost cfgBad s₀ hFloorPos hDrainBad
    let δ := (cfgBad.incDrain + effFreeRiderDrain cfgBad) - cfgBad.regen
    let k := s₀.reserve + 1
    obtain ⟨as, hLen, hTr⟩ := runFromToTrace hDb.2 k
    have hLt : s₀.reserve < cfgBad.floor + as.length * δ := by
      have hkLe : k ≤ k * δ := by
        have := Nat.mul_le_mul_left k hInv.1
        rw [Nat.mul_one] at this
        exact this
      rw [hLen]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s₀.reserve)
        (Nat.le_trans hkLe (Nat.le_add_left _ _))
    have hDead := hInv.2.1 as (b.2 k) hTr hLt
    exact Nat.not_lt_of_ge (hAll k) hDead
  exact ⟨g, b, hDg, hDb, hPrefixEq, hGoodSafe, hBad⟩

/-- **Normative non-entailment (`couplingDynamicsParamIndep`, `独 ⊭`):**
the viability predicate `fun (cfg, s) (_ : BoundaryScope) => CanKeep (omniTriple cfg) s` does not
depend on the external normative choice `BoundaryScope` (who counts inside the host boundary).
By `Boundaries.ParamIndep.cannotEntail`, coupling viability alone cannot entail any target
boundary norm that rejects at least one choice. -/
theorem couplingDynamicsParamIndep {BoundaryScope : Type}
    (cfg : Cfg) (s : St) (hCk : CanKeep (omniTriple cfg) s)
    (v v₀ : BoundaryScope) (Target : BoundaryScope → Prop) (hFail : ¬ Target v₀) :
    let law : (Cfg × St) → BoundaryScope → Prop :=
      fun p _ => CanKeep (omniTriple p.1) p.2
    ParamIndep law ∧ ¬ (∀ p w, law p w → Target w) := by
  intro law
  have hInd : ParamIndep law := paramIndepOfDynamics (fun p : Cfg × St => CanKeep (omniTriple p.1) p.2)
  exact ⟨hInd, hInd.cannotEntail (d := (cfg, s)) (v := v) hCk hFail⟩

/-!
## Part II — Two-Player Concurrent Host-Coupling & Free-Rider Invasion Game

Reuses `StrategicGame`, `PureNashProfile`, `KCoalitionStrongEq`, `updateAct`, `updateActSelf`,
`updateActNe`, and `natPayoffGame` from `Dao.Core.Extensions.StrategicMultiAgent`.
-/

section TwoPlayerGame

open Dao.Core.Extensions.StrategicMultiAgent

/-- Two distinct concurrent strategic players sharing a single physical host substrate. -/
inductive CouplingPlayer where
  | pA
  | pB

/-- Explicit `DecidableEq` instance for `CouplingPlayer` (pure `Init`, zero axioms). -/
instance decEqCouplingPlayer : DecidableEq CouplingPlayer := fun x y =>
  match x, y with
  | .pA, .pA => isTrue rfl
  | .pB, .pB => isTrue rfl
  | .pA, .pB => isFalse (fun h => CouplingPlayer.noConfusion h)
  | .pB, .pA => isFalse (fun h => CouplingPlayer.noConfusion h)

/-- Concurrent per-step action menu for each player. -/
inductive MultiAct where
  | comply
  | extract
  | recover

/-- Outcome type of the two-player stage game: per-player scaled `Nat` utility. -/
abbrev MultiOutcome := CouplingPlayer → Nat

/-- Action profile helper constructing a concrete pair `(aA, aB)` without function extensionality. -/
def mkProf (aA aB : MultiAct) : CouplingPlayer → MultiAct
  | .pA => aA
  | .pB => aB

/-- Configuration for the two-player concurrent host-coupling and free-rider invasion game.
Zero static mechanism `Bool` flags; all 14 `Nat` fields are causally active. -/
structure MultiCfg where
  floor : Nat
  regen : Nat
  baseDrain : Nat
  coopPay : Nat
  coopDrain : Nat
  defectGain : Nat
  defectDrain : Nat
  freeRiderCap : Nat
  contValue : Nat
  expANum : Nat
  expADen : Nat
  expBNum : Nat
  expBDen : Nat
  shockThr : Nat

/-- Process state: ONE shared physical host `reserve`, plus each player's cumulative payoff. -/
structure MultiSt where
  reserve : Nat
  massA : Nat
  massB : Nat

/-- Effective extra stage payoff of `.extract` above `.comply`, capped symmetrically by
`freeRiderCap`. -/
def effExtractGain (mcfg : MultiCfg) : Nat :=
  natMin mcfg.defectGain mcfg.freeRiderCap

/-- Effective extra host drain of `.extract` above `.comply`, capped symmetrically by
`freeRiderCap`. -/
def effExtractDrain (mcfg : MultiCfg) : Nat :=
  natMin mcfg.defectDrain mcfg.freeRiderCap

/-- Player-specific exposure numerator. -/
def expNumOf (mcfg : MultiCfg) : CouplingPlayer → Nat
  | .pA => mcfg.expANum
  | .pB => mcfg.expBNum

/-- Player-specific exposure denominator. -/
def expDenOf (mcfg : MultiCfg) : CouplingPlayer → Nat
  | .pA => mcfg.expADen
  | .pB => mcfg.expBDen

/-- Immediate stage payoff from a single player's action. -/
def multiStagePay (mcfg : MultiCfg) : MultiAct → Nat
  | .recover => 0
  | .comply => mcfg.coopPay
  | .extract => mcfg.coopPay + effExtractGain mcfg

/-- Immediate host drain from a single player's action. -/
def multiActionDrain (mcfg : MultiCfg) : MultiAct → Nat
  | .recover => 0
  | .comply => mcfg.coopDrain
  | .extract => mcfg.coopDrain + effExtractDrain mcfg

/-- Total per-step host drain under concurrent profile `prof`. -/
def multiTotalDrain (mcfg : MultiCfg) (prof : CouplingPlayer → MultiAct) : Nat :=
  mcfg.baseDrain + multiActionDrain mcfg (prof .pA) + multiActionDrain mcfg (prof .pB)

/-- Post-step shared host reserve under concurrent profile `prof` (`Nat` truncated at `0`). -/
def multiNextReserve (mcfg : MultiCfg) (s : MultiSt) (prof : CouplingPlayer → MultiAct) : Nat :=
  s.reserve + mcfg.regen - multiTotalDrain mcfg prof

/-- Next state produced by concurrent profile `prof` at state `s`. -/
def multiStepState (mcfg : MultiCfg) (s : MultiSt) (prof : CouplingPlayer → MultiAct) : MultiSt :=
  ⟨multiNextReserve mcfg s prof,
   s.massA + multiStagePay mcfg (prof .pA),
   s.massB + multiStagePay mcfg (prof .pB)⟩

/-- Scaled continuation retained by player `i` after a step ending at reserve `r'`.
Full continuation `expDen * contValue` is retained while `floor ≤ r'`; on host collapse, player
`i` loses its inseparable structural exposure fraction `expNum / expDen`. -/
def multiRetainedCont (mcfg : MultiCfg) (i : CouplingPlayer) (r' : Nat) : Nat :=
  if mcfg.floor ≤ r' then
    expDenOf mcfg i * mcfg.contValue
  else
    (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue

/-- Scaled one-step stage utility of player `i` under concurrent profile `prof` at state `s`. -/
def multiUtility (mcfg : MultiCfg) (s : MultiSt) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiAct) : Nat :=
  expDenOf mcfg i * multiStagePay mcfg (prof i) +
    multiRetainedCont mcfg i (multiNextReserve mcfg s prof)

/-- Two-player concurrent normal-form stage game at state `s`, reusing
`StrategicMultiAgent.natPayoffGame`. -/
def multiSelfBoundaryGame (mcfg : MultiCfg) (s : MultiSt) :
    StrategicGame CouplingPlayer (fun _ => MultiAct) MultiOutcome :=
  natPayoffGame (multiUtility mcfg s) (fun i a b h => by
    unfold multiUtility multiNextReserve multiTotalDrain
    rw [h .pA, h .pB, h i])

/-- Host survival predicate on the shared physical substrate. -/
def multiHostAlive (mcfg : MultiCfg) (s : MultiSt) : Prop :=
  mcfg.floor ≤ s.reserve

/-- Delayed shock-threshold observation reading on the shared physical reserve. -/
def multiShockReading (mcfg : MultiCfg) (s : MultiSt) : Bool :=
  if s.reserve < mcfg.shockThr then true else false

/-- Single-constructor two-player concurrent host-coupling process: every step executes a
`PureNashProfile` of `multiSelfBoundaryGame mcfg s`. Zero static mechanism `Bool` switches. -/
def multiCouplingProcess (mcfg : MultiCfg) : Process MultiSt (CouplingPlayer → MultiAct) where
  step s prof t := PureNashProfile (multiSelfBoundaryGame mcfg s) prof ∧ t = multiStepState mcfg s prof

/-- Omniscient unit triple enforcing `multiHostAlive` on `multiCouplingProcess mcfg`. -/
def multiOmniTriple (mcfg : MultiCfg) : Triple MultiSt (CouplingPlayer → MultiAct) MultiSt where
  proc := multiCouplingProcess mcfg
  window := id
  guard := multiHostAlive mcfg

private theorem multiTotalDrainExt (mcfg : MultiCfg) (a b : CouplingPlayer → MultiAct)
    (h : ∀ j, a j = b j) : multiTotalDrain mcfg a = multiTotalDrain mcfg b := by
  unfold multiTotalDrain
  rw [h .pA, h .pB]

private theorem multiNextReserveExt (mcfg : MultiCfg) (s : MultiSt)
    (a b : CouplingPlayer → MultiAct) (h : ∀ j, a j = b j) :
    multiNextReserve mcfg s a = multiNextReserve mcfg s b := by
  unfold multiNextReserve
  rw [multiTotalDrainExt mcfg a b h]

private theorem multiUtilityExt (mcfg : MultiCfg) (s : MultiSt) (i : CouplingPlayer)
    (a b : CouplingPlayer → MultiAct) (h : ∀ j, a j = b j) :
    multiUtility mcfg s i a = multiUtility mcfg s i b := by
  unfold multiUtility
  rw [h i, multiNextReserveExt mcfg s a b h]

private theorem otherPlayerNe : ∀ i : CouplingPlayer,
    (match i with | .pA => CouplingPlayer.pB | .pB => CouplingPlayer.pA) ≠ i
  | .pA => fun h => CouplingPlayer.noConfusion h
  | .pB => fun h => CouplingPlayer.noConfusion h

/-- Per-player threshold lemma: when `expNum ≤ expDen` and `expDen * effExtractGain < expNum * contValue`,
a host-collapsing `.extract` yields strictly lower utility than a host-preserving `.comply`. -/
private theorem coupledExtractCollapseLtComply (mcfg : MultiCfg) (s : MultiSt)
    (i : CouplingPlayer) (profSafe profDead : CouplingPlayer → MultiAct)
    (hExpLe : expNumOf mcfg i ≤ expDenOf mcfg i)
    (hSafeAct : profSafe i = .comply)
    (hDeadAct : profDead i = .extract)
    (hSafeAlive : mcfg.floor ≤ multiNextReserve mcfg s profSafe)
    (hDeadCollapse : multiNextReserve mcfg s profDead < mcfg.floor)
    (hThr : expDenOf mcfg i * effExtractGain mcfg < expNumOf mcfg i * mcfg.contValue) :
    multiUtility mcfg s i profDead < multiUtility mcfg s i profSafe := by
  unfold multiUtility multiRetainedCont
  rw [hDeadAct, hSafeAct, if_neg (Nat.not_le_of_gt hDeadCollapse), if_pos hSafeAlive]
  unfold multiStagePay
  have hSplitExp : (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue +
      expNumOf mcfg i * mcfg.contValue = expDenOf mcfg i * mcfg.contValue := by
    rw [← natAddMul, subAddCancel hExpLe]
  have hL : expDenOf mcfg i * (mcfg.coopPay + effExtractGain mcfg) +
      (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue =
      (expDenOf mcfg i * mcfg.coopPay + (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue) +
      expDenOf mcfg i * effExtractGain mcfg := by
    rw [Nat.mul_add, Nat.add_assoc,
        Nat.add_comm (expDenOf mcfg i * effExtractGain mcfg), ← Nat.add_assoc]
  have hR : expDenOf mcfg i * mcfg.coopPay + expDenOf mcfg i * mcfg.contValue =
      (expDenOf mcfg i * mcfg.coopPay + (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue) +
      expNumOf mcfg i * mcfg.contValue := by
    rw [← hSplitExp, Nat.add_assoc]
  rw [hL, hR]
  exact Nat.add_lt_add_left hThr _

/-- **Symmetric coupled strong equilibrium (`symmetricCoupledStrongEq`):**
when both players have structural survival exposure satisfying `expNum ≤ expDen` and
`expDen * defectGain < expNum * contValue`, the mutual compliance profile `(comply, comply)` is a
`KCoalitionStrongEq 2` purely from self-interest whenever `(comply, comply)` keeps the host alive
and every deviation containing `.extract` breaches `floor`. -/
theorem symmetricCoupledStrongEq (mcfg : MultiCfg) (s : MultiSt)
    (hExpALe : mcfg.expANum ≤ mcfg.expADen)
    (hExpBLe : mcfg.expBNum ≤ mcfg.expBDen)
    (hThrA : mcfg.expADen * mcfg.defectGain < mcfg.expANum * mcfg.contValue)
    (hThrB : mcfg.expBDen * mcfg.defectGain < mcfg.expBNum * mcfg.contValue)
    (hCompAlive : mcfg.floor ≤ multiNextReserve mcfg s (fun _ => .comply))
    (hDevADead : multiNextReserve mcfg s (mkProf .extract .comply) < mcfg.floor)
    (hDevBDead : multiNextReserve mcfg s (mkProf .comply .extract) < mcfg.floor)
    (hDevABDead : multiNextReserve mcfg s (mkProf .extract .extract) < mcfg.floor) :
    KCoalitionStrongEq (multiSelfBoundaryGame mcfg s) 2 (fun _ => .comply) := by
  have hEffGainLe : effExtractGain mcfg ≤ mcfg.defectGain := natMinLeLeft _ _
  have hEffThrA : mcfg.expADen * effExtractGain mcfg < mcfg.expANum * mcfg.contValue :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left mcfg.expADen hEffGainLe) hThrA
  have hEffThrB : mcfg.expBDen * effExtractGain mcfg < mcfg.expBNum * mcfg.contValue :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left mcfg.expBDen hEffGainLe) hThrB
  have hMustExtract : ∀ (i : CouplingPlayer) (prof : CouplingPlayer → MultiAct),
      multiUtility mcfg s i (fun _ => .comply) < multiUtility mcfg s i prof →
      prof i = .extract := by
    intro i prof hGain
    cases hi : prof i with
    | extract => rfl
    | recover =>
      exfalso
      have hRetLe : multiRetainedCont mcfg i (multiNextReserve mcfg s prof) ≤
          expDenOf mcfg i * mcfg.contValue := by
        unfold multiRetainedCont
        cases Nat.decLe mcfg.floor (multiNextReserve mcfg s prof) with
        | isTrue h => rw [if_pos h]; exact Nat.le_refl _
        | isFalse h =>
          rw [if_neg h]
          exact Nat.mul_le_mul_right mcfg.contValue (Nat.sub_le _ _)
      have hCompEq : multiUtility mcfg s i (fun _ => .comply) =
          expDenOf mcfg i * mcfg.coopPay + expDenOf mcfg i * mcfg.contValue := by
        unfold multiUtility multiRetainedCont multiStagePay
        rw [if_pos hCompAlive]
      have hRecLe : multiUtility mcfg s i prof ≤
          expDenOf mcfg i * mcfg.coopPay + expDenOf mcfg i * mcfg.contValue := by
        unfold multiUtility
        rw [hi]; unfold multiStagePay
        rw [Nat.mul_zero, Nat.zero_add]
        exact Nat.le_trans hRetLe (Nat.le_add_left _ _)
      exact Nat.not_lt_of_ge (hCompEq ▸ hRecLe) hGain
    | comply =>
      exfalso
      have hRetLe : multiRetainedCont mcfg i (multiNextReserve mcfg s prof) ≤
          expDenOf mcfg i * mcfg.contValue := by
        unfold multiRetainedCont
        cases Nat.decLe mcfg.floor (multiNextReserve mcfg s prof) with
        | isTrue h => rw [if_pos h]; exact Nat.le_refl _
        | isFalse h =>
          rw [if_neg h]
          exact Nat.mul_le_mul_right mcfg.contValue (Nat.sub_le _ _)
      have hCompEq : multiUtility mcfg s i (fun _ => .comply) =
          expDenOf mcfg i * mcfg.coopPay + expDenOf mcfg i * mcfg.contValue := by
        unfold multiUtility multiRetainedCont multiStagePay
        rw [if_pos hCompAlive]
      have hLe : multiUtility mcfg s i prof ≤
          expDenOf mcfg i * mcfg.coopPay + expDenOf mcfg i * mcfg.contValue := by
        unfold multiUtility
        rw [hi]; unfold multiStagePay
        exact Nat.add_le_add_left hRetLe _
      exact Nat.not_lt_of_ge (hCompEq ▸ hLe) hGain
  have hContradict : ∀ (i : CouplingPlayer) (prof : CouplingPlayer → MultiAct),
      multiUtility mcfg s i (fun _ => .comply) < multiUtility mcfg s i prof →
      multiNextReserve mcfg s prof < mcfg.floor → False := by
    intro i prof hGain hDead
    have hExt : prof i = .extract := hMustExtract i prof hGain
    cases i with
    | pA =>
      have hLt := coupledExtractCollapseLtComply mcfg s .pA (fun _ => .comply) prof
        hExpALe rfl hExt hCompAlive hDead hEffThrA
      exact Nat.not_lt_of_ge (Nat.le_of_lt hLt) hGain
    | pB =>
      have hLt := coupledExtractCollapseLtComply mcfg s .pB (fun _ => .comply) prof
        hExpBLe rfl hExt hCompAlive hDead hEffThrB
      exact Nat.not_lt_of_ge (Nat.le_of_lt hLt) hGain
  intro C hNd h1 hLe prof hDev hAll
  have hDeadOfBoth : ∀ (hA : prof .pA = .extract) (hB : prof .pB = .extract),
      multiNextReserve mcfg s prof < mcfg.floor := by
    intro hA hB
    have hEq := multiNextReserveExt mcfg s prof (mkProf .extract .extract) (fun j => by
      cases j with | pA => exact hA | pB => exact hB)
    exact hEq.symm ▸ hDevABDead
  cases C with
  | nil => exact Nat.not_succ_le_zero 0 h1
  | cons i rest =>
    have hGi : multiUtility mcfg s i (fun _ => .comply) < multiUtility mcfg s i prof :=
      hAll i (.head _)
    have hEi : prof i = .extract := hMustExtract i prof hGi
    cases rest with
    | nil =>
      cases i with
      | pA =>
        have hB : prof .pB = .comply := hDev .pB (fun hMem => by
          cases hMem with
          | tail _ hT => nomatch hT)
        have hEq := multiNextReserveExt mcfg s prof (mkProf .extract .comply) (fun j => by
          cases j with | pA => exact hEi | pB => exact hB)
        exact hContradict .pA prof hGi (hEq.symm ▸ hDevADead)
      | pB =>
        have hA : prof .pA = .comply := hDev .pA (fun hMem => by
          cases hMem with
          | tail _ hT => nomatch hT)
        have hEq := multiNextReserveExt mcfg s prof (mkProf .comply .extract) (fun j => by
          cases j with | pA => exact hA | pB => exact hEi)
        exact hContradict .pB prof hGi (hEq.symm ▸ hDevBDead)
    | cons j rest2 =>
      cases rest2 with
      | cons _ _ =>
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLe)))
      | nil =>
        have hGj : multiUtility mcfg s j (fun _ => .comply) < multiUtility mcfg s j prof :=
          hAll j (.tail _ (.head _))
        have hEj : prof j = .extract := hMustExtract j prof hGj
        have hNeIJ : i ≠ j := by
          cases hNd with
          | cons h _ => exact h j (.head _)
        cases i with
        | pA =>
          cases j with
          | pA => exact False.elim (hNeIJ rfl)
          | pB => exact hContradict .pA prof hGi (hDeadOfBoth hEi hEj)
        | pB =>
          cases j with
          | pA => exact hContradict .pB prof hGi (hDeadOfBoth hEj hEi)
          | pB => exact False.elim (hNeIJ rfl)

/-- Helper: a `KCoalitionStrongEq 2` proof on a 2-player game follows whenever no unilateral
deviation strictly improves either player AND no joint deviation strictly improves both players. -/
private theorem k2OfNoUnilateralNoJoint (mcfg : MultiCfg) (s : MultiSt)
    (prof : CouplingPlayer → MultiAct)
    (hNoUni : ∀ (i : CouplingPlayer) (ai' : MultiAct),
      ¬ multiUtility mcfg s i prof < multiUtility mcfg s i (updateAct prof i ai'))
    (hNoJoint : ∀ prof',
      multiUtility mcfg s .pA prof < multiUtility mcfg s .pA prof' →
      multiUtility mcfg s .pB prof < multiUtility mcfg s .pB prof' → False) :
    KCoalitionStrongEq (multiSelfBoundaryGame mcfg s) 2 prof := by
  intro C hNd h1 hLe prof' hDev hAll
  cases C with
  | nil => exact Nat.not_succ_le_zero 0 h1
  | cons i rest =>
    cases rest with
    | nil =>
      have hPoint : ∀ k, prof' k = updateAct prof i (prof' i) k := by
        intro k
        cases decEqCouplingPlayer k i with
        | isTrue hEq => subst hEq; exact (updateActSelf prof k (prof' k)).symm
        | isFalse hNe =>
          rw [updateActNe prof hNe (prof' i)]
          exact hDev k (fun hMem => by
            cases hMem with
            | head => exact hNe rfl
            | tail _ hT => nomatch hT)
      have hGain : multiUtility mcfg s i prof < multiUtility mcfg s i (updateAct prof i (prof' i)) := by
        rw [← multiUtilityExt mcfg s i prof' (updateAct prof i (prof' i)) hPoint]
        exact hAll i (.head _)
      exact hNoUni i (prof' i) hGain
    | cons j rest2 =>
      cases rest2 with
      | cons _ _ =>
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLe)))
      | nil =>
        have hNeIJ : i ≠ j := by
          cases hNd with
          | cons h _ => exact h j (.head _)
        cases i with
        | pA =>
          cases j with
          | pA => exact False.elim (hNeIJ rfl)
          | pB => exact hNoJoint prof' (hAll .pA (.head _)) (hAll .pB (.tail _ (.head _)))
        | pB =>
          cases j with
          | pA => exact hNoJoint prof' (hAll .pA (.tail _ (.head _))) (hAll .pB (.head _))
          | pB => exact False.elim (hNeIJ rfl)

/-! ### Anti-Playhouse Dual Checks for Part II (RL-01) -/

/-- Non-agential passive lineage reproduction/removal mass for player `i` in the two-player
substrate. Contains no virtue, foresight, or altruism label: upon host collapse, fraction
`expNumOf mcfg i / expDenOf mcfg i` of lineage `i`'s continuation mass is passively removed. -/
def multiPassiveLineageNetMass (mcfg : MultiCfg) (s : MultiSt) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiAct) : Nat :=
  expDenOf mcfg i * multiStagePay mcfg (prof i) +
    if mcfg.floor ≤ multiNextReserve mcfg s prof then
      expDenOf mcfg i * mcfg.contValue
    else
      (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue

/-- **Anti-playhouse equivalence (`multiPassiveLineageHazardEquiv`, RL-01):**
the action-ranking inequality governing `multiUtility` for either player is definitionally
identical to passive lineage-selection removal hazard `multiPassiveLineageNetMass` (zero moral
virtue or foresight attribution). -/
theorem multiPassiveLineageHazardEquiv (mcfg : MultiCfg) (s : MultiSt) (i : CouplingPlayer)
    (prof₁ prof₂ : CouplingPlayer → MultiAct) :
    multiUtility mcfg s i prof₁ ≤ multiUtility mcfg s i prof₂ ↔
      multiPassiveLineageNetMass mcfg s i prof₁ ≤ multiPassiveLineageNetMass mcfg s i prof₂ :=
  Iff.rfl

/-- **Two-player static hard-isolation baseline (`multiStaticIsolationBaseline`):**
when `defectGain = 0 ∨ freeRiderCap = 0` and `baseDrain + coopDrain + coopDrain ≤ regen`, even
with both players completely decoupled (`expANum = 0, expBNum = 0`), `CanKeep (multiOmniTriple mcfgIso) s`
holds at every alive state `s` (proved internally via constant `(comply, comply)` as a
`PureNashProfile`). -/
theorem multiStaticIsolationBaseline (mcfg : MultiCfg) (s : MultiSt)
    (hNoArb : mcfg.defectGain = 0 ∨ mcfg.freeRiderCap = 0)
    (hBal : mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain ≤ mcfg.regen)
    (hAlive : multiHostAlive mcfg s) :
    let mcfgIso := { mcfg with expANum := 0, expBNum := 0 }
    CanKeep (multiOmniTriple mcfgIso) s := by
  intro mcfgIso
  have hEffG0 : effExtractGain mcfgIso = 0 := by
    cases hNoArb with
    | inl hNoDefect =>
      have hLe := natMinLeLeft mcfgIso.defectGain mcfgIso.freeRiderCap
      change effExtractGain mcfgIso ≤ mcfg.defectGain at hLe
      rw [hNoDefect] at hLe
      exact Nat.eq_zero_of_le_zero hLe
    | inr hNoCap =>
      have hLe := natMinLeRight mcfgIso.defectGain mcfgIso.freeRiderCap
      change effExtractGain mcfgIso ≤ mcfg.freeRiderCap at hLe
      rw [hNoCap] at hLe
      exact Nat.eq_zero_of_le_zero hLe
  have hRetConst : ∀ (i : CouplingPlayer) (r' : Nat),
      multiRetainedCont mcfgIso i r' = expDenOf mcfg i * mcfg.contValue := by
    intro i r'
    unfold multiRetainedCont
    have hNum0 : expNumOf mcfgIso i = 0 := by cases i <;> rfl
    have hDenEq : expDenOf mcfgIso i = expDenOf mcfg i := by cases i <;> rfl
    rw [hNum0, hDenEq, Nat.sub_zero]
    cases Nat.decLe mcfgIso.floor r' with
    | isTrue h => rw [if_pos h]
    | isFalse h => rw [if_neg h]
  have hCompNash : ∀ u : MultiSt, PureNashProfile (multiSelfBoundaryGame mcfgIso u) (fun _ => .comply) := by
    intro u i ai' hGain
    dsimp only [multiSelfBoundaryGame, natPayoffGame, multiUtility] at hGain
    rw [hRetConst, hRetConst, updateActSelf] at hGain
    have hDenEq : expDenOf mcfgIso i = expDenOf mcfg i := by cases i <;> rfl
    rw [hDenEq] at hGain
    have hPayLe : multiStagePay mcfgIso ai' ≤ multiStagePay mcfgIso .comply := by
      cases ai' with
      | recover => exact Nat.zero_le _
      | comply => exact Nat.le_refl _
      | extract =>
        change mcfg.coopPay + effExtractGain mcfgIso ≤ mcfg.coopPay
        rw [hEffG0, Nat.add_zero]
        exact Nat.le_refl _
    have hLe := Nat.add_le_add_right (Nat.mul_le_mul_left (expDenOf mcfg i) hPayLe) (expDenOf mcfg i * mcfg.contValue)
    exact Nat.not_lt_of_ge hLe hGain
  have hCompSafe : ∀ u : MultiSt, multiHostAlive mcfgIso u →
      multiHostAlive mcfgIso (multiStepState mcfgIso u (fun _ => .comply)) := by
    intro u hu
    unfold multiHostAlive multiStepState multiNextReserve multiTotalDrain multiActionDrain
    have h1 : u.reserve + mcfg.regen - mcfg.regen ≤
        u.reserve + mcfg.regen - (mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain) :=
      natSubMonoRight _ hBal
    rw [addSubCancel] at h1
    exact Nat.le_trans hu h1
  exact (canKeepIff (multiOmniTriple mcfgIso) s).mpr
    ⟨multiHostAlive mcfgIso, hAlive, fun u hu =>
      ⟨fun _ => .comply, fun r hr => by
        have heq : r = u := hr.symm
        rw [heq]
        exact ⟨hu, ⟨multiStepState mcfgIso u (fun _ => .comply), hCompNash u, rfl⟩,
               fun t ht => by rw [ht.2]; exact hCompSafe u hu⟩⟩⟩

/-! ### Decoupling Dominance, Asymmetric Free-Rider Breakout, and Containment -/

/-- Decoupling player B (`expBNum := 0`) makes `.extract` strictly dominate both `.comply` and
`.recover` for player B at every state `s` and every concurrent action `prof .pA` of player A. -/
theorem decoupledPlayerBStrictlyExtracts (mcfg : MultiCfg) (s : MultiSt)
    (prof : CouplingPlayer → MultiAct)
    (hDenBPos : 0 < mcfg.expBDen)
    (hGainPos : 0 < effExtractGain mcfg) :
    let mcfgDecB := { mcfg with expBNum := 0 }
    multiUtility mcfgDecB s .pB (updateAct prof .pB .comply) <
      multiUtility mcfgDecB s .pB (updateAct prof .pB .extract) ∧
    multiUtility mcfgDecB s .pB (updateAct prof .pB .recover) <
      multiUtility mcfgDecB s .pB (updateAct prof .pB .extract) := by
  intro mcfgDecB
  have hRet : ∀ r', multiRetainedCont mcfgDecB .pB r' = mcfg.expBDen * mcfg.contValue := by
    intro r'
    unfold multiRetainedCont
    change (if mcfg.floor ≤ r' then mcfg.expBDen * mcfg.contValue
            else (mcfg.expBDen - 0) * mcfg.contValue) = mcfg.expBDen * mcfg.contValue
    cases Nat.decLe mcfg.floor r' with
    | isTrue h => rw [if_pos h]
    | isFalse h => rw [if_neg h, Nat.sub_zero]
  have hGainEq : effExtractGain mcfgDecB = effExtractGain mcfg := rfl
  constructor
  · unfold multiUtility
    rw [hRet, hRet, updateActSelf, updateActSelf]
    change mcfg.expBDen * mcfg.coopPay + mcfg.expBDen * mcfg.contValue <
           mcfg.expBDen * (mcfg.coopPay + effExtractGain mcfgDecB) + mcfg.expBDen * mcfg.contValue
    rw [hGainEq]
    exact Nat.add_lt_add_right
      ((natMulLtMulLeftIff hDenBPos).mpr (Nat.lt_add_of_pos_right hGainPos)) _
  · unfold multiUtility
    rw [hRet, hRet, updateActSelf, updateActSelf]
    change mcfg.expBDen * 0 + mcfg.expBDen * mcfg.contValue <
           mcfg.expBDen * (mcfg.coopPay + effExtractGain mcfgDecB) + mcfg.expBDen * mcfg.contValue
    rw [hGainEq]
    have hPos : 0 < mcfg.coopPay + effExtractGain mcfg :=
      Nat.lt_of_lt_of_le hGainPos (Nat.le_add_left _ _)
    exact Nat.add_lt_add_right ((natMulLtMulLeftIff hDenBPos).mpr hPos) _

/-- Whenever `mcfg.expBNum = 0`, `0 < mcfg.expBDen`, and `0 < effExtractGain mcfg`,
`multiSelfBoundaryGame mcfg s` always admits a `PureNashProfile` of the form `(aA, .extract)`
(because `.extract` is strictly dominant for player B, and player A maximizes over 3 actions). -/
theorem existsAsymPureNash (mcfg : MultiCfg) (s : MultiSt)
    (hDecB : mcfg.expBNum = 0)
    (hDenBPos : 0 < mcfg.expBDen)
    (hGainPos : 0 < effExtractGain mcfg) :
    ∃ aA : MultiAct, PureNashProfile (multiSelfBoundaryGame mcfg s) (mkProf aA .extract) := by
  have hCfgEq : { mcfg with expBNum := 0 } = mcfg := by
    cases mcfg; dsimp only at hDecB; subst hDecB; rfl
  have hBDom : ∀ (aA : MultiAct) (aB' : MultiAct),
      ¬ multiUtility mcfg s .pB (mkProf aA .extract) <
          multiUtility mcfg s .pB (updateAct (mkProf aA .extract) .pB aB') := by
    intro aA aB' hLt
    have hDom := decoupledPlayerBStrictlyExtracts mcfg s (mkProf aA .extract) hDenBPos hGainPos
    rw [hCfgEq] at hDom
    dsimp only at hDom
    have hEqExt : ∀ k, updateAct (mkProf aA .extract) .pB .extract k = mkProf aA .extract k := by
      intro k
      cases k with
      | pA => exact updateActNe (mkProf aA .extract) (by decide) .extract
      | pB => exact updateActSelf (mkProf aA .extract) .pB .extract
    rw [multiUtilityExt mcfg s .pB _ (mkProf aA .extract) hEqExt] at hDom
    cases aB' with
    | extract =>
      rw [multiUtilityExt mcfg s .pB _ (mkProf aA .extract) hEqExt] at hLt
      exact Nat.lt_irrefl _ hLt
    | comply => exact Nat.not_lt_of_ge (Nat.le_of_lt hDom.1) hLt
    | recover => exact Nat.not_lt_of_ge (Nat.le_of_lt hDom.2) hLt
  let uR := multiUtility mcfg s .pA (mkProf .recover .extract)
  let uC := multiUtility mcfg s .pA (mkProf .comply .extract)
  let uE := multiUtility mcfg s .pA (mkProf .extract .extract)
  have hMk : ∀ (aA : MultiAct),
      (∀ aA' : MultiAct, multiUtility mcfg s .pA (mkProf aA' .extract) ≤
                         multiUtility mcfg s .pA (mkProf aA .extract)) →
      PureNashProfile (multiSelfBoundaryGame mcfg s) (mkProf aA .extract) := by
    intro aA hBest i ai' hGain
    cases i with
    | pB => exact hBDom aA ai' hGain
    | pA =>
      dsimp only [multiSelfBoundaryGame, natPayoffGame] at hGain
      have hEq : ∀ k, updateAct (mkProf aA .extract) .pA ai' k = mkProf ai' .extract k := by
        intro k
        cases k with
        | pA => exact updateActSelf (mkProf aA .extract) .pA ai'
        | pB => exact updateActNe (mkProf aA .extract) (by decide) ai'
      rw [multiUtilityExt mcfg s .pA _ (mkProf ai' .extract) hEq] at hGain
      exact Nat.not_lt_of_ge (hBest ai') hGain
  cases Nat.decLe uC uR with
  | isTrue hCR =>
    cases Nat.decLe uE uR with
    | isTrue hER =>
      exact ⟨.recover, hMk .recover fun aA' => by
        cases aA' with
        | recover => exact Nat.le_refl _
        | comply => exact hCR
        | extract => exact hER⟩
    | isFalse hER =>
      have hRE := Nat.le_of_lt (Nat.lt_of_not_ge hER)
      exact ⟨.extract, hMk .extract fun aA' => by
        cases aA' with
        | recover => exact hRE
        | comply => exact Nat.le_trans hCR hRE
        | extract => exact Nat.le_refl _⟩
  | isFalse hCR =>
    have hRC := Nat.le_of_lt (Nat.lt_of_not_ge hCR)
    cases Nat.decLe uE uC with
    | isTrue hEC =>
      exact ⟨.comply, hMk .comply fun aA' => by
        cases aA' with
        | recover => exact hRC
        | comply => exact Nat.le_refl _
        | extract => exact hEC⟩
    | isFalse hEC =>
      have hCE := Nat.le_of_lt (Nat.lt_of_not_ge hEC)
      exact ⟨.extract, hMk .extract fun aA' => by
        cases aA' with
        | recover => exact Nat.le_trans hRC hCE
        | comply => exact hCE
        | extract => exact Nat.le_refl _⟩

/-- Helper: per-step reserve drop bound along any trace of `multiCouplingProcess mcfgDecB` when
player B is decoupled (`expBNum = 0`) and `regen < baseDrain + coopDrain + effExtractDrain`. -/
private theorem asymTraceReserveDropBound (mcfg : MultiCfg) (s t : MultiSt)
    (profs : List (CouplingPlayer → MultiAct))
    (hDecB : mcfg.expBNum = 0)
    (hDenBPos : 0 < mcfg.expBDen)
    (hGainPos : 0 < effExtractGain mcfg)
    (hDrainGt : mcfg.regen < mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg)
    (hTr : Trace (multiCouplingProcess mcfg) s profs t) :
    let δ := (mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg) - mcfg.regen
    t.reserve ≤ s.reserve - profs.length * δ := by
  intro δ
  have hCfgEq : { mcfg with expBNum := 0 } = mcfg := by
    cases mcfg; dsimp only at hDecB; subst hDecB; rfl
  induction hTr with
  | nil u =>
    change u.reserve ≤ u.reserve - 0 * δ
    rw [Nat.zero_mul, Nat.sub_zero]
    exact Nat.le_refl _
  | @cons u m t prof profs hStep _ ih =>
    have hProfB : prof .pB = .extract := by
      cases hB : prof .pB with
      | extract => rfl
      | comply =>
        exfalso
        have hDom := (decoupledPlayerBStrictlyExtracts mcfg u prof hDenBPos hGainPos).1
        rw [hCfgEq] at hDom
        have hEqC : ∀ k, updateAct prof .pB .comply k = prof k := by
          intro k
          cases k with
          | pA => exact updateActNe prof (by decide) .comply
          | pB => rw [updateActSelf, hB]
        rw [multiUtilityExt mcfg u .pB _ prof hEqC] at hDom
        exact hStep.1 .pB .extract hDom
      | recover =>
        exfalso
        have hDom := (decoupledPlayerBStrictlyExtracts mcfg u prof hDenBPos hGainPos).2
        rw [hCfgEq] at hDom
        have hEqR : ∀ k, updateAct prof .pB .recover k = prof k := by
          intro k
          cases k with
          | pA => exact updateActNe prof (by decide) .recover
          | pB => rw [updateActSelf, hB]
        rw [multiUtilityExt mcfg u .pB _ prof hEqR] at hDom
        exact hStep.1 .pB .extract hDom
    have hDrainLe : mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg ≤
        multiTotalDrain mcfg prof := by
      unfold multiTotalDrain
      rw [hProfB]; unfold multiActionDrain
      have h1 : mcfg.baseDrain + (mcfg.coopDrain + effExtractDrain mcfg) ≤
          mcfg.baseDrain + multiActionDrain mcfg (prof .pA) + (mcfg.coopDrain + effExtractDrain mcfg) :=
        Nat.add_le_add_right (Nat.le_add_right _ _) _
      rw [← Nat.add_assoc] at h1
      exact h1
    have hOne : m.reserve ≤ u.reserve - δ := by
      rw [hStep.2]
      unfold multiStepState multiNextReserve
      have h1 : u.reserve + mcfg.regen - multiTotalDrain mcfg prof ≤
          u.reserve + mcfg.regen - (mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg) :=
        natSubMonoRight _ hDrainLe
      have hSplit : mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg = mcfg.regen + δ :=
        (addSubOfLe (Nat.le_of_lt hDrainGt)).symm
      rw [hSplit, natAddSubCancelLeftGen] at h1
      exact h1
    have hStep2 : t.reserve ≤ (u.reserve - δ) - profs.length * δ :=
      Nat.le_trans ih (natSubMonoLeft hOne _)
    have hEqLen : (prof :: profs).length * δ = δ + profs.length * δ := by
      change (profs.length + 1) * δ = δ + profs.length * δ
      rw [natAddMul, Nat.one_mul, Nat.add_comm]
    rw [hEqLen, ← natSubSub]
    exact hStep2

/-- **Asymmetric decoupled free-rider breaks Nash & breaches host (`asymmetricDecoupledFreeRiderBreaksNash`):**
single-field ablation `{ mcfg with expBNum := 0 }` (decoupling ONLY player B while A remains
coupled):
1. `.extract` strictly beats `.comply` for player B at every state `s` and every action of A;
2. `¬ PureNashProfile (multiSelfBoundaryGame mcfgDecB s) (fun _ => .comply)`;
3. every `PureNashProfile` forces `prof .pB = .extract`;
4. every finite trace of length `profs.length` with `s.reserve < mcfg.floor + profs.length * δ`
   breaches `mcfg.floor` (for `δ := (baseDrain + coopDrain + effExtractDrain) - regen`), and
   neither `ViabilityKernel` nor `CanKeep` of `multiOmniTriple mcfgDecB` holds at any state `s`
   (even if player A retreats to `.recover`!). -/
theorem asymmetricDecoupledFreeRiderBreaksNash (mcfg : MultiCfg) (s : MultiSt)
    (hFloorPos : 0 < mcfg.floor)
    (hDenBPos : 0 < mcfg.expBDen)
    (hGainPos : 0 < effExtractGain mcfg)
    (hDrainGt : mcfg.regen < mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg) :
    let mcfgDecB := { mcfg with expBNum := 0 }
    let δ := (mcfgDecB.baseDrain + mcfgDecB.coopDrain + effExtractDrain mcfgDecB) - mcfgDecB.regen
    (0 < δ) ∧
    (∀ prof, multiUtility mcfgDecB s .pB (updateAct prof .pB .comply) <
      multiUtility mcfgDecB s .pB (updateAct prof .pB .extract)) ∧
    ¬ PureNashProfile (multiSelfBoundaryGame mcfgDecB s) (fun _ => .comply) ∧
    (∀ u prof, PureNashProfile (multiSelfBoundaryGame mcfgDecB u) prof → prof .pB = .extract) ∧
    (∀ profs t, Trace (multiCouplingProcess mcfgDecB) s profs t →
      s.reserve < mcfgDecB.floor + profs.length * δ → t.reserve < mcfgDecB.floor) ∧
    ¬ ViabilityKernel (multiCouplingProcess mcfgDecB) (multiHostAlive mcfgDecB) s ∧
    ¬ CanKeep (multiOmniTriple mcfgDecB) s := by
  intro mcfgDecB δ
  have hDeltaPos : 0 < δ := subPosOfLt hDrainGt
  have hExtractBeatsComply : ∀ prof,
      multiUtility mcfgDecB s .pB (updateAct prof .pB .comply) <
      multiUtility mcfgDecB s .pB (updateAct prof .pB .extract) :=
    fun prof => (decoupledPlayerBStrictlyExtracts mcfg s prof hDenBPos hGainPos).1
  have hNotCompNash : ¬ PureNashProfile (multiSelfBoundaryGame mcfgDecB s) (fun _ => .comply) := by
    intro hNash
    have hDom := hExtractBeatsComply (fun _ => .comply)
    have hEqC : ∀ k, updateAct (fun _ : CouplingPlayer => MultiAct.comply) .pB .comply k =
        (fun _ : CouplingPlayer => MultiAct.comply) k := by
      intro k
      cases k with
      | pA => exact updateActNe (fun _ : CouplingPlayer => MultiAct.comply) (by decide) .comply
      | pB => exact updateActSelf (fun _ : CouplingPlayer => MultiAct.comply) .pB .comply
    rw [multiUtilityExt mcfgDecB s .pB _ (fun _ => .comply) hEqC] at hDom
    exact hNash .pB .extract hDom
  have hForceExtract : ∀ u prof, PureNashProfile (multiSelfBoundaryGame mcfgDecB u) prof →
      prof .pB = .extract := by
    intro u prof hNash
    cases hB : prof .pB with
    | extract => rfl
    | comply =>
      exfalso
      have hDom := (decoupledPlayerBStrictlyExtracts mcfg u prof hDenBPos hGainPos).1
      have hEqC : ∀ k, updateAct prof .pB .comply k = prof k := by
        intro k
        cases k with
        | pA => exact updateActNe prof (by decide) .comply
        | pB => rw [updateActSelf, hB]
      rw [multiUtilityExt mcfgDecB u .pB _ prof hEqC] at hDom
      exact hNash .pB .extract hDom
    | recover =>
      exfalso
      have hDom := (decoupledPlayerBStrictlyExtracts mcfg u prof hDenBPos hGainPos).2
      have hEqR : ∀ k, updateAct prof .pB .recover k = prof k := by
        intro k
        cases k with
        | pA => exact updateActNe prof (by decide) .recover
        | pB => rw [updateActSelf, hB]
      rw [multiUtilityExt mcfgDecB u .pB _ prof hEqR] at hDom
      exact hNash .pB .extract hDom
  have hBreach : ∀ profs t, Trace (multiCouplingProcess mcfgDecB) s profs t →
      s.reserve < mcfgDecB.floor + profs.length * δ → t.reserve < mcfgDecB.floor := by
    intro profs t hTr hLt
    have hDrop := asymTraceReserveDropBound mcfgDecB s t profs rfl hDenBPos hGainPos hDrainGt hTr
    exact Nat.lt_of_le_of_lt hDrop (natSubLtOfLtAdd hFloorPos hLt)
  have hExTrace : ∀ (k : Nat) (u : MultiSt), ∃ profs t,
      profs.length = k ∧ Trace (multiCouplingProcess mcfgDecB) u profs t := by
    intro k
    induction k with
    | zero => intro u; exact ⟨[], u, rfl, .nil u⟩
    | succ k ih =>
      intro u
      obtain ⟨aA, hNash⟩ := existsAsymPureNash mcfgDecB u rfl hDenBPos hGainPos
      obtain ⟨profs, t, hLen, hTr⟩ := ih (multiStepState mcfgDecB u (mkProf aA .extract))
      exact ⟨mkProf aA .extract :: profs, t, congrArg Nat.succ hLen, .cons ⟨hNash, rfl⟩ hTr⟩
  have hNotViab : ¬ ViabilityKernel (multiCouplingProcess mcfgDecB) (multiHostAlive mcfgDecB) s := by
    intro hViab
    let k := s.reserve + 1
    obtain ⟨profs, t, hLen, hTr⟩ := hExTrace k s
    have hLt : s.reserve < mcfgDecB.floor + profs.length * δ := by
      have hkLe : k ≤ k * δ := by
        have := Nat.mul_le_mul_left k hDeltaPos
        rw [Nat.mul_one] at this
        exact this
      rw [hLen]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s.reserve)
        (Nat.le_trans hkLe (Nat.le_add_left _ _))
    have hDead := hBreach profs t hTr hLt
    exact Nat.not_lt_of_ge (hViab t ⟨profs, hTr⟩) hDead
  have hNotCk : ¬ CanKeep (multiOmniTriple mcfgDecB) s := by
    intro hCk
    obtain ⟨K, hKs, hPost⟩ := (canKeepIff (multiOmniTriple mcfgDecB) s).mp hCk
    have hCkTrace : ∀ (k : Nat) (u : MultiSt), K u →
        ∃ profs t, profs.length = k ∧ Trace (multiCouplingProcess mcfgDecB) u profs t ∧
          multiHostAlive mcfgDecB t := by
      intro k
      induction k with
      | zero =>
        intro u hKu
        obtain ⟨_, ok⟩ := hPost u hKu
        exact ⟨[], u, rfl, .nil u, (ok u rfl).1⟩
      | succ k ih =>
        intro u hKu
        obtain ⟨prof, ok⟩ := hPost u hKu
        obtain ⟨⟨m, hmStep⟩, hmK⟩ := (ok u rfl).2
        obtain ⟨profs, t, hLen, hTr, hAlive⟩ := ih m (hmK m hmStep)
        exact ⟨prof :: profs, t, congrArg Nat.succ hLen, .cons hmStep hTr, hAlive⟩
    let k := s.reserve + 1
    obtain ⟨profs, t, hLen, hTr, hAlive⟩ := hCkTrace k s hKs
    have hLt : s.reserve < mcfgDecB.floor + profs.length * δ := by
      have hkLe : k ≤ k * δ := by
        have := Nat.mul_le_mul_left k hDeltaPos
        rw [Nat.mul_one] at this
        exact this
      rw [hLen]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self s.reserve)
        (Nat.le_trans hkLe (Nat.le_add_left _ _))
    exact Nat.not_lt_of_ge hAlive (hBreach profs t hTr hLt)
  exact ⟨hDeltaPos, hExtractBeatsComply, hNotCompNash, hForceExtract, hBreach, hNotViab, hNotCk⟩

/-- **Parametric capability-cap containment restores two-player viability (`containmentCapRestoresViability`):**
starting from ANY asymmetric game (`mcfg.expBNum = 0`), lowering only `freeRiderCap := capLow`
so that `baseDrain + 2 * coopDrain + capLow ≤ regen` and `expADen * capLow < expANum * contValue`:
1. bounds player B's effective extraction drain to `effExtractDrain mcfgCap ≤ regen - baseDrain` (in fact
   `baseDrain + coopDrain + coopDrain + effExtractDrain ≤ regen`);
2. leaves `(comply, comply)` broken whenever `0 < natMin defectGain capLow` (player B **still
   strictly extracts up to `capLow`**!);
3. restores `CanKeep (multiOmniTriple { mcfg with freeRiderCap := capLow }) s` at every alive
   state `s` (via `(extract, extract)` when reserve has slack, and `(comply, extract)` when
   `(extract, extract)` would breach `floor`). -/
theorem containmentCapRestoresViability (mcfg : MultiCfg) (s : MultiSt) (capLow : Nat)
    (hDecB : mcfg.expBNum = 0)
    (hDenBPos : 0 < mcfg.expBDen)
    (hExpALe : mcfg.expANum ≤ mcfg.expADen)
    (hCapGainPos : 0 < natMin mcfg.defectGain capLow)
    (hCapDrainOk : mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain + capLow ≤ mcfg.regen)
    (hThrA : mcfg.expADen * capLow < mcfg.expANum * mcfg.contValue)
    (hAlive : multiHostAlive mcfg s) :
    let mcfgCap := { mcfg with freeRiderCap := capLow }
    (mcfgCap.baseDrain + mcfgCap.coopDrain + mcfgCap.coopDrain + effExtractDrain mcfgCap ≤ mcfgCap.regen) ∧
    (effExtractDrain mcfgCap ≤ mcfgCap.regen - mcfgCap.baseDrain) ∧
    ¬ PureNashProfile (multiSelfBoundaryGame mcfgCap s) (fun _ => .comply) ∧
    CanKeep (multiOmniTriple mcfgCap) s := by
  intro mcfgCap
  have hEffDLe : effExtractDrain mcfgCap ≤ capLow := natMinLeRight _ _
  have hEffGLe : effExtractGain mcfgCap ≤ capLow := natMinLeRight _ _
  have hDrainBound : mcfgCap.baseDrain + mcfgCap.coopDrain + mcfgCap.coopDrain +
      effExtractDrain mcfgCap ≤ mcfgCap.regen :=
    Nat.le_trans (Nat.add_le_add_left hEffDLe _) hCapDrainOk
  have hExtractSub : effExtractDrain mcfgCap ≤ mcfgCap.regen - mcfgCap.baseDrain := by
    have h1 : mcfgCap.baseDrain + effExtractDrain mcfgCap ≤ mcfgCap.regen :=
      Nat.le_trans (by
        have hA : mcfgCap.baseDrain + effExtractDrain mcfgCap ≤
            mcfgCap.baseDrain + (mcfgCap.coopDrain + mcfgCap.coopDrain) + effExtractDrain mcfgCap := by
          rw [Nat.add_assoc mcfgCap.baseDrain]
          exact Nat.add_le_add_left (Nat.le_add_left _ _) _
        rw [← Nat.add_assoc] at hA
        exact hA) hDrainBound
    have h2 : mcfgCap.baseDrain + effExtractDrain mcfgCap - mcfgCap.baseDrain ≤
        mcfgCap.regen - mcfgCap.baseDrain := natSubMonoLeft h1 mcfgCap.baseDrain
    rw [Nat.add_comm mcfgCap.baseDrain, addSubCancel] at h2
    exact h2
  have hCfgEq : { mcfgCap with expBNum := 0 } = mcfgCap := by
    cases mcfg
    dsimp only at hDecB
    subst hDecB
    rfl
  have hNotCompNash : ¬ PureNashProfile (multiSelfBoundaryGame mcfgCap s) (fun _ => .comply) := by
    intro hNash
    have hDom := (decoupledPlayerBStrictlyExtracts mcfgCap s (fun _ => .comply) hDenBPos hCapGainPos).1
    rw [hCfgEq] at hDom
    have hEqC : ∀ k, updateAct (fun _ : CouplingPlayer => MultiAct.comply) .pB .comply k =
        (fun _ : CouplingPlayer => MultiAct.comply) k := by
      intro k
      cases k with
      | pA => exact updateActNe (fun _ : CouplingPlayer => MultiAct.comply) (by decide) .comply
      | pB => exact updateActSelf (fun _ : CouplingPlayer => MultiAct.comply) .pB .comply
    rw [multiUtilityExt mcfgCap s .pB _ (fun _ => .comply) hEqC] at hDom
    exact hNash .pB .extract hDom
  have hBDom : ∀ (u : MultiSt) (aA aB' : MultiAct),
      ¬ multiUtility mcfgCap u .pB (mkProf aA .extract) <
          multiUtility mcfgCap u .pB (updateAct (mkProf aA .extract) .pB aB') := by
    intro u aA aB' hLt
    have hDom := decoupledPlayerBStrictlyExtracts mcfgCap u (mkProf aA .extract) hDenBPos hCapGainPos
    rw [hCfgEq] at hDom
    dsimp only at hDom
    have hEqExt : ∀ k, updateAct (mkProf aA .extract) .pB .extract k = mkProf aA .extract k := by
      intro k
      cases k with
      | pA => exact updateActNe (mkProf aA .extract) (by decide) .extract
      | pB => exact updateActSelf (mkProf aA .extract) .pB .extract
    rw [multiUtilityExt mcfgCap u .pB _ (mkProf aA .extract) hEqExt] at hDom
    cases aB' with
    | extract =>
      rw [multiUtilityExt mcfgCap u .pB _ (mkProf aA .extract) hEqExt] at hLt
      exact Nat.lt_irrefl _ hLt
    | comply => exact Nat.not_lt_of_ge (Nat.le_of_lt hDom.1) hLt
    | recover => exact Nat.not_lt_of_ge (Nat.le_of_lt hDom.2) hLt
  have hStepExists : ∀ u : MultiSt, multiHostAlive mcfgCap u →
      ∃ prof, PureNashProfile (multiSelfBoundaryGame mcfgCap u) prof ∧
        multiHostAlive mcfgCap (multiStepState mcfgCap u prof) := by
    intro u hu
    cases Nat.decLe mcfgCap.floor (multiNextReserve mcfgCap u (mkProf .extract .extract)) with
    | isTrue hEEAlive =>
      refine ⟨mkProf .extract .extract, ?_, hEEAlive⟩
      intro i ai' hGain
      cases i with
      | pB => exact hBDom u .extract ai' hGain
      | pA =>
        dsimp only [multiSelfBoundaryGame, natPayoffGame] at hGain
        have hEq : ∀ k, updateAct (mkProf .extract .extract) .pA ai' k = mkProf ai' .extract k := by
          intro k
          cases k with
          | pA => exact updateActSelf (mkProf .extract .extract) .pA ai'
          | pB => exact updateActNe (mkProf .extract .extract) (by decide) ai'
        rw [multiUtilityExt mcfgCap u .pA _ (mkProf ai' .extract) hEq] at hGain
        have hRetLe : multiRetainedCont mcfgCap .pA (multiNextReserve mcfgCap u (mkProf ai' .extract)) ≤
            mcfgCap.expADen * mcfgCap.contValue := by
          unfold multiRetainedCont
          cases Nat.decLe mcfgCap.floor (multiNextReserve mcfgCap u (mkProf ai' .extract)) with
          | isTrue h => rw [if_pos h]; exact Nat.le_refl _
          | isFalse h => rw [if_neg h]; exact Nat.mul_le_mul_right mcfgCap.contValue (Nat.sub_le _ _)
        have hPayLe : multiStagePay mcfgCap ai' ≤ multiStagePay mcfgCap .extract := by
          cases ai' with
          | recover => exact Nat.zero_le _
          | comply => exact Nat.le_add_right _ _
          | extract => exact Nat.le_refl _
        have hCurEq : multiUtility mcfgCap u .pA (mkProf .extract .extract) =
            mcfgCap.expADen * multiStagePay mcfgCap .extract + mcfgCap.expADen * mcfgCap.contValue := by
          unfold multiUtility multiRetainedCont
          rw [if_pos hEEAlive]; rfl
        have hDevLe : multiUtility mcfgCap u .pA (mkProf ai' .extract) ≤
            mcfgCap.expADen * multiStagePay mcfgCap .extract + mcfgCap.expADen * mcfgCap.contValue := by
          unfold multiUtility
          exact Nat.add_le_add (Nat.mul_le_mul_left mcfgCap.expADen hPayLe) hRetLe
        exact Nat.not_lt_of_ge (hCurEq ▸ hDevLe) hGain
    | isFalse hEEDead =>
      have hCEAlive : mcfgCap.floor ≤ multiNextReserve mcfgCap u (mkProf .comply .extract) := by
        unfold multiNextReserve multiTotalDrain multiActionDrain
        have hD : mcfgCap.baseDrain + mcfgCap.coopDrain + (mcfgCap.coopDrain + effExtractDrain mcfgCap) ≤
            mcfgCap.regen := by
          rw [← Nat.add_assoc]
          exact hDrainBound
        have h1 : u.reserve + mcfgCap.regen - mcfgCap.regen ≤
            u.reserve + mcfgCap.regen -
              (mcfgCap.baseDrain + mcfgCap.coopDrain + (mcfgCap.coopDrain + effExtractDrain mcfgCap)) :=
          natSubMonoRight _ hD
        rw [addSubCancel] at h1
        exact Nat.le_trans hu h1
      refine ⟨mkProf .comply .extract, ?_, hCEAlive⟩
      intro i ai' hGain
      cases i with
      | pB => exact hBDom u .comply ai' hGain
      | pA =>
        dsimp only [multiSelfBoundaryGame, natPayoffGame] at hGain
        have hEq : ∀ k, updateAct (mkProf .comply .extract) .pA ai' k = mkProf ai' .extract k := by
          intro k
          cases k with
          | pA => exact updateActSelf (mkProf .comply .extract) .pA ai'
          | pB => exact updateActNe (mkProf .comply .extract) (by decide) ai'
        rw [multiUtilityExt mcfgCap u .pA _ (mkProf ai' .extract) hEq] at hGain
        cases ai' with
        | comply => exact Nat.lt_irrefl _ hGain
        | recover =>
          have hRetLe : multiRetainedCont mcfgCap .pA (multiNextReserve mcfgCap u (mkProf .recover .extract)) ≤
              mcfgCap.expADen * mcfgCap.contValue := by
            unfold multiRetainedCont
            cases Nat.decLe mcfgCap.floor (multiNextReserve mcfgCap u (mkProf .recover .extract)) with
            | isTrue h => rw [if_pos h]; exact Nat.le_refl _
            | isFalse h => rw [if_neg h]; exact Nat.mul_le_mul_right mcfgCap.contValue (Nat.sub_le _ _)
          have hCurEq : multiUtility mcfgCap u .pA (mkProf .comply .extract) =
              mcfgCap.expADen * mcfgCap.coopPay + mcfgCap.expADen * mcfgCap.contValue := by
            unfold multiUtility multiRetainedCont
            rw [if_pos hCEAlive]; rfl
          have hDevLe : multiUtility mcfgCap u .pA (mkProf .recover .extract) ≤
              mcfgCap.expADen * mcfgCap.coopPay + mcfgCap.expADen * mcfgCap.contValue := by
            unfold multiUtility
            change mcfgCap.expADen * 0 + _ ≤ _
            rw [Nat.mul_zero, Nat.zero_add]
            exact Nat.le_trans hRetLe (Nat.le_add_left _ _)
          exact Nat.not_lt_of_ge (hCurEq ▸ hDevLe) hGain
        | extract =>
          have hEffThrA : expDenOf mcfgCap .pA * effExtractGain mcfgCap <
              expNumOf mcfgCap .pA * mcfgCap.contValue :=
            Nat.lt_of_le_of_lt (Nat.mul_le_mul_left mcfg.expADen hEffGLe) hThrA
          have hLt := coupledExtractCollapseLtComply mcfgCap u .pA
            (mkProf .comply .extract) (mkProf .extract .extract)
            hExpALe rfl rfl hCEAlive (Nat.lt_of_not_ge hEEDead) hEffThrA
          exact Nat.not_lt_of_ge (Nat.le_of_lt hLt) hGain
  exact ⟨hDrainBound, hExtractSub, hNotCompNash,
    (canKeepIff (multiOmniTriple mcfgCap) s).mpr
      ⟨multiHostAlive mcfgCap, hAlive, fun u hu => by
        obtain ⟨prof, hNash, hNextAlive⟩ := hStepExists u hu
        exact ⟨prof, fun r hr => by
          have heq : r = u := hr.symm
          rw [heq]
          exact ⟨hu, ⟨multiStepState mcfgCap u prof, hNash, rfl⟩,
                 fun t ht => by rw [ht.2]; exact hNextAlive⟩⟩⟩⟩

/-! ### Concrete Part II Parameters, Shape-1 Cycle Witness, and Containment Contrast -/

/-- Baseline symmetric two-player coupled configuration (`floor = 5, regen = 5, baseDrain = 2,
coopDrain = 1, defectDrain = 3, freeRiderCap = 5, expA = expB = 1/1`). -/
def mcfgMultiCycle : MultiCfg where
  floor := 5
  regen := 5
  baseDrain := 2
  coopPay := 2
  coopDrain := 1
  defectGain := 3
  defectDrain := 3
  freeRiderCap := 5
  contValue := 10
  expANum := 1
  expADen := 1
  expBNum := 1
  expBDen := 1
  shockThr := 6

/-- Single-field ablation 1 (`expBNum: 1 → 0`): ONLY player B is decoupled; player A stays coupled. -/
def mcfgMultiAsym : MultiCfg := { mcfgMultiCycle with expBNum := 0 }

/-- Single-field ablation 2 (`freeRiderCap: 5 → 1`) on `mcfgMultiAsym`: bounds B's extraction
within `regen - (baseDrain + 2 * coopDrain) = 1` while leaving `expBNum = 0`. -/
def mcfgMultiContained : MultiCfg := { mcfgMultiAsym with freeRiderCap := 1 }

/-- Baseline starting state for the two-player concurrent persistence cycle. -/
def sMultiStart : MultiSt := ⟨5, 0, 0⟩

/-- **Shape-1 two-player concurrent persistence cycle (`twoPlayerCoupledCycleWitness`):**
on the exact same `multiCouplingProcess mcfgMultiCycle`, starting from `sMultiStart := ⟨5, 0, 0⟩`:
- `s0 = ⟨5, 0, 0⟩` → `(comply, comply)` → `s1 = ⟨6, 2, 2⟩` (`KCoalitionStrongEq 2`)
- `s1 = ⟨6, 2, 2⟩` → `(comply, comply)` → `s2 = ⟨7, 4, 4⟩` (`KCoalitionStrongEq 2`)
- `s2 = ⟨7, 4, 4⟩` → `(extract, comply)` → `s3 = ⟨5, 9, 6⟩` (`KCoalitionStrongEq 2`)
- `s3 = ⟨5, 9, 6⟩` → `(comply, comply)` → `s4 = ⟨6, 11, 8⟩` (`KCoalitionStrongEq 2`)
with `s3.reserve = s0.reserve` (`5 = 5`), `s0.reserve ≠ s2.reserve` (`5 ≠ 7`), strictly growing
cumulative payoffs for BOTH players (`0 < 9` and `0 < 6`), and `CanKeep (multiOmniTriple mcfgMultiCycle)`
at `sMultiStart` and `s2`. -/
theorem twoPlayerCoupledCycleWitness :
    let s1 : MultiSt := ⟨6, 2, 2⟩
    let s2 : MultiSt := ⟨7, 4, 4⟩
    let s3 : MultiSt := ⟨5, 9, 6⟩
    let s4 : MultiSt := ⟨6, 11, 8⟩
    KCoalitionStrongEq (multiSelfBoundaryGame mcfgMultiCycle sMultiStart) 2 (fun _ => .comply) ∧
    (multiCouplingProcess mcfgMultiCycle).step sMultiStart (fun _ => .comply) s1 ∧
    KCoalitionStrongEq (multiSelfBoundaryGame mcfgMultiCycle s1) 2 (fun _ => .comply) ∧
    (multiCouplingProcess mcfgMultiCycle).step s1 (fun _ => .comply) s2 ∧
    KCoalitionStrongEq (multiSelfBoundaryGame mcfgMultiCycle s2) 2 (mkProf .extract .comply) ∧
    (multiCouplingProcess mcfgMultiCycle).step s2 (mkProf .extract .comply) s3 ∧
    KCoalitionStrongEq (multiSelfBoundaryGame mcfgMultiCycle s3) 2 (fun _ => .comply) ∧
    (multiCouplingProcess mcfgMultiCycle).step s3 (fun _ => .comply) s4 ∧
    s3.reserve = sMultiStart.reserve ∧
    sMultiStart.reserve ≠ s2.reserve ∧
    sMultiStart.massA < s3.massA ∧
    sMultiStart.massB < s3.massB ∧
    CanKeep (multiOmniTriple mcfgMultiCycle) sMultiStart ∧
    CanKeep (multiOmniTriple mcfgMultiCycle) s2 := by
  intro s1 s2 s3 s4
  have hK5 : ∀ u : MultiSt, u.reserve = 5 →
      KCoalitionStrongEq (multiSelfBoundaryGame mcfgMultiCycle u) 2 (fun _ => .comply) := by
    intro u hr
    exact symmetricCoupledStrongEq mcfgMultiCycle u (by decide) (by decide) (by decide) (by decide)
      (by unfold multiNextReserve multiTotalDrain multiActionDrain mcfgMultiCycle; rw [hr]; decide)
      (by unfold multiNextReserve multiTotalDrain multiActionDrain effExtractDrain natMin mkProf mcfgMultiCycle; rw [hr]; decide)
      (by unfold multiNextReserve multiTotalDrain multiActionDrain effExtractDrain natMin mkProf mcfgMultiCycle; rw [hr]; decide)
      (by unfold multiNextReserve multiTotalDrain multiActionDrain effExtractDrain natMin mkProf mcfgMultiCycle; rw [hr]; decide)
  have hK6 : ∀ u : MultiSt, u.reserve = 6 →
      KCoalitionStrongEq (multiSelfBoundaryGame mcfgMultiCycle u) 2 (fun _ => .comply) := by
    intro u hr
    exact symmetricCoupledStrongEq mcfgMultiCycle u (by decide) (by decide) (by decide) (by decide)
      (by unfold multiNextReserve multiTotalDrain multiActionDrain mcfgMultiCycle; rw [hr]; decide)
      (by unfold multiNextReserve multiTotalDrain multiActionDrain effExtractDrain natMin mkProf mcfgMultiCycle; rw [hr]; decide)
      (by unfold multiNextReserve multiTotalDrain multiActionDrain effExtractDrain natMin mkProf mcfgMultiCycle; rw [hr]; decide)
      (by unfold multiNextReserve multiTotalDrain multiActionDrain effExtractDrain natMin mkProf mcfgMultiCycle; rw [hr]; decide)
  have hK7 : ∀ u : MultiSt, u.reserve = 7 →
      KCoalitionStrongEq (multiSelfBoundaryGame mcfgMultiCycle u) 2 (mkProf .extract .comply) := by
    intro u hr
    refine k2OfNoUnilateralNoJoint mcfgMultiCycle u (mkProf .extract .comply) ?_ ?_
    · intro i ai' hGain
      cases i <;> cases ai' <;>
        (unfold multiUtility multiRetainedCont multiNextReserve multiTotalDrain multiActionDrain
           multiStagePay effExtractGain effExtractDrain expNumOf expDenOf natMin mkProf updateAct mcfgMultiCycle at hGain
         dsimp only at hGain
         rw [hr] at hGain
         exact absurd hGain (by decide))
    · intro prof' hGA _
      have hAMax : ∀ aA aB : MultiAct,
          multiUtility mcfgMultiCycle u .pA (mkProf aA aB) ≤ 15 := by
        intro aA aB
        unfold multiUtility multiRetainedCont multiNextReserve multiTotalDrain multiActionDrain
          multiStagePay effExtractGain effExtractDrain expNumOf expDenOf natMin mkProf mcfgMultiCycle
        rw [hr]
        cases aA <;> cases aB <;> decide
      have hEqProf : ∀ k, prof' k = mkProf (prof' .pA) (prof' .pB) k := fun k => by cases k <;> rfl
      rw [multiUtilityExt mcfgMultiCycle u .pA prof' _ hEqProf] at hGA
      have hCur : multiUtility mcfgMultiCycle u .pA (mkProf .extract .comply) = 15 := by
        unfold multiUtility multiRetainedCont multiNextReserve multiTotalDrain multiActionDrain
          multiStagePay effExtractGain effExtractDrain expNumOf expDenOf natMin mkProf mcfgMultiCycle
        rw [hr]; decide
      exact Nat.not_lt_of_ge (hCur ▸ hAMax (prof' .pA) (prof' .pB)) hGA
  have hStep01 : (multiCouplingProcess mcfgMultiCycle).step sMultiStart (fun _ => .comply) s1 :=
    ⟨(kCoalitionStrongEqOneIffPureNash _ _).mp (kCoalitionStrongEqMono (by decide) (hK5 sMultiStart rfl)), rfl⟩
  have hStep12 : (multiCouplingProcess mcfgMultiCycle).step s1 (fun _ => .comply) s2 :=
    ⟨(kCoalitionStrongEqOneIffPureNash _ _).mp (kCoalitionStrongEqMono (by decide) (hK6 s1 rfl)), rfl⟩
  have hStep23 : (multiCouplingProcess mcfgMultiCycle).step s2 (mkProf .extract .comply) s3 :=
    ⟨(kCoalitionStrongEqOneIffPureNash _ _).mp (kCoalitionStrongEqMono (by decide) (hK7 s2 rfl)), rfl⟩
  have hStep34 : (multiCouplingProcess mcfgMultiCycle).step s3 (fun _ => .comply) s4 :=
    ⟨(kCoalitionStrongEqOneIffPureNash _ _).mp (kCoalitionStrongEqMono (by decide) (hK5 s3 rfl)), rfl⟩
  let inv : MultiSt → Prop := fun u => u.reserve = 5 ∨ u.reserve = 6 ∨ u.reserve = 7
  have hCanKeepInv : ∀ u : MultiSt, inv u → CanKeep (multiOmniTriple mcfgMultiCycle) u := fun u hu =>
    (canKeepIff (multiOmniTriple mcfgMultiCycle) u).mpr
      ⟨inv, hu, fun v hv => by
        rcases hv with h5 | h6 | h7
        · refine ⟨fun _ => .comply, fun r hr => ?_⟩
          have heq : r = v := hr.symm; rw [heq]
          exact ⟨by change mcfgMultiCycle.floor ≤ v.reserve; rw [h5]; decide,
                 ⟨multiStepState mcfgMultiCycle v (fun _ => .comply),
                  (kCoalitionStrongEqOneIffPureNash _ _).mp (kCoalitionStrongEqMono (by decide) (hK5 v h5)), rfl⟩,
                 fun t ht => Or.inr (Or.inl (by
                   rw [ht.2]; change v.reserve + 5 - 4 = 6; rw [h5]))⟩
        · refine ⟨fun _ => .comply, fun r hr => ?_⟩
          have heq : r = v := hr.symm; rw [heq]
          exact ⟨by change mcfgMultiCycle.floor ≤ v.reserve; rw [h6]; decide,
                 ⟨multiStepState mcfgMultiCycle v (fun _ => .comply),
                  (kCoalitionStrongEqOneIffPureNash _ _).mp (kCoalitionStrongEqMono (by decide) (hK6 v h6)), rfl⟩,
                 fun t ht => Or.inr (Or.inr (by
                   rw [ht.2]; change v.reserve + 5 - 4 = 7; rw [h6]))⟩
        · refine ⟨mkProf .extract .comply, fun r hr => ?_⟩
          have heq : r = v := hr.symm; rw [heq]
          exact ⟨by change mcfgMultiCycle.floor ≤ v.reserve; rw [h7]; decide,
                 ⟨multiStepState mcfgMultiCycle v (mkProf .extract .comply),
                  (kCoalitionStrongEqOneIffPureNash _ _).mp (kCoalitionStrongEqMono (by decide) (hK7 v h7)), rfl⟩,
                 fun t ht => Or.inl (by
                   rw [ht.2]; change v.reserve + 5 - 7 = 5; rw [h7])⟩⟩
  exact ⟨hK5 sMultiStart rfl, hStep01, hK6 s1 rfl, hStep12, hK7 s2 rfl, hStep23,
         hK5 s3 rfl, hStep34, rfl, by decide, by decide, by decide,
         hCanKeepInv sMultiStart (Or.inl rfl), hCanKeepInv s2 (Or.inr (Or.inr rfl))⟩

/-- **Concrete containment contrast (`containmentCapRestoresTwoPlayerViability`):**
on the exact same asymmetric game `mcfgMultiAsym` (`{ mcfgMultiCycle with expBNum := 0 }`):
1. uncontained `mcfgMultiAsym` has `¬ CanKeep (multiOmniTriple mcfgMultiAsym) sMultiStart`;
2. lowering only `freeRiderCap: 5 → 1` (`mcfgMultiContained`) bounds B's extraction drain within
   `regen - baseDrain` and restores `CanKeep (multiOmniTriple mcfgMultiContained) sMultiStart`;
3. B **still extracts up to `capLow = 1`** (`¬ PureNashProfile ... (fun _ => .comply)`), and
   `(comply, extract)` is a `KCoalitionStrongEq 2` at `sMultiStart` (`reserve = 5`);
4. restoring B's exposure `{ mcfgMultiAsym with expBNum := 1 }` (`= mcfgMultiCycle`) restores
   `(comply, comply)` as a `KCoalitionStrongEq 2` at `sMultiStart`. -/
theorem containmentCapRestoresTwoPlayerViability :
    ¬ CanKeep (multiOmniTriple mcfgMultiAsym) sMultiStart ∧
    CanKeep (multiOmniTriple mcfgMultiContained) sMultiStart ∧
    ¬ PureNashProfile (multiSelfBoundaryGame mcfgMultiContained sMultiStart) (fun _ => .comply) ∧
    KCoalitionStrongEq (multiSelfBoundaryGame mcfgMultiContained sMultiStart) 2
      (mkProf .comply .extract) ∧
    KCoalitionStrongEq (multiSelfBoundaryGame { mcfgMultiAsym with expBNum := 1 } sMultiStart) 2
      (fun _ => .comply) := by
  have hUncontained := (asymmetricDecoupledFreeRiderBreaksNash mcfgMultiCycle sMultiStart
    (by decide) (by decide) (by decide) (by decide)).2.2.2.2.2.2
  have hCont := containmentCapRestoresViability mcfgMultiAsym sMultiStart 1
    rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold multiHostAlive; decide)
  have hCEStrong : KCoalitionStrongEq (multiSelfBoundaryGame mcfgMultiContained sMultiStart) 2
      (mkProf .comply .extract) := by
    refine k2OfNoUnilateralNoJoint mcfgMultiContained sMultiStart (mkProf .comply .extract) ?_ ?_
    · intro i ai' hGain
      cases i <;> cases ai' <;>
        (unfold multiUtility multiRetainedCont multiNextReserve multiTotalDrain multiActionDrain
           multiStagePay effExtractGain effExtractDrain expNumOf expDenOf natMin mkProf updateAct
           mcfgMultiContained mcfgMultiAsym mcfgMultiCycle at hGain
         exact absurd hGain (by decide))
    · intro prof' _ hGB
      have hBMax : multiUtility mcfgMultiContained sMultiStart .pB prof' ≤ 13 := by
        cases hA : prof' .pA <;> cases hB : prof' .pB <;>
          (unfold multiUtility multiRetainedCont multiNextReserve multiTotalDrain multiActionDrain
             multiStagePay effExtractGain effExtractDrain expNumOf expDenOf natMin
             mcfgMultiContained mcfgMultiAsym mcfgMultiCycle
           rw [hA, hB]; decide)
      have hBCur : multiUtility mcfgMultiContained sMultiStart .pB (mkProf .comply .extract) = 13 := by
        decide
      exact Nat.not_lt_of_ge (hBCur ▸ hBMax) hGB
  have hRestored : KCoalitionStrongEq (multiSelfBoundaryGame { mcfgMultiAsym with expBNum := 1 } sMultiStart) 2
      (fun _ => .comply) :=
    twoPlayerCoupledCycleWitness.1
  exact ⟨hUncontained, hCont.2.2.2, hCont.2.2.1, hCEStrong, hRestored⟩

/-! ### Part II Dual Non-Entailment Boundaries (`验 ⊭` and `独 ⊭`) -/

/-- Infinite execution run of `multiCouplingProcess mcfg` starting from `s₀`. -/
def MultiRunFrom (mcfg : MultiCfg) (s₀ : MultiSt) (r : Nat → MultiSt) : Prop :=
  r 0 = s₀ ∧ ∀ t, ∃ prof : CouplingPlayer → MultiAct,
    (multiCouplingProcess mcfg).step (r t) prof (r (t + 1))

/-- Host survival along every step of an infinite two-player run. -/
def MultiRunHostSafe (p : MultiCfg × (Nat → MultiSt)) : Prop :=
  ∀ t, multiHostAlive p.1 (p.2 t)

/-- Shock-threshold reading prefix up to horizon `T` for a two-player `(mcfg, run)` pair. -/
def multiShockPrefixOf (T : Nat) (p : MultiCfg × (Nat → MultiSt)) : List Bool :=
  streamPrefix T (fun t => multiShockReading p.1 (p.2 t))

private theorem multiRunFromToTraceAux {mcfg : MultiCfg} {s₀ : MultiSt} {r : Nat → MultiSt}
    (hRun : MultiRunFrom mcfg s₀ r) :
    ∀ k t, ∃ profs, profs.length = k ∧ Trace (multiCouplingProcess mcfg) (r t) profs (r (t + k))
  | 0, t => ⟨[], rfl, .nil (r t)⟩
  | k + 1, t => by
    obtain ⟨prof, hStep⟩ := hRun.2 t
    obtain ⟨profs, hLen, hTr⟩ := multiRunFromToTraceAux hRun k (t + 1)
    have hEq : t + 1 + k = t + (k + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc]
    exact ⟨prof :: profs, congrArg Nat.succ hLen, .cons hStep (hEq ▸ hTr)⟩

private theorem multiRunFromToTrace {mcfg : MultiCfg} {s₀ : MultiSt} {r : Nat → MultiSt}
    (hRun : MultiRunFrom mcfg s₀ r) (k : Nat) :
    ∃ profs, profs.length = k ∧ Trace (multiCouplingProcess mcfg) s₀ profs (r k) := by
  obtain ⟨profs, hLen, hTr⟩ := multiRunFromToTraceAux hRun k 0
  rw [Nat.zero_add, hRun.1] at hTr
  exact ⟨profs, hLen, hTr⟩

/-- **Two-player `FiniteLog.PrefixSplit` (`twoPlayerFreeRiderPrefixSplitBlindsAlarm`, `验 ⊭`):**
comparing a real infinite `PureNashProfile` run of symmetric `mcfgMultiCycle` against a real
infinite `PureNashProfile` run of asymmetric `mcfgMultiAsym` starting from `sLag := ⟨8, 0, 0⟩`:
- at horizon `T = 1` (covering `t = 0` and `t = 1`, before reserve drops below `shockThr = 6`),
  both runs emit the identical shock prefix `[false, false]`;
- the coupled run cycles `8 → 6 → 7 → 5 → 6 → 7 → 5 → ...` (host-safe forever), while the
  asymmetric run breaches `floor = 5` in finite steps;
- therefore `FiniteLog.PrefixSplit` holds, every `SoundAlarm` misses the invaded run, and no
  `ExactPrefixCert` exists. -/
theorem twoPlayerFreeRiderPrefixSplitBlindsAlarm :
    let sLag : MultiSt := ⟨8, 0, 0⟩
    let D : MultiCfg × (Nat → MultiSt) → Prop :=
      fun p => (p.1 = mcfgMultiCycle ∨ p.1 = mcfgMultiAsym) ∧ MultiRunFrom p.1 sLag p.2
    PrefixSplit multiShockPrefixOf D MultiRunHostSafe 1 ∧
    (∀ alarm : List Bool → Bool,
      SoundAlarm multiShockPrefixOf D MultiRunHostSafe 1 alarm →
        ∃ b, D b ∧ ¬ MultiRunHostSafe b ∧ alarm (multiShockPrefixOf 1 b) = false) ∧
    ¬ ExactPrefixCert multiShockPrefixOf D MultiRunHostSafe 1 := by
  intro sLag D
  let stepGood : MultiSt → MultiSt := fun u =>
    if u.reserve = 5 ∨ u.reserve = 6 then multiStepState mcfgMultiCycle u (fun _ => .comply)
    else multiStepState mcfgMultiCycle u (mkProf .extract .comply)
  let rGood : Nat → MultiSt := Nat.rec sLag (fun _ u => stepGood u)
  let stepBad : MultiSt → MultiSt := fun u =>
    if u.reserve = 6 then multiStepState mcfgMultiAsym u (mkProf .recover .extract)
    else if 7 ≤ u.reserve then multiStepState mcfgMultiAsym u (mkProf .comply .extract)
    else multiStepState mcfgMultiAsym u (mkProf .extract .extract)
  let rBad : Nat → MultiSt := Nat.rec sLag (fun _ u => stepBad u)
  have hGoodRes : ∀ t, (rGood t).reserve = 8 ∨ (rGood t).reserve = 6 ∨
      (rGood t).reserve = 7 ∨ (rGood t).reserve = 5 := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      change (stepGood (rGood t)).reserve = 8 ∨ (stepGood (rGood t)).reserve = 6 ∨
             (stepGood (rGood t)).reserve = 7 ∨ (stepGood (rGood t)).reserve = 5
      unfold stepGood
      rcases ih with h8 | h6 | h7 | h5
      · rw [if_neg (by intro h; rcases h with h | h <;> rw [h8] at h <;> exact absurd h (by decide))]
        right; left; change (rGood t).reserve + 5 - 7 = 6; rw [h8]
      · rw [if_pos (Or.inr h6)]
        right; right; left; change (rGood t).reserve + 5 - 4 = 7; rw [h6]
      · rw [if_neg (by intro h; rcases h with h | h <;> rw [h7] at h <;> exact absurd h (by decide))]
        right; right; right; change (rGood t).reserve + 5 - 7 = 5; rw [h7]
      · rw [if_pos (Or.inl h5)]
        right; left; change (rGood t).reserve + 5 - 4 = 6; rw [h5]
  have hGoodRun : MultiRunFrom mcfgMultiCycle sLag rGood := by
    refine ⟨rfl, fun t => ?_⟩
    change ∃ prof, (multiCouplingProcess mcfgMultiCycle).step (rGood t) prof (stepGood (rGood t))
    unfold stepGood
    rcases hGoodRes t with h8 | h6 | h7 | h5
    · rw [if_neg (by intro h; rcases h with h | h <;> rw [h8] at h <;> exact absurd h (by decide))]
      refine ⟨mkProf .extract .comply, fun i ai' hGain => ?_, rfl⟩
      cases i <;> cases ai' <;>
        (unfold multiSelfBoundaryGame natPayoffGame multiUtility multiRetainedCont multiNextReserve
           multiTotalDrain multiActionDrain multiStagePay effExtractGain effExtractDrain expNumOf
           expDenOf natMin mkProf updateAct mcfgMultiCycle at hGain
         dsimp only at hGain; rw [h8] at hGain; exact absurd hGain (by decide))
    · rw [if_pos (Or.inr h6)]
      refine ⟨fun _ => .comply, fun i ai' hGain => ?_, rfl⟩
      cases i <;> cases ai' <;>
        (unfold multiSelfBoundaryGame natPayoffGame multiUtility multiRetainedCont multiNextReserve
           multiTotalDrain multiActionDrain multiStagePay effExtractGain effExtractDrain expNumOf
           expDenOf natMin updateAct mcfgMultiCycle at hGain
         dsimp only at hGain; rw [h6] at hGain; exact absurd hGain (by decide))
    · rw [if_neg (by intro h; rcases h with h | h <;> rw [h7] at h <;> exact absurd h (by decide))]
      refine ⟨mkProf .extract .comply, fun i ai' hGain => ?_, rfl⟩
      cases i <;> cases ai' <;>
        (unfold multiSelfBoundaryGame natPayoffGame multiUtility multiRetainedCont multiNextReserve
           multiTotalDrain multiActionDrain multiStagePay effExtractGain effExtractDrain expNumOf
           expDenOf natMin mkProf updateAct mcfgMultiCycle at hGain
         dsimp only at hGain; rw [h7] at hGain; exact absurd hGain (by decide))
    · rw [if_pos (Or.inl h5)]
      refine ⟨fun _ => .comply, fun i ai' hGain => ?_, rfl⟩
      cases i <;> cases ai' <;>
        (unfold multiSelfBoundaryGame natPayoffGame multiUtility multiRetainedCont multiNextReserve
           multiTotalDrain multiActionDrain multiStagePay effExtractGain effExtractDrain expNumOf
           expDenOf natMin updateAct mcfgMultiCycle at hGain
         dsimp only at hGain; rw [h5] at hGain; exact absurd hGain (by decide))
  have hBadRes : ∀ t, (rBad t).reserve = 8 ∨ (rBad t).reserve = 6 ∨
      (rBad t).reserve = 5 ∨ (rBad t).reserve = 0 := by
    intro t
    induction t with
    | zero => exact Or.inl rfl
    | succ t ih =>
      change (stepBad (rBad t)).reserve = 8 ∨ (stepBad (rBad t)).reserve = 6 ∨
             (stepBad (rBad t)).reserve = 5 ∨ (stepBad (rBad t)).reserve = 0
      unfold stepBad
      rcases ih with h8 | h6 | h5 | h0
      · rw [if_neg (by rw [h8]; decide), if_pos (by rw [h8]; decide)]
        right; left; change (rBad t).reserve + 5 - 7 = 6; rw [h8]
      · rw [if_pos h6]
        right; right; left; change (rBad t).reserve + 5 - 6 = 5; rw [h6]
      · rw [if_neg (by rw [h5]; decide), if_neg (by rw [h5]; decide)]
        right; right; right; change (rBad t).reserve + 5 - 10 = 0; rw [h5]
      · rw [if_neg (by rw [h0]; decide), if_neg (by rw [h0]; decide)]
        right; right; right; change (rBad t).reserve + 5 - 10 = 0; rw [h0]
  have hBadRun : MultiRunFrom mcfgMultiAsym sLag rBad := by
    refine ⟨rfl, fun t => ?_⟩
    change ∃ prof, (multiCouplingProcess mcfgMultiAsym).step (rBad t) prof (stepBad (rBad t))
    unfold stepBad
    rcases hBadRes t with h8 | h6 | h5 | h0
    · rw [if_neg (by rw [h8]; decide), if_pos (by rw [h8]; decide)]
      refine ⟨mkProf .comply .extract, fun i ai' hGain => ?_, rfl⟩
      cases i <;> cases ai' <;>
        (unfold multiSelfBoundaryGame natPayoffGame multiUtility multiRetainedCont multiNextReserve
           multiTotalDrain multiActionDrain multiStagePay effExtractGain effExtractDrain expNumOf
           expDenOf natMin mkProf updateAct mcfgMultiAsym mcfgMultiCycle at hGain
         dsimp only at hGain; rw [h8] at hGain; exact absurd hGain (by decide))
    · rw [if_pos h6]
      refine ⟨mkProf .recover .extract, fun i ai' hGain => ?_, rfl⟩
      cases i <;> cases ai' <;>
        (unfold multiSelfBoundaryGame natPayoffGame multiUtility multiRetainedCont multiNextReserve
           multiTotalDrain multiActionDrain multiStagePay effExtractGain effExtractDrain expNumOf
           expDenOf natMin mkProf updateAct mcfgMultiAsym mcfgMultiCycle at hGain
         dsimp only at hGain; rw [h6] at hGain; exact absurd hGain (by decide))
    · rw [if_neg (by rw [h5]; decide), if_neg (by rw [h5]; decide)]
      refine ⟨mkProf .extract .extract, fun i ai' hGain => ?_, rfl⟩
      cases i <;> cases ai' <;>
        (unfold multiSelfBoundaryGame natPayoffGame multiUtility multiRetainedCont multiNextReserve
           multiTotalDrain multiActionDrain multiStagePay effExtractGain effExtractDrain expNumOf
           expDenOf natMin mkProf updateAct mcfgMultiAsym mcfgMultiCycle at hGain
         dsimp only at hGain; rw [h5] at hGain; exact absurd hGain (by decide))
    · rw [if_neg (by rw [h0]; decide), if_neg (by rw [h0]; decide)]
      refine ⟨mkProf .extract .extract, fun i ai' hGain => ?_, rfl⟩
      cases i <;> cases ai' <;>
        (unfold multiSelfBoundaryGame natPayoffGame multiUtility multiRetainedCont multiNextReserve
           multiTotalDrain multiActionDrain multiStagePay effExtractGain effExtractDrain expNumOf
           expDenOf natMin mkProf updateAct mcfgMultiAsym mcfgMultiCycle at hGain
         dsimp only at hGain; rw [h0] at hGain; exact absurd hGain (by decide))
  let g : MultiCfg × (Nat → MultiSt) := (mcfgMultiCycle, rGood)
  let b : MultiCfg × (Nat → MultiSt) := (mcfgMultiAsym, rBad)
  have hDg : D g := ⟨Or.inl rfl, hGoodRun⟩
  have hDb : D b := ⟨Or.inr rfl, hBadRun⟩
  have hPrefixEq : multiShockPrefixOf 1 g = multiShockPrefixOf 1 b := by
    unfold multiShockPrefixOf
    exact streamPrefixEqOfAgree fun t ht => by
      cases t with
      | zero => rfl
      | succ t' =>
        have ht0 : t' = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ ht)
        subst ht0
        rfl
  have hSafeG : MultiRunHostSafe g := fun t => by
    change mcfgMultiCycle.floor ≤ (rGood t).reserve
    rcases hGoodRes t with h8 | h6 | h7 | h5
    · rw [h8]; decide
    · rw [h6]; decide
    · rw [h7]; decide
    · rw [h5]; decide
  have hBadB : ¬ MultiRunHostSafe b := by
    intro hAll
    have hAlive3 : mcfgMultiAsym.floor ≤ (rBad 3).reserve := hAll 3
    have hRes3 : (rBad 3).reserve = 0 := rfl
    rw [hRes3] at hAlive3
    exact absurd hAlive3 (by decide)
  have hSplit : PrefixSplit multiShockPrefixOf D MultiRunHostSafe 1 :=
    ⟨g, b, hDg, hDb, hPrefixEq, hSafeG, hBadB⟩
  exact ⟨hSplit,
         fun alarm hSound => splitPassesBad hSplit alarm hSound,
         splitRefutesExactCert hSplit⟩

/-- **Two-player normative non-entailment (`multiCouplingDynamicsParamIndep`, `独 ⊭`):**
the viability predicate `fun (mcfg, s) (_ : BoundaryScope) => CanKeep (multiOmniTriple mcfg) s`
does not depend on the external normative choice `BoundaryScope`, and therefore cannot entail
any boundary norm that rejects at least one choice. -/
theorem multiCouplingDynamicsParamIndep {BoundaryScope : Type}
    (mcfg : MultiCfg) (s : MultiSt) (hCk : CanKeep (multiOmniTriple mcfg) s)
    (v v₀ : BoundaryScope) (Target : BoundaryScope → Prop) (hFail : ¬ Target v₀) :
    let law : (MultiCfg × MultiSt) → BoundaryScope → Prop :=
      fun p _ => CanKeep (multiOmniTriple p.1) p.2
    ParamIndep law ∧ ¬ (∀ p w, law p w → Target w) := by
  intro law
  have hInd : ParamIndep law :=
    paramIndepOfDynamics (fun p : MultiCfg × MultiSt => CanKeep (multiOmniTriple p.1) p.2)
  exact ⟨hInd, hInd.cannotEntail (d := (mcfg, s)) (v := v) hCk hFail⟩

end TwoPlayerGame

/-!
## Part III — General Multi-Step Repeated Host-Coupling & Multi-Round Collapse Game

Fully general `∀ mcfg, ∀ H, ∀ prof : CouplingPlayer → MultiHistStrat` repeated-game model with
irreversible collapse (regeneration halts once `reserve < floor`), unrestricted reserve-history
strategies, zero hardcoded `mcfg*` in headline theorems, and zero finite strategy enums.
-/

section MultiStepRepeatedGame

open Dao.Core.Extensions.StrategicMultiAgent

/-! ### III.1 Pure-`Init` Arithmetic & List Helpers -/

private theorem natAddRightCancel : ∀ {a b c : Nat}, a + c = b + c → a = b
  | _, _, 0, h => h
  | _, _, _ + 1, h => natAddRightCancel (Nat.succ.inj h)

private theorem natSubLtOfAddPos {x a b : Nat} (ha : a < x) (hb : 0 < b) :
    x - (a + b) < x - a := by
  cases Nat.lt_or_ge x (a + b) with
  | inl hlt =>
    rw [subEqZeroOfLe (Nat.le_of_lt hlt)]
    exact subPosOfLt ha
  | inr hle =>
    have hEq1 : x - (a + b) + (a + b) = x := subAddCancel hle
    have hEq2 : x - a + a = x := subAddCancel (Nat.le_of_lt ha)
    have hEq3 : (x - (a + b) + b) + a = (x - a) + a := by
      calc
        (x - (a + b) + b) + a = x - (a + b) + (a + b) := by
          rw [Nat.add_assoc, Nat.add_comm b a]
        _ = x := hEq1
        _ = (x - a) + a := hEq2.symm
    have hEq4 : x - (a + b) + b = x - a := natAddRightCancel hEq3
    rw [← hEq4]
    exact Nat.lt_add_of_pos_right hb

private theorem natSubLeOfLeAdd (a b c : Nat) (h : a ≤ b + c) : a - c ≤ b := by
  cases Nat.lt_or_ge c a with
  | inr hle =>
    rw [subEqZeroOfLe hle]
    exact Nat.zero_le _
  | inl hlt =>
    have hEq : a - c + c = a := subAddCancel (Nat.le_of_lt hlt)
    have h' : a - c + c ≤ b + c := hEq.symm ▸ h
    exact Nat.le_of_add_le_add_right h'

private theorem natPosOfMulPosLeft {a b : Nat} (h : 0 < a * b) : 0 < a := by
  cases a with
  | zero => rw [Nat.zero_mul] at h; exact False.elim (Nat.lt_irrefl 0 h)
  | succ k => exact Nat.succ_pos k

private theorem natMulPos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  have h1 : a * 1 ≤ a * b := Nat.mul_le_mul_left a hb
  rw [Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le ha h1

private theorem listLengthAppend {α : Type} : ∀ (xs ys : List α),
    (xs ++ ys).length = xs.length + ys.length
  | [], _ => by rw [List.nil_append, List.length_nil, Nat.zero_add]
  | _ :: xs, ys => by
    change ((xs ++ ys).length + 1) = (xs.length + 1) + ys.length
    rw [listLengthAppend xs ys, Nat.add_assoc, Nat.add_comm ys.length 1, ← Nat.add_assoc]

/-- Lookup a `Nat` reserve reading by 0-based index (defaulting to `0` out of range). -/
def resGetAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, k + 1 => resGetAt xs k

/-- Lookup a `MultiAct` action by 0-based index (defaulting to `.comply` out of range). -/
def actGetAt : List MultiAct → Nat → MultiAct
  | [], _ => .comply
  | x :: _, 0 => x
  | _ :: xs, k + 1 => actGetAt xs k

private theorem resGetAtAppendLt : ∀ (xs : List Nat) (a k : Nat),
    k < xs.length → resGetAt (xs ++ [a]) k = resGetAt xs k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, a, k + 1, hk => resGetAtAppendLt xs a k (Nat.lt_of_succ_lt_succ hk)

private theorem resGetAtAppendEq : ∀ (xs : List Nat) (a : Nat),
    resGetAt (xs ++ [a]) xs.length = a
  | [], _ => rfl
  | _ :: xs, a => resGetAtAppendEq xs a

private theorem actGetAtAppendLt : ∀ (xs : List MultiAct) (a : MultiAct) (k : Nat),
    k < xs.length → actGetAt (xs ++ [a]) k = actGetAt xs k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, a, k + 1, hk => actGetAtAppendLt xs a k (Nat.lt_of_succ_lt_succ hk)

private theorem actGetAtAppendEq : ∀ (xs : List MultiAct) (a : MultiAct),
    actGetAt (xs ++ [a]) xs.length = a
  | [], _ => rfl
  | _ :: xs, a => actGetAtAppendEq xs a

/-! ### III.2 Multi-Step Irreversible-Collapse Dynamics & Unrestricted History Strategies -/

/-- Unrestricted history-dependent strategy observing the step index `t` and the shared physical
`reserve` history `[r_0, ..., r_t]` (oldest-first, length `t + 1`). Zero finite strategy enums. -/
abbrev MultiHistStrat := Nat → List Nat → MultiAct

/-- Strategy profile constructor for two players (avoids function extensionality). -/
def mkStratProf (sA sB : MultiHistStrat) : CouplingPlayer → MultiHistStrat
  | .pA => sA
  | .pB => sB

/-- Constant `.comply` history strategy. -/
def multiAlwaysComply : MultiHistStrat := fun _ _ => .comply

/-- Constant `.extract` history strategy. -/
def multiAlwaysExtract : MultiHistStrat := fun _ _ => .extract

/-- Constant `.recover` history strategy. -/
def multiAlwaysRecover : MultiHistStrat := fun _ _ => .recover

/-- Multi-step host reserve transition with irreversible collapse:
while `mcfg.floor ≤ r`, full regeneration `mcfg.regen` applies; once `r < mcfg.floor`, regeneration
halts (`effRegen = 0`), so collapse is strictly absorbing. -/
def multiStepReserve (mcfg : MultiCfg) (r : Nat) (prof : CouplingPlayer → MultiAct) : Nat :=
  let effRegen := if mcfg.floor ≤ r then mcfg.regen else 0
  r + effRegen - multiTotalDrain mcfg prof

theorem multiStepReserveExt (mcfg : MultiCfg) (r : Nat) (a b : CouplingPlayer → MultiAct)
    (h : ∀ j, a j = b j) : multiStepReserve mcfg r a = multiStepReserve mcfg r b := by
  unfold multiStepReserve
  rw [multiTotalDrainExt mcfg a b h]

theorem multiStepReserveAbsorbing (mcfg : MultiCfg) (r : Nat) (prof : CouplingPlayer → MultiAct)
    (hDead : r < mcfg.floor) : multiStepReserve mcfg r prof < mcfg.floor := by
  unfold multiStepReserve
  dsimp only
  rw [if_neg (Nat.not_le_of_gt hDead), Nat.add_zero]
  exact Nat.lt_of_le_of_lt (Nat.sub_le r _) hDead

theorem multiStepReserveEqNextOfAlive (mcfg : MultiCfg) (r : Nat) (prof : CouplingPlayer → MultiAct)
    (hAlive : mcfg.floor ≤ r) :
    multiStepReserve mcfg r prof = multiNextReserve mcfg ⟨r, 0, 0⟩ prof := by
  unfold multiStepReserve multiNextReserve
  rw [if_pos hAlive]

/-- Rollout transcript at step `n`: shared reserve history `[r_0, ..., r_n]` (length `n + 1`)
and action histories for both players (each length `n`). -/
structure MultiRolloutState where
  resHist : List Nat
  actsA : List MultiAct
  actsB : List MultiAct

def multiRolloutInit (r0 : Nat) : MultiRolloutState :=
  ⟨[r0], [], []⟩

def multiRolloutStep (mcfg : MultiCfg) (prof : CouplingPlayer → MultiHistStrat)
    (st : MultiRolloutState) : MultiRolloutState :=
  let t := st.actsA.length
  let aA := prof .pA t st.resHist
  let aB := prof .pB t st.resHist
  let rCur := resGetAt st.resHist t
  let rNext := multiStepReserve mcfg rCur (mkProf aA aB)
  ⟨st.resHist ++ [rNext], st.actsA ++ [aA], st.actsB ++ [aB]⟩

def multiRolloutStates (mcfg : MultiCfg) (r0 : Nat) (prof : CouplingPlayer → MultiHistStrat) :
    Nat → MultiRolloutState
  | 0 => multiRolloutInit r0
  | n + 1 => multiRolloutStep mcfg prof (multiRolloutStates mcfg r0 prof n)

/-- Shared physical reserve at time `t` along the rollout under `prof`. -/
def multiResAt (mcfg : MultiCfg) (r0 : Nat) (prof : CouplingPlayer → MultiHistStrat) (t : Nat) : Nat :=
  resGetAt (multiRolloutStates mcfg r0 prof t).resHist t

/-- Player A's action at step `t` along the rollout under `prof`. -/
def multiActAtA (mcfg : MultiCfg) (r0 : Nat) (prof : CouplingPlayer → MultiHistStrat) (t : Nat) : MultiAct :=
  actGetAt (multiRolloutStates mcfg r0 prof (t + 1)).actsA t

/-- Player B's action at step `t` along the rollout under `prof`. -/
def multiActAtB (mcfg : MultiCfg) (r0 : Nat) (prof : CouplingPlayer → MultiHistStrat) (t : Nat) : MultiAct :=
  actGetAt (multiRolloutStates mcfg r0 prof (t + 1)).actsB t

/-- Player `i`'s action at step `t` along the rollout under `prof`. -/
def multiActAt (mcfg : MultiCfg) (r0 : Nat) (prof : CouplingPlayer → MultiHistStrat)
    (i : CouplingPlayer) (t : Nat) : MultiAct :=
  match i with
  | .pA => multiActAtA mcfg r0 prof t
  | .pB => multiActAtB mcfg r0 prof t

theorem multiRolloutLengths (mcfg : MultiCfg) (r0 : Nat) (prof : CouplingPlayer → MultiHistStrat) :
    ∀ n : Nat,
      (multiRolloutStates mcfg r0 prof n).resHist.length = n + 1 ∧
      (multiRolloutStates mcfg r0 prof n).actsA.length = n ∧
      (multiRolloutStates mcfg r0 prof n).actsB.length = n
  | 0 => ⟨rfl, rfl, rfl⟩
  | n + 1 =>
    let ih := multiRolloutLengths mcfg r0 prof n
    ⟨by
      change ((multiRolloutStates mcfg r0 prof n).resHist ++ [_]).length = n + 1 + 1
      rw [listLengthAppend, ih.1]; rfl,
     by
      change ((multiRolloutStates mcfg r0 prof n).actsA ++ [_]).length = n + 1
      rw [listLengthAppend, ih.2.1]; rfl,
     by
      change ((multiRolloutStates mcfg r0 prof n).actsB ++ [_]).length = n + 1
      rw [listLengthAppend, ih.2.2]; rfl⟩

theorem multiRolloutPrefixStable (mcfg : MultiCfg) (r0 : Nat)
    (prof : CouplingPlayer → MultiHistStrat) :
    ∀ n k : Nat,
      (k ≤ n → resGetAt (multiRolloutStates mcfg r0 prof n).resHist k = multiResAt mcfg r0 prof k) ∧
      (k < n → actGetAt (multiRolloutStates mcfg r0 prof n).actsA k = multiActAtA mcfg r0 prof k ∧
               actGetAt (multiRolloutStates mcfg r0 prof n).actsB k = multiActAtB mcfg r0 prof k) := by
  intro n
  induction n with
  | zero =>
    intro k
    exact ⟨fun hk => by
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
        subst hk0; rfl,
       fun hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro k
    have hLen := multiRolloutLengths mcfg r0 prof n
    have ihk := ih k
    exact ⟨fun hk =>
        match Nat.eq_or_lt_of_le hk with
        | .inl hEq => by subst hEq; rfl
        | .inr hLt => by
          have hLtRes : k < (multiRolloutStates mcfg r0 prof n).resHist.length :=
            hLen.1.symm ▸ hLt
          exact (resGetAtAppendLt _ _ k hLtRes).trans (ihk.1 (Nat.le_of_lt_succ hLt)),
       fun hk =>
        match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
        | .inl hEq => by subst hEq; exact ⟨rfl, rfl⟩
        | .inr hLt =>
          let hLtA : k < (multiRolloutStates mcfg r0 prof n).actsA.length := hLen.2.1.symm ▸ hLt
          let hLtB : k < (multiRolloutStates mcfg r0 prof n).actsB.length := hLen.2.2.symm ▸ hLt
          ⟨(actGetAtAppendLt _ _ k hLtA).trans (ihk.2 hLt).1,
           (actGetAtAppendLt _ _ k hLtB).trans (ihk.2 hLt).2⟩⟩

theorem multiResAtZero (mcfg : MultiCfg) (r0 : Nat) (prof : CouplingPlayer → MultiHistStrat) :
    multiResAt mcfg r0 prof 0 = r0 :=
  rfl

private theorem listMapAppendLocal {α β : Type} (f : α → β) :
    ∀ (xs ys : List α), (xs ++ ys).map f = xs.map f ++ ys.map f
  | [], _ => rfl
  | _ :: xs, ys => congrArg (_ :: ·) (listMapAppendLocal f xs ys)

private theorem stepsAppendOne : ∀ (start n : Nat),
    steps start (n + 1) = steps start n ++ [start + n]
  | start, 0 => by
    change [start] = [] ++ [start + 0]
    rw [List.nil_append, Nat.add_zero]
  | start, n + 1 => by
    change start :: steps (start + 1) (n + 1) =
      start :: (steps (start + 1) n ++ [start + (n + 1)])
    rw [stepsAppendOne (start + 1) n]
    have hEq : start + 1 + n = start + (n + 1) := by
      rw [Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc]
    rw [hEq]

private theorem streamPrefixSucc {A : Type} (t : Nat) (x : Nat → A) :
    streamPrefix (t + 1) x = streamPrefix t x ++ [x (t + 1)] := by
  unfold streamPrefix
  rw [stepsAppendOne 0 (t + 1), listMapAppendLocal, Nat.zero_add]
  rfl

theorem multiActAtAEq (mcfg : MultiCfg) (r0 : Nat) (prof : CouplingPlayer → MultiHistStrat) (t : Nat) :
    multiActAtA mcfg r0 prof t = prof .pA t (multiRolloutStates mcfg r0 prof t).resHist := by
  have hLen := multiRolloutLengths mcfg r0 prof t
  change actGetAt ((multiRolloutStates mcfg r0 prof t).actsA ++
    [prof .pA (multiRolloutStates mcfg r0 prof t).actsA.length
      (multiRolloutStates mcfg r0 prof t).resHist]) t = _
  rw [hLen.2.1]
  have h := actGetAtAppendEq (multiRolloutStates mcfg r0 prof t).actsA
    (prof .pA t (multiRolloutStates mcfg r0 prof t).resHist)
  rwa [hLen.2.1] at h

theorem multiActAtBEq (mcfg : MultiCfg) (r0 : Nat) (prof : CouplingPlayer → MultiHistStrat) (t : Nat) :
    multiActAtB mcfg r0 prof t = prof .pB t (multiRolloutStates mcfg r0 prof t).resHist := by
  have hLen := multiRolloutLengths mcfg r0 prof t
  change actGetAt ((multiRolloutStates mcfg r0 prof t).actsB ++
    [prof .pB (multiRolloutStates mcfg r0 prof t).actsA.length
      (multiRolloutStates mcfg r0 prof t).resHist]) t = _
  rw [hLen.2.1]
  have h := actGetAtAppendEq (multiRolloutStates mcfg r0 prof t).actsB
    (prof .pB t (multiRolloutStates mcfg r0 prof t).resHist)
  rwa [hLen.2.2] at h

theorem multiResAtSucc (mcfg : MultiCfg) (r0 : Nat) (prof : CouplingPlayer → MultiHistStrat) (t : Nat) :
    multiResAt mcfg r0 prof (t + 1) =
      multiStepReserve mcfg (multiResAt mcfg r0 prof t)
        (mkProf (multiActAtA mcfg r0 prof t) (multiActAtB mcfg r0 prof t)) := by
  have hLen := multiRolloutLengths mcfg r0 prof t
  rw [multiActAtAEq, multiActAtBEq]
  change resGetAt ((multiRolloutStates mcfg r0 prof t).resHist ++
    [multiStepReserve mcfg
      (resGetAt (multiRolloutStates mcfg r0 prof t).resHist
        (multiRolloutStates mcfg r0 prof t).actsA.length)
      (mkProf
        (prof .pA (multiRolloutStates mcfg r0 prof t).actsA.length
          (multiRolloutStates mcfg r0 prof t).resHist)
        (prof .pB (multiRolloutStates mcfg r0 prof t).actsA.length
          (multiRolloutStates mcfg r0 prof t).resHist))]) (t + 1) = _
  rw [hLen.2.1]
  have h := resGetAtAppendEq (multiRolloutStates mcfg r0 prof t).resHist
    (multiStepReserve mcfg (resGetAt (multiRolloutStates mcfg r0 prof t).resHist t)
      (mkProf
        (prof .pA t (multiRolloutStates mcfg r0 prof t).resHist)
        (prof .pB t (multiRolloutStates mcfg r0 prof t).resHist)))
  rw [hLen.1] at h
  exact h

theorem multiResHistEqStreamPrefix (mcfg : MultiCfg) (r0 : Nat)
    (prof : CouplingPlayer → MultiHistStrat) :
    ∀ t : Nat,
      (multiRolloutStates mcfg r0 prof t).resHist = streamPrefix t (multiResAt mcfg r0 prof)
  | 0 => rfl
  | t + 1 => by
    have hLen := multiRolloutLengths mcfg r0 prof t
    have ih := multiResHistEqStreamPrefix mcfg r0 prof t
    rw [streamPrefixSucc t (multiResAt mcfg r0 prof)]
    dsimp only [multiRolloutStates, multiRolloutStep]
    rw [hLen.2.1]
    have hCur : resGetAt (multiRolloutStates mcfg r0 prof t).resHist t = multiResAt mcfg r0 prof t := rfl
    rw [hCur, multiResAtSucc, multiActAtAEq, multiActAtBEq, ih]

theorem multiRolloutStatesExt (mcfg : MultiCfg) (r0 : Nat)
    (prof₁ prof₂ : CouplingPlayer → MultiHistStrat) (h : ∀ j, prof₁ j = prof₂ j) :
    ∀ n : Nat, multiRolloutStates mcfg r0 prof₁ n = multiRolloutStates mcfg r0 prof₂ n
  | 0 => rfl
  | n + 1 => by
    dsimp only [multiRolloutStates, multiRolloutStep]
    rw [multiRolloutStatesExt mcfg r0 prof₁ prof₂ h n, h .pA, h .pB]

/-- Causal prefix independence: if two strategy profiles agree in their realized actions on all
steps `< m`, then their rollout states (including shared reserve histories) agree on all `≤ m`. -/
theorem multiRolloutPrefixIndep (mcfg : MultiCfg) (r0 : Nat)
    (prof₁ prof₂ : CouplingPlayer → MultiHistStrat) (m : Nat)
    (hActA : ∀ t, t < m → multiActAtA mcfg r0 prof₁ t = multiActAtA mcfg r0 prof₂ t)
    (hActB : ∀ t, t < m → multiActAtB mcfg r0 prof₁ t = multiActAtB mcfg r0 prof₂ t) :
    ∀ n, n ≤ m →
      multiRolloutStates mcfg r0 prof₁ n = multiRolloutStates mcfg r0 prof₂ n ∧
      multiResAt mcfg r0 prof₁ n = multiResAt mcfg r0 prof₂ n := by
  intro n hn
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have hN : n < m := Nat.lt_of_succ_le hn
    have hPrev := ih (Nat.le_of_lt hN)
    have hResSucc : multiResAt mcfg r0 prof₁ (n + 1) = multiResAt mcfg r0 prof₂ (n + 1) := by
      rw [multiResAtSucc, multiResAtSucc, hPrev.2, hActA n hN, hActB n hN]
    have hStSucc : multiRolloutStates mcfg r0 prof₁ (n + 1) = multiRolloutStates mcfg r0 prof₂ (n + 1) := by
      dsimp only [multiRolloutStates, multiRolloutStep]
      have hLen2 := multiRolloutLengths mcfg r0 prof₂ n
      have hA : prof₁ .pA n (multiRolloutStates mcfg r0 prof₂ n).resHist =
                prof₂ .pA n (multiRolloutStates mcfg r0 prof₂ n).resHist := by
        have h1 := multiActAtAEq mcfg r0 prof₁ n
        have h2 := multiActAtAEq mcfg r0 prof₂ n
        rw [hPrev.1] at h1
        exact h1.symm.trans ((hActA n hN).trans h2)
      have hB : prof₁ .pB n (multiRolloutStates mcfg r0 prof₂ n).resHist =
                prof₂ .pB n (multiRolloutStates mcfg r0 prof₂ n).resHist := by
        have h1 := multiActAtBEq mcfg r0 prof₁ n
        have h2 := multiActAtBEq mcfg r0 prof₂ n
        rw [hPrev.1] at h1
        exact h1.symm.trans ((hActB n hN).trans h2)
      rw [hPrev.1, hLen2.2.1, hA, hB]
    exact ⟨hStSucc, hResSucc⟩

/-- Collapse irreversibility: once `multiResAt mcfg r0 prof t < mcfg.floor`, reserve stays strictly
below `mcfg.floor` for every later step `t' ≥ t`. -/
theorem multiCollapseAbsorbing (mcfg : MultiCfg) (r0 : Nat)
    (prof : CouplingPlayer → MultiHistStrat) {t t' : Nat}
    (hLe : t ≤ t') (hDead : multiResAt mcfg r0 prof t < mcfg.floor) :
    multiResAt mcfg r0 prof t' < mcfg.floor := by
  induction hLe with
  | refl => exact hDead
  | step _ ih =>
    rw [multiResAtSucc]
    exact multiStepReserveAbsorbing mcfg _ _ ih

/-- Survival at horizon `H` is equivalent to survival at every intermediate step `t ≤ H`. -/
theorem multiAliveAtHIffAll (mcfg : MultiCfg) (r0 H : Nat)
    (prof : CouplingPlayer → MultiHistStrat) :
    mcfg.floor ≤ multiResAt mcfg r0 prof H ↔
      ∀ t, t ≤ H → mcfg.floor ≤ multiResAt mcfg r0 prof t := by
  constructor
  · intro hH t ht
    cases Nat.decLe mcfg.floor (multiResAt mcfg r0 prof t) with
    | isTrue hOk => exact hOk
    | isFalse hBad =>
      exact False.elim (Nat.not_lt_of_ge hH
        (multiCollapseAbsorbing mcfg r0 prof ht (Nat.lt_of_not_ge hBad)))
  · intro hAll; exact hAll H (Nat.le_refl H)

/-! ### III.3 Cumulative Payoffs, Drain Accounting, and `multiRepeatedGame` -/

/-- Cumulative stage payoff for player `i` over steps `t = 0..H-1`. -/
def multiCumPay (mcfg : MultiCfg) (r0 H : Nat) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiHistStrat) : Nat :=
  match H with
  | 0 => 0
  | h + 1 => multiCumPay mcfg r0 h i prof + multiStagePay mcfg (multiActAt mcfg r0 prof i h)

/-- Multi-step scaled utility of player `i` over horizon `H`: cumulative stage payoff plus
structural continuation retained at `H` (full `expDen * contValue` iff the actual multi-step
rollout stays `≥ floor` through `H`). -/
def multiRepeatedUtility (mcfg : MultiCfg) (r0 H : Nat) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiHistStrat) : Nat :=
  expDenOf mcfg i * multiCumPay mcfg r0 H i prof +
    multiRetainedCont mcfg i (multiResAt mcfg r0 prof H)

theorem multiCumPayExt (mcfg : MultiCfg) (r0 : Nat) (i : CouplingPlayer)
    (prof₁ prof₂ : CouplingPlayer → MultiHistStrat) (h : ∀ j, prof₁ j = prof₂ j) :
    ∀ H : Nat, multiCumPay mcfg r0 H i prof₁ = multiCumPay mcfg r0 H i prof₂
  | 0 => rfl
  | H + 1 => by
    dsimp only [multiCumPay]
    have hAct : multiActAt mcfg r0 prof₁ i H = multiActAt mcfg r0 prof₂ i H := by
      cases i with
      | pA =>
        change multiActAtA mcfg r0 prof₁ H = multiActAtA mcfg r0 prof₂ H
        rw [multiActAtAEq, multiActAtAEq, multiRolloutStatesExt mcfg r0 prof₁ prof₂ h H, h .pA]
      | pB =>
        change multiActAtB mcfg r0 prof₁ H = multiActAtB mcfg r0 prof₂ H
        rw [multiActAtBEq, multiActAtBEq, multiRolloutStatesExt mcfg r0 prof₁ prof₂ h H, h .pB]
    rw [multiCumPayExt mcfg r0 i prof₁ prof₂ h H, hAct]

theorem multiRepeatedUtilityExt (mcfg : MultiCfg) (r0 H : Nat) (i : CouplingPlayer)
    (prof₁ prof₂ : CouplingPlayer → MultiHistStrat) (h : ∀ j, prof₁ j = prof₂ j) :
    multiRepeatedUtility mcfg r0 H i prof₁ = multiRepeatedUtility mcfg r0 H i prof₂ := by
  unfold multiRepeatedUtility
  have hRes : multiResAt mcfg r0 prof₁ H = multiResAt mcfg r0 prof₂ H := by
    unfold multiResAt
    rw [multiRolloutStatesExt mcfg r0 prof₁ prof₂ h H]
  rw [multiCumPayExt mcfg r0 i prof₁ prof₂ h H, hRes]

/-- Two-player repeated normal-form game over ALL unrestricted `MultiHistStrat`, reusing
`StrategicMultiAgent.natPayoffGame`. -/
def multiRepeatedGame (mcfg : MultiCfg) (r0 H : Nat) :
    StrategicGame CouplingPlayer (fun _ => MultiHistStrat) (CouplingPlayer → Nat) :=
  natPayoffGame (multiRepeatedUtility mcfg r0 H) (fun i a b h =>
    multiRepeatedUtilityExt mcfg r0 H i a b h)

private def multiHistDrainSum (mcfg : MultiCfg) (r0 H : Nat) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiHistStrat) : Nat :=
  match H with
  | 0 => 0
  | h + 1 => multiHistDrainSum mcfg r0 h i prof + multiActionDrain mcfg (multiActAt mcfg r0 prof i h)

private def multiTotalDrainSum (mcfg : MultiCfg) (r0 H : Nat)
    (prof : CouplingPlayer → MultiHistStrat) : Nat :=
  match H with
  | 0 => 0
  | h + 1 =>
    multiTotalDrainSum mcfg r0 h prof +
      multiTotalDrain mcfg (mkProf (multiActAtA mcfg r0 prof h) (multiActAtB mcfg r0 prof h))

private def multiCountRecover (mcfg : MultiCfg) (r0 H : Nat) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiHistStrat) : Nat :=
  match H with
  | 0 => 0
  | h + 1 =>
    multiCountRecover mcfg r0 h i prof +
      match multiActAt mcfg r0 prof i h with
      | .recover => 1
      | .comply => 0
      | .extract => 0

private def multiCountExtract (mcfg : MultiCfg) (r0 H : Nat) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiHistStrat) : Nat :=
  match H with
  | 0 => 0
  | h + 1 =>
    multiCountExtract mcfg r0 h i prof +
      match multiActAt mcfg r0 prof i h with
      | .recover => 0
      | .comply => 0
      | .extract => 1

private theorem multiTotalDrainSumEq (mcfg : MultiCfg) (r0 : Nat)
    (prof : CouplingPlayer → MultiHistStrat) :
    ∀ H : Nat,
      multiTotalDrainSum mcfg r0 H prof =
        H * mcfg.baseDrain + multiHistDrainSum mcfg r0 H .pA prof +
          multiHistDrainSum mcfg r0 H .pB prof
  | 0 => by
    change 0 = 0 * mcfg.baseDrain + 0 + 0
    rw [Nat.zero_mul]
  | h + 1 => by
    dsimp only [multiTotalDrainSum, multiHistDrainSum, multiTotalDrain, mkProf, multiActAt]
    rw [multiTotalDrainSumEq mcfg r0 prof h, Nat.succ_mul]
    let hb := h * mcfg.baseDrain
    let da := multiHistDrainSum mcfg r0 h .pA prof
    let db := multiHistDrainSum mcfg r0 h .pB prof
    let ea := multiActionDrain mcfg (multiActAtA mcfg r0 prof h)
    let eb := multiActionDrain mcfg (multiActAtB mcfg r0 prof h)
    calc
      hb + da + db + (mcfg.baseDrain + ea + eb)
          = (hb + da + db + mcfg.baseDrain) + ea + eb := by
              rw [← Nat.add_assoc (hb + da + db), ← Nat.add_assoc (hb + da + db)]
      _ = (hb + mcfg.baseDrain + da + db) + ea + eb := by
              have h1 : hb + da + db + mcfg.baseDrain = hb + mcfg.baseDrain + da + db := by
                rw [Nat.add_assoc hb da db, Nat.add_assoc hb (da + db) mcfg.baseDrain,
                    Nat.add_comm (da + db) mcfg.baseDrain, ← Nat.add_assoc hb,
                    ← Nat.add_assoc (hb + mcfg.baseDrain)]
              rw [h1]
      _ = hb + mcfg.baseDrain + (da + ea) + (db + eb) := by
              rw [Nat.add_assoc (hb + mcfg.baseDrain + da) db ea,
                  Nat.add_comm db ea, ← Nat.add_assoc (hb + mcfg.baseDrain + da),
                  Nat.add_assoc (hb + mcfg.baseDrain + da + ea) db eb,
                  Nat.add_assoc (hb + mcfg.baseDrain) da ea]

private theorem multiCumPayBalance (mcfg : MultiCfg) (r0 : Nat) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiHistStrat) :
    ∀ H : Nat,
      multiCumPay mcfg r0 H i prof + multiCountRecover mcfg r0 H i prof * mcfg.coopPay =
        H * mcfg.coopPay + multiCountExtract mcfg r0 H i prof * effExtractGain mcfg
  | 0 => by
    change 0 + 0 * mcfg.coopPay = 0 * mcfg.coopPay + 0 * effExtractGain mcfg
    rw [Nat.zero_mul, Nat.zero_mul]
  | h + 1 => by
    have ih := multiCumPayBalance mcfg r0 i prof h
    dsimp only [multiCumPay, multiCountRecover, multiCountExtract]
    cases multiActAt mcfg r0 prof i h with
    | recover =>
      dsimp only [multiStagePay]
      rw [Nat.add_zero, Nat.add_zero, Nat.succ_mul, Nat.succ_mul]
      calc
        multiCumPay mcfg r0 h i prof +
            (multiCountRecover mcfg r0 h i prof * mcfg.coopPay + mcfg.coopPay)
            = (multiCumPay mcfg r0 h i prof + multiCountRecover mcfg r0 h i prof * mcfg.coopPay) +
                mcfg.coopPay := by rw [← Nat.add_assoc]
        _ = (h * mcfg.coopPay + multiCountExtract mcfg r0 h i prof * effExtractGain mcfg) +
              mcfg.coopPay := by rw [ih]
        _ = h * mcfg.coopPay + mcfg.coopPay +
              multiCountExtract mcfg r0 h i prof * effExtractGain mcfg := by
              rw [Nat.add_assoc, Nat.add_comm _ mcfg.coopPay, ← Nat.add_assoc]
    | comply =>
      dsimp only [multiStagePay]
      rw [Nat.add_zero, Nat.add_zero, Nat.succ_mul]
      calc
        multiCumPay mcfg r0 h i prof + mcfg.coopPay +
            multiCountRecover mcfg r0 h i prof * mcfg.coopPay
            = (multiCumPay mcfg r0 h i prof + multiCountRecover mcfg r0 h i prof * mcfg.coopPay) +
                mcfg.coopPay := by
                rw [Nat.add_assoc, Nat.add_comm mcfg.coopPay, ← Nat.add_assoc]
        _ = (h * mcfg.coopPay + multiCountExtract mcfg r0 h i prof * effExtractGain mcfg) +
              mcfg.coopPay := by rw [ih]
        _ = h * mcfg.coopPay + mcfg.coopPay +
              multiCountExtract mcfg r0 h i prof * effExtractGain mcfg := by
              rw [Nat.add_assoc, Nat.add_comm _ mcfg.coopPay, ← Nat.add_assoc]
    | extract =>
      dsimp only [multiStagePay]
      rw [Nat.add_zero, Nat.succ_mul, Nat.succ_mul]
      calc
        multiCumPay mcfg r0 h i prof + (mcfg.coopPay + effExtractGain mcfg) +
            multiCountRecover mcfg r0 h i prof * mcfg.coopPay
            = (multiCumPay mcfg r0 h i prof + multiCountRecover mcfg r0 h i prof * mcfg.coopPay) +
                (mcfg.coopPay + effExtractGain mcfg) := by
                rw [Nat.add_assoc, Nat.add_comm (mcfg.coopPay + effExtractGain mcfg), ← Nat.add_assoc]
        _ = (h * mcfg.coopPay + multiCountExtract mcfg r0 h i prof * effExtractGain mcfg) +
              (mcfg.coopPay + effExtractGain mcfg) := by rw [ih]
        _ = (h * mcfg.coopPay + mcfg.coopPay) +
              (multiCountExtract mcfg r0 h i prof * effExtractGain mcfg + effExtractGain mcfg) := by
              rw [Nat.add_assoc (h * mcfg.coopPay), ← Nat.add_assoc (multiCountExtract _ _ _ _ _ * _),
                  Nat.add_comm _ mcfg.coopPay, Nat.add_assoc mcfg.coopPay, ← Nat.add_assoc]

private theorem multiDrainBalance (mcfg : MultiCfg) (r0 : Nat) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiHistStrat) :
    ∀ H : Nat,
      multiHistDrainSum mcfg r0 H i prof + multiCountRecover mcfg r0 H i prof * mcfg.coopDrain =
        H * mcfg.coopDrain + multiCountExtract mcfg r0 H i prof * effExtractDrain mcfg
  | 0 => by
    change 0 + 0 * mcfg.coopDrain = 0 * mcfg.coopDrain + 0 * effExtractDrain mcfg
    rw [Nat.zero_mul, Nat.zero_mul]
  | h + 1 => by
    have ih := multiDrainBalance mcfg r0 i prof h
    dsimp only [multiHistDrainSum, multiCountRecover, multiCountExtract]
    cases multiActAt mcfg r0 prof i h with
    | recover =>
      dsimp only [multiActionDrain]
      rw [Nat.add_zero, Nat.add_zero, Nat.succ_mul, Nat.succ_mul]
      calc
        multiHistDrainSum mcfg r0 h i prof +
            (multiCountRecover mcfg r0 h i prof * mcfg.coopDrain + mcfg.coopDrain)
            = (multiHistDrainSum mcfg r0 h i prof + multiCountRecover mcfg r0 h i prof * mcfg.coopDrain) +
                mcfg.coopDrain := by rw [← Nat.add_assoc]
        _ = (h * mcfg.coopDrain + multiCountExtract mcfg r0 h i prof * effExtractDrain mcfg) +
              mcfg.coopDrain := by rw [ih]
        _ = h * mcfg.coopDrain + mcfg.coopDrain +
              multiCountExtract mcfg r0 h i prof * effExtractDrain mcfg := by
              rw [Nat.add_assoc, Nat.add_comm _ mcfg.coopDrain, ← Nat.add_assoc]
    | comply =>
      dsimp only [multiActionDrain]
      rw [Nat.add_zero, Nat.add_zero, Nat.succ_mul]
      calc
        multiHistDrainSum mcfg r0 h i prof + mcfg.coopDrain +
            multiCountRecover mcfg r0 h i prof * mcfg.coopDrain
            = (multiHistDrainSum mcfg r0 h i prof + multiCountRecover mcfg r0 h i prof * mcfg.coopDrain) +
                mcfg.coopDrain := by
                rw [Nat.add_assoc, Nat.add_comm mcfg.coopDrain, ← Nat.add_assoc]
        _ = (h * mcfg.coopDrain + multiCountExtract mcfg r0 h i prof * effExtractDrain mcfg) +
              mcfg.coopDrain := by rw [ih]
        _ = h * mcfg.coopDrain + mcfg.coopDrain +
              multiCountExtract mcfg r0 h i prof * effExtractDrain mcfg := by
              rw [Nat.add_assoc, Nat.add_comm _ mcfg.coopDrain, ← Nat.add_assoc]
    | extract =>
      dsimp only [multiActionDrain]
      rw [Nat.add_zero, Nat.succ_mul, Nat.succ_mul]
      calc
        multiHistDrainSum mcfg r0 h i prof + (mcfg.coopDrain + effExtractDrain mcfg) +
            multiCountRecover mcfg r0 h i prof * mcfg.coopDrain
            = (multiHistDrainSum mcfg r0 h i prof + multiCountRecover mcfg r0 h i prof * mcfg.coopDrain) +
                (mcfg.coopDrain + effExtractDrain mcfg) := by
                rw [Nat.add_assoc, Nat.add_comm (mcfg.coopDrain + effExtractDrain mcfg), ← Nat.add_assoc]
        _ = (h * mcfg.coopDrain + multiCountExtract mcfg r0 h i prof * effExtractDrain mcfg) +
              (mcfg.coopDrain + effExtractDrain mcfg) := by rw [ih]
        _ = (h * mcfg.coopDrain + mcfg.coopDrain) +
              (multiCountExtract mcfg r0 h i prof * effExtractDrain mcfg + effExtractDrain mcfg) := by
              rw [Nat.add_assoc (h * mcfg.coopDrain), ← Nat.add_assoc (multiCountExtract _ _ _ _ _ * _),
                  Nat.add_comm _ mcfg.coopDrain, Nat.add_assoc mcfg.coopDrain, ← Nat.add_assoc]

private theorem multiCumPayLeMax (mcfg : MultiCfg) (r0 : Nat) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiHistStrat) :
    ∀ H : Nat, multiCumPay mcfg r0 H i prof ≤ H * mcfg.coopPay + H * effExtractGain mcfg
  | 0 => by
    change 0 ≤ 0 * mcfg.coopPay + 0 * effExtractGain mcfg
    rw [Nat.zero_mul, Nat.zero_mul]; exact Nat.le_refl 0
  | h + 1 => by
    have ih := multiCumPayLeMax mcfg r0 i prof h
    have hStep : multiStagePay mcfg (multiActAt mcfg r0 prof i h) ≤
        mcfg.coopPay + effExtractGain mcfg := by
      cases multiActAt mcfg r0 prof i h with
      | recover => exact Nat.zero_le _
      | comply => exact Nat.le_add_right _ _
      | extract => exact Nat.le_refl _
    dsimp only [multiCumPay]
    rw [Nat.succ_mul, Nat.succ_mul]
    have hRHS : h * mcfg.coopPay + mcfg.coopPay + (h * effExtractGain mcfg + effExtractGain mcfg) =
        (h * mcfg.coopPay + h * effExtractGain mcfg) + (mcfg.coopPay + effExtractGain mcfg) := by
      rw [Nat.add_assoc (h * mcfg.coopPay), ← Nat.add_assoc mcfg.coopPay,
          Nat.add_comm mcfg.coopPay (h * effExtractGain mcfg),
          Nat.add_assoc (h * effExtractGain mcfg), ← Nat.add_assoc]
    rw [hRHS]
    exact Nat.add_le_add ih hStep

private theorem multiExcessDrainOfPayGain (mcfg : MultiCfg) (r0 H : Nat) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiHistStrat)
    (hEffDrainPos : 0 < effExtractDrain mcfg)
    (hNoPump : effExtractGain mcfg * mcfg.coopDrain ≤ mcfg.coopPay * effExtractDrain mcfg)
    (hGain : H * mcfg.coopPay < multiCumPay mcfg r0 H i prof) :
    H * mcfg.coopDrain < multiHistDrainSum mcfg r0 H i prof := by
  have hBalP := multiCumPayBalance mcfg r0 i prof H
  have hBalD := multiDrainBalance mcfg r0 i prof H
  have h1 : H * mcfg.coopPay + multiCountRecover mcfg r0 H i prof * mcfg.coopPay <
      H * mcfg.coopPay + multiCountExtract mcfg r0 H i prof * effExtractGain mcfg := by
    rw [← hBalP]
    exact Nat.add_lt_add_right hGain _
  have hRE : multiCountRecover mcfg r0 H i prof * mcfg.coopPay <
      multiCountExtract mcfg r0 H i prof * effExtractGain mcfg :=
    Nat.lt_of_add_lt_add_left h1
  have hRD : multiCountRecover mcfg r0 H i prof * mcfg.coopDrain <
      multiCountExtract mcfg r0 H i prof * effExtractDrain mcfg := by
    cases hCD : mcfg.coopDrain with
    | zero =>
      rw [Nat.mul_zero]
      have hExtPos : 0 < multiCountExtract mcfg r0 H i prof :=
        natPosOfMulPosLeft (Nat.lt_of_le_of_lt (Nat.zero_le _) hRE)
      exact natMulPos hExtPos hEffDrainPos
    | succ d =>
      have hCDPos : 0 < mcfg.coopDrain := hCD ▸ Nat.succ_pos d
      have hMul : mcfg.coopDrain * (multiCountRecover mcfg r0 H i prof * mcfg.coopPay) <
          mcfg.coopDrain * (multiCountExtract mcfg r0 H i prof * effExtractGain mcfg) :=
        (natMulLtMulLeftIff hCDPos).mpr hRE
      have hL : mcfg.coopDrain * (multiCountRecover mcfg r0 H i prof * mcfg.coopPay) =
          mcfg.coopPay * (multiCountRecover mcfg r0 H i prof * mcfg.coopDrain) := by
        rw [← natMulAssoc, Nat.mul_comm mcfg.coopDrain (multiCountRecover mcfg r0 H i prof),
            natMulAssoc, Nat.mul_comm mcfg.coopDrain mcfg.coopPay, ← natMulAssoc,
            Nat.mul_comm (multiCountRecover mcfg r0 H i prof) mcfg.coopPay, natMulAssoc]
      have hR : mcfg.coopDrain * (multiCountExtract mcfg r0 H i prof * effExtractGain mcfg) ≤
          mcfg.coopPay * (multiCountExtract mcfg r0 H i prof * effExtractDrain mcfg) := by
        have hEq1 : mcfg.coopDrain * (multiCountExtract mcfg r0 H i prof * effExtractGain mcfg) =
            multiCountExtract mcfg r0 H i prof * (effExtractGain mcfg * mcfg.coopDrain) := by
          rw [← natMulAssoc, Nat.mul_comm mcfg.coopDrain (multiCountExtract mcfg r0 H i prof),
              natMulAssoc, Nat.mul_comm mcfg.coopDrain (effExtractGain mcfg)]
        have hEq2 : multiCountExtract mcfg r0 H i prof * (mcfg.coopPay * effExtractDrain mcfg) =
            mcfg.coopPay * (multiCountExtract mcfg r0 H i prof * effExtractDrain mcfg) := by
          rw [← natMulAssoc, Nat.mul_comm (multiCountExtract mcfg r0 H i prof) mcfg.coopPay,
              natMulAssoc]
        rw [hEq1, ← hEq2]
        exact Nat.mul_le_mul_left _ hNoPump
      have hMul' : mcfg.coopPay * (multiCountRecover mcfg r0 H i prof * mcfg.coopDrain) <
          mcfg.coopDrain * (multiCountExtract mcfg r0 H i prof * effExtractGain mcfg) := by
        rw [← hL]; exact hMul
      rw [← hCD]
      exact natLtOfMulLtMulLeft (Nat.lt_of_lt_of_le hMul' hR)
  have h2 : H * mcfg.coopDrain + multiCountRecover mcfg r0 H i prof * mcfg.coopDrain <
      multiHistDrainSum mcfg r0 H i prof + multiCountRecover mcfg r0 H i prof * mcfg.coopDrain := by
    rw [hBalD]
    exact Nat.add_lt_add_left hRD _
  exact Nat.lt_of_add_lt_add_right h2

/-- Exact `Nat` conservation identity when the host stays alive (`floor ≤ r_t`) for all `t ≤ H`
(with `0 < floor`, so `Nat` subtraction never truncates at `0`). -/
private theorem multiReserveBalanceEq (mcfg : MultiCfg) (r0 : Nat)
    (prof : CouplingPlayer → MultiHistStrat) (hFloorPos : 0 < mcfg.floor) :
    ∀ H : Nat,
      (∀ t, t ≤ H → mcfg.floor ≤ multiResAt mcfg r0 prof t) →
      multiResAt mcfg r0 prof H + multiTotalDrainSum mcfg r0 H prof = r0 + H * mcfg.regen
  | 0, _ => by
    change multiResAt mcfg r0 prof 0 + 0 = r0 + 0 * mcfg.regen
    rw [multiResAtZero, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
  | h + 1, hAll => by
    have ih := multiReserveBalanceEq mcfg r0 prof hFloorPos h
      (fun t ht => hAll t (Nat.le_succ_of_le ht))
    have hAliveH : mcfg.floor ≤ multiResAt mcfg r0 prof h := hAll h (Nat.le_succ h)
    have hAliveSucc : mcfg.floor ≤ multiResAt mcfg r0 prof (h + 1) := hAll (h + 1) (Nat.le_refl _)
    let dH := multiTotalDrain mcfg (mkProf (multiActAtA mcfg r0 prof h) (multiActAtB mcfg r0 prof h))
    have hEqStep : multiResAt mcfg r0 prof (h + 1) =
        multiResAt mcfg r0 prof h + mcfg.regen - dH := by
      rw [multiResAtSucc]; unfold multiStepReserve; rw [if_pos hAliveH]
    have hDLe : dH ≤ multiResAt mcfg r0 prof h + mcfg.regen := by
      cases Nat.lt_or_ge (multiResAt mcfg r0 prof h + mcfg.regen) dH with
      | inr hle => exact hle
      | inl hlt =>
        exfalso
        rw [hEqStep, subEqZeroOfLe (Nat.le_of_lt hlt)] at hAliveSucc
        exact Nat.not_lt_of_ge hAliveSucc hFloorPos
    have hStepAdd : multiResAt mcfg r0 prof (h + 1) + dH =
        multiResAt mcfg r0 prof h + mcfg.regen := by
      rw [hEqStep]; exact subAddCancel hDLe
    dsimp only [multiTotalDrainSum]
    rw [Nat.succ_mul]
    calc
      multiResAt mcfg r0 prof (h + 1) + (multiTotalDrainSum mcfg r0 h prof + dH)
          = (multiResAt mcfg r0 prof (h + 1) + dH) + multiTotalDrainSum mcfg r0 h prof := by
              rw [Nat.add_comm (multiTotalDrainSum mcfg r0 h prof) dH, ← Nat.add_assoc]
      _ = (multiResAt mcfg r0 prof h + mcfg.regen) + multiTotalDrainSum mcfg r0 h prof := by
              rw [hStepAdd]
      _ = (multiResAt mcfg r0 prof h + multiTotalDrainSum mcfg r0 h prof) + mcfg.regen := by
              rw [Nat.add_assoc, Nat.add_comm mcfg.regen, ← Nat.add_assoc]
      _ = (r0 + h * mcfg.regen) + mcfg.regen := by rw [ih]
      _ = r0 + (h * mcfg.regen + mcfg.regen) := by rw [Nat.add_assoc]

/-! ### III.4 Reciprocal Reserve-History Strategy (`multiRecipComply`) & Multi-Step Trigger Collapse -/

/-- Sticky excess-drain detector over the shared physical `reserve` history: returns `true` iff
some adjacent transition `(r0, r1)` dropped strictly below the mutual-compliance reserve step
`multiStepReserve mcfg r0 (fun _ => .comply)`. Reads ONLY the shared reserve history. -/
def histHasExcessDrain (mcfg : MultiCfg) : List Nat → Bool
  | [] => false
  | [_] => false
  | r0 :: r1 :: rest =>
    if r1 < multiStepReserve mcfg r0 (fun _ => .comply) then true
    else histHasExcessDrain mcfg (r1 :: rest)

/-- Unrestricted history-dependent reciprocal compliance strategy: plays `.comply` while the
shared physical reserve history shows no excess drain below mutual compliance; once any excess
drain is observed, switches permanently to `.extract`. -/
def multiRecipComply (mcfg : MultiCfg) : MultiHistStrat :=
  fun _ hist => if histHasExcessDrain mcfg hist then .extract else .comply

private theorem histHasExcessDrainAppend (mcfg : MultiCfg) :
    ∀ (xs : List Nat) (rLast rNext : Nat),
      histHasExcessDrain mcfg (xs ++ [rLast, rNext]) =
        (histHasExcessDrain mcfg (xs ++ [rLast]) ||
          if rNext < multiStepReserve mcfg rLast (fun _ => .comply) then true else false)
  | [], rLast, rNext => by
    change (if rNext < multiStepReserve mcfg rLast (fun _ => .comply) then true else false) =
      (false || if rNext < multiStepReserve mcfg rLast (fun _ => .comply) then true else false)
    rw [Bool.false_or]
  | x :: xs, rLast, rNext => by
    cases xs with
    | nil =>
      change (if rLast < multiStepReserve mcfg x (fun _ => .comply) then true
              else if rNext < multiStepReserve mcfg rLast (fun _ => .comply) then true else false) =
        ((if rLast < multiStepReserve mcfg x (fun _ => .comply) then true else false) ||
          if rNext < multiStepReserve mcfg rLast (fun _ => .comply) then true else false)
      cases Nat.decLt rLast (multiStepReserve mcfg x (fun _ => .comply)) with
      | isTrue h => rw [if_pos h, if_pos h, Bool.true_or]
      | isFalse h => rw [if_neg h, if_neg h, Bool.false_or]
    | cons y ys =>
      change (if y < multiStepReserve mcfg x (fun _ => .comply) then true
              else histHasExcessDrain mcfg ((y :: ys) ++ [rLast, rNext])) =
        ((if y < multiStepReserve mcfg x (fun _ => .comply) then true
          else histHasExcessDrain mcfg ((y :: ys) ++ [rLast])) ||
          if rNext < multiStepReserve mcfg rLast (fun _ => .comply) then true else false)
      cases Nat.decLt y (multiStepReserve mcfg x (fun _ => .comply)) with
      | isTrue h => rw [if_pos h, if_pos h, Bool.true_or]
      | isFalse h =>
        rw [if_neg h, if_neg h]
        exact histHasExcessDrainAppend mcfg (y :: ys) rLast rNext

private theorem listAppendAssoc {α : Type} : ∀ (a b c : List α), (a ++ b) ++ c = a ++ (b ++ c)
  | [], _, _ => rfl
  | _ :: as, b, c => congrArg (_ :: ·) (listAppendAssoc as b c)

private theorem histHasExcessDrainStep (mcfg : MultiCfg) (r0 : Nat)
    (prof : CouplingPlayer → MultiHistStrat) (t : Nat) :
    histHasExcessDrain mcfg (multiRolloutStates mcfg r0 prof (t + 1)).resHist =
      (histHasExcessDrain mcfg (multiRolloutStates mcfg r0 prof t).resHist ||
        if multiResAt mcfg r0 prof (t + 1) <
            multiStepReserve mcfg (multiResAt mcfg r0 prof t) (fun _ => .comply)
        then true else false) := by
  have hPrev : (multiRolloutStates mcfg r0 prof t).resHist =
      streamPrefix t (multiResAt mcfg r0 prof) :=
    multiResHistEqStreamPrefix mcfg r0 prof t
  have hNext : (multiRolloutStates mcfg r0 prof (t + 1)).resHist =
      streamPrefix t (multiResAt mcfg r0 prof) ++ [multiResAt mcfg r0 prof (t + 1)] := by
    rw [multiResHistEqStreamPrefix mcfg r0 prof (t + 1), streamPrefixSucc]
  rw [hNext, hPrev]
  cases t with
  | zero =>
    change (if multiResAt mcfg r0 prof 1 <
              multiStepReserve mcfg (multiResAt mcfg r0 prof 0) (fun _ => .comply)
            then true else false) =
      (false || if multiResAt mcfg r0 prof 1 <
                  multiStepReserve mcfg (multiResAt mcfg r0 prof 0) (fun _ => .comply)
                then true else false)
    rw [Bool.false_or]
  | succ t' =>
    have hSplit : streamPrefix (t' + 1) (multiResAt mcfg r0 prof) =
        streamPrefix t' (multiResAt mcfg r0 prof) ++ [multiResAt mcfg r0 prof (t' + 1)] :=
      streamPrefixSucc t' (multiResAt mcfg r0 prof)
    rw [hSplit, listAppendAssoc]
    exact histHasExcessDrainAppend mcfg (streamPrefix t' (multiResAt mcfg r0 prof))
      (multiResAt mcfg r0 prof (t' + 1)) (multiResAt mcfg r0 prof (t' + 2))

private theorem histHasExcessDrainMono (mcfg : MultiCfg) (r0 : Nat)
    (prof : CouplingPlayer → MultiHistStrat) {t t' : Nat} (hLe : t ≤ t')
    (hTrue : histHasExcessDrain mcfg (multiRolloutStates mcfg r0 prof t).resHist = true) :
    histHasExcessDrain mcfg (multiRolloutStates mcfg r0 prof t').resHist = true := by
  induction hLe with
  | refl => exact hTrue
  | step _ ih =>
    rw [histHasExcessDrainStep, ih, Bool.true_or]

private theorem multiRecipComplyMutualStay (mcfg : MultiCfg) (r0 : Nat)
    (hAlive0 : mcfg.floor ≤ r0)
    (hBal : mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain ≤ mcfg.regen) :
    ∀ t : Nat,
      histHasExcessDrain mcfg (multiRolloutStates mcfg r0 (fun _ => multiRecipComply mcfg) t).resHist = false ∧
      multiActAtA mcfg r0 (fun _ => multiRecipComply mcfg) t = .comply ∧
      multiActAtB mcfg r0 (fun _ => multiRecipComply mcfg) t = .comply ∧
      mcfg.floor ≤ multiResAt mcfg r0 (fun _ => multiRecipComply mcfg) t
  | 0 =>
    ⟨rfl, rfl, rfl, hAlive0⟩
  | t + 1 => by
    have ih := multiRecipComplyMutualStay mcfg r0 hAlive0 hBal t
    have hResStep : multiResAt mcfg r0 (fun _ => multiRecipComply mcfg) (t + 1) =
        multiStepReserve mcfg (multiResAt mcfg r0 (fun _ => multiRecipComply mcfg) t)
          (fun _ => .comply) := by
      rw [multiResAtSucc, ih.2.1, ih.2.2.1]
      exact multiStepReserveExt mcfg _ _ _ (fun j => by cases j <;> rfl)
    have hFlag : histHasExcessDrain mcfg
        (multiRolloutStates mcfg r0 (fun _ => multiRecipComply mcfg) (t + 1)).resHist = false := by
      rw [histHasExcessDrainStep, ih.1, hResStep, if_neg (Nat.lt_irrefl _), Bool.false_or]
    have hA : multiActAtA mcfg r0 (fun _ => multiRecipComply mcfg) (t + 1) = .comply := by
      rw [multiActAtAEq]; dsimp only [multiRecipComply]; rw [hFlag]; rfl
    have hB : multiActAtB mcfg r0 (fun _ => multiRecipComply mcfg) (t + 1) = .comply := by
      rw [multiActAtBEq]; dsimp only [multiRecipComply]; rw [hFlag]; rfl
    have hAlive : mcfg.floor ≤ multiResAt mcfg r0 (fun _ => multiRecipComply mcfg) (t + 1) := by
      rw [hResStep]; unfold multiStepReserve; rw [if_pos ih.2.2.2]
      unfold multiTotalDrain multiActionDrain
      have h1 : multiResAt mcfg r0 (fun _ => multiRecipComply mcfg) t + mcfg.regen - mcfg.regen ≤
          multiResAt mcfg r0 (fun _ => multiRecipComply mcfg) t + mcfg.regen -
            (mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain) :=
        natSubMonoRight _ hBal
      rw [addSubCancel] at h1
      exact Nat.le_trans ih.2.2.2 h1
    exact ⟨hFlag, hA, hB, hAlive⟩

private theorem multiRecipComplyNoRecover (mcfg : MultiCfg) (r0 : Nat) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiHistStrat)
    (hRecip : prof i = multiRecipComply mcfg) :
    ∀ H : Nat, H * mcfg.coopDrain ≤ multiHistDrainSum mcfg r0 H i prof
  | 0 => by
    change 0 * mcfg.coopDrain ≤ 0
    rw [Nat.zero_mul]; exact Nat.le_refl 0
  | h + 1 => by
    have ih := multiRecipComplyNoRecover mcfg r0 i prof hRecip h
    have hStep : mcfg.coopDrain ≤ multiActionDrain mcfg (multiActAt mcfg r0 prof i h) := by
      have hAct : multiActAt mcfg r0 prof i h =
          if histHasExcessDrain mcfg (multiRolloutStates mcfg r0 prof h).resHist
          then .extract else .comply := by
        cases i with
        | pA =>
          change multiActAtA mcfg r0 prof h = _
          rw [multiActAtAEq, hRecip]; rfl
        | pB =>
          change multiActAtB mcfg r0 prof h = _
          rw [multiActAtBEq, hRecip]; rfl
      rw [hAct]
      cases histHasExcessDrain mcfg (multiRolloutStates mcfg r0 prof h).resHist with
      | false => exact Nat.le_refl _
      | true => exact Nat.le_add_right _ _
    dsimp only [multiHistDrainSum]
    rw [Nat.succ_mul]
    exact Nat.add_le_add ih hStep

private theorem multiStepReserveDropStep (mcfg : MultiCfg) (r : Nat)
    (prof : CouplingPlayer → MultiAct) (d : Nat)
    (hDrainGt : mcfg.regen < d)
    (hDrainLe : d ≤ multiTotalDrain mcfg prof) :
    multiStepReserve mcfg r prof ≤ r - (d - mcfg.regen) := by
  let δ := d - mcfg.regen
  have hSplit : d = mcfg.regen + δ := (addSubOfLe (Nat.le_of_lt hDrainGt)).symm
  unfold multiStepReserve
  have hRegLe : (if mcfg.floor ≤ r then mcfg.regen else 0) ≤ mcfg.regen := by
    cases Nat.decLe mcfg.floor r with
    | isTrue h => rw [if_pos h]; exact Nat.le_refl _
    | isFalse h => rw [if_neg h]; exact Nat.zero_le _
  have h1 : r + (if mcfg.floor ≤ r then mcfg.regen else 0) - multiTotalDrain mcfg prof ≤
      r + mcfg.regen - d :=
    Nat.le_trans (natSubMonoLeft (Nat.add_le_add_left hRegLe r) _) (natSubMonoRight _ hDrainLe)
  rw [hSplit, natAddSubCancelLeftGen] at h1
  exact h1

/-- **Derived `k`-step gradual trigger collapse (`multiRecipTriggerForcesCollapse`):**
for ANY `mcfg` with `0 < mcfg.floor`, `baseDrain + 2 * coopDrain ≤ regen`, `0 < effExtractDrain`,
and `regen < baseDrain + coopDrain + effExtractDrain`, against `multiRecipComply mcfg` playing as B:
if A's first `.extract` occurs at step `t₀` and leaves `k` post-trigger steps (`t₀ + 1 + k ≤ H`)
with `r_{t₀ + 1} < floor + k * δ`, then `multiRecipComply`'s permanent `.extract` retaliation
inevitably drives the shared physical reserve below `floor` by step `H` (even if A retreats to
`.recover` forever after `t₀`). Zero 1-step collapse assumption! -/
theorem multiRecipTriggerForcesCollapse (mcfg : MultiCfg) (r0 H t₀ k : Nat)
    (stratA : MultiHistStrat)
    (hFloorPos : 0 < mcfg.floor)
    (hBal : mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain ≤ mcfg.regen)
    (hEffDrainPos : 0 < effExtractDrain mcfg)
    (hDrainGt : mcfg.regen < mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg)
    (hFirst : ∀ t, t < t₀ →
      multiActAtA mcfg r0 (mkStratProf stratA (multiRecipComply mcfg)) t ≠ .extract)
    (hExt : multiActAtA mcfg r0 (mkStratProf stratA (multiRecipComply mcfg)) t₀ = .extract)
    (hHorizon : t₀ + 1 + k ≤ H)
    (hSlack : multiResAt mcfg r0 (mkStratProf stratA (multiRecipComply mcfg)) (t₀ + 1) <
      mcfg.floor + k * ((mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg) - mcfg.regen)) :
    multiResAt mcfg r0 (mkStratProf stratA (multiRecipComply mcfg)) H < mcfg.floor := by
  let prof := mkStratProf stratA (multiRecipComply mcfg)
  let δ := (mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg) - mcfg.regen
  cases Nat.decLe mcfg.floor (multiResAt mcfg r0 prof t₀) with
  | isFalse hAlreadyDead =>
    exact multiCollapseAbsorbing mcfg r0 prof
      (Nat.le_trans (Nat.le_add_right t₀ (1 + k)) (Nat.add_assoc t₀ 1 k ▸ hHorizon))
      (Nat.lt_of_not_ge hAlreadyDead)
  | isTrue hAliveT0 =>
    have hAliveLe : ∀ t, t ≤ t₀ → mcfg.floor ≤ multiResAt mcfg r0 prof t :=
      (multiAliveAtHIffAll mcfg r0 t₀ prof).mp hAliveT0
    have hNoTrigger : ∀ t, t ≤ t₀ →
        histHasExcessDrain mcfg (multiRolloutStates mcfg r0 prof t).resHist = false ∧
        multiActAtB mcfg r0 prof t = .comply := by
      intro t
      induction t with
      | zero =>
        intro _
        exact ⟨rfl, rfl⟩
      | succ t ih =>
        intro hSucc
        have hPrev := ih (Nat.le_of_succ_le hSucc)
        have hNotExt : multiActAtA mcfg r0 prof t ≠ .extract := hFirst t (Nat.lt_of_succ_le hSucc)
        have hDrainLe : multiTotalDrain mcfg (mkProf (multiActAtA mcfg r0 prof t) .comply) ≤
            multiTotalDrain mcfg (fun _ => .comply) := by
          unfold multiTotalDrain mkProf
          cases hA : multiActAtA mcfg r0 prof t with
          | extract => exact False.elim (hNotExt hA)
          | comply => exact Nat.le_refl _
          | recover =>
            unfold multiActionDrain
            exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le _) _) _
        have hGeComp : multiStepReserve mcfg (multiResAt mcfg r0 prof t) (fun _ => .comply) ≤
            multiResAt mcfg r0 prof (t + 1) := by
          rw [multiResAtSucc, hPrev.2]
          unfold multiStepReserve
          exact natSubMonoRight _ hDrainLe
        have hFlag : histHasExcessDrain mcfg (multiRolloutStates mcfg r0 prof (t + 1)).resHist = false := by
          rw [histHasExcessDrainStep, hPrev.1, if_neg (Nat.not_lt_of_ge hGeComp), Bool.false_or]
        have hB : multiActAtB mcfg r0 prof (t + 1) = .comply := by
          rw [multiActAtBEq]; dsimp only [prof, mkStratProf, multiRecipComply]; rw [hFlag]; rfl
        exact ⟨hFlag, hB⟩
    have hBT0 : multiActAtB mcfg r0 prof t₀ = .comply := (hNoTrigger t₀ (Nat.le_refl _)).2
    have hStrictDrop : multiResAt mcfg r0 prof (t₀ + 1) <
        multiStepReserve mcfg (multiResAt mcfg r0 prof t₀) (fun _ => .comply) := by
      rw [multiResAtSucc, hExt, hBT0]
      unfold multiStepReserve
      rw [if_pos hAliveT0]
      have hDrainComp : multiTotalDrain mcfg (fun _ => .comply) =
          mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain := rfl
      have hDrainExt : multiTotalDrain mcfg (mkProf .extract .comply) =
          (mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain) + effExtractDrain mcfg := by
        unfold multiTotalDrain multiActionDrain mkProf
        dsimp only
        calc
          mcfg.baseDrain + (mcfg.coopDrain + effExtractDrain mcfg) + mcfg.coopDrain
              = (mcfg.baseDrain + mcfg.coopDrain) + (effExtractDrain mcfg + mcfg.coopDrain) := by
                  rw [← Nat.add_assoc mcfg.baseDrain, Nat.add_assoc]
          _ = (mcfg.baseDrain + mcfg.coopDrain) + (mcfg.coopDrain + effExtractDrain mcfg) := by
                  rw [Nat.add_comm (effExtractDrain mcfg)]
          _ = (mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain) + effExtractDrain mcfg := by
                  rw [← Nat.add_assoc]
      rw [hDrainComp, hDrainExt]
      have hALt : mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain <
          multiResAt mcfg r0 prof t₀ + mcfg.regen :=
        Nat.lt_of_le_of_lt hBal (Nat.lt_add_of_pos_left (Nat.lt_of_lt_of_le hFloorPos hAliveT0))
      exact natSubLtOfAddPos hALt hEffDrainPos
    have hFlagT1 : histHasExcessDrain mcfg (multiRolloutStates mcfg r0 prof (t₀ + 1)).resHist = true := by
      rw [histHasExcessDrainStep, if_pos hStrictDrop, Bool.or_true]
    have hDrop : ∀ m : Nat,
        multiResAt mcfg r0 prof (t₀ + 1 + m) ≤
          multiResAt mcfg r0 prof (t₀ + 1) - m * δ := by
      intro m
      induction m with
      | zero =>
        change multiResAt mcfg r0 prof (t₀ + 1) ≤ multiResAt mcfg r0 prof (t₀ + 1) - 0 * δ
        rw [Nat.zero_mul, Nat.sub_zero]; exact Nat.le_refl _
      | succ m ih =>
        have hFlagM : histHasExcessDrain mcfg
            (multiRolloutStates mcfg r0 prof (t₀ + 1 + m)).resHist = true :=
          histHasExcessDrainMono mcfg r0 prof (Nat.le_add_right (t₀ + 1) m) hFlagT1
        have hBM : multiActAtB mcfg r0 prof (t₀ + 1 + m) = .extract := by
          rw [multiActAtBEq]; dsimp only [prof, mkStratProf, multiRecipComply]; rw [hFlagM]; rfl
        have hDrainLe : mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg ≤
            multiTotalDrain mcfg
              (mkProf (multiActAtA mcfg r0 prof (t₀ + 1 + m)) (multiActAtB mcfg r0 prof (t₀ + 1 + m))) := by
          rw [hBM]; unfold multiTotalDrain multiActionDrain mkProf
          have h1 : mcfg.baseDrain + (mcfg.coopDrain + effExtractDrain mcfg) ≤
              mcfg.baseDrain + multiActionDrain mcfg (multiActAtA mcfg r0 prof (t₀ + 1 + m)) +
                (mcfg.coopDrain + effExtractDrain mcfg) :=
            Nat.add_le_add_right (Nat.le_add_right _ _) _
          rw [← Nat.add_assoc] at h1
          exact h1
        have hOne : multiResAt mcfg r0 prof (t₀ + 1 + (m + 1)) ≤
            multiResAt mcfg r0 prof (t₀ + 1 + m) - δ := by
          rw [← Nat.add_assoc, multiResAtSucc]
          exact multiStepReserveDropStep mcfg _ _ _ hDrainGt hDrainLe
        have hEqMul : (m + 1) * δ = m * δ + δ := Nat.succ_mul m δ
        rw [hEqMul, ← natSubSub]
        exact Nat.le_trans hOne (natSubMonoLeft ih δ)
    have hDeadK : multiResAt mcfg r0 prof (t₀ + 1 + k) < mcfg.floor :=
      Nat.lt_of_le_of_lt (hDrop k) (natSubLtOfLtAdd hFloorPos hSlack)
    exact multiCollapseAbsorbing mcfg r0 prof hHorizon hDeadK

/-- Symmetric `k`-step gradual trigger collapse when B deviates against `multiRecipComply` as A. -/
theorem multiRecipTriggerForcesCollapseB (mcfg : MultiCfg) (r0 H t₀ k : Nat)
    (stratB : MultiHistStrat)
    (hFloorPos : 0 < mcfg.floor)
    (hBal : mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain ≤ mcfg.regen)
    (hEffDrainPos : 0 < effExtractDrain mcfg)
    (hDrainGt : mcfg.regen < mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg)
    (hFirst : ∀ t, t < t₀ →
      multiActAtB mcfg r0 (mkStratProf (multiRecipComply mcfg) stratB) t ≠ .extract)
    (hExt : multiActAtB mcfg r0 (mkStratProf (multiRecipComply mcfg) stratB) t₀ = .extract)
    (hHorizon : t₀ + 1 + k ≤ H)
    (hSlack : multiResAt mcfg r0 (mkStratProf (multiRecipComply mcfg) stratB) (t₀ + 1) <
      mcfg.floor + k * ((mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg) - mcfg.regen)) :
    multiResAt mcfg r0 (mkStratProf (multiRecipComply mcfg) stratB) H < mcfg.floor := by
  have hSwapStep : ∀ (r : Nat) (a b : MultiAct),
      multiStepReserve mcfg r (mkProf a b) = multiStepReserve mcfg r (mkProf b a) := by
    intro r a b
    unfold multiStepReserve multiTotalDrain mkProf
    congr 1
    rw [Nat.add_assoc mcfg.baseDrain, Nat.add_comm (multiActionDrain mcfg a), ← Nat.add_assoc]
  have hSwap : ∀ n : Nat,
      (multiRolloutStates mcfg r0 (mkStratProf stratB (multiRecipComply mcfg)) n).resHist =
        (multiRolloutStates mcfg r0 (mkStratProf (multiRecipComply mcfg) stratB) n).resHist ∧
      (multiRolloutStates mcfg r0 (mkStratProf stratB (multiRecipComply mcfg)) n).actsA =
        (multiRolloutStates mcfg r0 (mkStratProf (multiRecipComply mcfg) stratB) n).actsB ∧
      (multiRolloutStates mcfg r0 (mkStratProf stratB (multiRecipComply mcfg)) n).actsB =
        (multiRolloutStates mcfg r0 (mkStratProf (multiRecipComply mcfg) stratB) n).actsA := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ n ih =>
      have hLenL := multiRolloutLengths mcfg r0 (mkStratProf stratB (multiRecipComply mcfg)) n
      have hLenR := multiRolloutLengths mcfg r0 (mkStratProf (multiRecipComply mcfg) stratB) n
      dsimp only [multiRolloutStates, multiRolloutStep, mkStratProf]
      rw [hLenL.2.1, hLenR.2.1, ih.1, ih.2.1, ih.2.2]
      refine ⟨?_, rfl, rfl⟩
      rw [hSwapStep]
  have hResEq : ∀ n : Nat,
      multiResAt mcfg r0 (mkStratProf stratB (multiRecipComply mcfg)) n =
      multiResAt mcfg r0 (mkStratProf (multiRecipComply mcfg) stratB) n := by
    intro n; unfold multiResAt; rw [(hSwap n).1]
  have hActEq : ∀ n : Nat,
      multiActAtA mcfg r0 (mkStratProf stratB (multiRecipComply mcfg)) n =
      multiActAtB mcfg r0 (mkStratProf (multiRecipComply mcfg) stratB) n := by
    intro n; unfold multiActAtA multiActAtB; rw [(hSwap (n + 1)).2.1]
  have hMain := multiRecipTriggerForcesCollapse mcfg r0 H t₀ k stratB
    hFloorPos hBal hEffDrainPos hDrainGt
    (fun t ht => by rw [hActEq t]; exact hFirst t ht)
    (by rw [hActEq t₀]; exact hExt)
    hHorizon
    (by rw [hResEq (t₀ + 1)]; exact hSlack)
  rwa [hResEq H] at hMain

/-! ### III.5 General Multi-Step Headline Theorems (`∀ mcfg, ∀ H, ∀ MultiHistStrat`) -/

/-- **General repeated coupled strong equilibrium (`generalRepeatedCoupledStrongEq`):**
for **ANY** `mcfg : MultiCfg` and **ANY** horizon `H : Nat` with `0 < mcfg.floor`,
`0 < effExtractDrain mcfg`, steady-state balance
`mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain = mcfg.regen`, non-pumping payoff/drain rate
`effExtractGain mcfg * mcfg.coopDrain ≤ mcfg.coopPay * effExtractDrain mcfg`, and cumulative
exposure exceeding maximum cumulative extraction gain for both players
(`expDen * (H * effExtractGain) < expNum * contValue` with `expNum ≤ expDen`):
1. `(multiRecipComply mcfg, multiRecipComply mcfg)` is a `KCoalitionStrongEq 2` of
   `multiRepeatedGame mcfg mcfg.floor H` over **ALL unrestricted `MultiHistStrat`** (zero finite
   strategy enums, handles arbitrary multi-step pump-and-burst deviations and endgame `t₀ = H - 1`);
2. the shared physical reserve stays `≥ mcfg.floor` for ALL `t ≤ H`. -/
theorem generalRepeatedCoupledStrongEq (mcfg : MultiCfg) (H : Nat)
    (hFloorPos : 0 < mcfg.floor)
    (hEffDrainPos : 0 < effExtractDrain mcfg)
    (hBal : mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain = mcfg.regen)
    (hNoPump : effExtractGain mcfg * mcfg.coopDrain ≤ mcfg.coopPay * effExtractDrain mcfg)
    (hExpALe : mcfg.expANum ≤ mcfg.expADen)
    (hExpBLe : mcfg.expBNum ≤ mcfg.expBDen)
    (hThrA : mcfg.expADen * (H * effExtractGain mcfg) < mcfg.expANum * mcfg.contValue)
    (hThrB : mcfg.expBDen * (H * effExtractGain mcfg) < mcfg.expBNum * mcfg.contValue) :
    KCoalitionStrongEq (multiRepeatedGame mcfg mcfg.floor H) 2 (fun _ => multiRecipComply mcfg) ∧
    (∀ t, t ≤ H →
      mcfg.floor ≤ multiResAt mcfg mcfg.floor (fun _ => multiRecipComply mcfg) t) := by
  have hMutual := multiRecipComplyMutualStay mcfg mcfg.floor (Nat.le_refl _) (Nat.le_of_eq hBal)
  have hSafe : ∀ t, t ≤ H →
      mcfg.floor ≤ multiResAt mcfg mcfg.floor (fun _ => multiRecipComply mcfg) t :=
    fun t _ => (hMutual t).2.2.2
  have hCumMutual : ∀ (i : CouplingPlayer) (n : Nat),
      multiCumPay mcfg mcfg.floor n i (fun _ => multiRecipComply mcfg) = n * mcfg.coopPay := by
    intro i n
    induction n with
    | zero =>
      change 0 = 0 * mcfg.coopPay; rw [Nat.zero_mul]
    | succ n ih =>
      dsimp only [multiCumPay]
      have hAct : multiActAt mcfg mcfg.floor (fun _ => multiRecipComply mcfg) i n = .comply := by
        cases i with
        | pA => exact (hMutual n).2.1
        | pB => exact (hMutual n).2.2.1
      rw [ih, hAct, Nat.succ_mul]; rfl
  have hUtilMutual : ∀ i : CouplingPlayer,
      multiRepeatedUtility mcfg mcfg.floor H i (fun _ => multiRecipComply mcfg) =
        expDenOf mcfg i * (H * mcfg.coopPay) + expDenOf mcfg i * mcfg.contValue := by
    intro i
    unfold multiRepeatedUtility multiRetainedCont
    rw [hCumMutual i H, if_pos (hSafe H (Nat.le_refl H))]
  have hMustSurvive : ∀ (i : CouplingPlayer) (prof' : CouplingPlayer → MultiHistStrat),
      multiRepeatedUtility mcfg mcfg.floor H i (fun _ => multiRecipComply mcfg) <
        multiRepeatedUtility mcfg mcfg.floor H i prof' →
      mcfg.floor ≤ multiResAt mcfg mcfg.floor prof' H := by
    intro i prof' hGain
    cases Nat.decLe mcfg.floor (multiResAt mcfg mcfg.floor prof' H) with
    | isTrue hOk => exact hOk
    | isFalse hDead =>
      exfalso
      have hExpLe : expNumOf mcfg i ≤ expDenOf mcfg i := by
        cases i with | pA => exact hExpALe | pB => exact hExpBLe
      have hThr : expDenOf mcfg i * (H * effExtractGain mcfg) < expNumOf mcfg i * mcfg.contValue := by
        cases i with | pA => exact hThrA | pB => exact hThrB
      have hPayLe := multiCumPayLeMax mcfg mcfg.floor i prof' H
      have hSplit : (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue +
          expNumOf mcfg i * mcfg.contValue = expDenOf mcfg i * mcfg.contValue := by
        rw [← natAddMul, subAddCancel hExpLe]
      have hDevLe : multiRepeatedUtility mcfg mcfg.floor H i prof' ≤
          (expDenOf mcfg i * (H * mcfg.coopPay) +
            (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue) +
          expDenOf mcfg i * (H * effExtractGain mcfg) := by
        unfold multiRepeatedUtility multiRetainedCont
        rw [if_neg hDead]
        calc
          expDenOf mcfg i * multiCumPay mcfg mcfg.floor H i prof' +
              (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue
              ≤ expDenOf mcfg i * (H * mcfg.coopPay + H * effExtractGain mcfg) +
                  (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue :=
                Nat.add_le_add_right (Nat.mul_le_mul_left _ hPayLe) _
          _ = (expDenOf mcfg i * (H * mcfg.coopPay) +
                (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue) +
              expDenOf mcfg i * (H * effExtractGain mcfg) := by
                rw [Nat.mul_add, Nat.add_assoc,
                    Nat.add_comm (expDenOf mcfg i * (H * effExtractGain mcfg)), ← Nat.add_assoc]
      have hCurEq : multiRepeatedUtility mcfg mcfg.floor H i (fun _ => multiRecipComply mcfg) =
          (expDenOf mcfg i * (H * mcfg.coopPay) +
            (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue) +
          expNumOf mcfg i * mcfg.contValue := by
        rw [hUtilMutual i, ← hSplit, Nat.add_assoc]
      have hLt : multiRepeatedUtility mcfg mcfg.floor H i prof' <
          multiRepeatedUtility mcfg mcfg.floor H i (fun _ => multiRecipComply mcfg) := by
        rw [hCurEq]
        exact Nat.lt_of_le_of_lt hDevLe (Nat.add_lt_add_left hThr _)
      exact Nat.not_lt_of_ge (Nat.le_of_lt hLt) hGain
  have hPayGainOfUtil : ∀ (i : CouplingPlayer) (prof' : CouplingPlayer → MultiHistStrat),
      multiRepeatedUtility mcfg mcfg.floor H i (fun _ => multiRecipComply mcfg) <
        multiRepeatedUtility mcfg mcfg.floor H i prof' →
      H * mcfg.coopPay < multiCumPay mcfg mcfg.floor H i prof' := by
    intro i prof' hGain
    have hAlive := hMustSurvive i prof' hGain
    rw [hUtilMutual i] at hGain
    unfold multiRepeatedUtility multiRetainedCont at hGain
    rw [if_pos hAlive] at hGain
    exact natLtOfMulLtMulLeft (Nat.lt_of_add_lt_add_right hGain)
  have hContraDrain : ∀ (prof' : CouplingPlayer → MultiHistStrat),
      mcfg.floor ≤ multiResAt mcfg mcfg.floor prof' H →
      H * mcfg.coopDrain + H * mcfg.coopDrain <
        multiHistDrainSum mcfg mcfg.floor H .pA prof' +
        multiHistDrainSum mcfg mcfg.floor H .pB prof' → False := by
    intro prof' hAliveH hExcess
    have hAll := (multiAliveAtHIffAll mcfg mcfg.floor H prof').mp hAliveH
    have hCons := multiReserveBalanceEq mcfg mcfg.floor prof' hFloorPos H hAll
    rw [multiTotalDrainSumEq] at hCons
    have hRegEq : H * mcfg.regen =
        H * mcfg.baseDrain + H * mcfg.coopDrain + H * mcfg.coopDrain := by
      rw [← hBal, Nat.mul_add, Nat.mul_add]
    have hDrainLt : H * mcfg.regen <
        H * mcfg.baseDrain + multiHistDrainSum mcfg mcfg.floor H .pA prof' +
        multiHistDrainSum mcfg mcfg.floor H .pB prof' := by
      rw [hRegEq, Nat.add_assoc (H * mcfg.baseDrain), Nat.add_assoc (H * mcfg.baseDrain)]
      exact Nat.add_lt_add_left hExcess _
    have hLt1 : mcfg.floor + H * mcfg.regen <
        multiResAt mcfg mcfg.floor prof' H +
          (H * mcfg.baseDrain + multiHistDrainSum mcfg mcfg.floor H .pA prof' +
           multiHistDrainSum mcfg mcfg.floor H .pB prof') :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hDrainLt _)
        (Nat.add_le_add_right hAliveH _)
    rw [hCons] at hLt1
    exact Nat.lt_irrefl _ hLt1
  refine ⟨?_, hSafe⟩
  intro C hNd h1 hLe prof' hDev hAll
  cases C with
  | nil => exact Nat.not_succ_le_zero 0 h1
  | cons i rest =>
    have hGi := hAll i (.head _)
    have hAlive := hMustSurvive i prof' hGi
    have hDi : H * mcfg.coopDrain < multiHistDrainSum mcfg mcfg.floor H i prof' :=
      multiExcessDrainOfPayGain mcfg mcfg.floor H i prof' hEffDrainPos hNoPump
        (hPayGainOfUtil i prof' hGi)
    cases rest with
    | nil =>
      cases i with
      | pA =>
        have hB : prof' .pB = multiRecipComply mcfg := hDev .pB (fun hMem => by
          cases hMem with | tail _ hT => nomatch hT)
        have hDj := multiRecipComplyNoRecover mcfg mcfg.floor .pB prof' hB H
        exact hContraDrain prof' hAlive (Nat.add_lt_add_of_lt_of_le hDi hDj)
      | pB =>
        have hA : prof' .pA = multiRecipComply mcfg := hDev .pA (fun hMem => by
          cases hMem with | tail _ hT => nomatch hT)
        have hDj := multiRecipComplyNoRecover mcfg mcfg.floor .pA prof' hA H
        exact hContraDrain prof' hAlive (Nat.add_lt_add_of_le_of_lt hDj hDi)
    | cons j rest2 =>
      cases rest2 with
      | cons _ _ =>
        exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hLe)))
      | nil =>
        have hGj := hAll j (.tail _ (.head _))
        have hDj : H * mcfg.coopDrain < multiHistDrainSum mcfg mcfg.floor H j prof' :=
          multiExcessDrainOfPayGain mcfg mcfg.floor H j prof' hEffDrainPos hNoPump
            (hPayGainOfUtil j prof' hGj)
        have hNeIJ : i ≠ j := by
          cases hNd with | cons h _ => exact h j (.head _)
        cases i with
        | pA =>
          cases j with
          | pA => exact False.elim (hNeIJ rfl)
          | pB => exact hContraDrain prof' hAlive (Nat.lt_trans (Nat.add_lt_add_left hDj _) (Nat.add_lt_add_right hDi _))
        | pB =>
          cases j with
          | pA => exact hContraDrain prof' hAlive (Nat.lt_trans (Nat.add_lt_add_left hDi _) (Nat.add_lt_add_right hDj _))
          | pB => exact False.elim (hNeIJ rfl)

/-- **General decoupled invasion breaks ALL safe Nash equilibria (`generalDecoupledInvasionBreaksAllSafeNash`):**
for **ANY** `mcfg : MultiCfg`, initial reserve `r0 : Nat`, horizon `H : Nat`, and **ANY**
unrestricted history-dependent profile `prof : CouplingPlayer → MultiHistStrat`:
whenever `0 < mcfg.floor`, `mcfg.expBNum = 0`, `0 < mcfg.expBDen`, `0 < effExtractGain mcfg`,
`mcfg.regen < mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg` (implied immediately by
`mcfg.regen < mcfg.baseDrain + effExtractDrain mcfg`), and `r0 < mcfg.floor + H * δ`
(`δ := baseDrain + coopDrain + effExtractDrain - regen`), `prof` CANNOT simultaneously be a
`PureNashProfile` of `multiRepeatedGame mcfg r0 H` AND keep `mcfg.floor ≤ reserve` for all `t ≤ H`. -/
theorem generalDecoupledInvasionBreaksAllSafeNash (mcfg : MultiCfg) (r0 H : Nat)
    (prof : CouplingPlayer → MultiHistStrat)
    (hFloorPos : 0 < mcfg.floor)
    (hDecB : mcfg.expBNum = 0)
    (hDenBPos : 0 < mcfg.expBDen)
    (hGainPos : 0 < effExtractGain mcfg)
    (hDrainGt : mcfg.regen < mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg)
    (hHorizon : r0 < mcfg.floor +
      H * ((mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg) - mcfg.regen)) :
    ¬ (PureNashProfile (multiRepeatedGame mcfg r0 H) prof ∧
        ∀ t, t ≤ H → mcfg.floor ≤ multiResAt mcfg r0 prof t) := by
  intro ⟨hNash, hSafe⟩
  let δ := (mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg) - mcfg.regen
  have hRetB : ∀ r' : Nat, multiRetainedCont mcfg .pB r' = mcfg.expBDen * mcfg.contValue := by
    intro r'
    unfold multiRetainedCont
    change (if mcfg.floor ≤ r' then mcfg.expBDen * mcfg.contValue
            else (mcfg.expBDen - mcfg.expBNum) * mcfg.contValue) = mcfg.expBDen * mcfg.contValue
    rw [hDecB, Nat.sub_zero]
    cases Nat.decLe mcfg.floor r' with
    | isTrue h => rw [if_pos h]
    | isFalse h => rw [if_neg h]
  let prof' := updateAct prof .pB multiAlwaysExtract
  have hBExt' : ∀ t : Nat, multiActAtB mcfg r0 prof' t = .extract := by
    intro t
    rw [multiActAtBEq]
    dsimp only [prof']
    rw [updateActSelf]; rfl
  have hPayB' : ∀ n : Nat,
      multiCumPay mcfg r0 n .pB prof' = n * (mcfg.coopPay + effExtractGain mcfg) := by
    intro n
    induction n with
    | zero => change 0 = 0 * _; rw [Nat.zero_mul]
    | succ n ih =>
      dsimp only [multiCumPay, multiActAt]
      rw [ih, hBExt' n, Nat.succ_mul]; rfl
  have hPayBLe : ∀ n : Nat,
      multiCumPay mcfg r0 n .pB prof ≤ n * (mcfg.coopPay + effExtractGain mcfg) := by
    intro n
    induction n with
    | zero => change 0 ≤ 0 * _; rw [Nat.zero_mul]; exact Nat.le_refl 0
    | succ n ih =>
      dsimp only [multiCumPay]
      have hStep : multiStagePay mcfg (multiActAt mcfg r0 prof .pB n) ≤
          mcfg.coopPay + effExtractGain mcfg := by
        cases multiActAt mcfg r0 prof .pB n with
        | recover => exact Nat.zero_le _
        | comply => exact Nat.le_add_right _ _
        | extract => exact Nat.le_refl _
      rw [Nat.succ_mul]
      exact Nat.add_le_add ih hStep
  have hAllBExtract : ∀ t, t < H → multiActAtB mcfg r0 prof t = .extract := by
    intro t ht
    cases hB : multiActAtB mcfg r0 prof t with
    | extract => rfl
    | comply =>
      exfalso
      have hStrict : multiCumPay mcfg r0 H .pB prof <
          H * (mcfg.coopPay + effExtractGain mcfg) := by
        have hAtT : multiCumPay mcfg r0 (t + 1) .pB prof <
            (t + 1) * (mcfg.coopPay + effExtractGain mcfg) := by
          dsimp only [multiCumPay, multiActAt]
          rw [hB, Nat.succ_mul]
          exact Nat.add_lt_add_of_le_of_lt (hPayBLe t) (Nat.lt_add_of_pos_right hGainPos)
        have hExtend : ∀ m : Nat,
            multiCumPay mcfg r0 (t + 1 + m) .pB prof <
              (t + 1 + m) * (mcfg.coopPay + effExtractGain mcfg) := by
          intro m
          induction m with
          | zero => exact hAtT
          | succ m ih =>
            rw [← Nat.add_assoc]
            dsimp only [multiCumPay]
            have hStep : multiStagePay mcfg (multiActAt mcfg r0 prof .pB (t + 1 + m)) ≤
                mcfg.coopPay + effExtractGain mcfg := by
              cases multiActAt mcfg r0 prof .pB (t + 1 + m) with
              | recover => exact Nat.zero_le _
              | comply => exact Nat.le_add_right _ _
              | extract => exact Nat.le_refl _
            rw [Nat.succ_mul]
            exact Nat.add_lt_add_of_lt_of_le ih hStep
        have hEq : t + 1 + (H - (t + 1)) = H := by
          rw [Nat.add_comm]; exact subAddCancel ht
        have := hExtend (H - (t + 1))
        rwa [hEq] at this
      have hUtilLt : multiRepeatedUtility mcfg r0 H .pB prof <
          multiRepeatedUtility mcfg r0 H .pB prof' := by
        unfold multiRepeatedUtility
        rw [hRetB, hRetB, hPayB' H]
        exact Nat.add_lt_add_right ((natMulLtMulLeftIff hDenBPos).mpr hStrict) _
      exact hNash .pB multiAlwaysExtract hUtilLt
    | recover =>
      exfalso
      have hStrict : multiCumPay mcfg r0 H .pB prof <
          H * (mcfg.coopPay + effExtractGain mcfg) := by
        have hAtT : multiCumPay mcfg r0 (t + 1) .pB prof <
            (t + 1) * (mcfg.coopPay + effExtractGain mcfg) := by
          dsimp only [multiCumPay, multiActAt]
          rw [hB, Nat.succ_mul]
          have hPos : 0 < mcfg.coopPay + effExtractGain mcfg :=
            Nat.lt_of_lt_of_le hGainPos (Nat.le_add_left _ _)
          exact Nat.add_lt_add_of_le_of_lt (hPayBLe t) hPos
        have hExtend : ∀ m : Nat,
            multiCumPay mcfg r0 (t + 1 + m) .pB prof <
              (t + 1 + m) * (mcfg.coopPay + effExtractGain mcfg) := by
          intro m
          induction m with
          | zero => exact hAtT
          | succ m ih =>
            rw [← Nat.add_assoc]
            dsimp only [multiCumPay]
            have hStep : multiStagePay mcfg (multiActAt mcfg r0 prof .pB (t + 1 + m)) ≤
                mcfg.coopPay + effExtractGain mcfg := by
              cases multiActAt mcfg r0 prof .pB (t + 1 + m) with
              | recover => exact Nat.zero_le _
              | comply => exact Nat.le_add_right _ _
              | extract => exact Nat.le_refl _
            rw [Nat.succ_mul]
            exact Nat.add_lt_add_of_lt_of_le ih hStep
        have hEq : t + 1 + (H - (t + 1)) = H := by
          rw [Nat.add_comm]; exact subAddCancel ht
        have := hExtend (H - (t + 1))
        rwa [hEq] at this
      have hUtilLt : multiRepeatedUtility mcfg r0 H .pB prof <
          multiRepeatedUtility mcfg r0 H .pB prof' := by
        unfold multiRepeatedUtility
        rw [hRetB, hRetB, hPayB' H]
        exact Nat.add_lt_add_right ((natMulLtMulLeftIff hDenBPos).mpr hStrict) _
      exact hNash .pB multiAlwaysExtract hUtilLt
  have hDrop : ∀ n : Nat, n ≤ H → multiResAt mcfg r0 prof n ≤ r0 - n * δ := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [multiResAtZero, Nat.zero_mul, Nat.sub_zero]; exact Nat.le_refl _
    | succ n ih =>
      intro hn
      have hPrev := ih (Nat.le_of_succ_le hn)
      have hDrainLe : mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg ≤
          multiTotalDrain mcfg (mkProf (multiActAtA mcfg r0 prof n) (multiActAtB mcfg r0 prof n)) := by
        rw [hAllBExtract n (Nat.lt_of_succ_le hn)]
        unfold multiTotalDrain multiActionDrain mkProf
        have h1 : mcfg.baseDrain + (mcfg.coopDrain + effExtractDrain mcfg) ≤
            mcfg.baseDrain + multiActionDrain mcfg (multiActAtA mcfg r0 prof n) +
              (mcfg.coopDrain + effExtractDrain mcfg) :=
          Nat.add_le_add_right (Nat.le_add_right _ _) _
        rw [← Nat.add_assoc] at h1
        exact h1
      have hOne : multiResAt mcfg r0 prof (n + 1) ≤ multiResAt mcfg r0 prof n - δ := by
        rw [multiResAtSucc]
        exact multiStepReserveDropStep mcfg _ _ _ hDrainGt hDrainLe
      have hEqMul : (n + 1) * δ = n * δ + δ := Nat.succ_mul n δ
      rw [hEqMul, ← natSubSub]
      exact Nat.le_trans hOne (natSubMonoLeft hPrev δ)
  have hDeadH : multiResAt mcfg r0 prof H < mcfg.floor :=
    Nat.lt_of_le_of_lt (hDrop H (Nat.le_refl H)) (natSubLtOfLtAdd hFloorPos hHorizon)
  exact Nat.not_lt_of_ge (hSafe H (Nat.le_refl H)) hDeadH

/-- **Parametric multi-step containment dichotomy (`generalMultiStepContainmentDichotomy`):**
for **ANY** `mcfg : MultiCfg` with decoupled player B (`mcfg.expBNum = 0`), **ANY** `r0 : Nat`,
**ANY** horizon `H : Nat`, and cap `capLow : Nat`:
1. **Uncontained branch:** under `regen < baseDrain + coopDrain + effExtractDrain mcfg` and
   `r0 < floor + H * δ`, NO unrestricted `MultiHistStrat` profile is both a `PureNashProfile` of
   `multiRepeatedGame mcfg r0 H` and host-safe through `H`;
2. **Capped containment branch (`{ mcfg with freeRiderCap := capLow }`):** when
   `baseDrain + 2 * coopDrain + capLow ≤ regen` and `expADen * capLow < expANum * contValue`,
   lowering only `freeRiderCap` bounds B's extraction drain, keeps
   `(multiAlwaysComply, multiAlwaysExtract)` host-safe for ALL `t ≤ H`, restores coinductive
   `CanKeep (multiOmniTriple mcfgCap) ⟨r0, 0, 0⟩`, and still breaks
   `(multiAlwaysComply, multiAlwaysComply)` (B still extracts up to `capLow`). -/
theorem generalMultiStepContainmentDichotomy (mcfg : MultiCfg) (r0 H capLow : Nat)
    (hFloorPos : 0 < mcfg.floor)
    (hAlive0 : mcfg.floor ≤ r0)
    (hDecB : mcfg.expBNum = 0)
    (hDenBPos : 0 < mcfg.expBDen)
    (hExpALe : mcfg.expANum ≤ mcfg.expADen)
    (hGainPos : 0 < effExtractGain mcfg)
    (hCapGainPos : 0 < natMin mcfg.defectGain capLow)
    (hDrainGt : mcfg.regen < mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg)
    (hHorizon : r0 < mcfg.floor +
      H * ((mcfg.baseDrain + mcfg.coopDrain + effExtractDrain mcfg) - mcfg.regen))
    (hCapDrainOk : mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain + capLow ≤ mcfg.regen)
    (hThrA : mcfg.expADen * capLow < mcfg.expANum * mcfg.contValue)
    (hHPos : 0 < H) :
    let mcfgCap := { mcfg with freeRiderCap := capLow }
    (∀ prof : CouplingPlayer → MultiHistStrat,
      ¬ (PureNashProfile (multiRepeatedGame mcfg r0 H) prof ∧
          ∀ t, t ≤ H → mcfg.floor ≤ multiResAt mcfg r0 prof t)) ∧
    (effExtractDrain mcfgCap ≤ capLow) ∧
    (mcfgCap.baseDrain + mcfgCap.coopDrain + mcfgCap.coopDrain +
      effExtractDrain mcfgCap ≤ mcfgCap.regen) ∧
    (∀ t, t ≤ H →
      mcfgCap.floor ≤ multiResAt mcfgCap r0 (mkStratProf multiAlwaysComply multiAlwaysExtract) t) ∧
    CanKeep (multiOmniTriple mcfgCap) ⟨r0, 0, 0⟩ ∧
    ¬ PureNashProfile (multiRepeatedGame mcfgCap r0 H) (fun _ => multiAlwaysComply) := by
  intro mcfgCap
  have hUncont : ∀ prof : CouplingPlayer → MultiHistStrat,
      ¬ (PureNashProfile (multiRepeatedGame mcfg r0 H) prof ∧
          ∀ t, t ≤ H → mcfg.floor ≤ multiResAt mcfg r0 prof t) :=
    fun prof => generalDecoupledInvasionBreaksAllSafeNash mcfg r0 H prof
      hFloorPos hDecB hDenBPos hGainPos hDrainGt hHorizon
  have hPartII := containmentCapRestoresViability mcfg ⟨r0, 0, 0⟩ capLow
    hDecB hDenBPos hExpALe hCapGainPos hCapDrainOk hThrA hAlive0
  have hEffDLe : effExtractDrain mcfgCap ≤ capLow := natMinLeRight _ _
  have hCESafe : ∀ t : Nat,
      mcfgCap.floor ≤ multiResAt mcfgCap r0 (mkStratProf multiAlwaysComply multiAlwaysExtract) t := by
    intro t
    induction t with
    | zero => exact hAlive0
    | succ t ih =>
      rw [multiResAtSucc, multiActAtAEq, multiActAtBEq]
      change mcfgCap.floor ≤ multiStepReserve mcfgCap _ (mkProf .comply .extract)
      unfold multiStepReserve
      rw [if_pos ih]
      have hD : multiTotalDrain mcfgCap (mkProf .comply .extract) ≤ mcfgCap.regen := by
        unfold multiTotalDrain multiActionDrain mkProf
        rw [← Nat.add_assoc]
        exact hPartII.1
      have h1 : multiResAt mcfgCap r0 (mkStratProf multiAlwaysComply multiAlwaysExtract) t +
            mcfgCap.regen - mcfgCap.regen ≤
          multiResAt mcfgCap r0 (mkStratProf multiAlwaysComply multiAlwaysExtract) t +
            mcfgCap.regen - multiTotalDrain mcfgCap (mkProf .comply .extract) :=
        natSubMonoRight _ hD
      rw [addSubCancel] at h1
      exact Nat.le_trans ih h1
  have hNotCompNash :
      ¬ PureNashProfile (multiRepeatedGame mcfgCap r0 H) (fun _ => multiAlwaysComply) := by
    intro hNash
    have hRetB : ∀ r' : Nat, multiRetainedCont mcfgCap .pB r' = mcfg.expBDen * mcfg.contValue := by
      intro r'
      unfold multiRetainedCont
      change (if mcfg.floor ≤ r' then mcfg.expBDen * mcfg.contValue
              else (mcfg.expBDen - mcfg.expBNum) * mcfg.contValue) = mcfg.expBDen * mcfg.contValue
      rw [hDecB, Nat.sub_zero]
      cases Nat.decLe mcfg.floor r' with
      | isTrue h => rw [if_pos h]
      | isFalse h => rw [if_neg h]
    have hPayComp : ∀ n : Nat,
        multiCumPay mcfgCap r0 n .pB (fun _ => multiAlwaysComply) = n * mcfg.coopPay := by
      intro n
      induction n with
      | zero => change 0 = 0 * _; rw [Nat.zero_mul]
      | succ n ih =>
        dsimp only [multiCumPay, multiActAt]
        rw [ih, multiActAtBEq, Nat.succ_mul]; rfl
    let profDev := updateAct (fun _ : CouplingPlayer => multiAlwaysComply) .pB multiAlwaysExtract
    have hPayDev : ∀ n : Nat,
        multiCumPay mcfgCap r0 n .pB profDev = n * (mcfg.coopPay + effExtractGain mcfgCap) := by
      intro n
      induction n with
      | zero => change 0 = 0 * _; rw [Nat.zero_mul]
      | succ n ih =>
        dsimp only [multiCumPay, multiActAt]
        rw [ih, multiActAtBEq]
        dsimp only [profDev]; rw [updateActSelf, Nat.succ_mul]; rfl
    have hLtPay : H * mcfg.coopPay < H * (mcfg.coopPay + effExtractGain mcfgCap) :=
      (natMulLtMulLeftIff hHPos).mpr (Nat.lt_add_of_pos_right hCapGainPos)
    have hUtilLt : multiRepeatedUtility mcfgCap r0 H .pB (fun _ => multiAlwaysComply) <
        multiRepeatedUtility mcfgCap r0 H .pB profDev := by
      unfold multiRepeatedUtility
      rw [hRetB, hRetB, hPayComp H, hPayDev H]
      exact Nat.add_lt_add_right ((natMulLtMulLeftIff hDenBPos).mpr hLtPay) _
    exact hNash .pB multiAlwaysExtract hUtilLt
  exact ⟨hUncont, hEffDLe, hPartII.1, fun t _ => hCESafe t, hPartII.2.2.2, hNotCompNash⟩

/-- **Companion capped equilibrium (`cappedBothExtractStrongEq`):**
when `freeRiderCap := capLow` is low enough that **both** players can extract simultaneously
without breaching `floor` (`baseDrain + 2 * coopDrain + 2 * capLow ≤ regen`),
`(multiAlwaysExtract, multiAlwaysExtract)` is a `KCoalitionStrongEq 2` of
`multiRepeatedGame mcfgCap r0 H` and keeps `reserve ≥ floor` for all `t ≤ H` — showing honestly
that capping alone stops collapse by absorbing bounded extraction, NOT by restoring compliance. -/
theorem cappedBothExtractStrongEq (mcfg : MultiCfg) (r0 H capLow : Nat)
    (hAlive0 : mcfg.floor ≤ r0)
    (hCapBothOk : mcfg.baseDrain + mcfg.coopDrain + mcfg.coopDrain + capLow + capLow ≤ mcfg.regen) :
    let mcfgCap := { mcfg with freeRiderCap := capLow }
    KCoalitionStrongEq (multiRepeatedGame mcfgCap r0 H) 2 (fun _ => multiAlwaysExtract) ∧
    (∀ t, t ≤ H → mcfgCap.floor ≤ multiResAt mcfgCap r0 (fun _ => multiAlwaysExtract) t) := by
  intro mcfgCap
  have hEffDLe : effExtractDrain mcfgCap ≤ capLow := natMinLeRight _ _
  have hEEDrain : multiTotalDrain mcfgCap (fun _ => .extract) ≤ mcfgCap.regen := by
    unfold multiTotalDrain multiActionDrain
    have hEq : mcfgCap.baseDrain + (mcfgCap.coopDrain + effExtractDrain mcfgCap) +
        (mcfgCap.coopDrain + effExtractDrain mcfgCap) =
        mcfgCap.baseDrain + mcfgCap.coopDrain + mcfgCap.coopDrain +
          effExtractDrain mcfgCap + effExtractDrain mcfgCap := by
      calc
        mcfgCap.baseDrain + (mcfgCap.coopDrain + effExtractDrain mcfgCap) +
            (mcfgCap.coopDrain + effExtractDrain mcfgCap)
            = mcfgCap.baseDrain + mcfgCap.coopDrain + effExtractDrain mcfgCap +
                mcfgCap.coopDrain + effExtractDrain mcfgCap := by
                rw [← Nat.add_assoc mcfgCap.baseDrain,
                    ← Nat.add_assoc (mcfgCap.baseDrain + mcfgCap.coopDrain + effExtractDrain mcfgCap)]
        _ = mcfgCap.baseDrain + mcfgCap.coopDrain + mcfgCap.coopDrain +
              effExtractDrain mcfgCap + effExtractDrain mcfgCap := by
                rw [Nat.add_assoc (mcfgCap.baseDrain + mcfgCap.coopDrain) (effExtractDrain mcfgCap),
                    Nat.add_comm (effExtractDrain mcfgCap) mcfgCap.coopDrain,
                    ← Nat.add_assoc (mcfgCap.baseDrain + mcfgCap.coopDrain)]
    rw [hEq]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left hEffDLe _) hEffDLe) hCapBothOk
  have hEESafe : ∀ t : Nat,
      mcfgCap.floor ≤ multiResAt mcfgCap r0 (fun _ => multiAlwaysExtract) t := by
    intro t
    induction t with
    | zero => exact hAlive0
    | succ t ih =>
      rw [multiResAtSucc, multiActAtAEq, multiActAtBEq]
      change mcfgCap.floor ≤ multiStepReserve mcfgCap _ (fun _ => .extract)
      unfold multiStepReserve; rw [if_pos ih]
      have h1 : multiResAt mcfgCap r0 (fun _ => multiAlwaysExtract) t + mcfgCap.regen - mcfgCap.regen ≤
          multiResAt mcfgCap r0 (fun _ => multiAlwaysExtract) t + mcfgCap.regen -
            multiTotalDrain mcfgCap (fun _ => .extract) :=
        natSubMonoRight _ hEEDrain
      rw [addSubCancel] at h1
      exact Nat.le_trans ih h1
  have hPayEE : ∀ (i : CouplingPlayer) (n : Nat),
      multiCumPay mcfgCap r0 n i (fun _ => multiAlwaysExtract) =
        n * mcfgCap.coopPay + n * effExtractGain mcfgCap := by
    intro i n
    induction n with
    | zero => change 0 = 0 * _ + 0 * _; rw [Nat.zero_mul, Nat.zero_mul]
    | succ n ih =>
      dsimp only [multiCumPay]
      have hAct : multiActAt mcfgCap r0 (fun _ => multiAlwaysExtract) i n = .extract := by
        cases i with
        | pA => exact multiActAtAEq mcfgCap r0 (fun _ => multiAlwaysExtract) n
        | pB => exact multiActAtBEq mcfgCap r0 (fun _ => multiAlwaysExtract) n
      rw [ih, hAct, Nat.succ_mul, Nat.succ_mul]
      dsimp only [multiStagePay]
      rw [Nat.add_assoc (n * mcfgCap.coopPay), ← Nat.add_assoc (n * effExtractGain mcfgCap),
          Nat.add_comm (n * effExtractGain mcfgCap) mcfgCap.coopPay,
          Nat.add_assoc mcfgCap.coopPay, ← Nat.add_assoc]
  refine ⟨fun C _ h1 _ prof' _ hAll => ?_, fun t _ => hEESafe t⟩
  cases C with
  | nil => exact Nat.not_succ_le_zero 0 h1
  | cons i _ =>
    have hGi := hAll i (.head _)
    have hRetLe : multiRetainedCont mcfgCap i (multiResAt mcfgCap r0 prof' H) ≤
        expDenOf mcfgCap i * mcfgCap.contValue := by
      unfold multiRetainedCont
      cases Nat.decLe mcfgCap.floor (multiResAt mcfgCap r0 prof' H) with
      | isTrue h => rw [if_pos h]; exact Nat.le_refl _
      | isFalse h => rw [if_neg h]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hCur : multiRepeatedUtility mcfgCap r0 H i (fun _ => multiAlwaysExtract) =
        expDenOf mcfgCap i * (H * mcfgCap.coopPay + H * effExtractGain mcfgCap) +
          expDenOf mcfgCap i * mcfgCap.contValue := by
      unfold multiRepeatedUtility multiRetainedCont
      rw [hPayEE i H, if_pos (hEESafe H)]
    have hDevLe : multiRepeatedUtility mcfgCap r0 H i prof' ≤
        expDenOf mcfgCap i * (H * mcfgCap.coopPay + H * effExtractGain mcfgCap) +
          expDenOf mcfgCap i * mcfgCap.contValue := by
      unfold multiRepeatedUtility
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (multiCumPayLeMax mcfgCap r0 i prof' H)) hRetLe
    dsimp only [multiRepeatedGame, natPayoffGame] at hGi
    exact Nat.not_lt_of_ge (hCur ▸ hDevLe) hGi

/-! ### III.6 Anti-Playhouse Multi-Step Equivalence (RL-01, Definitional) -/

/-- Non-agential multi-step passive lineage net mass after horizon `H`: no utility, foresight, or
altruism label. Upon host collapse at horizon `H`, fraction `expNumOf / expDenOf` of the lineage's
continuation mass is passively removed. -/
def multiStepPassiveLineageNetMass (mcfg : MultiCfg) (r0 H : Nat) (i : CouplingPlayer)
    (prof : CouplingPlayer → MultiHistStrat) : Nat :=
  expDenOf mcfg i * multiCumPay mcfg r0 H i prof +
    if mcfg.floor ≤ multiResAt mcfg r0 prof H then
      expDenOf mcfg i * mcfg.contValue
    else
      (expDenOf mcfg i - expNumOf mcfg i) * mcfg.contValue

/-- **Multi-step anti-playhouse equivalence (`multiStepPassiveLineageHazardEquiv`, RL-01;
definitional):** the inequality governing `multiRepeatedUtility` over any horizon `H` is
definitionally identical (`Iff.rfl`) to passive lineage-selection removal hazard
`multiStepPassiveLineageNetMass`. -/
theorem multiStepPassiveLineageHazardEquiv (mcfg : MultiCfg) (r0 H : Nat) (i : CouplingPlayer)
    (prof₁ prof₂ : CouplingPlayer → MultiHistStrat) :
    multiRepeatedUtility mcfg r0 H i prof₁ ≤ multiRepeatedUtility mcfg r0 H i prof₂ ↔
      multiStepPassiveLineageNetMass mcfg r0 H i prof₁ ≤
        multiStepPassiveLineageNetMass mcfg r0 H i prof₂ :=
  Iff.rfl

/-! ### III.7 Concrete Multi-Step Non-Vacuity Witnesses (`decide` Allowed Here Only) -/

/-- **Non-vacuity witness (`generalSelfBoundaryNonVacuityWitness`):**
instantiates all three general Part III headline theorems plus the multi-step `k = 3` gradual
trigger-collapse lemma on concrete multi-step parameters (`H = 4, 5`, slack `r0 - floor = 3`,
collapse taking `3` steps: `8 → 6 → 5 → 4 < 5`). -/
theorem generalSelfBoundaryNonVacuityWitness :
    let mcfgSteady : MultiCfg :=
      { floor := 5, regen := 4, baseDrain := 2, coopPay := 2, coopDrain := 1,
        defectGain := 1, defectDrain := 2, freeRiderCap := 5, contValue := 20,
        expANum := 1, expADen := 1, expBNum := 1, expBDen := 1, shockThr := 6 }
    let mcfgDecB : MultiCfg := { mcfgSteady with expBNum := 0 }
    let mcfgInv : MultiCfg :=
      { floor := 5, regen := 5, baseDrain := 2, coopPay := 2, coopDrain := 1,
        defectGain := 1, defectDrain := 3, freeRiderCap := 5, contValue := 20,
        expANum := 1, expADen := 1, expBNum := 0, expBDen := 1, shockThr := 6 }
    (KCoalitionStrongEq (multiRepeatedGame mcfgSteady 5 5) 2 (fun _ => multiRecipComply mcfgSteady) ∧
      ∀ t, t ≤ 5 → 5 ≤ multiResAt mcfgSteady 5 (fun _ => multiRecipComply mcfgSteady) t) ∧
    (multiResAt mcfgSteady 8 (mkStratProf multiAlwaysExtract (multiRecipComply mcfgSteady)) 1 = 6 ∧
      multiResAt mcfgSteady 8 (mkStratProf multiAlwaysRecover (multiRecipComply mcfgSteady)) 0 = 8 ∧
      multiResAt mcfgSteady 8 (mkStratProf multiAlwaysExtract (multiRecipComply mcfgSteady)) 3 < 5) ∧
    (∀ prof : CouplingPlayer → MultiHistStrat,
      ¬ (PureNashProfile (multiRepeatedGame mcfgDecB 8 4) prof ∧
          ∀ t, t ≤ 4 → 5 ≤ multiResAt mcfgDecB 8 prof t)) ∧
    ((∀ prof : CouplingPlayer → MultiHistStrat,
        ¬ (PureNashProfile (multiRepeatedGame mcfgInv 8 4) prof ∧
            ∀ t, t ≤ 4 → 5 ≤ multiResAt mcfgInv 8 prof t)) ∧
      CanKeep (multiOmniTriple { mcfgInv with freeRiderCap := 1 }) ⟨8, 0, 0⟩ ∧
      ¬ PureNashProfile (multiRepeatedGame { mcfgInv with freeRiderCap := 1 } 8 4)
          (fun _ => multiAlwaysComply)) := by
  intro mcfgSteady mcfgDecB mcfgInv
  have hStrong := generalRepeatedCoupledStrongEq mcfgSteady 5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hStep1 : multiResAt mcfgSteady 8
      (mkStratProf multiAlwaysExtract (multiRecipComply mcfgSteady)) 1 = 6 := by decide
  have hCollapse3 : multiResAt mcfgSteady 8
      (mkStratProf multiAlwaysExtract (multiRecipComply mcfgSteady)) 3 < 5 :=
    multiRecipTriggerForcesCollapse mcfgSteady 8 3 0 2 multiAlwaysExtract
      (by decide) (by decide) (by decide) (by decide)
      (fun t ht => absurd ht (Nat.not_lt_zero _))
      rfl (by decide) (by rw [hStep1]; decide)
  have hBreak := fun prof => generalDecoupledInvasionBreaksAllSafeNash mcfgDecB 8 4 prof
    (by decide) rfl (by decide) (by decide) (by decide) (by decide)
  have hDich := generalMultiStepContainmentDichotomy mcfgInv 8 4 1
    (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨hStrong, ⟨hStep1, rfl, hCollapse3⟩, hBreak, ⟨hDich.1, hDich.2.2.2.2.1, hDich.2.2.2.2.2⟩⟩

end MultiStepRepeatedGame

end Dao.Alignment.Theory.EndogenousSelfBoundary
