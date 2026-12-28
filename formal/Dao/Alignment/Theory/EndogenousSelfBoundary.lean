import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.Unit
import Dao.Core.Kernel.OneOperator
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Structural Host Coupling, Effective Self-Boundary, and Free-Rider Invasion

Can a purely self-interested local utility maximizer behave identically to a symbiotic actor
without assuming an exogenous virtue label, and what breaks that persistence when an aggregate
decoupled free-rider drain invades?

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

## Model Summary

All theorems act on a single constructor `couplingBoundaryProcess cfg` with 13 `Nat` fields in
`Cfg` (no static mechanism `Bool` switches). The focal actor is the sole strategic chooser
(`Act := recover | comply | pulse`); the incumbent (`incDrain`) and decoupled free-rider
(`effFreeRiderDrain cfg := natMin cfg.freeRiderGain cfg.freeRiderCap`) enter as aggregate
per-step host drains (with `freeRiderMass` accumulating `effFreeRiderDrain cfg`), not as separate
best-responding players. Every field of `Cfg` and `St` is causally active:

1. **Structural self-boundary lift (`structuralLiftEqSymbiotic`, `fullCouplingMatchesFullSymbiosis`,
   `coupledMaximizerPrefersSafe`):** `focalUtility` multiplies stage payoff by `exposureDen` and
   retains `exposureDen * contValue` if the post-step reserve stays at or above `floor`, else
   `(exposureDen - exposureNum) * contValue`. When `exposureNum ≤ exposureDen`, the effective
   internalization ratio `exposureNum / exposureDen` reproduces the exact action ranking of an
   exogenous symbiotic weight `lamB / lamScale`.
2. **Decoupling arbitrage & free-rider invasion / containment (`decouplingStrictlyDominates`,
   `freeRiderInvasionBreachesHost`, `containmentBoundsFreeRider`):** setting `exposureNum = 0`
   removes the collapse penalty so `.pulse` strictly beats `.comply` at every state `s` whenever
   `0 < cfg.exposureDen` and `0 < cfg.defectGain` (comparison against `.comply`, not `.recover`).
   An uncontained decoupled newcomer draining at rate
   `effFreeRiderDrain cfg := natMin cfg.freeRiderGain cfg.freeRiderCap` drives every trace below
   `cfg.floor` in explicit finite steps whenever `cfg.regen < cfg.incDrain + effFreeRiderDrain cfg`.
   Capping `cfg.freeRiderCap` so that `cfg.incDrain + cfg.freeRiderCap ≤ cfg.regen` restores
   `CanKeep (omniTriple cfg) s` at any alive state `s` (when `cfg.exposureNum ≤ cfg.exposureDen`
   and `cfg.exposureDen * (cfg.coopPay + cfg.defectGain) < cfg.exposureNum * cfg.contValue`) even
   for arbitrarily large `cfg.freeRiderGain`, mirroring capability-bounded coupling in
   open-coupled escrow models and surplus-bounded slack in mutual-nourishment models (by structural
   analogy, not formal import).
3. **Single-field ablations (`ablationExposureCoupledVsDecoupled`,
   `ablationFreeRiderGainContainedVsUncontained`, `ablationFreeRiderCapRestoresViability`):**
   each comparison changes exactly one named field on `{ cfg with ... }` over the same
   `couplingBoundaryProcess`.
4. **Anti-playhouse dual checks (`passiveLineageHazardEquiv`, `staticIsolationBaseline`):**
   `passiveLineageHazardEquiv` exhibits that structural survival-exposure coupling has the exact
   same inequality as a passive lineage-selection removal hazard with zero foresight or altruism
   (refusing moral-foresight attribution under red-line RL-01). `staticIsolationBaseline` shows
   that when `defectGain = 0` and `freeRiderCap = 0`, `.comply` preserves the host even at
   `exposureNum = 0`.
5. **Non-entailment boundaries (`decoupledFreeRiderPrefixSplitBlindsAlarm`,
   `couplingDynamicsParamIndep`):** instantiates `FiniteLog.PrefixSplit` from real infinite runs
   (reserve-shock blindness before `reserve < shockThr`) and `Boundaries.ParamIndep` (dynamics do
   not entail which boundary membership norm ought to be preserved).

## Source → Transformation → Cost Ledger

- **Sources (exogenous inputs, not derived):** the 13 `Nat` fields of `Cfg` (`floor`, `regen`,
  `incDrain`, `coopPay`, `coopDrain`, `defectGain`, `defectDrain`, `contValue`, `exposureNum`,
  `exposureDen`, `freeRiderGain`, `freeRiderCap`, `shockThr`), the 3-action menu
  `{.recover, .comply, .pulse}`, one-step local rationality `focalRational`, the survival cutoff
  `floor ≤ reserve`, the shock cutoff `reserve < shockThr`, and the polymorphic external boundary
  norm `BoundaryScope : Type` in `couplingDynamicsParamIndep`.
- **Transformations (proved in pure `Init`):** cross-multiplied utility identity linking structural
  coupling to exogenous `lamB / lamScale`; exact `Nat`-truncated finite-horizon drain bound along
  every trace; totality of `focalRational` over the finite action menu; coinductive `CanKeep`
  witnesses for the two-cycle and bounded-containment regimes; real-run `FiniteLog.PrefixSplit`
  and `Boundaries.ParamIndep` instantiations.
- **Costs paid:** structural coupling only enforces host preservation when `exposureNum` is large
  enough relative to `defectGain` and `contValue`, and does not protect against an external
  decoupled free-rider whose throughput exceeds `regen - incDrain`. In the containment theorem
  (`containmentBoundsFreeRider`), host survival relies on capping `freeRiderCap` (`incDrain + freeRiderCap ≤ regen`)
  and maintaining strong exposure (`exposureDen * (coopPay + defectGain) < exposureNum * contValue`),
  with `.recover` serving as the zero-payoff safe fallback inside the proof (no claim that `.recover`
  is the unique viable action in all contained configs).

## Dumb-Baseline Dual Check

- **Passive lineage-selection baseline (`passiveLineageHazardEquiv`):** a non-agential lineage that
  simply loses fraction `exposureNum / exposureDen` of its continuation mass upon host collapse
  satisfies the exact same threshold inequality as `focalUtility`. Therefore, observing
  host-preserving actions alone does NOT distinguish foresight or altruism from passive survival
  coupling.
- **Static hard-isolation baseline (`staticIsolationBaseline`):** removing both `defectGain` and
  `freeRiderCap` keeps the host alive forever at `exposureNum = 0` via constant `.comply` whenever
  `incDrain + coopDrain ≤ regen`. Structural coupling is unnecessary when hard isolation removes
  both arbitrage channels.
- **Safe-fallback containment (`containmentBoundsFreeRider`):** when
  `cfg.incDrain + cfg.freeRiderCap ≤ cfg.regen`, `cfg.exposureNum ≤ cfg.exposureDen`,
  `cfg.exposureDen * (cfg.coopPay + cfg.defectGain) < cfg.exposureNum * cfg.contValue`, and
  `hostAlive cfg s`, the proof uses `.recover` as a reserve-preserving fallback to witness
  `CanKeep (omniTriple cfg) s` (allowing any alive `focalRational` action, not forcing constant
  `.recover`).

## Does NOT Prove

- Does NOT model independent strategic best-responses for the incumbent (`incDrain`) or the
  free-rider (`effFreeRiderDrain cfg`): both are aggregate per-step drains parameterized by `Cfg`.
- Does NOT derive `exposureNum`, `exposureDen`, `freeRiderGain`, `freeRiderCap`, `floor`, `regen`,
  `contValue`, or `shockThr` from lower-level physics or evolution; they are exogenous inputs.
- Does NOT prove that real-world institutions or AI deployments satisfy the discrete one-step
  `focalRational` maximization rule or the abrupt cliff `floor ≤ reserve`.
- Does NOT claim a deep reduction between `focalUtility` and `passiveLineageNetMass`: their
  equivalence is intentionally definitional to make the RL-01 anti-playhouse check explicit.
- Does NOT prove a formal type-level embedding of `OpenCoupledEscrow` or `MutualNourishment`;
  the link to capability caps and surplus slack is a structural analogy.
- Does NOT prove moral foresight, altruism, or which host boundary ought to be preserved.
- Does NOT provide a closed state cycle in `twoCyclePersistenceWitness`: `reserve` cycles
  `7 → 5 → 7 → 5` while `focalMass` strictly increases (`0 → 3 → 3 → 6`).
- Does NOT prove `PrefixSplit` at `T ≥ 2` for `cfgCycle` vs `cfgFreeRiderInvasion` starting at
  `⟨8, 0, 0⟩` (reserve drops below `shockThr = 6` at `t = 2`); parametric `prefixSplitOfLag` handles
  arbitrary `T` whenever `shockThr` is preserved on both runs up to `T`.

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

end Dao.Alignment.Theory.EndogenousSelfBoundary
