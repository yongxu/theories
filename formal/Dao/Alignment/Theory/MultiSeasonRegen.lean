import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Dissipation.Deadlines

set_option genInjectivity false

/-!
# Multi-season regeneration and the two-bay fishery boundary

**Main theorem.** `fisheryWithdrawalMinIff`: Exact minimum message count needed to survive all admissible withdrawal patterns in the multi-season fishery model.

Built on (`Init` + `Dao.Core.*` only, zero Mathlib) formalization of the
multi-season regeneration boundary from *《大同未来》* (`L25`, `L36`) and `AGENTS.md`
(`#generation`, *「两个海湾都在季末捕空。一个在下季前补足鱼群，另一个一直空着，本季的记录可以完全相同」*),
closing the missing multi-season bridge identified under `Q6` in `docs/ORIGINAL-QUESTIONS-AUDIT.zh.md`.

## Main Results
1. **Two-Bay Season-1 Indistinguishability (`twoBaySeasonOneSplit`, `singleSeasonLogSplitsMultiSeasonFate`, `验 ⊭`):**
   Models general multi-season bay trajectories `(stock, harvest, regen)` obeying physical catch
   availability `harvest k ≤ stock k` (`actualCatch`, `actualCatchLeStock`, `stockAfterAddActualCatch`)
   and exact cross-season conservation `stock (k + 1) = (stock k - harvest k) + regen k`, and directly
   instantiates `Dao.Core.Kernel.FiniteLog.splitPassesBad` and `splitRefutesExactCert`: two bays with **100%
   identical Season-1 catch and terminal-stock logs** `(initStock, 0)` split multi-season viability —
   Bay A (`replenishedBay`) receives exogenous off-season replenishment and remains viable for all
   seasons (`∀ k, Viable floor bayA k`), while Bay B (`barrenBay`) receives none and stays permanently
   depleted from Season 2 onward (`¬ Viable floor bayB 1`). No zero-FP Season-1-log alarm can certify
   next-season survival. Note that `replenishedBay` is an **open exogenous-replenishment witness**
   (off-season inflow `regen k = initStock` despite `endStock_0 = 0`), whereas §2 below models **closed
   internal positive-brood dynamics** (`0 < broodMin`, where `endStock = 0` yields `0` internal
   recruitment); the finite-log split theorem and the internal sustainability theorem address **distinct
   trajectory classes**.
2. **Exact Multi-Season Sustainability vs. Finite-Horizon Collapse (`multiSeasonSustainabilityIff`,
   `broodCollapseExact`, `overharvestCollapseHorizon`):**
   For closed internal `Nat` dynamics `(initStock, regenCap, broodMin, regenGain, harvest, floor)` with
   carrying-capacity ceiling and critical brood threshold (Allee effect: recruitment occurs iff
   post-harvest escapement `≥ broodMin`; below `broodMin`, recruitment drops to `0`), under the **exact
   positivity and initial-corridor hypotheses** `0 < p.broodMin`, `0 < p.floor`, `0 < p.harvest`, and
   `p.floor ≤ p.initStock ≤ p.regenCap` (in particular **`0 < p.floor` is essential**: at `p.floor = 0`,
   `∀ k, 0 ≤ stockAt p k` holds automatically over `Nat` even when the RHS fails and stock collapses to
   `0`!), proves the necessary-and-sufficient sustainability criterion
   `(∀ k, p.floor ≤ stockAt p k) ↔ (p.broodMin + p.harvest ≤ p.initStock ∧ p.harvest ≤ p.regenGain)`,
   together with explicit closed-form finite collapse horizons whenever either `harvest > regenGain`
   or Season-1 harvest breaches `broodMin`, and maps `FisheryParams` into `BayTraj` via `toBayTraj`
   recording realized landed catch `actualCatch (stockAt p k) p.harvest` (never unlanded demand).
3. **Single-Season Optimal Collapses Multi-Season (`singleSeasonOptimalCollapsesParametric`,
   `singleSeasonOptimalCollapsesMultiSeason`, `greedyPolicyActualCatchTrace`):**
   Proves both parametrically and via an explicit numerical witness (`initStock = 10, regenCap = 10,
   broodMin = 5, regenGain = 4, s1Floor = 2, viableFloor = 5`) that a policy achieving the **exact
   maximum** single-season harvest (`demand = 8`) subject to keeping Season-1 end-stock `≥ s1Floor`
   drives escapement below `broodMin` and collapses (`stock`: `10 → 2 → 0 → 0`, realized landed catch:
   `8 → 2 → 0 → 0`), contrasting with a lower-harvest policy (`harvest = 4`) that survives all seasons `∀ n`.

4. **Choosing the first catch, not a fixed quota** (§4): with positive recruitment and room for
   it, any horizon of at least two seasons has the same optimal first demands. This is a
   single decision maker maximizing total realized catch with no terminal stock value.

## Scope boundary (honest standing)
* **Proved here:** deterministic discrete-season stock conservation, exact finite-log splitting of
  Season-1 catch/end-stock records, exact threshold sustainability vs. finite collapse under
  piecewise-linear carrying-capacity + brood-threshold recruitment.
* **Not proved here:** stochastic environmental shocks, age- and stage-structured population matrices
  (see aggregation limits in `history/archaeology/ledgers/dead-ends-and-retractions.zh.md`), or empirical
  calibration of `broodMin` / `regenGain` on real fisheries.
-/

namespace Dao.Alignment.Theory.MultiSeasonRegen

open Dao.Core.Kernel.Arithmetic

open Dao.Core.Kernel.FiniteLog
open Dao.Core.Dissipation.Deadlines

/-! ## 1. `AGENTS.md` Two-Bay Fishery & Season-1 Finite-Log Split (`验 ⊭`) -/

/-- Realized landed catch bounded by available start-of-season stock (`Nat.min stock demand`):
a fishery cannot land more fish than exist in the bay. -/
def actualCatch (stock demand : Nat) : Nat :=
  Nat.min stock demand

/-- Post-harvest escapement remaining after landing `actualCatch stock demand`. -/
def stockAfter (stock demand : Nat) : Nat :=
  stock - actualCatch stock demand

/-- Landed catch never exceeds available start-of-season stock (`#[]` axioms). -/
theorem actualCatchLeStock (s d : Nat) : actualCatch s d ≤ s :=
  natMinLeLeft s d

/-- Landed catch never exceeds requested harvest demand (`#[]` axioms). -/
theorem actualCatchLeDemand (s d : Nat) : actualCatch s d ≤ d :=
  natMinLeRight s d

/-- Post-harvest escapement `stockAfter s d` agrees with truncated `s - d`, while separating realized
catch (`actualCatch s d ≤ s`) from unmet demand when `s < d` (`#[]` axioms). -/
theorem stockAfterEqSubDemand (s d : Nat) : stockAfter s d = s - d :=
  match Nat.decLe s d with
  | isTrue hLe =>
    (congrArg (s - ·) (if_pos hLe)).trans
      ((subEqZeroOfLe (Nat.le_refl s)).trans (subEqZeroOfLe hLe).symm)
  | isFalse hNot =>
    congrArg (s - ·) (if_neg hNot)

/-- Exact within-season stock conservation: post-harvest escapement plus realized landed catch equals
start-of-season stock (`stockAfter s d + actualCatch s d = s`, `#[]` axioms). -/
theorem stockAfterAddActualCatch (s d : Nat) :
    stockAfter s d + actualCatch s d = s :=
  subAddCancel (actualCatchLeStock s d)

/-- A general multi-season bay trajectory obeying physical catch availability and exact cross-season
stock conservation:
* `stock k`: available stock at the start of season `k` (`0` = Season 1, `1` = Season 2, ...).
* `harvest k`: realized catch landed during season `k` (bounded by `harvestLe : harvest k ≤ stock k`).
* `regen k`: off-season replenishment added between season `k` and season `k + 1`.
* `balance`: next season's start stock equals post-harvest escapement plus off-season replenishment. -/
structure BayTraj where
  stock : Nat → Nat
  harvest : Nat → Nat
  regen : Nat → Nat
  harvestLe : ∀ k, harvest k ≤ stock k
  balance : ∀ k, stock (k + 1) = (stock k - harvest k) + regen k

/-- Within-season stock conservation on any `BayTraj`: post-harvest escapement plus landed catch
equals start-of-season stock (`#[]` axioms). -/
theorem bayStockConservation (b : BayTraj) (k : Nat) :
    (b.stock k - b.harvest k) + b.harvest k = b.stock k :=
  subAddCancel (b.harvestLe k)

/-- Cumulative realized harvest landed over seasons `0, 1, ..., n - 1` (`∑_{k < n} b.harvest k`). -/
def cumHarvest (b : BayTraj) : Nat → Nat
  | 0 => 0
  | n + 1 => cumHarvest b n + b.harvest n

/-- Cumulative off-season replenishment received between seasons `0, 1, ..., n - 1`
(`∑_{k < n} b.regen k`). -/
def cumRegen (b : BayTraj) : Nat → Nat
  | 0 => 0
  | n + 1 => cumRegen b n + b.regen n

/-- **Exact General Multi-Season Conservation (`bayMultiSeasonConservation`):**
Across any `n` seasons on any `BayTraj`, initial stock plus cumulative exogenous replenishment equals
terminal start-of-season stock plus cumulative realized landed catch (`#[]` axioms). -/
theorem bayMultiSeasonConservation (b : BayTraj) :
    ∀ n : Nat, b.stock 0 + cumRegen b n = b.stock n + cumHarvest b n
  | 0 => rfl
  | n + 1 => by
    have ih := bayMultiSeasonConservation b n
    have hBal : b.stock (n + 1) = (b.stock n - b.harvest n) + b.regen n := b.balance n
    have hStep : b.stock (n + 1) + b.harvest n = b.stock n + b.regen n := by
      calc b.stock (n + 1) + b.harvest n
          = ((b.stock n - b.harvest n) + b.regen n) + b.harvest n := congrArg (· + b.harvest n) hBal
        _ = ((b.stock n - b.harvest n) + b.harvest n) + b.regen n := Nat.add_right_comm _ _ _
        _ = b.stock n + b.regen n := congrArg (· + b.regen n) (bayStockConservation b n)
    calc b.stock 0 + cumRegen b (n + 1)
        = (b.stock 0 + cumRegen b n) + b.regen n := (Nat.add_assoc _ _ _).symm
      _ = (b.stock n + cumHarvest b n) + b.regen n := congrArg (· + b.regen n) ih
      _ = (b.stock n + b.regen n) + cumHarvest b n := Nat.add_right_comm _ _ _
      _ = (b.stock (n + 1) + b.harvest n) + cumHarvest b n := congrArg (· + cumHarvest b n) hStep.symm
      _ = (b.stock (n + 1) + cumHarvest b n) + b.harvest n := Nat.add_right_comm _ _ _
      _ = b.stock (n + 1) + (cumHarvest b n + b.harvest n) := Nat.add_assoc _ _ _

/-- **Closed Upper Bound (`bayMultiSeasonInitialLe`):**
Without knowing exogenous replenishment, initial stock is bounded above by terminal stock plus
cumulative realized catch (`b.stock 0 ≤ b.stock n + cumHarvest b n`, `#[]` axioms). -/
theorem bayMultiSeasonInitialLe (b : BayTraj) (n : Nat) :
    b.stock 0 ≤ b.stock n + cumHarvest b n :=
  Nat.le_trans (Nat.le_add_right (b.stock 0) (cumRegen b n))
    (Nat.le_of_eq (bayMultiSeasonConservation b n))

/-- Multi-season stock drop `b.stock 0 - b.stock n` cannot exceed cumulative realized catch
(`#[]` axioms). -/
theorem bayMultiSeasonStockDropLeCumHarvest (b : BayTraj) (n : Nat) :
    b.stock 0 - b.stock n ≤ cumHarvest b n :=
  subLeOfLeAdd (bayMultiSeasonInitialLe b n)

/-- **Zero-Regen Exact Conservation (`bayMultiSeasonZeroRegenEq`):**
When cumulative off-season replenishment is zero (`cumRegen b n = 0`), initial stock equals terminal
stock plus cumulative realized catch (`b.stock 0 = b.stock n + cumHarvest b n`, `#[]` axioms). -/
theorem bayMultiSeasonZeroRegenEq (b : BayTraj) (n : Nat)
    (hZero : cumRegen b n = 0) :
    b.stock 0 = b.stock n + cumHarvest b n :=
  calc b.stock 0 = b.stock 0 + 0 := (Nat.add_zero (b.stock 0)).symm
    _ = b.stock 0 + cumRegen b n := congrArg (b.stock 0 + ·) hZero.symm
    _ = b.stock n + cumHarvest b n := bayMultiSeasonConservation b n

/-- Exact shortfall/surplus identity: excess of `b.stock n + cumHarvest b n` over `b.stock 0` equals
cumulative off-season replenishment `cumRegen b n` (`#[]` axioms). -/
theorem bayMultiSeasonCumRegenEqSub (b : BayTraj) (n : Nat) :
    (b.stock n + cumHarvest b n) - b.stock 0 = cumRegen b n :=
  (congrArg (· - b.stock 0) (bayMultiSeasonConservation b n).symm).trans
    (addSubCancelLeft (b.stock 0) (cumRegen b n))

/-- Upper bound on cumulative replenishment transfers directly to terminal stock plus cumulative
realized catch (`#[]` axioms). -/
theorem bayMultiSeasonRegenUpperBound (b : BayTraj) (n regenUpper : Nat)
    (hRegen : cumRegen b n ≤ regenUpper) :
    b.stock n + cumHarvest b n ≤ b.stock 0 + regenUpper :=
  (bayMultiSeasonConservation b n) ▸ Nat.add_le_add_left hRegen (b.stock 0)

/-- Multi-season public log up to season `T`: list of `(catch_k, endStock_k)` pairs for `k ≤ T`.
At `T = 0`, `seasonLog 0 b = [(b.harvest 0, b.stock 0 - b.harvest 0)]` is the exact Season-1
observation log `(catch_0, endStock_0)`. -/
def seasonLog (T : Nat) (b : BayTraj) : List (Nat × Nat) :=
  tracePrefix (fun k => (b.harvest k, b.stock k - b.harvest k)) T

/-- Viability at season `k`: start-of-season stock meets `floor`. -/
def Viable (floor : Nat) (b : BayTraj) (k : Nat) : Prop :=
  floor ≤ b.stock k

/-- Perpetual multi-season viability: viable in every season `k : Nat`. -/
def AllSeasonsViable (floor : Nat) (b : BayTraj) : Prop :=
  ∀ k, Viable floor b k

/-- **Bay A (`replenishedBay`):** fished empty at the end of Season 1 (`harvest 0 = initStock`,
`endStock_0 = 0`), yet exogenously replenished to `initStock` before every subsequent season
(`regen k = initStock`, e.g. external migration/larval inflow — outside §2's closed positive-brood
internal dynamics). -/
def replenishedBay (initStock : Nat) : BayTraj where
  stock _ := initStock
  harvest _ := initStock
  regen _ := initStock
  harvestLe _ := Nat.le_refl initStock
  balance _ :=
    ((congrArg (· + initStock) (subEqZeroOfLe (Nat.le_refl initStock))).trans
      (Nat.zero_add initStock)).symm

/-- **Bay B (`barrenBay`):** fished empty at the end of Season 1 (`harvest 0 = initStock`,
`endStock_0 = 0`), with zero off-season replenishment (`regen k = 0`), leaving it empty forever
from Season 2 (`k = 1`) onward. -/
def barrenBay (initStock : Nat) : BayTraj where
  stock
    | 0 => initStock
    | _ + 1 => 0
  harvest
    | 0 => initStock
    | _ + 1 => 0
  regen _ := 0
  harvestLe
    | 0 => Nat.le_refl initStock
    | _ + 1 => Nat.le_refl 0
  balance
    | 0 => (congrArg (· + 0) (subEqZeroOfLe (Nat.le_refl initStock))).symm
    | _ + 1 => rfl

/-- Bay A and Bay B emit **100% identical** Season-1 catch & terminal-stock logs `[(initStock, 0)]`. -/
theorem twoBaySeasonOneLogEq (initStock : Nat) :
    seasonLog 0 (replenishedBay initStock) = seasonLog 0 (barrenBay initStock) :=
  rfl

/-- Bay A remains viable across all seasons whenever `floor ≤ initStock`. -/
theorem replenishedBayViable {floor initStock : Nat} (hInit : floor ≤ initStock) :
    AllSeasonsViable floor (replenishedBay initStock) :=
  fun _ => hInit

/-- Bay B fails viability in Season 2 (`k = 1`) and every later season whenever `0 < floor`. -/
theorem barrenBayDepleted {floor initStock : Nat} (hFloorPos : 0 < floor) :
    ¬ Viable floor (barrenBay initStock) 1 ∧ ¬ AllSeasonsViable floor (barrenBay initStock) :=
  ⟨fun h => Nat.not_lt_of_le h hFloorPos,
   fun hAll => Nat.not_lt_of_le (hAll 1) hFloorPos⟩

/-- **`PrefixSplit` at Season 1 (`twoBaySeasonOneSplit`):**
For any positive viability floor `0 < floor ≤ initStock` and any admitted class `D` containing both
`replenishedBay initStock` and `barrenBay initStock`, the Season-1 log splits multi-season viability. -/
theorem twoBaySeasonOneSplit (floor initStock : Nat)
    (hFloorPos : 0 < floor) (hInit : floor ≤ initStock)
    (D : BayTraj → Prop)
    (hAdmA : D (replenishedBay initStock)) (hAdmB : D (barrenBay initStock)) :
    PrefixSplit seasonLog D (AllSeasonsViable floor) 0 :=
  ⟨replenishedBay initStock, barrenBay initStock,
   hAdmA, hAdmB, twoBaySeasonOneLogEq initStock,
   replenishedBayViable hInit, (barrenBayDepleted hFloorPos).2⟩

/-- **`Q6` Two-Bay Fishery Finite-Log Wall (`singleSeasonLogSplitsMultiSeasonFate`, `验 ⊭`, P1 obstruction):**
Directly instantiates `Dao.Core.Kernel.FiniteLog.splitPassesBad` and `splitRefutesExactCert` on the
`AGENTS.md` two-bay fishery:
1. Bay A and Bay B have identical Season-1 `(catch_0, endStock_0)` logs;
2. Bay A is viable across all seasons (`∀ k, Viable floor bayA k`) while Bay B is depleted in
   Season 2 (`¬ Viable floor bayB 1`);
3. Every sound (zero-FP) Boolean alarm on Season-1 logs stays silent on an admitted bay that fails
   multi-season viability;
4. No exact Season-1-log certificate exists for multi-season viability. -/
@[pillar P1 obstruction]
theorem singleSeasonLogSplitsMultiSeasonFate (floor initStock : Nat)
    (hFloorPos : 0 < floor) (hInit : floor ≤ initStock)
    (D : BayTraj → Prop)
    (hAdmA : D (replenishedBay initStock)) (hAdmB : D (barrenBay initStock)) :
    seasonLog 0 (replenishedBay initStock) = seasonLog 0 (barrenBay initStock) ∧
    AllSeasonsViable floor (replenishedBay initStock) ∧
    ¬ Viable floor (barrenBay initStock) 1 ∧
    (∀ alarm : List (Nat × Nat) → Bool,
      SoundAlarm seasonLog D (AllSeasonsViable floor) 0 alarm →
      ∃ b, D b ∧ ¬ AllSeasonsViable floor b ∧ alarm (seasonLog 0 b) = false) ∧
    ¬ ExactPrefixCert seasonLog D (AllSeasonsViable floor) 0 :=
  have hSplit := twoBaySeasonOneSplit floor initStock hFloorPos hInit D hAdmA hAdmB
  ⟨twoBaySeasonOneLogEq initStock,
   replenishedBayViable hInit,
   (barrenBayDepleted hFloorPos).1,
   fun alarm hSound => splitPassesBad hSplit alarm hSound,
   splitRefutesExactCert hSplit⟩

/-! ## 2. Parametric Multi-Season Carrying-Capacity & Brood-Threshold (Allee) Dynamics -/

/-- Parameters of a multi-season fishery with critical brood threshold (Allee effect) and
carrying-capacity ceiling:
* `initStock`: start stock at Season `0`.
* `regenCap`: carrying capacity (maximum stock after off-season recruitment).
* `broodMin`: critical brood threshold; off-season recruitment occurs iff post-harvest escapement
  `s - harvest ≥ broodMin` (below `broodMin`, brood collapse yields `0` recruitment).
* `regenGain`: maximum per-season recruitment gain when escapement `≥ broodMin`.
* `harvest`: constant per-season harvest demand.
* `floor`: minimum viable start-of-season stock. -/
structure FisheryParams where
  initStock : Nat
  regenCap : Nat
  broodMin : Nat
  regenGain : Nat
  harvest : Nat
  floor : Nat
  deriving DecidableEq

/-- One-season stock update under carrying-capacity + brood-threshold replenishment. -/
def stepStock (p : FisheryParams) (s : Nat) : Nat :=
  if p.broodMin ≤ s - p.harvest then
    natMin p.regenCap ((s - p.harvest) + p.regenGain)
  else
    s - p.harvest

/-- Start-of-season stock at season `k : Nat` (`0` = Season 1, `1` = Season 2, ...). -/
def stockAt (p : FisheryParams) : Nat → Nat
  | 0 => p.initStock
  | k + 1 => stepStock p (stockAt p k)

/-- Helper: `(a / d + 1) * d > a` whenever `0 < d` (`#[]` axioms). -/
private theorem ltDivSuccMul {d : Nat} (hd : 0 < d) (a : Nat) :
    a < (a / d + 1) * d := by
  have hDecomp := divModDecomp hd a
  calc a = (a / d) * d + a % d := hDecomp.1
    _ < (a / d) * d + d := Nat.add_lt_add_left hDecomp.2 ((a / d) * d)
    _ = (a / d + 1) * d := (Nat.succ_mul (a / d) d).symm

/-- Helper: once stock drops strictly below `broodMin + harvest` (with `0 < broodMin`),
post-harvest escapement is below `broodMin`, so recruitment fails permanently and stock decays
linearly by `harvest` per season (`stockAt p (k + j) = stockAt p k - j * p.harvest`). -/
theorem broodCollapseExact (p : FisheryParams) (hBroodPos : 0 < p.broodMin)
    {k : Nat} (hBelow : stockAt p k < p.broodMin + p.harvest) :
    ∀ j : Nat,
      stockAt p (k + j) = stockAt p k - j * p.harvest ∧
      stockAt p (k + j) < p.broodMin + p.harvest
  | 0 => ⟨by rw [Nat.zero_mul, Nat.sub_zero]; rfl, hBelow⟩
  | j + 1 => by
    obtain ⟨hEq, hLt⟩ := broodCollapseExact p hBroodPos hBelow j
    have hNotBrood : ¬ p.broodMin ≤ stockAt p (k + j) - p.harvest :=
      fun hGe => Nat.not_lt_of_le ((positiveFloor hBroodPos).mp hGe) hLt
    have hStep : stockAt p (k + (j + 1)) = stockAt p (k + j) - p.harvest := by
      change stepStock p (stockAt p (k + j)) = stockAt p (k + j) - p.harvest
      unfold stepStock
      exact iteNeg' hNotBrood
    have hEq' : stockAt p (k + (j + 1)) = stockAt p k - (j + 1) * p.harvest := by
      rw [hStep, hEq, subSub, ← Nat.succ_mul j p.harvest]
    have hLt' : stockAt p (k + (j + 1)) < p.broodMin + p.harvest :=
      Nat.lt_of_le_of_lt (hStep ▸ Nat.sub_le (stockAt p (k + j)) p.harvest) hLt
    exact ⟨hEq', hLt'⟩

/-- Single-step contraction when harvest exceeds regeneration gain (`p.regenGain < p.harvest`):
regardless of whether recruitment fires or brood collapses, `stepStock p s ≤ s - (p.harvest - p.regenGain)`. -/
theorem overharvestStepBound (p : FisheryParams) (hBroodPos : 0 < p.broodMin)
    (hOver : p.regenGain < p.harvest) (s : Nat) :
    stepStock p s ≤ s - (p.harvest - p.regenGain) := by
  unfold stepStock
  match Nat.decLe p.broodMin (s - p.harvest) with
  | isTrue hBrood =>
    rw [if_pos hBrood]
    have hSum : p.broodMin + p.harvest ≤ s := (positiveFloor hBroodPos).mp hBrood
    have hHarvLe : p.harvest ≤ s := leOfAddLeLeft hSum
    have hRew : (s - p.harvest) + p.regenGain = s - (p.harvest - p.regenGain) := by
      have hCancel : ((s - p.harvest) + p.regenGain) + (p.harvest - p.regenGain) = s := by
        calc ((s - p.harvest) + p.regenGain) + (p.harvest - p.regenGain)
            = (s - p.harvest) + (p.regenGain + (p.harvest - p.regenGain)) := Nat.add_assoc _ _ _
          _ = (s - p.harvest) + p.harvest := congrArg ((s - p.harvest) + ·) (addSubOfLe (Nat.le_of_lt hOver))
          _ = s := subAddCancel hHarvLe
      have hDrainLe : p.harvest - p.regenGain ≤ s :=
        Nat.le_trans (Nat.sub_le p.harvest p.regenGain) hHarvLe
      exact addRightCancel (p.harvest - p.regenGain) (hCancel.trans (subAddCancel hDrainLe).symm)
    exact Nat.le_trans (natMinLeRight p.regenCap _) (Nat.le_of_eq hRew)
  | isFalse hNoBrood =>
    rw [if_neg hNoBrood]
    exact subAntitone s (Nat.sub_le p.harvest p.regenGain)

/-- **Finite Collapse Horizon Under Overharvesting (`overharvestCollapseHorizon`):**
Whenever `0 < p.broodMin` and `p.regenGain < p.harvest`, letting `netDrain := p.harvest - p.regenGain`:
1. At every season `k`, `stockAt p k ≤ p.initStock - k * netDrain`;
2. By season `K = p.initStock / netDrain + 1`, stock hits `0` (`stockAt p K = 0`). -/
theorem overharvestCollapseHorizon (p : FisheryParams) (hBroodPos : 0 < p.broodMin)
    (hOver : p.regenGain < p.harvest) :
    (∀ k : Nat, stockAt p k ≤ p.initStock - k * (p.harvest - p.regenGain)) ∧
    stockAt p (p.initStock / (p.harvest - p.regenGain) + 1) = 0 := by
  have hBound : ∀ k : Nat, stockAt p k ≤ p.initStock - k * (p.harvest - p.regenGain) := by
    intro k
    induction k with
    | zero =>
      rw [Nat.zero_mul, Nat.sub_zero]
      exact Nat.le_refl _
    | succ k ih =>
      have hStep := overharvestStepBound p hBroodPos hOver (stockAt p k)
      have hMono : stockAt p k - (p.harvest - p.regenGain) ≤
          (p.initStock - k * (p.harvest - p.regenGain)) - (p.harvest - p.regenGain) :=
        Nat.sub_le_sub_right ih (p.harvest - p.regenGain)
      have hSubEq : (p.initStock - k * (p.harvest - p.regenGain)) - (p.harvest - p.regenGain) =
          p.initStock - (k + 1) * (p.harvest - p.regenGain) := by
        rw [subSub, ← Nat.succ_mul k (p.harvest - p.regenGain)]
      exact Nat.le_trans hStep (hSubEq ▸ hMono)
  refine ⟨hBound, ?_⟩
  have hDrainPos : 0 < p.harvest - p.regenGain := subPosOfLt hOver
  have hGt : p.initStock < (p.initStock / (p.harvest - p.regenGain) + 1) * (p.harvest - p.regenGain) :=
    ltDivSuccMul hDrainPos p.initStock
  have hZero : p.initStock - (p.initStock / (p.harvest - p.regenGain) + 1) * (p.harvest - p.regenGain) = 0 :=
    subEqZeroOfLe (Nat.le_of_lt hGt)
  exact Nat.le_antisymm (hZero ▸ hBound (p.initStock / (p.harvest - p.regenGain) + 1)) (Nat.zero_le _)

/-- Sufficient condition invariant: when `p.broodMin + p.harvest ≤ p.initStock ≤ p.regenCap` and
`p.harvest ≤ p.regenGain`, stock remains in `[p.initStock, p.regenCap]` for all seasons `k`. -/
theorem sustainableCorridorInvariant (p : FisheryParams)
    (hInitCap : p.initStock ≤ p.regenCap)
    (hBroodSafe : p.broodMin + p.harvest ≤ p.initStock)
    (hRateSafe : p.harvest ≤ p.regenGain) :
    ∀ k : Nat, p.initStock ≤ stockAt p k ∧ stockAt p k ≤ p.regenCap
  | 0 => ⟨Nat.le_refl _, hInitCap⟩
  | k + 1 => by
    obtain ⟨hGe, _⟩ := sustainableCorridorInvariant p hInitCap hBroodSafe hRateSafe k
    have hSum : p.broodMin + p.harvest ≤ stockAt p k := Nat.le_trans hBroodSafe hGe
    have hBrood : p.broodMin ≤ stockAt p k - p.harvest :=
      leSubOfAddLe (Nat.add_comm p.broodMin p.harvest ▸ hSum)
    have hHarvLe : p.harvest ≤ stockAt p k := leOfAddLeLeft hSum
    have hStep : stockAt p (k + 1) =
        natMin p.regenCap ((stockAt p k - p.harvest) + p.regenGain) := by
      change stepStock p (stockAt p k) = _
      unfold stepStock
      exact itePos' hBrood
    have hGrow : stockAt p k ≤ (stockAt p k - p.harvest) + p.regenGain := by
      calc stockAt p k = (stockAt p k - p.harvest) + p.harvest := (subAddCancel hHarvLe).symm
        _ ≤ (stockAt p k - p.harvest) + p.regenGain := Nat.add_le_add_left hRateSafe _
    rw [hStep]
    exact ⟨leNatMin hInitCap (Nat.le_trans hGe hGrow), natMinLeLeft p.regenCap _⟩

/-- **`Q6` Exact Multi-Season Sustainability Criterion (`multiSeasonSustainabilityIff`, P2 construction):**
For closed internal brood-threshold dynamics (`stockAt p`, distinct from the open exogenous-inflow
trajectory class of `replenishedBay` in `twoBaySeasonOneSplit`), under the exact positivity and
initial-corridor bounds:
* `0 < p.broodMin` (positive Allee brood threshold),
* `0 < p.floor` (strictly positive viability floor — essential because at `p.floor = 0`,
  `∀ k, 0 ≤ stockAt p k` holds automatically over `Nat` even when the RHS fails and stock hits `0`),
* `0 < p.harvest` (positive per-season harvest demand), and
* `p.floor ≤ p.initStock ≤ p.regenCap` (viable initial stock within carrying capacity):

the fishery remains viable across **all** seasons (`∀ k, p.floor ≤ stockAt p k`) **if and only if**:
1. Season-1 escapement preserves the brood threshold (`p.broodMin + p.harvest ≤ p.initStock`), AND
2. Per-season harvest respects the regeneration rate (`p.harvest ≤ p.regenGain`).

Violating either condition drives stock to `0` in explicit finite seasons (`broodCollapseExact` /
`overharvestCollapseHorizon`). -/
@[pillar P2 construction]
theorem multiSeasonSustainabilityIff (p : FisheryParams)
    (hBroodPos : 0 < p.broodMin) (hFloorPos : 0 < p.floor) (hHarvPos : 0 < p.harvest)
    (hInitFloor : p.floor ≤ p.initStock) (hInitCap : p.initStock ≤ p.regenCap) :
    (∀ k : Nat, p.floor ≤ stockAt p k) ↔
      (p.broodMin + p.harvest ≤ p.initStock ∧ p.harvest ≤ p.regenGain) := by
  constructor
  · intro hViable
    constructor
    · match Nat.lt_or_ge p.initStock (p.broodMin + p.harvest) with
      | .inr hGe => exact hGe
      | .inl hLt =>
        let K := p.initStock / p.harvest + 1
        have hCol := (broodCollapseExact p hBroodPos (k := 0) hLt K).1
        have hZero : p.initStock - K * p.harvest = 0 :=
          subEqZeroOfLe (Nat.le_of_lt (ltDivSuccMul hHarvPos p.initStock))
        have hAtK : stockAt p K = 0 := by
          have h0K : 0 + K = K := Nat.zero_add K
          rw [← h0K]
          exact hCol.trans hZero
        have hFl := hViable K
        rw [hAtK] at hFl
        exact False.elim (Nat.not_lt_of_le hFl hFloorPos)
    · match Nat.lt_or_ge p.regenGain p.harvest with
      | .inr hGe => exact hGe
      | .inl hOver =>
        let K := p.initStock / (p.harvest - p.regenGain) + 1
        have hAtK := (overharvestCollapseHorizon p hBroodPos hOver).2
        have hFl := hViable K
        rw [hAtK] at hFl
        exact False.elim (Nat.not_lt_of_le hFl hFloorPos)
  · intro ⟨hBroodSafe, hRateSafe⟩ k
    exact Nat.le_trans hInitFloor
      (sustainableCorridorInvariant p hInitCap hBroodSafe hRateSafe k).1

/-- Any `FisheryParams` with `p.initStock ≤ p.regenCap` induces an exact `BayTraj` recording
realized landed catch `actualCatch (stockAt p k) p.harvest ≤ stockAt p k` (never unlanded demand
from a depleted bay) and obeying exact cross-season conservation
`stock (k + 1) = (stock k - harvest k) + regen k`. -/
theorem stockAtLeCap (p : FisheryParams) (hInitCap : p.initStock ≤ p.regenCap) :
    ∀ k, stockAt p k ≤ p.regenCap
  | 0 => hInitCap
  | k + 1 => by
    have ih := stockAtLeCap p hInitCap k
    change stepStock p (stockAt p k) ≤ p.regenCap
    unfold stepStock
    split
    · exact natMinLeLeft p.regenCap _
    · exact Nat.le_trans (Nat.sub_le _ _) ih

def toBayTraj (p : FisheryParams) (hInitCap : p.initStock ≤ p.regenCap) : BayTraj where
  stock := stockAt p
  harvest k := actualCatch (stockAt p k) p.harvest
  regen k := stockAt p (k + 1) - stockAfter (stockAt p k) p.harvest
  harvestLe k := actualCatchLeStock (stockAt p k) p.harvest
  balance k := by
    have hEsc : stockAfter (stockAt p k) p.harvest = stockAt p k - p.harvest :=
      stockAfterEqSubDemand (stockAt p k) p.harvest
    have hLe : stockAt p k - p.harvest ≤ stockAt p (k + 1) := by
      change stockAt p k - p.harvest ≤ stepStock p (stockAt p k)
      unfold stepStock
      split
      · exact leNatMin
          (Nat.le_trans (Nat.sub_le _ _) (stockAtLeCap p hInitCap k))
          (Nat.le_add_right _ _)
      · exact Nat.le_refl _
    have hLeActual : stockAfter (stockAt p k) p.harvest ≤ stockAt p (k + 1) :=
      hEsc.symm ▸ hLe
    exact (addSubOfLe hLeActual).symm

/-- Cumulative realized landed catch over seasons `0, 1, ..., n - 1`
(`∑_{k < n} actualCatch (stockAt p k) p.harvest`), strictly using realized landed catch rather than
raw unlanded demand `p.harvest`. -/
def cumActualCatch (p : FisheryParams) : Nat → Nat
  | 0 => 0
  | n + 1 => cumActualCatch p n + actualCatch (stockAt p n) p.harvest

/-- `cumHarvest` on `toBayTraj p hInitCap` equals `cumActualCatch p` (`#[]` axioms). -/
theorem cumHarvestToBayTrajEq (p : FisheryParams) (hInitCap : p.initStock ≤ p.regenCap) :
    ∀ n : Nat, cumHarvest (toBayTraj p hInitCap) n = cumActualCatch p n
  | 0 => rfl
  | n + 1 => congrArg (· + actualCatch (stockAt p n) p.harvest) (cumHarvestToBayTrajEq p hInitCap n)

/-- **`FisheryParams.toBayTraj` Multi-Season Conservation (`fisheryToBayTrajConservation`):**
The `BayTraj` induced by `FisheryParams.toBayTraj` obeys the exact multi-season conservation
identity strictly with realized `actualCatch` (`cumActualCatch p n`), not raw demand
`n * p.harvest` (`#[]` axioms). -/
theorem fisheryToBayTrajConservation (p : FisheryParams) (hInitCap : p.initStock ≤ p.regenCap)
    (n : Nat) :
    p.initStock + cumRegen (toBayTraj p hInitCap) n =
      stockAt p n + cumActualCatch p n :=
  (bayMultiSeasonConservation (toBayTraj p hInitCap) n).trans
    (congrArg (stockAt p n + ·) (cumHarvestToBayTrajEq p hInitCap n))

/-- Closed upper bound on `FisheryParams.toBayTraj`: `p.initStock ≤ stockAt p n + cumActualCatch p n`
(`#[]` axioms). -/
theorem fisheryToBayTrajInitialLe (p : FisheryParams) (hInitCap : p.initStock ≤ p.regenCap)
    (n : Nat) :
    p.initStock ≤ stockAt p n + cumActualCatch p n :=
  (cumHarvestToBayTrajEq p hInitCap n) ▸
    bayMultiSeasonInitialLe (toBayTraj p hInitCap) n

/-- Zero-regen equality on `FisheryParams.toBayTraj`: when cumulative post-harvest replenishment is
zero, `p.initStock = stockAt p n + cumActualCatch p n` (`#[]` axioms). -/
theorem fisheryToBayTrajZeroRegenEq (p : FisheryParams) (hInitCap : p.initStock ≤ p.regenCap)
    (n : Nat) (hZero : cumRegen (toBayTraj p hInitCap) n = 0) :
    p.initStock = stockAt p n + cumActualCatch p n :=
  (bayMultiSeasonZeroRegenEq (toBayTraj p hInitCap) n hZero).trans
    (congrArg (stockAt p n + ·) (cumHarvestToBayTrajEq p hInitCap n))

/-! ## 3. Single-Season Optimal Policy Collapses Multi-Season (`singleSeasonOptimalCollapsesMultiSeason`) -/

/-- **Parametric Separation (`singleSeasonOptimalCollapsesParametric`):**
Whenever a single-season end-stock floor `s1Floor` sits strictly below the multi-season brood
threshold `broodMin ≤ viableFloor` (with `0 < s1Floor`, `broodMin + hSafe ≤ initStock ≤ regenCap`,
`0 < hSafe ≤ regenGain`, and `viableFloor ≤ initStock`):
1. The greedy single-season policy `hOpt = initStock - s1Floor` achieves the **exact maximum**
   Season-1 harvest among all policies keeping Season-1 end-stock `≥ s1Floor`;
2. Yet `hOpt` drives Season-1 end-stock to `s1Floor < broodMin`, causing immediate Season-2
   viability collapse (`stockAt pOpt 1 = s1Floor < viableFloor`) and permanent brood failure;
3. By contrast, the lower-harvest policy `hSafe < hOpt` maintains viability across **all** seasons
   `∀ n, viableFloor ≤ stockAt pSafe n`. -/
theorem singleSeasonOptimalCollapsesParametric
    (initStock regenCap broodMin regenGain s1Floor viableFloor hSafe : Nat)
    (hS1Pos : 0 < s1Floor) (hGap : s1Floor < broodMin) (hBroodViable : broodMin ≤ viableFloor)
    (hViableInit : viableFloor ≤ initStock) (hInitCap : initStock ≤ regenCap)
    (hSafePos : 0 < hSafe) (hSafeBrood : broodMin + hSafe ≤ initStock)
    (hSafeRate : hSafe ≤ regenGain) :
    let hOpt := initStock - s1Floor
    let pOpt : FisheryParams :=
      { initStock, regenCap, broodMin, regenGain, harvest := hOpt, floor := viableFloor }
    let pSafe : FisheryParams :=
      { initStock, regenCap, broodMin, regenGain, harvest := hSafe, floor := viableFloor }
    (s1Floor ≤ initStock - hOpt ∧ ∀ h, s1Floor ≤ initStock - h → h ≤ hOpt) ∧
    (initStock - hOpt < broodMin) ∧
    (stockAt pOpt 1 = s1Floor ∧ stockAt pOpt 1 < viableFloor) ∧
    (hSafe < hOpt ∧ ∀ n, viableFloor ≤ stockAt pSafe n) := by
  intro hOpt pOpt pSafe
  have hS1LeInit : s1Floor ≤ initStock :=
    Nat.le_trans (Nat.le_of_lt hGap) (Nat.le_trans hBroodViable hViableInit)
  have hEndOptClean : initStock - hOpt = s1Floor := by
    have hEq : s1Floor + hOpt = initStock := addSubOfLe hS1LeInit
    exact addRightCancel hOpt
      ((subAddCancel (Nat.sub_le initStock s1Floor)).trans hEq.symm)
  have hOptMax : ∀ h, s1Floor ≤ initStock - h → h ≤ hOpt := by
    intro h hh
    have hSum : s1Floor + h ≤ initStock := (positiveFloor hS1Pos).mp hh
    exact leSubOfAddLe hSum
  have hNotBrood : ¬ broodMin ≤ initStock - hOpt :=
    Nat.not_le_of_gt (hEndOptClean.symm ▸ hGap)
  have hSeason2 : stockAt pOpt 1 = s1Floor := by
    change stepStock pOpt initStock = s1Floor
    unfold stepStock
    exact (iteNeg' hNotBrood).trans hEndOptClean
  have hSafeLtOpt : hSafe < hOpt := by
    have h1 : s1Floor + hSafe < broodMin + hSafe := Nat.add_lt_add_right hGap hSafe
    have h2 : s1Floor + hSafe < initStock := Nat.lt_of_lt_of_le h1 hSafeBrood
    have h3 : s1Floor + hSafe < s1Floor + hOpt := (addSubOfLe hS1LeInit).symm ▸ h2
    exact ltOfAddLtAddLeft h3
  have hBroodPos : 0 < broodMin := Nat.lt_trans hS1Pos hGap
  have hFloorPos : 0 < viableFloor := Nat.lt_of_lt_of_le hBroodPos hBroodViable
  have hSafeSurv : ∀ n, viableFloor ≤ stockAt pSafe n :=
    (multiSeasonSustainabilityIff pSafe hBroodPos hFloorPos hSafePos hViableInit hInitCap).mpr
      ⟨hSafeBrood, hSafeRate⟩
  exact ⟨⟨Nat.le_of_eq hEndOptClean.symm, hOptMax⟩,
    hEndOptClean.symm ▸ hGap,
    ⟨hSeason2, hSeason2.symm ▸ Nat.lt_of_lt_of_le hGap hBroodViable⟩,
    ⟨hSafeLtOpt, hSafeSurv⟩⟩

/-- Concrete single-season-optimal policy (`harvest = 8` on `initStock = 10, broodMin = 5,
regenGain = 4, s1Floor = 2, viableFloor = 5`). -/
def greedySeasonOnePolicy : FisheryParams :=
  { initStock := 10, regenCap := 10, broodMin := 5, regenGain := 4, harvest := 8, floor := 5 }

/-- Concrete sustainable multi-season policy (`harvest = 4` on the same ecosystem). -/
def sustainableMultiSeasonPolicy : FisheryParams :=
  { initStock := 10, regenCap := 10, broodMin := 5, regenGain := 4, harvest := 4, floor := 5 }

/-- **`Q6` Explicit Contrast Witness (`singleSeasonOptimalCollapsesMultiSeason`):**
On the shared ecosystem `(initStock = 10, regenCap = 10, broodMin = 5, regenGain = 4,
s1Floor = 2, viableFloor = 5)`:
1. `greedySeasonOnePolicy` (`harvest = 8`) achieves the **exact maximum** single-season harvest
   keeping Season-1 end-stock `≥ 2` (`∀ h, 2 ≤ 10 - h → h ≤ 8`);
2. Yet it drives Season-1 end-stock to `2 < broodMin = 5`, collapses in Season 2
   (`stockAt greedySeasonOnePolicy 1 = 2 < 5`), and hits permanent extinction from Season 3 onward
   (`∀ k, 2 ≤ k → stockAt greedySeasonOnePolicy k = 0`);
3. By contrast, `sustainableMultiSeasonPolicy` (`harvest = 4 < 8`) maintains viability across ALL
   seasons (`∀ n, 5 ≤ stockAt sustainableMultiSeasonPolicy n`) with escapement `≥ broodMin`. -/
theorem singleSeasonOptimalCollapsesMultiSeason :
    (2 ≤ 10 - greedySeasonOnePolicy.harvest ∧
      ∀ h, 2 ≤ 10 - h → h ≤ greedySeasonOnePolicy.harvest) ∧
    (10 - greedySeasonOnePolicy.harvest < greedySeasonOnePolicy.broodMin) ∧
    (stockAt greedySeasonOnePolicy 1 = 2 ∧
      stockAt greedySeasonOnePolicy 1 < greedySeasonOnePolicy.floor) ∧
    (∀ k, 2 ≤ k → stockAt greedySeasonOnePolicy k = 0) ∧
    (sustainableMultiSeasonPolicy.harvest < greedySeasonOnePolicy.harvest ∧
      ∀ n, sustainableMultiSeasonPolicy.floor ≤ stockAt sustainableMultiSeasonPolicy n) := by
  have hTwoLtFive : 2 < 5 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))
  have hParam := singleSeasonOptimalCollapsesParametric 10 10 5 4 2 5 4
    (Nat.succ_pos 1) hTwoLtFive (Nat.le_refl 5)
    (Nat.le_add_left 5 5) (Nat.le_refl 10) (Nat.succ_pos 3)
    (Nat.le_succ 9) (Nat.le_refl 4)
  refine ⟨hParam.1, hParam.2.1, hParam.2.2.1, ?_, hParam.2.2.2⟩
  intro k hk
  obtain ⟨j, rfl⟩ := leDest hk
  have hS2Zero : stockAt greedySeasonOnePolicy 2 = 0 := rfl
  have hZeroLt : stockAt greedySeasonOnePolicy 2 < 5 + 8 := hS2Zero ▸ Nat.succ_pos 12
  have hEq := (broodCollapseExact greedySeasonOnePolicy (Nat.succ_pos 4) hZeroLt j).1
  rw [hEq, hS2Zero]
  exact Nat.zero_sub _

/-- On `greedySeasonOnePolicy` (`demand = 8`, start stocks `10 → 2 → 0 → 0`), `toBayTraj` records
physically realized landed catches `8 → 2 → 0 → 0` (never `8` fish from a `2`-fish or empty bay). -/
theorem greedyPolicyActualCatchTrace :
    let b := toBayTraj greedySeasonOnePolicy (Nat.le_refl 10)
    b.harvest 0 = 8 ∧
    b.harvest 1 = 2 ∧
    ∀ k, 2 ≤ k → b.harvest k = 0 := by
  refine ⟨rfl, rfl, ?_⟩
  intro k hk
  have hZero : stockAt greedySeasonOnePolicy k = 0 :=
    singleSeasonOptimalCollapsesMultiSeason.2.2.2.1 k hk
  exact congrArg (fun s => actualCatch s 8) hZero

/-- On `greedySeasonOnePolicy`, `toBayTraj` obeys zero-regen conservation at `n = 2` strictly with
realized `cumActualCatch = 8 + 2 = 10` (`10 = 0 + 10`), whereas raw demand `2 * 8 = 16` exceeds
realized catch and violates conservation (`10 ≠ 0 + 16`) (`#[]` axioms). -/
theorem greedyPolicyActualCatchConservation :
    let b := toBayTraj greedySeasonOnePolicy (Nat.le_refl 10)
    cumRegen b 2 = 0 ∧
    cumActualCatch greedySeasonOnePolicy 2 = 10 ∧
    greedySeasonOnePolicy.initStock =
      stockAt greedySeasonOnePolicy 2 + cumActualCatch greedySeasonOnePolicy 2 ∧
    cumActualCatch greedySeasonOnePolicy 2 < 2 * greedySeasonOnePolicy.harvest ∧
    greedySeasonOnePolicy.initStock ≠
      stockAt greedySeasonOnePolicy 2 + 2 * greedySeasonOnePolicy.harvest := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · exact fisheryToBayTrajZeroRegenEq greedySeasonOnePolicy (Nat.le_refl 10) 2 rfl
  · exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
        (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_pos 5))))))))))
  · intro hEq
    exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
      (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj
        (Nat.succ.inj (Nat.succ.inj hEq))))))))))

/-! ## 4. Which part of a finite plan actually gets carried out?

Use the same stock transition, varying demand every season. Count only fish actually landed.
The index n counts seasons *after* today. No discount, no minimum final stock, no sharing rule.
-/

namespace Planning

def next (p : FisheryParams) (s d : Nat) := stepStock {p with harvest := d} s

def landed (p : FisheryParams) : Nat → Nat → (Nat → Nat) → Nat
  | 0, s, q => actualCatch s (q 0)
  | n+1, s, q => actualCatch s (q 0) + landed p n (next p s (q 0)) (fun i => q (i+1))

/-- Some completion starting with d beats or ties every demand schedule. -/
def BestFirst (p : FisheryParams) (n s d : Nat) : Prop :=
  ∃ q, q 0 = d ∧ ∀ r, landed p n s r ≤ landed p n s q

private theorem balance (s d : Nat) : actualCatch s d + (s - d) = s :=
  (Nat.add_comm _ _).trans ((congrArg (· + actualCatch s d)
    (stockAfterEqSubDemand s d).symm).trans (stockAfterAddActualCatch s d))

private theorem growthBound (p : FisheryParams) (s d : Nat) :
    next p s d ≤ s - d + p.regenGain := by
  change (if p.broodMin ≤ s - d then natMin p.regenCap (s - d + p.regenGain)
    else s - d) ≤ _
  split
  · exact natMinLeRight _ _
  · exact Nat.le_add_right _ _

private theorem fullGrowth (p : FisheryParams) (s d : Nat)
    (hb : p.broodMin ≤ s - d) (hc : s - d + p.regenGain ≤ p.regenCap) :
    next p s d = s - d + p.regenGain :=
  (if_pos hb).trans (natMinEqRight hc)

private theorem rearrange (p : FisheryParams) (n s d : Nat) :
    actualCatch s d + (s - d + p.regenGain + n * p.regenGain) =
      s + (n+1) * p.regenGain := by
  rw [← Nat.add_assoc, ← Nat.add_assoc, balance, Nat.add_right_comm s, Nat.add_assoc,
    Nat.succ_mul]

theorem landedBound (p : FisheryParams) (n s : Nat) (q : Nat → Nat) :
    landed p n s q ≤ s + n * p.regenGain := by
  induction n generalizing s q with
  | zero =>
    rw [Nat.zero_mul]
    exact actualCatchLeStock _ _
  | succ n ih =>
    rw [landed, ← rearrange p n s (q 0)]
    exact Nat.add_le_add_left (Nat.le_trans (ih _ _)
      (Nat.add_le_add_right (growthBound p s _) _)) _

private theorem prepend (p : FisheryParams) (n s d : Nat)
    (hb : p.broodMin ≤ s - d) (hc : s - d + p.regenGain ≤ p.regenCap)
    (tailPlan : ∃ q, landed p n (next p s d) q = next p s d + n * p.regenGain) :
    ∃ q, q 0 = d ∧ landed p (n+1) s q = s + (n+1) * p.regenGain := by
  obtain ⟨q, hq⟩ := tailPlan
  refine ⟨(fun | 0 => d | i+1 => q i), rfl, ?_⟩
  change actualCatch s d + landed p n (next p s d) q = _
  rw [hq, fullGrowth p s d hb hc, rearrange]

/-- Leave exactly the brood minimum until the last season, then land everything. -/
theorem landedAttained (p : FisheryParams) (room : p.broodMin + p.regenGain ≤ p.regenCap)
    (n s : Nat) (hs : p.broodMin ≤ s) :
    ∃ q, landed p n s q = s + n * p.regenGain := by
  induction n generalizing s with
  | zero =>
    refine ⟨fun _ => s, ?_⟩
    rw [Nat.zero_mul]
    exact natMinEqLeft (Nat.le_refl s)
  | succ n ih =>
    have he : s - (s - p.broodMin) = p.broodMin :=
      addRightCancel _ ((subAddCancel (Nat.sub_le s p.broodMin)).trans (addSubOfLe hs).symm)
    have hb := Nat.le_of_eq he.symm
    have hc : s - (s - p.broodMin) + p.regenGain ≤ p.regenCap := by rw [he]; exact room
    have hn : p.broodMin ≤ next p s (s - p.broodMin) := by
      rw [fullGrowth p s _ hb hc]
      exact Nat.le_trans hb (Nat.le_add_right _ _)
    obtain ⟨q, _, hq⟩ := prepend p n s _ hb hc (ih _ hn)
    exact ⟨q, hq⟩

theorem bestLastIff (p : FisheryParams) (s d : Nat) :
    BestFirst p 0 s d ↔ s ≤ d := by
  constructor
  · rintro ⟨q, rfl, h⟩
    have he : actualCatch s s = s := natMinEqLeft (Nat.le_refl s)
    exact Nat.le_trans (Nat.le_of_eq he.symm)
      (Nat.le_trans (h (fun _ => s)) (actualCatchLeDemand s _))
  · intro hd
    refine ⟨fun _ => d, rfl, fun r => ?_⟩
    exact Nat.le_trans (actualCatchLeStock s (r 0)) (Nat.le_of_eq (natMinEqLeft hd).symm)

/-- With at least one more season, every and only first catch allowing a full increment
can be completed optimally. The rest of the horizon drops out. -/
theorem bestFirstIff (p : FisheryParams) (gain : 0 < p.regenGain)
    (room : p.broodMin + p.regenGain ≤ p.regenCap) (n s d : Nat) (hs : p.broodMin ≤ s) :
    BestFirst p (n+1) s d ↔ p.broodMin ≤ s - d ∧ s - d + p.regenGain ≤ p.regenCap := by
  constructor
  · rintro ⟨q, rfl, h⟩
    obtain ⟨r, hr⟩ := landedAttained p room (n+1) s hs
    have hu := Nat.le_trans (Nat.le_of_eq hr.symm) (h r)
    rw [landed, ← rearrange p n s (q 0)] at hu
    have he := leOfAddLeAddRight (n * p.regenGain)
      (Nat.le_trans (leOfAddLeAddLeft hu) (landedBound p n _ _))
    change s - q 0 + p.regenGain ≤
      (if p.broodMin ≤ s - q 0 then natMin p.regenCap (s - q 0 + p.regenGain)
       else s - q 0) at he
    split at he
    · next hyes => exact ⟨hyes, Nat.le_trans he (natMinLeLeft _ _)⟩
    · exact False.elim (Nat.not_le_of_lt (Nat.lt_add_of_pos_right gain) he)
  · rintro ⟨hb, hc⟩
    have hn : p.broodMin ≤ next p s d := by
      rw [fullGrowth p s d hb hc]
      exact Nat.le_trans hb (Nat.le_add_right _ _)
    obtain ⟨q, hd, hq⟩ := prepend p n s d hb hc (landedAttained p room n _ hn)
    exact ⟨q, hd, fun r => Nat.le_trans (landedBound p _ _ r) (Nat.le_of_eq hq.symm)⟩

/-- Replan at every date with any horizon of at least two seasons. No commitment to
yesterday's continuation or agreement on tie-breaking is required. -/
theorem rollingKeepsBrood (p : FisheryParams) (gain : 0 < p.regenGain)
    (room : p.broodMin + p.regenGain ≤ p.regenCap) (stock demand : Nat → Nat)
    (start : p.broodMin ≤ stock 0)
    (move : ∀ t, stock (t+1) = next p (stock t) (demand t))
    (plan : ∀ t, ∃ n, BestFirst p (n+1) (stock t) (demand t)) :
    ∀ t, p.broodMin ≤ stock t - demand t ∧
      stock (t+1) = stock t - demand t + p.regenGain := by
  intro t
  have advance : ∀ k, p.broodMin ≤ stock k →
      p.broodMin ≤ stock k - demand k ∧ stock (k+1) = stock k - demand k + p.regenGain := by
    intro k hk
    obtain ⟨n, opt⟩ := plan k
    obtain ⟨hb, hc⟩ := (bestFirstIff p gain room n _ _ hk).mp opt
    exact ⟨hb, (move k).trans (fullGrowth p _ _ hb hc)⟩
  apply advance
  induction t with
  | zero => exact start
  | succ t ih =>
    obtain ⟨hb, he⟩ := advance t ih
    exact Nat.le_trans hb (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq he.symm))

/-! ### Withdrawals before harvest and one adaptive follow-up bit -/

/-- Under positive brood minimum, positive gain, and room in capacity, an addition `x` on top of
pending order `e ≤ s - p.broodMin` is first-season optimal (`BestFirst p (n + 1) s (e + x)`) iff
`x` lies in the integer interval `[r - h, r]`, where `r = (s - p.broodMin) - e` and
`h = p.regenCap - p.regenGain - p.broodMin`. -/
def IntervalOk (h r x : Nat) : Prop :=
  r - h ≤ x ∧ x ≤ r

private theorem subAddLeCancel {a b c : Nat} (ha : 0 < a) (hLe : a ≤ a + b - c) : c ≤ b := by
  cases Nat.lt_or_ge b c with
  | inr ge => exact ge
  | inl lt =>
    have hSub : a + b - c < a := by
      have h1 : a + b < a + c := Nat.add_lt_add_left lt a
      cases Nat.lt_or_ge (a + b) c with
      | inl hlt =>
        rw [subEqZeroOfLe (Nat.le_of_lt hlt)]
        exact ha
      | inr hge =>
        have hEq : a + b - c + c = a + b := subAddCancel hge
        have h2 : a + b - c + c < a + c := hEq.symm ▸ h1
        exact Nat.lt_of_add_lt_add_right h2
    exact False.elim (Nat.not_lt_of_ge hLe hSub)

private theorem subLeOfLeAdd {a b c : Nat} (h : a ≤ b + c) : a - b ≤ c := by
  cases Nat.lt_or_ge a b with
  | inl hlt => rw [subEqZeroOfLe (Nat.le_of_lt hlt)]; exact Nat.zero_le c
  | inr hge =>
    have hSum : b + (a - b) ≤ b + c := by rw [addSubOfLe hge]; exact h
    exact leOfAddLeAddLeft hSum

theorem optimalAdditionIff (p : FisheryParams) (hBrood : 0 < p.broodMin)
    (gain : 0 < p.regenGain) (room : p.broodMin + p.regenGain ≤ p.regenCap)
    (n s e x : Nat) (hs : p.broodMin ≤ s) (he : e ≤ s - p.broodMin) :
    BestFirst p (n + 1) s (e + x) ↔
      IntervalOk (p.regenCap - p.regenGain - p.broodMin) (s - p.broodMin - e) x := by
  let m := s - p.broodMin
  let r := m - e
  let h := p.regenCap - p.regenGain - p.broodMin
  have hsEq : s = p.broodMin + m := (addSubOfLe hs).symm
  have hmEq : m = e + r := (addSubOfLe he).symm
  have hCapEq : p.regenCap = p.broodMin + p.regenGain + h := by
    have h1 : p.regenGain ≤ p.regenCap := Nat.le_trans (Nat.le_add_left _ _) room
    have h2 : p.broodMin ≤ p.regenCap - p.regenGain := leSubOfAddLe (Nat.add_comm _ _ ▸ room)
    have h3 : p.broodMin + h = p.regenCap - p.regenGain := addSubOfLe h2
    have h4 : p.regenGain + (p.regenCap - p.regenGain) = p.regenCap := addSubOfLe h1
    rw [← h4, ← h3, Nat.add_comm p.regenGain, Nat.add_right_comm p.broodMin h p.regenGain]
  have hSubOrder : s - (e + x) = p.broodMin + r - x := by
    rw [← subSub, hsEq, hmEq]
    have hRe : p.broodMin + (e + r) = (p.broodMin + r) + e := by
      rw [Nat.add_comm e r, Nat.add_assoc]
    rw [hRe, addSubCancel]
  refine (bestFirstIff p gain room n s (e + x) hs).trans ?_
  rw [hSubOrder]
  constructor
  · rintro ⟨hb, hc⟩
    have hxr : x ≤ r := subAddLeCancel hBrood hb
    have hRem : p.broodMin + r - x = p.broodMin + (r - x) := by
      have h1 : (p.broodMin + (r - x)) + x = p.broodMin + r := by
        rw [Nat.add_assoc, subAddCancel hxr]
      exact (congrArg (· - x) h1.symm).trans (addSubCancel _ x)
    rw [hRem, hCapEq, Nat.add_right_comm p.broodMin (r - x) p.regenGain] at hc
    have hrh : r - x ≤ h := leOfAddLeAddLeft hc
    have hle : r - h ≤ x := by
      cases Nat.lt_or_ge r h with
      | inl hlt => rw [subEqZeroOfLe (Nat.le_of_lt hlt)]; exact Nat.zero_le x
      | inr hge =>
        have hSum : r - h + h = r := subAddCancel hge
        have hSum2 : r - x + x = r := subAddCancel hxr
        cases Nat.lt_or_ge x (r - h) with
        | inr ge => exact ge
        | inl lt =>
          have hStep : x + h < r := hSum ▸ Nat.add_lt_add_right lt h
          have hLe2 : r ≤ x + h := by
            rw [← hSum2, Nat.add_comm (r - x) x]
            exact Nat.add_le_add_left hrh x
          exact False.elim (Nat.not_lt_of_ge hLe2 hStep)
    exact ⟨hle, hxr⟩
  · rintro ⟨hle, hxr⟩
    have hRem : p.broodMin + r - x = p.broodMin + (r - x) := by
      have h1 : (p.broodMin + (r - x)) + x = p.broodMin + r := by
        rw [Nat.add_assoc, subAddCancel hxr]
      exact (congrArg (· - x) h1.symm).trans (addSubCancel _ x)
    rw [hRem]
    refine ⟨Nat.le_add_right p.broodMin (r - x), ?_⟩
    rw [hCapEq, Nat.add_right_comm p.broodMin (r - x) p.regenGain]
    apply Nat.add_le_add_left
    cases Nat.lt_or_ge r h with
    | inl hlt => exact Nat.le_trans (Nat.sub_le r x) (Nat.le_of_lt hlt)
    | inr hge =>
      have h1 : r ≤ x + h := by rw [← subAddCancel hge]; exact Nat.add_le_add_right hle h
      exact subLeOfLeAdd h1

/-- Group width `w = max(1, h + 1 - k)` under at most `k` withdrawals. -/
def withdrawalWidth (h k : Nat) : Nat :=
  if h + 1 - k = 0 then 1 else h + 1 - k

theorem withdrawalWidthPos (h k : Nat) : 0 < withdrawalWidth h k := by
  unfold withdrawalWidth
  split
  · exact Nat.zero_lt_succ 0
  · rename_i hne
    exact Nat.pos_of_ne_zero hne

/-- Ceiling division `⌈a / w⌉` for positive divisor `w`. -/
def ceilDiv (a w : Nat) : Nat :=
  if a = 0 then 0 else (a - 1) / w + 1

/-- Exact minimum number of messages `1 + ⌈max(0, m - h) / max(1, h + 1 - k)⌉`. -/
def fisheryMinMessages (m h k : Nat) : Nat :=
  1 + ceilDiv (m - h) (withdrawalWidth h k)

/-- Message encoding `msg : Nat → Nat` into `{0, ..., size - 1}` survives every withdrawal list `D`
of length at most `k` (requiring a common surviving optimal addition for all feasible orders in
each message cell). -/
def SurvivesWithdrawals (m h k : Nat) (msg : Nat → Nat) (size : Nat) : Prop :=
  (∀ r, r ≤ m → msg r < size) ∧
  ∀ (D : List Nat), D.length ≤ k → ∀ z, z < size →
    ∃ x, (∀ d, d ∈ D → x ≠ d) ∧
      ∀ r, r ≤ m → msg r = z →
        (∃ y, (∀ d, d ∈ D → y ≠ d) ∧ IntervalOk h r y) →
        IntervalOk h r x

/-- Message encoding + one adaptive 1-bit follow-up probe chosen after observing the withdrawals `D`. -/
def SurvivesWithdrawalsOneBit (m h k : Nat) (msg : Nat → Nat) (size : Nat) : Prop :=
  (∀ r, r ≤ m → msg r < size) ∧
  ∀ (D : List Nat), D.length ≤ k → ∀ z, z < size →
    ∃ (bit : Nat → Bool) (x₀ x₁ : Nat),
      (∀ d, d ∈ D → x₀ ≠ d) ∧ (∀ d, d ∈ D → x₁ ≠ d) ∧
      ∀ r, r ≤ m → msg r = z →
        (∃ y, (∀ d, d ∈ D → y ≠ d) ∧ IntervalOk h r y) →
        IntervalOk h r (if bit r then x₁ else x₀)

private def listMemNat (x : Nat) : List Nat → Bool
  | [] => false
  | a :: as => decide (x = a) || listMemNat x as

private theorem listMemNatFalseIff (x : Nat) (D : List Nat) :
    listMemNat x D = false ↔ ∀ d, d ∈ D → x ≠ d := by
  induction D with
  | nil =>
    constructor
    · intro _ _ h; cases h
    · intro _; rfl
  | cons a as ih =>
    unfold listMemNat
    constructor
    · intro h d md
      cases ha : decide (x = a) with
      | true => rw [ha] at h; exact False.elim (Bool.noConfusion h)
      | false =>
        rw [ha] at h
        cases md with
        | head => exact fun eq => Bool.noConfusion ((decide_eq_true eq).symm.trans ha)
        | tail _ m => exact (ih.mp h) d m
    · intro hAll
      have hne : x ≠ a := hAll a (.head _)
      rw [decide_eq_false hne]
      exact ih.mpr (fun d md => hAll d (.tail _ md))

private def rangeNat (start : Nat) : Nat → List Nat
  | 0 => []
  | len + 1 => start :: rangeNat (start + 1) len

private theorem rangeNatLength (start len : Nat) : (rangeNat start len).length = len := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih => exact congrArg Nat.succ (ih (start + 1))

private theorem memRangeNatIff (start len x : Nat) :
    x ∈ rangeNat start len ↔ start ≤ x ∧ x < start + len := by
  induction len generalizing start with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨h1, h2⟩; exact False.elim (Nat.not_lt_of_ge h1 h2)
  | succ len ih =>
    unfold rangeNat
    constructor
    · intro h
      cases h with
      | head => exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos len)⟩
      | tail _ m =>
        obtain ⟨h1, h2⟩ := (ih (start + 1)).mp m
        have hLt : x < start + (len + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 len, ← Nat.add_assoc] at h2
          exact h2
        exact ⟨Nat.le_trans (Nat.le_succ start) h1, hLt⟩
    · rintro ⟨h1, h2⟩
      cases Nat.eq_or_lt_of_le h1 with
      | inl heq => subst heq; exact .head _
      | inr hlt =>
        refine .tail _ ((ih (start + 1)).mpr ⟨hlt, ?_⟩)
        rw [Nat.add_assoc, Nat.add_comm 1 len, ← Nat.add_assoc]
        exact h2

private def dropVal (v : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => if a = v then dropVal v as else a :: dropVal v as

/-- Any list `D` of length `≤ k` misses at least one element of any `k + 1` consecutive naturals. -/
private theorem existsOutsideList (start k : Nat) (D : List Nat) (hLen : D.length ≤ k) :
    ∃ x, start ≤ x ∧ x ≤ start + k ∧ ∀ d, d ∈ D → x ≠ d := by
  have hAux : ∀ (k : Nat) (start : Nat) (D : List Nat), D.length ≤ k →
      ∃ x, start ≤ x ∧ x ≤ start + k ∧ listMemNat x D = false := by
    intro k
    induction k with
    | zero =>
      intro start D hD
      cases D with
      | nil => exact ⟨start, Nat.le_refl _, Nat.le_refl _, rfl⟩
      | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ hD)
    | succ k ih =>
      intro start D hD
      cases hm : listMemNat start D with
      | false => exact ⟨start, Nat.le_refl _, Nat.le_add_right _ _, hm⟩
      | true =>
        have hDropLen : ∀ (xs : List Nat), listMemNat start xs = true → (dropVal start xs).length < xs.length := by
          intro xs
          induction xs with
          | nil => intro h; exact False.elim (Bool.noConfusion h)
          | cons a as iha =>
            intro h
            unfold dropVal
            by_cases ha : a = start
            · rw [if_pos ha]
              have hLe : ∀ ys : List Nat, (dropVal start ys).length ≤ ys.length := by
                intro ys; induction ys with
                | nil => exact Nat.le_refl 0
                | cons y ys ihy =>
                  unfold dropVal; split
                  · exact Nat.le_trans ihy (Nat.le_succ _)
                  · exact Nat.succ_le_succ ihy
              exact Nat.lt_succ_of_le (hLe as)
            · rw [if_neg ha]
              have hNe : decide (start = a) = false := decide_eq_false (fun e => ha e.symm)
              unfold listMemNat at h
              rw [hNe] at h
              exact Nat.succ_lt_succ (iha h)
        have hDropMem : ∀ (xs : List Nat) (x : Nat), x ≠ start →
            listMemNat x (dropVal start xs) = listMemNat x xs := by
          intro xs x hne
          induction xs with
          | nil => rfl
          | cons a as iha =>
            unfold dropVal
            by_cases ha : a = start
            · rw [if_pos ha]
              change listMemNat x (dropVal start as) = (decide (x = a) || listMemNat x as)
              rw [decide_eq_false (ha.symm ▸ hne)]
              exact iha
            · rw [if_neg ha]
              unfold listMemNat
              rw [iha]
        have hLenDrop : (dropVal start D).length ≤ k :=
          Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (hDropLen D hm) hD)
        obtain ⟨x, hx1, hx2, hxOut⟩ := ih (start + 1) (dropVal start D) hLenDrop
        have hxNe : x ≠ start := Nat.ne_of_gt hx1
        refine ⟨x, Nat.le_trans (Nat.le_succ start) hx1, ?_, ?_⟩
        · rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc] at hx2
          exact hx2
        · rw [← hDropMem D x hxNe]
          exact hxOut
  obtain ⟨x, h1, h2, hOut⟩ := hAux k start D hLen
  exact ⟨x, h1, h2, (listMemNatFalseIff x D).mp hOut⟩

/-- Find the smallest `x ≤ bound` avoiding `D`, if any exists. -/
private theorem smallestOutside (bound : Nat) (D : List Nat)
    (hEx : ∃ y, y ≤ bound ∧ ∀ d, d ∈ D → y ≠ d) :
    ∃ x, x ≤ bound ∧ (∀ d, d ∈ D → x ≠ d) ∧
      ∀ y, y ≤ bound → (∀ d, d ∈ D → y ≠ d) → x ≤ y := by
  have hDec : ∀ n, listMemNat n D = true ∨ listMemNat n D = false :=
    fun n => match listMemNat n D with | true => .inl rfl | false => .inr rfl
  cases firstOfDecided hDec bound with
  | inl hAllTrue =>
    obtain ⟨y, hyLe, hyOut⟩ := hEx
    exact False.elim (Bool.noConfusion ((hAllTrue y hyLe).symm.trans ((listMemNatFalseIff y D).mpr hyOut)))
  | inr hHit =>
    obtain ⟨x, hxLe, hxFalse, hxFirst⟩ := hHit
    refine ⟨x, hxLe, (listMemNatFalseIff x D).mp hxFalse, fun y hyLe hyOut => ?_⟩
    cases Nat.lt_or_ge y x with
    | inr ge => exact ge
    | inl lt =>
      exact False.elim (Bool.noConfusion ((hxFirst y lt).symm.trans ((listMemNatFalseIff y D).mpr hyOut)))

private theorem divOneNat (a : Nat) : a / 1 = a := by
  have d := divModDecomp (Nat.zero_lt_succ 0) a
  have hMod : a % 1 = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ d.2)
  have h1 := d.1
  rw [hMod, Nat.mul_one, Nat.add_zero] at h1
  exact h1.symm

private theorem divLtOfLtMul {a w q : Nat} (hw : 0 < w) (hLt : a < q * w) : a / w < q := by
  cases Nat.lt_or_ge (a / w) q with
  | inl lt => exact lt
  | inr ge =>
    have hMul : q * w ≤ (a / w) * w := Nat.mul_le_mul_right w ge
    have hA : (a / w) * w ≤ a :=
      Nat.le_trans (Nat.le_add_right _ (a % w)) (Nat.le_of_eq (divModDecomp hw a).1.symm)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hMul hA) hLt)

private theorem subMonoLeft {a b : Nat} (h : a ≤ b) : ∀ c, a - c ≤ b - c
  | 0 => h
  | c + 1 => Nat.pred_le_pred (subMonoLeft h c)

private theorem divLtCeilDiv {a b w : Nat} (_hw : 0 < w) (hlt : a < b) :
    a / w < ceilDiv b w := by
  unfold ceilDiv
  cases b with
  | zero => exact False.elim (Nat.not_lt_zero a hlt)
  | succ b' =>
    have hNe : b' + 1 ≠ 0 := succNeZero b'
    rw [if_neg hNe]
    have hLe : a ≤ b' := Nat.le_of_lt_succ hlt
    exact Nat.lt_succ_of_le (divMonoNat hLe w)

private theorem ceilDivLeOfMul {a w q : Nat} (hw : 0 < w) (hMul : a ≤ q * w) :
    ceilDiv a w ≤ q := by
  unfold ceilDiv
  cases a with
  | zero => exact Nat.zero_le q
  | succ a' =>
    rw [if_neg (succNeZero a')]
    cases q with
    | zero =>
      rw [Nat.zero_mul] at hMul
      exact False.elim (Nat.not_succ_le_zero a' hMul)
    | succ q' =>
      have hLt : a' < (q' + 1) * w := Nat.lt_of_lt_of_le (Nat.lt_succ_self a') hMul
      have hDivLt : a' / w < q' + 1 := divLtOfLtMul hw hLt
      exact Nat.succ_le_of_lt hDivLt

private theorem existsOutsideInterval (lo hi : Nat) (D : List Nat) :
    (∃ x, lo ≤ x ∧ x ≤ hi ∧ ∀ d, d ∈ D → x ≠ d) ∨
      ∀ y, lo ≤ y → y ≤ hi → ∃ d, d ∈ D ∧ y = d := by
  have hDec : ∀ n, listMemNat (lo + n) D = true ∨ listMemNat (lo + n) D = false :=
    fun n => match listMemNat (lo + n) D with | true => .inl rfl | false => .inr rfl
  cases Nat.lt_or_ge hi lo with
  | inl hlt =>
    exact .inr (fun y h1 h2 => False.elim (Nat.not_lt_of_ge (Nat.le_trans h1 h2) hlt))
  | inr hge =>
    cases firstOfDecided hDec (hi - lo) with
    | inr hHit =>
      obtain ⟨t, htLe, htFalse, _⟩ := hHit
      refine .inl ⟨lo + t, Nat.le_add_right lo t, ?_, (listMemNatFalseIff (lo + t) D).mp htFalse⟩
      exact Nat.le_trans (Nat.add_le_add_left htLe lo) (Nat.le_of_eq (addSubOfLe hge))
    | inl hAll =>
      refine .inr fun y hy1 hy2 => ?_
      have hSub : y - lo ≤ hi - lo := subMonoLeft hy2 lo
      have hMem : listMemNat y D = true := (addSubOfLe hy1) ▸ hAll (y - lo) hSub
      -- Extract `d ∈ D` with `y = d` from `listMemNat y D = true`
      have hEx : ∀ xs : List Nat, listMemNat y xs = true → ∃ d, d ∈ xs ∧ y = d := by
        intro xs
        induction xs with
        | nil => intro h; exact False.elim (Bool.noConfusion h)
        | cons a as ih =>
          intro h
          unfold listMemNat at h
          cases ha : decide (y = a) with
          | true => exact ⟨a, .head _, of_decide_eq_true ha⟩
          | false =>
            rw [ha] at h
            obtain ⟨d, md, hd⟩ := ih h
            exact ⟨d, .tail _ md, hd⟩
      exact hEx D hMem

private theorem largestOutside (lo hi : Nat) (D : List Nat)
    (hEx : ∃ y, lo ≤ y ∧ y ≤ hi ∧ ∀ d, d ∈ D → y ≠ d) :
    ∃ x, lo ≤ x ∧ x ≤ hi ∧ (∀ d, d ∈ D → x ≠ d) ∧
      ∀ y, x < y → y ≤ hi → ∃ d, d ∈ D ∧ y = d := by
  have hge : lo ≤ hi := let ⟨_, h1, h2, _⟩ := hEx; Nat.le_trans h1 h2
  have hDec : ∀ t, listMemNat (hi - t) D = true ∨ listMemNat (hi - t) D = false :=
    fun t => match listMemNat (hi - t) D with | true => .inl rfl | false => .inr rfl
  cases firstOfDecided hDec (hi - lo) with
  | inl hAll =>
    obtain ⟨y, hy1, hy2, hyOut⟩ := hEx
    have hLe : hi - y ≤ hi - lo := subAntitone hi hy1
    have hBack : hi - (hi - y) = y := by
      have h1 : (hi - y) + y = hi := subAddCancel hy2
      exact addRightCancel (hi - y) ((subAddCancel (Nat.sub_le hi y)).trans (Nat.add_comm y (hi - y) ▸ h1.symm))
    have hT := hAll (hi - y) hLe
    rw [hBack] at hT
    exact False.elim (Bool.noConfusion (hT.symm.trans ((listMemNatFalseIff y D).mpr hyOut)))
  | inr hHit =>
    obtain ⟨t, htLe, htFalse, htFirst⟩ := hHit
    have hLoLe : lo ≤ hi - t := by
      have h1 : lo + t ≤ hi := Nat.le_trans (Nat.add_le_add_left htLe lo) (Nat.le_of_eq (addSubOfLe hge))
      exact leSubOfAddLe (Nat.add_comm lo t ▸ h1)
    refine ⟨hi - t, hLoLe, Nat.sub_le hi t, (listMemNatFalseIff (hi - t) D).mp htFalse, fun y hyGt hyLe => ?_⟩
    have hSubLt : hi - y < t := by
      have h1 : hi - t + t = hi := subAddCancel (Nat.le_trans htLe (Nat.sub_le hi lo))
      have h2 : hi - y + y = hi := subAddCancel hyLe
      cases Nat.lt_or_ge (hi - y) t with
      | inl lt => exact lt
      | inr ge =>
        have h3 : hi < hi := calc
          hi = hi - t + t := h1.symm
          _ < y + t := Nat.add_lt_add_right hyGt t
          _ ≤ y + (hi - y) := Nat.add_le_add_left ge y
          _ = hi := Nat.add_comm y (hi - y) ▸ h2
        exact False.elim (Nat.lt_irrefl hi h3)
    have hBack : hi - (hi - y) = y := by
      have h1 : (hi - y) + y = hi := subAddCancel hyLe
      exact addRightCancel (hi - y) ((subAddCancel (Nat.sub_le hi y)).trans (Nat.add_comm y (hi - y) ▸ h1.symm))
    have hMem : listMemNat y D = true := hBack ▸ htFirst (hi - y) hSubLt
    have hExD : ∀ xs : List Nat, listMemNat y xs = true → ∃ d, d ∈ xs ∧ y = d := by
      intro xs
      induction xs with
      | nil => intro h; exact False.elim (Bool.noConfusion h)
      | cons a as ih =>
        intro h
        unfold listMemNat at h
        cases ha : decide (y = a) with
        | true => exact ⟨a, .head _, of_decide_eq_true ha⟩
        | false =>
          rw [ha] at h
          obtain ⟨d, md, hd⟩ := ih h
          exact ⟨d, .tail _ md, hd⟩
    exact hExD D hMem

/-- **Upper bound for fishery withdrawals (`fisheryWithdrawalUpper`):**
`1 + ⌈max(0, m - h) / max(1, h + 1 - k)⌉` messages suffice for all withdrawal lists of size `≤ k`. -/
theorem fisheryWithdrawalUpper (m h k : Nat) :
    ∃ msg, SurvivesWithdrawals m h k msg (fisheryMinMessages m h k) := by
  let w := withdrawalWidth h k
  have hwPos : 0 < w := withdrawalWidthPos h k
  let msg : Nat → Nat := fun r => if r ≤ h then 0 else 1 + (r - (h + 1)) / w
  refine ⟨msg, ?_, ?_⟩
  · intro r hr
    dsimp only [msg, fisheryMinMessages]
    by_cases hrh : r ≤ h
    · rw [if_pos hrh]; exact Nat.add_pos_left (Nat.zero_lt_succ 0) _
    · rw [if_neg hrh]
      have hrGt : h < r := Nat.gt_of_not_le hrh
      have hLt : r - (h + 1) < m - h := by
        have h1 : h + 1 + (r - (h + 1)) = r := addSubOfLe hrGt
        have h2 : h + (m - h) = m := addSubOfLe (Nat.le_trans (Nat.le_of_lt hrGt) hr)
        have h3 : h + (r - (h + 1) + 1) ≤ h + (m - h) := by
          rw [Nat.add_comm (r - (h + 1)) 1, ← Nat.add_assoc, h1, h2]; exact hr
        exact leOfAddLeAddLeft h3
      exact Nat.add_lt_add_left (divLtCeilDiv hwPos hLt) 1
  · intro D hLen z _
    cases z with
    | zero =>
      -- Prefix cell `r ≤ h`: take smallest surviving `x ≤ h` if any exists
      cases existsOutsideInterval 0 h D with
      | inr hNone =>
        obtain ⟨x, _, _, hxOut⟩ := existsOutsideList 0 k D hLen
        refine ⟨x, hxOut, fun r _ hMsg ⟨y, hyOut, _, hyLe⟩ => ?_⟩
        have hrh : r ≤ h := by
          by_cases hle : r ≤ h
          · exact hle
          · dsimp only [msg] at hMsg; rw [if_neg hle] at hMsg
            rw [Nat.add_comm] at hMsg; exact False.elim (Nat.noConfusion hMsg)
        obtain ⟨d, md, hd⟩ := hNone y (Nat.zero_le y) (Nat.le_trans hyLe hrh)
        exact False.elim (hyOut d md hd)
      | inl hSome =>
        obtain ⟨x₀, hx0Le, hx0Out, hx0Min⟩ :=
          smallestOutside h D (let ⟨y, _, hyLe, hyOut⟩ := hSome; ⟨y, hyLe, hyOut⟩)
        refine ⟨x₀, hx0Out, fun r _ hMsg ⟨y, hyOut, _, hyLe⟩ => ?_⟩
        have hrh : r ≤ h := by
          by_cases hle : r ≤ h
          · exact hle
          · dsimp only [msg] at hMsg; rw [if_neg hle] at hMsg
            rw [Nat.add_comm] at hMsg; exact False.elim (Nat.noConfusion hMsg)
        have hSubZero : r - h = 0 := subEqZeroOfLe hrh
        exact ⟨hSubZero.symm ▸ Nat.zero_le x₀,
          Nat.le_trans (hx0Min y (Nat.le_trans hyLe hrh) hyOut) hyLe⟩
    | succ q =>
      -- Non-prefix cell `msg r = q + 1`: `h + 1 + q * w ≤ r ≤ h + 1 + q * w + (w - 1)`
      let u := h + 1 + q * w
      by_cases hZero : h + 1 - k = 0
      · -- `w = 1`: singleton cell `{u}`
        have hw1 : w = 1 := by unfold w withdrawalWidth; rw [if_pos hZero]
        cases existsOutsideInterval (u - h) u D with
        | inl hHit =>
          obtain ⟨x, hx1, hx2, hxOut⟩ := hHit
          refine ⟨x, hxOut, fun r _ hMsg _ => ?_⟩
          have hrGt : ¬ r ≤ h := fun hle => by
            dsimp only [msg] at hMsg; rw [if_pos hle] at hMsg; exact Nat.noConfusion hMsg
          dsimp only [msg] at hMsg; rw [if_neg hrGt] at hMsg
          have hDiv : (r - (h + 1)) / 1 = q := by
            rw [Nat.add_comm q 1] at hMsg
            have := addLeftCancel hMsg
            rw [hw1] at this; exact this
          rw [divOneNat] at hDiv
          have hrEq : r = u := by
            have h1 : h + 1 + (r - (h + 1)) = r := addSubOfLe (Nat.gt_of_not_le hrGt)
            rw [hDiv] at h1
            dsimp only [u]; rw [hw1, Nat.mul_one]; exact h1.symm
          rw [hrEq]; exact ⟨hx1, hx2⟩
        | inr hNone =>
          obtain ⟨x, _, _, hxOut⟩ := existsOutsideList 0 k D hLen
          refine ⟨x, hxOut, fun r _ hMsg ⟨y, hyOut, hy1, hy2⟩ => ?_⟩
          have hrGt : ¬ r ≤ h := fun hle => by
            dsimp only [msg] at hMsg; rw [if_pos hle] at hMsg; exact Nat.noConfusion hMsg
          dsimp only [msg] at hMsg; rw [if_neg hrGt] at hMsg
          have hDiv : (r - (h + 1)) / 1 = q := by
            rw [Nat.add_comm q 1] at hMsg
            have := addLeftCancel hMsg
            rw [hw1] at this; exact this
          rw [divOneNat] at hDiv
          have hrEq : r = u := by
            have h1 : h + 1 + (r - (h + 1)) = r := addSubOfLe (Nat.gt_of_not_le hrGt)
            rw [hDiv] at h1
            dsimp only [u]; rw [hw1, Nat.mul_one]; exact h1.symm
          rw [hrEq] at hy1 hy2
          obtain ⟨d, md, hd⟩ := hNone y hy1 hy2
          exact False.elim (hyOut d md hd)
      · -- `w = h + 1 - k ≥ 1`, so `k + w = h + 1` and `[u - k, u]` has `k + 1` points
        have hwEq : w = h + 1 - k := by unfold w withdrawalWidth; rw [if_neg hZero]
        have hkLe : k ≤ h + 1 := by
          cases Nat.lt_or_ge (h + 1) k with
          | inr ge => exact ge
          | inl lt => exact False.elim (hZero (subEqZeroOfLe (Nat.le_of_lt lt)))
        have hkw : k + w = h + 1 := by rw [hwEq]; exact addSubOfLe hkLe
        have hkLeU : k ≤ u := Nat.le_trans hkLe (Nat.le_add_right (h + 1) (q * w))
        obtain ⟨x, hxLo, hxHi, hxOut⟩ := existsOutsideList (u - k) k D hLen
        have hxHiU : x ≤ u := (subAddCancel hkLeU) ▸ hxHi
        refine ⟨x, hxOut, fun r _ hMsg _ => ?_⟩
        have hrGt : ¬ r ≤ h := fun hle => by
          dsimp only [msg] at hMsg; rw [if_pos hle] at hMsg; exact Nat.noConfusion hMsg
        dsimp only [msg] at hMsg; rw [if_neg hrGt] at hMsg
        have hDiv : (r - (h + 1)) / w = q := by
          rw [Nat.add_comm q 1] at hMsg
          exact addLeftCancel hMsg
        have hDecomp := divModDecomp hwPos (r - (h + 1))
        have hMulLo : q * w ≤ r - (h + 1) := by
          rw [← hDiv]
          exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hDecomp.1.symm)
        have hMulHi : r - (h + 1) < (q + 1) * w := by
          have h1 : r - (h + 1) < ((r - (h + 1)) / w + 1) * w := by
            rw [Nat.succ_mul]
            exact Nat.lt_of_le_of_lt (Nat.le_of_eq hDecomp.1) (Nat.add_lt_add_left hDecomp.2 _)
          rw [hDiv] at h1; exact h1
        have huLeR : u ≤ r := by
          have h1 := Nat.add_le_add_left hMulLo (h + 1)
          rw [addSubOfLe (Nat.gt_of_not_le hrGt)] at h1
          exact h1
        have hrLt : r < u + w := by
          have h1 := Nat.add_lt_add_left hMulHi (h + 1)
          rw [addSubOfLe (Nat.gt_of_not_le hrGt), Nat.succ_mul, ← Nat.add_assoc] at h1
          exact h1
        have hrhLe : r - h ≤ u - k := by
          -- `r + 1 ≤ u + w`, and `u + w = (u - k) + (k + w) = (u - k) + h + 1`, so `r ≤ (u - k) + h`
          have hSum : u + w = (u - k) + h + 1 := by
            calc u + w = (u - k + k) + w := congrArg (· + w) (subAddCancel hkLeU).symm
              _ = (u - k) + (k + w) := Nat.add_assoc _ _ _
              _ = (u - k) + (h + 1) := congrArg ((u - k) + ·) hkw
              _ = (u - k) + h + 1 := (Nat.add_assoc _ _ _).symm
          have hrLt' : r < (u - k) + h + 1 := by rw [← hSum]; exact hrLt
          have hrLe : r ≤ (u - k) + h := Nat.le_of_lt_succ hrLt'
          exact subLeOfLeAdd (Nat.add_comm (u - k) h ▸ hrLe)
        exact ⟨Nat.le_trans hrhLe hxLo, Nat.le_trans hxHiU huLeR⟩

/-- Group-span lower bound: inside any `SurvivesWithdrawals` cell, no two orders `u < v` with
`h < v` can lie at distance `v - u ≥ withdrawalWidth h k`. -/
theorem fisheryGroupSpanLt {m h k size : Nat} {msg : Nat → Nat}
    (hSurv : SurvivesWithdrawals m h k msg size)
    {u v : Nat} (huv : u < v) (hvm : v ≤ m) (hhv : h < v) (hEq : msg u = msg v) :
    v - u < withdrawalWidth h k := by
  cases Nat.lt_or_ge (v - u) (withdrawalWidth h k) with
  | inl hlt => exact hlt
  | inr hge =>
    let D := rangeNat (v - h) (u + 1 - (v - h))
    have hLen : D.length ≤ k := by
      rw [rangeNatLength]
      unfold withdrawalWidth at hge
      by_cases hZero : h + 1 - k = 0
      · -- `h + 1 ≤ k`; note `u + 1 - (v - h) ≤ h ≤ k` since `u + 1 ≤ v`
        have hkGe : h + 1 ≤ k := by
          cases Nat.lt_or_ge k (h + 1) with
          | inr ge => exact ge
          | inl lt =>
            have hPos : 0 < h + 1 - k := subPosOfLt lt
            exact False.elim (Nat.lt_irrefl 0 (hZero ▸ hPos))
        have hLeH : u + 1 - (v - h) ≤ h := by
          have h1 : u + 1 ≤ v := huv
          have h2 : v = v - h + h := (subAddCancel (Nat.le_of_lt hhv)).symm
          exact subLeOfLeAdd (h2 ▸ h1)
        exact Nat.le_trans hLeH (Nat.le_trans (Nat.le_succ h) hkGe)
      · rw [if_neg hZero] at hge
        have hkLe : k ≤ h + 1 := by
          cases Nat.lt_or_ge (h + 1) k with
          | inr ge => exact ge
          | inl lt => exact False.elim (hZero (subEqZeroOfLe (Nat.le_of_lt lt)))
        -- `h + 1 - k ≤ v - u`, so `u + (h + 1) ≤ v + k`, hence `u + 1 ≤ (v - h) + k`
        have h1 : u + (h + 1 - k) ≤ v := by
          have := Nat.add_le_add_left hge u
          rw [addSubOfLe (Nat.le_of_lt huv)] at this
          exact this
        have h2 : u + (h + 1) ≤ v + k := by
          have := Nat.add_le_add_right h1 k
          rw [Nat.add_assoc, subAddCancel hkLe] at this
          exact this
        have h3 : (u + 1) + h ≤ ((v - h) + k) + h := by
          have hv : v = v - h + h := (subAddCancel (Nat.le_of_lt hhv)).symm
          calc (u + 1) + h = u + (h + 1) := by rw [Nat.add_assoc, Nat.add_comm 1 h]
            _ ≤ v + k := h2
            _ = (v - h + h) + k := congrArg (· + k) hv
            _ = ((v - h) + k) + h := Nat.add_right_comm (v - h) h k
        exact subLeOfLeAdd (leOfAddLeAddRight h h3)
    have hzu : msg u < size := hSurv.1 u (Nat.le_trans (Nat.le_of_lt huv) hvm)
    obtain ⟨x, hxOut, hxAll⟩ := hSurv.2 D hLen (msg u) hzu
    -- `u` is feasible under `D` via `y = u - h < v - h`
    have huFeas : ∃ y, (∀ d, d ∈ D → y ≠ d) ∧ IntervalOk h u y := by
      refine ⟨u - h, fun d md hEqY => ?_, Nat.le_refl _, Nat.sub_le u h⟩
      have hMem := (memRangeNatIff (v - h) (u + 1 - (v - h)) d).mp md
      have hLt : u - h < v - h := by
        cases Nat.lt_or_ge u h with
        | inl hlt =>
          rw [subEqZeroOfLe (Nat.le_of_lt hlt)]
          exact subPosOfLt hhv
        | inr hgeU =>
          have h1 : (u - h) + h < (v - h) + h := by
            rw [subAddCancel hgeU, subAddCancel (Nat.le_of_lt hhv)]
            exact huv
          exact Nat.lt_of_add_lt_add_right h1
      exact Nat.not_lt_of_ge hMem.1 (hEqY ▸ hLt)
    -- `v` is feasible under `D` via `y = v > u`
    have hvFeas : ∃ y, (∀ d, d ∈ D → y ≠ d) ∧ IntervalOk h v y := by
      refine ⟨v, fun d md hEqY => ?_, Nat.sub_le v h, Nat.le_refl v⟩
      have hMem := (memRangeNatIff (v - h) (u + 1 - (v - h)) d).mp md
      have hLe : v - h + (u + 1 - (v - h)) ≤ u + 1 := by
        cases Nat.lt_or_ge (u + 1) (v - h) with
        | inl hlt =>
          have hZero : u + 1 - (v - h) = 0 := subEqZeroOfLe (Nat.le_of_lt hlt)
          have hMem2 := hMem.2
          rw [hZero, Nat.add_zero] at hMem2
          exact False.elim (Nat.not_lt_of_ge hMem.1 hMem2)
        | inr hge2 => exact Nat.le_of_eq (addSubOfLe hge2)
      have hvLt : v < u + 1 := Nat.lt_of_lt_of_le (hEqY ▸ hMem.2) hLe
      exact Nat.not_lt_of_ge huv hvLt
    have hxU := hxAll u (Nat.le_trans (Nat.le_of_lt huv) hvm) rfl huFeas
    have hxV := hxAll v hvm hEq.symm hvFeas
    have hxMem : x ∈ D := by
      refine (memRangeNatIff (v - h) (u + 1 - (v - h)) x).mpr ⟨hxV.1, ?_⟩
      have hLe : v - h ≤ u + 1 := Nat.le_trans hxV.1 (Nat.le_trans hxU.2 (Nat.le_succ u))
      rw [addSubOfLe hLe]
      exact Nat.lt_succ_of_le hxU.2
    exact False.elim (hxOut x hxMem rfl)

/-- `r = 0` can never share a message label with any `v > h`. -/
theorem fisheryZeroSeparates {m h k size : Nat} {msg : Nat → Nat}
    (hSurv : SurvivesWithdrawals m h k msg size)
    {v : Nat} (hvm : v ≤ m) (hhv : h < v) : msg 0 ≠ msg v := by
  intro hEq
  obtain ⟨x, _, hxAll⟩ := hSurv.2 [] (Nat.zero_le k) (msg 0) (hSurv.1 0 (Nat.zero_le m))
  have hx0 := hxAll 0 (Nat.zero_le m) rfl ⟨0, (fun _ h => by cases h), Nat.sub_le 0 h, Nat.le_refl 0⟩
  have hxV := hxAll v hvm hEq.symm ⟨v, (fun _ h => by cases h), Nat.sub_le v h, Nat.le_refl v⟩
  have hPos : 0 < v - h := subPosOfLt hhv
  exact Nat.not_lt_of_ge (Nat.le_trans hxV.1 hx0.2) hPos

/-- Count elements in `xs` whose image under `msg` equals `z`. -/
private def countLabel (msg : Nat → Nat) (z : Nat) : List Nat → Nat
  | [] => 0
  | r :: rs => (if msg r = z then 1 else 0) + countLabel msg z rs

private theorem countLabelRangeZero (msg : Nat → Nat) (z : Nat) (start len : Nat)
    (hNone : ∀ r, start ≤ r → r < start + len → msg r ≠ z) :
    countLabel msg z (rangeNat start len) = 0 := by
  induction len generalizing start with
  | zero => rfl
  | succ len ih =>
    unfold rangeNat countLabel
    have hne : msg start ≠ z := hNone start (Nat.le_refl start) (Nat.lt_add_of_pos_right (Nat.succ_pos len))
    rw [if_neg hne, Nat.zero_add]
    refine ih (start + 1) fun r h1 h2 => hNone r (Nat.le_trans (Nat.le_succ start) h1) ?_
    rw [Nat.add_assoc, Nat.add_comm 1 len, ← Nat.add_assoc] at h2
    exact h2

private theorem countLabelLeLen (msg : Nat → Nat) (z : Nat) (xs : List Nat) :
    countLabel msg z xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons r rs ih =>
    unfold countLabel
    split
    · exact Nat.add_comm 1 _ ▸ Nat.succ_le_succ ih
    · rw [Nat.zero_add]; exact Nat.le_trans ih (Nat.le_succ _)

private theorem countLabelRangeLeSpan (msg : Nat → Nat) (z w start len : Nat) (hwPos : 0 < w)
    (hSpan : ∀ u v, start ≤ u → u < v → v < start + len → msg u = z → msg v = z → v - u < w) :
    countLabel msg z (rangeNat start len) ≤ w := by
  induction len generalizing start with
  | zero => exact Nat.zero_le w
  | succ len ih =>
    unfold rangeNat countLabel
    by_cases hHit : msg start = z
    · rw [if_pos hHit]
      -- Every hit in `rangeNat (start + 1) len` lies in `[start + 1, start + w)`
      have hTailLe : ∀ (k : Nat) (s : Nat), start < s →
          (∀ v, s ≤ v → v < s + k → msg v = z → v < start + w) →
          countLabel msg z (rangeNat s k) ≤ start + w - s := by
        intro k
        induction k with
        | zero => intro _ _ _; exact Nat.zero_le _
        | succ k ihk =>
          intro s hs hBound
          unfold rangeNat countLabel
          by_cases hms : msg s = z
          · rw [if_pos hms]
            have hsLt : s < start + w := hBound s (Nat.le_refl s) (Nat.lt_add_of_pos_right (Nat.succ_pos k)) hms
            have hRec := ihk (s + 1) (Nat.lt_succ_of_lt hs) fun v hv1 hv2 hmv => by
              have hvLt : v < s + (k + 1) := by
                rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc] at hv2; exact hv2
              exact hBound v (Nat.le_trans (Nat.le_succ s) hv1) hvLt hmv
            have hStep : 1 + (start + w - (s + 1)) = start + w - s := by
              have h1 : (start + w - (s + 1)) + (s + 1) = start + w := subAddCancel hsLt
              have h2 : (start + w - s) + s = start + w := subAddCancel (Nat.le_of_lt hsLt)
              have h3 : (1 + (start + w - (s + 1))) + s = (start + w - s) + s := by
                rw [Nat.add_assoc, Nat.add_comm (start + w - (s + 1)) s, ← Nat.add_assoc,
                    Nat.add_comm 1 s, Nat.add_comm (s + 1), h1, h2]
              exact addRightCancel s h3
            exact hStep ▸ Nat.add_le_add_left hRec 1
          · rw [if_neg hms, Nat.zero_add]
            have hRec := ihk (s + 1) (Nat.lt_succ_of_lt hs) fun v hv1 hv2 hmv => by
              have hvLt : v < s + (k + 1) := by
                rw [Nat.add_assoc, Nat.add_comm 1 k, ← Nat.add_assoc] at hv2; exact hv2
              exact hBound v (Nat.le_trans (Nat.le_succ s) hv1) hvLt hmv
            exact Nat.le_trans hRec (subAntitone (start + w) (Nat.le_succ s))
      have hTail := hTailLe len (start + 1) (Nat.lt_succ_self start) fun v hv1 hv2 hmv => by
        have hvLt : v < start + (len + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 len, ← Nat.add_assoc] at hv2; exact hv2
        have hSp := hSpan start v (Nat.le_refl start) hv1 hvLt hHit hmv
        have h1 : start + (v - start) < start + w := Nat.add_lt_add_left hSp start
        rw [addSubOfLe (Nat.le_of_lt hv1)] at h1
        exact h1
      cases w with
      | zero => exact False.elim (Nat.lt_irrefl 0 hwPos)
      | succ w' =>
        have hSub : start + (w' + 1) - (start + 1) = w' := by
          rw [Nat.add_comm w' 1, ← Nat.add_assoc, Nat.add_comm (start + 1) w', addSubCancel]
        rw [hSub] at hTail
        rw [Nat.add_comm 1]
        exact Nat.succ_le_succ hTail
    · rw [if_neg hHit, Nat.zero_add]
      refine ih (start + 1) fun u v hu1 huv hv2 hmu hmv =>
        hSpan u v (Nat.le_trans (Nat.le_succ start) hu1) huv ?_ hmu hmv
      rw [Nat.add_assoc, Nat.add_comm 1 len, ← Nat.add_assoc] at hv2
      exact hv2

private theorem sumCountLabel (msg : Nat → Nat) (xs : List Nat) :
    ∀ (size : Nat), (∀ r, r ∈ xs → msg r < size) →
      Nat.rec (motive := fun _ => Nat) 0 (fun z acc => acc + countLabel msg z xs) size = xs.length := by
  intro size hBound
  induction xs with
  | nil =>
    induction size with
    | zero => rfl
    | succ s ih => exact ih (fun _ h => nomatch h)
  | cons r rs ih =>
    have hHead : msg r < size := hBound r (.head _)
    have hTail : ∀ y, y ∈ rs → msg y < size := fun y my => hBound y (.tail _ my)
    have hSplit : ∀ (s : Nat),
        Nat.rec (motive := fun _ => Nat) 0 (fun z acc => acc + countLabel msg z (r :: rs)) s =
        (if msg r < s then 1 else 0) +
          Nat.rec (motive := fun _ => Nat) 0 (fun z acc => acc + countLabel msg z rs) s := by
      intro s
      induction s with
      | zero => rfl
      | succ s ihs =>
        change (Nat.rec 0 (fun z acc => acc + countLabel msg z (r :: rs)) s) +
            ((if msg r = s then 1 else 0) + countLabel msg s rs) = _
        rw [ihs]
        by_cases hlt : msg r < s
        · have hne : msg r ≠ s := Nat.ne_of_lt hlt
          rw [if_pos hlt, if_pos (Nat.lt_succ_of_lt hlt), if_neg hne, Nat.zero_add, Nat.add_assoc]
        · by_cases heq : msg r = s
          · have hLtS : msg r < s + 1 := by rw [heq]; exact Nat.lt_succ_self s
            rw [if_neg hlt, if_pos hLtS, if_pos heq, Nat.zero_add]
            change (Nat.rec 0 (fun z acc => acc + countLabel msg z rs) s) + (1 + countLabel msg s rs) =
              1 + ((Nat.rec 0 (fun z acc => acc + countLabel msg z rs) s) + countLabel msg s rs)
            rw [Nat.add_comm 1 (countLabel msg s rs), ← Nat.add_assoc, Nat.add_comm _ 1]
          · have hNotLt : ¬ msg r < s + 1 := fun h =>
              match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
              | .inl l => hlt l
              | .inr e => heq e
            rw [if_neg hlt, if_neg hNotLt, if_neg heq, Nat.zero_add, Nat.zero_add, Nat.zero_add]
    rw [hSplit size, if_pos hHead, ih hTail, Nat.add_comm 1 rs.length]
    rfl

/-- **Exact lower bound for fishery withdrawals (`fisheryWithdrawalLower`):**
any message encoding surviving all withdrawals of size `≤ k` requires at least
`fisheryMinMessages m h k` distinct messages. -/
theorem fisheryWithdrawalLower {m h k size : Nat} {msg : Nat → Nat}
    (hSurv : SurvivesWithdrawals m h k msg size) :
    fisheryMinMessages m h k ≤ size := by
  have hSizePos : 0 < size := Nat.lt_of_le_of_lt (Nat.zero_le _) (hSurv.1 0 (Nat.zero_le m))
  let w := withdrawalWidth h k
  have hwPos : 0 < w := withdrawalWidthPos h k
  let xs := rangeNat (h + 1) (m - h)
  have hMemBound : ∀ r, r ∈ xs → msg r < size := by
    intro r mr
    have hMem := (memRangeNatIff (h + 1) (m - h) r).mp mr
    cases Nat.lt_or_ge m h with
    | inl hlt =>
      rw [subEqZeroOfLe (Nat.le_of_lt hlt), Nat.add_zero] at hMem
      exact False.elim (Nat.not_lt_of_ge hMem.1 hMem.2)
    | inr hge =>
      have hLeM : r ≤ m := by
        have h1 : h + 1 + (m - h) = m + 1 := by
          rw [Nat.add_right_comm h 1 (m - h), addSubOfLe hge]
        have h2 := hMem.2
        rw [h1] at h2
        exact Nat.le_of_lt_succ h2
      exact hSurv.1 r hLeM
  have hZeroCount : countLabel msg (msg 0) xs = 0 := by
    refine countLabelRangeZero msg (msg 0) (h + 1) (m - h) fun r hr1 hr2 hEq => ?_
    cases Nat.lt_or_ge m h with
    | inl hlt =>
      rw [subEqZeroOfLe (Nat.le_of_lt hlt), Nat.add_zero] at hr2
      exact False.elim (Nat.not_lt_of_ge hr1 hr2)
    | inr hge =>
      have hLeM : r ≤ m := by
        have h1 : h + 1 + (m - h) = m + 1 := by
          rw [Nat.add_right_comm h 1 (m - h), addSubOfLe hge]
        rw [h1] at hr2
        exact Nat.le_of_lt_succ hr2
      exact fisheryZeroSeparates hSurv hLeM hr1 hEq.symm
  have hEachLe : ∀ z, countLabel msg z xs ≤ w := by
    intro z
    have hSpan : ∀ u v, h + 1 ≤ u → u < v → v < h + 1 + (m - h) → msg u = z → msg v = z → v - u < w := by
      intro u v hu1 huv hv2 hmu hmv
      cases Nat.lt_or_ge m h with
      | inl hlt =>
        rw [subEqZeroOfLe (Nat.le_of_lt hlt), Nat.add_zero] at hv2
        exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (Nat.lt_of_le_of_lt hu1 huv)) hv2)
      | inr hge =>
        have h1 : h + 1 + (m - h) = m + 1 := by
          rw [Nat.add_right_comm h 1 (m - h), addSubOfLe hge]
        rw [h1] at hv2
        have hvm : v ≤ m := Nat.le_of_lt_succ hv2
        have hhv : h < v := Nat.lt_of_le_of_lt (Nat.le_of_succ_le hu1) huv
        exact fisheryGroupSpanLt hSurv huv hvm hhv (hmu.trans hmv.symm)
    exact countLabelRangeLeSpan msg z w (h + 1) (m - h) hwPos hSpan
  -- Sum over `z < size`, noting label `msg 0 < size` contributes `0`
  have hSumLe : ∀ (s : Nat),
      Nat.rec (motive := fun _ => Nat) 0 (fun z acc => acc + countLabel msg z xs) s ≤
      (s - if msg 0 < s then 1 else 0) * w := by
    intro s
    induction s with
    | zero => change 0 ≤ _; exact Nat.zero_le _
    | succ s ih =>
      change (Nat.rec 0 (fun z acc => acc + countLabel msg z xs) s) + countLabel msg s xs ≤ _
      by_cases hlt : msg 0 < s
      · rw [if_pos hlt] at ih
        rw [if_pos (Nat.lt_succ_of_lt hlt)]
        have hsPos : 1 ≤ s := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
        have hSub : s + 1 - 1 = (s - 1) + 1 := by
          rw [addSubCancel s 1, subAddCancel hsPos]
        rw [hSub, Nat.succ_mul]
        exact Nat.add_le_add ih (hEachLe s)
      · by_cases heq : msg 0 = s
        · rw [if_neg hlt, Nat.sub_zero] at ih
          rw [if_pos (heq ▸ Nat.lt_succ_self s), ← heq, hZeroCount, Nat.add_zero]
          have hSub : msg 0 + 1 - 1 = msg 0 := addSubCancel (msg 0) 1
          rw [heq] at hSub ⊢
          rw [hSub]
          exact ih
        · have hNot : ¬ msg 0 < s + 1 := fun h =>
            match Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
            | .inl l => hlt l
            | .inr e => heq e
          rw [if_neg hlt, Nat.sub_zero] at ih
          rw [if_neg hNot, Nat.sub_zero, Nat.succ_mul]
          exact Nat.add_le_add ih (hEachLe s)
  have hTot := sumCountLabel msg xs size hMemBound
  have hLe := hSumLe size
  rw [hTot, rangeNatLength, if_pos (hSurv.1 0 (Nat.zero_le m))] at hLe
  have hCeil : ceilDiv (m - h) w ≤ size - 1 := ceilDivLeOfMul hwPos hLe
  unfold fisheryMinMessages
  have hAdd := Nat.add_le_add_left hCeil 1
  rw [addSubOfLe hSizePos] at hAdd
  exact hAdd

/-- **Exact characterization of minimum fishery messages under `≤ k` withdrawals
(`fisheryWithdrawalMinIff`):**
an alphabet of size `size` suffices iff `1 + ⌈max(0, m - h) / max(1, h + 1 - k)⌉ ≤ size`. -/
theorem fisheryWithdrawalMinIff (m h k size : Nat) :
    (∃ msg, SurvivesWithdrawals m h k msg size) ↔ fisheryMinMessages m h k ≤ size := by
  constructor
  · rintro ⟨_, hSurv⟩; exact fisheryWithdrawalLower hSurv
  · intro hLe
    obtain ⟨msg, hBound, hWork⟩ := fisheryWithdrawalUpper m h k
    refine ⟨msg, fun r hr => Nat.lt_of_lt_of_le (hBound r hr) hLe, fun D hLen z _ => ?_⟩
    by_cases hz : z < fisheryMinMessages m h k
    · exact hWork D hLen z hz
    · obtain ⟨x, _, _, hxOut⟩ := existsOutsideList 0 k D hLen
      refine ⟨x, hxOut, fun r hr hEq _ => ?_⟩
      exact False.elim (hz (hEq ▸ hBound r hr))

/-- **Concrete separation of adaptive 1-bit probing vs. pre-sent extra bit (`adaptiveOneBitBeatsPreSentBit`):**
at `m = 5, h = 1, k = 1` (`w = 1`):
1. Without a follow-up probe, the exact minimum is `5` messages (so `4` messages fail, ruling out
   any `2`-message scheme augmented with `1` pre-sent static bit);
2. With `1` adaptive follow-up bit chosen after observing the single withdrawal `D`, `2` messages
   (`{0, 1, 2}` and `{3, 4, 5}`) suffice! -/
theorem adaptiveOneBitBeatsPreSentBit :
    fisheryMinMessages 5 1 1 = 5 ∧
    (¬ ∃ msg, SurvivesWithdrawals 5 1 1 msg 4) ∧
    (∃ msg, SurvivesWithdrawalsOneBit 5 1 1 msg 2) := by
  have hMin : fisheryMinMessages 5 1 1 = 5 := rfl
  refine ⟨hMin, fun h => ?_, ?_⟩
  · have hLe := (fisheryWithdrawalMinIff 5 1 1 4).mp h
    rw [hMin] at hLe
    exact Nat.not_succ_le_self 4 hLe
  · let msg : Nat → Nat := fun r => if r ≤ 2 then 0 else 1
    refine ⟨msg, ?_, ?_⟩
    · intro r _
      dsimp only [msg]
      split <;> decide
    · intro D hLen z hz
      cases z with
      | zero =>
        -- Group 0 = {0, 1, 2}: split `r ≤ 1` vs `r = 2`!
        -- `I(0) = {0}`, `I(1) = {0, 1}`, `I(2) = {1, 2}`.
        -- With `|D| ≤ 1`: if `0 ∉ D` use `x₀ = 0` for `{0,1}` and `x₁ ∈ {1,2} \ D` for `{2}`;
        -- if `0 ∈ D` then `1 ∉ D`, so `x₀ = x₁ = 1` covers `{1, 2}` while `0` is infeasible!
        cases hm0 : listMemNat 0 D with
        | false =>
          have h0Out : ∀ d, d ∈ D → 0 ≠ d := (listMemNatFalseIff 0 D).mp hm0
          obtain ⟨x₁, hx1Lo, hx1Hi, hx1Out⟩ := existsOutsideList 1 1 D hLen
          refine ⟨fun r => decide (r = 2), 0, x₁, h0Out, hx1Out, fun r _ hMsg _ => ?_⟩
          have hr2 : r ≤ 2 := by
            by_cases h : r ≤ 2
            · exact h
            · dsimp only [msg] at hMsg; rw [if_neg h] at hMsg; exact False.elim (Nat.noConfusion hMsg)
          cases r with
          | zero => exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
          | succ r => cases r with
            | zero => exact ⟨Nat.le_refl 0, Nat.zero_le 1⟩
            | succ r => cases r with
              | zero => exact ⟨hx1Lo, hx1Hi⟩
              | succ r => exact False.elim (Nat.not_lt_of_ge hr2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos r))))
        | true =>
          -- `0 ∈ D` and `D.length ≤ 1` forces `D = [0]`, so `1 ∉ D`
          have h1Out : ∀ d, d ∈ D → 1 ≠ d := by
            cases D with
            | nil => exact False.elim (Bool.noConfusion hm0)
            | cons a as =>
              cases as with
              | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hLen))
              | nil =>
                unfold listMemNat at hm0
                have ha0 : a = 0 := by
                  cases h0 : decide (0 = a) with
                  | true => exact (of_decide_eq_true h0).symm
                  | false => rw [h0] at hm0; exact False.elim (Bool.noConfusion hm0)
                intro d md
                cases md with
                | head => rw [ha0]; exact succNeZero 0
                | tail _ h => cases h
          refine ⟨fun _ => false, 1, 1, h1Out, h1Out, fun r _ hMsg ⟨y, hyOut, hy1, hy2⟩ => ?_⟩
          have hr2 : r ≤ 2 := by
            by_cases h : r ≤ 2
            · exact h
            · dsimp only [msg] at hMsg; rw [if_neg h] at hMsg; exact False.elim (Nat.noConfusion hMsg)
          cases r with
          | zero =>
            have hy0 : y = 0 := Nat.le_zero.mp hy2
            have h0In : ∃ d, d ∈ D ∧ 0 = d := by
              cases D with
              | nil => exact False.elim (Bool.noConfusion hm0)
              | cons a as =>
                cases as with
                | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hLen))
                | nil =>
                  unfold listMemNat at hm0
                  cases h0 : decide (0 = a) with
                  | true => exact ⟨a, .head _, of_decide_eq_true h0⟩
                  | false => rw [h0] at hm0; exact False.elim (Bool.noConfusion hm0)
            obtain ⟨d, md, hd⟩ := h0In
            exact False.elim (hyOut d md (hy0.trans hd))
          | succ r => cases r with
            | zero => exact ⟨Nat.zero_le 1, Nat.le_refl 1⟩
            | succ r => cases r with
              | zero => exact ⟨Nat.le_refl 1, Nat.le_succ 1⟩
              | succ r => exact False.elim (Nat.not_lt_of_ge hr2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos r))))
      | succ z => cases z with
        | zero =>
          -- Group 1 = {3, 4, 5}: `I(3) = {2, 3}`, `I(4) = {3, 4}`, `I(5) = {4, 5}`.
          -- If `3 ∉ D`: `x₀ = 3` covers `{3, 4}`, and `x₁ ∈ {4, 5} \ D` covers `{5}`!
          -- If `3 ∈ D`: since `|D| ≤ 1`, `2 ∉ D` and `4 ∉ D`, so `x₀ = 2` covers `{3}` and `x₁ = 4` covers `{4, 5}`!
          cases hm3 : listMemNat 3 D with
          | false =>
            have h3Out : ∀ d, d ∈ D → 3 ≠ d := (listMemNatFalseIff 3 D).mp hm3
            obtain ⟨x₁, hx1Lo, hx1Hi, hx1Out⟩ := existsOutsideList 4 1 D hLen
            refine ⟨fun r => decide (r = 5), 3, x₁, h3Out, hx1Out, fun r hr hMsg _ => ?_⟩
            have hrGt : ¬ r ≤ 2 := fun h => by
              dsimp only [msg] at hMsg; rw [if_pos h] at hMsg; exact Nat.noConfusion hMsg
            cases r with
            | zero => exact False.elim (hrGt (Nat.zero_le 2))
            | succ r => cases r with
              | zero => exact False.elim (hrGt (by decide))
              | succ r => cases r with
                | zero => exact False.elim (hrGt (Nat.le_refl 2))
                | succ r => cases r with
                  | zero => exact ⟨Nat.le_succ 2, Nat.le_refl 3⟩
                  | succ r => cases r with
                    | zero => exact ⟨Nat.le_refl 3, Nat.le_succ 3⟩
                    | succ r => cases r with
                      | zero => exact ⟨hx1Lo, hx1Hi⟩
                      | succ r => exact False.elim (Nat.not_lt_of_ge hr (Nat.lt_of_lt_of_le (by decide : 5 < 6) (Nat.le_add_left 6 r)))
          | true =>
            have hNotEq3 : ∀ v, v ≠ 3 → ∀ d, d ∈ D → v ≠ d := by
              intro v hv
              cases D with
              | nil => exact False.elim (Bool.noConfusion hm3)
              | cons a as =>
                cases as with
                | cons _ _ => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hLen))
                | nil =>
                  unfold listMemNat at hm3
                  have ha3 : a = 3 := by
                    cases h3 : decide (3 = a) with
                    | true => exact (of_decide_eq_true h3).symm
                    | false => rw [h3] at hm3; exact False.elim (Bool.noConfusion hm3)
                  intro d md
                  cases md with
                  | head => rw [ha3]; exact hv
                  | tail _ h => cases h
            refine ⟨fun r => decide (4 ≤ r), 2, 4, hNotEq3 2 (by decide), hNotEq3 4 (by decide),
              fun r hr hMsg _ => ?_⟩
            have hrGt : ¬ r ≤ 2 := fun h => by
              dsimp only [msg] at hMsg; rw [if_pos h] at hMsg; exact Nat.noConfusion hMsg
            cases r with
            | zero => exact False.elim (hrGt (Nat.zero_le 2))
            | succ r => cases r with
              | zero => exact False.elim (hrGt (by decide))
              | succ r => cases r with
                | zero => exact False.elim (hrGt (Nat.le_refl 2))
                | succ r => cases r with
                  | zero => exact ⟨Nat.le_refl 2, Nat.le_succ 2⟩
                  | succ r => cases r with
                    | zero => exact ⟨Nat.le_succ 3, Nat.le_refl 4⟩
                    | succ r => cases r with
                      | zero => exact ⟨Nat.le_refl 4, Nat.le_succ 4⟩
                      | succ r => exact False.elim (Nat.not_lt_of_ge hr (Nat.lt_of_lt_of_le (by decide : 5 < 6) (Nat.le_add_left 6 r)))
        | succ z => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 z) hz)

end Planning

end Dao.Alignment.Theory.MultiSeasonRegen
