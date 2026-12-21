import Dao.Core.Meta
import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Dissipation.Deadlines

set_option genInjectivity false

/-!
# Multi-Season Regeneration (`Q6` *「山川生息之时」* & Two-Bay Fishery) (`Dao.Alignment.Theory.MultiSeasonRegen`)

Strictly zero-axiom (`#[]`, `Init` + `Dao.Core.*` ONLY, zero Mathlib) formalization of the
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
  (see `DE-20` in `history/archaeology/ledgers/dead-ends-and-retractions.zh.md`), or empirical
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

end Planning

end Dao.Alignment.Theory.MultiSeasonRegen
