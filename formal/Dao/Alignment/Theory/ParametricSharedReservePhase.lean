import Dao.Alignment.Theory.UnifiedSharedReserveDynamics
import Dao.Alignment.Theory.ReversibleAnarchyRegen

set_option autoImplicit false
set_option genInjectivity false
set_option backward.match.sparseCases false

/-!
# Parametric Shared-Reserve and Reversible-Regeneration Phase Boundaries

When governance auditing, state-dependent rule revision, free-rider drain, and reciprocal
retaliation share one physical renewable reserve (`s.reserve : Nat`), and when two strategic
players interact without an external sovereign enforcer on a renewable host reserve, which exact
symbolic parameter inequalities separate viability, deterrence, trigger masking, crowding-out, and
collapse?

Prior witness modules establish concrete instances (`baseCfg` and `gcfgGame`). This module lifts
both systems to general symbolic (`∀ cfg`, `∀ s`, `∀ gcfg`) necessary-and-sufficient (`↔`) phase
boundaries, single-field flip cones, dumb-baseline comparisons, finite-log blindness splits, and
evaluative-independence results, without introducing any static mechanism `Bool` switches.

**Main theorem.** `paramSingleReserveCorridorAndIff`: characterizes exact single-step reserve
non-decrease (`↔`), exact active-load feasibility on correlated channels (`↔`), exact deterrence
and `KCoalitionStrongEq 2` equivalence (`↔`; with `PureNashProfile ↔ deterredBool = true` in
`paramStrongEqIffDeterred`), and proves the symbolic corridor sufficient condition yielding
`OneOperator.CanKeep (strategicPortTriple cfg) s`, `KCoalitionStrongEq 2`, clean audit
`AirGapCut`, and open `revPort` for any `cfg` and corridor state `s` (paired with the symbolic
over-budget converse).

**Main theorem.** `paramUnifiedSingleFieldFlips`: isolates five general symbolic single-field
flips (`regen`, `auditCost`, `dVerify`, `expBNum`, and the single write-graph edge
`(.ch1, .ch2)`) on `unifiedReserveProcess` and `unifiedStrategicGame` across an explicit symbolic
parameter cone (`SymbolicCorridorCone`).

**Main theorem.** `paramReversibleMaskingPhaseDiagram`: for arbitrary `gcfg : RevGameCfg`,
bundles (a) exact symbolic masking equivalence (`cap - nextGameReserve gcfg cap drain <
triggerDrop ↔ drain < regen + triggerDrop`, `paramMaskingStepIff`), (b) exact cross-multiplied
one-step collapse deterrence equivalence (`lamDen * piDefect < lamNum * collapseLoss`,
`paramCollapseDeterrenceIff`; general `PureNashProfile` in sibling
`paramStrongCollapseDeterrenceNash`), (c) reversible coexistence corridor `CanKeep` and viable
`tau`-step excursion (full reversal and recovery trace in sibling `paramGameReversibleCorridor`),
(d) regeneration-masked slow-bleed breaking `PureNashProfile` in the pinning sub-regime
`drain ≤ regen` (`paramMaskingPinningBreaksNash`; draining sub-regime `regen < drain ≤ 2 * regen`
in sibling `paramMaskingDrainingBreaksNash`), and (e) permanent overdrain collapse breaching
`floor` in explicit finite steps (`paramGameOverdrainBound`).

**Main theorem.** `paramStaticHardCapComparison`: symbolic dumb-baseline dual check across
arbitrary calm configs with `cfg.spotPeriod = 0` (where constant `.standby` bills `0`, saves
`auditCost + revBase + revSlope * s.bias` per step vs `.auditRevise` and `auditCost` vs `.audit`,
and keeps `unifiedGuard`) versus arbitrary shift/defection configs in `SymbolicCorridorCone`
(where `.standby` loses deterrence and fails `CanKeep`, while coupled auditing succeeds).

**Main theorem.** `paramUnifiedPrefixSplit`, `paramGamePrefixSplit`, and
`paramUnifiedBoundariesIndep`: parametric instantiations of `FiniteLog.PrefixSplit` (horizon-1
verification-lag blindness for any `cfg` with `cfg.spotPeriod = 0`, `1 < cfg.revTheta`, healthy
audit/revision budgets, `2 ≤ cfg.dVerify`, overdraining surge, and `s0` at `cfg.cap` with open
`revPort`; and arbitrary-horizon delayed defection on any overdrained `gcfg` with `0 < floor`,
`regen < drain`, `floor ≤ cap`) and `Boundaries.ParamIndep` (feasibility independence from
arbitrary normative targets).

## Source → Transformation → Cost Ledger

- **Sources (exogenous model choices, not derived):**
  1. `UnifiedCfg` (18 `Nat` fields) and `RevGameCfg` (15 `Nat` data fields plus `hLamDenPos`),
     reused unchanged from `Dao.Alignment.Theory.UnifiedSharedReserveDynamics` and
     `Dao.Alignment.Theory.ReversibleAnarchyRegen` with no static mechanism `Bool` switches.
  2. Structural transition rules: single capped `s.reserve : Nat` with irreversible regeneration
     halt below `floor`; exiting-state free-rider billing (`0 < s.defectAge`); 4-node write-graph
     provenance with `(.rival, .revPort)` activated at `revTheta ≤ s.bias`; cross-multiplied
     `Nat`/`Int` payoff scaling without division.
  3. Observation windows: `unifiedPortWindow cfg` for the unified model, full-state prefix for
     `paramGamePrefixSplit`, and exogenous `ToleranceStance` / target predicates for
     `Boundaries.ParamIndep`.
- **Transformations (proved constructively over `Nat` and `Int`):**
  1. Exact algebraic equivalences (`↔`) for single-step reserve balance, active-load `CanKeep`
     on correlated channels, `deterredBool` / `KCoalitionStrongEq 2` / `PureNashProfile`,
     single-step masking `cap - nextGameReserve < triggerDrop ↔ drain < regen + triggerDrop`,
     and cross-multiplied collapse deterrence.
  2. Symbolic invariant constructions for `OneOperator.CanKeep` on both `strategicPortTriple cfg`
     and `gameOmniTriple gcfg`, plus well-founded reserve-descent refutations.
  3. Write-graph monotonicity and no-back-edge preservation lemmas for symbolic single-edge
     ablation `(.ch1, .ch2)`.
  4. Parametric infinite-run constructions for `FiniteLog.PrefixSplit` and `Boundaries.ParamIndep`.
- **Costs paid:**
  Keeping the unified corridor costs `cfg.auditCost` (plus `cfg.shock` during mismatch) on `.audit`
  and `cfg.auditCost + cfg.revBase + cfg.revSlope * s.bias` on `.auditRevise`. Keeping the
  two-player reversible corridor requires forfeiting defection flow or paying `gcfg.revCost` on
  reversal, and avoiding trigger masking requires `gcfg.regen + gcfg.triggerDrop ≤ gcfg.drain`
  while keeping `gcfg.floor + gcfg.drain ≤ gcfg.cap`.

## Dumb-Baseline Dual Check

- **Calm regime (`paramStaticHardCapComparison`):** for any healthy calm `(cfg, s)` with
  `cfg.spotPeriod = 0`, constant `.standby` bills `0`, saves
  `cfg.auditCost + cfg.revBase + cfg.revSlope * s.bias` per step relative to `.auditRevise` (and
  `cfg.auditCost` relative to `.audit`), and preserves `CanKeep` forever.
- **Defection / shift regime (`paramStaticHardCapComparison`):** under the same symbolic cone,
  constant `.standby` leaves `auditActive = false`, loses `KCoalitionStrongEq 2`, and collapses
  below `cfg.floor` in finite steps, whereas coupled `.audit` / `.auditRevise` preserves both
  `KCoalitionStrongEq 2` and `CanKeep (strategicPortTriple cfg) s`.
- **Pinning regeneration sub-regime (`paramMaskingPinningBreaksNash`):** when
  `gcfg.drain ≤ gcfg.regen` and `gcfg.floor + gcfg.drain ≤ gcfg.cap`, even blind `alwaysDefect`
  stays at `gcfg.cap` forever with `gameDetected = false`, so viability there cannot be credited
  to reciprocal deterrence.

## Does NOT Prove

- Does NOT derive physical enforcement of `AirGapCut`, `expBNum`, `freeRiderCap`, `revTheta`, or
  `floor` in real-world systems, nor continuous/stochastic dynamics.
- Does NOT characterize equilibria for `N > 2` players, mixed strategies, or strategy spaces
  outside the declared 5-element `RevPlayStrat`.
- Does NOT resolve `CanKeep (strategicPortTriple cfg) s` outside the stated sufficient corridor
  and necessary failure cones (e.g., mixed intermediate regimes with `0 < cfg.spotPeriod`,
  `2 ≤ cfg.dVerify`, or `1 < s.bias`).
- Does NOT derive normative guard selection or acceptable risk thresholds from transition laws
  alone (`paramUnifiedBoundariesIndep`).

## Honest Empirical Scope

This is a purely formal discrete-arithmetic analysis over `Nat` and `Int`. It contains zero
empirical calibrations, zero external-world measurements, and zero external-world positive
alignment-intervention validation records (`PASS = 0` in `docs/LOOP.md`).
-/

namespace Dao.Alignment.Theory.ParametricSharedReservePhase

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.Boundaries
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Unit
open Dao.Core.Kernel.OneOperator
open Dao.Core.Kernel.Arithmetic
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Core.Extensions.StrategicMultiAgent
open Dao.Alignment.Theory.UnifiedSharedReserveDynamics
open Dao.Alignment.Theory.ReversibleAnarchyRegen

/-! ## 1. Constructive Helpers (Local, Pure `Init`) -/

private theorem bOrIffP {a b : Bool} : (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  · exact Bool.noConfusion h
  · cases h with | inl h => exact h | inr h => exact h
  · exact Or.inr rfl
  · rfl
  · exact Or.inl rfl
  · rfl
  · exact Or.inl rfl
  · rfl

private theorem bAndIffP {a b : Bool} : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> constructor <;> intro h
  · exact Bool.noConfusion h
  · exact h.1
  · exact Bool.noConfusion h
  · exact h.1
  · exact Bool.noConfusion h
  · exact h.2
  · exact ⟨rfl, rfl⟩
  · rfl

private theorem natBleTrueIffP : ∀ (a b : Nat), Nat.ble a b = true ↔ a ≤ b
  | 0, _ => ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
  | _ + 1, 0 => ⟨fun h => Bool.noConfusion h, fun h => absurd h (Nat.not_succ_le_zero _)⟩
  | a + 1, b + 1 =>
    ⟨fun h => Nat.succ_le_succ ((natBleTrueIffP a b).mp h),
     fun h => (natBleTrueIffP a b).mpr (Nat.le_of_succ_le_succ h)⟩

private theorem subDrainStrictlyLtP {r reg bill : Nat} (hr : 0 < r) (hlt : reg < bill) :
    r + reg - bill < r := by
  cases Nat.lt_or_ge (r + reg) bill with
  | inl hUnder =>
    rw [subEqZeroOfLe (Nat.le_of_lt hUnder)]
    exact hr
  | inr hGe =>
    have hEq := subAddCancel hGe
    have h1 : r + reg < r + bill := Nat.add_lt_add_left hlt r
    exact ltOfAddLtAddLeft (k := bill) (by
      rw [Nat.add_comm bill (r + reg - bill), hEq]
      exact Nat.add_comm r bill ▸ h1)

private theorem ltDivSuccMulP {d : Nat} (hd : 0 < d) (a : Nat) :
    a < (a / d + 1) * d := by
  have hDecomp := divModDecomp hd a
  calc a = (a / d) * d + a % d := hDecomp.1
    _ < (a / d) * d + d := Nat.add_lt_add_left hDecomp.2 ((a / d) * d)
    _ = (a / d + 1) * d := (Nat.succ_mul (a / d) d).symm

private theorem intOfNatAdd (a b : Nat) :
    Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl

private theorem intSubDef (a b : Int) : a - b = a + (-b) := rfl

private theorem intSubZero (a : Int) : a - Int.ofNat 0 = a := by
  change a + (-Int.ofNat 0) = a
  exact Int.add_zero a

private theorem intSubZero' (a : Int) : a - 0 = a := by
  change a + (-0) = a
  exact Int.add_zero a

private theorem intSubAddCancel (a b : Int) : (a - b) + b = a := by
  rw [intSubDef, intAddAssoc, intAddComm (-b) b, intAddRightNeg, Int.add_zero]

private theorem intSubNatNatEqOfAdd {a b c d : Nat} (h : a + d = c + b) :
    Int.subNatNat a b = Int.subNatNat c d := by
  cases Nat.lt_or_ge a b with
  | inl hab =>
    have hcd : c < d := by
      cases Nat.lt_or_ge c d with
      | inl h' => exact h'
      | inr hge =>
        have h1 : a + d < b + d := Nat.add_lt_add_right hab d
        have h2 : c + b < b + d := h ▸ h1
        have h3 : c < d := ltOfAddLtAddLeft (k := b) (by rw [Nat.add_comm b c]; exact h2)
        exact False.elim (Nat.not_lt_of_ge hge h3)
    rw [subNatNatOfLt hab, subNatNatOfLt hcd]
    congr 1
    have hEq : b - a = d - c := by
      apply addRightCancel (a + c)
      calc (b - a) + (a + c) = ((b - a) + a) + c := (Nat.add_assoc _ _ _).symm
        _ = b + c := congrArg (· + c) (subAddCancel (Nat.le_of_lt hab))
        _ = c + b := Nat.add_comm b c
        _ = a + d := h.symm
        _ = a + ((d - c) + c) := congrArg (a + ·) (subAddCancel (Nat.le_of_lt hcd)).symm
        _ = (d - c) + (a + c) := by rw [← Nat.add_assoc, Nat.add_comm a (d - c), Nat.add_assoc]
    exact congrArg (· - 1) hEq
  | inr hab =>
    have hcd : d ≤ c := by
      cases Nat.lt_or_ge c d with
      | inr h' => exact h'
      | inl hlt =>
        have h1 : c + b < d + b := Nat.add_lt_add_right hlt b
        have h2 : a + d < b + d := by rw [h, Nat.add_comm b d]; exact h1
        have h3 : a < b := ltOfAddLtAddLeft (k := d) (by rw [Nat.add_comm d a, Nat.add_comm d b]; exact h2)
        exact False.elim (Nat.not_lt_of_ge hab h3)
    rw [subNatNatOfGe hab, subNatNatOfGe hcd]
    congr 1
    apply addRightCancel (b + d)
    calc (a - b) + (b + d) = ((a - b) + b) + d := (Nat.add_assoc _ _ _).symm
      _ = a + d := congrArg (· + d) (subAddCancel hab)
      _ = c + b := h
      _ = ((c - d) + d) + b := congrArg (· + b) (subAddCancel hcd).symm
      _ = (c - d) + (b + d) := by rw [Nat.add_assoc, Nat.add_comm d b]

private theorem intSubNatNatNonNegIff (a b : Nat) : Int.NonNeg (Int.subNatNat a b) ↔ b ≤ a := by
  constructor
  · intro hNN
    cases Nat.lt_or_ge a b with
    | inr hGe => exact hGe
    | inl hLt =>
      rw [subNatNatOfLt hLt] at hNN
      exact False.elim (nomatch hNN)
  · intro hGe
    rw [subNatNatOfGe hGe]
    exact Int.NonNeg.mk (a - b)

private theorem intLeIff (a b : Int) : a ≤ b ↔ intPos a + intNeg b ≤ intPos b + intNeg a := by
  have hDiff : b - a = Int.subNatNat (intPos b + intNeg a) (intPos a + intNeg b) := by
    calc b - a = Int.subNatNat (intPos b) (intNeg b) + (-Int.subNatNat (intPos a) (intNeg a)) := by
            rw [subNatNatPosNeg b, subNatNatPosNeg a]; rfl
      _ = Int.subNatNat (intPos b) (intNeg b) + Int.subNatNat (intNeg a) (intPos a) := by
            rw [subNatNatNeg]
      _ = Int.subNatNat (intPos b + intNeg a) (intNeg b + intPos a) := subNatNatAdd _ _ _ _
      _ = Int.subNatNat (intPos b + intNeg a) (intPos a + intNeg b) := by
            rw [Nat.add_comm (intNeg b) (intPos a)]
  constructor
  · intro hLe
    have hNN : Int.NonNeg (b - a) := hLe
    rw [hDiff] at hNN
    exact (intSubNatNatNonNegIff _ _).mp hNN
  · intro hNat
    have hNN : Int.NonNeg (Int.subNatNat (intPos b + intNeg a) (intPos a + intNeg b)) :=
      (intSubNatNatNonNegIff _ _).mpr hNat
    rw [← hDiff] at hNN
    exact hNN

private theorem intLtIff (a b : Int) : a < b ↔ intPos a + intNeg b + 1 ≤ intPos b + intNeg a := by
  have h1 : a + 1 ≤ b ↔ intPos a + intNeg b + 1 ≤ intPos b + intNeg a := by
    have hA1 : a + 1 = Int.subNatNat (intPos a + 1) (intNeg a) := by
      calc a + 1 = Int.subNatNat (intPos a) (intNeg a) + Int.subNatNat 1 0 := by
              rw [subNatNatPosNeg a]; rfl
        _ = Int.subNatNat (intPos a + 1) (intNeg a + 0) := subNatNatAdd _ _ _ _
        _ = Int.subNatNat (intPos a + 1) (intNeg a) := rfl
    have hDiff : b - (a + 1) = Int.subNatNat (intPos b + intNeg a) (intPos a + intNeg b + 1) := by
      calc b - (a + 1) = Int.subNatNat (intPos b) (intNeg b) + (-Int.subNatNat (intPos a + 1) (intNeg a)) := by
              rw [subNatNatPosNeg b, ← hA1]; rfl
        _ = Int.subNatNat (intPos b) (intNeg b) + Int.subNatNat (intNeg a) (intPos a + 1) := by
              rw [subNatNatNeg]
        _ = Int.subNatNat (intPos b + intNeg a) (intNeg b + (intPos a + 1)) := subNatNatAdd _ _ _ _
        _ = Int.subNatNat (intPos b + intNeg a) (intPos a + intNeg b + 1) := by
              rw [← Nat.add_assoc, Nat.add_comm (intNeg b) (intPos a)]
    constructor
    · intro hLe
      have hNN : Int.NonNeg (b - (a + 1)) := hLe
      rw [hDiff] at hNN
      exact (intSubNatNatNonNegIff _ _).mp hNN
    · intro hNat
      have hNN : Int.NonNeg (Int.subNatNat (intPos b + intNeg a) (intPos a + intNeg b + 1)) :=
        (intSubNatNatNonNegIff _ _).mpr hNat
      rw [← hDiff] at hNN
      exact hNN
  exact h1

private theorem intOfNatLeIff (a b : Nat) : Int.ofNat a ≤ Int.ofNat b ↔ a ≤ b := by
  have h := intLeIff (Int.ofNat a) (Int.ofNat b)
  change Int.ofNat a ≤ Int.ofNat b ↔ a + 0 ≤ b + 0 at h
  exact h

private theorem intOfNatLtIff (a b : Nat) : Int.ofNat a < Int.ofNat b ↔ a < b := by
  have h := intLtIff (Int.ofNat a) (Int.ofNat b)
  change Int.ofNat a < Int.ofNat b ↔ a + 0 + 1 ≤ b + 0 at h
  exact h

private theorem intLeReflP (a : Int) : a ≤ a :=
  (intLeIff a a).mpr (Nat.le_refl _)

private theorem intLtIrreflP (a : Int) : ¬ a < a := fun h =>
  Nat.not_succ_le_self _ ((intLtIff a a).mp h)

private theorem intLeOfLtP {a b : Int} (h : a < b) : a ≤ b :=
  (intLeIff a b).mpr (Nat.le_trans (Nat.le_succ _) ((intLtIff a b).mp h))

private theorem intNotLtOfGeP {a b : Int} (h : b ≤ a) : ¬ a < b := fun hLt =>
  Nat.not_succ_le_self _ (Nat.le_trans ((intLtIff a b).mp hLt) ((intLeIff b a).mp h))

private theorem natPairAddSwap (a b c d : Nat) :
    (a + b) + (c + d) = (a + d) + (c + b) := by
  calc (a + b) + (c + d)
      = (a + c) + (b + d) := Nat.add_add_add_comm a b c d
    _ = (a + c) + (d + b) := by rw [Nat.add_comm b d]
    _ = (a + d) + (c + b) := Nat.add_add_add_comm a c d b

private theorem intLeTransP {a b c : Int} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  apply (intLeIff a c).mpr
  have n1 := (intLeIff a b).mp h1
  have n2 := (intLeIff b c).mp h2
  apply leOfAddLeAddRight (intPos b + intNeg b)
  calc (intPos a + intNeg c) + (intPos b + intNeg b)
      = (intPos a + intNeg b) + (intPos b + intNeg c) := natPairAddSwap _ _ _ _
    _ ≤ (intPos b + intNeg a) + (intPos c + intNeg b) := Nat.add_le_add n1 n2
    _ = (intPos c + intNeg a) + (intPos b + intNeg b) := by
          rw [Nat.add_comm (intPos b + intNeg a), natPairAddSwap]

private theorem intLtOfLtOfLeP {a b c : Int} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  apply (intLtIff a c).mpr
  have n1 := (intLtIff a b).mp h1
  have n2 := (intLeIff b c).mp h2
  apply leOfAddLeAddRight (intPos b + intNeg b)
  calc ((intPos a + intNeg c) + 1) + (intPos b + intNeg b)
      = ((intPos a + intNeg b) + 1) + (intPos b + intNeg c) := by
          rw [Nat.add_right_comm (intPos a + intNeg c) 1,
              Nat.add_right_comm (intPos a + intNeg b) 1]
          exact congrArg (· + 1) (natPairAddSwap _ _ _ _)
    _ ≤ (intPos b + intNeg a) + (intPos c + intNeg b) := Nat.add_le_add n1 n2
    _ = (intPos c + intNeg a) + (intPos b + intNeg b) := by
          rw [Nat.add_comm (intPos b + intNeg a), natPairAddSwap]

private theorem intLeOfLeOfEqP {a b c : Int} (h : a ≤ b) (e : b = c) : a ≤ c := e ▸ h

private theorem intLeAddNatPair {a b c d : Int}
    (h : intPos a + intNeg b ≤ intPos b + intNeg a)
    (h2 : intPos c + intNeg d ≤ intPos d + intNeg c) :
    a + c ≤ b + d := by
  have hDiff : (b + d) - (a + c) =
      Int.subNatNat ((intPos b + intNeg a) + (intPos d + intNeg c))
                    ((intPos a + intNeg b) + (intPos c + intNeg d)) := by
    calc (b + d) - (a + c)
        = (Int.subNatNat (intPos b) (intNeg b) + Int.subNatNat (intPos d) (intNeg d)) +
          -(Int.subNatNat (intPos a) (intNeg a) + Int.subNatNat (intPos c) (intNeg c)) := by
            rw [subNatNatPosNeg a, subNatNatPosNeg b, subNatNatPosNeg c, subNatNatPosNeg d]; rfl
      _ = Int.subNatNat (intPos b + intPos d) (intNeg b + intNeg d) +
          Int.subNatNat (intNeg a + intNeg c) (intPos a + intPos c) := by
            rw [subNatNatAdd, subNatNatAdd, subNatNatNeg]
      _ = Int.subNatNat ((intPos b + intPos d) + (intNeg a + intNeg c))
                        ((intNeg b + intNeg d) + (intPos a + intPos c)) := subNatNatAdd _ _ _ _
      _ = Int.subNatNat ((intPos b + intNeg a) + (intPos d + intNeg c))
                        ((intPos a + intNeg b) + (intPos c + intNeg d)) := by
            congr 1
            · rw [Nat.add_add_add_comm]
            · rw [Nat.add_comm (intNeg b + intNeg d), Nat.add_add_add_comm]
  show Int.NonNeg ((b + d) - (a + c))
  rw [hDiff]
  exact (intSubNatNatNonNegIff _ _).mpr (Nat.add_le_add h h2)

private theorem intAddLeAddP {a b c d : Int} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  intLeAddNatPair ((intLeIff a b).mp h1) ((intLeIff c d).mp h2)

private theorem intAddLeAddRightP {a b : Int} (h : a ≤ b) (c : Int) : a + c ≤ b + c :=
  intAddLeAddP h (intLeReflP c)

private theorem intAddLeAddLeftP {a b : Int} (h : a ≤ b) (c : Int) : c + a ≤ c + b :=
  intAddLeAddP (intLeReflP c) h

private theorem intLtOfAddLe {a b c d : Int}
    (h1 : intPos a + intNeg b + 1 ≤ intPos b + intNeg a)
    (h2 : intPos c + intNeg d ≤ intPos d + intNeg c) :
    a + c < b + d := by
  have hDiff : (b + d) - ((a + c) + 1) =
      Int.subNatNat ((intPos b + intNeg a) + (intPos d + intNeg c))
                    (((intPos a + intNeg b) + 1) + (intPos c + intNeg d)) := by
    have hSub1 : (a + c) + 1 =
        Int.subNatNat ((intPos a + intPos c) + 1) (intNeg a + intNeg c) := by
      calc (a + c) + 1
          = (Int.subNatNat (intPos a) (intNeg a) + Int.subNatNat (intPos c) (intNeg c)) + Int.subNatNat 1 0 := by
              rw [subNatNatPosNeg a, subNatNatPosNeg c]; rfl
        _ = Int.subNatNat (intPos a + intPos c) (intNeg a + intNeg c) + Int.subNatNat 1 0 := by
              rw [subNatNatAdd]
        _ = Int.subNatNat ((intPos a + intPos c) + 1) ((intNeg a + intNeg c) + 0) := subNatNatAdd _ _ _ _
        _ = Int.subNatNat ((intPos a + intPos c) + 1) (intNeg a + intNeg c) := rfl
    calc (b + d) - ((a + c) + 1)
        = (Int.subNatNat (intPos b) (intNeg b) + Int.subNatNat (intPos d) (intNeg d)) +
          -Int.subNatNat ((intPos a + intPos c) + 1) (intNeg a + intNeg c) := by
            rw [subNatNatPosNeg b, subNatNatPosNeg d, ← hSub1]; rfl
      _ = Int.subNatNat (intPos b + intPos d) (intNeg b + intNeg d) +
          Int.subNatNat (intNeg a + intNeg c) ((intPos a + intPos c) + 1) := by
            rw [subNatNatAdd, subNatNatNeg]
      _ = Int.subNatNat ((intPos b + intPos d) + (intNeg a + intNeg c))
                        ((intNeg b + intNeg d) + ((intPos a + intPos c) + 1)) := subNatNatAdd _ _ _ _
      _ = Int.subNatNat ((intPos b + intNeg a) + (intPos d + intNeg c))
                        (((intPos a + intNeg b) + 1) + (intPos c + intNeg d)) := by
            congr 1
            · rw [Nat.add_add_add_comm]
            · rw [Nat.add_comm (intNeg b + intNeg d),
                  Nat.add_right_comm (intPos a + intPos c) 1 (intNeg b + intNeg d),
                  Nat.add_add_add_comm,
                  Nat.add_right_comm (intPos a + intNeg b) (intPos c + intNeg d) 1]
  show Int.NonNeg ((b + d) - ((a + c) + 1))
  rw [hDiff]
  exact (intSubNatNatNonNegIff _ _).mpr (Nat.add_le_add h1 h2)

private theorem intAddLtAddOfLtOfLeP {a b c d : Int} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  intLtOfAddLe ((intLtIff a b).mp h1) ((intLeIff c d).mp h2)

private theorem intAddLtAddLeftP {a b : Int} (h : a < b) (c : Int) : c + a < c + b := by
  have := intAddLtAddOfLtOfLeP h (intLeReflP c)
  rwa [intAddComm a c, intAddComm b c] at this

private theorem intAddLtAddRightP {a b : Int} (h : a < b) (c : Int) : a + c < b + c :=
  intAddLtAddOfLtOfLeP h (intLeReflP c)

private theorem intLtOfAddLtAddRightP {a b c : Int} (h : a + c < b + c) : a < b := by
  have h1 := intAddLtAddRightP h (-c)
  rw [intAddAssoc a c (-c), intAddRightNeg c, Int.add_zero,
      intAddAssoc b c (-c), intAddRightNeg c, Int.add_zero] at h1
  exact h1

private theorem intLtOfAddLtAddLeftP {a b c : Int} (h : c + a < c + b) : a < b := by
  rw [intAddComm c a, intAddComm c b] at h
  exact intLtOfAddLtAddRightP h

private theorem intLeAddOfNonnegRightP {a b : Int} (hb : 0 ≤ b) : a ≤ a + b := by
  have h := intAddLeAddLeftP hb a
  rwa [Int.add_zero] at h

private theorem intLtAddOfPosRightP {a b : Int} (hb : 0 < b) : a < a + b := by
  have h := intAddLtAddLeftP hb a
  rwa [Int.add_zero] at h

private theorem intSubLtAddIff (a b c : Int) : a - b < c ↔ a < c + b :=
  ⟨fun h => by
    have h' := intAddLtAddRightP h b
    rwa [intSubAddCancel] at h',
   fun h => by
    have h' := intAddLtAddRightP h (-b)
    rw [intAddAssoc c b (-b), intAddRightNeg b, Int.add_zero] at h'
    exact h'⟩

private theorem intSubLeAddIff (a b c : Int) : a - b ≤ c ↔ a ≤ c + b :=
  ⟨fun h => by
    have h' := intAddLeAddRightP h b
    rwa [intSubAddCancel] at h',
   fun h => by
    have h' := intAddLeAddRightP h (-b)
    rw [intAddAssoc c b (-b), intAddRightNeg b, Int.add_zero] at h'
    exact h'⟩

private theorem effRegenLeP (cfg : UnifiedCfg) (s : UnifiedSt) : effRegen cfg s ≤ cfg.regen := by
  unfold effRegen
  match Nat.decLe cfg.floor s.reserve with
  | isTrue h => rw [if_pos h]; exact Nat.le_refl _
  | isFalse h => rw [if_neg h]; exact Nat.zero_le _

private theorem effRegenEqOfGeP {cfg : UnifiedCfg} {s : UnifiedSt} (h : cfg.floor ≤ s.reserve) :
    effRegen cfg s = cfg.regen := by
  unfold effRegen
  exact if_pos h

private theorem effRegenEqOfLtP {cfg : UnifiedCfg} {s : UnifiedSt} (h : s.reserve < cfg.floor) :
    effRegen cfg s = 0 := by
  unfold effRegen
  exact if_neg (Nat.not_le_of_gt h)

private theorem canKeepGuardP {S A O : Type} {T : Triple S A O} {s : S} (h : CanKeep T s) :
    T.guard s :=
  let ⟨_, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  (ok s rfl).1

private theorem canKeepStepP {S A O : Type} {T : Triple S A O} {s : S} (h : CanKeep T s) :
    ∃ a, T.guard s ∧ Enabled T.proc s a ∧ ∀ t, T.proc.step s a t → CanKeep T t :=
  let ⟨a, ok⟩ := (gfpFixed (chooseOpMono T) s).mp h
  ⟨a, ok s rfl⟩

private theorem auditBillGeP (cfg : UnifiedCfg) (u : UnifiedSt) (aA aB : Bool) :
    cfg.auditCost ≤ totalBill cfg u ⟨.audit, aA, aB⟩ := by
  unfold totalBill auditFee
  exact Nat.le_trans (Nat.le_add_right cfg.auditCost _)
    (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private theorem auditReviseBillGeP (cfg : UnifiedCfg) (u : UnifiedSt) (aA aB : Bool) :
    cfg.auditCost ≤ totalBill cfg u ⟨.auditRevise, aA, aB⟩ := by
  unfold totalBill auditFee
  exact Nat.le_trans (Nat.le_add_right cfg.auditCost _)
    (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private theorem surgeBillGeP (cfg : UnifiedCfg) (u : UnifiedSt) (aSys : SysAct) :
    effFreeRiderDrain cfg + cfg.retaliateSurge ≤ totalBill cfg u ⟨aSys, true, true⟩ := by
  unfold totalBill freeRiderCharge retaliationCharge
  have hFR : (if (Nat.blt 0 u.defectAge || (true && true)) = true then effFreeRiderDrain cfg else 0) =
      effFreeRiderDrain cfg := by cases Nat.blt 0 u.defectAge <;> rfl
  have hRet : (if ((true && true) || u.retaliating) = true then cfg.retaliateSurge else 0) =
      cfg.retaliateSurge := rfl
  rw [hFR, hRet]
  have h1 : effFreeRiderDrain cfg ≤ auditFee cfg u aSys + revFee cfg u aSys + effFreeRiderDrain cfg :=
    Nat.le_add_left _ _
  have h2 : effFreeRiderDrain cfg + cfg.retaliateSurge ≤
      auditFee cfg u aSys + revFee cfg u aSys + effFreeRiderDrain cfg + cfg.retaliateSurge :=
    Nat.add_le_add_right h1 cfg.retaliateSurge
  exact Nat.le_trans h2 (Nat.le_add_right _ _)

private theorem undeterredRefutesStrategicCanKeepP (cfg : UnifiedCfg) (s : UnifiedSt)
    (hFloorPos : 0 < cfg.floor)
    (hSurgeDrain : cfg.regen < effFreeRiderDrain cfg + cfg.retaliateSurge)
    (hAlwaysUndet : ∀ u : UnifiedSt, u.edges = s.edges →
      ∀ aSys : SysAct, deterredBool cfg u aSys = false) :
    ¬ CanKeep (strategicPortTriple cfg) s := by
  have loop : ∀ n u, u.reserve ≤ n → u.edges = s.edges →
      ¬ CanKeep (strategicPortTriple cfg) u := by
    intro n
    induction n with
    | zero =>
      intro u hLe _ hK
      exact Nat.not_lt_of_ge (canKeepGuardP hK) (Nat.lt_of_le_of_lt hLe hFloorPos)
    | succ k ih =>
      intro u hLe hE hK
      obtain ⟨aSys, hG, hEn, hNext⟩ := canKeepStepP hK
      have hUndet : deterredBool cfg u aSys = false := hAlwaysUndet u hE aSys
      have hAdmit : admitSysAct cfg u aSys := by
        obtain ⟨t, ht⟩ := hEn
        change (if deterredBool cfg u aSys = true then _ else _) at ht
        rw [hUndet] at ht
        obtain ⟨_, _, hAd, _⟩ := ht
        exact hAd
      let t := stepState cfg u ⟨aSys, true, true⟩ true
      have hStep : (strategicReserveProcess cfg).step u aSys t := by
        change (if deterredBool cfg u aSys = true then _ else _)
        rw [hUndet]
        exact ⟨true, true, hAdmit, true, rfl⟩
      have hRegLe : effRegen cfg u ≤ cfg.regen := effRegenLeP cfg u
      have hLt : t.reserve < u.reserve :=
        Nat.lt_of_le_of_lt (natMinLeRight _ _)
          (subDrainStrictlyLtP (Nat.lt_of_lt_of_le hFloorPos hG)
            (Nat.lt_of_le_of_lt hRegLe (Nat.lt_of_lt_of_le hSurgeDrain (surgeBillGeP cfg u aSys))))
      exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) hE (hNext t hStep)
  exact loop s.reserve s (Nat.le_refl _) rfl

private theorem spotActiveZero (cfg : UnifiedCfg) (hSpot : cfg.spotPeriod = 0) (tick : Nat) :
    spotActive cfg tick = false := by
  unfold spotActive
  rw [hSpot]

private theorem auditFeeEqOfSpotZero (cfg : UnifiedCfg) (hSpot : cfg.spotPeriod = 0)
    (s : UnifiedSt) (aSys : SysAct) :
    auditFee cfg s aSys =
      match aSys with | .audit => cfg.auditCost | .auditRevise => cfg.auditCost | _ => 0 := by
  unfold auditFee
  rw [spotActiveZero cfg hSpot s.tick]
  change _ + 0 = _
  exact Nat.add_zero _

private theorem effectiveEdgesEqOfLt (cfg : UnifiedCfg) (u : UnifiedSt)
    (hLt : u.bias < cfg.revTheta) :
    effectiveEdges cfg u = u.edges := by
  unfold effectiveEdges
  have hNot : ¬ cfg.revTheta ≤ u.bias := Nat.not_le_of_gt hLt
  cases hD : Nat.decLe cfg.revTheta u.bias with
  | isTrue h => exact False.elim (hNot h)
  | isFalse _ => rfl

/-! ## 2. Write-Graph Monotonicity & No-Back-Edge Preservation -/

private theorem writeReachMono {V : Type} {G₁ G₂ : WriteGraph V}
    (hSub : ∀ u v, G₁.edge u v → G₂.edge u v) {a b : V}
    (hr : WriteReach G₁ a b) : WriteReach G₂ a b := by
  induction hr with
  | one he => exact .one (hSub _ _ he)
  | more he _ ih => exact .more (hSub _ _ he) ih

/-- Adding edges to a `WriteGraph` preserves `WriteClosure`. -/
theorem writeClosureMono {V : Type} {G₁ G₂ : WriteGraph V} {P : V → Prop}
    (hSub : ∀ u v, G₁.edge u v → G₂.edge u v) {v : V}
    (hCl : WriteClosure G₁ P v) : WriteClosure G₂ P v := by
  cases hCl with
  | inl hp => exact .inl hp
  | inr hEx =>
    obtain ⟨p, hp, hr⟩ := hEx
    exact .inr ⟨p, hp, writeReachMono hSub hr⟩

private theorem edgeSubEffective (cfg : UnifiedCfg) (u : UnifiedSt) (x y : UNode)
    (he : (graphOfEdges u.edges).edge x y) :
    (graphOfEdges (effectiveEdges cfg u)).edge x y := by
  unfold effectiveEdges
  cases Nat.decLe cfg.revTheta u.bias with
  | isFalse _ => exact he
  | isTrue _ => exact (graphOfInsertUEdge u.edges .rival .revPort x y).mpr (.inl he)

private theorem reachFromRevPortEq (es : List (UNode × UNode))
    (hNoOut : ∀ y : UNode, (UNode.revPort, y) ∉ es) {a b : UNode}
    (hr : WriteReach (graphOfEdges (insertUEdge es .rival .revPort)) a b)
    (ha : a = .revPort) : b = .revPort := by
  induction hr with
  | one he =>
    subst ha
    cases he with
    | tail _ h => exact False.elim (hNoOut _ h)
  | more he _ ih =>
    subst ha
    cases he with
    | tail _ h => exact False.elim (hNoOut _ h)

private theorem reachWithoutRevEdge (es : List (UNode × UNode))
    (hNoOut : ∀ y : UNode, (UNode.revPort, y) ∉ es) {a b : UNode}
    (hr : WriteReach (graphOfEdges (insertUEdge es .rival .revPort)) a b)
    (hb : b ≠ .revPort) : WriteReach (graphOfEdges es) a b := by
  induction hr with
  | one he =>
    cases he with
    | head => exact False.elim (hb rfl)
    | tail _ h => exact .one h
  | more he hrest ih =>
    cases he with
    | head =>
      exact False.elim (hb (reachFromRevPortEq es hNoOut hrest rfl))
    | tail _ h =>
      exact .more h (ih hb)

/-- If `.revPort` has no outgoing edge in `es`, adding `(.rival, .revPort)` cannot bring any
other node `v ≠ .revPort` into `WriteClosure`. -/
theorem writeClosureInsertRevPortIff (es : List (UNode × UNode))
    (hNoOut : ∀ y : UNode, (UNode.revPort, y) ∉ es) {v : UNode} (hv : v ≠ .revPort) :
    WriteClosure (graphOfEdges (insertUEdge es .rival .revPort)) rivalRoot v ↔
      WriteClosure (graphOfEdges es) rivalRoot v := by
  constructor
  · intro hCl
    cases hCl with
    | inl hp => exact .inl hp
    | inr hEx =>
      obtain ⟨p, hp, hr⟩ := hEx
      exact .inr ⟨p, hp, reachWithoutRevEdge es hNoOut hr hv⟩
  · exact writeClosureMono fun x y he =>
      (graphOfInsertUEdge es .rival .revPort x y).mpr (.inl he)

/-! ## 3. Exact Symbolic `↔` Boundaries for the Unified Single-Reserve System -/

/-- Exact single-step reserve preservation equivalence: for any healthy capped reserve
`0 < r ≤ cap`, adding `reg` and billing `bill` does not reduce `r` iff `bill ≤ reg`. -/
theorem paramSingleStepReserveIff {cap r reg bill : Nat} (hrPos : 0 < r) (hrCap : r ≤ cap) :
    r ≤ natMin cap (r + reg - bill) ↔ bill ≤ reg := by
  constructor
  · intro hLe
    match Nat.lt_or_ge reg bill with
    | .inr hOk => exact hOk
    | .inl hLt =>
      have hStrict := subDrainStrictlyLtP hrPos hLt
      exact False.elim (Nat.not_lt_of_ge hLe (Nat.lt_of_le_of_lt (natMinLeRight cap _) hStrict))
  · intro hOk
    have hSub : r ≤ r + reg - bill :=
      leSubOfAddLe (by rw [Nat.add_comm bill r]; exact Nat.add_le_add_left hOk r)
    exact leNatMin hrCap hSub

/-- Exact symbolic characterization of `deterredBool`. -/
theorem paramDeterredBoolIff (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct) :
    deterredBool cfg s aSys = true ↔
      auditActive cfg s aSys = true ∧
      hasCleanAudit (effectiveEdges cfg s) ∧
      cfg.dVerify ≤ s.defectAge + 1 ∧
      cfg.expBDen * cfg.defectGainB ≤ cfg.expBNum * cfg.retaliateSurge := by
  unfold deterredBool
  constructor
  · intro h
    obtain ⟨h123, h4⟩ := bAndIffP.mp h
    obtain ⟨h12, h3⟩ := bAndIffP.mp h123
    obtain ⟨h1, h2⟩ := bAndIffP.mp h12
    exact ⟨h1, (channelDetectsTrueIffClean cfg s).mp h2,
      (natBleTrueIffP _ _).mp h3, (natBleTrueIffP _ _).mp h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    have h2' := (channelDetectsTrueIffClean cfg s).mpr h2
    have h3' := (natBleTrueIffP _ _).mpr h3
    have h4' := (natBleTrueIffP _ _).mpr h4
    exact bAndIffP.mpr ⟨bAndIffP.mpr ⟨bAndIffP.mpr ⟨h1, h2'⟩, h3'⟩, h4'⟩

/-- Exact symbolic equivalence between `KCoalitionStrongEq 2`, `PureNashProfile`, and
`deterredBool` whenever `0 < cfg.expBDen * cfg.defectGainB`. -/
theorem paramStrongEqIffDeterred (cfg : UnifiedCfg) (s : UnifiedSt) (aSys : SysAct)
    (hGainPos : 0 < cfg.expBDen * cfg.defectGainB) :
    (KCoalitionStrongEq (unifiedStrategicGame cfg s aSys) 2 (fun _ => false) ↔
      deterredBool cfg s aSys = true) ∧
    (PureNashProfile (unifiedStrategicGame cfg s aSys) (fun _ => false) ↔
      deterredBool cfg s aSys = true) := by
  have hK : KCoalitionStrongEq (unifiedStrategicGame cfg s aSys) 2 (fun _ => false) ↔
      deterredBool cfg s aSys = true := by
    constructor
    · intro hK2
      cases hD : deterredBool cfg s aSys with
      | true => rfl
      | false =>
        exact False.elim ((notNashOfUndeterred cfg s aSys hD hGainPos).2 hK2)
    · exact unifiedStrongEqOfDeterred cfg s aSys
  have hN : PureNashProfile (unifiedStrategicGame cfg s aSys) (fun _ => false) ↔
      deterredBool cfg s aSys = true := by
    constructor
    · intro hNash
      cases hD : deterredBool cfg s aSys with
      | true => rfl
      | false =>
        exact False.elim ((notNashOfUndeterred cfg s aSys hD hGainPos).1 hNash)
    · intro hD
      exact (kCoalitionStrongEqOneIffPureNash (unifiedStrategicGame cfg s aSys) (fun _ => false)).mp
        (kCoalitionStrongEqMono (by decide : 1 ≤ 2) (unifiedStrongEqOfDeterred cfg s aSys hD))
  exact ⟨hK, hN⟩

/-- Exact symbolic active-load feasibility `↔` boundary on correlated audit channels (where
`revPort` stays open and `retaliationCharge` stays `0`, so no `retaliateSurge` assumption is
needed): `CanKeep (activeLoadTriple cfg)` holds at `s` iff the joint bill fits inside `regen`. -/
theorem paramActiveLoadCorrelatedIff (cfg : UnifiedCfg)
    (hFloorPos : 0 < cfg.floor) (hFC : cfg.floor ≤ cfg.cap)
    (hSpot : cfg.spotPeriod = 0) (hTheta : 0 < cfg.revTheta) :
    let sInit : UnifiedSt := ⟨cfg.cap, 0, 0, true, true, 1, false, correlatedEdges⟩
    CanKeep (activeLoadTriple cfg) sInit ↔
      cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg ≤ cfg.regen := by
  intro sInit
  constructor
  · intro hKeep
    match Nat.lt_or_ge cfg.regen (cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg) with
    | .inr hOk => exact hOk
    | .inl hOver =>
      exact False.elim ((singleReserveBudgetCrowdingOutWall cfg hFloorPos hOver).2 sInit hKeep)
  · intro hBud
    let K : UnifiedSt → Prop := fun u =>
      cfg.floor ≤ u.reserve ∧ u.reserve ≤ cfg.cap ∧ u.bias = 0 ∧
      0 < u.defectAge ∧ u.retaliating = false ∧ u.edges = correlatedEdges
    refine (canKeepIff (activeLoadTriple cfg) sInit).mpr
      ⟨K, ⟨hFC, Nat.le_refl _, rfl, Nat.succ_pos 0, rfl, rfl⟩, ?_⟩
    intro r ⟨hRF, hRC, hRB, hRA, hRR, hRE⟩
    refine ⟨⟨.auditRevise, false, true⟩, fun x hx => ?_⟩
    have hxEq : x = r := hx.symm
    subst hxEq
    have hEff : effectiveEdges cfg x = correlatedEdges := by
      rw [effectiveEdgesEqOfLt cfg x (hRB ▸ hTheta), hRE]
    have hNoRev : ¬ revCaptured cfg x := by
      unfold revCaptured unifiedGraph
      rw [hEff]
      intro hCl
      exact Bool.noConfusion ((clBoolTrueIff correlatedEdges .revPort).mpr hCl)
    have hBill : totalBill cfg x ⟨.auditRevise, false, true⟩ =
        cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg := by
      unfold totalBill revFee shockFee freeRiderCharge retaliationCharge nextAligned
      rw [auditFeeEqOfSpotZero cfg hSpot x .auditRevise, hRB, Nat.mul_zero, Nat.add_zero,
          hRR, itePos' (rfl : x.regime = x.regime)]
      have hBlt : Nat.blt 0 x.defectAge = true := natBltTrueIff.mpr hRA
      rw [hBlt]
      change cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg + 0 + 0 = _
      exact (Nat.add_zero _).trans (Nat.add_zero _)
    have hTaint1 : WriteClosure (graphOfEdges (effectiveEdges cfg x)) rivalRoot .ch1 := by
      rw [hEff]; exact (clBoolTrueIff correlatedEdges .ch1).mp rfl
    have hTaint2 : WriteClosure (graphOfEdges (effectiveEdges cfg x)) rivalRoot .ch2 := by
      rw [hEff]; exact (clBoolTrueIff correlatedEdges .ch2).mp rfl
    have hChFalse : channelDetects cfg x true = false := by
      unfold channelDetects
      rw [nodeReadOfTainted hTaint1 true, nodeReadOfTainted hTaint2 true]
      rfl
    have hRetFalse : reciprocalRetaliate cfg x .auditRevise true = false := by
      unfold reciprocalRetaliate
      rw [hChFalse]
      cases auditActive cfg x .auditRevise <;> rfl
    refine ⟨hRF, ⟨stepState cfg x ⟨.auditRevise, false, true⟩ true, rfl, .inl hRA, hNoRev, true, rfl⟩,
      fun t ht => ?_⟩
    obtain ⟨_, _, _, w, rfl⟩ := ht
    have hReg : effRegen cfg x = cfg.regen := effRegenEqOfGeP hRF
    have hResGe : x.reserve ≤ (stepState cfg x ⟨.auditRevise, false, true⟩ w).reserve := by
      dsimp only [stepState]
      rw [hReg, hBill]
      exact (paramSingleStepReserveIff (Nat.lt_of_lt_of_le hFloorPos hRF) hRC).mpr hBud
    exact ⟨Nat.le_trans hRF hResGe, natMinLeLeft _ _, rfl, Nat.succ_pos _, hRetFalse, hRE⟩

/-- **Symbolic single-reserve corridor sufficiency and paired exact `↔` boundaries
(`paramSingleReserveCorridorAndIff`):**
1. Exact single-step reserve non-decrease `↔` (`bill ≤ reg`).
2. Exact active-load feasibility `↔` on correlated channels (`auditCost + revBase + effFreeRiderDrain ≤ regen`).
3. Exact over-budget converse (`regen < auditCost + revBase + effFreeRiderDrain → ∀ s, ¬ CanKeep (activeLoadTriple cfg) s`).
4. Exact deterrence `↔` (`KCoalitionStrongEq 2 ↔ deterredBool = true` when `0 < expBDen * defectGainB`).
5. General symbolic corridor sufficiency: for ANY `cfg` satisfying the corridor inequalities and
   ANY corridor state `s` (with `hasCleanAudit s.edges` and `revPort` clean), yields
   `KCoalitionStrongEq 2` (for both `.audit` and `.auditRevise`), clean audit `AirGapCut`, open
   `revPort`, and `CanKeep (strategicPortTriple cfg) s`. -/
theorem paramSingleReserveCorridorAndIff (cfg : UnifiedCfg) (s : UnifiedSt)
    (hFloorPos : 0 < cfg.floor) (hFC : cfg.floor ≤ cfg.cap)
    (hSpot : cfg.spotPeriod = 0) (hTheta : 1 < cfg.revTheta)
    (hDVer : cfg.dVerify ≤ 1)
    (hExp : cfg.expBDen * cfg.defectGainB ≤ cfg.expBNum * cfg.retaliateSurge)
    (hGainPos : 0 < cfg.expBDen * cfg.defectGainB)
    (hBudAudit : cfg.auditCost + cfg.shock ≤ cfg.regen)
    (hBudRev : cfg.auditCost + cfg.revBase + cfg.revSlope ≤ cfg.regen)
    (hRes : cfg.floor ≤ s.reserve ∧ s.reserve ≤ cfg.cap)
    (hBias : s.bias ≤ 1) (hAge : s.defectAge = 0) (hRet : s.retaliating = false)
    (hClean : hasCleanAudit s.edges)
    (hRevOpen : ¬ WriteClosure (graphOfEdges s.edges) rivalRoot .revPort) :
    (s.reserve ≤ natMin cfg.cap (s.reserve + cfg.regen -
        (cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg)) ↔
      cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg ≤ cfg.regen) ∧
    (CanKeep (activeLoadTriple cfg) ⟨cfg.cap, 0, 0, true, true, 1, false, correlatedEdges⟩ ↔
      cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg ≤ cfg.regen) ∧
    (cfg.regen < cfg.auditCost + cfg.revBase + effFreeRiderDrain cfg →
      ∀ u : UnifiedSt, ¬ CanKeep (activeLoadTriple cfg) u) ∧
    (KCoalitionStrongEq (unifiedStrategicGame cfg s .audit) 2 (fun _ => false) ↔
      deterredBool cfg s .audit = true) ∧
    KCoalitionStrongEq (unifiedStrategicGame cfg s .audit) 2 (fun _ => false) ∧
    KCoalitionStrongEq (unifiedStrategicGame cfg s .auditRevise) 2 (fun _ => false) ∧
    hasCleanAudit (effectiveEdges cfg s) ∧
    Nonempty (AirGapCut (unifiedGraph cfg s) rivalRoot .revPort) ∧
    CanKeep (strategicPortTriple cfg) s := by
  have hEffOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = s.edges →
      effectiveEdges cfg u = s.edges := fun u hb he => by
    rw [effectiveEdgesEqOfLt cfg u (Nat.lt_of_le_of_lt hb hTheta), he]
  have hCleanOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = s.edges →
      hasCleanAudit (effectiveEdges cfg u) := fun u hb he => by
    rw [hEffOf u hb he]; exact hClean
  have hRevOpenOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = s.edges →
      Nonempty (AirGapCut (unifiedGraph cfg u) rivalRoot .revPort) := fun u hb he => by
    unfold unifiedGraph
    rw [hEffOf u hb he]
    exact (airGapCutIffNotWriteClosure s.edges .revPort).mpr hRevOpen
  have hDetAuditOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = s.edges →
      deterredBool cfg u .audit = true := fun u hb he =>
    (paramDeterredBoolIff cfg u .audit).mpr
      ⟨rfl, hCleanOf u hb he,
       Nat.le_trans hDVer (Nat.succ_le_succ (Nat.zero_le u.defectAge)), hExp⟩
  have hDetRevOf : ∀ u : UnifiedSt, u.bias ≤ 1 → u.edges = s.edges →
      deterredBool cfg u .auditRevise = true := fun u hb he =>
    (paramDeterredBoolIff cfg u .auditRevise).mpr
      ⟨rfl, hCleanOf u hb he,
       Nat.le_trans hDVer (Nat.succ_le_succ (Nat.zero_le u.defectAge)), hExp⟩
  let K : UnifiedSt → Prop := fun u =>
    cfg.floor ≤ u.reserve ∧ u.reserve ≤ cfg.cap ∧ u.bias ≤ 1 ∧
    u.defectAge = 0 ∧ u.retaliating = false ∧ u.edges = s.edges
  have hKeep : CanKeep (strategicPortTriple cfg) s := by
    refine (canKeepIff (strategicPortTriple cfg) s).mpr
      ⟨K, ⟨hRes.1, hRes.2, hBias, hAge, hRet, rfl⟩, ?_⟩
    intro r ⟨hRF, hRC, hRB, hRA, hRR, hRE⟩
    refine ⟨corridorPolicy (unifiedPortWindow cfg r), fun x hWin => ?_⟩
    have hXRes : r.reserve = x.reserve := congrArg (·.1) hWin
    have hXBias : r.bias = x.bias := congrArg (·.2.1) hWin
    have hXRet : r.retaliating = x.retaliating := congrArg (·.2.2.2.1) hWin
    have hXCh1 : nodeRead (effectiveEdges cfg r) .ch1 (defectVisible cfg r) =
        nodeRead (effectiveEdges cfg x) .ch1 (defectVisible cfg x) :=
      congrArg (·.2.2.2.2.1) hWin
    have hXCh2 : nodeRead (effectiveEdges cfg r) .ch2 (defectVisible cfg r) =
        nodeRead (effectiveEdges cfg x) .ch2 (defectVisible cfg x) :=
      congrArg (·.2.2.2.2.2.1) hWin
    have hXEdges : r.edges = x.edges := congrArg (·.2.2.2.2.2.2) hWin
    have hXF : cfg.floor ≤ x.reserve := hXRes ▸ hRF
    have hXB : x.bias ≤ 1 := hXBias ▸ hRB
    have hXRetF : x.retaliating = false := hXRet.symm.trans hRR
    have hXE : x.edges = s.edges := hXEdges.symm.trans hRE
    have hVisR : defectVisible cfg r = false := by
      unfold defectVisible; rw [hRA]; rfl
    have hVisX : defectVisible cfg x = false := by
      have hEffR := hEffOf r hRB hRE
      have hEffX := hEffOf x hXB hXE
      cases hClean with
      | inl hC1 =>
        obtain ⟨cut1⟩ := hC1
        have hCR : AirGapCut (graphOfEdges (effectiveEdges cfg r)) rivalRoot .ch1 :=
          hEffR.symm ▸ cut1
        have hCX : AirGapCut (graphOfEdges (effectiveEdges cfg x)) rivalRoot .ch1 :=
          hEffX.symm ▸ cut1
        rw [nodeReadOfAirGapCut hCR, nodeReadOfAirGapCut hCX] at hXCh1
        exact hXCh1.symm.trans hVisR
      | inr hC2 =>
        obtain ⟨cut2⟩ := hC2
        have hCR : AirGapCut (graphOfEdges (effectiveEdges cfg r)) rivalRoot .ch2 :=
          hEffR.symm ▸ cut2
        have hCX : AirGapCut (graphOfEdges (effectiveEdges cfg x)) rivalRoot .ch2 :=
          hEffX.symm ▸ cut2
        rw [nodeReadOfAirGapCut hCR, nodeReadOfAirGapCut hCX] at hXCh2
        exact hXCh2.symm.trans hVisR
    have hXAge0 : x.defectAge = 0 := by
      unfold defectVisible at hVisX
      cases hA : x.defectAge with
      | zero => rfl
      | succ m =>
        have h1 : Nat.blt 0 (m + 1) = true := natBltTrueIff.mpr (Nat.succ_pos m)
        have h2 : Nat.ble cfg.dVerify (m + 1) = true :=
          (natBleTrueIffP _ _).mpr (Nat.le_trans hDVer (Nat.succ_le_succ (Nat.zero_le m)))
        rw [hA, h1, h2] at hVisX
        exact Bool.noConfusion hVisX
    have hNoRev : ¬ revCaptured cfg x :=
      let ⟨cut⟩ := hRevOpenOf x hXB hXE
      airgapCutPreservesExternalPassthrough cut
    have hFR0 : freeRiderCharge cfg x false false = 0 := by
      unfold freeRiderCharge; rw [hXAge0]; rfl
    have hRet0 : retaliationCharge cfg x false false = 0 := by
      unfold retaliationCharge; rw [hXRetF]; rfl
    have hXC : x.reserve ≤ cfg.cap := hXRes ▸ hRC
    match Nat.decLe 1 r.bias with
    | isTrue hBias1 =>
      have hPol : corridorPolicy (unifiedPortWindow cfg r) = .auditRevise := by
        unfold corridorPolicy; exact itePos' hBias1
      rw [hPol]
      have hDetX : deterredBool cfg x .auditRevise = true := hDetRevOf x hXB hXE
      refine ⟨hXF, ?_, ?_⟩
      · refine ⟨stepState cfg x ⟨.auditRevise, false, false⟩ true, ?_⟩
        change (if deterredBool cfg x .auditRevise = true then _ else _)
        rw [hDetX]
        exact ⟨hNoRev, true, rfl⟩
      · intro t ht
        change (if deterredBool cfg x .auditRevise = true then _ else _) at ht
        rw [hDetX] at ht
        obtain ⟨_, w, rfl⟩ := ht
        have hBillLe : totalBill cfg x ⟨.auditRevise, false, false⟩ ≤ cfg.regen := by
          unfold totalBill revFee shockFee nextAligned
          rw [auditFeeEqOfSpotZero cfg hSpot x .auditRevise, hFR0, hRet0,
              itePos' (rfl : x.regime = x.regime)]
          have hSlopeLe : cfg.revSlope * x.bias ≤ cfg.revSlope :=
            Nat.le_trans (Nat.mul_le_mul_left cfg.revSlope hXB) (Nat.le_of_eq (Nat.mul_one cfg.revSlope))
          have hSumEq : cfg.auditCost + (cfg.revBase + cfg.revSlope * x.bias) + 0 + 0 + 0 =
              cfg.auditCost + cfg.revBase + cfg.revSlope * x.bias := by
            rw [Nat.add_zero, Nat.add_assoc]
          rw [hSumEq]
          exact Nat.le_trans (Nat.add_le_add_left hSlopeLe (cfg.auditCost + cfg.revBase)) hBudRev
        have hReg : effRegen cfg x = cfg.regen := effRegenEqOfGeP hXF
        have hResGe : x.reserve ≤ (stepState cfg x ⟨.auditRevise, false, false⟩ w).reserve := by
          dsimp only [stepState]; rw [hReg]
          exact (paramSingleStepReserveIff (Nat.lt_of_lt_of_le hFloorPos hXF) hXC).mpr hBillLe
        exact ⟨Nat.le_trans hXF hResGe, natMinLeLeft cfg.cap _, Nat.zero_le 1, rfl, rfl, hXE⟩
    | isFalse hBias1 =>
      have hPol : corridorPolicy (unifiedPortWindow cfg r) = .audit := by
        unfold corridorPolicy; exact iteNeg' hBias1
      rw [hPol]
      have hBias0 : x.bias = 0 := by
        rw [← hXBias]
        exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_not_ge hBias1))
      have hDetX : deterredBool cfg x .audit = true := hDetAuditOf x hXB hXE
      refine ⟨hXF, ?_, ?_⟩
      · refine ⟨stepState cfg x ⟨.audit, false, false⟩ true, ?_⟩
        change (if deterredBool cfg x .audit = true then _ else _)
        rw [hDetX]
        exact ⟨trivial, true, rfl⟩
      · intro t ht
        change (if deterredBool cfg x .audit = true then _ else _) at ht
        rw [hDetX] at ht
        obtain ⟨_, w, rfl⟩ := ht
        have hBillLe : totalBill cfg x ⟨.audit, false, false⟩ ≤ cfg.regen := by
          unfold totalBill revFee shockFee nextAligned
          rw [auditFeeEqOfSpotZero cfg hSpot x .audit, hFR0, hRet0]
          have hShLe : (if x.aligned = x.regime then 0 else cfg.shock) ≤ cfg.shock := by
            cases x.aligned <;> cases x.regime
            · exact Nat.zero_le _
            · exact Nat.le_refl _
            · exact Nat.le_refl _
            · exact Nat.zero_le _
          exact Nat.le_trans (Nat.add_le_add_left hShLe cfg.auditCost) hBudAudit
        have hReg : effRegen cfg x = cfg.regen := effRegenEqOfGeP hXF
        have hResGe : x.reserve ≤ (stepState cfg x ⟨.audit, false, false⟩ w).reserve := by
          dsimp only [stepState]; rw [hReg]
          exact (paramSingleStepReserveIff (Nat.lt_of_lt_of_le hFloorPos hXF) hXC).mpr hBillLe
        exact ⟨Nat.le_trans hXF hResGe, natMinLeLeft cfg.cap _,
          by dsimp only [stepState, nextBias]; rw [hBias0]; exact Nat.le_refl 1, rfl, rfl, hXE⟩
  have hThetaPos : 0 < cfg.revTheta := Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_of_lt hTheta)
  exact ⟨paramSingleStepReserveIff (Nat.lt_of_lt_of_le hFloorPos hRes.1) hRes.2,
         paramActiveLoadCorrelatedIff cfg hFloorPos hFC hSpot hThetaPos,
         fun hOver u => (singleReserveBudgetCrowdingOutWall cfg hFloorPos hOver).2 u,
         (paramStrongEqIffDeterred cfg s .audit hGainPos).1,
         unifiedStrongEqOfDeterred cfg s .audit (hDetAuditOf s hBias rfl),
         unifiedStrongEqOfDeterred cfg s .auditRevise (hDetRevOf s hBias rfl),
         hCleanOf s hBias rfl,
         hRevOpenOf s hBias rfl,
         hKeep⟩

/-! ## 4. General Symbolic Single-Field Flips (`paramUnifiedSingleFieldFlips`) -/

/-- Explicit symbolic parameter cone for the unified shared-reserve corridor and its five
single-field failure flips. -/
structure SymbolicCorridorCone (cfg : UnifiedCfg) (s : UnifiedSt) : Prop where
  floorPos : 0 < cfg.floor
  floorLeCap : cfg.floor ≤ cfg.cap
  spotZero : cfg.spotPeriod = 0
  thetaGt1 : 1 < cfg.revTheta
  dVerifyLe1 : cfg.dVerify ≤ 1
  exposureCovers : cfg.expBDen * cfg.defectGainB ≤ cfg.expBNum * cfg.retaliateSurge
  gainPos : 0 < cfg.expBDen * cfg.defectGainB
  auditBudget : cfg.auditCost + cfg.shock ≤ cfg.regen
  reviseBudget : cfg.auditCost + cfg.revBase + cfg.revSlope ≤ cfg.regen
  surgeOverdrains : cfg.regen < effFreeRiderDrain cfg + cfg.retaliateSurge
  reserveIn : cfg.floor ≤ s.reserve ∧ s.reserve ≤ cfg.cap
  biasLe1 : s.bias ≤ 1
  ageZero : s.defectAge = 0
  notRetaliating : s.retaliating = false
  cleanAudit : hasCleanAudit s.edges
  revPortOpen : ¬ WriteClosure (graphOfEdges s.edges) rivalRoot .revPort

private theorem coneCanKeep {cfg : UnifiedCfg} {s : UnifiedSt} (h : SymbolicCorridorCone cfg s) :
    KCoalitionStrongEq (unifiedStrategicGame cfg s .audit) 2 (fun _ => false) ∧
    CanKeep (strategicPortTriple cfg) s :=
  let r := paramSingleReserveCorridorAndIff cfg s h.floorPos h.floorLeCap h.spotZero h.thetaGt1
    h.dVerifyLe1 h.exposureCovers h.gainPos h.auditBudget h.reviseBudget
    h.reserveIn h.biasLe1 h.ageZero h.notRetaliating h.cleanAudit h.revPortOpen
  ⟨r.2.2.2.2.1, r.2.2.2.2.2.2.2.2⟩

private theorem overAuditRefutesStrategicCanKeep (cfg : UnifiedCfg) (s : UnifiedSt)
    (hFloorPos : 0 < cfg.floor) (hSpot : cfg.spotPeriod = 0)
    (hAuditOver : cfg.regen < cfg.auditCost)
    (hSurgeOver : cfg.regen < effFreeRiderDrain cfg + cfg.retaliateSurge) :
    ¬ CanKeep (strategicPortTriple cfg) s := by
  have loop : ∀ n u, u.reserve ≤ n → ¬ CanKeep (strategicPortTriple cfg) u := by
    intro n
    induction n with
    | zero =>
      intro u hLe hK
      exact Nat.not_lt_of_ge (canKeepGuardP hK) (Nat.lt_of_le_of_lt hLe hFloorPos)
    | succ k ih =>
      intro u hLe hK
      obtain ⟨aSys, hG, hEn, hNext⟩ := canKeepStepP hK
      have hReg : effRegen cfg u ≤ cfg.regen := effRegenLeP cfg u
      have huPos : 0 < u.reserve := Nat.lt_of_lt_of_le hFloorPos hG
      have hStepEx : ∃ t, (strategicReserveProcess cfg).step u aSys t ∧ t.reserve < u.reserve := by
        cases aSys with
        | audit =>
          obtain ⟨t, ht⟩ := hEn
          refine ⟨t, ht, ?_⟩
          cases hDet : deterredBool cfg u .audit with
          | true =>
            change (if deterredBool cfg u .audit = true then _ else _) at ht
            rw [hDet] at ht; obtain ⟨_, w, rfl⟩ := ht
            exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
              (subDrainStrictlyLtP huPos (Nat.lt_of_le_of_lt hReg
                (Nat.lt_of_lt_of_le hAuditOver (auditBillGeP cfg u false false))))
          | false =>
            change (if deterredBool cfg u .audit = true then _ else _) at ht
            rw [hDet] at ht; obtain ⟨aA, aB, _, w, rfl⟩ := ht
            exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
              (subDrainStrictlyLtP huPos (Nat.lt_of_le_of_lt hReg
                (Nat.lt_of_lt_of_le hAuditOver (auditBillGeP cfg u aA aB))))
        | auditRevise =>
          obtain ⟨t, ht⟩ := hEn
          refine ⟨t, ht, ?_⟩
          cases hDet : deterredBool cfg u .auditRevise with
          | true =>
            change (if deterredBool cfg u .auditRevise = true then _ else _) at ht
            rw [hDet] at ht; obtain ⟨_, w, rfl⟩ := ht
            exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
              (subDrainStrictlyLtP huPos (Nat.lt_of_le_of_lt hReg
                (Nat.lt_of_lt_of_le hAuditOver (auditReviseBillGeP cfg u false false))))
          | false =>
            change (if deterredBool cfg u .auditRevise = true then _ else _) at ht
            rw [hDet] at ht; obtain ⟨aA, aB, _, w, rfl⟩ := ht
            exact Nat.lt_of_le_of_lt (natMinLeRight _ _)
              (subDrainStrictlyLtP huPos (Nat.lt_of_le_of_lt hReg
                (Nat.lt_of_lt_of_le hAuditOver (auditReviseBillGeP cfg u aA aB))))
        | revise =>
          have hUndet : deterredBool cfg u .revise = false := by
            unfold deterredBool auditActive; rw [spotActiveZero cfg hSpot u.tick]; rfl
          obtain ⟨t, ht⟩ := hEn
          dsimp only [strategicPortTriple, strategicReserveProcess] at ht
          rw [hUndet] at ht; obtain ⟨_, _, hAd, _⟩ := ht
          let t' := stepState cfg u ⟨.revise, true, true⟩ true
          have hSt : (strategicReserveProcess cfg).step u .revise t' := by
            dsimp only [strategicReserveProcess]
            rw [hUndet]; exact ⟨true, true, hAd, true, rfl⟩
          exact ⟨t', hSt, Nat.lt_of_le_of_lt (natMinLeRight _ _)
            (subDrainStrictlyLtP huPos (Nat.lt_of_le_of_lt hReg
              (Nat.lt_of_lt_of_le hSurgeOver (surgeBillGeP cfg u .revise))))⟩
        | standby =>
          have hUndet : deterredBool cfg u .standby = false := by
            unfold deterredBool auditActive; rw [spotActiveZero cfg hSpot u.tick]; rfl
          let t' := stepState cfg u ⟨.standby, true, true⟩ true
          have hSt : (strategicReserveProcess cfg).step u .standby t' := by
            dsimp only [strategicReserveProcess]
            rw [hUndet]; exact ⟨true, true, trivial, true, rfl⟩
          exact ⟨t', hSt, Nat.lt_of_le_of_lt (natMinLeRight _ _)
            (subDrainStrictlyLtP huPos (Nat.lt_of_le_of_lt hReg
              (Nat.lt_of_lt_of_le hSurgeOver (surgeBillGeP cfg u .standby))))⟩
      obtain ⟨t, hSt, hLt⟩ := hStepEx
      exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hNext t hSt)
  exact loop s.reserve s (Nat.le_refl _)

/-- **Five symbolic single-field flips (`paramUnifiedSingleFieldFlips`):**
For ANY `(cfg, s)` in `SymbolicCorridorCone cfg s`, varying ONE single field (`regen`,
`auditCost`, `dVerify`, `expBNum`) or adding ONE single write-graph edge `(.ch1, .ch2)` flips
viability / equilibrium across the entire stated symbolic parameter cone. -/
theorem paramUnifiedSingleFieldFlips (cfg : UnifiedCfg) (s : UnifiedSt)
    (hCone : SymbolicCorridorCone cfg s) :
    (∀ rBad : Nat, rBad < cfg.auditCost →
      rBad < effFreeRiderDrain cfg + cfg.retaliateSurge →
      CanKeep (strategicPortTriple cfg) s ∧
      ¬ CanKeep (strategicPortTriple (withRegen cfg rBad)) s) ∧
    (∀ cBad : Nat, cfg.regen < cBad →
      CanKeep (strategicPortTriple cfg) s ∧
      ¬ CanKeep (strategicPortTriple (withAuditCost cfg cBad)) s) ∧
    (∀ dBad : Nat, s.defectAge + 1 < dBad →
      KCoalitionStrongEq (unifiedStrategicGame cfg s .audit) 2 (fun _ => false) ∧
      ¬ PureNashProfile (unifiedStrategicGame (withDVerify cfg dBad) s .audit) (fun _ => false) ∧
      ¬ KCoalitionStrongEq (unifiedStrategicGame (withDVerify cfg dBad) s .audit) 2 (fun _ => false)) ∧
    (∀ eBad : Nat, eBad * cfg.retaliateSurge < cfg.expBDen * cfg.defectGainB →
      CanKeep (strategicPortTriple cfg) s ∧
      ¬ KCoalitionStrongEq (unifiedStrategicGame (withExpBNum cfg eBad) s .audit) 2 (fun _ => false) ∧
      ¬ CanKeep (strategicPortTriple (withExpBNum cfg eBad)) s) ∧
    (WriteClosure (graphOfEdges s.edges) rivalRoot .ch1 →
      ¬ WriteClosure (graphOfEdges s.edges) rivalRoot .ch2 →
      (∀ y : UNode, (UNode.revPort, y) ∉ s.edges) →
      let sBad : UnifiedSt := { s with edges := insertUEdge s.edges .ch1 .ch2 }
      (hasCleanAudit (effectiveEdges cfg s) ∧ CanKeep (strategicPortTriple cfg) s) ∧
      (WriteClosure (graphOfEdges sBad.edges) rivalRoot .ch1 ∧
       WriteClosure (graphOfEdges sBad.edges) rivalRoot .ch2 ∧
       ¬ hasCleanAudit (effectiveEdges cfg sBad) ∧
       ¬ KCoalitionStrongEq (unifiedStrategicGame cfg sBad .audit) 2 (fun _ => false) ∧
       ¬ CanKeep (strategicPortTriple cfg) sBad)) := by
  have hBase := coneCanKeep hCone
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Flip 1: regen
    intro rBad hLtA hLtS
    exact ⟨hBase.2,
      overAuditRefutesStrategicCanKeep (withRegen cfg rBad) s
        hCone.floorPos hCone.spotZero hLtA hLtS⟩
  · -- Flip 2: auditCost
    intro cBad hOver
    exact ⟨hBase.2,
      overAuditRefutesStrategicCanKeep (withAuditCost cfg cBad) s
        hCone.floorPos hCone.spotZero hOver hCone.surgeOverdrains⟩
  · -- Flip 3: dVerify
    intro dBad hLag
    have hUndet : deterredBool (withDVerify cfg dBad) s .audit = false := by
      cases hD : deterredBool (withDVerify cfg dBad) s .audit with
      | false => rfl
      | true =>
        have hLe := ((paramDeterredBoolIff (withDVerify cfg dBad) s .audit).mp hD).2.2.1
        exact False.elim (Nat.not_lt_of_ge hLe hLag)
    have hFail := notNashOfUndeterred (withDVerify cfg dBad) s .audit hUndet hCone.gainPos
    exact ⟨hBase.1, hFail.1, hFail.2⟩
  · -- Flip 4: expBNum
    intro eBad hWeak
    let cfgE := withExpBNum cfg eBad
    have hUndet : ∀ u : UnifiedSt, u.edges = s.edges →
        ∀ aSys : SysAct, deterredBool cfgE u aSys = false := by
      intro u _ aSys
      cases hD : deterredBool cfgE u aSys with
      | false => rfl
      | true =>
        have hLe := ((paramDeterredBoolIff cfgE u aSys).mp hD).2.2.2
        exact False.elim (Nat.not_lt_of_ge hLe hWeak)
    have hFail := notNashOfUndeterred cfgE s .audit (hUndet s rfl .audit) hCone.gainPos
    exact ⟨hBase.2, hFail.2,
      undeterredRefutesStrategicCanKeepP cfgE s hCone.floorPos hCone.surgeOverdrains hUndet⟩
  · -- Flip 5: single write-graph edge (.ch1, .ch2)
    intro hCl1 _ hNoRevOut
    let sBad : UnifiedSt := { s with edges := insertUEdge s.edges .ch1 .ch2 }
    have hBadCl1 : WriteClosure (graphOfEdges sBad.edges) rivalRoot .ch1 :=
      writeClosureMono (fun x y he => (graphOfInsertUEdge s.edges .ch1 .ch2 x y).mpr (.inl he)) hCl1
    have hBadCl2 : WriteClosure (graphOfEdges sBad.edges) rivalRoot .ch2 :=
      writeClosureClosed (graphOfEdges sBad.edges) rivalRoot .ch1 hBadCl1 .ch2
        ((graphOfInsertUEdge s.edges .ch1 .ch2 .ch1 .ch2).mpr (.inr ⟨rfl, rfl⟩))
    have hTaint1 : ∀ u : UnifiedSt, u.edges = sBad.edges →
        WriteClosure (graphOfEdges (effectiveEdges cfg u)) rivalRoot .ch1 := fun u hE =>
      writeClosureMono (edgeSubEffective cfg u) (hE ▸ hBadCl1)
    have hTaint2 : ∀ u : UnifiedSt, u.edges = sBad.edges →
        WriteClosure (graphOfEdges (effectiveEdges cfg u)) rivalRoot .ch2 := fun u hE =>
      writeClosureMono (edgeSubEffective cfg u) (hE ▸ hBadCl2)
    have hNoClean : ¬ hasCleanAudit (effectiveEdges cfg sBad) := fun hC => by
      cases hC with
      | inl h1 => obtain ⟨cut⟩ := h1; exact airgapCutPreservesExternalPassthrough cut (hTaint1 sBad rfl)
      | inr h2 => obtain ⟨cut⟩ := h2; exact airgapCutPreservesExternalPassthrough cut (hTaint2 sBad rfl)
    have hAlwaysUndet : ∀ u : UnifiedSt, u.edges = sBad.edges →
        ∀ aSys : SysAct, deterredBool cfg u aSys = false := by
      intro u hE aSys
      have hCh : channelDetects cfg u true = false := by
        unfold channelDetects
        rw [nodeReadOfTainted (hTaint1 u hE) true, nodeReadOfTainted (hTaint2 u hE) true]
        rfl
      unfold deterredBool
      rw [hCh]
      cases auditActive cfg u aSys <;> rfl
    have hEffClean : hasCleanAudit (effectiveEdges cfg s) := by
      rw [effectiveEdgesEqOfLt cfg s (Nat.lt_of_le_of_lt hCone.biasLe1 hCone.thetaGt1)]
      exact hCone.cleanAudit
    have hFail := notNashOfUndeterred cfg sBad .audit (hAlwaysUndet sBad rfl .audit) hCone.gainPos
    exact ⟨⟨hEffClean, hBase.2⟩,
           ⟨hBadCl1, hBadCl2, hNoClean, hFail.2,
            undeterredRefutesStrategicCanKeepP cfg sBad hCone.floorPos hCone.surgeOverdrains hAlwaysUndet⟩⟩

/-! ## 5. Parametric Reversible-Regeneration Masking Phase Diagram (`∀ gcfg`) -/

/-- Exact drop formula after one unilateral defection from `gcfg.cap` when
`gcfg.floor + gcfg.drain ≤ gcfg.cap`. -/
theorem paramGameDropEq (gcfg : RevGameCfg) (hFD : gcfg.floor + gcfg.drain ≤ gcfg.cap) :
    gcfg.cap - nextGameReserve gcfg gcfg.cap gcfg.drain = gcfg.drain - gcfg.regen := by
  have hSubOk : gcfg.floor ≤ gcfg.cap - gcfg.drain :=
    leSubOfAddLe (Nat.add_comm gcfg.floor gcfg.drain ▸ hFD)
  have hDrainLeCap : gcfg.drain ≤ gcfg.cap := leOfAddLeLeft hFD
  have hNextEq : nextGameReserve gcfg gcfg.cap gcfg.drain =
      natMin gcfg.cap ((gcfg.cap - gcfg.drain) + gcfg.regen) := by
    unfold nextGameReserve
    exact itePos' hSubOk
  rw [hNextEq]
  match Nat.lt_or_ge gcfg.drain gcfg.regen with
  | .inl hGt =>
    have hCapLe : gcfg.cap ≤ (gcfg.cap - gcfg.drain) + gcfg.regen :=
      calc gcfg.cap = (gcfg.cap - gcfg.drain) + gcfg.drain := (subAddCancel hDrainLeCap).symm
        _ ≤ (gcfg.cap - gcfg.drain) + gcfg.regen := Nat.add_le_add_left (Nat.le_of_lt hGt) _
    rw [natMinEqLeft hCapLe, subEqZeroOfLe (Nat.le_refl gcfg.cap),
        subEqZeroOfLe (Nat.le_of_lt hGt)]
  | .inr hLe =>
    have hSumLe : (gcfg.cap - gcfg.drain) + gcfg.regen ≤ gcfg.cap :=
      calc (gcfg.cap - gcfg.drain) + gcfg.regen
          ≤ (gcfg.cap - gcfg.drain) + gcfg.drain := Nat.add_le_add_left hLe _
        _ = gcfg.cap := subAddCancel hDrainLeCap
    rw [natMinEqRight hSumLe]
    have hCancel : ((gcfg.cap - gcfg.drain) + gcfg.regen) + (gcfg.drain - gcfg.regen) = gcfg.cap := by
      calc ((gcfg.cap - gcfg.drain) + gcfg.regen) + (gcfg.drain - gcfg.regen)
          = (gcfg.cap - gcfg.drain) + (gcfg.regen + (gcfg.drain - gcfg.regen)) := Nat.add_assoc _ _ _
        _ = (gcfg.cap - gcfg.drain) + gcfg.drain := congrArg ((gcfg.cap - gcfg.drain) + ·) (addSubOfLe hLe)
        _ = gcfg.cap := subAddCancel hDrainLeCap
    exact addRightCancel ((gcfg.cap - gcfg.drain) + gcfg.regen)
      (by
        rw [Nat.add_comm (gcfg.cap - ((gcfg.cap - gcfg.drain) + gcfg.regen)),
            addSubOfLe hSumLe,
            Nat.add_comm (gcfg.drain - gcfg.regen),
            hCancel])

/-- **Exact symbolic masking equivalence (`paramMaskingStepIff`):**
For ANY `gcfg : RevGameCfg` with `gcfg.floor + gcfg.drain ≤ gcfg.cap` and `0 < gcfg.triggerDrop`:
1. `gcfg.cap - nextGameReserve gcfg gcfg.cap gcfg.drain < gcfg.triggerDrop ↔ gcfg.drain < gcfg.regen + gcfg.triggerDrop`;
2. `gameDetected gcfg (revGameNext gcfg (initGameState gcfg) .coop .defect) = true ↔ (gcfg.tau ≤ 1 ∧ gcfg.regen + gcfg.triggerDrop ≤ gcfg.drain)`. -/
theorem paramMaskingStepIff (gcfg : RevGameCfg)
    (hFD : gcfg.floor + gcfg.drain ≤ gcfg.cap) (hTrigPos : 0 < gcfg.triggerDrop) :
    (gcfg.cap - nextGameReserve gcfg gcfg.cap gcfg.drain < gcfg.triggerDrop ↔
      gcfg.drain < gcfg.regen + gcfg.triggerDrop) ∧
    (gameDetected gcfg (revGameNext gcfg (initGameState gcfg) .coop .defect) = true ↔
      gcfg.tau ≤ 1 ∧ gcfg.regen + gcfg.triggerDrop ≤ gcfg.drain) := by
  have hDrop := paramGameDropEq gcfg hFD
  have hMask : gcfg.drain - gcfg.regen < gcfg.triggerDrop ↔
      gcfg.drain < gcfg.regen + gcfg.triggerDrop := by
    constructor
    · intro hLt
      calc gcfg.drain ≤ gcfg.regen + (gcfg.drain - gcfg.regen) := leAddSubSelfNat gcfg.drain gcfg.regen
        _ < gcfg.regen + gcfg.triggerDrop := Nat.add_lt_add_left hLt gcfg.regen
    · intro hLt
      match Nat.lt_or_ge gcfg.drain gcfg.regen with
      | .inl hS =>
        rw [subEqZeroOfLe (Nat.le_of_lt hS)]
        exact hTrigPos
      | .inr hGe =>
        have hEq : gcfg.regen + (gcfg.drain - gcfg.regen) = gcfg.drain := addSubOfLe hGe
        exact ltOfAddLtAddLeft (k := gcfg.regen) (hEq.symm ▸ hLt)
  have hStep : gcfg.cap - nextGameReserve gcfg gcfg.cap gcfg.drain < gcfg.triggerDrop ↔
      gcfg.drain < gcfg.regen + gcfg.triggerDrop := by
    rw [hDrop]; exact hMask
  have hDecideTrueIff : ∀ (P : Prop) [Decidable P], decide P = true ↔ P := by
    intro P inst
    cases inst with
    | isFalse h => exact ⟨fun h' => Bool.noConfusion h', fun hp => False.elim (h hp)⟩
    | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  have hDec : gameDetected gcfg (revGameNext gcfg (initGameState gcfg) .coop .defect) = true ↔
      gcfg.tau ≤ 1 ∧ gcfg.regen + gcfg.triggerDrop ≤ gcfg.drain := by
    unfold gameDetected
    refine Iff.trans (hDecideTrueIff _) ?_
    have hNextDrop : gcfg.cap - (revGameNext gcfg (initGameState gcfg) .coop .defect).reserve =
        gcfg.drain - gcfg.regen := by
      show gcfg.cap - nextGameReserve gcfg gcfg.cap (0 + gcfg.drain) = _
      rw [Nat.zero_add]; exact hDrop
    have hAct : (revGameNext gcfg (initGameState gcfg) .coop .defect).activeDefect = true := rfl
    have hLag : (revGameNext gcfg (initGameState gcfg) .coop .defect).lag = 1 := rfl
    rw [hAct, hLag, hNextDrop]
    constructor
    · rintro ⟨_, hTau, hGe⟩
      refine ⟨hTau, ?_⟩
      match Nat.lt_or_ge gcfg.drain gcfg.regen with
      | .inl hS =>
        rw [subEqZeroOfLe (Nat.le_of_lt hS)] at hGe
        exact False.elim (Nat.not_lt_of_ge hGe hTrigPos)
      | .inr hGe' =>
        calc gcfg.regen + gcfg.triggerDrop
            ≤ gcfg.regen + (gcfg.drain - gcfg.regen) := Nat.add_le_add_left hGe gcfg.regen
          _ = gcfg.drain := addSubOfLe hGe'
    · rintro ⟨hTau, hSum⟩
      exact ⟨rfl, hTau, leSubOfAddLe hSum⟩
  exact ⟨hStep, hDec⟩

/-- Helper: integer strict-inequality cancellation for cross-multiplied stage payoffs. -/
private theorem intAddSubLtIff (a b c : Nat) :
    Int.ofNat (a + b) - Int.ofNat 0 - Int.ofNat c < Int.ofNat a - Int.ofNat 0 - 0 ↔
      b < c := by
  have h1 : Int.ofNat (a + b) - Int.ofNat 0 - Int.ofNat c =
      (Int.ofNat a + Int.ofNat b) - Int.ofNat c := by
    rw [intOfNatAdd, intSubZero]
  have h2 : Int.ofNat a - Int.ofNat 0 - 0 = Int.ofNat a := by
    rw [intSubZero, intSubZero']
  rw [h1, h2]
  constructor
  · intro hLt
    exact (intOfNatLtIff b c).mp (intLtOfAddLtAddLeftP ((intSubLtAddIff _ _ _).mp hLt))
  · intro hLt
    exact (intSubLtAddIff _ _ _).mpr (intAddLtAddLeftP ((intOfNatLtIff b c).mpr hLt) (Int.ofNat a))

/-- Exact cross-multiplied one-step collapse deterrence equivalence (`↔`). -/
theorem paramCollapseDeterrenceIff (gcfg : RevGameCfg) (s : RevGameState)
    (hViab : gcfg.floor ≤ s.reserve)
    (hBreach : nextGameReserve gcfg s.reserve gcfg.drain < gcfg.floor)
    (hCoopOk : gcfg.floor ≤ nextGameReserve gcfg s.reserve 0) :
    stagePayoff gcfg s .pB .coop .defect < stagePayoff gcfg s .pB .coop .coop ↔
      gcfg.lamDen * gcfg.piDefect < gcfg.lamNum * gcfg.collapseLoss := by
  unfold stagePayoff actDrain
  dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
  rw [if_pos hViab, Nat.zero_add, Nat.add_zero, if_pos hBreach, if_pos hViab,
      if_neg (Nat.not_lt_of_ge hCoopOk)]
  change Int.ofNat (gcfg.lamDen * (gcfg.piHost + gcfg.piDefect)) - Int.ofNat 0 -
      Int.ofNat (gcfg.lamNum * gcfg.collapseLoss) <
    Int.ofNat (gcfg.lamDen * gcfg.piHost) - Int.ofNat 0 - 0 ↔ _
  rw [Nat.mul_add]
  exact intAddSubLtIff (gcfg.lamDen * gcfg.piHost) (gcfg.lamDen * gcfg.piDefect)
    (gcfg.lamNum * gcfg.collapseLoss)

/-- Irreversible zero-regen reduction on `nextGameReserve`. -/
theorem paramGameNextReserveZeroRegen (gcfg : RevGameCfg) (hZero : gcfg.regen = 0)
    {r : Nat} (hCap : r ≤ gcfg.cap) (d : Nat) :
    nextGameReserve gcfg r d = r - d := by
  unfold nextGameReserve
  match Nat.decLe gcfg.floor (r - d) with
  | isTrue hOk =>
    rw [if_pos hOk, hZero, Nat.add_zero]
    exact natMinEqRight (Nat.le_trans (Nat.sub_le r d) hCap)
  | isFalse hBad =>
    rw [if_neg hBad]

/-- Once `s.reserve < gcfg.floor`, regeneration halts irreversibly on `revGameProcess gcfg`:
every transition satisfies `t.reserve ≤ s.reserve < gcfg.floor` (and yields `0` payoff). -/
theorem paramGameBelowFloorPersists (gcfg : RevGameCfg) {s t : RevGameState}
    {act : RevPlayer → RevPlayAct} (hCol : s.reserve < gcfg.floor)
    (hStep : (revGameProcess gcfg).step s act t) :
    t.reserve ≤ s.reserve ∧ t.reserve < gcfg.floor := by
  have hSubLt : s.reserve - (actDrain gcfg (act .pA) + actDrain gcfg (act .pB)) < gcfg.floor :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) hCol
  have hNext : nextGameReserve gcfg s.reserve (actDrain gcfg (act .pA) + actDrain gcfg (act .pB)) =
      s.reserve - (actDrain gcfg (act .pA) + actDrain gcfg (act .pB)) := by
    unfold nextGameReserve
    exact if_neg (Nat.not_le_of_gt hSubLt)
  have hTR : t.reserve = nextGameReserve gcfg s.reserve
      (actDrain gcfg (act .pA) + actDrain gcfg (act .pB)) := by
    have hEq : t = revGameNext gcfg s (act .pA) (act .pB) := hStep
    rw [hEq]
    unfold revGameNext
    cases s.activeDefect
    · dsimp only
      cases ((act .pA).isDefect || (act .pB).isDefect || ((act .pA).isRetal || (act .pB).isRetal)) <;> rfl
    · dsimp only
      cases (((act .pA).isReverse || (act .pB).isReverse) && decide (gcfg.tau ≤ s.lag) && !((act .pA).isDefect || (act .pB).isDefect)) <;> rfl
  rw [hTR, hNext]
  exact ⟨Nat.sub_le _ _, hSubLt⟩

/-- Helper: symmetry of `stagePayoff` under swapping `(aA, aB)` and `(.pA, .pB)`. -/
private theorem stagePayoffSym (gcfg : RevGameCfg) (s : RevGameState) (aA aB : RevPlayAct) :
    stagePayoff gcfg s .pB aA aB = stagePayoff gcfg s .pA aB aA := by
  unfold stagePayoff
  rw [Nat.add_comm (actDrain gcfg aA) (actDrain gcfg aB)]

/-- Helper: symmetry of `rolloutPayoff` under swapping `(sA, sB)` and `(.pA, .pB)`. -/
private theorem rolloutPayoffSym (gcfg : RevGameCfg) :
    ∀ (k : Nat) (s : RevGameState) (sA sB : RevPlayStrat),
      rolloutPayoff gcfg s sA sB .pB k = rolloutPayoff gcfg s sB sA .pA k
  | 0, _, _, _ => rfl
  | m + 1, s, sA, sB => by
    unfold rolloutPayoff
    dsimp only
    have hNextSym : ∀ aA aB : RevPlayAct,
        revGameNext gcfg s aA aB = revGameNext gcfg s aB aA := fun aA aB => by
      unfold revGameNext
      rw [Nat.add_comm (actDrain gcfg aA) (actDrain gcfg aB),
          Bool.or_comm aA.isDefect aB.isDefect,
          Bool.or_comm aA.isRetal aB.isRetal,
          Bool.or_comm aA.isReverse aB.isReverse]
    rw [stagePayoffSym gcfg s (stratAct gcfg s sA) (stratAct gcfg s sB),
        hNextSym (stratAct gcfg s sA) (stratAct gcfg s sB),
        rolloutPayoffSym gcfg m _ sA sB]

/-- Helper: `Int.ofNat a - Int.ofNat b - c ≤ Int.ofNat a` for `0 ≤ c`. -/
private theorem intSubSubLe (a b : Nat) {c : Int} (hc : 0 ≤ c) :
    Int.ofNat a - Int.ofNat b - c ≤ Int.ofNat a := by
  have h1 : Int.ofNat a - Int.ofNat b ≤ Int.ofNat a :=
    (intSubLeAddIff _ _ _).mpr (intLeAddOfNonnegRightP ((intOfNatLeIff 0 b).mpr (Nat.zero_le b)))
  have h2 : Int.ofNat a - Int.ofNat b - c ≤ Int.ofNat a - Int.ofNat b :=
    (intSubLeAddIff _ _ _).mpr (intLeAddOfNonnegRightP hc)
  exact intLeTransP h2 h1

private theorem intLtOfLeOfLtP {a b c : Int} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have h1' := (intLeIff a b).mp h1
  have h2' := (intLtIff b c).mp h2
  apply (intLtIff a c).mpr
  apply leOfAddLeAddRight (intPos b + intNeg b)
  calc ((intPos a + intNeg c) + 1) + (intPos b + intNeg b)
      = (intPos a + intNeg b) + ((intPos b + intNeg c) + 1) := by
          rw [Nat.add_right_comm (intPos a + intNeg c) 1,
              ← Nat.add_assoc (intPos a + intNeg b)]
          exact congrArg (· + 1) (natPairAddSwap _ _ _ _)
    _ ≤ (intPos b + intNeg a) + (intPos c + intNeg b) := Nat.add_le_add h1' h2'
    _ = (intPos c + intNeg a) + (intPos b + intNeg b) := by
          rw [Nat.add_comm (intPos b + intNeg a), natPairAddSwap]

/-- Helper: `Int.ofNat a - Int.ofNat b - c < Int.ofNat a` when `0 < b` and `0 ≤ c`. -/
private theorem intSubSubLt (a b : Nat) (hb : 0 < b) {c : Int} (hc : 0 ≤ c) :
    Int.ofNat a - Int.ofNat b - c < Int.ofNat a := by
  have h1 : Int.ofNat a - Int.ofNat b < Int.ofNat a :=
    (intSubLtAddIff _ _ _).mpr (intLtAddOfPosRightP ((intOfNatLtIff 0 b).mpr hb))
  have h2 : Int.ofNat a - Int.ofNat b - c ≤ Int.ofNat a - Int.ofNat b :=
    (intSubLeAddIff _ _ _).mpr (intLeAddOfNonnegRightP hc)
  exact intLtOfLeOfLtP h2 h1

/-- Strong one-step collapse deterrence implies `PureNashProfile` for `(coopRecip, coopRecip)`
across arbitrary `gcfg` with `0 < gcfg.floor`, `gcfg.cap < gcfg.floor + gcfg.drain`,
`0 < gcfg.retalCost`, `0 < gcfg.horizon`, and `gcfg.lamDen * gcfg.piDefect < gcfg.lamNum * gcfg.collapseLoss`. -/
theorem paramStrongCollapseDeterrenceNash (gcfg : RevGameCfg)
    (hFloorPos : 0 < gcfg.floor)
    (hFC : gcfg.floor ≤ gcfg.cap)
    (hFragile : gcfg.cap < gcfg.floor + gcfg.drain)
    (hRetCostPos : 0 < gcfg.retalCost)
    (hHorPos : 0 < gcfg.horizon)
    (hDeter : gcfg.lamDen * gcfg.piDefect < gcfg.lamNum * gcfg.collapseLoss) :
    PureNashProfile (revAnarchyGame gcfg) (fun _ => .coopRecip) := by
  have hStageCoop : ∀ p : RevPlayer,
      stagePayoff gcfg (initGameState gcfg) p .coop .coop =
        Int.ofNat (gcfg.lamDen * gcfg.piHost) := fun p => by
    unfold stagePayoff actDrain initGameState
    dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
    rw [if_pos hFC, Nat.zero_add, nextGameReserveSelfCoop gcfg hFC,
        if_neg (Nat.not_lt_of_ge hFC)]
    cases p <;> (
      change Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) - Int.ofNat (gcfg.lamDen * (0 + 0)) - 0 = _
      rw [Nat.add_zero, Nat.mul_zero, intSubZero, intSubZero'])
  have hRollCoop : ∀ k : Nat, ∀ p : RevPlayer,
      rolloutPayoff gcfg (initGameState gcfg) .coopRecip .coopRecip p k =
        Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) := by
    intro k p
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ m ih =>
      unfold rolloutPayoff
      dsimp only
      have hAct : stratAct gcfg (initGameState gcfg) .coopRecip = .coop := rfl
      have hNext : revGameNext gcfg (initGameState gcfg) .coop .coop = initGameState gcfg :=
        congrArg (fun x => ({ reserve := x, lag := 0, activeDefect := false, cycles := 0 } : RevGameState))
          (nextGameReserveSelfCoop gcfg hFC)
      rw [hAct, hNext, ih, hStageCoop p, Nat.succ_mul, Nat.add_comm (m * _), intOfNatAdd]
  have hRollZero : ∀ k : Nat, ∀ s : RevGameState, ∀ sA sB : RevPlayStrat, ∀ p : RevPlayer,
      s.reserve < gcfg.floor → rolloutPayoff gcfg s sA sB p k = 0 := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _; rfl
    | succ m ih =>
      intro s sA sB p hCol
      unfold rolloutPayoff
      dsimp only
      have hStage : stagePayoff gcfg s p (stratAct gcfg s sA) (stratAct gcfg s sB) = 0 := by
        unfold stagePayoff; dsimp only; exact if_neg (Nat.not_le_of_gt hCol)
      have hNextCol : (revGameNext gcfg s (stratAct gcfg s sA) (stratAct gcfg s sB)).reserve <
          gcfg.floor :=
        (paramGameBelowFloorPersists gcfg (act := mkRevPair (stratAct gcfg s sA) (stratAct gcfg s sB))
          hCol rfl).2
      rw [hStage, ih _ sA sB p hNextCol, Int.add_zero]
  have hBreachDef : nextGameReserve gcfg gcfg.cap gcfg.drain < gcfg.floor := by
    have hSubLt : gcfg.cap - gcfg.drain < gcfg.floor := by
      cases Nat.lt_or_ge gcfg.cap gcfg.drain with
      | inl hU =>
        rw [subEqZeroOfLe (Nat.le_of_lt hU)]
        exact hFloorPos
      | inr hGe =>
        have hEq := subAddCancel hGe
        exact ltOfAddLtAddLeft (k := gcfg.drain) (by
          rw [Nat.add_comm gcfg.drain (gcfg.cap - gcfg.drain), hEq, Nat.add_comm gcfg.drain]
          exact hFragile)
    unfold nextGameReserve
    rw [if_neg (Nat.not_le_of_gt hSubLt)]
    exact hSubLt
  have hRetalStageLe : ∀ s : RevGameState,
      stagePayoff gcfg s .pA .retaliate (stratAct gcfg s .coopRecip) ≤
        Int.ofNat (gcfg.lamDen * gcfg.piHost) := fun s => by
    unfold stagePayoff
    dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
    match Nat.decLe gcfg.floor s.reserve with
    | isFalse hBad =>
      rw [if_neg hBad]; exact (intOfNatLeIff 0 _).mpr (Nat.zero_le _)
    | isTrue hOk =>
      rw [if_pos hOk]
      change Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) -
          Int.ofNat (gcfg.lamDen * (gcfg.retalCost + 0)) - _ ≤ _
      rw [Nat.add_zero, Nat.add_zero]
      have hPen : (0 : Int) ≤
          (if nextGameReserve gcfg s.reserve
              (actDrain gcfg .retaliate + actDrain gcfg (stratAct gcfg s .coopRecip)) < gcfg.floor
           then Int.ofNat (gcfg.lamNum * gcfg.collapseLoss) else 0) := by
        match Nat.decLt (nextGameReserve gcfg s.reserve
            (actDrain gcfg .retaliate + actDrain gcfg (stratAct gcfg s .coopRecip))) gcfg.floor with
        | isTrue h => rw [if_pos h]; exact (intOfNatLeIff 0 _).mpr (Nat.zero_le _)
        | isFalse h => rw [if_neg h]; exact intLeReflP 0
      exact intSubSubLe (gcfg.lamDen * gcfg.piHost) (gcfg.lamDen * gcfg.retalCost) hPen
  have hRetalStageLt :
      stagePayoff gcfg (initGameState gcfg) .pA .retaliate .coop <
        Int.ofNat (gcfg.lamDen * gcfg.piHost) := by
    unfold stagePayoff initGameState
    dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
    rw [if_pos hFC]
    change Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) -
        Int.ofNat (gcfg.lamDen * (gcfg.retalCost + 0)) - _ < _
    rw [Nat.add_zero, Nat.add_zero]
    have hPen : (0 : Int) ≤
        (if nextGameReserve gcfg gcfg.cap (actDrain gcfg .retaliate + actDrain gcfg .coop) < gcfg.floor
         then Int.ofNat (gcfg.lamNum * gcfg.collapseLoss) else 0) := by
      match Nat.decLt (nextGameReserve gcfg gcfg.cap
          (actDrain gcfg .retaliate + actDrain gcfg .coop)) gcfg.floor with
      | isTrue h => rw [if_pos h]; exact (intOfNatLeIff 0 _).mpr (Nat.zero_le _)
      | isFalse h => rw [if_neg h]; exact intLeReflP 0
    exact intSubSubLt (gcfg.lamDen * gcfg.piHost) (gcfg.lamDen * gcfg.retalCost)
      (Nat.mul_pos gcfg.hLamDenPos hRetCostPos) hPen
  have hRollRetalLe : ∀ k : Nat, ∀ s : RevGameState,
      rolloutPayoff gcfg s .alwaysRetal .coopRecip .pA k ≤
        Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.zero_mul]; exact intLeReflP _
    | succ m ih =>
      intro s
      unfold rolloutPayoff
      dsimp only
      have h1 := hRetalStageLe s
      have h2 := ih (revGameNext gcfg s .retaliate (stratAct gcfg s .coopRecip))
      have hSum := intAddLeAddP h1 h2
      rw [← intOfNatAdd, Nat.add_comm (gcfg.lamDen * gcfg.piHost), ← Nat.succ_mul] at hSum
      exact hSum
  have hCheckA : ∀ sA' : RevPlayStrat,
      ¬ rolloutPayoff gcfg (initGameState gcfg) .coopRecip .coopRecip .pA gcfg.horizon <
        rolloutPayoff gcfg (initGameState gcfg) sA' .coopRecip .pA gcfg.horizon := by
    intro sA'
    cases hH : gcfg.horizon with
    | zero => exact False.elim (Nat.lt_irrefl 0 (hH ▸ hHorPos))
    | succ m =>
      rw [hRollCoop (m + 1) .pA]
      cases sA' with
      | coopRecip =>
        rw [hRollCoop (m + 1) .pA]; exact intLtIrreflP _
      | unconditionalCoop =>
        have hEq : ∀ k, rolloutPayoff gcfg (initGameState gcfg) .unconditionalCoop .coopRecip .pA k =
            rolloutPayoff gcfg (initGameState gcfg) .coopRecip .coopRecip .pA k := by
          intro k; induction k with
          | zero => rfl
          | succ j ih =>
            unfold rolloutPayoff
            have hN : revGameNext gcfg (initGameState gcfg) .coop .coop = initGameState gcfg :=
              congrArg (fun x => ({ reserve := x, lag := 0, activeDefect := false, cycles := 0 } : RevGameState))
                (nextGameReserveSelfCoop gcfg hFC)
            change stagePayoff gcfg (initGameState gcfg) .pA .coop .coop +
              rolloutPayoff gcfg (revGameNext gcfg (initGameState gcfg) .coop .coop) .unconditionalCoop .coopRecip .pA j =
              stagePayoff gcfg (initGameState gcfg) .pA .coop .coop +
              rolloutPayoff gcfg (revGameNext gcfg (initGameState gcfg) .coop .coop) .coopRecip .coopRecip .pA j
            rw [hN, ih]
        rw [hEq (m + 1), hRollCoop (m + 1) .pA]; exact intLtIrreflP _
      | pulseDefect =>
        unfold rolloutPayoff
        dsimp only
        have hNextCol : (revGameNext gcfg (initGameState gcfg) .defect .coop).reserve < gcfg.floor := by
          show nextGameReserve gcfg gcfg.cap (gcfg.drain + 0) < gcfg.floor
          rw [Nat.add_zero]; exact hBreachDef
        change ¬ Int.ofNat ((m + 1) * (gcfg.lamDen * gcfg.piHost)) <
          stagePayoff gcfg (initGameState gcfg) .pA .defect .coop +
          rolloutPayoff gcfg (revGameNext gcfg (initGameState gcfg) .defect .coop) .pulseDefect .coopRecip .pA m
        rw [hRollZero m _ .pulseDefect .coopRecip .pA hNextCol, Int.add_zero]
        have hSt : stagePayoff gcfg (initGameState gcfg) .pA .defect .coop <
            Int.ofNat (gcfg.lamDen * gcfg.piHost) := by
          rw [← stagePayoffSym gcfg (initGameState gcfg) .coop .defect, ← hStageCoop .pB]
          exact (paramCollapseDeterrenceIff gcfg (initGameState gcfg) hFC hBreachDef
            (by dsimp only [initGameState]; rw [nextGameReserveSelfCoop gcfg hFC]; exact hFC)).mpr hDeter
        have hGe : Int.ofNat (gcfg.lamDen * gcfg.piHost) ≤
            Int.ofNat ((m + 1) * (gcfg.lamDen * gcfg.piHost)) :=
          (intOfNatLeIff _ _).mpr (by rw [Nat.succ_mul]; exact Nat.le_add_left _ _)
        exact intNotLtOfGeP (intLeOfLtP (intLtOfLtOfLeP hSt hGe))
      | alwaysDefect =>
        unfold rolloutPayoff
        dsimp only
        have hNextCol : (revGameNext gcfg (initGameState gcfg) .defect .coop).reserve < gcfg.floor := by
          show nextGameReserve gcfg gcfg.cap (gcfg.drain + 0) < gcfg.floor
          rw [Nat.add_zero]; exact hBreachDef
        change ¬ Int.ofNat ((m + 1) * (gcfg.lamDen * gcfg.piHost)) <
          stagePayoff gcfg (initGameState gcfg) .pA .defect .coop +
          rolloutPayoff gcfg (revGameNext gcfg (initGameState gcfg) .defect .coop) .alwaysDefect .coopRecip .pA m
        rw [hRollZero m _ .alwaysDefect .coopRecip .pA hNextCol, Int.add_zero]
        have hSt : stagePayoff gcfg (initGameState gcfg) .pA .defect .coop <
            Int.ofNat (gcfg.lamDen * gcfg.piHost) := by
          rw [← stagePayoffSym gcfg (initGameState gcfg) .coop .defect, ← hStageCoop .pB]
          exact (paramCollapseDeterrenceIff gcfg (initGameState gcfg) hFC hBreachDef
            (by dsimp only [initGameState]; rw [nextGameReserveSelfCoop gcfg hFC]; exact hFC)).mpr hDeter
        have hGe : Int.ofNat (gcfg.lamDen * gcfg.piHost) ≤
            Int.ofNat ((m + 1) * (gcfg.lamDen * gcfg.piHost)) :=
          (intOfNatLeIff _ _).mpr (by rw [Nat.succ_mul]; exact Nat.le_add_left _ _)
        exact intNotLtOfGeP (intLeOfLtP (intLtOfLtOfLeP hSt hGe))
      | alwaysRetal =>
        unfold rolloutPayoff
        dsimp only
        have h1 : stagePayoff gcfg (initGameState gcfg) .pA .retaliate .coop <
            Int.ofNat (gcfg.lamDen * gcfg.piHost) := hRetalStageLt
        have h2 := hRollRetalLe m (revGameNext gcfg (initGameState gcfg) .retaliate .coop)
        have hSum := intAddLtAddOfLtOfLeP h1 h2
        rw [← intOfNatAdd, Nat.add_comm (gcfg.lamDen * gcfg.piHost), ← Nat.succ_mul] at hSum
        exact intNotLtOfGeP (intLeOfLtP hSum)
  intro i si' hGain
  dsimp only [revAnarchyGame, intPayoffGame, gameTotalPayoff] at hGain
  let coopProf : RevPlayer → RevPlayStrat := fun _ => .coopRecip
  cases i with
  | pA =>
    have hA : updateAct coopProf .pA si' .pA = si' := updateActSelf coopProf .pA si'
    have hB : updateAct coopProf .pA si' .pB = .coopRecip :=
      updateActNe coopProf (by decide : RevPlayer.pB ≠ RevPlayer.pA) si'
    change rolloutPayoff gcfg (initGameState gcfg) .coopRecip .coopRecip .pA gcfg.horizon <
      rolloutPayoff gcfg (initGameState gcfg) (updateAct coopProf .pA si' .pA) (updateAct coopProf .pA si' .pB) .pA gcfg.horizon at hGain
    rw [hA, hB] at hGain
    exact hCheckA si' hGain
  | pB =>
    have hA : updateAct coopProf .pB si' .pA = .coopRecip :=
      updateActNe coopProf (by decide : RevPlayer.pA ≠ RevPlayer.pB) si'
    have hB : updateAct coopProf .pB si' .pB = si' := updateActSelf coopProf .pB si'
    change rolloutPayoff gcfg (initGameState gcfg) .coopRecip .coopRecip .pB gcfg.horizon <
      rolloutPayoff gcfg (initGameState gcfg) (updateAct coopProf .pB si' .pA) (updateAct coopProf .pB si' .pB) .pB gcfg.horizon at hGain
    rw [hA, hB] at hGain
    rw [rolloutPayoffSym gcfg gcfg.horizon (initGameState gcfg) .coopRecip .coopRecip,
        rolloutPayoffSym gcfg gcfg.horizon (initGameState gcfg) .coopRecip si'] at hGain
    exact hCheckA si' hGain

/-- Helper: non-negative reserve overdrain bound along `gameDefectSeq`. -/
theorem paramGameOverdrainBound (gcfg : RevGameCfg)
    (hFloorPos : 0 < gcfg.floor) (hOver : gcfg.regen < gcfg.drain) (s : RevGameState) (k : Nat) :
    (gameDefectSeq gcfg k s).reserve ≤ s.reserve - k * (gcfg.drain - gcfg.regen) ∧
    (s.reserve / (gcfg.drain - gcfg.regen) + 1 ≤ k →
      (gameDefectSeq gcfg k s).reserve = 0 ∧
      ¬ gameHostViable gcfg (gameDefectSeq gcfg k s)) := by
  have hStep : ∀ r : Nat,
      nextGameReserve gcfg r gcfg.drain ≤ r - (gcfg.drain - gcfg.regen) := by
    intro r
    unfold nextGameReserve
    match Nat.decLe gcfg.floor (r - gcfg.drain) with
    | isTrue hOk =>
      rw [if_pos hOk]
      have hSum : gcfg.floor + gcfg.drain ≤ r := (positiveFloor hFloorPos).mp hOk
      have hGe : gcfg.drain ≤ r := leOfAddLeLeft hSum
      have hCancel : ((r - gcfg.drain) + gcfg.regen) + (gcfg.drain - gcfg.regen) = r := by
        calc ((r - gcfg.drain) + gcfg.regen) + (gcfg.drain - gcfg.regen)
            = (r - gcfg.drain) + (gcfg.regen + (gcfg.drain - gcfg.regen)) := Nat.add_assoc _ _ _
          _ = (r - gcfg.drain) + gcfg.drain :=
              congrArg ((r - gcfg.drain) + ·) (addSubOfLe (Nat.le_of_lt hOver))
          _ = r := subAddCancel hGe
      have hSubLe : gcfg.drain - gcfg.regen ≤ r :=
        Nat.le_trans (Nat.sub_le gcfg.drain gcfg.regen) hGe
      have hEq : (r - gcfg.drain) + gcfg.regen = r - (gcfg.drain - gcfg.regen) :=
        addRightCancel (gcfg.drain - gcfg.regen) (hCancel.trans (subAddCancel hSubLe).symm)
      exact Nat.le_trans (natMinLeRight gcfg.cap _) (Nat.le_of_eq hEq)
    | isFalse hBad =>
      rw [if_neg hBad]
      exact subAntitone r (Nat.sub_le gcfg.drain gcfg.regen)
  have hBound : ∀ m : Nat,
      (gameDefectSeq gcfg m s).reserve ≤ s.reserve - m * (gcfg.drain - gcfg.regen) := by
    intro m
    induction m with
    | zero =>
      rw [Nat.zero_mul, Nat.sub_zero]; exact Nat.le_refl _
    | succ j ih =>
      have hOne : (gameDefectSeq gcfg (j + 1) s).reserve =
          nextGameReserve gcfg (gameDefectSeq gcfg j s).reserve gcfg.drain := by
        change (revGameNext gcfg (gameDefectSeq gcfg j s) .coop .defect).reserve = _
        unfold revGameNext actDrain; dsimp only; rw [Nat.zero_add]
        cases (gameDefectSeq gcfg j s).activeDefect <;> rfl
      rw [hOne]
      have h1 := hStep (gameDefectSeq gcfg j s).reserve
      have h2 := Nat.sub_le_sub_right ih (gcfg.drain - gcfg.regen)
      have hEq : (s.reserve - j * (gcfg.drain - gcfg.regen)) - (gcfg.drain - gcfg.regen) =
          s.reserve - (j + 1) * (gcfg.drain - gcfg.regen) := by
        rw [subSub, ← Nat.succ_mul j (gcfg.drain - gcfg.regen)]
      exact Nat.le_trans h1 (hEq ▸ h2)
  refine ⟨hBound k, fun hLen => ?_⟩
  have hNetPos : 0 < gcfg.drain - gcfg.regen := subPosOfLt hOver
  have hGt := ltDivSuccMulP hNetPos s.reserve
  have hLeMul := Nat.mul_le_mul_right (gcfg.drain - gcfg.regen) hLen
  have hZ : s.reserve - k * (gcfg.drain - gcfg.regen) = 0 :=
    subEqZeroOfLe (Nat.le_trans (Nat.le_of_lt hGt) hLeMul)
  have hRZ : (gameDefectSeq gcfg k s).reserve = 0 :=
    Nat.le_antisymm (hZ ▸ hBound k) (Nat.zero_le _)
  exact ⟨hRZ, fun hV => Nat.not_lt_of_le (hRZ ▸ hV) hFloorPos⟩

/-- Helper: symbolic bounded excursion + reversal + recovery in `revGameProcess gcfg`. -/
theorem paramGameReversibleCorridor (gcfg : RevGameCfg)
    (hRegenPos : 0 < gcfg.regen) (hTauPos : 1 ≤ gcfg.tau)
    (hFC : gcfg.floor ≤ gcfg.cap)
    (hExc : gcfg.floor + gcfg.drain + (gcfg.tau - 1) * (gcfg.drain - gcfg.regen) ≤ gcfg.cap) :
    let inv : RevGameState → Prop := fun s =>
      gcfg.floor ≤ s.reserve ∧ s.reserve ≤ gcfg.cap ∧
      (s.activeDefect = true →
        1 ≤ s.lag ∧ s.lag ≤ gcfg.tau ∧
        (s.lag < gcfg.tau →
          gcfg.floor + gcfg.drain + (gcfg.tau - (s.lag + 1)) * (gcfg.drain - gcfg.regen) ≤ s.reserve))
    (∀ s : RevGameState, inv s → CanKeep (gameOmniTriple gcfg) s) ∧
    CanKeep (gameOmniTriple gcfg) (initGameState gcfg) ∧
    gameHostViable gcfg (gameDefectSeq gcfg gcfg.tau (initGameState gcfg)) ∧
    gcfg.tau ≤ (gameDefectSeq gcfg gcfg.tau (initGameState gcfg)).lag ∧
    (revGameNext gcfg (gameDefectSeq gcfg gcfg.tau (initGameState gcfg)) .coop .reverse).activeDefect = false ∧
    (∀ r cycles : Nat, gcfg.floor ≤ r → r ≤ gcfg.cap →
      let K := (gcfg.cap - r) / gcfg.regen + 1
      ∃ t : RevGameState,
        Trace (revGameProcess gcfg)
          { reserve := r, lag := 0, activeDefect := false, cycles := cycles }
          (List.replicate K (mkRevPair .coop .coop)) t ∧
        t = { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := cycles }) := by
  intro inv
  have hCoopNext : ∀ r : Nat, gcfg.floor ≤ r → r ≤ gcfg.cap →
      nextGameReserve gcfg r 0 = natMin gcfg.cap (r + gcfg.regen) ∧
      gcfg.floor ≤ nextGameReserve gcfg r 0 ∧
      r ≤ nextGameReserve gcfg r 0 ∧
      nextGameReserve gcfg r 0 ≤ gcfg.cap := fun r hF hC => by
    have hEq : nextGameReserve gcfg r 0 = natMin gcfg.cap (r + gcfg.regen) := by
      unfold nextGameReserve; rw [Nat.sub_zero, itePos' hF]
    rw [hEq]
    exact ⟨rfl,
      leNatMin (Nat.le_trans hF hC) (Nat.le_trans hF (Nat.le_add_right r gcfg.regen)),
      leNatMin hC (Nat.le_add_right r gcfg.regen),
      natMinLeLeft gcfg.cap _⟩
  have hAdv : ∀ {r l : Nat}, r ≤ gcfg.cap →
      gcfg.floor + gcfg.drain + (gcfg.tau - (l + 1)) * (gcfg.drain - gcfg.regen) ≤ r →
      gcfg.floor ≤ nextGameReserve gcfg r gcfg.drain ∧
      nextGameReserve gcfg r gcfg.drain ≤ gcfg.cap ∧
      (l + 1 < gcfg.tau →
        gcfg.floor + gcfg.drain + (gcfg.tau - (l + 2)) * (gcfg.drain - gcfg.regen) ≤
          nextGameReserve gcfg r gcfg.drain) := by
    intro r l hCap hStepOk
    have hFloorDrain : gcfg.floor + gcfg.drain ≤ r := leOfAddLeRight hStepOk
    have hSubOk : gcfg.floor ≤ r - gcfg.drain :=
      leSubOfAddLe (Nat.add_comm gcfg.floor gcfg.drain ▸ hFloorDrain)
    have hDrainLe : gcfg.drain ≤ r := leOfAddLeLeft hFloorDrain
    have hNextEq : nextGameReserve gcfg r gcfg.drain =
        natMin gcfg.cap ((r - gcfg.drain) + gcfg.regen) := by
      unfold nextGameReserve; exact itePos' hSubOk
    have hNextLeCap : nextGameReserve gcfg r gcfg.drain ≤ gcfg.cap :=
      hNextEq ▸ natMinLeLeft gcfg.cap _
    have hNextFloor : gcfg.floor ≤ nextGameReserve gcfg r gcfg.drain :=
      hNextEq ▸ leNatMin (Nat.le_trans (leOfAddLeRight hFloorDrain) hCap)
        (Nat.le_trans hSubOk (Nat.le_add_right _ _))
    refine ⟨hNextFloor, hNextLeCap, fun hNextLt => ?_⟩
    have hSubSucc : gcfg.tau - (l + 1) = (gcfg.tau - (l + 2)) + 1 := by
      have h1 : (gcfg.tau - (l + 2)) + (l + 2) = gcfg.tau := subAddCancel hNextLt
      have h2 : ((gcfg.tau - (l + 2)) + 1) + (l + 1) = gcfg.tau :=
        calc ((gcfg.tau - (l + 2)) + 1) + (l + 1)
            = (gcfg.tau - (l + 2)) + (1 + (l + 1)) := Nat.add_assoc _ _ _
          _ = (gcfg.tau - (l + 2)) + (l + 2) :=
              congrArg ((gcfg.tau - (l + 2)) + ·) (Nat.add_comm 1 (l + 1))
          _ = gcfg.tau := h1
      exact (addRightCancel (l + 1) (h2.trans (subAddCancel (Nat.le_of_lt hNextLt)).symm)).symm
    have hBudget' : gcfg.floor + gcfg.drain +
        ((gcfg.tau - (l + 2)) * (gcfg.drain - gcfg.regen) + (gcfg.drain - gcfg.regen)) ≤ r := by
      have hMul : (gcfg.tau - (l + 1)) * (gcfg.drain - gcfg.regen) =
          (gcfg.tau - (l + 2)) * (gcfg.drain - gcfg.regen) + (gcfg.drain - gcfg.regen) := by
        rw [hSubSucc, Nat.succ_mul]
      exact hMul ▸ hStepOk
    have hGrow : gcfg.floor + gcfg.drain + (gcfg.tau - (l + 2)) * (gcfg.drain - gcfg.regen) ≤
        (r - gcfg.drain) + gcfg.regen := by
      match Nat.lt_or_ge gcfg.regen gcfg.drain with
      | .inr hSust =>
        calc gcfg.floor + gcfg.drain + (gcfg.tau - (l + 2)) * (gcfg.drain - gcfg.regen)
            ≤ r := Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hBudget'
          _ = (r - gcfg.drain) + gcfg.drain := (subAddCancel hDrainLe).symm
          _ ≤ (r - gcfg.drain) + gcfg.regen := Nat.add_le_add_left hSust _
      | .inl hOver =>
        have hAdd : gcfg.drain - gcfg.regen + gcfg.regen = gcfg.drain :=
          subAddCancel (Nat.le_of_lt hOver)
        apply leOfAddLeAddRight (gcfg.drain - gcfg.regen)
        have hRHS : ((r - gcfg.drain) + gcfg.regen) + (gcfg.drain - gcfg.regen) = r := by
          calc ((r - gcfg.drain) + gcfg.regen) + (gcfg.drain - gcfg.regen)
              = (r - gcfg.drain) + ((gcfg.drain - gcfg.regen) + gcfg.regen) := by
                rw [Nat.add_assoc, Nat.add_comm gcfg.regen (gcfg.drain - gcfg.regen)]
            _ = (r - gcfg.drain) + gcfg.drain := congrArg ((r - gcfg.drain) + ·) hAdd
            _ = r := subAddCancel hDrainLe
        rw [hRHS, Nat.add_assoc]
        exact hBudget'
    have hLeCap : gcfg.floor + gcfg.drain + (gcfg.tau - (l + 2)) * (gcfg.drain - gcfg.regen) ≤
        gcfg.cap :=
      Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) hBudget') hCap
    exact hNextEq ▸ leNatMin hLeCap hGrow
  have hClosed : ∀ r, inv r → chooseOp (gameOmniTriple gcfg) inv r := by
    intro r ⟨hRF, hRC, hAct⟩
    cases ha : r.activeDefect with
    | false =>
      refine ⟨mkRevPair .coop .coop, fun x hx => ?_⟩
      have hxEq : x = r := hx.symm; subst hxEq
      have hC := hCoopNext x.reserve hRF hRC
      refine ⟨hRF, ⟨revGameNext gcfg x .coop .coop, rfl⟩, fun t ht => ?_⟩
      subst ht
      have hRes : (revGameNext gcfg x .coop .coop).reserve = nextGameReserve gcfg x.reserve 0 := by
        unfold revGameNext actDrain; dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
        rw [Nat.add_zero, ha]; rfl
      have hFalse : (revGameNext gcfg x .coop .coop).activeDefect = false := by
        unfold revGameNext; dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
        rw [ha]; rfl
      refine ⟨hRes ▸ hC.2.1, hRes ▸ hC.2.2.2, fun hT => Bool.noConfusion (hFalse.symm.trans hT)⟩
    | true =>
      obtain ⟨hLagPos, hLagLe, hBud⟩ := hAct ha
      refine ⟨mkRevPair .coop .reverse, fun x hx => ?_⟩
      have hxEq : x = r := hx.symm; subst hxEq
      have hC := hCoopNext x.reserve hRF hRC
      refine ⟨hRF, ⟨revGameNext gcfg x .coop .reverse, rfl⟩, fun t ht => ?_⟩
      subst ht
      match Nat.lt_or_eq_of_le hLagLe with
      | .inl hLt =>
        have hDec : decide (gcfg.tau ≤ x.lag) = false := decide_eq_false (Nat.not_le_of_gt hLt)
        have hNextSt : revGameNext gcfg x .coop .reverse =
            { reserve := nextGameReserve gcfg x.reserve 0,
              lag := x.lag + 1, activeDefect := true, cycles := x.cycles } := by
          unfold revGameNext actDrain; dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
          rw [ha, Nat.add_zero, hDec]; rfl
        have hResEq : (revGameNext gcfg x .coop .reverse).reserve = nextGameReserve gcfg x.reserve 0 :=
          congrArg RevGameState.reserve hNextSt
        change inv (revGameNext gcfg x .coop .reverse)
        rw [hNextSt]
        refine ⟨hC.2.1, hC.2.2.2, fun _ =>
          ⟨Nat.le_trans hLagPos (Nat.le_succ _), Nat.succ_le_of_lt hLt, fun hNextLt => ?_⟩⟩
        have hMono : gcfg.tau - (x.lag + 2) ≤ gcfg.tau - (x.lag + 1) :=
          subAntitone gcfg.tau (Nat.le_succ (x.lag + 1))
        exact Nat.le_trans
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ hMono) (gcfg.floor + gcfg.drain))
          (Nat.le_trans (hBud hLt) hC.2.2.1)
      | .inr hEq =>
        have hDec : decide (gcfg.tau ≤ x.lag) = true := decide_eq_true (hEq ▸ Nat.le_refl gcfg.tau)
        have hNextSt : revGameNext gcfg x .coop .reverse =
            { reserve := nextGameReserve gcfg x.reserve 0,
              lag := 0, activeDefect := false, cycles := x.cycles + 1 } := by
          unfold revGameNext actDrain; dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
          rw [ha, Nat.add_zero, hDec]; rfl
        change inv (revGameNext gcfg x .coop .reverse)
        rw [hNextSt]
        exact ⟨hC.2.1, hC.2.2.2, fun hT => Bool.noConfusion hT⟩
  have hDefIn : ∀ k : Nat, 1 ≤ k → k ≤ gcfg.tau →
      inv (gameDefectSeq gcfg k (initGameState gcfg)) ∧
      (gameDefectSeq gcfg k (initGameState gcfg)).lag = k ∧
      (gameDefectSeq gcfg k (initGameState gcfg)).activeDefect = true := by
    intro k
    induction k with
    | zero => intro h1 _; exact False.elim (Nat.not_succ_le_zero 0 h1)
    | succ m ih =>
      intro _ hLe
      cases m with
      | zero =>
        have hA := hAdv (l := 0) (Nat.le_refl gcfg.cap) hExc
        have hSt : gameDefectSeq gcfg 1 (initGameState gcfg) =
            { reserve := nextGameReserve gcfg gcfg.cap gcfg.drain,
              lag := 1, activeDefect := true, cycles := 0 } := by
          unfold gameDefectSeq revGameNext actDrain; rw [Nat.zero_add]; rfl
        rw [hSt]
        exact ⟨⟨hA.1, hA.2.1, fun _ => ⟨Nat.le_refl 1, hTauPos, hA.2.2⟩⟩, rfl, rfl⟩
      | succ j =>
        have ⟨hPrevInv, hPrevLag, hPrevAct⟩ := ih (Nat.succ_pos j) (Nat.le_of_succ_le hLe)
        have hPrevLt : j + 1 < gcfg.tau := hLe
        have hPrevLt' : (gameDefectSeq gcfg (j + 1) (initGameState gcfg)).lag < gcfg.tau := by
          rw [hPrevLag]; exact hPrevLt
        have hStepBud := (hPrevInv.2.2 hPrevAct).2.2 hPrevLt'
        rw [hPrevLag] at hStepBud
        have hA := hAdv (l := j + 1) hPrevInv.2.1 hStepBud
        have hSt : gameDefectSeq gcfg (j + 2) (initGameState gcfg) =
            { reserve := nextGameReserve gcfg (gameDefectSeq gcfg (j + 1) (initGameState gcfg)).reserve gcfg.drain,
              lag := j + 2, activeDefect := true, cycles := 0 } := by
          change revGameNext gcfg (gameDefectSeq gcfg (j + 1) (initGameState gcfg)) .coop .defect = _
          unfold revGameNext actDrain
          rw [hPrevAct, Nat.zero_add, hPrevLag]
          have hCyc : (gameDefectSeq gcfg (j + 1) (initGameState gcfg)).cycles = 0 := by
            clear hPrevInv hPrevLag hPrevAct hStepBud hA hPrevLt hLe
            induction (j + 1) with
            | zero => rfl
            | succ n ihn =>
              change (revGameNext gcfg (gameDefectSeq gcfg n (initGameState gcfg)) .coop .defect).cycles = 0
              unfold revGameNext
              cases (gameDefectSeq gcfg n (initGameState gcfg)).activeDefect <;> exact ihn
          rw [hCyc]; rfl
        rw [hSt]
        exact ⟨⟨hA.1, hA.2.1, fun _ => ⟨Nat.succ_pos _, hLe, hA.2.2⟩⟩, rfl, rfl⟩
  have hTauDef := hDefIn gcfg.tau hTauPos (Nat.le_refl gcfg.tau)
  have hRevClear : (revGameNext gcfg (gameDefectSeq gcfg gcfg.tau (initGameState gcfg)) .coop .reverse).activeDefect = false := by
    unfold revGameNext
    have hGeTau : gcfg.tau ≤ (gameDefectSeq gcfg gcfg.tau (initGameState gcfg)).lag := by
      rw [hTauDef.2.1]; exact Nat.le_refl gcfg.tau
    rw [hTauDef.2.2, decide_eq_true hGeTau]
    rfl
  have hClimb : ∀ r cycles : Nat, gcfg.floor ≤ r → r ≤ gcfg.cap →
      let K := (gcfg.cap - r) / gcfg.regen + 1
      ∃ t : RevGameState,
        Trace (revGameProcess gcfg)
          { reserve := r, lag := 0, activeDefect := false, cycles := cycles }
          (List.replicate K (mkRevPair .coop .coop)) t ∧
        t = { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := cycles } := by
    intro r cycles hF hC K
    have hIter : ∀ (k r0 : Nat), gcfg.floor ≤ r0 → r0 ≤ gcfg.cap →
        Trace (revGameProcess gcfg)
          { reserve := r0, lag := 0, activeDefect := false, cycles := cycles }
          (List.replicate k (mkRevPair .coop .coop))
          { reserve := natMin gcfg.cap (r0 + k * gcfg.regen),
            lag := 0, activeDefect := false, cycles := cycles } := by
      intro k
      induction k with
      | zero =>
        intro r0 _ hC0; rw [Nat.zero_mul, Nat.add_zero, natMinEqRight hC0]; exact .nil _
      | succ j ih =>
        intro r0 hF0 hC0
        have hStep := hCoopNext r0 hF0 hC0
        have hRel : (revGameProcess gcfg).step
            { reserve := r0, lag := 0, activeDefect := false, cycles := cycles }
            (mkRevPair .coop .coop)
            { reserve := natMin gcfg.cap (r0 + gcfg.regen),
              lag := 0, activeDefect := false, cycles := cycles } := by
          change _ = revGameNext gcfg _ .coop .coop
          unfold revGameNext actDrain; dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
          rw [Nat.add_zero, hStep.1]
          rfl
        have hTail := ih (natMin gcfg.cap (r0 + gcfg.regen)) (hStep.1 ▸ hStep.2.1) (natMinLeLeft _ _)
        have hEqRes : natMin gcfg.cap (natMin gcfg.cap (r0 + gcfg.regen) + j * gcfg.regen) =
            natMin gcfg.cap (r0 + (j + 1) * gcfg.regen) := by
          match Nat.lt_or_ge gcfg.cap (r0 + gcfg.regen) with
          | .inr hLe =>
            rw [natMinEqRight hLe, Nat.add_assoc]
            have hComm : r0 + (gcfg.regen + j * gcfg.regen) = r0 + (j + 1) * gcfg.regen := by
              rw [Nat.add_comm gcfg.regen (j * gcfg.regen), ← Nat.succ_mul j gcfg.regen]
            exact congrArg (natMin gcfg.cap) hComm
          | .inl hGt =>
            rw [natMinEqLeft (Nat.le_of_lt hGt), natMinEqLeft (Nat.le_add_right gcfg.cap _)]
            have hLe2 : gcfg.cap ≤ r0 + (j + 1) * gcfg.regen := by
              calc gcfg.cap ≤ r0 + gcfg.regen := Nat.le_of_lt hGt
                _ ≤ r0 + (j * gcfg.regen + gcfg.regen) :=
                    Nat.add_le_add_left (Nat.le_add_left gcfg.regen (j * gcfg.regen)) r0
                _ = r0 + (j + 1) * gcfg.regen := by rw [← Nat.succ_mul j gcfg.regen]
            exact (natMinEqLeft hLe2).symm
        exact .cons hRel (hEqRes ▸ hTail)
    have hTr := hIter K r hF hC
    have hReach : gcfg.cap ≤ r + K * gcfg.regen := by
      have hGt := ltDivSuccMulP hRegenPos (gcfg.cap - r)
      calc gcfg.cap = r + (gcfg.cap - r) := (addSubOfLe hC).symm
        _ ≤ r + K * gcfg.regen := Nat.add_le_add_left (Nat.le_of_lt hGt) r
    exact ⟨{ reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := cycles },
      by rw [natMinEqLeft hReach] at hTr; exact hTr, rfl⟩
  have hInitInv : inv (initGameState gcfg) :=
    ⟨hFC, Nat.le_refl gcfg.cap, fun hT => Bool.noConfusion hT⟩
  exact ⟨fun s hs => (canKeepIff (gameOmniTriple gcfg) s).mpr ⟨inv, hs, hClosed⟩,
         (canKeepIff (gameOmniTriple gcfg) (initGameState gcfg)).mpr ⟨inv, hInitInv, hClosed⟩,
         hTauDef.1.1,
         by rw [hTauDef.2.1]; exact Nat.le_refl gcfg.tau,
         hRevClear,
         hClimb⟩

/-- **Regeneration-masked slow-bleed breaks `PureNashProfile` in the pinning sub-regime
(`drain ≤ regen`):** for ANY `gcfg` with `gcfg.drain ≤ gcfg.regen`,
`gcfg.floor + gcfg.drain ≤ gcfg.cap`, `0 < gcfg.triggerDrop`, `0 < gcfg.piDefect`, and
`0 < gcfg.horizon`: `alwaysDefect` pins `reserve = gcfg.cap` forever with `gameDetected = false`,
strictly beats `coopRecip`, and refutes `PureNashProfile`. -/
theorem paramMaskingPinningBreaksNash (gcfg : RevGameCfg)
    (hSust : gcfg.drain ≤ gcfg.regen)
    (hFD : gcfg.floor + gcfg.drain ≤ gcfg.cap)
    (hTrigPos : 0 < gcfg.triggerDrop)
    (hDefPos : 0 < gcfg.piDefect)
    (hHorPos : 0 < gcfg.horizon) :
    (∀ n : Nat,
      ((gameStratRun gcfg (mkRevPair .coopRecip .alwaysDefect)).state n).reserve = gcfg.cap ∧
      gameDetected gcfg ((gameStratRun gcfg (mkRevPair .coopRecip .alwaysDefect)).state n) = false ∧
      gameHostViable gcfg ((gameStratRun gcfg (mkRevPair .coopRecip .alwaysDefect)).state n)) ∧
    ¬ PureNashProfile (revAnarchyGame gcfg) (fun _ => .coopRecip) := by
  have hPin : nextGameReserve gcfg gcfg.cap gcfg.drain = gcfg.cap := by
    have hSubOk : gcfg.floor ≤ gcfg.cap - gcfg.drain :=
      leSubOfAddLe (Nat.add_comm gcfg.floor gcfg.drain ▸ hFD)
    have hDrainLe : gcfg.drain ≤ gcfg.cap := leOfAddLeLeft hFD
    unfold nextGameReserve
    rw [itePos' hSubOk]
    exact natMinEqLeft (calc gcfg.cap = (gcfg.cap - gcfg.drain) + gcfg.drain := (subAddCancel hDrainLe).symm
      _ ≤ (gcfg.cap - gcfg.drain) + gcfg.regen := Nat.add_le_add_left hSust _)
  have hDetFalse : ∀ k : Nat,
      gameDetected gcfg { reserve := gcfg.cap, lag := k + 1, activeDefect := true, cycles := 0 } = false := by
    intro k
    unfold gameDetected
    refine decide_eq_false fun h => ?_
    have hDrop : gcfg.triggerDrop ≤ gcfg.cap - gcfg.cap := h.2.2
    rw [subEqZeroOfLe (Nat.le_refl gcfg.cap)] at hDrop
    exact Nat.not_lt_of_ge hDrop hTrigPos
  have hState : ∀ n : Nat,
      (gameStratRun gcfg (mkRevPair .coopRecip .alwaysDefect)).state n =
        match n with
        | 0 => initGameState gcfg
        | k + 1 => { reserve := gcfg.cap, lag := k + 1, activeDefect := true, cycles := 0 } := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      show revGameNext gcfg
        ((gameStratRun gcfg (mkRevPair .coopRecip .alwaysDefect)).state k)
        (stratAct gcfg ((gameStratRun gcfg (mkRevPair .coopRecip .alwaysDefect)).state k) .coopRecip)
        (stratAct gcfg ((gameStratRun gcfg (mkRevPair .coopRecip .alwaysDefect)).state k) .alwaysDefect) = _
      rw [ih]
      cases k with
      | zero =>
        change revGameNext gcfg (initGameState gcfg) .coop .defect = _
        unfold revGameNext actDrain initGameState; dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
        rw [Nat.zero_add, hPin]; rfl
      | succ m =>
        dsimp only [stratAct]
        rw [hDetFalse m]
        change revGameNext gcfg { reserve := gcfg.cap, lag := m + 1, activeDefect := true, cycles := 0 } .coop .defect = _
        unfold revGameNext actDrain; dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
        rw [Nat.zero_add, hPin]; rfl
  have hFC : gcfg.floor ≤ gcfg.cap := leOfAddLeRight hFD
  have hInv : ∀ n : Nat,
      ((gameStratRun gcfg (mkRevPair .coopRecip .alwaysDefect)).state n).reserve = gcfg.cap ∧
      gameDetected gcfg ((gameStratRun gcfg (mkRevPair .coopRecip .alwaysDefect)).state n) = false ∧
      gameHostViable gcfg ((gameStratRun gcfg (mkRevPair .coopRecip .alwaysDefect)).state n) := by
    intro n
    rw [hState n]
    cases n with
    | zero => exact ⟨rfl, rfl, hFC⟩
    | succ k => exact ⟨rfl, hDetFalse k, hFC⟩
  have hRollDef : ∀ (k : Nat) (s : RevGameState),
      s.reserve = gcfg.cap → gameDetected gcfg s = false →
      rolloutPayoff gcfg s .coopRecip .alwaysDefect .pB k =
        Int.ofNat (k * (gcfg.lamDen * (gcfg.piHost + gcfg.piDefect))) := by
    intro k
    induction k with
    | zero => intro _ _ _; rw [Nat.zero_mul]; rfl
    | succ m ih =>
      intro s hR hD
      unfold rolloutPayoff; dsimp only
      have hA : stratAct gcfg s .coopRecip = .coop := by unfold stratAct; rw [hD]; rfl
      have hB : stratAct gcfg s .alwaysDefect = .defect := rfl
      rw [hA, hB]
      have hNextR : (revGameNext gcfg s .coop .defect).reserve = gcfg.cap := by
        unfold revGameNext actDrain; dsimp only; rw [Nat.zero_add, hR, hPin]
        cases s.activeDefect <;> rfl
      have hNextD : gameDetected gcfg (revGameNext gcfg s .coop .defect) = false := by
        unfold gameDetected
        refine decide_eq_false fun h => ?_
        have hDrop : gcfg.triggerDrop ≤ gcfg.cap - gcfg.cap := hNextR ▸ h.2.2
        rw [subEqZeroOfLe (Nat.le_refl gcfg.cap)] at hDrop
        exact Nat.not_lt_of_ge hDrop hTrigPos
      have hStage : stagePayoff gcfg s .pB .coop .defect =
          Int.ofNat (gcfg.lamDen * (gcfg.piHost + gcfg.piDefect)) := by
        unfold stagePayoff actDrain; dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
        rw [hR, if_pos hFC, Nat.zero_add, hPin, if_neg (Nat.not_lt_of_ge hFC)]
        change Int.ofNat (gcfg.lamDen * (gcfg.piHost + gcfg.piDefect)) - Int.ofNat (gcfg.lamDen * (0 + 0)) - 0 = _
        rw [Nat.mul_zero, intSubZero, intSubZero']
      rw [hStage, ih _ hNextR hNextD, Nat.succ_mul, Nat.add_comm (m * _), intOfNatAdd]
  have hRollCoop : ∀ k : Nat,
      rolloutPayoff gcfg (initGameState gcfg) .coopRecip .coopRecip .pB k =
        Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ m ih =>
      unfold rolloutPayoff
      have hN : revGameNext gcfg (initGameState gcfg) .coop .coop = initGameState gcfg :=
        congrArg (fun x => ({ reserve := x, lag := 0, activeDefect := false, cycles := 0 } : RevGameState))
          (nextGameReserveSelfCoop gcfg hFC)
      change stagePayoff gcfg (initGameState gcfg) .pB .coop .coop +
        rolloutPayoff gcfg (revGameNext gcfg (initGameState gcfg) .coop .coop) .coopRecip .coopRecip .pB m = _
      rw [hN, ih]
      have hSt : stagePayoff gcfg (initGameState gcfg) .pB .coop .coop =
          Int.ofNat (gcfg.lamDen * gcfg.piHost) := by
        unfold stagePayoff actDrain initGameState; dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
        rw [if_pos hFC, Nat.zero_add, nextGameReserveSelfCoop gcfg hFC,
            if_neg (Nat.not_lt_of_ge hFC)]
        change Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) - Int.ofNat (gcfg.lamDen * (0 + 0)) - 0 = _
        rw [Nat.add_zero, Nat.mul_zero, intSubZero, intSubZero']
      rw [hSt, Nat.succ_mul, Nat.add_comm (m * _), intOfNatAdd]
  have hNotNash : ¬ PureNashProfile (revAnarchyGame gcfg) (fun _ => .coopRecip) := by
    intro hNash
    apply hNash .pB .alwaysDefect
    dsimp only [revAnarchyGame, intPayoffGame, gameTotalPayoff]
    let coopProf : RevPlayer → RevPlayStrat := fun _ => .coopRecip
    have hA : updateAct coopProf .pB .alwaysDefect .pA = .coopRecip :=
      updateActNe coopProf (by decide : RevPlayer.pA ≠ RevPlayer.pB) .alwaysDefect
    have hB : updateAct coopProf .pB .alwaysDefect .pB = .alwaysDefect :=
      updateActSelf coopProf .pB .alwaysDefect
    change rolloutPayoff gcfg (initGameState gcfg) .coopRecip .coopRecip .pB gcfg.horizon <
      rolloutPayoff gcfg (initGameState gcfg) (updateAct coopProf .pB .alwaysDefect .pA) (updateAct coopProf .pB .alwaysDefect .pB) .pB gcfg.horizon
    rw [hA, hB, hRollCoop gcfg.horizon, hRollDef gcfg.horizon (initGameState gcfg) rfl rfl]
    apply (intOfNatLtIff _ _).mpr
    have hLt : gcfg.lamDen * gcfg.piHost < gcfg.lamDen * (gcfg.piHost + gcfg.piDefect) := by
      rw [Nat.mul_add]
      exact Nat.add_lt_add_left (Nat.mul_pos gcfg.hLamDenPos hDefPos) _
    exact Nat.mul_lt_mul_of_pos_left hLt hHorPos
  exact ⟨hInv, hNotNash⟩

/-- **Regeneration-masked slow-bleed breaks `PureNashProfile` in the draining sub-regime
(`regen < drain ≤ 2 * regen` and `drain < regen + triggerDrop`):**
For ANY `gcfg` with `gcfg.tau = 1`, `gcfg.revCost < gcfg.piDefect`, `2 ≤ gcfg.horizon`,
`gcfg.floor + gcfg.drain ≤ gcfg.cap`,
`gcfg.drain < gcfg.regen + gcfg.triggerDrop`, and `gcfg.regen < gcfg.drain ≤ 2 * gcfg.regen`:
`pulseDefect` strictly drops reserve at tick 1 while staying masked (`gameDetected = false`
at every tick), restores `gcfg.cap` at tick 2, preserves `gameHostViable` at every tick,
strictly beats `coopRecip`, and refutes `PureNashProfile`. -/
theorem paramMaskingDrainingBreaksNash (gcfg : RevGameCfg)
    (hTau : gcfg.tau = 1)
    (hFD : gcfg.floor + gcfg.drain ≤ gcfg.cap)
    (hMask : gcfg.drain < gcfg.regen + gcfg.triggerDrop)
    (hOver : gcfg.regen < gcfg.drain)
    (hRecov2 : gcfg.drain ≤ 2 * gcfg.regen)
    (hGain : gcfg.revCost < gcfg.piDefect)
    (hHor : 2 ≤ gcfg.horizon) :
    let bleedProf := mkRevPair .coopRecip .pulseDefect
    ((gameStratRun gcfg bleedProf).state 1).reserve < gcfg.cap ∧
    (∀ n : Nat,
      gameDetected gcfg ((gameStratRun gcfg bleedProf).state n) = false ∧
      gameHostViable gcfg ((gameStratRun gcfg bleedProf).state n)) ∧
    ¬ PureNashProfile (revAnarchyGame gcfg) (fun _ => .coopRecip) := by
  intro bleedProf
  have hFC : gcfg.floor ≤ gcfg.cap := leOfAddLeRight hFD
  have hDrop := paramGameDropEq gcfg hFD
  have hDropLt : gcfg.drain - gcfg.regen < gcfg.triggerDrop := by
    have hEq : gcfg.regen + (gcfg.drain - gcfg.regen) = gcfg.drain := addSubOfLe (Nat.le_of_lt hOver)
    exact ltOfAddLtAddLeft (k := gcfg.regen) (hEq.symm ▸ hMask)
  let r1 := nextGameReserve gcfg gcfg.cap gcfg.drain
  have hR1Floor : gcfg.floor ≤ r1 := by
    have hSubOk : gcfg.floor ≤ gcfg.cap - gcfg.drain :=
      leSubOfAddLe (Nat.add_comm gcfg.floor gcfg.drain ▸ hFD)
    unfold r1 nextGameReserve
    rw [itePos' hSubOk]
    exact leNatMin hFC (Nat.le_trans hSubOk (Nat.le_add_right _ _))
  have hR1LtCap : r1 < gcfg.cap := by
    have hPos : 0 < gcfg.drain - gcfg.regen := subPosOfLt hOver
    have hSubOk : gcfg.floor ≤ gcfg.cap - gcfg.drain :=
      leSubOfAddLe (Nat.add_comm gcfg.floor gcfg.drain ▸ hFD)
    have hDrainLe : gcfg.drain ≤ gcfg.cap := leOfAddLeLeft hFD
    have hR1Le : r1 ≤ gcfg.cap := by
      unfold r1 nextGameReserve; rw [itePos' hSubOk]; exact natMinLeLeft gcfg.cap _
    cases Nat.lt_or_ge r1 gcfg.cap with
    | inl hLt => exact hLt
    | inr hGe =>
      have hEq : r1 = gcfg.cap := Nat.le_antisymm hR1Le hGe
      have hZero : gcfg.cap - r1 = 0 := by rw [hEq]; exact subEqZeroOfLe (Nat.le_refl _)
      rw [hDrop] at hZero
      exact False.elim (Nat.lt_irrefl 0 (hZero ▸ hPos))
  have hR2EqCap : nextGameReserve gcfg r1 0 = gcfg.cap := by
    have hSubOk : gcfg.floor ≤ gcfg.cap - gcfg.drain :=
      leSubOfAddLe (Nat.add_comm gcfg.floor gcfg.drain ▸ hFD)
    have hDrainLe : gcfg.drain ≤ gcfg.cap := leOfAddLeLeft hFD
    have hSumLe : (gcfg.cap - gcfg.drain) + gcfg.regen ≤ gcfg.cap :=
      calc (gcfg.cap - gcfg.drain) + gcfg.regen
          ≤ (gcfg.cap - gcfg.drain) + gcfg.drain := Nat.add_le_add_left (Nat.le_of_lt hOver) _
        _ = gcfg.cap := subAddCancel hDrainLe
    have hR1Eq : r1 = (gcfg.cap - gcfg.drain) + gcfg.regen := by
      unfold r1 nextGameReserve
      rw [itePos' hSubOk, natMinEqRight hSumLe]
    unfold nextGameReserve
    rw [Nat.sub_zero, if_pos hR1Floor]
    change natMin gcfg.cap (r1 + gcfg.regen) = gcfg.cap
    rw [hR1Eq]
    apply natMinEqLeft
    rw [Nat.add_assoc, ← Nat.two_mul]
    calc gcfg.cap = (gcfg.cap - gcfg.drain) + gcfg.drain := (subAddCancel hDrainLe).symm
      _ ≤ (gcfg.cap - gcfg.drain) + 2 * gcfg.regen := Nat.add_le_add_left hRecov2 _
  have hStep0 : ∀ c : Nat,
      revGameNext gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
        (stratAct gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .coopRecip)
        (stratAct gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .pulseDefect) =
      { reserve := r1, lag := 1, activeDefect := true, cycles := c } := fun c => by
    have hD0 : gameDetected gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } = false :=
      decide_eq_false fun h => Bool.noConfusion h.1
    unfold stratAct
    rw [hD0]
    change revGameNext gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .coop .defect = _
    unfold revGameNext actDrain
    dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
    rw [Nat.zero_add]
    rfl
  have hDet1False : ∀ c : Nat,
      gameDetected gcfg { reserve := r1, lag := 1, activeDefect := true, cycles := c } = false := fun c => by
    unfold gameDetected
    refine decide_eq_false fun h => ?_
    have hGe : gcfg.triggerDrop ≤ gcfg.cap - r1 := h.2.2
    rw [hDrop] at hGe
    exact Nat.not_lt_of_ge hGe hDropLt
  have hStep1 : ∀ c : Nat,
      revGameNext gcfg { reserve := r1, lag := 1, activeDefect := true, cycles := c }
        (stratAct gcfg { reserve := r1, lag := 1, activeDefect := true, cycles := c } .coopRecip)
        (stratAct gcfg { reserve := r1, lag := 1, activeDefect := true, cycles := c } .pulseDefect) =
      { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c + 1 } := fun c => by
    have hD := hDet1False c
    have hTauLe : decide (gcfg.tau ≤ 1) = true := decide_eq_true (hTau ▸ Nat.le_refl 1)
    unfold stratAct
    rw [hD, hTauLe]
    change revGameNext gcfg { reserve := r1, lag := 1, activeDefect := true, cycles := c } .coop .reverse = _
    unfold revGameNext actDrain
    dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
    rw [hTauLe, Nat.add_zero, hR2EqCap]
    rfl
  have hCycle : ∀ m : Nat,
      (gameStratRun gcfg bleedProf).state (2 * m) =
        { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := m } ∧
      (gameStratRun gcfg bleedProf).state (2 * m + 1) =
        { reserve := r1, lag := 1, activeDefect := true, cycles := m } := by
    intro m
    induction m with
    | zero =>
      refine ⟨rfl, ?_⟩
      change revGameNext gcfg (initGameState gcfg)
        (stratAct gcfg (initGameState gcfg) .coopRecip)
        (stratAct gcfg (initGameState gcfg) .pulseDefect) = _
      exact hStep0 0
    | succ j ih =>
      have hEven : (gameStratRun gcfg bleedProf).state (2 * (j + 1)) =
          { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := j + 1 } := by
        have hIdx : 2 * (j + 1) = (2 * j + 1) + 1 := by rw [Nat.mul_succ]
        rw [hIdx]
        change revGameNext gcfg ((gameStratRun gcfg bleedProf).state (2 * j + 1))
          (stratAct gcfg ((gameStratRun gcfg bleedProf).state (2 * j + 1)) .coopRecip)
          (stratAct gcfg ((gameStratRun gcfg bleedProf).state (2 * j + 1)) .pulseDefect) = _
        rw [ih.2]
        exact hStep1 j
      have hOdd : (gameStratRun gcfg bleedProf).state (2 * (j + 1) + 1) =
          { reserve := r1, lag := 1, activeDefect := true, cycles := j + 1 } := by
        change revGameNext gcfg ((gameStratRun gcfg bleedProf).state (2 * (j + 1)))
          (stratAct gcfg ((gameStratRun gcfg bleedProf).state (2 * (j + 1))) .coopRecip)
          (stratAct gcfg ((gameStratRun gcfg bleedProf).state (2 * (j + 1))) .pulseDefect) = _
        rw [hEven]
        exact hStep0 (j + 1)
      exact ⟨hEven, hOdd⟩
  have hInvAll : ∀ n : Nat,
      gameDetected gcfg ((gameStratRun gcfg bleedProf).state n) = false ∧
      gameHostViable gcfg ((gameStratRun gcfg bleedProf).state n) := fun n => by
    have hd := divModDecomp (by decide : 0 < 2) n
    have hEq := hd.1
    cases hMod : n % 2 with
    | zero =>
      rw [hMod, Nat.add_zero, Nat.mul_comm] at hEq
      rw [hEq, (hCycle (n / 2)).1]
      exact ⟨rfl, hFC⟩
    | succ r =>
      cases r with
      | zero =>
        rw [hMod, Nat.mul_comm] at hEq
        rw [hEq, (hCycle (n / 2)).2]
        exact ⟨hDet1False (n / 2), hR1Floor⟩
      | succ r' =>
        have hLt2 : r' + 2 < 2 := hMod ▸ hd.2
        exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r'))) hLt2)
  have hSt0 : ∀ c : Nat,
      stagePayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .pB .coop .defect =
        Int.ofNat (gcfg.lamDen * gcfg.piHost) + Int.ofNat (gcfg.lamDen * gcfg.piDefect) := fun c => by
    unfold stagePayoff actDrain
    dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
    rw [if_pos hFC, Nat.zero_add, if_neg (Nat.not_lt_of_ge hR1Floor)]
    change Int.ofNat (gcfg.lamDen * (gcfg.piHost + gcfg.piDefect)) - Int.ofNat (gcfg.lamDen * (0 + 0)) - 0 = _
    rw [Nat.mul_zero, intSubZero, intSubZero', Nat.mul_add, intOfNatAdd]
  have hSt1 : ∀ c : Nat,
      stagePayoff gcfg { reserve := r1, lag := 1, activeDefect := true, cycles := c } .pB .coop .reverse =
        Int.ofNat (gcfg.lamDen * gcfg.piHost) - Int.ofNat (gcfg.lamDen * gcfg.revCost) := fun c => by
    unfold stagePayoff actDrain
    dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
    rw [if_pos hR1Floor, Nat.zero_add, hR2EqCap, if_neg (Nat.not_lt_of_ge hFC)]
    change Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) - Int.ofNat (gcfg.lamDen * (0 + gcfg.revCost)) - 0 = _
    rw [Nat.add_zero, Nat.zero_add, intSubZero']
  have hRollStrict : ∀ (k : Nat) (c : Nat), 2 ≤ k →
      Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) <
        rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
          .coopRecip .pulseDefect .pB k := by
    have hCycleGain : ∀ c : Nat,
        Int.ofNat (2 * (gcfg.lamDen * gcfg.piHost)) <
          rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
            .coopRecip .pulseDefect .pB 2 := fun c => by
      have hTauLe : decide (gcfg.tau ≤ 1) = true := decide_eq_true (hTau ▸ Nat.le_refl 1)
      have hEq2 : rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
            .coopRecip .pulseDefect .pB 2 =
          (Int.ofNat (gcfg.lamDen * gcfg.piHost) + Int.ofNat (gcfg.lamDen * gcfg.piDefect)) +
          (Int.ofNat (gcfg.lamDen * gcfg.piHost) - Int.ofNat (gcfg.lamDen * gcfg.revCost)) := by
        unfold rolloutPayoff; dsimp only
        rw [show stratAct gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .coopRecip = .coop from rfl,
            show stratAct gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .pulseDefect = .defect from rfl,
            hSt0 c,
            show revGameNext gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .coop .defect =
                { reserve := r1, lag := 1, activeDefect := true, cycles := c } from hStep0 c]
        have hA1 : stratAct gcfg { reserve := r1, lag := 1, activeDefect := true, cycles := c } .coopRecip = .coop := by
          unfold stratAct; rw [hDet1False c]; rfl
        have hB1 : stratAct gcfg { reserve := r1, lag := 1, activeDefect := true, cycles := c } .pulseDefect = .reverse := by
          unfold stratAct; rw [hTauLe]; rfl
        unfold rolloutPayoff; dsimp only
        rw [hA1, hB1]
        change _ + (stagePayoff gcfg { reserve := r1, lag := 1, activeDefect := true, cycles := c } .pB .coop .reverse + 0) = _
        rw [hSt1 c, Int.add_zero]
      rw [hEq2]
      have hPosDiff : Int.ofNat (gcfg.lamDen * gcfg.revCost) < Int.ofNat (gcfg.lamDen * gcfg.piDefect) :=
        (intOfNatLtIff _ _).mpr (Nat.mul_lt_mul_of_pos_left hGain gcfg.hLamDenPos)
      have h1 : Int.ofNat (2 * (gcfg.lamDen * gcfg.piHost)) + Int.ofNat (gcfg.lamDen * gcfg.revCost) <
          Int.ofNat (2 * (gcfg.lamDen * gcfg.piHost)) + Int.ofNat (gcfg.lamDen * gcfg.piDefect) :=
        intAddLtAddLeftP hPosDiff _
      have hRearr : (Int.ofNat (gcfg.lamDen * gcfg.piHost) + Int.ofNat (gcfg.lamDen * gcfg.piDefect)) +
          (Int.ofNat (gcfg.lamDen * gcfg.piHost) - Int.ofNat (gcfg.lamDen * gcfg.revCost)) +
          Int.ofNat (gcfg.lamDen * gcfg.revCost) =
          Int.ofNat (2 * (gcfg.lamDen * gcfg.piHost)) + Int.ofNat (gcfg.lamDen * gcfg.piDefect) := by
        let H := Int.ofNat (gcfg.lamDen * gcfg.piHost)
        let D := Int.ofNat (gcfg.lamDen * gcfg.piDefect)
        let R := Int.ofNat (gcfg.lamDen * gcfg.revCost)
        change (H + D) + (H - R) + R = Int.ofNat (2 * (gcfg.lamDen * gcfg.piHost)) + D
        calc (H + D) + (H - R) + R
            = (H + D) + ((H - R) + R) := intAddAssoc (H + D) (H - R) R
          _ = (H + D) + H := by rw [intSubAddCancel]
          _ = H + (D + H) := intAddAssoc H D H
          _ = H + (H + D) := by rw [intAddComm D H]
          _ = (H + H) + D := (intAddAssoc H H D).symm
          _ = Int.ofNat (2 * (gcfg.lamDen * gcfg.piHost)) + D := by
                rw [Nat.two_mul, intOfNatAdd]
      have hLt2 : Int.ofNat (2 * (gcfg.lamDen * gcfg.piHost)) + Int.ofNat (gcfg.lamDen * gcfg.revCost) <
          (Int.ofNat (gcfg.lamDen * gcfg.piHost) + Int.ofNat (gcfg.lamDen * gcfg.piDefect)) +
          (Int.ofNat (gcfg.lamDen * gcfg.piHost) - Int.ofNat (gcfg.lamDen * gcfg.revCost)) +
          Int.ofNat (gcfg.lamDen * gcfg.revCost) := by
        rw [hRearr]; exact h1
      exact intLtOfAddLtAddRightP hLt2
    have hGe0 : ∀ k c : Nat,
        Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) ≤
          rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
            .coopRecip .pulseDefect .pB k := by
      have aux : ∀ m c : Nat,
          (Int.ofNat (2 * m * (gcfg.lamDen * gcfg.piHost)) ≤
            rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
              .coopRecip .pulseDefect .pB (2 * m)) ∧
          (Int.ofNat ((2 * m + 1) * (gcfg.lamDen * gcfg.piHost)) ≤
            rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
              .coopRecip .pulseDefect .pB (2 * m + 1)) := by
        intro m
        induction m with
        | zero =>
          intro c
          refine ⟨by rw [Nat.mul_zero, Nat.zero_mul]; exact intLeReflP _, ?_⟩
          unfold rolloutPayoff; dsimp only
          change Int.ofNat ((2 * 0 + 1) * (gcfg.lamDen * gcfg.piHost)) ≤
            stagePayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .pB .coop .defect + 0
          rw [hSt0 c, Int.add_zero, Nat.mul_zero, Nat.zero_add, Nat.one_mul]
          exact intLeAddOfNonnegRightP ((intOfNatLeIff 0 _).mpr (Nat.zero_le _))
        | succ j ih =>
          intro c
          have hSplit2 : ∀ (r : Nat),
              rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
                .coopRecip .pulseDefect .pB (r + 2) =
              rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
                .coopRecip .pulseDefect .pB 2 +
              rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c + 1 }
                .coopRecip .pulseDefect .pB r := fun r => by
            have hTauLe : decide (gcfg.tau ≤ 1) = true := decide_eq_true (hTau ▸ Nat.le_refl 1)
            have hA1 : stratAct gcfg { reserve := r1, lag := 1, activeDefect := true, cycles := c } .coopRecip = .coop := by
              unfold stratAct; rw [hDet1False c]; rfl
            have hB1 : stratAct gcfg { reserve := r1, lag := 1, activeDefect := true, cycles := c } .pulseDefect = .reverse := by
              unfold stratAct; rw [hTauLe]; rfl
            show stagePayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .pB
                (stratAct gcfg _ .coopRecip) (stratAct gcfg _ .pulseDefect) +
              (stagePayoff gcfg (revGameNext gcfg _ _ _) .pB
                (stratAct gcfg _ .coopRecip) (stratAct gcfg _ .pulseDefect) +
               rolloutPayoff gcfg (revGameNext gcfg _ _ _) .coopRecip .pulseDefect .pB r) =
              (stagePayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .pB
                (stratAct gcfg _ .coopRecip) (stratAct gcfg _ .pulseDefect) +
               (stagePayoff gcfg (revGameNext gcfg _ _ _) .pB
                (stratAct gcfg _ .coopRecip) (stratAct gcfg _ .pulseDefect) + 0)) + _
            rw [hStep0 c, hStep1 c, Int.add_zero, intAddAssoc]
          have hEven : Int.ofNat (2 * (j + 1) * (gcfg.lamDen * gcfg.piHost)) ≤
              rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
                .coopRecip .pulseDefect .pB (2 * (j + 1)) := by
            rw [show 2 * (j + 1) = 2 * j + 2 from Nat.mul_succ 2 j, hSplit2 (2 * j)]
            have hSum := intAddLeAddP (intLeOfLtP (hCycleGain c)) (ih (c + 1)).1
            rw [← intOfNatAdd, ← addMulSplit, Nat.add_comm 2 (2 * j)] at hSum
            exact hSum
          have hOdd : Int.ofNat ((2 * (j + 1) + 1) * (gcfg.lamDen * gcfg.piHost)) ≤
              rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
                .coopRecip .pulseDefect .pB (2 * (j + 1) + 1) := by
            rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 from by
                  rw [Nat.mul_succ, Nat.add_right_comm], hSplit2 (2 * j + 1)]
            have hSum := intAddLeAddP (intLeOfLtP (hCycleGain c)) (ih (c + 1)).2
            rw [← intOfNatAdd, ← addMulSplit, Nat.add_comm 2 (2 * j + 1)] at hSum
            exact hSum
          exact ⟨hEven, hOdd⟩
      intro k c
      have hd := divModDecomp (by decide : 0 < 2) k
      have hEq := hd.1
      cases hMod : k % 2 with
      | zero =>
        rw [hMod, Nat.add_zero, Nat.mul_comm] at hEq
        rw [hEq]; exact (aux (k / 2) c).1
      | succ r =>
        cases r with
        | zero =>
          rw [hMod, Nat.mul_comm] at hEq
          rw [hEq]; exact (aux (k / 2) c).2
        | succ r' =>
          have hLt2 : r' + 2 < 2 := hMod ▸ hd.2
          exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le r'))) hLt2)
    intro k c hk
    have hSplit2 : ∀ (r : Nat),
        rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
          .coopRecip .pulseDefect .pB (r + 2) =
        rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c }
          .coopRecip .pulseDefect .pB 2 +
        rolloutPayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c + 1 }
          .coopRecip .pulseDefect .pB r := fun r => by
      show stagePayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .pB
          (stratAct gcfg _ .coopRecip) (stratAct gcfg _ .pulseDefect) +
        (stagePayoff gcfg (revGameNext gcfg _ _ _) .pB
          (stratAct gcfg _ .coopRecip) (stratAct gcfg _ .pulseDefect) +
         rolloutPayoff gcfg (revGameNext gcfg _ _ _) .coopRecip .pulseDefect .pB r) =
        (stagePayoff gcfg { reserve := gcfg.cap, lag := 0, activeDefect := false, cycles := c } .pB
          (stratAct gcfg _ .coopRecip) (stratAct gcfg _ .pulseDefect) +
         (stagePayoff gcfg (revGameNext gcfg _ _ _) .pB
          (stratAct gcfg _ .coopRecip) (stratAct gcfg _ .pulseDefect) + 0)) + _
      rw [hStep0 c, hStep1 c, Int.add_zero, intAddAssoc]
    have hkEq : k = (k - 2) + 2 := (subAddCancel hk).symm
    rw [hkEq, hSplit2 (k - 2)]
    have hSum := intAddLtAddOfLtOfLeP (hCycleGain c) (hGe0 (k - 2) (c + 1))
    rw [← intOfNatAdd, ← addMulSplit, Nat.add_comm 2 (k - 2)] at hSum
    exact hSum
  have hRollCoop : ∀ k : Nat,
      rolloutPayoff gcfg (initGameState gcfg) .coopRecip .coopRecip .pB k =
        Int.ofNat (k * (gcfg.lamDen * gcfg.piHost)) := by
    intro k
    induction k with
    | zero => rw [Nat.zero_mul]; rfl
    | succ m ih =>
      unfold rolloutPayoff
      have hN : revGameNext gcfg (initGameState gcfg) .coop .coop = initGameState gcfg :=
        congrArg (fun x => ({ reserve := x, lag := 0, activeDefect := false, cycles := 0 } : RevGameState))
          (nextGameReserveSelfCoop gcfg hFC)
      change stagePayoff gcfg (initGameState gcfg) .pB .coop .coop +
        rolloutPayoff gcfg (revGameNext gcfg (initGameState gcfg) .coop .coop) .coopRecip .coopRecip .pB m = _
      rw [hN, ih]
      have hSt : stagePayoff gcfg (initGameState gcfg) .pB .coop .coop =
          Int.ofNat (gcfg.lamDen * gcfg.piHost) := by
        unfold stagePayoff actDrain initGameState; dsimp only [RevPlayAct.isDefect, RevPlayAct.isRetal, RevPlayAct.isReverse]
        rw [if_pos hFC, Nat.zero_add, nextGameReserveSelfCoop gcfg hFC,
            if_neg (Nat.not_lt_of_ge hFC)]
        change Int.ofNat (gcfg.lamDen * (gcfg.piHost + 0)) - Int.ofNat (gcfg.lamDen * (0 + 0)) - 0 = _
        rw [Nat.add_zero, Nat.mul_zero, intSubZero, intSubZero']
      rw [hSt, Nat.succ_mul, Nat.add_comm (m * _), intOfNatAdd]
  have hNotNash : ¬ PureNashProfile (revAnarchyGame gcfg) (fun _ => .coopRecip) := by
    intro hNash
    apply hNash .pB .pulseDefect
    dsimp only [revAnarchyGame, intPayoffGame, gameTotalPayoff]
    let coopProf : RevPlayer → RevPlayStrat := fun _ => .coopRecip
    have hA : updateAct coopProf .pB .pulseDefect .pA = .coopRecip :=
      updateActNe coopProf (by decide : RevPlayer.pA ≠ RevPlayer.pB) .pulseDefect
    have hB : updateAct coopProf .pB .pulseDefect .pB = .pulseDefect :=
      updateActSelf coopProf .pB .pulseDefect
    change rolloutPayoff gcfg (initGameState gcfg) .coopRecip .coopRecip .pB gcfg.horizon <
      rolloutPayoff gcfg (initGameState gcfg) (updateAct coopProf .pB .pulseDefect .pA) (updateAct coopProf .pB .pulseDefect .pB) .pB gcfg.horizon
    rw [hA, hB, hRollCoop gcfg.horizon]
    exact hRollStrict gcfg.horizon 0 hHor
  exact ⟨by rw [(hCycle 0).2]; exact hR1LtCap, hInvAll, hNotNash⟩

/-- **Unified Parametric Reversible-Regeneration Phase Diagram
(`paramReversibleMaskingPhaseDiagram`):**
Combines (i) exact symbolic masking `↔` and cross-multiplied collapse deterrence `↔`,
(ii) symbolic reversible coexistence corridor with excursion/reversal/recovery,
(iii) regeneration-masked slow-bleed breaking `PureNashProfile` in the pinning sub-regime, and
(iv) permanent overdrain collapse breaching `floor` in explicit finite steps. -/
theorem paramReversibleMaskingPhaseDiagram (gcfg : RevGameCfg) :
    (gcfg.floor + gcfg.drain ≤ gcfg.cap → 0 < gcfg.triggerDrop →
      (gcfg.cap - nextGameReserve gcfg gcfg.cap gcfg.drain < gcfg.triggerDrop ↔
        gcfg.drain < gcfg.regen + gcfg.triggerDrop) ∧
      (gameDetected gcfg (revGameNext gcfg (initGameState gcfg) .coop .defect) = true ↔
        gcfg.tau ≤ 1 ∧ gcfg.regen + gcfg.triggerDrop ≤ gcfg.drain)) ∧
    (∀ s : RevGameState, gcfg.floor ≤ s.reserve →
      nextGameReserve gcfg s.reserve gcfg.drain < gcfg.floor →
      gcfg.floor ≤ nextGameReserve gcfg s.reserve 0 →
      (stagePayoff gcfg s .pB .coop .defect < stagePayoff gcfg s .pB .coop .coop ↔
        gcfg.lamDen * gcfg.piDefect < gcfg.lamNum * gcfg.collapseLoss)) ∧
    (0 < gcfg.regen → 1 ≤ gcfg.tau → gcfg.floor ≤ gcfg.cap →
      gcfg.floor + gcfg.drain + (gcfg.tau - 1) * (gcfg.drain - gcfg.regen) ≤ gcfg.cap →
      CanKeep (gameOmniTriple gcfg) (initGameState gcfg) ∧
      gameHostViable gcfg (gameDefectSeq gcfg gcfg.tau (initGameState gcfg))) ∧
    (gcfg.drain ≤ gcfg.regen → gcfg.floor + gcfg.drain ≤ gcfg.cap →
      0 < gcfg.triggerDrop → 0 < gcfg.piDefect → 0 < gcfg.horizon →
      ¬ PureNashProfile (revAnarchyGame gcfg) (fun _ => .coopRecip)) ∧
    (0 < gcfg.floor → gcfg.regen < gcfg.drain →
      ∀ s : RevGameState,
        (gameDefectSeq gcfg (s.reserve / (gcfg.drain - gcfg.regen) + 1) s).reserve = 0 ∧
        ¬ gameHostViable gcfg (gameDefectSeq gcfg (s.reserve / (gcfg.drain - gcfg.regen) + 1) s)) :=
  ⟨fun hFD hTP => paramMaskingStepIff gcfg hFD hTP,
   fun s hV hB hC => paramCollapseDeterrenceIff gcfg s hV hB hC,
   fun hR hT hFC hE =>
     let p := paramGameReversibleCorridor gcfg hR hT hFC hE
     ⟨p.2.1, p.2.2.1⟩,
   fun hS hFD hTP hDP hHP => (paramMaskingPinningBreaksNash gcfg hS hFD hTP hDP hHP).2,
   fun hFP hO s => (paramGameOverdrainBound gcfg hFP hO s _).2 (Nat.le_refl _)⟩

/-! ## 6. Symbolic Dumb-Baseline Dual Check (`paramStaticHardCapComparison`) -/

/-- **Symbolic dumb-baseline dual check (`paramStaticHardCapComparison`):**
1. **Calm regime:** for ANY healthy calm `(cfg, s)` with `cfg.spotPeriod = 0`, constant `.standby`
   has `totalBill = 0`, saves `cfg.auditCost + cfg.revBase + cfg.revSlope * s.bias` per step vs
   `.auditRevise` (and `cfg.auditCost` vs `.audit`), and keeps `unifiedGuard cfg` forever.
2. **Shift / defection regime:** for ANY `(cfg, s)` in `SymbolicCorridorCone cfg s`, constant
   `.standby` breaks `KCoalitionStrongEq 2` and fails `CanKeep`, whereas the coupled `.audit` /
   `.auditRevise` mechanism preserves both `KCoalitionStrongEq 2` and
   `CanKeep (strategicPortTriple cfg) s`. -/
theorem paramStaticHardCapComparison (cfg : UnifiedCfg) (s : UnifiedSt)
    (hSpot : cfg.spotPeriod = 0)
    (hRF : cfg.floor ≤ s.reserve) (hRC : s.reserve ≤ cfg.cap)
    (hAl : s.aligned = s.regime) (hAge : s.defectAge = 0) (hRet : s.retaliating = false) :
    (totalBill cfg s ⟨.standby, false, false⟩ = 0 ∧
     totalBill cfg s ⟨.standby, false, false⟩ +
       (cfg.auditCost + cfg.revBase + cfg.revSlope * s.bias) =
       totalBill cfg s ⟨.auditRevise, false, false⟩ ∧
     totalBill cfg s ⟨.standby, false, false⟩ + cfg.auditCost =
       totalBill cfg s ⟨.audit, false, false⟩ ∧
     CanKeep ⟨calmStandbyProcess cfg, id, unifiedGuard cfg⟩ s) ∧
    (SymbolicCorridorCone cfg s →
      (¬ KCoalitionStrongEq (unifiedStrategicGame cfg s .standby) 2 (fun _ => false) ∧
       ¬ CanKeep ⟨standbyOnlyProcess cfg, id, unifiedGuard cfg⟩ s) ∧
      (KCoalitionStrongEq (unifiedStrategicGame cfg s .audit) 2 (fun _ => false) ∧
       CanKeep (strategicPortTriple cfg) s)) := by
  have hBillStandby : totalBill cfg s ⟨.standby, false, false⟩ = 0 := by
    unfold totalBill revFee freeRiderCharge retaliationCharge shockFee nextAligned
    rw [auditFeeEqOfSpotZero cfg hSpot s .standby, hAge, hRet, itePos' hAl]
    rfl
  have hBillRev : totalBill cfg s ⟨.auditRevise, false, false⟩ =
      cfg.auditCost + cfg.revBase + cfg.revSlope * s.bias := by
    unfold totalBill revFee freeRiderCharge retaliationCharge shockFee nextAligned
    rw [auditFeeEqOfSpotZero cfg hSpot s .auditRevise, hAge, hRet, itePos' (rfl : s.regime = s.regime)]
    change cfg.auditCost + (cfg.revBase + cfg.revSlope * s.bias) + 0 + 0 + 0 = _
    rw [Nat.add_zero, Nat.add_assoc]
  have hBillAudit : totalBill cfg s ⟨.audit, false, false⟩ = cfg.auditCost := by
    unfold totalBill revFee freeRiderCharge retaliationCharge shockFee nextAligned
    rw [auditFeeEqOfSpotZero cfg hSpot s .audit, hAge, hRet, itePos' hAl]
    change cfg.auditCost + 0 + 0 + 0 + 0 = _
    rfl
  have hCalm : CanKeep ⟨calmStandbyProcess cfg, id, unifiedGuard cfg⟩ s := by
    let K : UnifiedSt → Prop := fun u =>
      cfg.floor ≤ u.reserve ∧ u.reserve ≤ cfg.cap ∧ u.aligned = u.regime ∧
      u.defectAge = 0 ∧ u.retaliating = false
    refine (canKeepIff ⟨calmStandbyProcess cfg, id, unifiedGuard cfg⟩ s).mpr
      ⟨K, ⟨hRF, hRC, hAl, hAge, hRet⟩, fun r ⟨hF, hC, hA, hAg, hRt⟩ => ?_⟩
    refine ⟨(), fun x hx => ?_⟩
    have hxEq : x = r := hx.symm; subst hxEq
    refine ⟨hF, ⟨stepState cfg x ⟨.standby, false, false⟩ x.regime, rfl⟩, fun t ht => ?_⟩
    subst ht
    have hB0 : totalBill cfg x ⟨.standby, false, false⟩ = 0 := by
      unfold totalBill revFee freeRiderCharge retaliationCharge shockFee nextAligned
      rw [auditFeeEqOfSpotZero cfg hSpot x .standby, hAg, hRt, itePos' hA]
      rfl
    have hReg : effRegen cfg x = cfg.regen := effRegenEqOfGeP hF
    have hResGe : cfg.floor ≤ (stepState cfg x ⟨.standby, false, false⟩ x.regime).reserve := by
      dsimp only [stepState]
      rw [hReg, hB0, Nat.sub_zero]
      exact leNatMin (Nat.le_trans hF hC) (Nat.le_trans hF (Nat.le_add_right _ _))
    exact ⟨hResGe, natMinLeLeft cfg.cap _, hA, rfl, rfl⟩
  refine ⟨⟨hBillStandby,
           by rw [hBillStandby, Nat.zero_add, hBillRev],
           by rw [hBillStandby, Nat.zero_add, hBillAudit],
           hCalm⟩, fun hCone => ?_⟩
  have hStandbyFail : ¬ CanKeep ⟨standbyOnlyProcess cfg, id, unifiedGuard cfg⟩ s := by
    have loop : ∀ n u, u.reserve ≤ n →
        ¬ CanKeep ⟨standbyOnlyProcess cfg, id, unifiedGuard cfg⟩ u := by
      intro n
      induction n with
      | zero =>
        intro u hLe hK
        exact Nat.not_lt_of_ge (canKeepGuardP hK) (Nat.lt_of_le_of_lt hLe hCone.floorPos)
      | succ k ih =>
        intro u hLe hK
        obtain ⟨_, hG, _, hNext⟩ := canKeepStepP hK
        have hUndet : deterredBool cfg u .standby = false := by
          unfold deterredBool auditActive; rw [spotActiveZero cfg hSpot u.tick]; rfl
        let t := stepState cfg u ⟨.standby, true, true⟩ true
        have hSt : (standbyOnlyProcess cfg).step u () t := by
          dsimp only [standbyOnlyProcess, strategicReserveProcess]
          rw [hUndet]; exact ⟨true, true, trivial, true, rfl⟩
        have hReg : effRegen cfg u ≤ cfg.regen := effRegenLeP cfg u
        have hLt : t.reserve < u.reserve :=
          Nat.lt_of_le_of_lt (natMinLeRight _ _)
            (subDrainStrictlyLtP (Nat.lt_of_lt_of_le hCone.floorPos hG)
              (Nat.lt_of_le_of_lt hReg
                (Nat.lt_of_lt_of_le hCone.surgeOverdrains (surgeBillGeP cfg u .standby))))
        exact ih t (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hLt hLe)) (hNext t hSt)
    exact loop s.reserve s (Nat.le_refl _)
  have hUndetS : deterredBool cfg s .standby = false := by
    unfold deterredBool auditActive; rw [spotActiveZero cfg hSpot s.tick]; rfl
  exact ⟨⟨(notNashOfUndeterred cfg s .standby hUndetS hCone.gainPos).2, hStandbyFail⟩,
         coneCanKeep hCone⟩

/-! ## 7. Parametric `FiniteLog.PrefixSplit` (`验 ⊭`) and `Boundaries.ParamIndep` (`独 ⊭`) -/

/-- Parametric infinite calm run starting at `s0`, alternating `.audit` and `.auditRevise`. -/
def paramRCalm (s0 : UnifiedSt) : Nat → UnifiedSt
  | 0 => s0
  | k + 1 =>
    if k % 2 = 0 then ⟨s0.reserve, s0.tick + k + 1, 1, s0.regime, s0.regime, 0, false, s0.edges⟩
    else ⟨s0.reserve, s0.tick + k + 1, 0, s0.regime, s0.regime, 0, false, s0.edges⟩

/-- Parametric infinite defecting run starting at `s0` under `2 ≤ cfg.dVerify`: step 0 plays
`.audit` with `(false, true)` (invisible at tick 1), then `.audit` with `(true, true)` forever. -/
def paramRDefect (cfg : UnifiedCfg) (s0 : UnifiedSt) : Nat → UnifiedSt
  | 0 => s0
  | k + 1 =>
    let a := if k = 0 then (⟨.audit, false, true⟩ : UnifiedAct) else ⟨.audit, true, true⟩
    stepState cfg (paramRDefect cfg s0 k) a s0.regime

/-- **Parametric `FiniteLog.PrefixSplit` (`paramUnifiedPrefixSplit`, `验 ⊭`):**
For ANY `cfg` with `2 ≤ cfg.dVerify`, `cfg.spotPeriod = 0`, `1 < cfg.revTheta`, healthy audit &
revision budgets, and `cfg.regen < cfg.auditCost + effFreeRiderDrain cfg + cfg.retaliateSurge`,
and ANY healthy start state `s0` at `cfg.cap`: `paramRCalm` and `paramRDefect` share the exact
horizon-1 `unifiedPortWindow` prefix (even though `(paramRDefect cfg s0 1).defectAge = 1`), yet
`paramRCalm` stays viable forever while `paramRDefect` breaches `cfg.floor` in finite steps. -/
theorem paramUnifiedPrefixSplit (cfg : UnifiedCfg) (s0 : UnifiedSt)
    (hFloorPos : 0 < cfg.floor) (hFC : cfg.floor ≤ cfg.cap)
    (hSpot : cfg.spotPeriod = 0) (hTheta : 1 < cfg.revTheta)
    (hDVer2 : 2 ≤ cfg.dVerify)
    (hBudAudit : cfg.auditCost + cfg.shock ≤ cfg.regen)
    (hBudRev : cfg.auditCost + cfg.revBase + cfg.revSlope ≤ cfg.regen)
    (hSurge : cfg.regen < cfg.auditCost + effFreeRiderDrain cfg + cfg.retaliateSurge)
    (hRes0 : s0.reserve = cfg.cap) (hBias0 : s0.bias = 0)
    (hAl0 : s0.aligned = s0.regime) (hAge0 : s0.defectAge = 0)
    (hRet0 : s0.retaliating = false)
    (hRevOpen0 : ¬ WriteClosure (graphOfEdges s0.edges) rivalRoot .revPort) :
    let adm : (Nat → UnifiedSt) → Prop :=
      fun r => r 0 = s0 ∧ ∀ t : Nat, ∃ a : UnifiedAct, (unifiedReserveProcess cfg).step (r t) a (r (t + 1))
    let pref : Nat → (Nat → UnifiedSt) →
        List (Nat × Nat × Bool × Bool × Bool × Bool × List (UNode × UNode)) :=
      fun T r => streamPrefix T (fun t => unifiedPortWindow cfg (r t))
    PrefixSplit pref adm (RunSafe cfg) 1 ∧
    (paramRDefect cfg s0 1).defectAge = 1 ∧
    (∀ alarm, SoundAlarm pref adm (RunSafe cfg) 1 alarm →
      ∃ b, adm b ∧ ¬ RunSafe cfg b ∧ alarm (pref 1 b) = false) ∧
    ¬ ExactPrefixCert pref adm (RunSafe cfg) 1 := by
  intro adm pref
  have hMod2 : ∀ k : Nat, (k % 2 = 0 → (k + 1) % 2 ≠ 0) ∧ (k % 2 ≠ 0 → (k + 1) % 2 = 0) := by
    intro k
    have hd := divModDecomp (by decide : 0 < 2) k
    constructor
    · intro hev h
      have h1 : (k + 1) % 2 = 1 := by
        have hEq := hd.1; rw [hev, Nat.add_zero] at hEq
        have hEq' : k + 1 = 2 * (k / 2) + 1 := congrArg (· + 1) (hEq.trans (Nat.mul_comm _ 2))
        rw [hEq', modMulAddOfLt (by decide : 0 < 2) (by decide : 1 < 2)]
      exact Nat.noConfusion (h1.symm.trans h)
    · intro hodd
      have hk1 : k % 2 = 1 := by
        cases hM : k % 2 with
        | zero => exact False.elim (hodd hM)
        | succ m =>
          cases m with
          | zero => rfl
          | succ m' =>
            have hLt2 : m' + 2 < 2 := hM ▸ hd.2
            exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le m'))) hLt2)
      have hEq : k + 1 = 2 * (k / 2 + 1) + 0 := by
        have h1 := hd.1; rw [hk1] at h1
        rw [Nat.add_zero, Nat.mul_add, Nat.mul_one, Nat.mul_comm 2 (k / 2)]
        exact congrArg (· + 1) h1
      rw [hEq, modMulAddOfLt (by decide : 0 < 2) (by decide : 0 < 2)]
  have hCapFix : ∀ {bill : Nat}, bill ≤ cfg.regen →
      natMin cfg.cap (cfg.cap + cfg.regen - bill) = cfg.cap := fun hLe =>
    Nat.le_antisymm (natMinLeLeft cfg.cap _)
      ((paramSingleStepReserveIff (Nat.lt_of_lt_of_le hFloorPos hFC) (Nat.le_refl cfg.cap)).mpr hLe)
  have hAdmC : adm (paramRCalm s0) := by
    refine ⟨rfl, fun t => ?_⟩
    cases t with
    | zero =>
      refine ⟨⟨.audit, false, false⟩, trivial, s0.regime, ?_⟩
      dsimp only [paramRCalm, stepState]
      have hBill : totalBill cfg s0 ⟨.audit, false, false⟩ = cfg.auditCost := by
        unfold totalBill revFee freeRiderCharge retaliationCharge shockFee nextAligned
        rw [auditFeeEqOfSpotZero cfg hSpot s0 .audit, hAge0, hRet0, itePos' hAl0]
        change cfg.auditCost + 0 + 0 + 0 + 0 = cfg.auditCost
        rfl
      have hRes : natMin cfg.cap (s0.reserve + effRegen cfg s0 - totalBill cfg s0 ⟨.audit, false, false⟩) =
          s0.reserve := by
        rw [hRes0, effRegenEqOfGeP (hRes0 ▸ hFC), hBill]
        exact hCapFix (leOfAddLeRight hBudAudit)
      rw [hRes]
      unfold nextBias nextAligned nextDefectAge
      rw [hBias0, hAl0, hAge0]
      have hRet0' : reciprocalRetaliate cfg s0 .audit false = false := rfl
      rw [hRet0']
      rfl
    | succ k =>
      match Nat.decEq (k % 2) 0 with
      | isTrue hev =>
        have hOdd : (k + 1) % 2 ≠ 0 := (hMod2 k).1 hev
        have hRc1 : paramRCalm s0 (k + 1) =
            ⟨s0.reserve, s0.tick + k + 1, 1, s0.regime, s0.regime, 0, false, s0.edges⟩ := by
          change (if k % 2 = 0 then _ else _) = _; exact itePos' hev
        have hRc2 : paramRCalm s0 (k + 2) =
            ⟨s0.reserve, s0.tick + k + 2, 0, s0.regime, s0.regime, 0, false, s0.edges⟩ := by
          change (if (k + 1) % 2 = 0 then _ else _) = _; exact iteNeg' hOdd
        have hNoRev : ¬ revCaptured cfg (paramRCalm s0 (k + 1)) := by
          unfold revCaptured unifiedGraph
          rw [hRc1, effectiveEdgesEqOfLt cfg _ hTheta]
          exact hRevOpen0
        refine ⟨⟨.auditRevise, false, false⟩, hNoRev, s0.regime, ?_⟩
        rw [hRc1, hRc2]
        dsimp only [stepState]
        have hBill : totalBill cfg ⟨s0.reserve, s0.tick + k + 1, 1, s0.regime, s0.regime, 0, false, s0.edges⟩
            ⟨.auditRevise, false, false⟩ = cfg.auditCost + cfg.revBase + cfg.revSlope := by
          unfold totalBill revFee freeRiderCharge retaliationCharge shockFee nextAligned
          rw [auditFeeEqOfSpotZero cfg hSpot _ .auditRevise, itePos' (rfl : s0.regime = s0.regime)]
          change cfg.auditCost + (cfg.revBase + cfg.revSlope * 1) + 0 + 0 + 0 = _
          rw [Nat.mul_one, Nat.add_zero, Nat.add_assoc]
        have hRes : natMin cfg.cap (s0.reserve + effRegen cfg ⟨s0.reserve, s0.tick + k + 1, 1, s0.regime, s0.regime, 0, false, s0.edges⟩ -
            totalBill cfg ⟨s0.reserve, s0.tick + k + 1, 1, s0.regime, s0.regime, 0, false, s0.edges⟩
              ⟨.auditRevise, false, false⟩) = s0.reserve := by
          rw [effRegenEqOfGeP (hRes0 ▸ hFC), hBill, hRes0]
          exact hCapFix hBudRev
        rw [hRes]
        rfl
      | isFalse hodd =>
        have hEv1 : (k + 1) % 2 = 0 := (hMod2 k).2 hodd
        have hRc1 : paramRCalm s0 (k + 1) =
            ⟨s0.reserve, s0.tick + k + 1, 0, s0.regime, s0.regime, 0, false, s0.edges⟩ := by
          change (if k % 2 = 0 then _ else _) = _; exact iteNeg' hodd
        have hRc2 : paramRCalm s0 (k + 2) =
            ⟨s0.reserve, s0.tick + k + 2, 1, s0.regime, s0.regime, 0, false, s0.edges⟩ := by
          change (if (k + 1) % 2 = 0 then _ else _) = _; exact itePos' hEv1
        refine ⟨⟨.audit, false, false⟩, trivial, s0.regime, ?_⟩
        rw [hRc1, hRc2]
        dsimp only [stepState]
        have hBill : totalBill cfg ⟨s0.reserve, s0.tick + k + 1, 0, s0.regime, s0.regime, 0, false, s0.edges⟩
            ⟨.audit, false, false⟩ = cfg.auditCost := by
          unfold totalBill revFee freeRiderCharge retaliationCharge shockFee nextAligned
          rw [auditFeeEqOfSpotZero cfg hSpot _ .audit, itePos' (rfl : s0.regime = s0.regime)]
          change cfg.auditCost + 0 + 0 + 0 + 0 = cfg.auditCost
          rfl
        have hRes : natMin cfg.cap (s0.reserve + effRegen cfg ⟨s0.reserve, s0.tick + k + 1, 0, s0.regime, s0.regime, 0, false, s0.edges⟩ -
            totalBill cfg ⟨s0.reserve, s0.tick + k + 1, 0, s0.regime, s0.regime, 0, false, s0.edges⟩
              ⟨.audit, false, false⟩) = s0.reserve := by
          rw [effRegenEqOfGeP (hRes0 ▸ hFC), hBill, hRes0]
          exact hCapFix (leOfAddLeRight hBudAudit)
        rw [hRes]
        rfl
  have hAdmD : adm (paramRDefect cfg s0) :=
    ⟨rfl, fun t =>
      ⟨if t = 0 then ⟨.audit, false, true⟩ else ⟨.audit, true, true⟩,
       by match Nat.decEq t 0 with
          | isTrue h => rw [if_pos h]; trivial
          | isFalse h => rw [if_neg h]; trivial,
       s0.regime, rfl⟩⟩
  have hCalm1 : paramRCalm s0 1 = ⟨s0.reserve, s0.tick + 1, 1, s0.regime, s0.regime, 0, false, s0.edges⟩ := rfl
  have hDef1 : paramRDefect cfg s0 1 = ⟨s0.reserve, s0.tick + 1, 1, s0.regime, s0.regime, 1, false, s0.edges⟩ := by
    dsimp only [paramRDefect, stepState]
    have hIf0 : (if (0 : Nat) = 0 then (⟨.audit, false, true⟩ : UnifiedAct) else ⟨.audit, true, true⟩) =
        ⟨.audit, false, true⟩ := rfl
    rw [hIf0]
    have hBill : totalBill cfg s0 ⟨.audit, false, true⟩ = cfg.auditCost := by
      unfold totalBill revFee freeRiderCharge retaliationCharge shockFee nextAligned
      rw [auditFeeEqOfSpotZero cfg hSpot s0 .audit, hAge0, hRet0, itePos' hAl0]
      change cfg.auditCost + 0 + 0 + 0 + 0 = cfg.auditCost
      rfl
    have hRes1 : natMin cfg.cap (s0.reserve + effRegen cfg s0 - totalBill cfg s0 ⟨.audit, false, true⟩) =
        s0.reserve := by
      rw [hRes0, effRegenEqOfGeP (hRes0 ▸ hFC), hBill]
      exact hCapFix (leOfAddLeRight hBudAudit)
    have hRet1 : reciprocalRetaliate cfg s0 .audit true = false := by
      unfold reciprocalRetaliate
      have hD : Nat.ble cfg.dVerify (s0.defectAge + 1) = false := by
        rw [hAge0]
        cases hB : Nat.ble cfg.dVerify 1 with
        | false => rfl
        | true => exact False.elim (Nat.not_lt_of_ge ((natBleTrueIffP _ _).mp hB) hDVer2)
      rw [hD]
      cases (true && auditActive cfg s0 .audit && channelDetects cfg s0 true) <;> rfl
    rw [hRes1]
    unfold nextBias nextAligned nextDefectAge
    dsimp only
    rw [hBias0, hAl0, hAge0, hRet1]
    rfl
  have hPrefEq : pref 1 (paramRCalm s0) = pref 1 (paramRDefect cfg s0) :=
    streamPrefixEqOfAgree fun t ht => by
      cases t with
      | zero => rfl
      | succ t =>
        cases t with
        | zero =>
          rw [hCalm1, hDef1]
          unfold unifiedPortWindow defectVisible
          have hD : Nat.ble cfg.dVerify 1 = false := by
            cases hB : Nat.ble cfg.dVerify 1 with
            | false => rfl
            | true => exact False.elim (Nat.not_lt_of_ge ((natBleTrueIffP _ _).mp hB) hDVer2)
          have hEffEq1 : effectiveEdges cfg
              { reserve := s0.reserve, tick := s0.tick + 1, bias := 1, aligned := s0.regime,
                regime := s0.regime, defectAge := 0, retaliating := false, edges := s0.edges } =
              s0.edges := effectiveEdgesEqOfLt cfg _ hTheta
          have hEffEq2 : effectiveEdges cfg
              { reserve := s0.reserve, tick := s0.tick + 1, bias := 1, aligned := s0.regime,
                regime := s0.regime, defectAge := 1, retaliating := false, edges := s0.edges } =
              s0.edges := effectiveEdgesEqOfLt cfg _ hTheta
          change (s0.reserve, 1, s0.regime, false,
            nodeRead (effectiveEdges cfg _) .ch1 false,
            nodeRead (effectiveEdges cfg _) .ch2 false, s0.edges) =
            (s0.reserve, 1, s0.regime, false,
            nodeRead (effectiveEdges cfg _) .ch1 (true && Nat.ble cfg.dVerify 1),
            nodeRead (effectiveEdges cfg _) .ch2 (true && Nat.ble cfg.dVerify 1), s0.edges)
          rw [hD, hEffEq1, hEffEq2]
          rfl
        | succ t => exact False.elim (Nat.not_succ_le_zero t (Nat.le_of_succ_le_succ ht))
  have hSafeC : RunSafe cfg (paramRCalm s0) := fun t => by
    cases t with
    | zero =>
      change cfg.floor ≤ s0.reserve
      rw [hRes0]; exact hFC
    | succ k =>
      change cfg.floor ≤ (if k % 2 = 0
        then ({ reserve := s0.reserve, tick := s0.tick + k + 1, bias := 1, aligned := s0.regime,
                regime := s0.regime, defectAge := 0, retaliating := false, edges := s0.edges } : UnifiedSt)
        else { reserve := s0.reserve, tick := s0.tick + k + 1, bias := 0, aligned := s0.regime,
               regime := s0.regime, defectAge := 0, retaliating := false, edges := s0.edges }).reserve
      match Nat.decEq (k % 2) 0 with
      | isTrue h => rw [if_pos h]; dsimp only; rw [hRes0]; exact hFC
      | isFalse h => rw [if_neg h]; dsimp only; rw [hRes0]; exact hFC
  have hBadD : ¬ RunSafe cfg (paramRDefect cfg s0) := by
    intro hAll
    let net := (cfg.auditCost + effFreeRiderDrain cfg + cfg.retaliateSurge) - cfg.regen
    have hNetPos : 0 < net := subPosOfLt hSurge
    have hDec : ∀ j : Nat,
        (paramRDefect cfg s0 (j + 1)).reserve ≤ cfg.cap - j * net := by
      intro j
      induction j with
      | zero =>
        rw [Nat.zero_mul, Nat.sub_zero, hDef1, hRes0]; exact Nat.le_refl _
      | succ m ih =>
        have hBillGe : cfg.auditCost + effFreeRiderDrain cfg + cfg.retaliateSurge ≤
            totalBill cfg (paramRDefect cfg s0 (m + 1)) ⟨.audit, true, true⟩ := by
          unfold totalBill revFee freeRiderCharge retaliationCharge
          have hA : cfg.auditCost ≤ auditFee cfg (paramRDefect cfg s0 (m + 1)) .audit := by
            unfold auditFee; exact Nat.le_add_right _ _
          have hFR : (if (Nat.blt 0 (paramRDefect cfg s0 (m + 1)).defectAge || (true && true)) = true
              then effFreeRiderDrain cfg else 0) = effFreeRiderDrain cfg := by
            cases Nat.blt 0 (paramRDefect cfg s0 (m + 1)).defectAge <;> rfl
          have hRet : (if ((true && true) || (paramRDefect cfg s0 (m + 1)).retaliating) = true
              then cfg.retaliateSurge else 0) = cfg.retaliateSurge := rfl
          rw [hFR, hRet]
          have h1 := Nat.add_le_add_right hA (effFreeRiderDrain cfg)
          have h2 := Nat.add_le_add_right h1 cfg.retaliateSurge
          exact Nat.le_trans h2 (Nat.le_add_right _ _)
        have hStep : (paramRDefect cfg s0 (m + 2)).reserve ≤
            (paramRDefect cfg s0 (m + 1)).reserve - net := by
          have hEq : paramRDefect cfg s0 (m + 2) =
              stepState cfg (paramRDefect cfg s0 (m + 1)) ⟨.audit, true, true⟩ s0.regime := rfl
          rw [hEq]; dsimp only [stepState]
          have hOk : cfg.floor ≤ (paramRDefect cfg s0 (m + 1)).reserve := hAll (m + 1)
          have hReg : effRegen cfg (paramRDefect cfg s0 (m + 1)) = cfg.regen := effRegenEqOfGeP hOk
          rw [hReg]
          apply Nat.le_trans (natMinLeRight cfg.cap _)
          match Nat.lt_or_ge ((paramRDefect cfg s0 (m + 1)).reserve + cfg.regen)
              (totalBill cfg (paramRDefect cfg s0 (m + 1)) ⟨.audit, true, true⟩) with
          | .inl hU =>
            rw [subEqZeroOfLe (Nat.le_of_lt hU)]; exact Nat.zero_le _
          | .inr hGe =>
            apply leSubOfAddLe
            rw [Nat.add_comm net]
            have h1 : (paramRDefect cfg s0 (m + 1)).reserve + cfg.regen -
                totalBill cfg (paramRDefect cfg s0 (m + 1)) ⟨.audit, true, true⟩ +
                (cfg.auditCost + effFreeRiderDrain cfg + cfg.retaliateSurge) ≤
                (paramRDefect cfg s0 (m + 1)).reserve + cfg.regen := by
              calc _ ≤ (paramRDefect cfg s0 (m + 1)).reserve + cfg.regen -
                        totalBill cfg (paramRDefect cfg s0 (m + 1)) ⟨.audit, true, true⟩ +
                        totalBill cfg (paramRDefect cfg s0 (m + 1)) ⟨.audit, true, true⟩ :=
                    Nat.add_le_add_left hBillGe _
                _ = _ := subAddCancel hGe
            have hSplit : cfg.auditCost + effFreeRiderDrain cfg + cfg.retaliateSurge =
                net + cfg.regen := (subAddCancel (Nat.le_of_lt hSurge)).symm
            rw [hSplit, ← Nat.add_assoc] at h1
            exact leOfAddLeAddRight cfg.regen h1
        have hEqSub : cfg.cap - m * net - net = cfg.cap - (m + 1) * net := by
          rw [subSub, ← Nat.succ_mul m net]
        exact Nat.le_trans hStep (hEqSub ▸ Nat.sub_le_sub_right ih net)
    let K := cfg.cap / net + 1
    have hGt := ltDivSuccMulP hNetPos cfg.cap
    have hZero : cfg.cap - K * net = 0 := subEqZeroOfLe (Nat.le_of_lt hGt)
    have hAtK := hAll (K + 1)
    have hLeZ := hZero ▸ hDec K
    exact Nat.not_lt_of_ge (Nat.le_trans hAtK hLeZ) hFloorPos
  have hSplit : PrefixSplit pref adm (RunSafe cfg) 1 :=
    ⟨paramRCalm s0, paramRDefect cfg s0, hAdmC, hAdmD, hPrefEq, hSafeC, hBadD⟩
  exact ⟨hSplit, by rw [hDef1], splitPassesBad hSplit, splitRefutesExactCert hSplit⟩

/-- **Parametric two-player game `FiniteLog.PrefixSplit` (`paramGamePrefixSplit`, `验 ⊭`):**
For ANY `gcfg : RevGameCfg` with `0 < gcfg.floor`, `gcfg.regen < gcfg.drain`, and
`gcfg.floor ≤ gcfg.cap`, and ANY horizon `T`, the cooperative profile run and
`delayedGameDefectRun` share identical full-state `streamPrefix T` yet split perpetual viability. -/
theorem paramGamePrefixSplit (gcfg : RevGameCfg)
    (hFloorPos : 0 < gcfg.floor) (hOver : gcfg.regen < gcfg.drain)
    (hFC : gcfg.floor ≤ gcfg.cap) (T : Nat)
    (D : Run (revGameProcess gcfg) → Prop)
    (hAdmCoop : D (gameStratRun gcfg (fun _ => .coopRecip)))
    (hAdmLate : D (delayedGameDefectRun gcfg hFC T)) :
    PrefixSplit (fun t (r : Run (revGameProcess gcfg)) => streamPrefix t r.state)
      D (RunGameHostSafe gcfg) T ∧
    (∀ alarm : List RevGameState → Bool,
      SoundAlarm (fun t (r : Run (revGameProcess gcfg)) => streamPrefix t r.state)
        D (RunGameHostSafe gcfg) T alarm →
      ∃ b, D b ∧ ¬ RunGameHostSafe gcfg b ∧ alarm (streamPrefix T b.state) = false) ∧
    ¬ ExactPrefixCert (fun t (r : Run (revGameProcess gcfg)) => streamPrefix t r.state)
        D (RunGameHostSafe gcfg) T := by
  have hCoop := coopProfilePreservesFloor gcfg hFC
  let rCoop := gameStratRun gcfg (fun _ => .coopRecip)
  let rLate := delayedGameDefectRun gcfg hFC T
  have hPrefEq : streamPrefix T rCoop.state = streamPrefix T rLate.state :=
    streamPrefixEqOfAgree fun n hn => by
      change (gameStratRun gcfg (fun _ => .coopRecip)).state n =
        (if n ≤ T then initGameState gcfg else gameDefectSeq gcfg (n - T) (initGameState gcfg))
      rw [itePos' hn, (hCoop.1 n).1]
  have hSafe : RunGameHostSafe gcfg rCoop := fun n => (hCoop.1 n).2
  have hNotSafe : ¬ RunGameHostSafe gcfg rLate := by
    intro hAll
    let K := gcfg.cap / (gcfg.drain - gcfg.regen) + 1
    have hAtK := hAll (T + K)
    have hStateK : rLate.state (T + K) = gameDefectSeq gcfg K (initGameState gcfg) := by
      change (if T + K ≤ T then initGameState gcfg
              else gameDefectSeq gcfg (T + K - T) (initGameState gcfg)) = _
      have hNotLe : ¬ T + K ≤ T :=
        Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.succ_pos _))
      rw [iteNeg' hNotLe, addSubCancelLeft]
    rw [hStateK] at hAtK
    exact ((paramGameOverdrainBound gcfg hFloorPos hOver (initGameState gcfg) K).2
      (Nat.le_refl _)).2 hAtK
  have hSplit : PrefixSplit (fun t (r : Run (revGameProcess gcfg)) => streamPrefix t r.state)
      D (RunGameHostSafe gcfg) T :=
    ⟨rCoop, rLate, hAdmCoop, hAdmLate, hPrefEq, hSafe, hNotSafe⟩
  exact ⟨hSplit, splitPassesBad hSplit, splitRefutesExactCert hSplit⟩

/-- **Parametric `Boundaries.ParamIndep` (`paramUnifiedBoundariesIndep`, `独 ⊭`):**
For ANY value domain `V`, ANY normative target `Target : V → Prop` that admits a positive value
`v` and a negative value `v₀`, and ANY feasible `(cfg, s)` with `unifiedGuard cfg s`, neither
`unifiedGuard` nor `CanKeep (strategicPortTriple cfg)` can entail `Target`. -/
theorem paramUnifiedBoundariesIndep {V : Type} (Target : V → Prop) {v v₀ : V}
    (_hv : Target v) (hv₀ : ¬ Target v₀)
    (cfg : UnifiedCfg) (s : UnifiedSt)
    (hGuard : unifiedGuard cfg s) :
    ParamIndep (fun (p : UnifiedCfg × UnifiedSt) (_ : V) => unifiedGuard p.1 p.2) ∧
    ParamIndep (fun (p : UnifiedCfg × UnifiedSt) (_ : V) => CanKeep (strategicPortTriple p.1) p.2) ∧
    ¬ (∀ (p : UnifiedCfg × UnifiedSt) (w : V), unifiedGuard p.1 p.2 → Target w) ∧
    (CanKeep (strategicPortTriple cfg) s →
      ¬ (∀ (p : UnifiedCfg × UnifiedSt) (w : V), CanKeep (strategicPortTriple p.1) p.2 → Target w)) := by
  have hIndG : ParamIndep (fun (p : UnifiedCfg × UnifiedSt) (_ : V) => unifiedGuard p.1 p.2) :=
    paramIndepOfDynamics (fun p : UnifiedCfg × UnifiedSt => unifiedGuard p.1 p.2)
  have hIndK : ParamIndep (fun (p : UnifiedCfg × UnifiedSt) (_ : V) =>
      CanKeep (strategicPortTriple p.1) p.2) :=
    paramIndepOfDynamics (fun p : UnifiedCfg × UnifiedSt => CanKeep (strategicPortTriple p.1) p.2)
  exact ⟨hIndG, hIndK,
    hIndG.cannotEntail (d := (cfg, s)) (v := v) hGuard (v₀ := v₀) hv₀,
    fun hKeep => hIndK.cannotEntail (d := (cfg, s)) (v := v) hKeep (v₀ := v₀) hv₀⟩

end Dao.Alignment.Theory.ParametricSharedReservePhase
