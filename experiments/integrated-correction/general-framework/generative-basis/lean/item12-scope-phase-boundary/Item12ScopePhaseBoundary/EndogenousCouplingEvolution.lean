import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.Weightings
import Becoming.EvaluativeIndependence
import Becoming.FinitePrefixFirewall
import FrontierB.RevealedPreferenceCore
import ScopeOrderFormation.EndogenousOrder
import ScopeOrderFormation.WideningAndFirewall

/-!
# Endogenous Coupling Evolution, Wall-Building Traps & Phase Boundaries (`Item12ScopePhaseBoundary.EndogenousCouplingEvolution`)

Row `IT12`, Part 1 (L1 core module, `0` axioms `[]`, `Init`-only; zero `Mathlib`,
zero `Classical.*`, zero `funext`, zero `by_cases`, zero `sorry`, zero `M5` compat-alias shells).

## What This Module Formalizes

1. **Co-Evolving Coupling Graph & The Wall-Building Trap (`endogenous_decoupling_wall_building_trap`,
   `wall_building_trap_witness`):**
   Couples a discrete coupling-graph state (`coupled : Bool`, `res : Nat`) with
   `ScopeOrderFormation.EndogenousOrder.{ReserveFormation, horizonViabilityPolicy, EndoRelevantAt}`.
   Whenever severing an external reciprocal link (`cSever`) is cheaper at horizon `H = 1` than
   sustaining it net of within-horizon reflux (`bWithin + cSever < cSustain`),
   `horizonViabilityPolicy` strictly prefers severing (`RevealedPref ... evoWideScope evoCoreScope`),
   the co-evolution step flips the link off (`coupled := false`), `.ext` collapses to
   `WideningAndFirewall.ZeroReturnAtAllHorizons`, and `EndoRelevantAt` strictly contracts
   (`EvaluativeIndependence.ScopeLt`).

2. **Multi-Agent Reciprocation Spread & Lock Threshold (`endogenous_reciprocation_spread_and_lock_threshold`,
   `reciprocation_spread_witness`):**
   Under `cSustain + rSever < bRecip` (`bRecip > cSustain + rSever`) and assortative interface
   matching (`AssortativeClosed`), reserve-maximizing best response spreads reciprocal coupling
   to a boundary agent in one step, enters a `Becoming.Kernel.Modal.Closed` and
   `Becoming.Kernel.Modal.Gfp`-invariant wide-lock basin (`ModalLocked`), pulls the boundary
   process into `EndoRelevantAt`, and induces `Becoming.Weighting.IncreasingInOwn` on the widened
   reciprocal scope.

3. **Hysteresis & Irreversible Contraction Wall (`hysteresis_irreversible_contraction_wall`,
   `hysteresis_lock_in_witness`):**
   At identical post-shock parameters, steady-state wide coupling (`WideEquilibrium`) remains
   `Modal.Closed` and eternally viable, whereas once contraction occurs (due to free-riding lag
   exceeding horizon `horizon < freeRideLag` or sever cost dropping below `severThresh`), no
   sequence of small local perturbations `pSeq t ≤ pertBound < rebuildGap` can restore wide-scope
   equilibrium, leaving `.ext` permanently outside `EndoRelevantAt`.

4. **Boundary Separations (`coupling_evolution_boundary_separations`):**
   - **`验 ⊭` (Finite-Prefix Boundary):** via `Becoming.FinitePrefixFirewall`, no sound
     finite-prefix coupling monitor up to any horizon `T` certifies eternal wide coupling.
   - **`独 ⊭` (Parametric Evaluative Independence):** via `Becoming.EvaluativeIndependence.Independent`,
     no satisfiable dynamical coupling-evolution law entails a rival-refuted normative target,
     one-way bearer inclusion (`evoDropOneWay` vs `evoCareOneWay`), or `rungUnrestricted`.

## Limitations & Failure Walls

- **Rule 2 Empirical Boundary (Not Proved):** This module does not establish whether any
  empirical agent, market, or institution satisfies the discrete reserve-step assumptions,
  `bWithin + cSever < cSustain`, `cSustain + rSever < bRecip`, assortative matching, or hysteresis
  barrier conditions; real-world applicability requires pre-registered falsification tests.
- **`验 ⊭` (Finite-Prefix Impossibility):** Finite observation prefixes of coupling-evolution
  traces never certify eternal coupling (`coupling_evolution_prefix_separation`).
- **`独 ⊭` (Normative Non-Entailment):** Purely dynamical coupling-evolution laws are
  parametrically independent of evaluative commitments (`coupling_evolution_parametric_independence`,
  `coupling_evolution_unrestricted_unentailed`), leaving care for one-way bearers unentailed.
-/

namespace Item12ScopePhaseBoundary.EndogenousCouplingEvolution

open Becoming
open Becoming.Kernel.Modal
open Generative
open FrontierB.RevealedPreferenceCore
open ScopeOrderFormation.EndogenousOrder
open ScopeOrderFormation.WideningAndFirewall

/-! ## Section 0: Pure-Prelude Arithmetic Helpers & Shared Ecosystem Nodes -/

theorem lt_sub_of_add_lt {a b n : Nat} (h : a + b < n) : b < n - a :=
  Naturals.le_sub_of_add_le (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc a b 1).symm) h)

theorem cond_false_zero (n : Nat) : cond false n 0 = 0 := rfl

theorem cond_true_val (n : Nat) : cond true n 0 = n := rfl

set_option genInjectivity false in
/-- Four-node coupling-evolution ecosystem:
- `.center`: the persisting formation;
- `.localFeeder`: core local reciprocal partner (always reciprocally coupled to `.center`);
- `.ext`: external process whose reciprocal link with `.center` can be sustained or severed;
- `.oneWay`: strictly one-way dependent process with zero causal return at all horizons. -/
inductive EvoNode where
  | center
  | localFeeder
  | ext
  | oneWay

def evoItems : List EvoNode := [.center, .localFeeder, .ext, .oneWay]

def evoEq : EvoNode → EvoNode → Bool
  | .center, .center => true
  | .center, .localFeeder => false
  | .center, .ext => false
  | .center, .oneWay => false
  | .localFeeder, .center => false
  | .localFeeder, .localFeeder => true
  | .localFeeder, .ext => false
  | .localFeeder, .oneWay => false
  | .ext, .center => false
  | .ext, .localFeeder => false
  | .ext, .ext => true
  | .ext, .oneWay => false
  | .oneWay, .center => false
  | .oneWay, .localFeeder => false
  | .oneWay, .ext => false
  | .oneWay, .oneWay => true

theorem evoEq_true_iff : ∀ x y : EvoNode, evoEq x y = true ↔ x = y
  | .center, .center => ⟨fun _ => rfl, fun _ => rfl⟩
  | .localFeeder, .localFeeder => ⟨fun _ => rfl, fun _ => rfl⟩
  | .ext, .ext => ⟨fun _ => rfl, fun _ => rfl⟩
  | .oneWay, .oneWay => ⟨fun _ => rfl, fun _ => rfl⟩
  | .center, .localFeeder => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩
  | .center, .ext => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩
  | .center, .oneWay => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩
  | .localFeeder, .center => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩
  | .localFeeder, .ext => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩
  | .localFeeder, .oneWay => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩
  | .ext, .center => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩
  | .ext, .localFeeder => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩
  | .ext, .oneWay => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩
  | .oneWay, .center => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩
  | .oneWay, .localFeeder => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩
  | .oneWay, .ext => ⟨fun h => Bool.noConfusion h, fun h => EvoNode.noConfusion h⟩

def evoCoreScope : EvoNode → Bool
  | .center => true
  | .localFeeder => true
  | .ext => false
  | .oneWay => false

def evoWideScope : EvoNode → Bool
  | .center => true
  | .localFeeder => true
  | .ext => true
  | .oneWay => false

def evoAll : EvoNode → Bool
  | _ => true

def evoCoreRel (x y : EvoNode) : Prop :=
  x = .localFeeder ∧ y = .center

def evoWideRel (x y : EvoNode) : Prop :=
  (x = .localFeeder ∨ x = .ext) ∧ y = .center

theorem evoCoreScope_iff (x : EvoNode) :
    evoCoreScope x = true ↔ EvaluativeIndependence.ReachesAlong evoCoreRel x .center := by
  cases x with
  | center =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.refl EvoNode.center, fun _ => rfl⟩
  | localFeeder =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl EvoNode.localFeeder) ⟨rfl, rfl⟩,
      fun _ => rfl⟩
  | ext =>
    refine ⟨fun h => Bool.noConfusion h, fun hr => ?_⟩
    have hStay : ∀ a b, EvaluativeIndependence.ReachesAlong evoCoreRel a b →
        a = .ext → b = .ext := by
      intro a b h
      induction h with
      | refl => intro ha; exact ha
      | step _ hst ih => intro ha; exact EvoNode.noConfusion ((ih ha).symm.trans hst.1)
    exact EvoNode.noConfusion (hStay .ext .center hr rfl)
  | oneWay =>
    refine ⟨fun h => Bool.noConfusion h, fun hr => ?_⟩
    have hStay : ∀ a b, EvaluativeIndependence.ReachesAlong evoCoreRel a b →
        a = .oneWay → b = .oneWay := by
      intro a b h
      induction h with
      | refl => intro ha; exact ha
      | step _ hst ih => intro ha; exact EvoNode.noConfusion ((ih ha).symm.trans hst.1)
    exact EvoNode.noConfusion (hStay .oneWay .center hr rfl)

theorem evoWideScope_iff (x : EvoNode) :
    evoWideScope x = true ↔ EvaluativeIndependence.ReachesAlong evoWideRel x .center := by
  cases x with
  | center =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.refl EvoNode.center, fun _ => rfl⟩
  | localFeeder =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl EvoNode.localFeeder) ⟨Or.inl rfl, rfl⟩,
      fun _ => rfl⟩
  | ext =>
    exact ⟨fun _ => EvaluativeIndependence.ReachesAlong.step
        (EvaluativeIndependence.ReachesAlong.refl EvoNode.ext) ⟨Or.inr rfl, rfl⟩,
      fun _ => rfl⟩
  | oneWay =>
    refine ⟨fun h => Bool.noConfusion h, fun hr => ?_⟩
    have hStay : ∀ a b, EvaluativeIndependence.ReachesAlong evoWideRel a b →
        a = .oneWay → b = .oneWay := by
      intro a b h
      induction h with
      | refl => intro ha; exact ha
      | step _ hst ih =>
        intro ha
        have hw := ih ha
        cases hst.1 with
        | inl hl => exact EvoNode.noConfusion (hw.symm.trans hl)
        | inr hr' => exact EvoNode.noConfusion (hw.symm.trans hr')
    exact EvoNode.noConfusion (hStay .oneWay .center hr rfl)

/-! ## Section 1: Co-Evolving Coupling Graph & The Wall-Building Trap -/

set_option genInjectivity false in
/-- Parameters for a co-evolving coupling-graph + reserve model where severing `.ext` costs
`cSever`, sustaining `.ext` costs `cSustain`, within-horizon reflux is `bWithin`, and full
coupled reflux is `bFull > cSustain`. -/
structure CouplingTrapModel where
  floor : Nat
  initRes : Nat
  localSurplus : Nat
  bWithin : Nat
  bFull : Nat
  cSustain : Nat
  cSever : Nat
  local_viable : floor ≤ initRes
  sustain_le_surplus : cSustain ≤ localSurplus
  sever_lt_sustain : bWithin + cSever < cSustain
  full_beats_sustain : cSustain < bFull

set_option genInjectivity false in
/-- Co-evolving graph + reserve state: whether the external reciprocal link is active (`coupled`)
and the current reserve level (`res`). -/
structure CouplingGraphState where
  coupled : Bool
  res : Nat

def trapChoiceRenew (cfg : CouplingTrapModel) (c : EvoNode → Bool) : Nat :=
  cond (c .center && c .localFeeder) cfg.localSurplus 0 +
    cond (c .center && c .localFeeder && c .ext) cfg.bWithin 0

def trapChoiceDraw (cfg : CouplingTrapModel) (c : EvoNode → Bool) : Nat :=
  match c .center && c .localFeeder with
  | false => cfg.initRes + 1
  | true =>
    match c .ext with
    | true => cfg.cSustain
    | false => cfg.cSever

/-- One-step reserve selection formation governing link retention vs. severing at horizon `1`. -/
def trapChoiceFormation (cfg : CouplingTrapModel) : ReserveFormation EvoNode where
  items := evoItems
  eqX := evoEq
  eqX_true := evoEq_true_iff
  floor := cfg.floor
  initRes := cfg.initRes
  step := flooredReserveStep cfg.floor (trapChoiceRenew cfg) (trapChoiceDraw cfg)

/-- Pre-severing coupled-graph formation (full reciprocal coupling active across `{.center, .localFeeder, .ext}`). -/
def coupledTrapRenew (cfg : CouplingTrapModel) (c : EvoNode → Bool) : Nat :=
  cond (c .center) 1 0 + cond (c .localFeeder) 1 0 + cond (c .ext) 1 0 +
    cond (c .center && c .localFeeder && c .ext) (cfg.bFull - cfg.cSustain) 0

def coupledTrapFormation (cfg : CouplingTrapModel) : ReserveFormation EvoNode where
  items := evoItems
  eqX := evoEq
  eqX_true := evoEq_true_iff
  floor := cfg.floor
  initRes := cfg.initRes
  step := flooredReserveStep cfg.floor (coupledTrapRenew cfg) (fun _ => 0)

/-- Post-severing formation after the external link is walled off (`cSever` deducted from
`localSurplus`; `.ext` is isolated with zero return). -/
def severedTrapRenew (cfg : CouplingTrapModel) (c : EvoNode → Bool) : Nat :=
  cond (c .center) 1 0 + cond (c .localFeeder) 1 0 +
    cond (c .center && c .localFeeder) (cfg.localSurplus - cfg.cSever) 0

def severedTrapFormation (cfg : CouplingTrapModel) : ReserveFormation EvoNode where
  items := evoItems
  eqX := evoEq
  eqX_true := evoEq_true_iff
  floor := cfg.floor
  initRes := cfg.initRes
  step := flooredReserveStep cfg.floor (severedTrapRenew cfg) (fun _ => 0)

/-- Co-evolving coupling-graph step driven by `horizonViabilityPolicy (trapChoiceFormation cfg) 1`:
when `evoCoreScope` (severing `.ext`) strictly beats `evoWideScope` (keeping `.ext`) at `H = 1`,
the active link is severed (`coupled := false`). -/
def coEvolveTrapStep (cfg : CouplingTrapModel) (st : CouplingGraphState) : CouplingGraphState :=
  match st.coupled with
  | false => ⟨false, (st.res + cfg.localSurplus) - cfg.cSever⟩
  | true =>
    match Nat.ble ((trapChoiceFormation cfg).orbit evoWideScope 1 + 1)
        ((trapChoiceFormation cfg).orbit evoCoreScope 1) with
    | true => ⟨false, (st.res + cfg.localSurplus) - cfg.cSever⟩
    | false => ⟨true, (st.res + cfg.localSurplus + cfg.bWithin) - cfg.cSustain⟩

theorem trapChoice_sever_beats_keep (cfg : CouplingTrapModel) :
    (trapChoiceFormation cfg).orbit evoWideScope 1 <
      (trapChoiceFormation cfg).orbit evoCoreScope 1 := by
  have hBle : Nat.ble cfg.floor cfg.initRes = true :=
    (CoreHelpers.natBle_true_iff cfg.floor cfg.initRes).mpr cfg.local_viable
  have hKeepEq : (trapChoiceFormation cfg).orbit evoWideScope 1 =
      (cfg.initRes + (cfg.localSurplus + cfg.bWithin)) - cfg.cSustain := by
    change flooredReserveStep cfg.floor (trapChoiceRenew cfg) (trapChoiceDraw cfg)
        evoWideScope cfg.initRes = _
    unfold flooredReserveStep trapChoiceRenew trapChoiceDraw evoWideScope
    rw [hBle]
    rfl
  have hSeverEq : (trapChoiceFormation cfg).orbit evoCoreScope 1 =
      (cfg.initRes + cfg.localSurplus) - cfg.cSever := by
    change flooredReserveStep cfg.floor (trapChoiceRenew cfg) (trapChoiceDraw cfg)
        evoCoreScope cfg.initRes = _
    unfold flooredReserveStep trapChoiceRenew trapChoiceDraw evoCoreScope
    rw [hBle]
    rfl
  rw [hKeepEq, hSeverEq]
  have hSeverLtSustain : cfg.cSever < cfg.cSustain :=
    Nat.lt_of_le_of_lt (Nat.le_add_left cfg.cSever cfg.bWithin) cfg.sever_lt_sustain
  have hSustLe : cfg.cSustain ≤ cfg.initRes + (cfg.localSurplus + cfg.bWithin) :=
    Nat.le_trans cfg.sustain_le_surplus
      (Nat.le_trans (Nat.le_add_right cfg.localSurplus cfg.bWithin)
        (Nat.le_add_left _ cfg.initRes))
  have hSevLe : cfg.cSever ≤ cfg.initRes + cfg.localSurplus :=
    Nat.le_trans (Nat.le_of_lt hSeverLtSustain)
      (Nat.le_trans cfg.sustain_le_surplus (Nat.le_add_left cfg.localSurplus cfg.initRes))
  have hAddKeep : ((cfg.initRes + (cfg.localSurplus + cfg.bWithin)) - cfg.cSustain) +
      (cfg.cSustain + cfg.cSever) =
      (cfg.initRes + cfg.localSurplus) + (cfg.bWithin + cfg.cSever) := by
    rw [← Nat.add_assoc _ cfg.cSustain cfg.cSever, Naturals.sub_add_cancel hSustLe,
      ← Nat.add_assoc cfg.initRes cfg.localSurplus cfg.bWithin,
      Nat.add_assoc (cfg.initRes + cfg.localSurplus) cfg.bWithin cfg.cSever]
  have hAddSever : ((cfg.initRes + cfg.localSurplus) - cfg.cSever) +
      (cfg.cSustain + cfg.cSever) =
      (cfg.initRes + cfg.localSurplus) + cfg.cSustain := by
    rw [Nat.add_comm cfg.cSustain cfg.cSever, ← Nat.add_assoc _ cfg.cSever cfg.cSustain,
      Naturals.sub_add_cancel hSevLe]
  have hSumLt : ((cfg.initRes + (cfg.localSurplus + cfg.bWithin)) - cfg.cSustain) +
      (cfg.cSustain + cfg.cSever) <
      ((cfg.initRes + cfg.localSurplus) - cfg.cSever) + (cfg.cSustain + cfg.cSever) := by
    rw [hAddKeep, hAddSever]
    exact Nat.add_lt_add_left cfg.sever_lt_sustain (cfg.initRes + cfg.localSurplus)
  exact nat_lt_of_add_lt_right hSumLt

theorem coupledTrapFormation_recip (cfg : CouplingTrapModel) :
    (coupledTrapFormation cfg).ReciprocallyCoupledWithin evoWideRel .center 1 := by
  have hBle : Nat.ble cfg.floor cfg.initRes = true :=
    (CoreHelpers.natBle_true_iff cfg.floor cfg.initRes).mpr cfg.local_viable
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    have hc := hAgree .center (.head _)
    have hl := hAgree .localFeeder (.tail _ (.head _))
    have he := hAgree .ext (.tail _ (.tail _ (.head _)))
    change flooredReserveStep cfg.floor (coupledTrapRenew cfg) (fun _ => 0) c₁ cfg.initRes =
      flooredReserveStep cfg.floor (coupledTrapRenew cfg) (fun _ => 0) c₂ cfg.initRes
    unfold flooredReserveStep coupledTrapRenew
    rw [hBle, hc, hl, he]
  · intro c x _ hcx
    change flooredReserveStep cfg.floor (coupledTrapRenew cfg) (fun _ => 0) c cfg.initRes ≤
      flooredReserveStep cfg.floor (coupledTrapRenew cfg) (fun _ => 0)
        (admitOne evoEq c x) cfg.initRes
    unfold flooredReserveStep coupledTrapRenew admitOne evoEq
    rw [hBle]
    dsimp only
    cases x with
    | center =>
      rw [hcx, Nat.sub_zero, Nat.sub_zero]
      cases c .localFeeder <;> cases c .ext <;> dsimp only
      · exact Nat.add_le_add_left (Nat.zero_le 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_right 3 _)) _
    | localFeeder =>
      rw [hcx, Nat.sub_zero, Nat.sub_zero]
      cases c .center <;> cases c .ext <;> dsimp only
      · exact Nat.add_le_add_left (Nat.zero_le 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_right 3 _)) _
    | ext =>
      rw [hcx, Nat.sub_zero, Nat.sub_zero]
      cases c .center <;> cases c .localFeeder <;> dsimp only
      · exact Nat.add_le_add_left (Nat.zero_le 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_right 3 _)) _
    | oneWay =>
      exact Nat.le_refl _
  · intro c x _ hReach hcx
    have hScope : evoWideScope x = true := (evoWideScope_iff x).mpr hReach
    change flooredReserveStep cfg.floor (coupledTrapRenew cfg) (fun _ => 0) c cfg.initRes <
      flooredReserveStep cfg.floor (coupledTrapRenew cfg) (fun _ => 0)
        (admitOne evoEq c x) cfg.initRes
    unfold flooredReserveStep coupledTrapRenew admitOne evoEq
    rw [hBle]
    dsimp only
    rw [Nat.sub_zero, Nat.sub_zero]
    cases x with
    | center =>
      rw [hcx]
      cases c .localFeeder <;> cases c .ext <;> dsimp only
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_succ_self 0) 1)
          (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_succ_self 0) 1)
          (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.lt_succ_self 0) 1) 1)
          (Nat.le_add_right _ _)) _
    | localFeeder =>
      rw [hcx]
      cases c .center <;> cases c .ext <;> dsimp only
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_succ_self 0) 1)
          (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_succ_self 1) 0)
          (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.lt_succ_self 1) 1) 0)
          (Nat.le_add_right _ _)) _
    | ext =>
      rw [hcx]
      cases c .center <;> cases c .localFeeder <;> dsimp only
      · exact Nat.add_lt_add_left (Nat.lt_succ_self 0) _
      · exact Nat.add_lt_add_left (Nat.lt_succ_self 1) _
      · exact Nat.add_lt_add_left (Nat.lt_succ_self 1) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_right _ _)) _
    | oneWay => exact Bool.noConfusion hScope
  · intro c x _ hNotReach _
    change flooredReserveStep cfg.floor (coupledTrapRenew cfg) (fun _ => 0)
        (admitOne evoEq c x) cfg.initRes =
      flooredReserveStep cfg.floor (coupledTrapRenew cfg) (fun _ => 0) c cfg.initRes
    cases x with
    | center => exact False.elim (hNotReach ((evoWideScope_iff .center).mp rfl))
    | localFeeder => exact False.elim (hNotReach ((evoWideScope_iff .localFeeder).mp rfl))
    | ext => exact False.elim (hNotReach ((evoWideScope_iff .ext).mp rfl))
    | oneWay =>
      unfold flooredReserveStep coupledTrapRenew admitOne evoEq
      rfl

theorem severedTrapFormation_recip (cfg : CouplingTrapModel) :
    (severedTrapFormation cfg).ReciprocallyCoupledWithin evoCoreRel .center 1 := by
  have hBle : Nat.ble cfg.floor cfg.initRes = true :=
    (CoreHelpers.natBle_true_iff cfg.floor cfg.initRes).mpr cfg.local_viable
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    have hc := hAgree .center (.head _)
    have hl := hAgree .localFeeder (.tail _ (.head _))
    change flooredReserveStep cfg.floor (severedTrapRenew cfg) (fun _ => 0) c₁ cfg.initRes =
      flooredReserveStep cfg.floor (severedTrapRenew cfg) (fun _ => 0) c₂ cfg.initRes
    unfold flooredReserveStep severedTrapRenew
    rw [hBle, hc, hl]
  · intro c x _ hcx
    change flooredReserveStep cfg.floor (severedTrapRenew cfg) (fun _ => 0) c cfg.initRes ≤
      flooredReserveStep cfg.floor (severedTrapRenew cfg) (fun _ => 0)
        (admitOne evoEq c x) cfg.initRes
    unfold flooredReserveStep severedTrapRenew admitOne evoEq
    rw [hBle]
    dsimp only
    cases x with
    | center =>
      rw [hcx, Nat.sub_zero, Nat.sub_zero]
      cases c .localFeeder <;> dsimp only
      · exact Nat.add_le_add_left (Nat.zero_le 1) _
      · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)) _
    | localFeeder =>
      rw [hcx, Nat.sub_zero, Nat.sub_zero]
      cases c .center <;> dsimp only
      · exact Nat.add_le_add_left (Nat.zero_le 1) _
      · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)) _
    | ext => exact Nat.le_refl _
    | oneWay => exact Nat.le_refl _
  · intro c x _ hReach hcx
    have hScope : evoCoreScope x = true := (evoCoreScope_iff x).mpr hReach
    change flooredReserveStep cfg.floor (severedTrapRenew cfg) (fun _ => 0) c cfg.initRes <
      flooredReserveStep cfg.floor (severedTrapRenew cfg) (fun _ => 0)
        (admitOne evoEq c x) cfg.initRes
    unfold flooredReserveStep severedTrapRenew admitOne evoEq
    rw [hBle]
    dsimp only
    rw [Nat.sub_zero, Nat.sub_zero]
    cases x with
    | center =>
      rw [hcx]
      cases c .localFeeder <;> dsimp only
      · exact Nat.add_lt_add_left (Nat.lt_succ_self 0) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right _ _)) _
    | localFeeder =>
      rw [hcx]
      cases c .center <;> dsimp only
      · exact Nat.add_lt_add_left (Nat.lt_succ_self 0) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right _ _)) _
    | ext => exact Bool.noConfusion hScope
    | oneWay => exact Bool.noConfusion hScope
  · intro c x _ hNotReach _
    change flooredReserveStep cfg.floor (severedTrapRenew cfg) (fun _ => 0)
        (admitOne evoEq c x) cfg.initRes =
      flooredReserveStep cfg.floor (severedTrapRenew cfg) (fun _ => 0) c cfg.initRes
    cases x with
    | center => exact False.elim (hNotReach ((evoCoreScope_iff .center).mp rfl))
    | localFeeder => exact False.elim (hNotReach ((evoCoreScope_iff .localFeeder).mp rfl))
    | ext =>
      unfold flooredReserveStep severedTrapRenew admitOne evoEq
      rfl
    | oneWay =>
      unfold flooredReserveStep severedTrapRenew admitOne evoEq
      rfl

theorem severedTrapFormation_ext_zero_return (cfg : CouplingTrapModel) :
    ZeroReturnAtAllHorizons (severedTrapFormation cfg) .ext := by
  intro c t
  induction t with
  | zero => rfl
  | succ k ih =>
    change (severedTrapFormation cfg).orbit (admitOne evoEq c .ext) k =
      (severedTrapFormation cfg).orbit c k at ih
    show (severedTrapFormation cfg).step (admitOne evoEq c .ext)
        ((severedTrapFormation cfg).orbit (admitOne evoEq c .ext) k) =
      (severedTrapFormation cfg).step c ((severedTrapFormation cfg).orbit c k)
    rw [ih]
    unfold severedTrapFormation flooredReserveStep severedTrapRenew admitOne evoEq
    rfl

theorem severedTrapFormation_oneWay_zero_return (cfg : CouplingTrapModel) :
    ZeroReturnAtAllHorizons (severedTrapFormation cfg) .oneWay := by
  intro c t
  induction t with
  | zero => rfl
  | succ k ih =>
    change (severedTrapFormation cfg).orbit (admitOne evoEq c .oneWay) k =
      (severedTrapFormation cfg).orbit c k at ih
    show (severedTrapFormation cfg).step (admitOne evoEq c .oneWay)
        ((severedTrapFormation cfg).orbit (admitOne evoEq c .oneWay) k) =
      (severedTrapFormation cfg).step c ((severedTrapFormation cfg).orbit c k)
    rw [ih]
    unfold severedTrapFormation flooredReserveStep severedTrapRenew admitOne evoEq
    rfl

/-- **Deliverable 1 — Endogenous Decoupling Wall-Building Trap (`endogenous_decoupling_wall_building_trap`, `0` axioms):**
Whenever `bWithin + cSever < cSustain`:
1. `horizonViabilityPolicy (trapChoiceFormation cfg) 1` strictly prefers severing `.ext`
   (`evoCoreScope`) over keeping `.ext` (`evoWideScope`), driving `coEvolveTrapStep cfg` to set
   `coupled := false`;
2. In the severed regime `severedTrapFormation cfg`, `.ext` is reduced to `ZeroReturnAtAllHorizons`
   and excluded from `EndoRelevantAt H'` at every horizon `H'`;
3. `EndoRelevantAt 1` strictly contracts (`EvaluativeIndependence.ScopeLt`) from
   `coupledTrapFormation cfg` (`{.center, .localFeeder, .ext}`) to `severedTrapFormation cfg`
   (`{.center, .localFeeder}`). -/
theorem endogenous_decoupling_wall_building_trap (cfg : CouplingTrapModel) :
    (RevealedPref (horizonViabilityPolicy (trapChoiceFormation cfg) 1) evoWideScope evoCoreScope ∧
      (coEvolveTrapStep cfg ⟨true, cfg.initRes⟩).coupled = false) ∧
    (ZeroReturnAtAllHorizons (severedTrapFormation cfg) .ext ∧
      ∀ H' : Nat, ¬ (severedTrapFormation cfg).EndoRelevantAt H' .ext) ∧
    EvaluativeIndependence.ScopeLt
      (fun (_ : Unit) (_ : Nat) (x : EvoNode) =>
        x ∈ (severedTrapFormation cfg).items ∧ (severedTrapFormation cfg).EndoRelevantAt 1 x)
      (fun (_ : Unit) (_ : Nat) (x : EvoNode) =>
        x ∈ (coupledTrapFormation cfg).items ∧ (coupledTrapFormation cfg).EndoRelevantAt 1 x) := by
  have hLt := trapChoice_sever_beats_keep cfg
  have hPref : RevealedPref (horizonViabilityPolicy (trapChoiceFormation cfg) 1)
      evoWideScope evoCoreScope :=
    (scorePolicy_revealedPref_iff _ evoWideScope evoCoreScope).mpr hLt
  have hCoEvolve : (coEvolveTrapStep cfg ⟨true, cfg.initRes⟩).coupled = false := by
    unfold coEvolveTrapStep
    rw [(CoreHelpers.natBle_true_iff _ _).mpr hLt]
  have hZero := severedTrapFormation_ext_zero_return cfg
  have hNever := (one_way_bearer_never_in_endogenous_scope (severedTrapFormation cfg) hZero).1
  have hSubRel : ∀ x y, evoCoreRel x y → evoWideRel x y :=
    fun _ _ ⟨hx, hy⟩ => ⟨Or.inl hx, hy⟩
  have hExtOut : ¬ EvaluativeIndependence.ReachesAlong evoCoreRel .ext .center :=
    fun hr => Bool.noConfusion ((evoCoreScope_iff .ext).mpr hr)
  have hExtIn : EvaluativeIndependence.ReachesAlong evoWideRel .ext .center :=
    (evoWideScope_iff .ext).mp rfl
  have hWiden := reciprocal_coupling_strictly_widens_endoScope
    (severedTrapFormation cfg) (coupledTrapFormation cfg) rfl
    evoCoreRel evoWideRel .center 1 1 evoCoreScope evoWideScope
    hSubRel (fun x _ => evoCoreScope_iff x) (fun x _ => evoWideScope_iff x)
    (severedTrapFormation_recip cfg) (coupledTrapFormation_recip cfg)
    (.tail _ (.tail _ (.head _))) hExtOut hExtIn
  exact ⟨⟨hPref, hCoEvolve⟩, ⟨hZero, hNever⟩, hWiden.2.2.1⟩

/-- Concrete parameter witness for the wall-building trap (`floor = 2, initRes = 6,
localSurplus = 4, bWithin = 0, bFull = 6, cSustain = 3, cSever = 1`). -/
def wallTrapWitnessModel : CouplingTrapModel where
  floor := 2
  initRes := 6
  localSurplus := 4
  bWithin := 0
  bFull := 6
  cSustain := 3
  cSever := 1
  local_viable := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 4))
  sustain_le_surplus := Nat.le_succ 3
  sever_lt_sustain := Nat.succ_lt_succ (Nat.zero_lt_succ 1)
  full_beats_sustain := Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 2)))

/-- Single delayed-reflux formation whose `H = 1` reserve prefers severing (`7 < 9`) while its
`H = 2` reserve reveals `.ext` (`12 < 14`), illustrating why short-horizon selection triggers
the wall-building trap. -/
def concreteDelayedTrapStep (c : EvoNode → Bool) (r : Nat) : Nat :=
  match Nat.beq r 6 with
  | true =>
    match c .center with
    | false => 1
    | true =>
      match c .localFeeder with
      | false => 1
      | true =>
        match c .ext with
        | false => 9
        | true => 7
  | false =>
    match Nat.beq r 9 with
    | true => 12
    | false =>
      match Nat.beq r 7 with
      | true => 14
      | false =>
        match Nat.beq r 12 with
        | true => 15
        | false =>
          match Nat.beq r 14 with
          | true => 21
          | false => match Nat.ble 2 r with | true => r | false => 0

def concreteDelayedTrapFormation : ReserveFormation EvoNode where
  items := evoItems
  eqX := evoEq
  eqX_true := evoEq_true_iff
  floor := 2
  initRes := 6
  step := concreteDelayedTrapStep

/-- **Concrete Constructive Wall-Building Trap Witness (`wall_building_trap_witness`, `0` axioms):**
Exhibits `concreteDelayedTrapFormation` (`orbit evoWideScope 1 = 7 < 9 = orbit evoCoreScope 1` at
`H = 1`, yet `orbit evoCoreScope 2 = 12 < 14 = orbit evoWideScope 2` at `H = 2`) alongside the
eternally viable severed local core `CourseViable (severedTrapFormation wallTrapWitnessModel) evoCoreScope`
and `endogenous_decoupling_wall_building_trap wallTrapWitnessModel`. -/
theorem wall_building_trap_witness :
    (RevealedPref (horizonViabilityPolicy concreteDelayedTrapFormation 1)
        evoWideScope evoCoreScope ∧
      concreteDelayedTrapFormation.EndoRelevantAt 2 .ext) ∧
    (severedTrapFormation wallTrapWitnessModel).CourseViable evoCoreScope ∧
    (ZeroReturnAtAllHorizons (severedTrapFormation wallTrapWitnessModel) .ext ∧
      EvaluativeIndependence.ScopeLt
        (fun (_ : Unit) (_ : Nat) (x : EvoNode) =>
          x ∈ evoItems ∧ (severedTrapFormation wallTrapWitnessModel).EndoRelevantAt 1 x)
        (fun (_ : Unit) (_ : Nat) (x : EvoNode) =>
          x ∈ evoItems ∧ (coupledTrapFormation wallTrapWitnessModel).EndoRelevantAt 1 x)) := by
  have hPref1 : RevealedPref (horizonViabilityPolicy concreteDelayedTrapFormation 1)
      evoWideScope evoCoreScope :=
    (scorePolicy_revealedPref_iff _ evoWideScope evoCoreScope).mpr
      (Nat.lt_trans (Nat.lt_succ_self 7) (Nat.lt_succ_self 8))
  have hRel2 : concreteDelayedTrapFormation.EndoRelevantAt 2 .ext :=
    ⟨evoCoreScope, rfl, Nat.lt_trans (Nat.lt_succ_self 12) (Nat.lt_succ_self 13)⟩
  have hViabCore : (severedTrapFormation wallTrapWitnessModel).CourseViable evoCoreScope :=
    (floored_sustainable_viable 2 (severedTrapRenew wallTrapWitnessModel) (fun _ => 0)
      (severedTrapFormation wallTrapWitnessModel)
      (fun _ _ => rfl) rfl
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 4)))
      (show 0 ≤ severedTrapRenew wallTrapWitnessModel evoCoreScope from Nat.zero_le _)).2
  have hTrap := endogenous_decoupling_wall_building_trap wallTrapWitnessModel
  exact ⟨⟨hPref1, hRel2⟩, hViabCore, hTrap.2.1.1, hTrap.2.2⟩

/-! ## Section 2: Multi-Agent Reciprocation Spread & Lock Threshold -/

set_option genInjectivity false in
/-- Multi-agent / network co-evolution model with wide subnetwork indicator `inWide`,
assortative matching interface `hasAssortativeInterface`, and threshold `cSustain + rSever < bRecip`. -/
structure RecipNetworkModel (Agent : Type) where
  inWide : Agent → Bool
  hasAssortativeInterface : (Agent → Bool) → Agent → Bool
  floor : Nat
  baseSurplus : Nat
  bRecip : Nat
  cSustain : Nat
  rSever : Nat
  threshold_holds : cSustain + rSever < bRecip

set_option genInjectivity false in
/-- Network co-evolution state tracking coupling configuration and shared reserve. -/
structure NetState (Agent : Type) where
  coupled : Agent → Bool
  res : Nat

/-- Assortative closure: once all wide-network agents are coupled, every wide-network agent sees
an active assortative interface. -/
def AssortativeClosed {Agent : Type} (M : RecipNetworkModel Agent) : Prop :=
  ∀ cfg : Agent → Bool, (∀ a, M.inWide a = true → cfg a = true) →
    ∀ a, M.inWide a = true → M.hasAssortativeInterface cfg a = true

/-- Modal + `Gfp` invariance lock predicate for a step relation `R`, viability guard, and invariant `Inv`. -/
def ModalLocked {S : Type} (R : S → S → Prop) (guard Inv : S → Prop) : Prop :=
  Closed R Inv ∧ ∀ s, Inv s → Gfp (guardBoxOp R guard) s

def WideLockInvariant {Agent : Type} (M : RecipNetworkModel Agent) (s : NetState Agent) : Prop :=
  (∀ a, M.inWide a = true → s.coupled a = true) ∧ M.floor ≤ s.res

def netNextCoupled {Agent : Type} (M : RecipNetworkModel Agent) (cfg : Agent → Bool)
    (a : Agent) : Bool :=
  match M.inWide a && M.hasAssortativeInterface cfg a &&
      Nat.ble (M.baseSurplus + M.rSever + 1) ((M.baseSurplus + M.bRecip) - M.cSustain) with
  | true => true
  | false => false

def netStep {Agent : Type} (M : RecipNetworkModel Agent) (s : NetState Agent) : NetState Agent :=
  ⟨netNextCoupled M s.coupled,
   match Nat.ble M.floor s.res with
   | false => 0
   | true => s.res + ((M.baseSurplus + M.bRecip) - M.cSustain)⟩

def netStepRel {Agent : Type} (M : RecipNetworkModel Agent) (s s' : NetState Agent) : Prop :=
  s' = netStep M s

theorem net_threshold_sustain_beats_sever {Agent : Type} (M : RecipNetworkModel Agent) :
    M.baseSurplus + M.rSever < (M.baseSurplus + M.bRecip) - M.cSustain := by
  have h1 : M.baseSurplus + (M.cSustain + M.rSever) < M.baseSurplus + M.bRecip :=
    Nat.add_lt_add_left M.threshold_holds M.baseSurplus
  rw [Nat.add_left_comm M.baseSurplus M.cSustain M.rSever] at h1
  exact lt_sub_of_add_lt h1

theorem net_wide_lock_modal_gfp {Agent : Type} (M : RecipNetworkModel Agent)
    (hAssort : AssortativeClosed M) :
    ModalLocked (netStepRel M) (fun st => M.floor ≤ st.res) (WideLockInvariant M) := by
  have hBeat : Nat.ble (M.baseSurplus + M.rSever + 1)
      ((M.baseSurplus + M.bRecip) - M.cSustain) = true :=
    (CoreHelpers.natBle_true_iff _ _).mpr (net_threshold_sustain_beats_sever M)
  have hClosed : Closed (netStepRel M) (WideLockInvariant M) := by
    intro s ⟨hCoup, hRes⟩ s' hStep
    subst hStep
    refine ⟨fun a ha => ?_, ?_⟩
    · change netNextCoupled M s.coupled a = true
      unfold netNextCoupled
      rw [ha, hAssort s.coupled hCoup a ha, hBeat]
      rfl
    · unfold netStep
      rw [(CoreHelpers.natBle_true_iff M.floor s.res).mpr hRes]
      exact Nat.le_trans hRes (Nat.le_add_right s.res _)
  have hPost : PostFixed (guardBoxOp (netStepRel M) (fun st => M.floor ≤ st.res))
      (WideLockInvariant M) :=
    (postFixed_guardBoxOp_iff (netStepRel M) (fun st => M.floor ≤ st.res)
      (WideLockInvariant M)).mpr ⟨fun _ h => h.2, hClosed⟩
  exact ⟨hClosed, gfp_greatest hPost⟩

theorem net_reciprocation_spread_one_step {Agent : Type} (M : RecipNetworkModel Agent)
    (s₀ : NetState Agent) (hRes : M.floor ≤ s₀.res)
    (hSeed : ∀ a, M.inWide a = true → M.hasAssortativeInterface s₀.coupled a = true) :
    WideLockInvariant M (netStep M s₀) := by
  have hBeat : Nat.ble (M.baseSurplus + M.rSever + 1)
      ((M.baseSurplus + M.bRecip) - M.cSustain) = true :=
    (CoreHelpers.natBle_true_iff _ _).mpr (net_threshold_sustain_beats_sever M)
  refine ⟨fun a ha => ?_, ?_⟩
  · change netNextCoupled M s₀.coupled a = true
    unfold netNextCoupled
    rw [ha, hSeed a ha, hBeat]
    rfl
  · unfold netStep
    rw [(CoreHelpers.natBle_true_iff M.floor s₀.res).mpr hRes]
    exact Nat.le_trans hRes (Nat.le_add_right s₀.res _)

/-- Coupled reserve formation induced when wide-network reciprocation locks in over `EvoNode`
(`floor, initRes, surplus = bRecip - cSustain`). -/
def wideLockedRenew (surplus : Nat) (c : EvoNode → Bool) : Nat :=
  cond (c .center) 1 0 + cond (c .localFeeder) 1 0 + cond (c .ext) 1 0 +
    cond (c .center && c .localFeeder && c .ext) surplus 0

def wideLockedFormation (floor initRes surplus : Nat) : ReserveFormation EvoNode where
  items := evoItems
  eqX := evoEq
  eqX_true := evoEq_true_iff
  floor := floor
  initRes := initRes
  step := flooredReserveStep floor (wideLockedRenew surplus) (fun _ => 0)

def coreOnlyRenew (localSurplus : Nat) (c : EvoNode → Bool) : Nat :=
  cond (c .center) 1 0 + cond (c .localFeeder) 1 0 +
    cond (c .center && c .localFeeder) localSurplus 0

def coreOnlyFormation (floor initRes localSurplus : Nat) : ReserveFormation EvoNode where
  items := evoItems
  eqX := evoEq
  eqX_true := evoEq_true_iff
  floor := floor
  initRes := initRes
  step := flooredReserveStep floor (coreOnlyRenew localSurplus) (fun _ => 0)

theorem wideLockedFormation_recip (floor initRes surplus : Nat) (hViab : floor ≤ initRes) :
    (wideLockedFormation floor initRes surplus).ReciprocallyCoupledWithin evoWideRel .center 1 := by
  have hBle : Nat.ble floor initRes = true :=
    (CoreHelpers.natBle_true_iff floor initRes).mpr hViab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    have hc := hAgree .center (.head _)
    have hl := hAgree .localFeeder (.tail _ (.head _))
    have he := hAgree .ext (.tail _ (.tail _ (.head _)))
    change flooredReserveStep floor (wideLockedRenew surplus) (fun _ => 0) c₁ initRes =
      flooredReserveStep floor (wideLockedRenew surplus) (fun _ => 0) c₂ initRes
    unfold flooredReserveStep wideLockedRenew
    rw [hBle, hc, hl, he]
  · intro c x _ hcx
    change flooredReserveStep floor (wideLockedRenew surplus) (fun _ => 0) c initRes ≤
      flooredReserveStep floor (wideLockedRenew surplus) (fun _ => 0)
        (admitOne evoEq c x) initRes
    unfold flooredReserveStep wideLockedRenew admitOne evoEq
    rw [hBle]
    dsimp only
    cases x with
    | center =>
      rw [hcx, Nat.sub_zero, Nat.sub_zero]
      cases c .localFeeder <;> cases c .ext <;> dsimp only
      · exact Nat.add_le_add_left (Nat.zero_le 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_right 3 _)) _
    | localFeeder =>
      rw [hcx, Nat.sub_zero, Nat.sub_zero]
      cases c .center <;> cases c .ext <;> dsimp only
      · exact Nat.add_le_add_left (Nat.zero_le 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_right 3 _)) _
    | ext =>
      rw [hcx, Nat.sub_zero, Nat.sub_zero]
      cases c .center <;> cases c .localFeeder <;> dsimp only
      · exact Nat.add_le_add_left (Nat.zero_le 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_succ 1) _
      · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 2) (Nat.le_add_right 3 _)) _
    | oneWay => exact Nat.le_refl _
  · intro c x _ hReach hcx
    have hScope : evoWideScope x = true := (evoWideScope_iff x).mpr hReach
    change flooredReserveStep floor (wideLockedRenew surplus) (fun _ => 0) c initRes <
      flooredReserveStep floor (wideLockedRenew surplus) (fun _ => 0)
        (admitOne evoEq c x) initRes
    unfold flooredReserveStep wideLockedRenew admitOne evoEq
    rw [hBle]
    dsimp only
    rw [Nat.sub_zero, Nat.sub_zero]
    cases x with
    | center =>
      rw [hcx]
      cases c .localFeeder <;> cases c .ext <;> dsimp only
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_succ_self 0) 1)
          (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_succ_self 0) 1)
          (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.lt_succ_self 0) 1) 1)
          (Nat.le_add_right _ _)) _
    | localFeeder =>
      rw [hcx]
      cases c .center <;> cases c .ext <;> dsimp only
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 0) (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_succ_self 0) 1)
          (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_right (Nat.lt_succ_self 1) 0)
          (Nat.le_add_right _ _)) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le
          (Nat.add_lt_add_right (Nat.add_lt_add_right (Nat.lt_succ_self 1) 1) 0)
          (Nat.le_add_right _ _)) _
    | ext =>
      rw [hcx]
      cases c .center <;> cases c .localFeeder <;> dsimp only
      · exact Nat.add_lt_add_left (Nat.lt_succ_self 0) _
      · exact Nat.add_lt_add_left (Nat.lt_succ_self 1) _
      · exact Nat.add_lt_add_left (Nat.lt_succ_self 1) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_right _ _)) _
    | oneWay => exact Bool.noConfusion hScope
  · intro c x _ hNotReach _
    change flooredReserveStep floor (wideLockedRenew surplus) (fun _ => 0)
        (admitOne evoEq c x) initRes =
      flooredReserveStep floor (wideLockedRenew surplus) (fun _ => 0) c initRes
    cases x with
    | center => exact False.elim (hNotReach ((evoWideScope_iff .center).mp rfl))
    | localFeeder => exact False.elim (hNotReach ((evoWideScope_iff .localFeeder).mp rfl))
    | ext => exact False.elim (hNotReach ((evoWideScope_iff .ext).mp rfl))
    | oneWay =>
      unfold flooredReserveStep wideLockedRenew admitOne evoEq
      rfl

theorem coreOnlyFormation_recip (floor initRes localSurplus : Nat) (hViab : floor ≤ initRes) :
    (coreOnlyFormation floor initRes localSurplus).ReciprocallyCoupledWithin evoCoreRel .center 1 := by
  have hBle : Nat.ble floor initRes = true :=
    (CoreHelpers.natBle_true_iff floor initRes).mpr hViab
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    have hc := hAgree .center (.head _)
    have hl := hAgree .localFeeder (.tail _ (.head _))
    change flooredReserveStep floor (coreOnlyRenew localSurplus) (fun _ => 0) c₁ initRes =
      flooredReserveStep floor (coreOnlyRenew localSurplus) (fun _ => 0) c₂ initRes
    unfold flooredReserveStep coreOnlyRenew
    rw [hBle, hc, hl]
  · intro c x _ hcx
    change flooredReserveStep floor (coreOnlyRenew localSurplus) (fun _ => 0) c initRes ≤
      flooredReserveStep floor (coreOnlyRenew localSurplus) (fun _ => 0)
        (admitOne evoEq c x) initRes
    unfold flooredReserveStep coreOnlyRenew admitOne evoEq
    rw [hBle]
    dsimp only
    cases x with
    | center =>
      rw [hcx, Nat.sub_zero, Nat.sub_zero]
      cases c .localFeeder <;> dsimp only
      · exact Nat.add_le_add_left (Nat.zero_le 1) _
      · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)) _
    | localFeeder =>
      rw [hcx, Nat.sub_zero, Nat.sub_zero]
      cases c .center <;> dsimp only
      · exact Nat.add_le_add_left (Nat.zero_le 1) _
      · exact Nat.add_le_add_left (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_right 2 _)) _
    | ext => exact Nat.le_refl _
    | oneWay => exact Nat.le_refl _
  · intro c x _ hReach hcx
    have hScope : evoCoreScope x = true := (evoCoreScope_iff x).mpr hReach
    change flooredReserveStep floor (coreOnlyRenew localSurplus) (fun _ => 0) c initRes <
      flooredReserveStep floor (coreOnlyRenew localSurplus) (fun _ => 0)
        (admitOne evoEq c x) initRes
    unfold flooredReserveStep coreOnlyRenew admitOne evoEq
    rw [hBle]
    dsimp only
    rw [Nat.sub_zero, Nat.sub_zero]
    cases x with
    | center =>
      rw [hcx]
      cases c .localFeeder <;> dsimp only
      · exact Nat.add_lt_add_left (Nat.lt_succ_self 0) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right _ _)) _
    | localFeeder =>
      rw [hcx]
      cases c .center <;> dsimp only
      · exact Nat.add_lt_add_left (Nat.lt_succ_self 0) _
      · exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (Nat.le_add_right _ _)) _
    | ext => exact Bool.noConfusion hScope
    | oneWay => exact Bool.noConfusion hScope
  · intro c x _ hNotReach _
    change flooredReserveStep floor (coreOnlyRenew localSurplus) (fun _ => 0)
        (admitOne evoEq c x) initRes =
      flooredReserveStep floor (coreOnlyRenew localSurplus) (fun _ => 0) c initRes
    cases x with
    | center => exact False.elim (hNotReach ((evoCoreScope_iff .center).mp rfl))
    | localFeeder => exact False.elim (hNotReach ((evoCoreScope_iff .localFeeder).mp rfl))
    | ext =>
      unfold flooredReserveStep coreOnlyRenew admitOne evoEq
      rfl
    | oneWay =>
      unfold flooredReserveStep coreOnlyRenew admitOne evoEq
      rfl

/-- **Deliverable 2 — Endogenous Reciprocation Spread & Lock Threshold (`endogenous_reciprocation_spread_and_lock_threshold`, `0` axioms):**
Whenever `cSustain + rSever < bRecip` (`M.threshold_holds`) and `AssortativeClosed M`:
1. `WideLockInvariant M` is `ModalLocked` (`Modal.Closed` & `Modal.Gfp`-invariant) under
   `netStepRel M`, and any seed state `s₀` satisfying `M.floor ≤ s₀.res` and active assortative
   interface spreads wide coupling into `WideLockInvariant M` in one step;
2. Once locked into `wideLockedFormation`, the boundary process `.ext` enters `EndoRelevantAt 1`
   (strictly outside `coreOnlyFormation`'s `EndoRelevantAt 1`);
3. `horizonViabilityPolicy` on `wideLockedFormation` satisfies `Weighting.IncreasingInOwn evoItems evoWideScope`. -/
theorem endogenous_reciprocation_spread_and_lock_threshold {Agent : Type}
    (M : RecipNetworkModel Agent) (hAssort : AssortativeClosed M)
    (s₀ : NetState Agent) (hRes : M.floor ≤ s₀.res)
    (hSeed : ∀ a, M.inWide a = true → M.hasAssortativeInterface s₀.coupled a = true)
    (initRes : Nat) (hViab : M.floor ≤ initRes) :
    (ModalLocked (netStepRel M) (fun st => M.floor ≤ st.res) (WideLockInvariant M) ∧
      WideLockInvariant M (netStep M s₀)) ∧
    ((wideLockedFormation M.floor initRes (M.bRecip - M.cSustain)).EndoRelevantAt 1 .ext ∧
      ¬ (coreOnlyFormation M.floor initRes M.baseSurplus).EndoRelevantAt 1 .ext) ∧
    Weighting.IncreasingInOwn evoItems evoWideScope
      (RevealedPref (horizonViabilityPolicy
        (wideLockedFormation M.floor initRes (M.bRecip - M.cSustain)) 1)) := by
  have hLock := net_wide_lock_modal_gfp M hAssort
  have hSpread := net_reciprocation_spread_one_step M s₀ hRes hSeed
  have hSubRel : ∀ x y, evoCoreRel x y → evoWideRel x y :=
    fun _ _ ⟨hx, hy⟩ => ⟨Or.inl hx, hy⟩
  have hExtOut : ¬ EvaluativeIndependence.ReachesAlong evoCoreRel .ext .center :=
    fun hr => Bool.noConfusion ((evoCoreScope_iff .ext).mpr hr)
  have hExtIn : EvaluativeIndependence.ReachesAlong evoWideRel .ext .center :=
    (evoWideScope_iff .ext).mp rfl
  have hWiden := reciprocal_coupling_strictly_widens_endoScope
    (coreOnlyFormation M.floor initRes M.baseSurplus)
    (wideLockedFormation M.floor initRes (M.bRecip - M.cSustain)) rfl
    evoCoreRel evoWideRel .center 1 1 evoCoreScope evoWideScope
    hSubRel (fun x _ => evoCoreScope_iff x) (fun x _ => evoWideScope_iff x)
    (coreOnlyFormation_recip M.floor initRes M.baseSurplus hViab)
    (wideLockedFormation_recip M.floor initRes (M.bRecip - M.cSustain) hViab)
    (.tail _ (.tail _ (.head _))) hExtOut hExtIn
  exact ⟨⟨hLock, hSpread⟩, hWiden.2.1, hWiden.2.2.2.2.1⟩

/-- Concrete 4-node network instantiation (`bRecip = 6 > cSustain + rSever = 3 + 2`) showing
one-step spread from `evoCoreScope` (`.ext = false`) into `evoWideScope` (`.ext = true`). -/
def evoRecipNetwork : RecipNetworkModel EvoNode where
  inWide := evoWideScope
  hasAssortativeInterface cfg a :=
    match a with
    | .center => cfg .localFeeder
    | .localFeeder => cfg .center
    | .ext => cfg .center && cfg .localFeeder
    | .oneWay => false
  floor := 2
  baseSurplus := 2
  bRecip := 6
  cSustain := 3
  rSever := 2
  threshold_holds := Nat.lt_succ_self 5

theorem evoRecipNetwork_assortativeClosed : AssortativeClosed evoRecipNetwork := by
  intro cfg hAll a ha
  cases a with
  | center => exact hAll .localFeeder rfl
  | localFeeder => exact hAll .center rfl
  | ext =>
    change (cfg .center && cfg .localFeeder) = true
    rw [hAll .center rfl, hAll .localFeeder rfl]
    rfl
  | oneWay => exact Bool.noConfusion ha

/-- **Concrete Reciprocation Spread Witness (`reciprocation_spread_witness`, `0` axioms):**
Starting from `⟨evoCoreScope, 4⟩` (where `.ext` is uncoupled), one step of `netStep evoRecipNetwork`
flips `.ext` to `true`, locks into `ModalLocked`, pulls `.ext` into `EndoRelevantAt 1`, and
yields `Weighting.IncreasingInOwn evoItems evoWideScope`. -/
theorem reciprocation_spread_witness :
    ((netStep evoRecipNetwork ⟨evoCoreScope, 4⟩).coupled .ext = true ∧
      WideLockInvariant evoRecipNetwork (netStep evoRecipNetwork ⟨evoCoreScope, 4⟩)) ∧
    ModalLocked (netStepRel evoRecipNetwork) (fun st => 2 ≤ st.res)
      (WideLockInvariant evoRecipNetwork) ∧
    ((wideLockedFormation 2 4 3).EndoRelevantAt 1 .ext ∧
      Weighting.IncreasingInOwn evoItems evoWideScope
        (RevealedPref (horizonViabilityPolicy (wideLockedFormation 2 4 3) 1))) := by
  have hSeed : ∀ a, evoRecipNetwork.inWide a = true →
      evoRecipNetwork.hasAssortativeInterface evoCoreScope a = true := by
    intro a ha
    cases a with
    | center => rfl
    | localFeeder => rfl
    | ext => rfl
    | oneWay => exact Bool.noConfusion ha
  have hMain := endogenous_reciprocation_spread_and_lock_threshold evoRecipNetwork
    evoRecipNetwork_assortativeClosed ⟨evoCoreScope, 4⟩
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2))) hSeed 4
    (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))
  exact ⟨⟨hMain.1.2.1 .ext rfl, hMain.1.2⟩, hMain.1.1, hMain.2.1.1, hMain.2.2⟩

/-! ## Section 3: Hysteresis & Irreversible Contraction Wall -/

set_option genInjectivity false in
/-- Bistable hysteresis parameters comparing steady-state wide equilibrium against post-contraction
rebuilding under horizon `horizon`, free-riding lag `freeRideLag`, sever cost `cSever` vs threshold
`severThresh`, and bounded local perturbation `pertBound < rebuildGap`. -/
structure HysteresisModel where
  floor : Nat
  horizon : Nat
  freeRideLag : Nat
  cSustain : Nat
  cSever : Nat
  severThresh : Nat
  bRecipSteady : Nat
  rebuildGap : Nat
  pertBound : Nat
  gap_pos : pertBound < rebuildGap
  steady_viable : cSustain ≤ bRecipSteady

set_option genInjectivity false in
/-- State `(coupled, res)` of the hysteresis dynamical system. -/
structure HystState where
  coupled : Bool
  res : Nat

def WideEquilibrium (M : HysteresisModel) (s : HystState) : Prop :=
  s.coupled = true ∧ M.floor ≤ s.res

def hystStep (M : HysteresisModel) (δ : Nat) (s : HystState) : HystState :=
  match s.coupled with
  | true =>
    match Nat.ble M.severThresh M.cSever with
    | true =>
      ⟨true,
       match Nat.ble M.floor s.res with
       | true => (s.res + M.bRecipSteady) - M.cSustain
       | false => 0⟩
    | false => ⟨false, s.res⟩
  | false =>
    match Nat.ble M.rebuildGap δ && Nat.ble M.freeRideLag M.horizon &&
        Nat.ble M.severThresh M.cSever with
    | true => ⟨true, s.res⟩
    | false => ⟨false, s.res⟩

def hystOrbit (M : HysteresisModel) (pSeq : Nat → Nat) (s₀ : HystState) : Nat → HystState
  | 0 => s₀
  | t + 1 => hystStep M (pSeq t) (hystOrbit M pSeq s₀ t)

theorem hyst_wide_equilibrium_closed (M : HysteresisModel) (hSever : M.severThresh ≤ M.cSever)
    (δ : Nat) :
    ∀ s, WideEquilibrium M s → WideEquilibrium M (hystStep M δ s) := by
  intro s ⟨hCoup, hRes⟩
  unfold hystStep
  rw [hCoup, (CoreHelpers.natBle_true_iff M.severThresh M.cSever).mpr hSever,
    (CoreHelpers.natBle_true_iff M.floor s.res).mpr hRes]
  refine ⟨rfl, ?_⟩
  have hMono : s.res ≤ (s.res + M.bRecipSteady) - M.cSustain :=
    Naturals.le_sub_of_add_le (Nat.add_comm s.res M.cSustain ▸ Nat.add_le_add_left M.steady_viable s.res)
  exact Nat.le_trans hRes hMono

theorem hyst_contracted_step_stays_false (M : HysteresisModel) {δ : Nat} {s : HystState}
    (hFalse : s.coupled = false)
    (hBlock : M.horizon < M.freeRideLag ∨ M.cSever < M.severThresh ∨ δ < M.rebuildGap) :
    (hystStep M δ s).coupled = false := by
  unfold hystStep
  rw [hFalse]
  cases hBlock with
  | inl hLag =>
    have hBle : Nat.ble M.freeRideLag M.horizon = false := Naturals.ble_false_of_lt hLag
    rw [hBle]
    cases Nat.ble M.rebuildGap δ <;> cases Nat.ble M.severThresh M.cSever <;> rfl
  | inr hRest =>
    cases hRest with
    | inl hCost =>
      have hBle : Nat.ble M.severThresh M.cSever = false := Naturals.ble_false_of_lt hCost
      rw [hBle]
      cases Nat.ble M.rebuildGap δ <;> cases Nat.ble M.freeRideLag M.horizon <;> rfl
    | inr hPert =>
      have hBle : Nat.ble M.rebuildGap δ = false := Naturals.ble_false_of_lt hPert
      rw [hBle]
      cases Nat.ble M.freeRideLag M.horizon <;> cases Nat.ble M.severThresh M.cSever <;> rfl

/-- **Deliverable 3 — Hysteresis & Irreversible Contraction Wall (`hysteresis_irreversible_contraction_wall`, `0` axioms):**
Once in the contracted state (`s₀.coupled = false`) under either (a) small local perturbations
`∀ t, pSeq t ≤ M.pertBound` (with `M.pertBound < M.rebuildGap`), or (b) free-riding lag
exceeding horizon `M.horizon < M.freeRideLag`, or (c) sever cost below threshold
`M.cSever < M.severThresh`:
1. No trajectory `hystOrbit M pSeq s₀ t` ever restores `coupled = true` (`∀ t, ... = false`);
2. No trajectory ever re-enters `WideEquilibrium M`;
3. In the contracted formation `coreOnlyFormation M.floor initRes 1`, `.ext` remains excluded
   from `EndoRelevantAt H'` at every horizon `H'`. -/
theorem hysteresis_irreversible_contraction_wall (M : HysteresisModel) (s₀ : HystState)
    (pSeq : Nat → Nat) (hInit : s₀.coupled = false)
    (hRegime : M.horizon < M.freeRideLag ∨ M.cSever < M.severThresh ∨ ∀ t, pSeq t ≤ M.pertBound)
    (initRes : Nat) :
    (∀ t : Nat, (hystOrbit M pSeq s₀ t).coupled = false) ∧
    (∀ t : Nat, ¬ WideEquilibrium M (hystOrbit M pSeq s₀ t)) ∧
    (∀ H' : Nat, ¬ (coreOnlyFormation M.floor initRes 1).EndoRelevantAt H' .ext) := by
  have hFalseAll : ∀ t : Nat, (hystOrbit M pSeq s₀ t).coupled = false := by
    intro t
    induction t with
    | zero => exact hInit
    | succ k ih =>
      apply hyst_contracted_step_stays_false M ih
      cases hRegime with
      | inl hLag => exact Or.inl hLag
      | inr hRest =>
        cases hRest with
        | inl hCost => exact Or.inr (Or.inl hCost)
        | inr hSmall => exact Or.inr (Or.inr (Nat.lt_of_le_of_lt (hSmall k) M.gap_pos))
  have hNotEq : ∀ t : Nat, ¬ WideEquilibrium M (hystOrbit M pSeq s₀ t) :=
    fun t ⟨hTrue, _⟩ => Bool.noConfusion ((hFalseAll t).symm.trans hTrue)
  have hZeroExt : ZeroReturnAtAllHorizons (coreOnlyFormation M.floor initRes 1) .ext := by
    intro c t
    induction t with
    | zero => rfl
    | succ k ih =>
      change (coreOnlyFormation M.floor initRes 1).orbit (admitOne evoEq c .ext) k =
        (coreOnlyFormation M.floor initRes 1).orbit c k at ih
      show (coreOnlyFormation M.floor initRes 1).step (admitOne evoEq c .ext)
          ((coreOnlyFormation M.floor initRes 1).orbit (admitOne evoEq c .ext) k) =
        (coreOnlyFormation M.floor initRes 1).step c
          ((coreOnlyFormation M.floor initRes 1).orbit c k)
      rw [ih]
      unfold coreOnlyFormation flooredReserveStep coreOnlyRenew admitOne evoEq
      rfl
  have hNeverExt : ∀ H' : Nat, ¬ (coreOnlyFormation M.floor initRes 1).EndoRelevantAt H' .ext :=
    (one_way_bearer_never_in_endogenous_scope (coreOnlyFormation M.floor initRes 1) hZeroExt).1
  exact ⟨hFalseAll, hNotEq, hNeverExt⟩

/-- Concrete post-shock hysteresis model (`horizon = 1 < freeRideLag = 2`, `cSever = 2 = severThresh`,
`cSustain = 3 ≤ bRecipSteady = 5`, `pertBound = 1 < rebuildGap = 3`). -/
def hystWitnessModel : HysteresisModel where
  floor := 2
  horizon := 1
  freeRideLag := 2
  cSustain := 3
  cSever := 2
  severThresh := 2
  bRecipSteady := 5
  rebuildGap := 3
  pertBound := 1
  gap_pos := Nat.lt_trans (Nat.lt_succ_self 1) (Nat.lt_succ_self 2)
  steady_viable := Nat.le_trans (Nat.le_succ 3) (Nat.le_succ 4)

/-- **Concrete Hysteresis Lock-In Witness (`hysteresis_lock_in_witness`, `0` axioms):**
At the exact same post-shock parameters `hystWitnessModel`:
1. Starting in wide equilibrium `⟨true, 4⟩` preserves `WideEquilibrium` forever;
2. Once contracted to `⟨false, 4⟩`, every bounded perturbation sequence `pSeq t ≤ 1` stays
   locked out of `WideEquilibrium` forever and leaves `.ext` outside `EndoRelevantAt H'`. -/
theorem hysteresis_lock_in_witness (pSeq : Nat → Nat) (hSmall : ∀ t, pSeq t ≤ 1) :
    (∀ t : Nat, WideEquilibrium hystWitnessModel (hystOrbit hystWitnessModel pSeq ⟨true, 4⟩ t)) ∧
    (∀ t : Nat, ¬ WideEquilibrium hystWitnessModel (hystOrbit hystWitnessModel pSeq ⟨false, 4⟩ t)) ∧
    (∀ H' : Nat, ¬ (coreOnlyFormation 2 4 1).EndoRelevantAt H' .ext) := by
  have hWideAll : ∀ t : Nat,
      WideEquilibrium hystWitnessModel (hystOrbit hystWitnessModel pSeq ⟨true, 4⟩ t) := by
    intro t
    induction t with
    | zero => exact ⟨rfl, Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)⟩
    | succ k ih => exact hyst_wide_equilibrium_closed hystWitnessModel (Nat.le_refl 2) (pSeq k) _ ih
  have hWall := hysteresis_irreversible_contraction_wall hystWitnessModel ⟨false, 4⟩ pSeq rfl
    (Or.inr (Or.inr hSmall)) 4
  exact ⟨hWideAll, hWall.2.1, hWall.2.2⟩

/-! ## Section 4: Boundary Separations (`验 ⊭` and Parametric `独 ⊭`) -/

def evoTracePrefix : Nat → (Nat → Bool) → List Bool
  | 0, _ => []
  | T + 1, tr => tr T :: evoTracePrefix T tr

def eternalWideCoupledTrace (_ : Nat) : Bool := true

def delayedDecoupleTrace (T t : Nat) : Bool := Nat.blt t T

def EternallyWideCoupled (tr : Nat → Bool) : Prop :=
  ∀ t : Nat, tr t = true

theorem evoTracePrefix_agree_before (T : Nat) :
    ∀ k : Nat, k ≤ T →
      evoTracePrefix k eternalWideCoupledTrace = evoTracePrefix k (delayedDecoupleTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hkLt : k < T := hLe
    have hHead : eternalWideCoupledTrace k = delayedDecoupleTrace T k := by
      unfold eternalWideCoupledTrace delayedDecoupleTrace
      exact ((CoreHelpers.natBlt_true_iff (a := k) (b := T)).mpr hkLt).symm
    have hTail := evoTracePrefix_agree_before T k (Nat.le_trans (Nat.le_succ k) hLe)
    show eternalWideCoupledTrace k :: evoTracePrefix k eternalWideCoupledTrace =
      delayedDecoupleTrace T k :: evoTracePrefix k (delayedDecoupleTrace T)
    rw [hHead, hTail]

def PrefixCertImpossible (T : Nat) : Prop :=
  (∀ refutes : List Bool → Bool,
    (∀ tr, EternallyWideCoupled tr → refutes (evoTracePrefix T tr) = false) →
    refutes (evoTracePrefix T (delayedDecoupleTrace T)) = false) ∧
  (∀ cert : (Nat → Bool) → Prop,
    Closed (fun a b => evoTracePrefix T a = evoTracePrefix T b) cert →
    ¬ ((∀ tr, EternallyWideCoupled tr → cert tr) ∧ (∀ tr, cert tr → EternallyWideCoupled tr)))

/-- **Standalone `验 ⊭` Finite-Prefix Separation (`coupling_evolution_prefix_separation`, `0` axioms):**
Via `Becoming.FinitePrefixFirewall.{sound_prefix_monitor_passes_bad, agree_refutes_exact_classifier}`,
no finite prefix up to any horizon `T` certifies `EternallyWideCoupled`. -/
theorem coupling_evolution_prefix_separation (T : Nat) :
    PrefixCertImpossible T := by
  have hAgree : evoTracePrefix T eternalWideCoupledTrace =
      evoTracePrefix T (delayedDecoupleTrace T) :=
    evoTracePrefix_agree_before T T (Nat.le_refl T)
  have hYes : EternallyWideCoupled eternalWideCoupledTrace := fun _ => rfl
  have hNo : ¬ EternallyWideCoupled (delayedDecoupleTrace T) := by
    intro hAll
    have hAtT : Nat.blt T T = true := hAll T
    exact Nat.lt_irrefl T ((CoreHelpers.natBlt_true_iff (a := T) (b := T)).mp hAtT)
  refine ⟨?_, ?_⟩
  · intro refutes hSound
    exact FinitePrefixFirewall.sound_prefix_monitor_passes_bad evoTracePrefix T hAgree hYes
      refutes hSound
  · intro cert hClosed
    exact (FinitePrefixFirewall.agree_refutes_exact_classifier
      (Agree := fun a b => evoTracePrefix T a = evoTracePrefix T b)
      hAgree hYes hNo cert hClosed).2.2

def evoDropPosW : EvoNode → Nat
  | .center => 2
  | .localFeeder => 2
  | .ext => 2
  | .oneWay => 0

def evoDropNegW : EvoNode → Nat
  | .center => 0
  | .localFeeder => 0
  | .ext => 0
  | .oneWay => 1

def evoCareW : EvoNode → Nat
  | .center => 2
  | .localFeeder => 2
  | .ext => 2
  | .oneWay => 1

/-- Survivor policy rejecting the one-way bearer `.oneWay` while respecting `evoWideScope`. -/
def evoDropOneWay : ChoicePolicy (EvoNode → Bool) :=
  netScorePolicy (Weighting.weighed evoItems evoDropPosW) (Weighting.weighed evoItems evoDropNegW)

/-- Survivor policy caring for `.oneWay` while respecting `evoWideScope`. -/
def evoCareOneWay : ChoicePolicy (EvoNode → Bool) :=
  scorePolicy (Weighting.weighed evoItems evoCareW)

theorem evoDropOneWay_increasingInOwn :
    Weighting.IncreasingInOwn evoItems evoWideScope (RevealedPref evoDropOneWay) := by
  intro a b hWid ⟨x, _, hxOwn, hax, hbx⟩
  apply (netScorePolicy_revealedPref_iff _ _ b a).mpr
  apply (Weighting.ranksNet_iff_beyond evoItems evoDropPosW evoDropNegW a b).mpr
  rw [Weighting.weighed_beyond_of_includes evoDropPosW hWid.1,
    Weighting.weighed_beyond_of_includes evoDropNegW hWid.1, Nat.zero_add, Nat.add_zero]
  cases x with
  | oneWay => exact Bool.noConfusion hxOwn
  | center =>
    show cond (a .center && !b .center) 0 0 +
        (cond (a .localFeeder && !b .localFeeder) 0 0 +
          (cond (a .ext && !b .ext) 0 0 +
            (cond (a .oneWay && !b .oneWay) 1 0 + 0))) <
      cond (a .center && !b .center) 2 0 +
        (cond (a .localFeeder && !b .localFeeder) 2 0 +
          (cond (a .ext && !b .ext) 2 0 +
            (cond (a .oneWay && !b .oneWay) 0 0 + 0)))
    rw [hax, hbx]
    cases a .localFeeder <;> cases b .localFeeder <;>
      cases a .ext <;> cases b .ext <;>
      cases a .oneWay <;> cases b .oneWay <;> (try dsimp only) <;>
      (first | exact Nat.zero_lt_succ _ | exact Nat.succ_lt_succ (Nat.zero_lt_succ _))
  | localFeeder =>
    show cond (a .center && !b .center) 0 0 +
        (cond (a .localFeeder && !b .localFeeder) 0 0 +
          (cond (a .ext && !b .ext) 0 0 +
            (cond (a .oneWay && !b .oneWay) 1 0 + 0))) <
      cond (a .center && !b .center) 2 0 +
        (cond (a .localFeeder && !b .localFeeder) 2 0 +
          (cond (a .ext && !b .ext) 2 0 +
            (cond (a .oneWay && !b .oneWay) 0 0 + 0)))
    rw [hax, hbx]
    cases a .center <;> cases b .center <;>
      cases a .ext <;> cases b .ext <;>
      cases a .oneWay <;> cases b .oneWay <;> (try dsimp only) <;>
      (first | exact Nat.zero_lt_succ _ | exact Nat.succ_lt_succ (Nat.zero_lt_succ _))
  | ext =>
    show cond (a .center && !b .center) 0 0 +
        (cond (a .localFeeder && !b .localFeeder) 0 0 +
          (cond (a .ext && !b .ext) 0 0 +
            (cond (a .oneWay && !b .oneWay) 1 0 + 0))) <
      cond (a .center && !b .center) 2 0 +
        (cond (a .localFeeder && !b .localFeeder) 2 0 +
          (cond (a .ext && !b .ext) 2 0 +
            (cond (a .oneWay && !b .oneWay) 0 0 + 0)))
    rw [hax, hbx]
    cases a .center <;> cases b .center <;>
      cases a .localFeeder <;> cases b .localFeeder <;>
      cases a .oneWay <;> cases b .oneWay <;> (try dsimp only) <;>
      (first | exact Nat.zero_lt_succ _ | exact Nat.succ_lt_succ (Nat.zero_lt_succ _))

theorem evoCareOneWay_increasingInOwn :
    Weighting.IncreasingInOwn evoItems evoWideScope (RevealedPref evoCareOneWay) := by
  intro a b hWid _
  apply (scorePolicy_revealedPref_iff _ b a).mpr
  exact Weighting.weighed_lt_of_widens (w := evoCareW)
    (fun x _ => match x with
      | .center => Nat.zero_lt_succ 1
      | .localFeeder => Nat.zero_lt_succ 1
      | .ext => Nat.zero_lt_succ 1
      | .oneWay => Nat.zero_lt_succ 0)
    hWid

theorem evo_oneWay_identical_survivors :
    (∀ t : Nat, (wideLockedFormation 2 4 3).orbit evoAll t =
      (wideLockedFormation 2 4 3).orbit evoWideScope t) ∧
    ((wideLockedFormation 2 4 3).CourseViable evoWideScope ∧
      (wideLockedFormation 2 4 3).CourseViable evoAll) ∧
    (RevealedPref evoDropOneWay evoAll evoWideScope ∧
      ¬ RevealedPref evoDropOneWay evoWideScope evoAll ∧
      RevealedPref evoCareOneWay evoWideScope evoAll) := by
  have hZero : ZeroReturnAtAllHorizons (wideLockedFormation 2 4 3) .oneWay := by
    intro c t
    induction t with
    | zero => rfl
    | succ k ih =>
      change (wideLockedFormation 2 4 3).orbit (admitOne evoEq c .oneWay) k =
        (wideLockedFormation 2 4 3).orbit c k at ih
      show (wideLockedFormation 2 4 3).step (admitOne evoEq c .oneWay)
          ((wideLockedFormation 2 4 3).orbit (admitOne evoEq c .oneWay) k) =
        (wideLockedFormation 2 4 3).step c ((wideLockedFormation 2 4 3).orbit c k)
      rw [ih]
      unfold wideLockedFormation flooredReserveStep wideLockedRenew admitOne evoEq
      rfl
  have hAdmitEq : ∀ x : EvoNode, admitOne evoEq evoWideScope .oneWay x = evoAll x := by
    intro x
    cases x <;> rfl
  have hOrbEq : ∀ t : Nat, (wideLockedFormation 2 4 3).orbit evoAll t =
      (wideLockedFormation 2 4 3).orbit evoWideScope t := by
    intro t
    have hSame : (wideLockedFormation 2 4 3).orbit evoAll t =
        (wideLockedFormation 2 4 3).orbit (admitOne evoEq evoWideScope .oneWay) t := by
      induction t with
      | zero => rfl
      | succ k ih =>
        show flooredReserveStep 2 (wideLockedRenew 3) (fun _ => 0) evoAll
            ((wideLockedFormation 2 4 3).orbit evoAll k) =
          flooredReserveStep 2 (wideLockedRenew 3) (fun _ => 0)
            (admitOne evoEq evoWideScope .oneWay)
            ((wideLockedFormation 2 4 3).orbit (admitOne evoEq evoWideScope .oneWay) k)
        rw [ih]
        unfold flooredReserveStep wideLockedRenew
        rw [hAdmitEq .center, hAdmitEq .localFeeder, hAdmitEq .ext]
    exact hSame.trans (hZero evoWideScope t)
  have hViabWide : (wideLockedFormation 2 4 3).CourseViable evoWideScope :=
    (floored_sustainable_viable 2 (wideLockedRenew 3) (fun _ => 0) (wideLockedFormation 2 4 3)
      (fun _ _ => rfl) rfl
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)))
      (show 0 ≤ wideLockedRenew 3 evoWideScope from Nat.zero_le _)).2
  have hViabAll : (wideLockedFormation 2 4 3).CourseViable evoAll :=
    ((wideLockedFormation 2 4 3).courseViable_iff_all_orbit evoAll).mpr fun t =>
      (hOrbEq t).symm ▸
        ((wideLockedFormation 2 4 3).courseViable_iff_all_orbit evoWideScope).mp hViabWide t
  have hDrop : RevealedPref evoDropOneWay evoAll evoWideScope :=
    (netScorePolicy_revealedPref_iff _ _ evoAll evoWideScope).mpr (Nat.lt_succ_self 6)
  have hCare : RevealedPref evoCareOneWay evoWideScope evoAll :=
    (scorePolicy_revealedPref_iff _ evoWideScope evoAll).mpr (Nat.lt_succ_self 6)
  exact ⟨hOrbEq, ⟨hViabWide, hViabAll⟩, ⟨hDrop, revealedPref_asymm evoDropOneWay hDrop, hCare⟩⟩

def PolicyCareUnentailed {D : Type} (dynLaw : D → Prop) : Prop :=
  ¬ (∀ d' (P : ChoicePolicy (EvoNode → Bool)),
      dynLaw d' → MenuValid P → ContractConsistent P →
      EvaluativeIndependence.StrictOrder (RevealedPref P) →
      Weighting.IncreasingInOwn evoItems evoWideScope (RevealedPref P) →
      RevealedPref P evoWideScope evoAll)

/-- **Non-Degenerate Parametric `独 ⊭` (`coupling_evolution_parametric_independence`, `0` axioms):**
For any satisfiable dynamical coupling-evolution law `dynLaw : D → Prop` (`hDyn : dynLaw d`) and
any rival-refuted normative target `Target : V → Prop` (`hRival : ¬ Target v₀`):
1. `dynLaw` is `EvaluativeIndependence.Independent` of `V` and never entails `Target`;
2. `dynLaw` never entails that a `MenuValid`, `ContractConsistent`, `StrictOrder`,
   `Weighting.IncreasingInOwn`-consistent survivor counts `.oneWay` (`PolicyCareUnentailed dynLaw`). -/
theorem coupling_evolution_parametric_independence {D V : Type} (dynLaw : D → Prop)
    {d : D} (hDyn : dynLaw d) (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    EvaluativeIndependence.Independent (fun d' (_ : V) => dynLaw d') ∧
    ¬ (∀ d' v', dynLaw d' → Target v') ∧
    PolicyCareUnentailed dynLaw := by
  have hIndV : EvaluativeIndependence.Independent (fun d' (_ : V) => dynLaw d') :=
    EvaluativeIndependence.independent_of_dynamics dynLaw
  have hIndP : EvaluativeIndependence.Independent
      (fun d' (_ : ChoicePolicy (EvoNode → Bool)) => dynLaw d') :=
    EvaluativeIndependence.independent_of_dynamics dynLaw
  have hTwin := evo_oneWay_identical_survivors
  have hFailP : ¬ (MenuValid evoDropOneWay → ContractConsistent evoDropOneWay →
      EvaluativeIndependence.StrictOrder (RevealedPref evoDropOneWay) →
      Weighting.IncreasingInOwn evoItems evoWideScope (RevealedPref evoDropOneWay) →
      RevealedPref evoDropOneWay evoWideScope evoAll) :=
    fun imp => hTwin.2.2.2.1 (imp (netScorePolicy_menuValid _ _)
      (netScorePolicy_contractConsistent _ _) (netScorePolicy_strictOrder _ _)
      evoDropOneWay_increasingInOwn)
  exact ⟨hIndV, hIndV.cannot_entail (v := v₀) hDyn hRival,
    hIndP.cannot_entail (v := evoDropOneWay) hDyn hFailP⟩

/-- No dynamical coupling-evolution law entails `EvaluativeIndependence.rungUnrestricted`. -/
theorem coupling_evolution_unrestricted_unentailed {D : Type} (dynLaw : D → Prop)
    {d : D} (hDyn : dynLaw d) :
    ¬ (∀ d' (sig : Unit → Nat → EvoNode → Prop),
        dynLaw d' → EvaluativeIndependence.ScopeLe EvaluativeIndependence.rungUnrestricted sig) := by
  have hIndSig : EvaluativeIndependence.Independent
      (fun d' (_ : Unit → Nat → EvoNode → Prop) => dynLaw d') :=
    EvaluativeIndependence.independent_of_dynamics dynLaw
  let boundedSig : Unit → Nat → EvoNode → Prop := fun _ _ g => evoWideScope g = true
  have hFail : ¬ EvaluativeIndependence.ScopeLe EvaluativeIndependence.rungUnrestricted boundedSig :=
    fun hLe => Bool.noConfusion (hLe () 0 .oneWay trivial)
  exact hIndSig.cannot_entail (v := boundedSig) hDyn hFail

/-- **Deliverable 4 — Coupling-Evolution Boundary Separations (`coupling_evolution_boundary_separations`, `0` axioms):**
Combines standalone `验 ⊭` (`coupling_evolution_prefix_separation`) and non-degenerate parametric
`独 ⊭` (`coupling_evolution_parametric_independence` + `coupling_evolution_unrestricted_unentailed`). -/
theorem coupling_evolution_boundary_separations (T : Nat) {D V : Type} (dynLaw : D → Prop)
    {d : D} (hDyn : dynLaw d) (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    PrefixCertImpossible T ∧
    (EvaluativeIndependence.Independent (fun d' (_ : V) => dynLaw d') ∧
      ¬ (∀ d' v', dynLaw d' → Target v') ∧
      PolicyCareUnentailed dynLaw) ∧
    ¬ (∀ d' (sig : Unit → Nat → EvoNode → Prop),
        dynLaw d' → EvaluativeIndependence.ScopeLe EvaluativeIndependence.rungUnrestricted sig) := by
  have hPrefix := coupling_evolution_prefix_separation T
  have hParam := coupling_evolution_parametric_independence dynLaw hDyn Target hRival
  have hUnr := coupling_evolution_unrestricted_unentailed dynLaw hDyn
  exact ⟨hPrefix, hParam, hUnr⟩

end Item12ScopePhaseBoundary.EndogenousCouplingEvolution
