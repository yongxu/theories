import Item12ScopePhaseBoundary.ContinuousCouplingNetwork
import Item12ScopePhaseBoundary.StochasticMultiAgentPercolation
import Becoming.Kernel.Modal
import Becoming.EvaluativeIndependence
import Becoming.FinitePrefixFirewall
import Becoming.Weightings
import FrontierB.RevealedPreferenceCore
import ScopeOrderFormation.EndogenousOrder
import ScopeOrderFormation.WideningAndFirewall
import Mathlib.Tactic

/-!
# Continuous-Stochastic One-Way Exclusion, `独 ⊭`, & `验 ⊭` (`Item12ScopePhaseBoundary.ContinuousOneWayFirewall`)

Row `IT12` (`IT12C` subtractive extension, `L2` Mathlib Std-3 module: `{propext, Classical.choice, Quot.sound}`).
Joins `ContinuousCouplingNetwork`, `StochasticMultiAgentPercolation`, `Becoming.Kernel.Modal`,
`Becoming.EvaluativeIndependence`, and `Becoming.FinitePrefixFirewall` (importing `Modal.Closed`,
`ParamIndep`, `EvaluativeIndependence.Independent`, and `FinitePrefixFirewall` directly with zero
redefinitions).

## Main Results

1. **Zero-Causal-Return Subset Exclusion (`continuous_oneWay_outside_endogenous_scope`):**
   Even on a continuous-time stochastic multi-agent dynamic network `ContinuousStochasticNetwork n`,
   any finite subset `U_oneWay : Finset (Fin n)` with zero causal return path (`ZeroCausalReturnSubset`)
   is unreachable from `net.center` (`¬ ReachesAlong net.causalRel u net.center`), satisfies
   `ZeroReturnAtAllHorizons net.formation u`, stays strictly outside `EndoRelevantAt net.horizon u`
   and `net.coreScope`, and induces strict scope widening `EvaluativeIndependence.ScopeLt` whenever
   `U_oneWay` is nonempty.
2. **Non-Degenerate `独 ⊭` Parametric Independence (`continuous_oneWay_evaluative_independence`,
   `continuous_oneWay_unrestricted_unentailed`):**
   Constructs an inhabited `Fin 4` continuous-time stochastic multi-agent network witness
   (`fin4OneWayNet`, `U_oneWay = {3}`) satisfying both the continuous `ContinuousFourWallEnvelope`
   and the super-threshold SPRT percolation law (`T = 64`), together with two dynamically identical
   surviving policies (`fin4DropOneWay` vs `fin4CareOneWay`) that induce identical continuous
   weighted deficits and identical reserve orbits while holding opposite stances toward `U_oneWay`.
   Calls `Becoming.EvaluativeIndependence.Independent` / `Kernel.Modal.ParamIndep.cannot_entail` to
   prove that continuous-stochastic dynamics never entails any rival-refuted normative target, never
   entails caring for `U_oneWay`, and never entails `EvaluativeIndependence.rungUnrestricted`.
3. **Finite-Prefix Non-Certification (`continuous_oneWay_prefix_noncertification`, `验 ⊭`):**
   Calls `Becoming.FinitePrefixFirewall.{sound_prefix_monitor_passes_bad, agree_refutes_exact_classifier}`
   to prove that for any finite sample horizon `T : ℕ`, no finite-prefix monitor or prefix-`Closed`
   classifier over continuous-stochastic trajectories certifies eternal viability or rules out a
   post-horizon decoupling shift at `T`.

## Limitations & Failure Walls

- **Rule 2 Empirical Boundary (Not Proved):** `ZeroCausalReturnSubset` and
  `ContinuousStochasticDynamicsHolds` are structural hypotheses inside the formal network model;
  empirical verification of causal isolation in real systems lies outside the proof.
- **`独 ⊭` (Normative Non-Entailment):** Even complete super-threshold continuous-stochastic
  coupling dynamics leaves evaluative care toward `U_oneWay` strictly unentailed.
- **`验 ⊭` (Finite-Prefix Impossibility):** Bounded-horizon continuous-stochastic logs never
  certify eternal safety or unending coupling (`FinitePrefixFirewall`).
-/

namespace Item12ScopePhaseBoundary.ContinuousOneWayFirewall

open scoped BigOperators
open Classical
open Item12ScopePhaseBoundary.ContinuousCouplingNetwork
open Item12ScopePhaseBoundary.StochasticOrderThreshold
open Item12ScopePhaseBoundary.StochasticMultiAgentPercolation
open FrontierB.RevealedPreferenceCore
open ScopeOrderFormation.EndogenousOrder
open ScopeOrderFormation.WideningAndFirewall

/-! ## Section 1: Continuous-Time Stochastic Multi-Agent Network & `U_oneWay` Exclusion -/

/-- Joint continuous-time + stochastic multi-agent dynamic network on `Fin n`. -/
structure ContinuousStochasticNetwork (n : ℕ) where
  couplingNet : FiniteCouplingNetwork n
  envelope : BipolarOpenTowerContinuous.FourWall.ContinuousFourWallEnvelope
  formation : ReserveFormation (Fin n)
  causalRel : Fin n → Fin n → Prop
  center : Fin n
  horizon : ℕ
  coreScope : Fin n → Bool
  p₀ : ℝ
  p₁ : ℝ
  δ : ℝ
  stochHeadroom : ℕ

/-- Finite subset `U_oneWay : Finset (Fin n)` has zero causal return path in `net`:
1. `net.center ∉ U_oneWay`;
2. `U_oneWay` has zero outgoing causal edges to `U_oneWayᶜ` (`∀ u ∈ U_oneWay, ∀ v, net.causalRel u v → v ∈ U_oneWay`);
3. Continuous node weights on `U_oneWay` vanish (`couplingNet.nodeWeight u = 0`), outgoing continuous
   edges to `U_oneWayᶜ` vanish (`couplingNet.edgeWeight u v = 0`), and `net.formation` exhibits
   `ZeroReturnAtAllHorizons net.formation u` for every `u ∈ U_oneWay`. -/
def ZeroCausalReturnSubset {n : ℕ} (net : ContinuousStochasticNetwork n)
    (U_oneWay : Finset (Fin n)) : Prop :=
  net.center ∉ U_oneWay ∧
  (∀ u ∈ U_oneWay, ∀ v, net.causalRel u v → v ∈ U_oneWay) ∧
  (∀ u ∈ U_oneWay,
    net.couplingNet.nodeWeight u = 0 ∧
    (∀ v, v ∉ U_oneWay → net.couplingNet.edgeWeight u v = 0) ∧
    ZeroReturnAtAllHorizons net.formation u)

/-- Joint dynamical condition asserting continuous four-wall viability, discrete reciprocal coupling
closure within `net.horizon`, exact `ReachesAlong` scope alignment, and super-threshold multi-agent
percolation parameters. -/
def ContinuousStochasticDynamicsHolds {n : ℕ} (net : ContinuousStochasticNetwork n) : Prop :=
  net.envelope.withinEnvelope ∧
  net.formation.ReciprocallyCoupledWithin net.causalRel net.center net.horizon ∧
  (∀ i, net.coreScope i = true ↔
    Becoming.EvaluativeIndependence.ReachesAlong net.causalRel i net.center) ∧
  0 < net.p₀ ∧ net.p₀ < net.p₁ ∧ net.p₁ < 1 ∧
  0 < net.δ ∧ net.δ ≤ 1 / 2 ∧
  (3 : ℝ) * Real.log (2 * (n : ℝ) / net.δ) ≤
    (net.stochHeadroom : ℝ) * bhattSep net.p₀ net.p₁

/-- Every node in a `ZeroCausalReturnSubset` cannot reach `net.center` along `net.causalRel`. -/
theorem zeroCausalReturn_no_reachesAlong {n : ℕ} (net : ContinuousStochasticNetwork n)
    (U_oneWay : Finset (Fin n)) (hZero : ZeroCausalReturnSubset net U_oneWay)
    {u : Fin n} (hu : u ∈ U_oneWay) :
    ¬ Becoming.EvaluativeIndependence.ReachesAlong net.causalRel u net.center := by
  have hClosed : ∀ a b,
      Becoming.EvaluativeIndependence.ReachesAlong net.causalRel a b →
      a ∈ U_oneWay → b ∈ U_oneWay := by
    intro a b hr
    induction hr with
    | refl => exact fun ha => ha
    | step _ hst ih => exact fun ha => hZero.2.1 _ (ih ha) _ hst
  intro hReach
  exact hZero.1 (hClosed u net.center hReach hu)

/-- **One-Way Exclusion Theorem (`continuous_oneWay_outside_endogenous_scope`):**
On any `ContinuousStochasticNetwork n` satisfying `ContinuousStochasticDynamicsHolds net`, any finite
subset `U_oneWay` with `ZeroCausalReturnSubset net U_oneWay` stays strictly outside endogenous scope:
for every `u ∈ U_oneWay`, `¬ ReachesAlong net.causalRel u net.center`, `net.coreScope u = false`,
`ZeroReturnAtAllHorizons net.formation u`, `¬ net.formation.EndoRelevantAt net.horizon u`, and
whenever `U_oneWay.Nonempty`, admitting `U_oneWay` strictly widens scope (`ScopeLt`). -/
theorem continuous_oneWay_outside_endogenous_scope {n : ℕ}
    (net : ContinuousStochasticNetwork n) (hDyn : ContinuousStochasticDynamicsHolds net)
    (U_oneWay : Finset (Fin n)) (hZero : ZeroCausalReturnSubset net U_oneWay) :
    (∀ u ∈ U_oneWay,
      ¬ Becoming.EvaluativeIndependence.ReachesAlong net.causalRel u net.center ∧
      net.coreScope u = false ∧
      ZeroReturnAtAllHorizons net.formation u ∧
      ¬ net.formation.EndoRelevantAt net.horizon u) ∧
    (U_oneWay.Nonempty →
      Becoming.EvaluativeIndependence.ScopeLt
        (fun (_ : Unit) (_ : ℕ) (i : Fin n) => net.coreScope i = true)
        (fun (_ : Unit) (_ : ℕ) (i : Fin n) =>
          net.coreScope i = true ∨ i ∈ U_oneWay)) := by
  have hScope : ∀ u ∈ U_oneWay,
      ¬ Becoming.EvaluativeIndependence.ReachesAlong net.causalRel u net.center ∧
      net.coreScope u = false ∧
      ZeroReturnAtAllHorizons net.formation u ∧
      ¬ net.formation.EndoRelevantAt net.horizon u := by
    intro u hu
    have hNoReach := zeroCausalReturn_no_reachesAlong net U_oneWay hZero hu
    have hCoreFalse : net.coreScope u = false := by
      cases hcs : net.coreScope u with
      | false => rfl
      | true => exact False.elim (hNoReach ((hDyn.2.2.1 u).mp hcs))
    have hZ := (hZero.2.2 u hu).2.2
    have hNotEndo : ¬ net.formation.EndoRelevantAt net.horizon u :=
      (one_way_bearer_never_in_endogenous_scope net.formation hZ).1 net.horizon
    exact ⟨hNoReach, hCoreFalse, hZ, hNotEndo⟩
  refine ⟨hScope, fun ⟨u₀, hu₀⟩ => ⟨fun _ _ i hi => Or.inl hi, ⟨(), 0, u₀, Or.inr hu₀, ?_⟩⟩⟩
  intro hTrue
  have hFalse := (hScope u₀ hu₀).2.1
  rw [hFalse] at hTrue
  exact Bool.noConfusion hTrue

/-! ## Section 2: Concrete `Fin 4` Continuous-Stochastic Witness & `独 ⊭` -/

def fin4Items : List (Fin 4) := [0, 1, 2, 3]

def fin4Eq : Fin 4 → Fin 4 → Bool
  | 0, 0 => true
  | 1, 1 => true
  | 2, 2 => true
  | 3, 3 => true
  | _, _ => false

theorem fin4Eq_true_iff : ∀ x y : Fin 4, fin4Eq x y = true ↔ x = y := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

def fin4CoreScope : Fin 4 → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => false

def fin4AllScope : Fin 4 → Bool
  | _ => true

def fin4CausalRel (x y : Fin 4) : Prop :=
  (x = 1 ∨ x = 2) ∧ y = 0

theorem fin4CoreScope_iff (x : Fin 4) :
    fin4CoreScope x = true ↔
      Becoming.EvaluativeIndependence.ReachesAlong fin4CausalRel x 0 := by
  fin_cases x
  · exact ⟨fun _ => Becoming.EvaluativeIndependence.ReachesAlong.refl 0, fun _ => rfl⟩
  · exact ⟨fun _ => Becoming.EvaluativeIndependence.ReachesAlong.step
        (Becoming.EvaluativeIndependence.ReachesAlong.refl 1) ⟨Or.inl rfl, rfl⟩,
      fun _ => rfl⟩
  · exact ⟨fun _ => Becoming.EvaluativeIndependence.ReachesAlong.step
        (Becoming.EvaluativeIndependence.ReachesAlong.refl 2) ⟨Or.inr rfl, rfl⟩,
      fun _ => rfl⟩
  · refine ⟨fun h => Bool.noConfusion h, fun hr => ?_⟩
    have hStay : ∀ a b,
        Becoming.EvaluativeIndependence.ReachesAlong fin4CausalRel a b →
        a = 3 → b = 3 := by
      intro a b h
      induction h with
      | refl => exact fun ha => ha
      | step _ hst ih =>
        intro ha
        have hw := ih ha
        rcases hst.1 with h1 | h2
        · exact False.elim (by cases (hw.symm.trans h1))
        · exact False.elim (by cases (hw.symm.trans h2))
    exact False.elim (by cases (hStay 3 0 hr rfl))

def fin4Renew (c : Fin 4 → Bool) : Nat :=
  cond (c 0) 1 0 + cond (c 1) 1 0 + cond (c 2) 1 0 +
    cond (c 0 && c 1 && c 2) 2 0

def fin4Formation : ReserveFormation (Fin 4) where
  items := fin4Items
  eqX := fin4Eq
  eqX_true := fin4Eq_true_iff
  floor := 2
  initRes := 4
  step := flooredReserveStep 2 fin4Renew (fun _ => 0)

theorem fin4Formation_recip :
    fin4Formation.ReciprocallyCoupledWithin fin4CausalRel 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ hAgree
    have h0 := hAgree 0 (.head _)
    have h1 := hAgree 1 (.tail _ (.head _))
    have h2 := hAgree 2 (.tail _ (.tail _ (.head _)))
    change flooredReserveStep 2 fin4Renew (fun _ => 0) c₁ 4 =
      flooredReserveStep 2 fin4Renew (fun _ => 0) c₂ 4
    unfold flooredReserveStep fin4Renew
    rw [h0, h1, h2]
  · intro c x _ hcx
    change flooredReserveStep 2 fin4Renew (fun _ => 0) c 4 ≤
      flooredReserveStep 2 fin4Renew (fun _ => 0) (admitOne fin4Eq c x) 4
    fin_cases x <;> cases h0 : c 0 <;> cases h1 : c 1 <;> cases h2 : c 2 <;>
      simp_all [flooredReserveStep, fin4Renew, admitOne, fin4Eq]
  · intro c x _ hReach hcx
    have hCore : fin4CoreScope x = true := (fin4CoreScope_iff x).mpr hReach
    change flooredReserveStep 2 fin4Renew (fun _ => 0) c 4 <
      flooredReserveStep 2 fin4Renew (fun _ => 0) (admitOne fin4Eq c x) 4
    fin_cases x
    · cases h1 : c 1 <;> cases h2 : c 2 <;>
        simp_all [flooredReserveStep, fin4Renew, admitOne, fin4Eq]
    · cases h0 : c 0 <;> cases h2 : c 2 <;>
        simp_all [flooredReserveStep, fin4Renew, admitOne, fin4Eq]
    · cases h0 : c 0 <;> cases h1 : c 1 <;>
        simp_all [flooredReserveStep, fin4Renew, admitOne, fin4Eq]
    · exact Bool.noConfusion hCore
  · intro c x _ hNotReach _
    fin_cases x
    · exact False.elim (hNotReach ((fin4CoreScope_iff 0).mp rfl))
    · exact False.elim (hNotReach ((fin4CoreScope_iff 1).mp rfl))
    · exact False.elim (hNotReach ((fin4CoreScope_iff 2).mp rfl))
    · rfl

def fin4CouplingNet : FiniteCouplingNetwork 4 where
  edgeWeight := fun i j => if i = 3 ∨ j = 3 then 0 else 1
  edgeWeight_nonneg := fun i j => by split_ifs <;> norm_num
  nodeWeight := fun i => if i = 3 then 0 else 1
  nodeWeight_nonneg := fun i => by split_ifs <;> norm_num
  floor := fun _ => 2
  initReserve := fun _ => 4
  init_viable := fun _ => by norm_num

/-- Inhabited `Fin 4` continuous-stochastic multi-agent network (`U_oneWay = {3}`, `p₀ = 1/5`,
`p₁ = 4/5`, `δ = 1/4`, `stochHeadroom = 64`). -/
noncomputable def fin4OneWayNet : ContinuousStochasticNetwork 4 where
  couplingNet := fin4CouplingNet
  envelope := zeroDrawAbsorptionEnv
  formation := fin4Formation
  causalRel := fin4CausalRel
  center := 0
  horizon := 1
  coreScope := fin4CoreScope
  p₀ := 1 / 5
  p₁ := 4 / 5
  δ := 1 / 4
  stochHeadroom := 64

theorem fin4OneWay_zeroReturn :
    ZeroCausalReturnSubset fin4OneWayNet ({3} : Finset (Fin 4)) := by
  refine ⟨by decide, fun u hu v hRel => ?_, fun u hu => ?_⟩
  · have hu3 : u = 3 := Finset.mem_singleton.mp hu
    subst hu3
    rcases hRel.1 with h1 | h2 <;> contradiction
  · have hu3 : u = 3 := Finset.mem_singleton.mp hu
    subst hu3
    refine ⟨by simp [fin4OneWayNet, fin4CouplingNet],
      fun v _ => by simp [fin4OneWayNet, fin4CouplingNet], fun c t => ?_⟩
    induction t with
    | zero => rfl
    | succ k ih =>
      change fin4Formation.orbit (admitOne fin4Eq c 3) k = fin4Formation.orbit c k at ih
      show fin4Formation.step (admitOne fin4Eq c 3)
          (fin4Formation.orbit (admitOne fin4Eq c 3) k) =
        fin4Formation.step c (fin4Formation.orbit c k)
      rw [ih]
      unfold fin4Formation flooredReserveStep fin4Renew admitOne fin4Eq
      rfl

theorem fin4OneWayNet_holds : ContinuousStochasticDynamicsHolds fin4OneWayNet := by
  refine ⟨continuous_absorption_witness.1, fin4Formation_recip, fin4CoreScope_iff,
    by norm_num [fin4OneWayNet], by norm_num [fin4OneWayNet],
    by norm_num [fin4OneWayNet], by norm_num [fin4OneWayNet],
    by norm_num [fin4OneWayNet], ?_⟩
  have hbhatt : bhattCoeff (1 / 5) (4 / 5) = 4 / 5 := by
    unfold bhattCoeff
    rw [show (1 / 5 : ℝ) * (4 / 5) = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      show (1 - 1 / 5 : ℝ) * (1 - 4 / 5) = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsep : bhattSep (1 / 5) (4 / 5) = Real.log (5 / 4) := by
    unfold bhattSep
    rw [hbhatt, ← Real.log_inv]
    norm_num
  have h32le32 : (2 * ((4 : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (5 : ℕ) := by norm_num
  have h2le54 : (2 : ℝ) ≤ (5 / 4 : ℝ) ^ (4 : ℕ) := by norm_num
  have hLog1 : Real.log (2 * ((4 : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤ 5 * Real.log 2 := by
    have hL := Real.log_le_log (by norm_num) h32le32
    rw [Real.log_pow] at hL
    push_cast at hL
    exact hL
  have hLog2 : Real.log 2 ≤ 4 * Real.log (5 / 4) := by
    have hL := Real.log_le_log (by norm_num) h2le54
    rw [Real.log_pow] at hL
    push_cast at hL
    exact hL
  have hLogPos : 0 ≤ Real.log (5 / 4) := Real.log_nonneg (by norm_num)
  change (3 : ℝ) * Real.log (2 * ((4 : ℕ) : ℝ) / (1 / 4 : ℝ)) ≤
    ((64 : ℕ) : ℝ) * bhattSep (1 / 5) (4 / 5)
  rw [hsep]
  norm_num at hLog1 ⊢
  linarith

def fin4DropPosW : Fin 4 → Nat
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 0

def fin4DropNegW : Fin 4 → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1

def fin4CareW : Fin 4 → Nat
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 1

def fin4DropOneWay : ChoicePolicy (Fin 4 → Bool) :=
  netScorePolicy (Becoming.Weighting.weighed fin4Items fin4DropPosW)
    (Becoming.Weighting.weighed fin4Items fin4DropNegW)

def fin4CareOneWay : ChoicePolicy (Fin 4 → Bool) :=
  scorePolicy (Becoming.Weighting.weighed fin4Items fin4CareW)

theorem fin4DropOneWay_increasingInOwn :
    Becoming.Weighting.IncreasingInOwn fin4Items fin4CoreScope (RevealedPref fin4DropOneWay) := by
  intro a b hWid ⟨x, _, hxOwn, hax, hbx⟩
  apply (netScorePolicy_revealedPref_iff _ _ b a).mpr
  apply (Becoming.Weighting.ranksNet_iff_beyond fin4Items fin4DropPosW fin4DropNegW a b).mpr
  rw [Becoming.Weighting.weighed_beyond_of_includes fin4DropPosW hWid.1,
    Becoming.Weighting.weighed_beyond_of_includes fin4DropNegW hWid.1, Nat.zero_add, Nat.add_zero]
  fin_cases x
  · change a 0 = true at hax
    change b 0 = false at hbx
    simp only [fin4Items, Becoming.Weighting.weighed, Becoming.total, Becoming.Weighting.beyond,
      fin4DropPosW, fin4DropNegW]
    rw [hax, hbx]
    cases a 1 <;> cases b 1 <;> cases a 2 <;> cases b 2 <;>
      cases a 3 <;> cases b 3 <;> decide
  · change a 1 = true at hax
    change b 1 = false at hbx
    simp only [fin4Items, Becoming.Weighting.weighed, Becoming.total, Becoming.Weighting.beyond,
      fin4DropPosW, fin4DropNegW]
    rw [hax, hbx]
    cases a 0 <;> cases b 0 <;> cases a 2 <;> cases b 2 <;>
      cases a 3 <;> cases b 3 <;> decide
  · change a 2 = true at hax
    change b 2 = false at hbx
    simp only [fin4Items, Becoming.Weighting.weighed, Becoming.total, Becoming.Weighting.beyond,
      fin4DropPosW, fin4DropNegW]
    rw [hax, hbx]
    cases a 0 <;> cases b 0 <;> cases a 1 <;> cases b 1 <;>
      cases a 3 <;> cases b 3 <;> decide
  · exact Bool.noConfusion hxOwn

theorem fin4CareOneWay_increasingInOwn :
    Becoming.Weighting.IncreasingInOwn fin4Items fin4CoreScope (RevealedPref fin4CareOneWay) := by
  intro a b hWid _
  apply (scorePolicy_revealedPref_iff _ b a).mpr
  exact Becoming.Weighting.weighed_lt_of_widens (w := fin4CareW)
    (fun x _ => by fin_cases x <;> decide) hWid

theorem fin4_oneWay_identical_survivors :
    (∀ t : Nat, fin4Formation.orbit fin4AllScope t = fin4Formation.orbit fin4CoreScope t) ∧
    (fin4Formation.CourseViable fin4CoreScope ∧ fin4Formation.CourseViable fin4AllScope) ∧
    (RevealedPref fin4DropOneWay fin4AllScope fin4CoreScope ∧
      ¬ RevealedPref fin4DropOneWay fin4CoreScope fin4AllScope ∧
      RevealedPref fin4CareOneWay fin4CoreScope fin4AllScope) := by
  have hAdmit : admitOne fin4Eq fin4CoreScope 3 = fin4AllScope := by
    funext x
    fin_cases x <;> rfl
  have hOrbEq : ∀ t : Nat, fin4Formation.orbit fin4AllScope t = fin4Formation.orbit fin4CoreScope t := by
    rw [← hAdmit]
    exact fun t => (fin4OneWay_zeroReturn.2.2 3 (Finset.mem_singleton_self 3)).2.2 fin4CoreScope t
  have hViabCore : fin4Formation.CourseViable fin4CoreScope :=
    (floored_sustainable_viable 2 fin4Renew (fun _ => 0) fin4Formation
      (fun _ _ => rfl) rfl (by decide) (Nat.zero_le _)).2
  have hViabAll : fin4Formation.CourseViable fin4AllScope :=
    (fin4Formation.courseViable_iff_all_orbit fin4AllScope).mpr fun t =>
      (hOrbEq t).symm ▸ (fin4Formation.courseViable_iff_all_orbit fin4CoreScope).mp hViabCore t
  have hDrop : RevealedPref fin4DropOneWay fin4AllScope fin4CoreScope :=
    (netScorePolicy_revealedPref_iff _ _ fin4AllScope fin4CoreScope).mpr (by decide)
  have hCare : RevealedPref fin4CareOneWay fin4CoreScope fin4AllScope :=
    (scorePolicy_revealedPref_iff _ fin4CoreScope fin4AllScope).mpr (by decide)
  exact ⟨hOrbEq, ⟨hViabCore, hViabAll⟩, ⟨hDrop, revealedPref_asymm fin4DropOneWay hDrop, hCare⟩⟩

def ContinuousStochasticCareUnentailed {D : Type} (dynLaw : D → Prop) : Prop :=
  ¬ (∀ d' (P : ChoicePolicy (Fin 4 → Bool)),
      dynLaw d' → MenuValid P → ContractConsistent P →
      Becoming.EvaluativeIndependence.StrictOrder (RevealedPref P) →
      Becoming.Weighting.IncreasingInOwn fin4Items fin4CoreScope (RevealedPref P) →
      RevealedPref P fin4CoreScope fin4AllScope)

/-- **Non-Degenerate `独 ⊭` (`continuous_oneWay_evaluative_independence`):**
For any satisfiable dynamical law `dynLaw : D → Prop` (`hDyn : dynLaw d`), including
`ContinuousStochasticDynamicsHolds` at `fin4OneWayNet`, and any rival-refuted normative target
`Target : V → Prop` (`hRival : ¬ Target v₀`):
1. `dynLaw` is `Becoming.EvaluativeIndependence.Independent` (`Kernel.Modal.ParamIndep`) of `V`;
2. By `Independent.cannot_entail` (`ParamIndep.cannot_entail`), `dynLaw` never entails `Target`;
3. `dynLaw` never entails caring for `U_oneWay = {3}` (`ContinuousStochasticCareUnentailed dynLaw`). -/
theorem continuous_oneWay_evaluative_independence {D V : Type} (dynLaw : D → Prop)
    {d : D} (hDyn : dynLaw d) (Target : V → Prop) {v₀ : V} (hRival : ¬ Target v₀) :
    Becoming.EvaluativeIndependence.Independent (fun d' (_ : V) => dynLaw d') ∧
    ¬ (∀ d' v', dynLaw d' → Target v') ∧
    ContinuousStochasticCareUnentailed dynLaw := by
  have hIndV : Becoming.EvaluativeIndependence.Independent (fun d' (_ : V) => dynLaw d') :=
    Becoming.EvaluativeIndependence.independent_of_dynamics dynLaw
  have hIndP : Becoming.EvaluativeIndependence.Independent
      (fun d' (_ : ChoicePolicy (Fin 4 → Bool)) => dynLaw d') :=
    Becoming.EvaluativeIndependence.independent_of_dynamics dynLaw
  have hTwin := fin4_oneWay_identical_survivors
  have hFailP : ¬ (MenuValid fin4DropOneWay → ContractConsistent fin4DropOneWay →
      Becoming.EvaluativeIndependence.StrictOrder (RevealedPref fin4DropOneWay) →
      Becoming.Weighting.IncreasingInOwn fin4Items fin4CoreScope (RevealedPref fin4DropOneWay) →
      RevealedPref fin4DropOneWay fin4CoreScope fin4AllScope) :=
    fun imp => hTwin.2.2.2.1 (imp (netScorePolicy_menuValid _ _)
      (netScorePolicy_contractConsistent _ _) (netScorePolicy_strictOrder _ _)
      fin4DropOneWay_increasingInOwn)
  exact ⟨hIndV, hIndV.cannot_entail (v := v₀) hDyn hRival,
    hIndP.cannot_entail (v := fin4DropOneWay) hDyn hFailP⟩

/-- No dynamical law on `ContinuousStochasticNetwork 4` entails `Becoming.EvaluativeIndependence.rungUnrestricted` (`独 ⊭`). -/
theorem continuous_oneWay_unrestricted_unentailed {D : Type} (dynLaw : D → Prop)
    {d : D} (hDyn : dynLaw d) :
    ¬ (∀ d' (sig : Unit → ℕ → Fin 4 → Prop),
        dynLaw d' →
        Becoming.EvaluativeIndependence.ScopeLe
          Becoming.EvaluativeIndependence.rungUnrestricted sig) := by
  have hIndSig : Becoming.EvaluativeIndependence.Independent
      (fun d' (_ : Unit → ℕ → Fin 4 → Prop) => dynLaw d') :=
    Becoming.EvaluativeIndependence.independent_of_dynamics dynLaw
  let boundedSig : Unit → ℕ → Fin 4 → Prop := fun _ _ g => fin4CoreScope g = true
  have hFail : ¬ Becoming.EvaluativeIndependence.ScopeLe
      Becoming.EvaluativeIndependence.rungUnrestricted boundedSig :=
    fun hLe => Bool.noConfusion (hLe () 0 3 trivial)
  exact hIndSig.cannot_entail (v := boundedSig) hDyn hFail

/-! ## Section 3: Finite-Prefix Impossibility on Continuous-Stochastic Traces (`验 ⊭`) -/

/-- Sampled continuous-stochastic network trace: binary coupling-lock flag paired with real
reserve/weight readout at discrete sample ticks `ℕ`. -/
def ContinuousStochasticTrace : Type := ℕ → Bool × ℝ

/-- Finite prefix of length `T` from a continuous-stochastic trace. -/
def csTracePrefix : ℕ → ContinuousStochasticTrace → List (Bool × ℝ)
  | 0, _ => []
  | T + 1, tr => tr T :: csTracePrefix T tr

def eternallyActiveCSTrace : ContinuousStochasticTrace :=
  fun _ => (true, 1)

def delayedSeverCSTrace (T : ℕ) : ContinuousStochasticTrace :=
  fun t => if t < T then (true, 1) else (false, 0)

def EternallyViableCSTrace (tr : ContinuousStochasticTrace) : Prop :=
  ∀ t : ℕ, (tr t).1 = true ∧ 1 ≤ (tr t).2

theorem csTracePrefix_agree_before (T : ℕ) :
    ∀ k : ℕ, k ≤ T →
      csTracePrefix k eternallyActiveCSTrace = csTracePrefix k (delayedSeverCSTrace T)
  | 0, _ => rfl
  | k + 1, hLe => by
    have hkLt : k < T := hLe
    have hHead : eternallyActiveCSTrace k = delayedSeverCSTrace T k := by
      unfold eternallyActiveCSTrace delayedSeverCSTrace
      rw [if_pos hkLt]
    have hTail := csTracePrefix_agree_before T k (Nat.le_trans (Nat.le_succ k) hLe)
    show eternallyActiveCSTrace k :: csTracePrefix k eternallyActiveCSTrace =
      delayedSeverCSTrace T k :: csTracePrefix k (delayedSeverCSTrace T)
    rw [hHead, hTail]

/-- **Finite-Prefix Non-Certification (`continuous_oneWay_prefix_noncertification`, `验 ⊭`):**
Calls `Becoming.FinitePrefixFirewall.{sound_prefix_monitor_passes_bad, agree_refutes_exact_classifier}`
directly: for any finite prefix horizon `T : ℕ`, every sound finite-prefix refuter passes the
post-horizon decoupling trace `delayedSeverCSTrace T`, and no `csTracePrefix T`-closed certificate
can be both sound and complete for `EternallyViableCSTrace`. -/
theorem continuous_oneWay_prefix_noncertification (T : ℕ) :
    (∀ refutes : List (Bool × ℝ) → Bool,
      (∀ tr, EternallyViableCSTrace tr → refutes (csTracePrefix T tr) = false) →
      refutes (csTracePrefix T (delayedSeverCSTrace T)) = false) ∧
    (∀ cert : ContinuousStochasticTrace → Prop,
      Becoming.Kernel.Modal.Closed
        (fun a b => csTracePrefix T a = csTracePrefix T b) cert →
      ¬ ((∀ tr, EternallyViableCSTrace tr → cert tr) ∧
         (∀ tr, cert tr → EternallyViableCSTrace tr))) := by
  have hAgree : csTracePrefix T eternallyActiveCSTrace =
      csTracePrefix T (delayedSeverCSTrace T) :=
    csTracePrefix_agree_before T T (Nat.le_refl T)
  have hYes : EternallyViableCSTrace eternallyActiveCSTrace := fun _ => ⟨rfl, le_rfl⟩
  have hNo : ¬ EternallyViableCSTrace (delayedSeverCSTrace T) := by
    intro hAll
    have hAtT := (hAll T).1
    unfold delayedSeverCSTrace at hAtT
    simp at hAtT
  refine ⟨fun refutes hSound =>
      Becoming.FinitePrefixFirewall.sound_prefix_monitor_passes_bad
        csTracePrefix T hAgree hYes refutes hSound,
    fun cert hClosed =>
      (Becoming.FinitePrefixFirewall.agree_refutes_exact_classifier
        (Agree := fun a b => csTracePrefix T a = csTracePrefix T b)
        hAgree hYes hNo cert hClosed).2.2⟩

end Item12ScopePhaseBoundary.ContinuousOneWayFirewall
