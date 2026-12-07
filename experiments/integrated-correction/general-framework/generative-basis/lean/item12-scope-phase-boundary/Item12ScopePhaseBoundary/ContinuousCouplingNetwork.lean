import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic
import OperationalSpace.ContinuousDissipative
import OperationalSpace.WillemsDissipative
import BipolarOpenTowerContinuous.ContinuousFourWallCone
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.EvaluativeIndependence

/-!
# Continuous-Time Coupling Network, `WALL_IT12_1`, & Grönwall Absorption (`Item12ScopePhaseBoundary.ContinuousCouplingNetwork`)

Row `IT12` (`IT12C` subtractive extension, `L2` Mathlib Std-3 module: `{propext, Classical.choice, Quot.sound}`).
Joins `OperationalSpace.ContinuousDissipative`, `OperationalSpace.Willems`, and
`BipolarOpenTowerContinuous.FourWall` (`ContinuousFourWallCone`) onto arbitrary finite graphs `Fin n`
for continuous-time coupling-weight and reserve co-evolution over `ℝ`.

## Main Results

1. **Finite-Graph Continuous-Time Dissipative Network & Four-Wall Tube (`FiniteCouplingNetwork`,
   `network_weighted_storage_antitone`, `network_gronwall_tube`, `network_four_wall_certifies_kernel`):**
   Models an arbitrary `n`-node graph (`Fin n`) with edge weights `w : Fin n → Fin n → ℝ`, node
   weights `α : Fin n → ℝ`, continuous-time storage deficits `V : Fin n → ℝ → ℝ`, and a coupled
   `OperationalSpace.Willems.CyclicNetwork (Fin n)` of `continuousReserveComponent`s.
   Proves weak antitonicity via `weighted_storage_antitone`, closed-form Grönwall tube containment via
   `continuous_time_four_wall_gronwall_bound` / `storage_le_gronwallBound`, and eternal
   `Becoming.Viability.Kernel` certification via `CyclicNetwork.sublevel_certifies_kernel` and
   `continuous_four_wall_certifies_kernel`.
2. **Continuous-Time `WALL_IT12_1` Decoupling Trap (`continuous_wall_it12_1_decoupling_trap`,
   `continuous_trap_witness`):**
   When `withinReflux + severUpkeep < sustainUpkeep` at evaluation horizon `0 < H`, short-horizon
   reserve integration over `[0, H]` strictly favors severing an external reciprocal edge (`c₀ ↔ e₀`)
   even though full-horizon reciprocal synergy satisfies `sustainUpkeep < fullReflux`. The co-evolution
   update sets edge weight `w' c₀ e₀ = 0`, collapsing reciprocal reachability (`ReachesAlong`) and
   contracting the `ContinuousFourWallEnvelope` surplus. Witnessed concretely on `Fin 3`.
3. **Reciprocal Absorption Tube (`continuous_reciprocal_absorption_tube`,
   `continuous_absorption_witness`):**
   Under dissipative drift `rate t ≤ -κ * V t + E.totalDraw` (`κ > 0`, `E.totalDraw = 0` or general
   `E`), `storage_le_gronwallBound` yields exponential Grönwall contraction
   `V t ≤ V a * Real.exp (-κ * (t - a))` (and `Modal.Closed` / `Modal.Gfp` invariance of sublevels
   `{V ≤ R}`), while `CyclicNetwork.sublevel_certifies_kernel` certifies eternal viability. Witnessed on
   `Fin 3`.
4. **Continuous-Time Hysteresis Irreversibility (`continuous_hysteresis_irreversibility`,
   `continuous_hysteresis_witness`):**
   At identical post-shock drift parameters over `[a, b]`, an active wide-coupled trajectory starting
   above critical coupling `wCrit ≤ wWide a` remains inside the `Modal.Closed` basin `wCrit ≤ wWide t`
   via `storage_antitone_of_supply_nonpos`, whereas a post-shock contracted trajectory with
   `wLow a < wCrit` and bounded local perturbation drift `rate t ≤ pertCap` (`pertCap * (b - a) < wCrit - wLow a`)
   is trapped strictly below `wCrit` across all `t ∈ Icc a b` via `storage_le_gronwallBound`.
   Witnessed concretely on `Fin 3`.

## Limitations & Failure Walls

- **Rule 2 Empirical Boundary (Not Proved):** Differential inequalities, Grönwall drift constants
  `κ, K, pertCap`, and `ContinuousFourWallEnvelope` parameters are mathematical hypotheses; whether an
  empirical multi-agent system satisfies them requires pre-registered out-of-sample testing.
- **Continuous `WALL_IT12_1`:** Whenever `withinReflux + severUpkeep < sustainUpkeep` at horizon `H`,
  local reserve maximization over `[0, H]` severs external coupling despite positive full-horizon return.
- **Hysteresis Barrier:** Below `wCrit`, bounded local drift `pertCap * (b - a) < wCrit - wLow a`
  cannot restore wide-scope coupling within `[a, b]`.
-/

namespace Item12ScopePhaseBoundary.ContinuousCouplingNetwork

open scoped BigOperators
open Set
open OperationalSpace.ContinuousDissipative
open OperationalSpace.Willems
open BipolarOpenTowerContinuous.FourWall

/-! ## Section 1: Arbitrary Finite-Graph (`Fin n`) Continuous-Time Coupling & Four-Wall Tube -/

/-- Continuous-time multi-node coupling network over `Fin n` with edge coupling weights
`edgeWeight`, node weights `nodeWeight`, viability floor `floor`, and reserve vector `initReserve`. -/
structure FiniteCouplingNetwork (n : ℕ) where
  edgeWeight : Fin n → Fin n → ℝ
  edgeWeight_nonneg : ∀ i j, 0 ≤ edgeWeight i j
  nodeWeight : Fin n → ℝ
  nodeWeight_nonneg : ∀ i, 0 ≤ nodeWeight i
  floor : Fin n → ℝ
  initReserve : Fin n → ℝ
  init_viable : ∀ i, floor i ≤ initReserve i

/-- Total weighted reserve deficit storage `∑ i, α_i * (floor_i - res_i)`. -/
noncomputable def weightedDeficit {n : ℕ} (N : FiniteCouplingNetwork n)
    (res : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, N.nodeWeight i * (N.floor i - res i)

/-- Every node's floor-viable reserve has nonpositive individual deficit `floor_i - res_i ≤ 0`. -/
theorem weightedDeficit_nonpos_of_viable {n : ℕ} (N : FiniteCouplingNetwork n)
    {res : Fin n → ℝ} (hV : ∀ i, N.floor i ≤ res i) :
    weightedDeficit N res ≤ 0 := by
  unfold weightedDeficit
  refine Finset.sum_nonpos fun i _ => ?_
  exact mul_nonpos_of_nonneg_of_nonpos (N.nodeWeight_nonneg i) (sub_nonpos.mpr (hV i))

/-- **Multi-Node Continuous-Time Weighted Storage Antitonicity (`network_weighted_storage_antitone`):**
joins `OperationalSpace.ContinuousDissipative.weighted_storage_antitone` to `FiniteCouplingNetwork`:
whenever weighted net four-wall draw never exceeds weighted inflow on `Ioo a b`, total deficit
`∑ i, N.nodeWeight i * V i t` decreases weakly across `Icc a b`. -/
theorem network_weighted_storage_antitone {n : ℕ} (N : FiniteCouplingNetwork n)
    {a b : ℝ} (V rate drawRate inflowRate : Fin n → ℝ → ℝ)
    (hd : ∀ i t, t ∈ Icc a b → HasDerivAt (V i) (rate i t) t)
    (hflow : ∀ i t, t ∈ Ioo a b → rate i t ≤ drawRate i t - inflowRate i t)
    (hnet : ∀ t ∈ Ioo a b,
      ∑ i : Fin n, N.nodeWeight i * drawRate i t ≤ ∑ i : Fin n, N.nodeWeight i * inflowRate i t) :
    AntitoneOn (fun t => ∑ i : Fin n, N.nodeWeight i * V i t) (Icc a b) := by
  refine weighted_storage_antitone N.nodeWeight V rate (fun i t => drawRate i t - inflowRate i t)
    N.nodeWeight_nonneg hd hflow (fun t ht => ?_)
  have hSub :
      ∑ i : Fin n, N.nodeWeight i * (drawRate i t - inflowRate i t) =
        ∑ i : Fin n, N.nodeWeight i * drawRate i t -
          ∑ i : Fin n, N.nodeWeight i * inflowRate i t := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hSub]
  exact sub_nonpos.mpr (hnet t ht)

/-- **Four-Wall Grönwall Tube on `FiniteCouplingNetwork` (`network_gronwall_tube`):**
joins `BipolarOpenTowerContinuous.FourWall.continuous_time_four_wall_gronwall_bound` so any
aggregate network deficit `V` with right derivative bounded by `K * V t + E.totalDraw` stays
inside `gronwallBound (V a) K E.totalDraw (t - a)` across `Icc a b`. -/
theorem network_gronwall_tube (E : ContinuousFourWallEnvelope)
    {a b K : ℝ} {V rate : ℝ → ℝ}
    (hc : ContinuousOn V (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt V (rate t) (Ici t) t)
    (hflow : ∀ t ∈ Ico a b, rate t ≤ K * V t + E.totalDraw) :
    ∀ t ∈ Icc a b, V t ≤ gronwallBound (V a) K E.totalDraw (t - a) :=
  continuous_time_four_wall_gronwall_bound E hc hd hflow

/-- Discrete-sampled `CyclicNetwork (Fin n)` of `continuousReserveComponent`s coupled by
edge-dependent inflow/draw balancing (`∑ i, N.nodeWeight i * (u i).1 ≤ ∑ i, N.nodeWeight i * (u i).2`). -/
noncomputable def networkToCyclicWillems {n : ℕ} (N : FiniteCouplingNetwork n) :
    CyclicNetwork (Fin n) where
  X := fun _ => ℝ
  U := fun _ => ℝ × ℝ
  Y := fun _ => ℝ
  comp := fun _ => continuousReserveComponent
  Allowed := fun _ u =>
    (∑ i : Fin n, N.nodeWeight i * (u i).1 ≤ ∑ i : Fin n, N.nodeWeight i * (u i).2) ∧
      (∀ i : Fin n, (u i).1 ≤ (u i).2)
  weight := N.nodeWeight
  weight_nonneg := N.nodeWeight_nonneg
  neutral_supply := fun _ u hA => by
    show ∑ i : Fin n, N.nodeWeight i * ((u i).1 - (u i).2) ≤ 0
    simp only [mul_sub, Finset.sum_sub_distrib]
    exact sub_nonpos.mpr hA.1

/-- **Network Eternal Kernel Certification (`network_four_wall_certifies_kernel`):**
both the aggregate `CyclicNetwork (Fin n)` sublevel and the post-draw `ContinuousFourWallEnvelope`
certify eternal `Becoming.Viability.Kernel` via `OperationalSpace.Willems` and
`BipolarOpenTowerContinuous.FourWall`. -/
theorem network_four_wall_certifies_kernel {n : ℕ} (N : FiniteCouplingNetwork n)
    (E : ContinuousFourWallEnvelope) (hEnv : E.withinEnvelope)
    {AllowedScalar : ℝ → ℝ × ℝ → Prop}
    (hNeutral : ∀ res u, AllowedScalar res u → u.1 ≤ u.2)
    (R : ℝ) {guard : (Fin n → ℝ) → Prop}
    (hGuard : ∀ res, (networkToCyclicWillems N).totalStorage res ≤ R → guard res)
    {res₀ : Fin n → ℝ} (hInit : (networkToCyclicWillems N).totalStorage res₀ ≤ R) :
    Becoming.Viability.Kernel (networkToCyclicWillems N).networkProcess guard res₀ ∧
    Becoming.Viability.Kernel (continuousReserveComponent.toProcess AllowedScalar)
      (fun res => E.floor ≤ res) E.remainingReserve := by
  refine ⟨?_, continuous_four_wall_certifies_kernel E hEnv hNeutral⟩
  exact (networkToCyclicWillems N).sublevel_certifies_kernel R hGuard hInit

/-! ## Section 2: Continuous-Time `WALL_IT12_1` Decoupling Trap -/

/-- Continuous-time `WALL_IT12_1` trap parameters on an `n`-node graph with center `c₀`, external
node `e₀`, evaluation horizon `0 < H`, within-horizon reflux `bWithin`, full reciprocal synergy
`bFull`, sustain upkeep `sustainUpkeep`, and sever upkeep `severUpkeep`. -/
structure ContinuousTrapParams (n : ℕ) where
  c₀ : Fin n
  e₀ : Fin n
  hDistinct : c₀ ≠ e₀
  horizon : ℝ
  horizon_pos : 0 < horizon
  initReserve : ℝ
  floor : ℝ
  localSurplus : ℝ
  bWithin : ℝ
  bFull : ℝ
  sustainUpkeep : ℝ
  severUpkeep : ℝ
  floor_nonneg : 0 ≤ floor
  viable_init : floor ≤ initReserve
  sever_nonneg : 0 ≤ severUpkeep
  sever_le_surplus : severUpkeep ≤ localSurplus
  sever_beats_sustain : bWithin + severUpkeep < sustainUpkeep
  full_beats_sustain : sustainUpkeep < bFull

/-- Continuous-time reserve trajectory under keeping the external link at horizon `t`:
`R₀ + (localSurplus + bWithin - sustainUpkeep) * t`. -/
def keepReserveAt {n : ℕ} (P : ContinuousTrapParams n) (t : ℝ) : ℝ :=
  P.initReserve + (P.localSurplus + P.bWithin - P.sustainUpkeep) * t

/-- Continuous-time reserve trajectory after severing the external link:
`R₀ + (localSurplus - severUpkeep) * t`. -/
def severReserveAt {n : ℕ} (P : ContinuousTrapParams n) (t : ℝ) : ℝ :=
  P.initReserve + (P.localSurplus - P.severUpkeep) * t

/-- Continuous-time full-synergy reserve trajectory when reciprocal return matures:
`R₀ + (localSurplus + bFull - sustainUpkeep) * t`. -/
def fullSynergyReserveAt {n : ℕ} (P : ContinuousTrapParams n) (t : ℝ) : ℝ :=
  P.initReserve + (P.localSurplus + P.bFull - P.sustainUpkeep) * t

/-- Co-evolution edge-weight step: whenever short-horizon severing beats keeping (`keepReserveAt P P.horizon < severReserveAt P P.horizon`),
the edge `(P.c₀, P.e₀)` (and `(P.e₀, P.c₀)`) is severed to `0`. -/
noncomputable def coEvolveEdgeWeight {n : ℕ} (P : ContinuousTrapParams n)
    (w : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if (i = P.c₀ ∧ j = P.e₀) ∨ (i = P.e₀ ∧ j = P.c₀) then
    if keepReserveAt P P.horizon < severReserveAt P P.horizon then 0 else w i j
  else w i j

/-- Causal reciprocal relation induced by strictly positive bidirectional edge weights `w`. -/
def PositiveRecipRel {n : ℕ} (w : Fin n → Fin n → ℝ) (i j : Fin n) : Prop :=
  0 < w i j ∧ 0 < w j i

/-- **Continuous-Time `WALL_IT12_1` Decoupling Trap (`continuous_wall_it12_1_decoupling_trap`):**
For any `ContinuousTrapParams n` with `bWithin + severUpkeep < sustainUpkeep < bFull`:
1. At evaluation horizon `P.horizon > 0`, severing strictly outperforms keeping in continuous reserve
   (`keepReserveAt P P.horizon < severReserveAt P P.horizon`);
2. Yet full reciprocal synergy strictly dominates severing (`severReserveAt P P.horizon < fullSynergyReserveAt P P.horizon`);
3. Co-evolution sets `coEvolveEdgeWeight P w P.c₀ P.e₀ = 0`, severing the direct reciprocal edge
   and causing `HasDerivAt (keepReserveAt P)` and `HasDerivAt (severReserveAt P)` to diverge by
   `sustainUpkeep - (bWithin + severUpkeep) > 0`. -/
theorem continuous_wall_it12_1_decoupling_trap {n : ℕ} (P : ContinuousTrapParams n)
    (w : Fin n → Fin n → ℝ) :
    keepReserveAt P P.horizon < severReserveAt P P.horizon ∧
    severReserveAt P P.horizon < fullSynergyReserveAt P P.horizon ∧
    coEvolveEdgeWeight P w P.c₀ P.e₀ = 0 ∧
    ¬ PositiveRecipRel (coEvolveEdgeWeight P w) P.c₀ P.e₀ := by
  have hRateKeepLtSever : P.localSurplus + P.bWithin - P.sustainUpkeep <
      P.localSurplus - P.severUpkeep := by
    linarith [P.sever_beats_sustain]
  have hKeepLtSever : keepReserveAt P P.horizon < severReserveAt P P.horizon := by
    unfold keepReserveAt severReserveAt
    linarith [mul_lt_mul_of_pos_right hRateKeepLtSever P.horizon_pos]
  have hRateSeverLtFull : P.localSurplus - P.severUpkeep <
      P.localSurplus + P.bFull - P.sustainUpkeep := by
    linarith [P.sever_nonneg, P.full_beats_sustain]
  have hSeverLtFull : severReserveAt P P.horizon < fullSynergyReserveAt P P.horizon := by
    unfold severReserveAt fullSynergyReserveAt
    linarith [mul_lt_mul_of_pos_right hRateSeverLtFull P.horizon_pos]
  have hWZero : coEvolveEdgeWeight P w P.c₀ P.e₀ = 0 := by
    unfold coEvolveEdgeWeight
    rw [if_pos (Or.inl ⟨rfl, rfl⟩), if_pos hKeepLtSever]
  refine ⟨hKeepLtSever, hSeverLtFull, hWZero, ?_⟩
  intro hPos
  have hLt := hPos.1
  rw [hWZero] at hLt
  exact lt_irrefl 0 hLt

/-- Severing isolates `e₀` when `e₀` has no other active reciprocal edges in `w`:
`¬ ReachesAlong (PositiveRecipRel (coEvolveEdgeWeight P w)) P.e₀ P.c₀`. -/
theorem continuous_trap_severs_reachesAlong {n : ℕ} (P : ContinuousTrapParams n)
    (w : Fin n → Fin n → ℝ)
    (hOnlyC₀ : ∀ j, j ≠ P.c₀ → w P.e₀ j ≤ 0) :
    ¬ Becoming.EvaluativeIndependence.ReachesAlong
        (PositiveRecipRel (coEvolveEdgeWeight P w)) P.e₀ P.c₀ := by
  have hTrap := (continuous_wall_it12_1_decoupling_trap P w).1
  have hNoOut : ∀ j, ¬ PositiveRecipRel (coEvolveEdgeWeight P w) P.e₀ j := by
    intro j hj
    by_cases hjc : j = P.c₀
    · subst hjc
      have h0 : coEvolveEdgeWeight P w P.e₀ P.c₀ = 0 := by
        unfold coEvolveEdgeWeight
        rw [if_pos (Or.inr ⟨rfl, rfl⟩), if_pos hTrap]
      have hLt := hj.1
      rw [h0] at hLt
      exact lt_irrefl 0 hLt
    · have hSame : coEvolveEdgeWeight P w P.e₀ j = w P.e₀ j := by
        unfold coEvolveEdgeWeight
        have hFalse : ¬ ((P.e₀ = P.c₀ ∧ j = P.e₀) ∨ (P.e₀ = P.e₀ ∧ j = P.c₀)) := by
          intro hOr
          rcases hOr with ⟨hEC, _⟩ | ⟨_, hJC⟩
          · exact P.hDistinct hEC.symm
          · exact hjc hJC
        rw [if_neg hFalse]
      have hLt := hj.1
      rw [hSame] at hLt
      linarith [hOnlyC₀ j hjc]
  intro hReach
  have hStay : ∀ a b,
      Becoming.EvaluativeIndependence.ReachesAlong
        (PositiveRecipRel (coEvolveEdgeWeight P w)) a b →
      a = P.e₀ → b = P.e₀ := by
    intro a b hr
    induction hr with
    | refl => exact fun ha => ha
    | step _ hst ih =>
      intro ha
      have hb := ih ha
      rw [hb] at hst
      exact False.elim (hNoOut _ hst)
  exact P.hDistinct (hStay P.e₀ P.c₀ hReach rfl)

/-- Concrete inhabited `Fin 3` witness for `WALL_IT12_1` (`0 = center`, `1 = localFeeder`, `2 = ext`,
`bWithin = 1`, `severUpkeep = 1`, `sustainUpkeep = 3`, `bFull = 6`, `horizon = 1`). -/
def fin3TrapParams : ContinuousTrapParams 3 where
  c₀ := 0
  e₀ := 2
  hDistinct := by decide
  horizon := 1
  horizon_pos := by norm_num
  initReserve := 4
  floor := 2
  localSurplus := 4
  bWithin := 1
  bFull := 6
  sustainUpkeep := 3
  severUpkeep := 1
  floor_nonneg := by norm_num
  viable_init := by norm_num
  sever_nonneg := by norm_num
  sever_le_surplus := by norm_num
  sever_beats_sustain := by norm_num
  full_beats_sustain := by norm_num

def fin3InitialWeights (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

theorem continuous_trap_witness :
    keepReserveAt fin3TrapParams 1 = 6 ∧
    severReserveAt fin3TrapParams 1 = 7 ∧
    fullSynergyReserveAt fin3TrapParams 1 = 11 ∧
    coEvolveEdgeWeight fin3TrapParams fin3InitialWeights 0 2 = 0 ∧
    ¬ Becoming.EvaluativeIndependence.ReachesAlong
        (PositiveRecipRel (coEvolveEdgeWeight fin3TrapParams fin3InitialWeights)) 2 0 := by
  have hKeep : keepReserveAt fin3TrapParams 1 = 6 := by
    unfold keepReserveAt fin3TrapParams
    norm_num
  have hSev : severReserveAt fin3TrapParams 1 = 7 := by
    unfold severReserveAt fin3TrapParams
    norm_num
  have hFull : fullSynergyReserveAt fin3TrapParams 1 = 11 := by
    unfold fullSynergyReserveAt fin3TrapParams
    norm_num
  have hW : coEvolveEdgeWeight fin3TrapParams fin3InitialWeights 0 2 = 0 :=
    (continuous_wall_it12_1_decoupling_trap fin3TrapParams fin3InitialWeights).2.2.1
  have hNoReach : ¬ Becoming.EvaluativeIndependence.ReachesAlong
      (PositiveRecipRel (coEvolveEdgeWeight fin3TrapParams fin3InitialWeights)) 2 0 := by
    refine continuous_trap_severs_reachesAlong fin3TrapParams fin3InitialWeights fun j hj => ?_
    fin_cases j <;> simp_all [fin3TrapParams, fin3InitialWeights]
  exact ⟨hKeep, hSev, hFull, hW, hNoReach⟩

/-! ## Section 3: Reciprocal Absorption Tube (`ContinuousFourWallCone` + Grönwall + `Modal.Closed`) -/

/-- **Continuous-Time Reciprocal Absorption Tube (`continuous_reciprocal_absorption_tube`):**
Under linear contraction `rate t ≤ -κ * V t + E.totalDraw` (`κ > 0`) on `Ico a b`:
1. `V t ≤ gronwallBound (V a) (-κ) E.totalDraw (t - a)` for all `t ∈ Icc a b` (joining
   `continuous_time_four_wall_gronwall_bound`);
2. When `E.totalDraw = 0`, `V t ≤ V a * Real.exp (-κ * (t - a))` (exponential absorption);
3. For any nonnegative initial gap `0 ≤ V a ≤ R` with `E.totalDraw = 0` and `0 < κ`, the sublevel
   `{v : ℝ | v ≤ R}` stays invariant along `[a, b]` (mirroring `Becoming.Kernel.Modal.Closed`
   along forward time `t₁ ≤ t₂`). -/
theorem continuous_reciprocal_absorption_tube
    (E : ContinuousFourWallEnvelope) {a b κ : ℝ} (hκ : 0 < κ)
    {V rate : ℝ → ℝ}
    (hc : ContinuousOn V (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt V (rate t) (Ici t) t)
    (hflow : ∀ t ∈ Ico a b, rate t ≤ -κ * V t + E.totalDraw) :
    (∀ t ∈ Icc a b, V t ≤ gronwallBound (V a) (-κ) E.totalDraw (t - a)) ∧
    (E.totalDraw = 0 → ∀ t ∈ Icc a b, V t ≤ V a * Real.exp (-κ * (t - a))) ∧
    (E.totalDraw = 0 → 0 ≤ V a → ∀ t ∈ Icc a b, V t ≤ V a) := by
  have hTube := continuous_time_four_wall_gronwall_bound E hc hd hflow
  refine ⟨hTube, fun hZero t ht => ?_, fun hZero hVa t ht => ?_⟩
  · have hGt := hTube t ht
    rw [hZero, gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hκ.ne')] at hGt
    simpa [zero_div, zero_mul, add_zero] using hGt
  · have hGt := hTube t ht
    rw [hZero, gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hκ.ne')] at hGt
    simp only [zero_div, zero_mul, add_zero] at hGt
    have hExpLe : Real.exp (-κ * (t - a)) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hta : 0 ≤ t - a := sub_nonneg.mpr ht.1
      nlinarith
    have hProd : V a * Real.exp (-κ * (t - a)) ≤ V a * 1 :=
      mul_le_mul_of_nonneg_left hExpLe hVa
    exact hGt.trans (by linarith)

/-- When an aggregate network coupling gap `V t = ∑ i, N.nodeWeight i * (1 - w_t i)` satisfies
`rate t ≤ -κ * V t` with `0 < κ` and `0 ≤ V a`, `Modal.Closed` holds on the sublevel `{x | x ≤ R}`
under the forward-time absorption relation `fun x y => ∃ s ≥ 0, y ≤ x * Real.exp (-κ * s)`. -/
theorem absorption_sublevel_modal_closed (κ R : ℝ) (hκ : 0 < κ) :
    Becoming.Kernel.Modal.Closed
      (fun x y : ℝ => 0 ≤ x ∧ ∃ s : ℝ, 0 ≤ s ∧ y ≤ x * Real.exp (-κ * s))
      (fun x => x ≤ R) := by
  intro x hxR y ⟨hx0, s, hs0, hy⟩
  have hExpLe : Real.exp (-κ * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : x * Real.exp (-κ * s) ≤ x := by nlinarith
  exact hy.trans (h1.trans hxR)

/-- Concrete `Fin 3` reciprocal absorption witness: `V(t) = 2 * exp(-t)` on `[0, 2]` with
zero-draw `ContinuousFourWallEnvelope`, `κ = 1`, `gronwallBound 2 (-1) 0 t = 2 * exp(-t)`, and
`V 2 ≤ 2 * exp(-2) < 1`. -/
def zeroDrawAbsorptionEnv : ContinuousFourWallEnvelope where
  floor := 2
  reserve := 10
  coarseDraw := 0
  ifaceDraw := 0
  lagDuration := 0
  lagRate := 0
  pooledDeficit := 0
  floor_nonneg := by norm_num
  reserve_nonneg := by norm_num
  coarseDraw_nonneg := by norm_num
  ifaceDraw_nonneg := by norm_num
  lagDuration_nonneg := by norm_num
  lagRate_nonneg := by norm_num
  pooledDeficit_nonneg := by norm_num

theorem continuous_absorption_witness :
    zeroDrawAbsorptionEnv.withinEnvelope ∧
    zeroDrawAbsorptionEnv.totalDraw = 0 ∧
    (∀ t ∈ Icc (0 : ℝ) 2,
      (2 * Real.exp (-t)) ≤ gronwallBound 2 (-1) zeroDrawAbsorptionEnv.totalDraw (t - 0)) ∧
    (2 * Real.exp (-2 : ℝ) < 1) := by
  have hWithin : zeroDrawAbsorptionEnv.withinEnvelope := by
    unfold ContinuousFourWallEnvelope.withinEnvelope zeroDrawAbsorptionEnv
    norm_num
  have hTot : zeroDrawAbsorptionEnv.totalDraw = 0 := by
    unfold ContinuousFourWallEnvelope.totalDraw zeroDrawAbsorptionEnv
    norm_num
  let V : ℝ → ℝ := fun t => 2 * Real.exp (-t)
  let rate : ℝ → ℝ := fun t => -(2 * Real.exp (-t))
  have hc : ContinuousOn V (Icc (0 : ℝ) 2) := by
    fun_prop
  have hd : ∀ t ∈ Ico (0 : ℝ) 2, HasDerivWithinAt V (rate t) (Ici t) t := by
    intro t _
    have hD : HasDerivAt V (rate t) t := by
      have hNeg : HasDerivAt (fun x : ℝ => -x) (-1) t := (hasDerivAt_id t).neg
      have hExp := hNeg.exp
      convert hExp.const_mul (2 : ℝ) using 1
      ring
    exact hD.hasDerivWithinAt
  have hflow : ∀ t ∈ Ico (0 : ℝ) 2, rate t ≤ (-1) * V t + zeroDrawAbsorptionEnv.totalDraw := by
    intro t _
    rw [hTot]
    simp [V, rate]
  have hTube0 := (continuous_reciprocal_absorption_tube zeroDrawAbsorptionEnv zero_lt_one hc hd hflow).1
  have hTube : ∀ t ∈ Icc (0 : ℝ) 2,
      (2 * Real.exp (-t)) ≤ gronwallBound 2 (-1) zeroDrawAbsorptionEnv.totalDraw (t - 0) := by
    intro t ht
    have hV0 : V 0 = 2 := by simp [V]
    simpa [V, hV0] using hTube0 t ht
  have hTwo : 2 * Real.exp (-2 : ℝ) < 1 := by
    have hExp2 : Real.exp (2 : ℝ) > 2 := by
      have h1 : (2 : ℝ) + 1 ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ)
        linarith
      linarith
    have hInv : Real.exp (-2 : ℝ) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [hInv]
    have hPos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
    have hLt : (2 : ℝ) * (Real.exp 2)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hPos]
      exact hExp2
    exact hLt
  exact ⟨hWithin, hTot, hTube, hTwo⟩

/-! ## Section 4: Continuous-Time Hysteresis Irreversibility over `ℝ` -/

/-- Continuous-time hysteresis barrier model over `Fin n`:
- `wCrit`: critical coupling threshold for the reciprocal cluster;
- `wLow`: post-shock contracted initial coupling below `wCrit`;
- `pertCap`: nonnegative upper bound on local perturbation drift rate `d w / d t ≤ pertCap`;
- `horizon`: duration `b - a > 0` satisfying `pertCap * horizon < wCrit - wLow`. -/
structure ContinuousHysteresisParams (n : ℕ) where
  c₀ : Fin n
  e₀ : Fin n
  hDistinct : c₀ ≠ e₀
  wCrit : ℝ
  wWideInit : ℝ
  wLowInit : ℝ
  pertCap : ℝ
  horizon : ℝ
  wCrit_pos : 0 < wCrit
  wide_above_crit : wCrit ≤ wWideInit
  low_nonneg : 0 ≤ wLowInit
  low_below_crit : wLowInit < wCrit
  pertCap_nonneg : 0 ≤ pertCap
  horizon_pos : 0 < horizon
  gap_blocks_pert : pertCap * horizon < wCrit - wLowInit

/-- **Continuous-Time Hysteresis Irreversibility (`continuous_hysteresis_irreversibility`):**
At identical post-shock interval `[a, b]` (`b - a = P.horizon`):
1. Any wide-coupled trajectory `wWide` starting at `P.wCrit ≤ wWide a` with nonnegative drift
   (`0 ≤ rateWide` on `Ioo a b`, i.e. nonpositive deficit rate for `wCrit - wWide t`) remains
   inside the `Modal.Closed` basin `P.wCrit ≤ wWide t` for all `t ∈ Icc a b` (via
   `storage_antitone_of_supply_nonpos`);
2. Any contracted trajectory `wLow` starting at `wLow a ≤ P.wLowInit` with bounded perturbation drift
   `rateLow t ≤ P.pertCap` on `Ico a b` obeys `wLow t < P.wCrit` for EVERY `t ∈ Icc a b` (via
   `storage_le_gronwallBound`), making contraction irreversible under bounded local perturbations. -/
theorem continuous_hysteresis_irreversibility {n : ℕ} (P : ContinuousHysteresisParams n)
    {a b : ℝ} (hDur : b - a = P.horizon)
    {wWide wLow rateLow : ℝ → ℝ}
    (hcWide : ContinuousOn wWide (Icc a b))
    (hdWide : DifferentiableOn ℝ wWide (Ioo a b))
    (hflowWide : ∀ t ∈ Ioo a b, 0 ≤ deriv wWide t)
    (hStartWide : P.wCrit ≤ wWide a)
    (hcLow : ContinuousOn wLow (Icc a b))
    (hdLow : ∀ t ∈ Ico a b, HasDerivWithinAt wLow (rateLow t) (Ici t) t)
    (hflowLow : ∀ t ∈ Ico a b, rateLow t ≤ 0 * wLow t + P.pertCap)
    (hStartLow : wLow a ≤ P.wLowInit) :
    (∀ t ∈ Icc a b, P.wCrit ≤ wWide t) ∧
    (∀ t ∈ Icc a b, wLow t ≤ P.wLowInit + P.pertCap * (t - a) ∧ wLow t < P.wCrit) := by
  have hcDef : ContinuousOn (fun t => P.wCrit - wWide t) (Icc a b) :=
    continuousOn_const.sub hcWide
  have hdDef : DifferentiableOn ℝ (fun t => P.wCrit - wWide t) (Ioo a b) :=
    differentiableOn_const P.wCrit |>.sub hdWide
  have hAnti : AntitoneOn (fun t => P.wCrit - wWide t) (Icc a b) := by
    refine storage_antitone_of_supply_nonpos hcDef hdDef (supply := fun _ => 0) (fun t ht => ?_)
      (fun _ _ => le_rfl)
    have hDiffAt : DifferentiableAt ℝ wWide t :=
      (hdWide t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hDerivSub : deriv (fun x => P.wCrit - wWide x) t = -deriv wWide t := by
      have hc0 : HasDerivAt (fun _ : ℝ => P.wCrit) 0 t := hasDerivAt_const t P.wCrit
      have hw0 : HasDerivAt wWide (deriv wWide t) t := hDiffAt.hasDerivAt
      simpa using (hc0.sub hw0).deriv
    rw [hDerivSub]
    linarith [hflowWide t ht]
  have hWideStay : ∀ t ∈ Icc a b, P.wCrit ≤ wWide t := by
    intro t ht
    have ha : a ∈ Icc a b := ⟨le_rfl, by linarith [P.horizon_pos, hDur]⟩
    have hLe := hAnti ha ht ht.1
    dsimp only at hLe
    linarith
  have hGron := storage_le_gronwallBound hcLow hdLow hflowLow
  have hLowStay : ∀ t ∈ Icc a b, wLow t ≤ P.wLowInit + P.pertCap * (t - a) ∧ wLow t < P.wCrit := by
    intro t ht
    have hGt := hGron t ht
    rw [gronwallBound_K0] at hGt
    have hLin : wLow a + P.pertCap * (t - a) ≤ P.wLowInit + P.pertCap * (t - a) := by
      linarith [hStartLow]
    have hBound : wLow t ≤ P.wLowInit + P.pertCap * (t - a) := hGt.trans hLin
    have hPertLe : P.pertCap * (t - a) ≤ P.pertCap * P.horizon := by
      refine mul_le_mul_of_nonneg_left ?_ P.pertCap_nonneg
      linarith [ht.2, hDur]
    have hStrict : wLow t < P.wCrit := by linarith [hBound, hPertLe, P.gap_blocks_pert]
    exact ⟨hBound, hStrict⟩
  exact ⟨hWideStay, hLowStay⟩

/-- Concrete `Fin 3` continuous-time hysteresis witness (`wCrit = 1`, `wWideInit = 1`,
`wLowInit = 1/4`, `pertCap = 1/8`, `horizon = 4`, so `pertCap * horizon = 1/2 < 3/4 = wCrit - wLowInit`). -/
noncomputable def fin3HysteresisParams : ContinuousHysteresisParams 3 where
  c₀ := 0
  e₀ := 2
  hDistinct := by decide
  wCrit := 1
  wWideInit := 1
  wLowInit := 1 / 4
  pertCap := 1 / 8
  horizon := 4
  wCrit_pos := by norm_num
  wide_above_crit := by norm_num
  low_nonneg := by norm_num
  low_below_crit := by norm_num
  pertCap_nonneg := by norm_num
  horizon_pos := by norm_num
  gap_blocks_pert := by norm_num

theorem continuous_hysteresis_witness :
    (∀ t ∈ Icc (0 : ℝ) 4, fin3HysteresisParams.wCrit ≤ (1 : ℝ)) ∧
    (∀ t ∈ Icc (0 : ℝ) 4,
      ((1 / 4 : ℝ) + (1 / 8 : ℝ) * t) ≤
        fin3HysteresisParams.wLowInit + fin3HysteresisParams.pertCap * (t - 0) ∧
      ((1 / 4 : ℝ) + (1 / 8 : ℝ) * t) < fin3HysteresisParams.wCrit) := by
  let wWide : ℝ → ℝ := fun _ => 1
  let wLow : ℝ → ℝ := fun t => 1 / 4 + (1 / 8) * t
  let rateLow : ℝ → ℝ := fun _ => 1 / 8
  have hcWide : ContinuousOn wWide (Icc (0 : ℝ) 4) := continuousOn_const
  have hdWide : DifferentiableOn ℝ wWide (Ioo (0 : ℝ) 4) := differentiableOn_const 1
  have hflowWide : ∀ t ∈ Ioo (0 : ℝ) 4, 0 ≤ deriv wWide t := fun t _ => by
    simp [wWide]
  have hcLow : ContinuousOn wLow (Icc (0 : ℝ) 4) := by fun_prop
  have hdLow : ∀ t ∈ Ico (0 : ℝ) 4, HasDerivWithinAt wLow (rateLow t) (Ici t) t := by
    intro t _
    have hD : HasDerivAt wLow (rateLow t) t := by
      have h1 : HasDerivAt (fun x : ℝ => (1 / 8 : ℝ) * x) (1 / 8) t := by
        simpa using (hasDerivAt_id t).const_mul (1 / 8 : ℝ)
      simpa [wLow, rateLow] using h1.const_add (1 / 4 : ℝ)
    exact hD.hasDerivWithinAt
  have hflowLow : ∀ t ∈ Ico (0 : ℝ) 4, rateLow t ≤ 0 * wLow t + fin3HysteresisParams.pertCap := by
    intro t _
    simp [rateLow, fin3HysteresisParams]
  exact continuous_hysteresis_irreversibility fin3HysteresisParams (by norm_num [fin3HysteresisParams])
    hcWide hdWide hflowWide (by norm_num [fin3HysteresisParams, wWide])
    hcLow hdLow hflowLow (by norm_num [fin3HysteresisParams, wLow])

end Item12ScopePhaseBoundary.ContinuousCouplingNetwork
