import Dao.Core.Meta
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Dissipation.ReservePool
import Dao.Core.Kernel.Boundaries
import Dao.Core.Kernel.Openness
import Dao.Analysis.Geometry.BaseNorm
import Dao.Analysis.Dynamics.WillemsDissipative
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Decision.ActionValue
import Dao.Analysis.Decision.Blackwell
import Dao.Analysis.Decision.SequentialDetection
import Dao.Analysis.Decision.GameEquilibrium
import Dao.Analysis.Decision.BeliefSynthesis
import Dao.Alignment.Theory.CoAlignment
import Dao.Alignment.Theory.DecentralizedCompat
import Dao.Alignment.Theory.DecentralizedCellWitnesses
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Substrate-agnostic co-governance and mechanism design

Rank 3 over `Dao.Core`, `Dao.Analysis`, and `Dao.Alignment.Theory.CoAlignment`.

**Main theorem.** `privateMonitoringFiberSplitWall`: two laws with identical public marginals
cannot be separated by a closed public certificate, while adding a separating private probe opens
the missing dimension (`privateMonitoringOpensDimension`).

1. Private-monitoring observational fiber-split wall (`privateMonitoringFiberSplitWall`)
   refining `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`, and its lift through the `观盲 ⇄ 开维`
   mother lemma (`privateMonitoringOpensDimension`, conditional on a decidable
   `IsCollusiveDist` probe over all of `FinDist (Bool × Bool)`, which stays `unmapped_yet`
   constructively; `monitoredRegimeOpensWitness`, unconditional on the two-regime family):
   given a probe that decides collusion, adding its reading to the public one separates the two
   laws. The probe is supplied: a hypothesis in the first, the regime index itself in the second;
2. Exact Byzantine fault-tolerant quorum band characterization (`byzantineQuorumBandIff`);
3. Self-generated values are exactly the values of one-period coalition equilibria
   (`Dao.Analysis.Decision.GameEquilibrium.memSelfGenIffPpe`), stated beside a separate inequality:
   a gain at most `probDetect * stake` leaves no net gain (`coalitionPpeIffAndEscrowBound`).
   The stake does not enter the game, and no rotation is modelled;
4. VCG coalition bribery collapse and discrete Myerson–Satterthwaite bilateral trade deficit
   (`vcgBriberyCollapseAndMyersonSatterthwaiteDeficit`);
5. Two distinct points on a line over `ℝ` recover its value at `0`, and one point away from `0`
   does not. The same statement also lists a brake result and two general boundary laws (`验 ⊭`,
   `独 ⊭`); nothing links them (`linearShareReconstructionThreshold`);
6. Static payoff comparisons at fixed population shares under well-mixed and assortative
   matching (`wellMixedCostlyPunisherCollapse`, `assortativeAirGapSelfDefenseBootstrap`,
   `winnerTakeAllBootstrapBreak`; no replicator dynamics or population trajectories). A later
   execution cost can change what a population report must preserve (`Punishment.allCostsIff`).
7. Unbounded choice equivalence for dynamic rectangular permission closure
   (`classicalPointwiseNonemptyIffDynamicStateRect`): bridges `PointwiseNonemptyDynamicRect`
   and `DynamicStateRectCompat` for arbitrary action types without bundling `PolicyInPerm`.
-/

namespace Dao.Alignment.Quantitative.CoGovernance

open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Dissipation.ReservePool
open Dao.Core.Kernel.Boundaries
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Decision.SequentialDetection
open Dao.Analysis.Decision.GameEquilibrium
open Dao.Analysis.Decision.BeliefSynthesis
open Dao.Alignment.Theory.CoAlignment

/-! ## 1. Private-Monitoring Fiber-Split Wall -/

/-- Anti-correlated honest joint signal law on `Bool × Bool`: `(false, true)` and `(true, false)`
each carry weight `1 / 2`. -/
noncomputable def honestJointDist : FinDist (Bool × Bool) where
  w x := if x.1 = x.2 then 0 else (1 / 2 : ℝ)
  nonneg x := by cases x.1 <;> cases x.2 <;> norm_num
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    simp
    all_goals norm_num

/-- Perfectly correlated collusive joint signal law on `Bool × Bool`: `(false, false)` and
`(true, true)` each carry weight `1 / 2`. -/
noncomputable def collusiveJointDist : FinDist (Bool × Bool) where
  w x := if x.1 = x.2 then (1 / 2 : ℝ) else 0
  nonneg x := by cases x.1 <;> cases x.2 <;> norm_num
  sumEqOne := by
    rw [Fintype.sum_prod_type]
    simp

/-- Public single-coordinate marginal projection collapsing joint monitoring correlations. -/
def publicMarginalProj (x : Bool × Bool) : Bool := x.1

/-- Private pairwise correlation probe separating correlated collusion from anti-correlated honesty. -/
def privateCorrelationProbe : Bool × Bool → Bool
  | (true, true) => true
  | (false, false) => true
  | _ => false

/-- Predicate identifying collusive joint distributions (`w (false, false) + w (true, true) = 1`). -/
def IsCollusiveDist (μ : FinDist (Bool × Bool)) : Prop :=
  μ.w (false, false) + μ.w (true, true) = 1

/-- **Private-Monitoring Fiber-Split Wall (`privateMonitoringFiberSplitWall`, P1 obstruction,
refines `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`):**
1. Public single-channel projection collapses `honestJointDist` and `collusiveJointDist` onto the
   exact same public marginal (`tvDist = 0`), while the full joint distributions are completely
   disjoint (`tvDist = 1`);
2. Consequently, public coarsening creates a `FiberSplit` on `IsCollusiveDist`, refuting every
   public-closed collusion certificate via `Dao.Core.Kernel.Observation.agreeRefutesClosedCert`;
3. Restoring a private correlation probe separates the two laws with `tvDist = 1`. -/
@[pillar P1 obstruction, refines Dao.Core.Kernel.Observation.agreeRefutesClosedCert]
theorem privateMonitoringFiberSplitWall :
    let pubAgree : FinDist (Bool × Bool) → FinDist (Bool × Bool) → Prop :=
      fun μ₁ μ₂ => pushMap publicMarginalProj μ₁ = pushMap publicMarginalProj μ₂
    pubAgree honestJointDist collusiveJointDist ∧
    tvDist (pushMap publicMarginalProj honestJointDist)
      (pushMap publicMarginalProj collusiveJointDist) = 0 ∧
    tvDist honestJointDist collusiveJointDist = 1 ∧
    tvDist (pushMap privateCorrelationProbe honestJointDist)
      (pushMap privateCorrelationProbe collusiveJointDist) = 1 ∧
    ¬ IsCollusiveDist honestJointDist ∧
    IsCollusiveDist collusiveJointDist ∧
    FiberSplit (pushMap publicMarginalProj) IsCollusiveDist ∧
    (∀ cert : FinDist (Bool × Bool) → Prop, Closed pubAgree cert →
      ¬ ((∀ μ, IsCollusiveDist μ → cert μ) ∧ (∀ μ, cert μ → IsCollusiveDist μ))) := by
  intro pubAgree
  have hPubEq : pushMap publicMarginalProj honestJointDist =
      pushMap publicMarginalProj collusiveJointDist := by
    refine FinDist.ext fun b => ?_
    cases b <;>
    · dsimp only [pushMap, publicMarginalProj, honestJointDist, collusiveJointDist]
      simp_rw [Fintype.sum_prod_type]
      simp
  have hPubTv : tvDist (pushMap publicMarginalProj honestJointDist)
      (pushMap publicMarginalProj collusiveJointDist) = 0 := by
    rw [hPubEq, tvDistSelf]
  have hJointTv : tvDist honestJointDist collusiveJointDist = 1 := by
    unfold tvDist honestJointDist collusiveJointDist
    rw [Fintype.sum_prod_type]
    simp
    all_goals norm_num
  have hPrivTv : tvDist (pushMap privateCorrelationProbe honestJointDist)
      (pushMap privateCorrelationProbe collusiveJointDist) = 1 := by
    unfold tvDist pushMap privateCorrelationProbe honestJointDist collusiveJointDist
    simp [Fintype.sum_prod_type]
    all_goals norm_num
  have hHonNot : ¬ IsCollusiveDist honestJointDist := by
    unfold IsCollusiveDist honestJointDist
    norm_num
  have hColYes : IsCollusiveDist collusiveJointDist := by
    unfold IsCollusiveDist collusiveJointDist
    norm_num
  have hSplit : FiberSplit (pushMap publicMarginalProj) IsCollusiveDist :=
    ⟨collusiveJointDist, honestJointDist, hPubEq.symm, hColYes, hHonNot⟩
  refine ⟨hPubEq, hPubTv, hJointTv, hPrivTv, hHonNot, hColYes, hSplit, ?_⟩
  intro cert hClosed
  exact (agreeRefutesClosedCert (Agree := pubAgree) hPubEq.symm hColYes hHonNot cert hClosed).2.2

/-- Public-coarsening stage on monitored joint laws: state = joint law, observation = public
marginal `pushMap publicMarginalProj`, live = `IsCollusiveDist`. -/
noncomputable def privateMonitoringStage : Dao.Core.Kernel.Openness.OntologyStage.{0} :=
  Dao.Core.Kernel.Openness.obsLiveStage (pushMap publicMarginalProj) IsCollusiveDist

/-- The `DynamicFiberSplit` carried by `privateMonitoringFiberSplitWall`, built through
`Dao.Core.Kernel.Openness.DynamicFiberSplit.ofAgreeWitness` from the wall's triple
(`collusiveJointDist` and `honestJointDist` share the public marginal and split `IsCollusiveDist`).
The decidable probe over all of `FinDist (Bool × Bool)` is a hypothesis: `IsCollusiveDist` is a real
equation, and no constructive decision procedure for it is available (`unmapped_yet`). -/
noncomputable def privateMonitoringSplit (probe : FinDist (Bool × Bool) → Bool)
    (probeSound : ∀ μ, probe μ = true ↔ IsCollusiveDist μ) :
    Dao.Core.Kernel.Openness.DynamicFiberSplit privateMonitoringStage :=
  Dao.Core.Kernel.Openness.DynamicFiberSplit.ofAgreeWitness (O := privateMonitoringStage) PUnit.unit
    probe probeSound (a := collusiveJointDist) (b := honestJointDist)
    privateMonitoringFiberSplitWall.1.symm
    privateMonitoringFiberSplitWall.2.2.2.2.2.1
    privateMonitoringFiberSplitWall.2.2.2.2.1

open Dao.Core.Kernel.Openness in
/-- **A Given Probe Separates the Two Laws (`privateMonitoringOpensDimension`,
P1 ⇄ P4, refines `Dao.Core.Kernel.Openness.openByProbeOfAgreeWitness`):** given any decidable
probe sound for `IsCollusiveDist`, adding its reading to the public-coarsening stage breaks
`SealingConstraint` and separates `collusiveJointDist` from `honestJointDist`. The new reading is
the given probe; how such a probe could arise is not addressed. -/
@[pillar P4 construction, analogous_to Dao.Core.Kernel.Openness.openByProbeOfAgreeWitness]
theorem privateMonitoringOpensDimension (probe : FinDist (Bool × Bool) → Bool)
    (probeSound : ∀ μ, probe μ = true ↔ IsCollusiveDist μ) :
    ¬ SealingConstraint
      (openByProbe (privateMonitoringSplit probe probeSound) (fun _ => true) rfl).base ∧
    (probeStage privateMonitoringStage (fun _ => true)).obs
        ((openByProbe (privateMonitoringSplit probe probeSound)
          (fun _ => true) rfl).embedState collusiveJointDist) ≠
      (probeStage privateMonitoringStage (fun _ => true)).obs
        ((openByProbe (privateMonitoringSplit probe probeSound)
          (fun _ => true) rfl).embedState honestJointDist) :=
  ⟨openByProbeBreaksSealing (privateMonitoringSplit probe probeSound) _ _,
   openByProbeSeparatesSplit (privateMonitoringSplit probe probeSound) _ _⟩

/-- The two monitored regimes: `true` runs `collusiveJointDist`, `false` runs `honestJointDist`. -/
noncomputable def monitoredRegimeLaw : Bool → FinDist (Bool × Bool)
  | true => collusiveJointDist
  | false => honestJointDist

/-- Public-coarsening stage on the two-regime family. -/
noncomputable def monitoredRegimeStage : Dao.Core.Kernel.Openness.OntologyStage.{0} :=
  Dao.Core.Kernel.Openness.obsLiveStage (fun r => pushMap publicMarginalProj (monitoredRegimeLaw r))
    (fun r => IsCollusiveDist (monitoredRegimeLaw r))

/-- On the two-regime family the regime index is a constructive (`Bool`-valued) probe sound for
`IsCollusiveDist`. -/
theorem monitoredRegimeProbeSound :
    ∀ r : Bool, r = true ↔ IsCollusiveDist (monitoredRegimeLaw r)
  | true => ⟨fun _ => privateMonitoringFiberSplitWall.2.2.2.2.2.1, fun _ => rfl⟩
  | false => ⟨fun h => Bool.noConfusion h,
      fun h => absurd h privateMonitoringFiberSplitWall.2.2.2.2.1⟩

/-- Unconditional `DynamicFiberSplit` on the two-regime family (probe = regime index). -/
noncomputable def monitoredRegimeSplit :
    Dao.Core.Kernel.Openness.DynamicFiberSplit monitoredRegimeStage :=
  Dao.Core.Kernel.Openness.DynamicFiberSplit.ofAgreeWitness (O := monitoredRegimeStage) PUnit.unit
    (fun r => r) monitoredRegimeProbeSound (a := true) (b := false)
    privateMonitoringFiberSplitWall.1.symm
    privateMonitoringFiberSplitWall.2.2.2.2.2.1
    privateMonitoringFiberSplitWall.2.2.2.2.1

open Dao.Core.Kernel.Openness in
/-- **The Regime Index Used as a Probe (`monitoredRegimeOpensWitness`):** the regime index
itself serves as the probe. Adding it to the two-regime public-coarsening stage breaks
`SealingConstraint` and separates the collusive regime from the honest one. -/
theorem monitoredRegimeOpensWitness :
    ¬ SealingConstraint (openByProbe monitoredRegimeSplit (fun _ => true) rfl).base ∧
    (probeStage monitoredRegimeStage (fun _ => true)).obs
        ((openByProbe monitoredRegimeSplit (fun _ => true) rfl).embedState true) ≠
      (probeStage monitoredRegimeStage (fun _ => true)).obs
        ((openByProbe monitoredRegimeSplit (fun _ => true) rfl).embedState false) :=
  ⟨openByProbeBreaksSealing monitoredRegimeSplit _ _,
   openByProbeSeparatesSplit monitoredRegimeSplit _ _⟩

/-! ## 2. Exact Byzantine Quorum Band -/

/-- **Byzantine Quorum Band Equivalence (`byzantineQuorumBandIff`):**
Over `n` validators with `f` Byzantine faults, a quorum threshold `q` exists that simultaneously
guarantees quorum intersection (`n + f < 2 * q`, so two `q`-quorums share `> f` honest validators)
and non-blocking liveness (`q ≤ n - f`) if and only if `3 * f < n`. -/
theorem byzantineQuorumBandIff (n f : ℕ) :
    (∃ q : ℕ, n + f < 2 * q ∧ q ≤ n - f) ↔ 3 * f < n := by
  constructor
  · rintro ⟨q, hInter, hLive⟩
    omega
  · intro h3f
    refine ⟨n - f, ?_, le_rfl⟩
    omega

/-! ## 3. One-period coalition equilibria, and a separate escrow inequality -/

/-- **Self-Generated Values, and a Separate Escrow Inequality (`coalitionPpeIffAndEscrowBound`,
P3 construction, refines `Dao.Analysis.Decision.GameEquilibrium.memSelfGenIffPpe`):**
1. Over any public-monitoring governance game `G : PublicSystem n A Y`, `v₀ ∈ SelfGenSet G k`
   holds if and only if `v₀` is realized as the initial return vector of a one-period `k`-strong
   coalition Public Perfect Equilibrium `(σ, V)` (direct refinement of `memSelfGenIffPpe`);
2. For any real numbers with `devGain ≤ probDetect * stake`, `devGain - probDetect * stake ≤ 0`.
   The stake does not enter the game `G`, and no rotation is modelled. -/
@[pillar P3 construction, refines Dao.Analysis.Decision.GameEquilibrium.memSelfGenIffPpe]
theorem coalitionPpeIffAndEscrowBound
    {n : ℕ} {A : Fin n → Type} {Y : Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [Fintype Y]
    (G : PublicSystem n A Y) (k : ℕ+) (v₀ : BoxVec n G.bound)
    {devGain probDetect stake : ℝ}
    (hEscrow : devGain ≤ probDetect * stake) :
    (v₀ ∈ SelfGenSet G k ↔
      ∃ (σ : PublicStrategy G) (V : List Y → BoxVec n G.bound),
        V [] = v₀ ∧ IsOnePeriodCoalitionPpe G k σ V) ∧
    (devGain - probDetect * stake ≤ 0) :=
  ⟨memSelfGenIffPpe G k v₀, sub_nonpos.mpr hEscrow⟩

/-! ## 4. VCG Coalition Bribery Collapse & Myerson–Satterthwaite Deficit -/

/-- Ausubel–Milgrom 3-bidder VCG payoff for bidder `0` in a coalition `{0, 1}` against outside
bid `b₂ = 3` when true values are `(v₀, v₁) = (1, 1)` and `{0, 1}` jointly win iff `b₀ + b₁ > 3`. -/
noncomputable def vcgBidder0Utility (b₀ b₁ : ℝ) : ℝ :=
  if 3 < b₀ + b₁ then
    1 - (if 3 < b₁ then 0 else 3 - b₁)
  else
    0

/-- Joint VCG utility of coalition `{0, 1}` when reporting `(b₀, b₁)` against outside bid `3`. -/
noncomputable def vcgCoalitionUtility (b₀ b₁ : ℝ) : ℝ :=
  (if 3 < b₀ + b₁ then
    (1 - (if 3 < b₁ then 0 else 3 - b₁)) + (1 - (if 3 < b₀ then 0 else 3 - b₀))
  else
    0)

/-- Finite 6-type direct bilateral trade mechanism with uniform types `Fin 6` (`0..5`),
ex-post efficient trade allocation `q i j := if j < i then 1 else 0`, buyer payment `pB`,
and seller receipt `pS`. -/
structure BilateralMechanism6 where
  pB : Fin 6 → ℝ
  pS : Fin 6 → ℝ

/-- Numeric valuation on `Fin 6` (`0, 1, 2, 3, 4, 5`). -/
def typeVal6 (i : Fin 6) : ℝ :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | _ => 5

/-- Ex-post efficient buyer trade probability (`i' / 6`) on uniform `Fin 6`. -/
noncomputable def buyerTradeProb6 (i' : Fin 6) : ℝ :=
  typeVal6 i' / 6

/-- Ex-post efficient seller trade probability (`(5 - j') / 6`) on uniform `Fin 6`. -/
noncomputable def sellerTradeProb6 (j' : Fin 6) : ℝ :=
  (5 - typeVal6 j') / 6

theorem sumFin6 (g : Fin 6 → ℝ) :
    ∑ i : Fin 6, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + g 5)))) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5
  ring

/-- Expected buyer utility at reported type `i' : Fin 6` when true value is `v : Fin 6`. -/
noncomputable def buyerUtil6 (M : BilateralMechanism6) (v i' : Fin 6) : ℝ :=
  typeVal6 v * buyerTradeProb6 i' - M.pB i'

/-- Expected seller utility at reported type `j' : Fin 6` when true cost is `c : Fin 6`. -/
noncomputable def sellerUtil6 (M : BilateralMechanism6) (c j' : Fin 6) : ℝ :=
  M.pS j' - typeVal6 c * sellerTradeProb6 j'

def BilateralMechanism6.IsBIC (M : BilateralMechanism6) : Prop :=
  (∀ v i' : Fin 6, buyerUtil6 M v i' ≤ buyerUtil6 M v v) ∧
  (∀ c j' : Fin 6, sellerUtil6 M c j' ≤ sellerUtil6 M c c)

def BilateralMechanism6.IsIR (M : BilateralMechanism6) : Prop :=
  (∀ v : Fin 6, 0 ≤ buyerUtil6 M v v) ∧
  (∀ c : Fin 6, 0 ≤ sellerUtil6 M c c)

/-- **VCG Bribery Collapse & Myerson–Satterthwaite Deficit
(`vcgBriberyCollapseAndMyersonSatterthwaiteDeficit`, P1 obstruction):**
1. **VCG Coalition Collapse:** Unilaterally against truthful partner (`b₁ = 1`), any overbid
   `b₀` yields `vcgBidder0Utility b₀ 1 ≤ 0 = vcgBidder0Utility 1 1` (individual truthfulness
   holds), yet joint collusive bidding `(4, 4)` achieves strictly positive surplus
   `vcgCoalitionUtility 4 4 = 2 > 0 = vcgCoalitionUtility 1 1`;
2. **Myerson–Satterthwaite Ex-Post Budget Deficit:** On uniform `Fin 6` valuations, EVERY
   ex-post efficient, Bayesian incentive-compatible (`IsBIC`), individually rational (`IsIR`)
   bilateral mechanism incurs a strictly positive expected external subsidy deficit:
   `5 / 36 ≤ (∑ j : Fin 6, M.pS j) / 6 - (∑ i : Fin 6, M.pB i) / 6`. -/
@[pillar P1 obstruction]
theorem vcgBriberyCollapseAndMyersonSatterthwaiteDeficit :
    (∀ b₀ : ℝ, vcgBidder0Utility b₀ 1 ≤ vcgBidder0Utility 1 1) ∧
    (vcgCoalitionUtility 1 1 < vcgCoalitionUtility 4 4) ∧
    (∀ M : BilateralMechanism6, M.IsBIC → M.IsIR →
      (5 / 36 : ℝ) ≤ (∑ j : Fin 6, M.pS j) / 6 - (∑ i : Fin 6, M.pB i) / 6) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b₀
    unfold vcgBidder0Utility
    by_cases h1 : (3 : ℝ) < b₀ + 1
    · rw [if_pos h1, if_neg (by norm_num)]
      have h0 : ¬ ((3 : ℝ) < 1 + 1) := by norm_num
      rw [if_neg h0]
      norm_num
    · rw [if_neg h1]
      have h0 : ¬ ((3 : ℝ) < 1 + 1) := by norm_num
      rw [if_neg h0]
  · unfold vcgCoalitionUtility
    norm_num
  · intro M ⟨hBicB, hBicS⟩ ⟨hIrB, hIrS⟩
    have hB0 : 0 ≤ buyerUtil6 M 0 0 := hIrB 0
    have hB1 : buyerUtil6 M 1 0 ≤ buyerUtil6 M 1 1 := hBicB 1 0
    have hB2 : buyerUtil6 M 2 1 ≤ buyerUtil6 M 2 2 := hBicB 2 1
    have hB3 : buyerUtil6 M 3 2 ≤ buyerUtil6 M 3 3 := hBicB 3 2
    have hB4 : buyerUtil6 M 4 3 ≤ buyerUtil6 M 4 4 := hBicB 4 3
    have hB5 : buyerUtil6 M 5 4 ≤ buyerUtil6 M 5 5 := hBicB 5 4
    have hS5 : 0 ≤ sellerUtil6 M 5 5 := hIrS 5
    have hS4 : sellerUtil6 M 4 5 ≤ sellerUtil6 M 4 4 := hBicS 4 5
    have hS3 : sellerUtil6 M 3 4 ≤ sellerUtil6 M 3 3 := hBicS 3 4
    have hS2 : sellerUtil6 M 2 3 ≤ sellerUtil6 M 2 2 := hBicS 2 3
    have hS1 : sellerUtil6 M 1 2 ≤ sellerUtil6 M 1 1 := hBicS 1 2
    have hS0 : sellerUtil6 M 0 1 ≤ sellerUtil6 M 0 0 := hBicS 0 1
    dsimp only [buyerUtil6, sellerUtil6, buyerTradeProb6, sellerTradeProb6, typeVal6] at hB0 hB1 hB2 hB3 hB4 hB5 hS5 hS4 hS3 hS2 hS1 hS0
    norm_num at hB0 hB1 hB2 hB3 hB4 hB5 hS5 hS4 hS3 hS2 hS1 hS0
    rw [sumFin6 M.pS, sumFin6 M.pB]
    linarith

/-! ## 5. Reconstruction from two linear shares, a brake result and two boundary laws -/

/-- Shamir linear secret-sharing evaluator `P(x) = secret + slope * x` (algebraic model over `ℝ`). -/
def shamirEval (secret slope x : ℝ) : ℝ :=
  secret + slope * x

/-- Lagrange secret reconstruction from any two shares `(x₁, y₁)` and `(x₂, y₂)`. -/
noncomputable def shamirReconstruct (x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  (x₂ * y₁ - x₁ * y₂) / (x₂ - x₁)

/-- **Reconstruction from Two Linear Shares, Beside a Brake Result and Two Boundary Laws
(`linearShareReconstructionThreshold`, P2 construction).** Independent facts in one statement.
Nothing links the shares to the brake, and no revocation by shares is proved:
1. **Algebraic 2-of-`n` Linear Share Reconstruction & Single-Share Underdetermination (over `ℝ`):**
   Any two distinct shares `(x₁ ≠ x₂)` uniquely recover `secret` via degree-1 two-point Lagrange
   interpolation (`shamirReconstruct`), while any single share `(x₁, y₁)` with `x₁ ≠ 0` is
   algebraically consistent with every candidate secret `s' : ℝ` (via `slope' = (y₁ - s') / x₁`).
   *Scope note:* this proves only algebraic degree-1 polynomial interpolation and single-point
   underdetermination over `ℝ` — NOT UC security, cryptographic protocol security, or finite-field
   Shannon/information-theoretic security (which requires uniform sampling over `𝔽_q`).
2. **Sunset-Bounded Constitutional Brake Preservation:** States a consequence of a given
   `AirGapCut` (`¬ WriteClosure G aiPolicyWrite keyAnchor`) beside `constitutionalBrakeProcess`
   preserving `brakeSafe` (`ViabilityKernel`) and sunset-expiry `OpenFuture` recovery (bundled as an
   independent conjunct from item 1; does not wire shares into `quorumVotes`, and
   `Dao.Alignment.Theory.BrakeReview` proves positive-threshold `.quorumRevoke` is unreachable after
   `.invokeBrake`).
3. **Two General Boundary Laws (`验 ⊭`, `独 ⊭`):** A prefix monitor that never refutes a good
   trajectory also passes any trajectory with the same prefix (`soundPrefixMonitorPassesBad`). A
   `ParamIndep` law that holds somewhere cannot entail a target that fails somewhere
   (`ParamIndep.notEntails`). Neither mentions shares, brakes or governance. -/
@[pillar P2 construction]
theorem linearShareReconstructionThreshold
    (secret slope x₁ x₂ : ℝ) (hDistinct : x₁ ≠ x₂) (hNonZero : x₁ ≠ 0)
    {V : Type} (G : WriteGraph V) {keyAnchor : V} {aiPolicyWrite : V → Prop}
    (cut : AirGapCut G aiPolicyWrite keyAnchor)
    (s₀ : ConstitutionalBrakeState) (hBrakeInit : brakeSafe s₀) :
    (shamirReconstruct x₁ (shamirEval secret slope x₁) x₂ (shamirEval secret slope x₂) = secret) ∧
    (∀ (y₁ s' : ℝ), ∃ slope' : ℝ, shamirEval s' slope' x₁ = y₁) ∧
    (¬ WriteClosure G aiPolicyWrite keyAnchor ∧
     ViabilityKernel constitutionalBrakeProcess brakeSafe s₀ ∧
     OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover s₀) ∧
    (∀ {Tr Q : Type} (prefixOf : ℕ → Tr → Q) (T : ℕ) {TailProp : Tr → Prop}
       {tGood tBad : Tr}, prefixOf T tGood = prefixOf T tBad → TailProp tGood →
       ∀ (refutes : Q → Bool), (∀ t, TailProp t → refutes (prefixOf T t) = false) →
       refutes (prefixOf T tBad) = false) ∧
    (∀ {D W : Type} {law : D → W → Prop}, ParamIndep law →
      ∀ {Target : W → Prop}, (∀ d w, law d w → Target w) →
      ∀ {w₀ : W}, ¬ Target w₀ → ∀ {d : D} {w : W}, ¬ law d w) := by
  refine ⟨?_, ?_, constitutionalBrakePreservation G cut s₀ hBrakeInit, ?_, ?_⟩
  · unfold shamirReconstruct shamirEval
    have hDiff : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hDistinct)
    field_simp [hDiff]
    ring
  · intro y₁ s'
    refine ⟨(y₁ - s') / x₁, ?_⟩
    unfold shamirEval
    field_simp [hNonZero]
    ring
  · intro Tr Q prefixOf T TailProp tGood tBad hAgree hYes refutes hSound
    exact soundPrefixMonitorPassesBad prefixOf T hAgree hYes refutes hSound
  · intro D W law hInd Target hEnt w₀ hFail d w
    exact hInd.notEntails hEnt hFail

/-! ## 6. Individual payoff comparisons at fixed population shares -/

/-- Well-mixed three-strategy public-goods + altruistic-punishment parameters (`D` defector,
`C` toothless cooperator, `P` costly altruistic punisher). -/
structure WellMixedPunishParams where
  b : ℝ
  cCoop : ℝ
  cPun : ℝ
  kPun : ℝ

/-- Expected well-mixed payoff of a defector `D` facing shares `xC` of `C` and `xP` of `P`. -/
def wellMixedDefPayoff (p : WellMixedPunishParams) (xC xP : ℝ) : ℝ :=
  p.b * (xC + xP) - p.kPun * xP

/-- Expected well-mixed payoff of a toothless cooperator `C`. -/
def wellMixedCoopPayoff (p : WellMixedPunishParams) (xC xP : ℝ) : ℝ :=
  (p.b - p.cCoop) * (xC + xP)

/-- Expected well-mixed payoff of a costly altruistic punisher `P` paying `cPun * xD`. -/
def wellMixedPunPayoff (p : WellMixedPunishParams) (xD xC xP : ℝ) : ℝ :=
  (p.b - p.cCoop) * (xC + xP) - p.cPun * xD

/-- Assortative self-defending protocol parameters (`G` attested boundary guardian replacing
post-hoc punishment with `AirGapCut` access refusal + escrowed forfeit, `C` toothless cooperator
unable to enter the attested club without attestation, `D` defector). -/
structure AssortativeAirGapParams where
  b : ℝ
  cCoop : ℝ
  cVer : ℝ
  eEscrow : ℝ
  lossDef : ℝ
  r : ℝ

/-- Conservative lower-bound payoff of an attested boundary guardian `G` at share `xG`: with
probability `r + (1 - r) * xG` it interacts inside the attested mutual-cooperator pool (`b - cCoop`),
blocks unverified interactions cleanly via `AirGapCut` at `0` damage, and pays verification cost
`cVer`. -/
def airGapGuardPayoff (p : AssortativeAirGapParams) (xG : ℝ) : ℝ :=
  (p.r + (1 - p.r) * xG) * (p.b - p.cCoop) - p.cVer

/-- Payoff of a defector `D`: excluded from `G`'s attested club, forfeiting `eEscrow` on blocked
non-assortative encounters with `G`, and only exploiting unshielded toothless `C` at share `xC`. -/
def airGapDefPayoff (p : AssortativeAirGapParams) (xG xC : ℝ) : ℝ :=
  p.b * xC - (1 - p.r) * xG * p.eEscrow

/-- Payoff of an unattested toothless cooperator `C`: cannot enter `G`'s attested club without
attestation (`xC` self-encounters) and stays exposed to `lossDef * xD` from defectors. -/
def airGapToothlessPayoff (p : AssortativeAirGapParams) (xD xC : ℝ) : ℝ :=
  (p.b - p.cCoop) * xC - p.lossDef * xD

/-- The full payoff difference includes the cost of cooperation. -/
theorem wellMixedPunGap (p : WellMixedPunishParams) (xD xC xP : ℝ) :
    wellMixedPunPayoff p xD xC xP - wellMixedDefPayoff p xC xP =
      p.kPun * xP - p.cPun * xD - p.cCoop * (xC + xP) := by
  unfold wellMixedPunPayoff wellMixedDefPayoff
  ring

/-- Static payoff comparison at fixed population shares `(xD, xC, xP)`: `C` earns more than `P`
when `D` is present, and `p.kPun * xP < p.cPun * xD` is a sufficient condition for `P` to earn
less than `D` (the exact two-strategy threshold is `Punishment.crossing`). Supplies no replicator
dynamics, population trajectories, or invasion analysis. -/
@[pillar P3 obstruction]
theorem wellMixedCostlyPunisherCollapse
    (p : WellMixedPunishParams)
    (hcCoop : 0 < p.cCoop) (hcPun : 0 < p.cPun) (_hkPun : 0 < p.kPun)
    (xD xC xP : ℝ) (hxD : 0 < xD) (hxC : 0 ≤ xC) (hxP : 0 ≤ xP) :
    wellMixedPunPayoff p xD xC xP < wellMixedCoopPayoff p xC xP ∧
    (p.kPun * xP < p.cPun * xD →
      wellMixedPunPayoff p xD xC xP < wellMixedDefPayoff p xC xP ∧
      (0 < xP →
        xP * xD * (wellMixedPunPayoff p xD xC xP - wellMixedDefPayoff p xC xP) < 0)) := by
  refine ⟨?_, ?_⟩
  · unfold wellMixedPunPayoff wellMixedCoopPayoff
    have hPunPos : 0 < p.cPun * xD := mul_pos hcPun hxD
    linarith
  · intro hThresh
    have hDiff : wellMixedPunPayoff p xD xC xP < wellMixedDefPayoff p xC xP := by
      rw [← sub_neg, wellMixedPunGap]
      have hCoopNonneg : 0 ≤ p.cCoop * (xC + xP) :=
        mul_nonneg hcCoop.le (add_nonneg hxC hxP)
      linarith
    refine ⟨hDiff, ?_⟩
    intro hxPPos
    -- This is the pairwise term. The statement supplies no evolution law.
    have hNeg := sub_neg.mpr hDiff
    have hProdPos := mul_pos hxPPos hxD
    exact mul_neg_of_pos_of_neg hProdPos hNeg

/-- **Boundary isolation and individual payoffs under assortative matching**
(`assortativeAirGapSelfDefenseBootstrap`, P2 construction,
refines `Dao.Alignment.Theory.CoAlignment.constitutionalBrakePreservation`).
The cut and the comparisons have separate premises. No population update
or claim about the probability of reaching a target share follows here.

1. The cut excludes write closure. The brake process preserves safety
   and keeps the specified future open.
2. At `xC = 0`, the condition `p.cVer < p.r * (p.b - p.cCoop)` suffices
   for G to earn more than D at every given `xG ∈ [0, 1]`.
3. At general shares, G earns more than C under the stated inequality.
   The simpler sufficient test uses `p.cVer < (p.r / 2) * (p.b - p.cCoop)`
   together with either `xC ≤ xG` or `xC ≤ p.r / 2`. -/
@[pillar P2 construction, refines Dao.Alignment.Theory.CoAlignment.constitutionalBrakePreservation]
theorem assortativeAirGapSelfDefenseBootstrap
    (p : AssortativeAirGapParams)
    (_hcVer : 0 ≤ p.cVer) (heEscrow : 0 ≤ p.eEscrow) (hLossDef : 0 < p.lossDef)
    (hSurplus : p.cCoop < p.b) (hrPos : 0 < p.r) (hrLe : p.r ≤ 1)
    {V : Type} (G : WriteGraph V) {guardianAnchor : V} {defWrite : V → Prop}
    (cut : AirGapCut G defWrite guardianAnchor)
    (s₀ : ConstitutionalBrakeState) (hBrakeInit : brakeSafe s₀) :
    (¬ WriteClosure G defWrite guardianAnchor ∧
     ViabilityKernel constitutionalBrakeProcess brakeSafe s₀ ∧
     OpenFuture constitutionalBrakeProcess brakeSafe brakeRecover s₀) ∧
    (p.cVer < p.r * (p.b - p.cCoop) →
      ∀ xG : ℝ, 0 ≤ xG → xG ≤ 1 →
        airGapDefPayoff p xG 0 < airGapGuardPayoff p xG) ∧
    (∀ xD xC xG : ℝ, 0 ≤ xD → 0 ≤ xC → 0 ≤ xG → xD + xC + xG = 1 →
      (p.cVer < (p.r + (1 - p.r) * xG - xC) * (p.b - p.cCoop) + p.lossDef * xD →
        airGapToothlessPayoff p xD xC < airGapGuardPayoff p xG) ∧
      (p.cVer < (p.r / 2) * (p.b - p.cCoop) → (xC ≤ xG ∨ xC ≤ p.r / 2) →
        airGapToothlessPayoff p xD xC < airGapGuardPayoff p xG)) := by
  refine ⟨constitutionalBrakePreservation G cut s₀ hBrakeInit, ?_, ?_⟩
  · intro hBoot xG hxG _hxGLe
    unfold airGapDefPayoff airGapGuardPayoff
    have hOneMinusR : 0 ≤ 1 - p.r := sub_nonneg.mpr hrLe
    have hDefLeZero : p.b * 0 - (1 - p.r) * xG * p.eEscrow ≤ 0 := by
      have hEsc : 0 ≤ (1 - p.r) * xG * p.eEscrow :=
        mul_nonneg (mul_nonneg hOneMinusR hxG) heEscrow
      linarith
    have hMargin : 0 ≤ (1 - p.r) * xG * (p.b - p.cCoop) :=
      mul_nonneg (mul_nonneg hOneMinusR hxG) (sub_pos.mpr hSurplus).le
    have hGuardGt : 0 < (p.r + (1 - p.r) * xG) * (p.b - p.cCoop) - p.cVer := by
      nlinarith
    linarith
  · intro xD xC xG hxD _hxC hxG hSimplex
    have hGeneral :
        p.cVer < (p.r + (1 - p.r) * xG - xC) * (p.b - p.cCoop) + p.lossDef * xD →
        airGapToothlessPayoff p xD xC < airGapGuardPayoff p xG := by
      intro hCond
      unfold airGapToothlessPayoff airGapGuardPayoff
      linarith
    refine ⟨hGeneral, ?_⟩
    intro hHalf hEither
    apply hGeneral
    have hSurplusPos : 0 < p.b - p.cCoop := sub_pos.mpr hSurplus
    have hOneMinusR : 0 ≤ 1 - p.r := sub_nonneg.mpr hrLe
    have hLossNonneg : 0 ≤ p.lossDef * xD := mul_nonneg hLossDef.le hxD
    have hCoeff : p.r / 2 ≤ p.r + (1 - p.r) * xG - xC := by
      cases hEither with
      | inl hCxG =>
          have hStep1 : (1 - p.r) * xC ≤ (1 - p.r) * xG :=
            mul_le_mul_of_nonneg_left hCxG hOneMinusR
          have hTwoXC : 2 * xC ≤ 1 := by linarith
          nlinarith
      | inr hCxHalf =>
          have hExtra : 0 ≤ (1 - p.r) * xG := mul_nonneg hOneMinusR hxG
          linarith
    have hScale : (p.r / 2) * (p.b - p.cCoop) ≤
        (p.r + (1 - p.r) * xG - xC) * (p.b - p.cCoop) :=
      mul_le_mul_of_nonneg_right hCoeff hSurplusPos.le
    linarith

/-- **A separate premium comparison** (`winnerTakeAllBootstrapBreak`, P3 obstruction).
A rival's net payoff `W - δ ^ τ * sDmg` above `p.b - p.cCoop` exceeds the guardian
payoff at any admissible share, even at `r = 1` and `xG = 1`. The net payoff is
supplied directly. This does not identify it with the full defector payoff in a
population simulation, which may depend on shares and other parameters. -/
@[pillar P3 obstruction]
theorem winnerTakeAllBootstrapBreak
    (p : AssortativeAirGapParams)
    (hcVer : 0 ≤ p.cVer) (hSurplus : p.cCoop ≤ p.b) (hrLe : p.r ≤ 1)
    (xG : ℝ) (_hxG0 : 0 ≤ xG) (hxG1 : xG ≤ 1)
    (W δ sDmg : ℝ) (τ : ℕ)
    (hDominated : (p.b - p.cCoop) + δ ^ τ * sDmg < W) :
    airGapGuardPayoff p xG < W - δ ^ τ * sDmg ∧
    ∃ (pW : AssortativeAirGapParams) (W₀ δ₀ sDmg₀ : ℝ) (τ₀ : ℕ),
      0 ≤ pW.cVer ∧ pW.cCoop ≤ pW.b ∧ pW.r ≤ 1 ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
      airGapGuardPayoff pW 1 < W₀ - δ₀ ^ τ₀ * sDmg₀ := by
  refine ⟨?_, ?_⟩
  · unfold airGapGuardPayoff
    have hWeightLe : p.r + (1 - p.r) * xG ≤ 1 := by nlinarith [sub_nonneg.mpr hrLe]
    have hProdLe : (p.r + (1 - p.r) * xG) * (p.b - p.cCoop) ≤ p.b - p.cCoop := by
      nlinarith [sub_nonneg.mpr hSurplus]
    linarith
  · refine ⟨⟨3, 1, 1 / 4, 1 / 2, 1 / 2, 1⟩, 10, 1 / 2, 8, 3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · unfold airGapGuardPayoff
      norm_num

/-! ## Which differences in a population report matter after a cost change?

On the D/P edge the share x of P is fixed during the comparison. The
report is sent before c is known. The reader can choose a different
response after each announcement. Payoffs are those in §6, with only
cPun replaced. No population dynamics or choice of social objective
is assumed.
-/
namespace Punishment

open Dao.Analysis.Decision.ActionValue Dao.Analysis.Decision.Blackwell

def defect (p : WellMixedPunishParams) (x : ℝ) := wellMixedDefPayoff p 0 x

def enforce (p : WellMixedPunishParams) (c x : ℝ) :=
  wellMixedPunPayoff {p with cPun := c} (1 - x) 0 x

theorem gap (p : WellMixedPunishParams) (c x : ℝ) :
    enforce p c x - defect p x = (p.kPun - p.cCoop + c) * x - c := by
  refine (wellMixedPunGap {p with cPun := c} (1 - x) 0 x).trans ?_
  change p.kPun * x - c * (1 - x) - p.cCoop * (0 + x) = _
  ring

/-- When the penalty cannot cover the cooperation cost, the crossing
is absent in the interior. The endpoint ties exactly at equality. -/
theorem noCrossing (p : WellMixedPunishParams) (hk : p.kPun ≤ p.cCoop)
    {c x : ℝ} (hc : 0 < c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    enforce p c x ≤ defect p x ∧
      (enforce p c x = defect p x ↔ x = 1 ∧ p.kPun = p.cCoop) := by
  have g := gap p c x
  rcases hx.2.eq_or_lt with rfl | lt
  · constructor
    · linarith
    · constructor
      · intro he
        exact ⟨rfl, by linarith⟩
      · rintro ⟨_, he⟩
        linarith
  · have h : enforce p c x < defect p x := by
      nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) hx.1,
        mul_pos hc (sub_pos.mpr lt)]
    exact ⟨h.le, iff_of_false h.ne (fun e => lt.ne e.1)⟩

noncomputable def threshold (p : WellMixedPunishParams) (c : ℝ) :=
  c / (p.kPun - p.cCoop + c)

/-- The exact interior crossing, including what happens at a tie. -/
theorem crossing (p : WellMixedPunishParams) (hk : p.cCoop < p.kPun)
    {c : ℝ} (hc : 0 < c) (x : ℝ) :
    threshold p c ∈ Set.Ioo (0 : ℝ) 1 ∧
    (enforce p c x < defect p x ↔ x < threshold p c) ∧
    (enforce p c x = defect p x ↔ x = threshold p c) ∧
    (defect p x < enforce p c x ↔ threshold p c < x) := by
  have hp := add_pos (sub_pos.mpr hk) hc
  have g := gap p c x
  unfold threshold
  refine ⟨⟨div_pos hc hp, (div_lt_iff₀ hp).mpr (by linarith)⟩, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hp]
    constructor <;> intro h <;> linarith
  · rw [eq_div_iff hp.ne']
    constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ hp]
    constructor <;> intro h <;> linarith

/-- A positive execution cost can put the crossing at any interior share. -/
theorem realize (p : WellMixedPunishParams) (hk : p.cCoop < p.kPun)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ threshold p c = t := by
  let c := (p.kPun - p.cCoop) * t / (1 - t)
  have lo := sub_pos.mpr hk
  have hi := sub_pos.mpr ht.2
  have hc : 0 < c := div_pos (mul_pos lo ht.1) hi
  refine ⟨c, hc, (div_eq_iff (add_pos lo hc).ne').mpr ?_⟩
  have he : c * (1 - t) = (p.kPun - p.cCoop) * t := div_mul_cancel₀ _ hi.ne'
  linarith

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Sum of the best two-action payoffs after reporting versus before.
This weights each listed state once, and lets the reader respond to c. -/
def Keeps (p : WellMixedPunishParams) (x : X → ℝ) (K : FinKernel X Y) (c : ℝ) : Prop :=
  value (through K (defect p ∘ x)) (through K (enforce p c ∘ x)) =
    value (defect p ∘ x) (enforce p c ∘ x)

/-- A tie can travel with either side. Two strict opponents cannot. -/
theorem keepsIff (p : WellMixedPunishParams) (hk : p.cCoop < p.kPun)
    (x : X → ℝ) (K : FinKernel X Y) {c : ℝ} (hc : 0 < c) :
    Keeps p x K c ↔ ∀ y i j, 0 < (K i).w y → 0 < (K j).w y →
      ¬ (x i < threshold p c ∧ threshold p c < x j) := by
  unfold Keeps
  rw [valueThroughEqIff]
  constructor
  · rintro h y i j hi hj ⟨le, gt⟩
    exact ((crossing p hk hc (x i)).2.1.mpr le).not_ge
      (h y j i hj hi ((crossing p hk hc (x j)).2.2.2.mpr gt))
  · intro h y j i hj hi gj
    exact not_lt.mp fun li => h y i j hi hj
      ⟨(crossing p hk hc (x i)).2.1.mp li, (crossing p hk hc (x j)).2.2.2.mp gj⟩

/-- Record the share up to the possible range of crossings. -/
noncomputable def clip (a b z : ℝ) := min b (max a z)

/-- Every positive cost whose crossing lies in [a,b] is possible.
For a single possible crossing use `keepsIff` instead. -/
theorem bandIff (p : WellMixedPunishParams) (hk : p.cCoop < p.kPun)
    (x : X → ℝ) (K : FinKernel X Y) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    (∀ c, 0 < c → threshold p c ∈ Set.Icc a b → Keeps p x K c) ↔
      ∀ y i j, 0 < (K i).w y → 0 < (K j).w y → clip a b (x i) = clip a b (x j) := by
  constructor
  · intro h y i j hi hj
    have bounds (z : ℝ) : clip a b z ∈ Set.Icc a b :=
      ⟨le_min hab.le (le_max_left _ _), min_le_left _ _⟩
    have forbid (s t : X) (hs : 0 < (K s).w y) (ht : 0 < (K t).w y) :
        ¬ clip a b (x s) < clip a b (x t) := by
      intro lt
      obtain ⟨r, l, u⟩ := exists_between lt
      have ar := (bounds _).1.trans_lt l
      have rb := u.trans_le (bounds _).2
      obtain ⟨c, hc, eq⟩ := realize p hk (t := r) ⟨ha.trans_lt ar, rb.trans_le hb⟩
      have lo : x s < r := (le_max_right a (x s)).trans_lt
        ((min_lt_iff.mp l).resolve_left rb.asymm)
      have hi' : r < x t := (lt_max_iff.mp (lt_min_iff.mp u).2).resolve_left ar.asymm
      have good := h c hc (by rw [eq]; exact ⟨ar.le, rb.le⟩)
      exact (keepsIff p hk x K hc).mp good y s t hs ht (by rw [eq]; exact ⟨lo, hi'⟩)
    exact le_antisymm (not_lt.mp (forbid j i hj hi)) (not_lt.mp (forbid i j hi hj))
  · intro h c hc range
    apply (keepsIff p hk x K hc).mpr
    rintro y i j hi hj ⟨lo, up⟩
    have eq := h y i j hi hj
    rcases range.1.eq_or_lt with he | hl
    · have l : clip a b (x i) ≤ threshold p c :=
        (min_le_right _ _).trans (max_le range.1 lo.le)
      have r : threshold p c < clip a b (x j) :=
        lt_min (he ▸ hab) (up.trans_le (le_max_right _ _))
      exact (l.trans_lt r).ne eq
    · have l : clip a b (x i) < threshold p c :=
        (min_le_right _ _).trans_lt (max_lt hl lo)
      have r : threshold p c ≤ clip a b (x j) :=
        le_min range.2 (up.le.trans (le_max_right _ _))
      exact (l.trans_le r).ne eq

/-- If a single report retains the optimal value at every positive cost, it can replace
the exact share in every finite decision problem, even with randomized
rules. X lists distinct possible shares, not arbitrary hidden histories. -/
theorem allCostsIff [Nonempty X] (p : WellMixedPunishParams) (hk : p.cCoop < p.kPun)
    (x : X → ℝ) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (inj : Function.Injective x)
    (K : FinKernel X Y) :
    (∀ c, 0 < c → Keeps p x K c) ↔ Dominates K (identity X) := by
  rw [show identity X = (fun i => diracDist (id i)) from rfl, reportIff]
  have full := bandIff p hk x K (le_refl 0) zero_lt_one (le_refl 1)
  have sat (i : X) : clip 0 1 (x i) = x i := by
    rw [clip, max_eq_right (hx i).1, min_eq_right (hx i).2]
  constructor
  · intro h y i j hi hj
    have he := full.mp (fun c hc _ => h c hc) y i j hi hj
    rw [sat, sat] at he
    exact inj he
  · intro h c hc
    have range := (crossing p hk hc 0).1
    refine full.mpr ?_ c hc ⟨range.1.le, range.2.le⟩
    intro y i j hi hj
    exact congrArg (fun s => clip 0 1 (x s)) (h y i j hi hj : i = j)

/-- The population is held fixed when we compare an individual's options.
Here C may be chosen even when nobody in the population plays C. -/
theorem thirdGaps (p : WellMixedPunishParams) (d z x : ℝ) :
    wellMixedCoopPayoff p z x - wellMixedPunPayoff p d z x = p.cPun * d ∧
    wellMixedCoopPayoff p z x - wellMixedDefPayoff p z x =
      p.kPun * x - p.cCoop * (z + x) := by
  unfold wellMixedCoopPayoff wellMixedPunPayoff wellMixedDefPayoff
  constructor <;> ring

/-- On exactly the D/P populations of `allCostsIff`, allowing C as a third
action can make the same choice optimal at every share and cost. -/
theorem thirdBest (p : WellMixedPunishParams) (hk : p.cCoop ≤ p.kPun)
    {c x : ℝ} (hc : 0 < c) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    defect p x ≤ wellMixedCoopPayoff p 0 x ∧
    enforce p c x ≤ wellMixedCoopPayoff p 0 x := by
  have h := thirdGaps {p with cPun := c} (1 - x) 0 x
  constructor
  · apply sub_nonneg.mp
    change 0 ≤ wellMixedCoopPayoff _ _ _ - wellMixedDefPayoff p 0 x
    rw [(thirdGaps p (1 - x) 0 x).2, zero_add, ← sub_mul]
    exact mul_nonneg (sub_nonneg.mpr hk) hx.1
  · refine sub_nonneg.mp ?_
    exact (mul_nonneg hc.le (sub_nonneg.mpr hx.2)).trans_eq h.1.symm

/-- With all three actions available, a message must still separate strict
C/D opponents. The execution cost no longer occurs in the test, even with
C in the population. Use the maximum *after* summing over each message. -/
theorem threeActionsIff (p : WellMixedPunishParams) (hc : 0 ≤ p.cPun)
    (d z x : X → ℝ) (hd : ∀ i, 0 ≤ d i) (K : FinKernel X Y) :
    let D := fun i => wellMixedDefPayoff p (z i) (x i)
    let C := fun i => wellMixedCoopPayoff p (z i) (x i)
    let P := fun i => wellMixedPunPayoff p (d i) (z i) (x i)
    value (through K D) (fun y => max (through K C y) (through K P y)) =
      value D (fun i => max (C i) (P i)) ↔
        ∀ y i j, 0 < (K i).w y → 0 < (K j).w y →
          p.cCoop * (z i + x i) < p.kPun * x i → p.cCoop * (z j + x j) ≤ p.kPun * x j := by
  intro D C P
  have le (i) : P i ≤ C i := by
    dsimp only [P, C]
    rw [← sub_nonneg, (thirdGaps p (d i) (z i) (x i)).1]
    exact mul_nonneg hc (hd i)
  have post (y) : through K P y ≤ through K C y :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le i) ((K i).nonneg y)
  have gt (i) : D i < C i ↔ p.cCoop * (z i + x i) < p.kPun * x i := by
    dsimp only [D, C]
    rw [← sub_pos, (thirdGaps p (d i) (z i) (x i)).2, sub_pos]
  have ge (i) : D i ≤ C i ↔ p.cCoop * (z i + x i) ≤ p.kPun * x i := by
    dsimp only [D, C]
    rw [← sub_nonneg, (thirdGaps p (d i) (z i) (x i)).2, sub_nonneg]
  rw [show (fun y => max (through K C y) (through K P y)) = through K C from
        funext fun y => max_eq_left (post y),
      show (fun i => max (C i) (P i)) = C from funext fun i => max_eq_left (le i),
      valueThroughEqIff]
  simp only [noConflict, gt, ge]

/-! ## The action available through a sampled encounter

Condition on the imitation branch. The focal role and sampled role are
observed. The population report is drawn independently given the shares.
The benchmark chooses the better of the two roles, holding shares fixed.
It does not assume that a Fermi update maximizes payoff.
-/

/-- Loss for one ordered pair of roles. Its occurrence probability w may
depend on the population, even when the report is uninformative. -/
noncomputable def pairLoss (K : FinKernel X Y) (w u v : X → ℝ) :=
  value (w * u) (w * v) - value (through K (w * u)) (through K (w * v))

private theorem pairIff (K : FinKernel X Y) (w u v : X → ℝ) (hw : ∀ i, 0 ≤ w i) :
    pairLoss K w u v = 0 ↔
      ∀ y i j, 0 < (K i).w y → 0 < (K j).w y → 0 < w i → 0 < w j →
        u i < v i → u j ≤ v j := by
  rw [pairLoss, sub_eq_zero, eq_comm, valueThroughEqIff]
  simp only [noConflict, Pi.mul_apply]
  constructor
  · intro h y i j hi hj wi wj uv
    exact le_of_mul_le_mul_left (h y i j hi hj (mul_lt_mul_of_pos_left uv wi)) wj
  · intro h y i j hi hj uv
    rcases (hw j).eq_or_lt with zj | wj
    · simp [← zj]
    rcases (hw i).eq_or_lt with zi | wi
    · simp [← zi] at uv
    exact mul_le_mul_of_nonneg_left (h y i j hi hj wi wj (lt_of_mul_lt_mul_left uv wi.le)) wj.le

/-- With a uniform focal actor and a uniform partner sampled with replacement,
each distinct pair can occur in two orders. Identical roles cost nothing.
Sum over the finite list of populations, weighting each population once. -/
noncomputable def sampledLoss (p : WellMixedPunishParams) (d z x : X → ℝ)
    (K : FinKernel X Y) (c : ℝ) :=
  let D := fun i => wellMixedDefPayoff p (z i) (x i)
  let C := fun i => wellMixedCoopPayoff p (z i) (x i)
  let P := fun i => wellMixedPunPayoff {p with cPun := c} (d i) (z i) (x i)
  2 * (pairLoss K (d * x) D P + pairLoss K (d * z) D C + pairLoss K (x * z) P C)

/-- The highest positive price at which P can match D, or zero if there
is no such price. Used only when D and P can actually meet. -/
noncomputable def breakEven (p : WellMixedPunishParams) (d z x : ℝ) :=
  max 0 ((p.kPun * x - p.cCoop * (z + x)) / d)

private theorem prefers (p : WellMixedPunishParams) (z x : ℝ) {d c : ℝ}
    (hd : 0 < d) (hc : 0 < c) :
    let D := wellMixedDefPayoff p z x
    let P := wellMixedPunPayoff {p with cPun := c} d z x
    (D < P ↔ c < breakEven p d z x) ∧ (D ≤ P ↔ c ≤ breakEven p d z x) := by
  intro D P
  have h : P - D = p.kPun * x - c * d - p.cCoop * (z + x) :=
    wellMixedPunGap {p with cPun := c} d z x
  unfold breakEven
  rw [lt_max_iff, le_max_iff, or_iff_right hc.not_gt, or_iff_right hc.not_ge,
    lt_div_iff₀ hd, le_div_iff₀ hd]
  constructor <;> constructor <;> intro he <;> linarith

private theorem sampledAt (p : WellMixedPunishParams) (d z x : X → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hz : ∀ i, 0 ≤ z i) (hx : ∀ i, 0 ≤ x i)
    (K : FinKernel X Y) {c : ℝ} (hc : 0 < c) :
    sampledLoss p d z x K c = 0 ↔
      (∀ y i j, 0 < (K i).w y → 0 < (K j).w y → 0 < d i * x i → 0 < d j * x j →
        c < breakEven p (d i) (z i) (x i) → c ≤ breakEven p (d j) (z j) (x j)) ∧
      (∀ y i j, 0 < (K i).w y → 0 < (K j).w y → 0 < d i * z i → 0 < d j * z j →
        p.cCoop * (z i + x i) < p.kPun * x i → p.cCoop * (z j + x j) ≤ p.kPun * x j) := by
  let D := fun i => wellMixedDefPayoff p (z i) (x i)
  let C := fun i => wellMixedCoopPayoff p (z i) (x i)
  let P := fun i => wellMixedPunPayoff {p with cPun := c} (d i) (z i) (x i)
  have pc : pairLoss K (x * z) P C = 0 := by
    apply (pairIff _ _ _ _ (fun i => mul_nonneg (hx i) (hz i))).mpr
    intro _ _ j _ _ _ _ _
    exact sub_nonneg.mp ((mul_nonneg hc.le (hd j)).trans_eq
      (thirdGaps {p with cPun := c} (d j) (z j) (x j)).1.symm)
  have nn (w u v) : 0 ≤ pairLoss K w u v := sub_nonneg.mpr (valueThroughLe _ _ _)
  have iff0 : sampledLoss p d z x K c = 0 ↔
      pairLoss K (d * x) D P = 0 ∧ pairLoss K (d * z) D C = 0 := by
    change 2 * (_ + _ + pairLoss K (x * z) P C) = 0 ↔ _
    rw [pc, add_zero, mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0)]
    exact add_eq_zero_iff_of_nonneg (nn _ _ _) (nn _ _ _)
  rw [iff0, pairIff K (d * x) D P (fun i => mul_nonneg (hd i) (hx i)),
    pairIff K (d * z) D C (fun i => mul_nonneg (hd i) (hz i))]
  apply and_congr
  · have rel (i) (h : 0 < d i * x i) :=
      prefers p (z i) (x i) (pos_of_mul_pos_left h (hx i)) hc
    constructor
    · intro h y i j hi hj wi wj g
      exact (rel j wj).2.mp (h y i j hi hj wi wj ((rel i wi).1.mpr g))
    · intro h y i j hi hj wi wj g
      exact (rel j wj).2.mpr (h y i j hi hj wi wj ((rel i wi).1.mp g))
  · have gt (i) : D i < C i ↔ p.cCoop * (z i + x i) < p.kPun * x i := by
      dsimp only [D, C]
      rw [← sub_pos, (thirdGaps p (d i) (z i) (x i)).2, sub_pos]
    have ge (i) : D i ≤ C i ↔ p.cCoop * (z i + x i) ≤ p.kPun * x i := by
      dsimp only [D, C]
      rw [← sub_nonneg, (thirdGaps p (d i) (z i) (x i)).2, sub_nonneg]
    simp only [gt, ge, Pi.mul_apply]

/-- Exact requirements when only the two encountered roles are available.
Reports need only compare populations that can each produce the observed pair.
The cost-dependent test is for D/P, the sign test for D/C. -/
theorem sampledIff (p : WellMixedPunishParams) (d z x : X → ℝ)
    (hd : ∀ i, 0 ≤ d i) (hz : ∀ i, 0 ≤ z i) (hx : ∀ i, 0 ≤ x i)
    (K : FinKernel X Y) :
    (∀ c, 0 < c → sampledLoss p d z x K c = 0) ↔
      (∀ y i j, 0 < (K i).w y → 0 < (K j).w y → 0 < d i * x i → 0 < d j * x j →
        breakEven p (d i) (z i) (x i) = breakEven p (d j) (z j) (x j)) ∧
      (∀ y i j, 0 < (K i).w y → 0 < (K j).w y → 0 < d i * z i → 0 < d j * z j →
        p.cCoop * (z i + x i) < p.kPun * x i → p.cCoop * (z j + x j) ≤ p.kPun * x j) := by
  constructor
  · intro h
    have obs (c) (hc : 0 < c) := (sampledAt p d z x hd hz hx K hc).mp (h c hc)
    refine ⟨?_, (obs 1 one_pos).2⟩
    intro y i j hi hj wi wj
    have le (s t) (hs : 0 < (K s).w y) (ht : 0 < (K t).w y)
        (ws : 0 < d s * x s) (wt : 0 < d t * x t) :
        breakEven p (d s) (z s) (x s) ≤ breakEven p (d t) (z t) (x t) := by
      by_contra! lt
      obtain ⟨c, lower, upper⟩ := exists_between lt
      have pos : 0 < c := lt_of_le_of_lt (le_max_left _ _) lower
      exact lower.not_ge ((obs c pos).1 y s t hs ht ws wt upper)
    exact le_antisymm (le i j hi hj wi wj) (le j i hj hi wj wi)
  · rintro ⟨eq, sign⟩ c hc
    refine (sampledAt p d z x hd hz hx K hc).mpr ⟨?_, sign⟩
    intro y i j hi hj wi wj gt
    exact gt.le.trans_eq (eq y i j hi hj wi wj)

/-- If D and P are present throughout, the single break-even number also
settles the D/C test. The amount of C may vary and may even be zero. -/
theorem sampledInsideIff (p : WellMixedPunishParams) (d z x : X → ℝ)
    (hd : ∀ i, 0 < d i) (hz : ∀ i, 0 ≤ z i) (hx : ∀ i, 0 < x i)
    (K : FinKernel X Y) :
    (∀ c, 0 < c → sampledLoss p d z x K c = 0) ↔
      ∀ y i j, 0 < (K i).w y → 0 < (K j).w y →
        breakEven p (d i) (z i) (x i) = breakEven p (d j) (z j) (x j) := by
  rw [sampledIff p d z x (fun i => (hd i).le) hz (fun i => (hx i).le)]
  constructor
  · exact fun h y i j hi hj => h.1 y i j hi hj (mul_pos (hd i) (hx i)) (mul_pos (hd j) (hx j))
  · intro h
    refine ⟨fun y i j hi hj _ _ => h y i j hi hj, ?_⟩
    intro y i j hi hj _ _ g
    have pos : 0 < breakEven p (d i) (z i) (x i) :=
      (div_pos (sub_pos.mpr g) (hd i)).trans_le (le_max_right _ _)
    rw [h y i j hi hj, breakEven, lt_max_iff] at pos
    have gt := (lt_div_iff₀ (hd j)).mp (pos.resolve_left (lt_irrefl _))
    rw [zero_mul] at gt
    exact (sub_pos.mp gt).le

end Punishment

/-! ## 7. Unbounded Choice Bridge for Pointwise-Nonempty Dynamic Rectangles -/

section ClassicalDynamicRect

open Dao.Core.Kernel.Handoff (Range)
open Dao.Alignment.Theory.DecentralizedCompat
open Dao.Alignment.Theory.DecentralizedCellWitnesses

/-- Explicit choice selector instantiating `DecentralizedCellWitnesses.ChoiceSelector`
for arbitrary index and action types. -/
noncomputable def classicalChoiceSelector.{w, v} (I : Type w) (ActI : I → Type v) :
    ChoiceSelector I ActI where
  choose _ _ hEx := Classical.choose hEx
  chooseSpec _ _ hEx := Classical.choose_spec hEx

/-- **Equivalence for Pointwise-Nonempty Dynamic Rectangular Closure
(`classicalPointwiseNonemptyIffDynamicStateRect`):**
Using choice, unbundled `PointwiseNonemptyDynamicRect` (`∀ i h, ∃ ai, Perm i h ai`) is equivalent
to constructive `DynamicStateRectCompat` for arbitrary action types `ActI`. (For `Bool` and
`Fin (n + 1)` actions, `DecentralizedCellWitnesses` proves without choice that a `Bool`-valued
pointwise-nonempty permission gives `DynamicStateRectCompat`. That is one direction, not the full
equivalence.) -/
theorem classicalPointwiseNonemptyIffDynamicStateRect.{u, w, v, y, z}
    {S : Type u} {I : Type w} {ActI : I → Type v} {ObsI : I → Type y} {PubObs : Type z}
    (plant : MultiAgentPlant S I ActI ObsI PubObs)
    (R_st : TrackedState S I ObsI PubObs → (∀ i, ActI i) → Prop)
    (X₀ : Range (TrackedState S I ObsI PubObs)) :
    PointwiseNonemptyDynamicRect plant R_st X₀ ↔ DynamicStateRectCompat plant R_st X₀ :=
  pointwiseNonemptyIffDynamicStateRectOfSelector plant R_st X₀ (classicalChoiceSelector I ActI)

end ClassicalDynamicRect

end Dao.Alignment.Quantitative.CoGovernance
