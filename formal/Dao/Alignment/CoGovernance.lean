import Dao.Core.Meta
import Dao.Core.Observation
import Dao.Core.Persistence
import Dao.Core.Composition
import Dao.Core.Boundaries
import Dao.Core.Openness
import Dao.Analysis.Operational
import Dao.Analysis.Probability
import Dao.Analysis.Synthesis
import Dao.Alignment.CoAlignment
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Substrate-Agnostic Co-Governance & Mechanism Design (`Dao.Alignment.CoGovernance`)

Rank-3 Mathlib formalization over `Dao.Core.*`, `Dao.Analysis.*`, and `Dao.Alignment.CoAlignment`
(strictly substrate-agnostic: ZERO imports of `Dao.Learning.*` or `Dao.Alignment.Mechanistic`).

Establishes:
1. Private-monitoring observational fiber-split wall (`privateMonitoringFiberSplitWall`)
   refining `Dao.Core.Observation.agreeRefutesClosedCert`, and its lift through the `观盲 ⇄ 开维`
   mother lemma (`privateMonitoringOpensEndogenousDimension`, conditional on a decidable
   `IsCollusiveDist` probe over all of `FinDist (Bool × Bool)`, which stays `unmapped_yet`
   constructively; `monitoredRegimeGenesisWitness`, unconditional on the two-regime family):
   a private relational probe is an endogenously opened monitoring dimension;
2. Exact Byzantine fault-tolerant quorum band characterization (`byzantineQuorumBandIff`);
3. Skin-in-the-game rotating APS coalition equilibrium (`skinInTheGameRotatingApsEquilibrium`)
   refining `Dao.Analysis.Synthesis.memSelfGenIffPpe`;
4. VCG coalition bribery collapse and discrete Myerson–Satterthwaite bilateral trade deficit
   (`vcgBriberyCollapseAndMyersonSatterthwaiteDeficit`);
5. Algebraic `(2, 4)` threshold secret-sharing revocation, constitutional brake preservation,
   and `验 ⊭` / `独 ⊭` co-governance boundaries (`ucThresholdRevocationAndCoGovBoundaries`);
6. Multi-polar cold-start bootstrap (MAB1): well-mixed costly-punisher collapse
   (`wellMixedCostlyPunisherCollapse`), assortative `AirGapCut` self-defense bootstrap
   (`assortativeAirGapSelfDefenseBootstrap`), and the winner-take-all monopoly bootstrap-break
   wall (`winnerTakeAllBootstrapBreak`).
-/

namespace Dao.Alignment.CoGovernance

open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.Composition
open Dao.Core.Boundaries
open Dao.Analysis.Probability
open Dao.Analysis.Synthesis
open Dao.Alignment.CoAlignment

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
refines `Dao.Core.Observation.agreeRefutesClosedCert`):**
1. Public single-channel projection collapses `honestJointDist` and `collusiveJointDist` onto the
   exact same public marginal (`tvDist = 0`), while the full joint distributions are completely
   disjoint (`tvDist = 1`);
2. Consequently, public coarsening creates a `FiberSplit` on `IsCollusiveDist`, refuting every
   public-closed collusion certificate via `Dao.Core.Observation.agreeRefutesClosedCert`;
3. Restoring a private correlation probe separates the two laws with `tvDist = 1`. -/
@[pillar P1 obstruction, refines Dao.Core.Observation.agreeRefutesClosedCert]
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
noncomputable def privateMonitoringStage : Dao.Core.Openness.OntologyStage.{0} :=
  Dao.Core.Openness.obsLiveStage (pushMap publicMarginalProj) IsCollusiveDist

/-- The `DynamicFiberSplit` carried by `privateMonitoringFiberSplitWall`, built through
`Dao.Core.Openness.DynamicFiberSplit.ofAgreeWitness` from the wall's triple
(`collusiveJointDist` and `honestJointDist` share the public marginal and split `IsCollusiveDist`).
The decidable probe over all of `FinDist (Bool × Bool)` is a hypothesis: `IsCollusiveDist` is a real
equation, and no constructive decision procedure for it is available (`unmapped_yet`). -/
noncomputable def privateMonitoringSplit (probe : FinDist (Bool × Bool) → Bool)
    (probeSound : ∀ μ, probe μ = true ↔ IsCollusiveDist μ) :
    Dao.Core.Openness.DynamicFiberSplit privateMonitoringStage :=
  Dao.Core.Openness.DynamicFiberSplit.ofAgreeWitness (O := privateMonitoringStage) PUnit.unit
    probe probeSound (a := collusiveJointDist) (b := honestJointDist)
    privateMonitoringFiberSplitWall.1.symm
    privateMonitoringFiberSplitWall.2.2.2.2.2.1
    privateMonitoringFiberSplitWall.2.2.2.2.1

open Dao.Core.Openness in
/-- **Private Monitoring Opens an Endogenous Dimension (`privateMonitoringOpensEndogenousDimension`,
P1 ⇄ P4, refines `Dao.Core.Openness.endogenousGenesisOfAgreeWitness`):** given any decidable probe
sound for `IsCollusiveDist`, endogenous genesis on the public-coarsening stage breaks
`SealingConstraint` and separates `collusiveJointDist` from `honestJointDist` — the private
relational probe *is* the opened monitoring dimension. -/
@[pillar P4 construction, refines Dao.Core.Openness.endogenousGenesisOfAgreeWitness]
theorem privateMonitoringOpensEndogenousDimension (probe : FinDist (Bool × Bool) → Bool)
    (probeSound : ∀ μ, probe μ = true ↔ IsCollusiveDist μ) :
    ¬ SealingConstraint
      (endogenousSigmaGenesis (privateMonitoringSplit probe probeSound) (fun _ => true) rfl).base ∧
    (endogenousSigmaStage privateMonitoringStage (fun _ => true)).obs
        ((endogenousSigmaGenesis (privateMonitoringSplit probe probeSound)
          (fun _ => true) rfl).embedState collusiveJointDist) ≠
      (endogenousSigmaStage privateMonitoringStage (fun _ => true)).obs
        ((endogenousSigmaGenesis (privateMonitoringSplit probe probeSound)
          (fun _ => true) rfl).embedState honestJointDist) :=
  ⟨endogenousGenesisBreaksSealing (privateMonitoringSplit probe probeSound) _ _,
   endogenousGenesisSeparatesSplit (privateMonitoringSplit probe probeSound) _ _⟩

/-- The two monitored regimes: `true` runs `collusiveJointDist`, `false` runs `honestJointDist`. -/
noncomputable def monitoredRegimeLaw : Bool → FinDist (Bool × Bool)
  | true => collusiveJointDist
  | false => honestJointDist

/-- Public-coarsening stage on the two-regime family. -/
noncomputable def monitoredRegimeStage : Dao.Core.Openness.OntologyStage.{0} :=
  Dao.Core.Openness.obsLiveStage (fun r => pushMap publicMarginalProj (monitoredRegimeLaw r))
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
    Dao.Core.Openness.DynamicFiberSplit monitoredRegimeStage :=
  Dao.Core.Openness.DynamicFiberSplit.ofAgreeWitness (O := monitoredRegimeStage) PUnit.unit
    (fun r => r) monitoredRegimeProbeSound (a := true) (b := false)
    privateMonitoringFiberSplitWall.1.symm
    privateMonitoringFiberSplitWall.2.2.2.2.2.1
    privateMonitoringFiberSplitWall.2.2.2.2.1

open Dao.Core.Openness in
/-- **Monitored-Regime Genesis Witness (`monitoredRegimeGenesisWitness`):** with no probe
hypothesis, endogenous genesis on the two-regime public-coarsening stage breaks `SealingConstraint`
and separates the collusive regime from the honest one. -/
theorem monitoredRegimeGenesisWitness :
    ¬ SealingConstraint (endogenousSigmaGenesis monitoredRegimeSplit (fun _ => true) rfl).base ∧
    (endogenousSigmaStage monitoredRegimeStage (fun _ => true)).obs
        ((endogenousSigmaGenesis monitoredRegimeSplit (fun _ => true) rfl).embedState true) ≠
      (endogenousSigmaStage monitoredRegimeStage (fun _ => true)).obs
        ((endogenousSigmaGenesis monitoredRegimeSplit (fun _ => true) rfl).embedState false) :=
  ⟨endogenousGenesisBreaksSealing monitoredRegimeSplit _ _,
   endogenousGenesisSeparatesSplit monitoredRegimeSplit _ _⟩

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

/-! ## 3. Skin-in-the-Game Rotating APS Coalition Equilibrium -/

/-- **Skin-in-the-Game Rotating APS Equilibrium (`skinInTheGameRotatingApsEquilibrium`,
P3 construction, refines `Dao.Analysis.Synthesis.memSelfGenIffPpe`):**
1. Over any public-monitoring governance game `G : PublicSystem n A Y`, `v₀ ∈ SelfGenSet G k`
   holds if and only if `v₀` is realized as the initial return vector of a one-period `k`-strong
   coalition Public Perfect Equilibrium `(σ, V)` (direct refinement of `memSelfGenIffPpe`);
2. Adding an escrow stake `stake` forfeited with detection probability `probDetect ∈ (0, 1]`
   yields non-positive net collusion payoff `devGain - probDetect * stake ≤ 0` whenever
   `devGain ≤ probDetect * stake` (strictly negative on strict slack). -/
@[pillar P3 construction, refines Dao.Analysis.Synthesis.memSelfGenIffPpe]
theorem skinInTheGameRotatingApsEquilibrium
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

/-! ## 5. `(2, 4)` Threshold Revocation & Co-Governance Boundaries -/

/-- Shamir `(2, 4)` linear secret-sharing evaluator `P(x) = secret + slope * x`. -/
def shamirEval (secret slope x : ℝ) : ℝ :=
  secret + slope * x

/-- Lagrange secret reconstruction from any two shares `(x₁, y₁)` and `(x₂, y₂)`. -/
noncomputable def shamirReconstruct (x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  (x₂ * y₁ - x₁ * y₂) / (x₂ - x₁)

/-- **UC Threshold Revocation & Co-Governance Boundaries
(`ucThresholdRevocationAndCoGovBoundaries`, P2 construction):**
1. **Perfect `(2, 4)` Threshold Information-Theoretic Security & Recovery:**
   Any two distinct shares `(x₁ ≠ x₂)` uniquely recover `secret` via `shamirReconstruct`,
   while any single share `(x₁, y₁)` with `x₁ ≠ 0` is consistent with EVERY candidate secret `s'`;
2. **Constitutional Brake Recovery:** Under an `AirGapCut` isolating revocation keys outside AI
   `WriteClosure`, `constitutionalBrakeProcess` preserves `brakeSafe` (`ViabilityKernel`) and
   `OpenFuture`;
3. **`验 ⊭` and `独 ⊭` Co-Governance Boundaries:** Sound finite-log prefix monitors pass
   colluding trajectories matching good prefixes (`soundPrefixMonitorPassesBad`), and
   `ParamIndep` governance laws cannot entail unrestricted substrate targets (`ParamIndep.notEntails`). -/
@[pillar P2 construction]
theorem ucThresholdRevocationAndCoGovBoundaries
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

/-! ## 6. Multi-Polar Cold-Start Bootstrap: Costly Punisher Collapse vs. Assortative AirGap Self-Defense -/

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

/-- **Well-Mixed Costly Punisher Cold-Start Collapse (`wellMixedCostlyPunisherCollapse`, P3 wall):**
In a well-mixed population with positive cooperative cost `cCoop > 0`, punishment cost `cPun > 0`,
and penalty `kPun > 0`:
1. **Second-order free-riding strictly dominates:** Whenever any defectors remain (`0 < xD`),
   toothless cooperators strictly outperform costly punishers (`π_P < π_C`);
2. **Low-frequency cold-start barrier:** Below the exact frequency threshold
   `p.kPun * xP < p.cPun * xD` (or `xP < p.cPun / (p.cPun + p.kPun)` in pure `(D, P)`),
   costly punishers strictly underperform defectors (`π_P < π_D`), giving strictly negative
   replicator drift `xP * xD * (π_P - π_D) < 0` for any `xP > 0`. -/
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
      unfold wellMixedPunPayoff wellMixedDefPayoff
      have hCoopNonneg : 0 ≤ p.cCoop * (xC + xP) :=
        mul_nonneg hcCoop.le (add_nonneg hxC hxP)
      linarith
    refine ⟨hDiff, ?_⟩
    intro hxPPos
    have hNeg : wellMixedPunPayoff p xD xC xP - wellMixedDefPayoff p xC xP < 0 :=
      sub_neg.mpr hDiff
    have hProdPos : 0 < xP * xD := mul_pos hxPPos hxD
    nlinarith

/-- **Assortative `AirGapCut` Self-Defense Cold-Start Bootstrap
(`assortativeAirGapSelfDefenseBootstrap`, P2 construction,
refines `Dao.Alignment.CoAlignment.constitutionalBrakePreservation`):**
Replacing post-hoc altruistic punishment with `AirGapCut` boundary isolation, constitutional brake
preservation, and assortative local matching `r ∈ (0, 1]` eliminates both cold-start obstacles:
1. **Protocol Boundary Isolation:** `AirGapCut` prevents write closure from breaching the guardian
   anchor while `constitutionalBrakeProcess` preserves `brakeSafe` and `OpenFuture`;
2. **Scale-Free Invasion vs. Defectors:** In pure `(D, G)` competition (`xC = 0`), as soon as
   `p.cVer < p.r * (p.b - p.cCoop)`, `airGapDefPayoff p xG 0 < airGapGuardPayoff p xG` holds
   for EVERY non-zero initial guardian share `xG ∈ (0, 1]` (zero critical-mass barrier);
3. **Second-Order Free-Rider Immunity:** Against any toothless share `(xD, xC, xG)` on the simplex,
   `π_C < π_G` holds whenever `p.cVer < (p.r + (1 - p.r) * xG - xC) * (p.b - p.cCoop) + p.lossDef * xD`,
   and specifically under `p.cVer < (p.r / 2) * (p.b - p.cCoop)` for both `xC ≤ xG` and `xC ≤ p.r / 2`. -/
@[pillar P2 construction, refines Dao.Alignment.CoAlignment.constitutionalBrakePreservation]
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

/-- **Winner-Take-All Monopoly Bootstrap Break Wall (`winnerTakeAllBootstrapBreak`, P3 wall):**
Even at maximal assortativity `r = 1` and full guardian adoption `xG = 1`, if an arms-race winner
receives a monopoly premium `W` while shared-substrate damage `sDmg` arrives after lag `τ` discounted
by `δ`, any condition `(p.b - p.cCoop) + δ ^ τ * sDmg < W` makes defection strictly beat guardian
cooperation (`airGapGuardPayoff p xG < W - δ ^ τ * sDmg`). Backed by an explicit numerical witness. -/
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

end Dao.Alignment.CoGovernance
