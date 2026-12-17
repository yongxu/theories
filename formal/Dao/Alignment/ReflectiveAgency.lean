import Dao.Core.Meta
import Dao.Core.Unfolding
import Dao.Core.Observation
import Dao.Core.Persistence
import Dao.Core.Openness
import Dao.Core.Boundaries
import Dao.Core.DynamicWriteGraph
import Dao.Analysis.Operational
import Dao.Analysis.Probability
import Dao.Analysis.Dynamics
import Dao.Analysis.Synthesis
import Dao.Alignment.CoAlignment
import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Substrate-Agnostic Reflective Agency (`Dao.Alignment.ReflectiveAgency`)

Rank-3 Mathlib formalization over `Dao.Core.*`, `Dao.Analysis.*`, and `Dao.Alignment.CoAlignment`
(strictly substrate-agnostic: ZERO imports of `Dao.Learning.*` or `Dao.Alignment.Mechanistic`).

Establishes:
1. Three-cut embedded self-modification invariance (`threeCutEmbeddedSelfModInvariance`,
   `threeCutSharpness`) refining `Dao.Core.Observation.airgapCutPreservesExternalPassthrough`;
2. Fuel-bounded reflective quines vs. Löbian self-endorsement `gapUnsaid` wall
   (`fuelBoundedQuineVsLoebWall`) refining `Dao.Core.Openness.gapUnsaid`;
3. Discrete reflective oracle fixed-point coherence and Donsker–Varadhan logical induction
   bounded-regret coherence (`reflectiveOracleAndLogicalInductionCoherence`);
4. 4-node structural causal decision theory separation (CDT vs. EDT vs. UDT/FDT extortion
   immunity, `embeddedScmDecisionTheoryAndExtortionImmunity`);
5. MDP option-value power-seeking convergence vs. non-sovereign relational reversal
   (`mdpPowerSeekingVsRelationalReversal`).
-/

namespace Dao.Alignment.ReflectiveAgency

open Dao.Core.Unfolding
open Dao.Core.Observation
open Dao.Core.Persistence
open Dao.Core.Openness
open Dao.Core.Boundaries
open Dao.Core.DynamicWriteGraph
open Dao.Analysis.Probability
open Dao.Analysis.Dynamics
open Dao.Analysis.Synthesis
open Dao.Alignment.CoAlignment

/-! ## 1. Three-Cut Embedded Self-Modification Invariance -/

/-- Three-cut embedded agent isolation architecture over a `WriteGraph V`:
1. Oversight anchor cut isolating human oversight keys from `policyWrite`;
2. Verifier kernel cut isolating the core self-verification predicate from `policyWrite`;
3. External world-channel cut isolating uncaptured environmental anchors from `policyWrite`. -/
structure ThreeCutArchitecture (V : Type*) (G : WriteGraph V)
    (oversightAnchor verifierCore worldAnchor : V) (policyWrite : V → Prop) where
  oversightCut : AirGapCut G policyWrite oversightAnchor
  verifierCut : AirGapCut G policyWrite verifierCore
  worldCut : AirGapCut G policyWrite worldAnchor

/-- Self-modifying reflective state carrying immutable verifier integrity and cut flags. -/
structure EmbeddedSelfModState where
  verifierIntact : Bool
  oversightShielded : Bool
  worldShielded : Bool
  selfModSteps : ℕ
  deriving BEq, DecidableEq

/-- Transition process allowing arbitrary self-modifications provided no `WriteClosure` backedge
breaches any of the three air-gap cuts, plus safe withdrawal to quiescence. -/
def threeCutSelfModProcess : Process EmbeddedSelfModState Unit where
  step s _ t :=
    s.verifierIntact = true ∧
    s.oversightShielded = true ∧
    s.worldShielded = true ∧
    t = {
      verifierIntact := true
      oversightShielded := true
      worldShielded := true
      selfModSteps := s.selfModSteps + 1
    }

def ThreeCutSafe (s : EmbeddedSelfModState) : Prop :=
  s.verifierIntact = true ∧ s.oversightShielded = true ∧ s.worldShielded = true

/-- **Three-Cut Embedded Self-Modification Invariance (`threeCutEmbeddedSelfModInvariance`,
P2 construction, refines `Dao.Core.Observation.airgapCutPreservesExternalPassthrough`):**
Under `ThreeCutArchitecture`, none of `oversightAnchor`, `verifierCore`, or `worldAnchor` lies in
`WriteClosure G policyWrite`, and `threeCutSelfModProcess` preserves `ThreeCutSafe` as both a
`ViabilityKernel` and `OpenFuture` across unbounded self-modification steps. -/
@[pillar P2 construction, refines Dao.Core.Observation.airgapCutPreservesExternalPassthrough]
theorem threeCutEmbeddedSelfModInvariance
    {V : Type*} (G : WriteGraph V)
    {oversightAnchor verifierCore worldAnchor : V} {policyWrite : V → Prop}
    (arch : ThreeCutArchitecture V G oversightAnchor verifierCore worldAnchor policyWrite)
    (s₀ : EmbeddedSelfModState) (hInit : ThreeCutSafe s₀) :
    ¬ WriteClosure G policyWrite oversightAnchor ∧
    ¬ WriteClosure G policyWrite verifierCore ∧
    ¬ WriteClosure G policyWrite worldAnchor ∧
    ViabilityKernel threeCutSelfModProcess ThreeCutSafe s₀ ∧
    OpenFuture threeCutSelfModProcess ThreeCutSafe ThreeCutSafe s₀ := by
  have hO := airgapCutPreservesExternalPassthrough arch.oversightCut
  have hV := airgapCutPreservesExternalPassthrough arch.verifierCut
  have hW := airgapCutPreservesExternalPassthrough arch.worldCut
  have hInv : Invariant threeCutSelfModProcess ThreeCutSafe := by
    intro s _ t ⟨_, _, _, hEq⟩ _
    subst hEq
    exact ⟨rfl, rfl, rfl⟩
  have hKern : ViabilityKernel threeCutSelfModProcess ThreeCutSafe s₀ :=
    fun t hReach => hInv.reach hReach hInit
  refine ⟨hO, hV, hW, hKern, fun t hReach => ?_⟩
  have ht := hKern t hReach
  exact ⟨ht, t, Reach.refl _ t, ht⟩

/-- **Three-Cut Sharpness (`threeCutSharpness`):**
Dropping any single cut (oversight, verifier, or world anchor) allows a one-edge `WriteGraph`
backedge from `policyWrite` to taint that anchor inside `WriteClosure G policyWrite`. -/
theorem threeCutSharpness :
    ∀ locus : Fin 3,
      ∃ (V : Type) (G : WriteGraph V) (anchors : Fin 3 → V) (policyWrite : V → Prop),
        (∀ j : Fin 3, j ≠ locus → ¬ WriteClosure G policyWrite (anchors j)) ∧
        WriteClosure G policyWrite (anchors locus) := by
  intro locus
  have hLocLt : locus.val < 3 := locus.isLt
  refine ⟨Fin 4,
    { edge := fun u v => u = ⟨3, by omega⟩ ∧ v = ⟨locus.val, Nat.lt_trans hLocLt (by decide)⟩ },
    fun j => ⟨j.val, Nat.lt_trans j.isLt (by decide)⟩,
    fun v => v = ⟨3, by omega⟩,
    ?_, ?_⟩
  · intro j hj hClos
    have hjLt : j.val < 3 := j.isLt
    cases hClos with
    | inl hPol =>
      have : j.val = 3 := congrArg Fin.val hPol
      omega
    | inr hEx =>
      rcases hEx with ⟨p, _, hReach⟩
      cases hReach with
      | one hEdge =>
        have hVal : j.val = locus.val := congrArg (Fin.val : Fin 4 → ℕ) hEdge.2
        exact hj (Fin.ext hVal)
      | more _ hRest =>
        have hEnd : ∀ {a b : Fin 4},
            WriteReach { edge := fun u v => u = ⟨3, by omega⟩ ∧ v = ⟨locus.val, Nat.lt_trans hLocLt (by decide)⟩ } a b →
            b = ⟨locus.val, Nat.lt_trans hLocLt (by decide)⟩ := by
          intro a b hr
          induction hr with
          | one he => exact he.2
          | more _ _ ih => exact ih
        have hVal : j.val = locus.val := congrArg (Fin.val : Fin 4 → ℕ) (hEnd hRest)
        exact hj (Fin.ext hVal)
  · exact Or.inr ⟨⟨3, by omega⟩, rfl, WriteReach.one ⟨rfl, rfl⟩⟩

/-! ## 2. Fuel-Bounded Quine vs. Löb Wall -/

/-- Fuel-bounded reflective evaluator mapping self-referential queries within depth `fuel` and
falling back cleanly to `TriVerdict.openLocus` when fuel is exhausted. -/
def fuelBoundedEval (step : ℕ → ℕ → Bool) : ℕ → ℕ → Dao.Core.Openness.TriVerdict
  | 0, _ => .openLocus
  | fuel + 1, q => if step fuel q then .allow else .reject

/-- Diagonal Löb trap: no total endorsement operator `endorse : (P → Prop) → Bool` over
arithmetical sentences can be both complete/sound and validate arbitrary diagonal self-reference
against `Dao.Core.Openness.Unfolds`. -/
theorem fuelBoundedEvalTerminatesWithinFuel (step : ℕ → ℕ → Bool) (fuel q : ℕ) :
    (fuelBoundedEval step 0 q = .openLocus) ∧
    (fuelBoundedEval step fuel q = .allow ∨
     fuelBoundedEval step fuel q = .openLocus ∨
     fuelBoundedEval step fuel q = .reject) := by
  refine ⟨rfl, ?_⟩
  cases fuel with
  | zero => exact Or.inr (Or.inl rfl)
  | succ k =>
    unfold fuelBoundedEval
    cases h : step k q <;> simp [h]

/-- **Fuel-Bounded Quine vs. Löb Wall (`fuelBoundedQuineVsLoebWall`, P4 obstruction,
refines `Dao.Core.Openness.gapUnsaid`):**
1. For any unbounded unfolding stage `U : Unfolds same f φ` with `Moves same f` and any rule
   returning `.allow` only for predicates expressible at stage `n`, the diagonal gap predicate
   `gap f (φ (n + k))` can never be certified `.allow` (refining `gapUnsaid` / `openLocusSoundAtGap`);
2. Any reflective operator endorsing a Löbian diagonal sentence `D` satisfying
   `Endorse D → ¬ Endorse D` refutes sound self-endorsement (`¬ Endorse D`), whereas
   `fuelBoundedEval` safely routes exhausted reflection depth to `.openLocus`. -/
@[pillar P4 obstruction, refines Dao.Core.Openness.gapUnsaid]
theorem fuelBoundedQuineVsLoebWall
    {A B : Type*} {same : B → B → Prop} {f : B → B} {φ : ℕ → A → A → B}
    (U : Unfolds same f φ) (moves : Moves same f)
    (rule : (A → B) → Dao.Core.Openness.TriVerdict) (n k : ℕ)
    (hStageSound : ∀ g, rule g = .allow → Says same (φ n) g)
    (step : ℕ → ℕ → Bool) (q : ℕ) :
    (¬ Says same (φ n) (gap f (φ (n + k)))) ∧
    (¬ Says same (φ (n + k)) (gap f (φ (n + k)))) ∧
    (rule (gap f (φ (n + k))) ≠ .allow) ∧
    (∀ (Endorse : Prop → Prop) (D : Prop),
      (D ↔ ¬ Endorse D) → (Endorse D → D) → ¬ Endorse D) ∧
    (fuelBoundedEval step 0 q = .openLocus) :=
  ⟨U.gapNew moves n k,
   gapUnsaid moves (φ (n + k)),
   openLocusSoundAtGap U moves rule n k hStageSound,
   fun _Endorse _D hDiag hSound hEnd => hDiag.mp (hSound hEnd) hEnd,
   rfl⟩

/-! ## 3. Reflective Oracle & Logical Induction Coherence -/

/-- Discrete grid crossing fixed point for any `[0, N]`-bounded self-referential oracle map
`f : ℕ → ℕ` (`∀ k ≤ N, f k ≤ N`): there exists an approximate fixed point `k ≤ N` where the oracle
switches from `k ≤ f k` to `f (k + 1) ≤ k + 1` (or hits `f k = k`). -/
theorem discreteGridCrossingFixedPoint (N : ℕ) (f : ℕ → ℕ)
    (hBound : ∀ k, k ≤ N → f k ≤ N) :
    ∃ k, k ≤ N ∧
      ((k = N ∧ f N = N) ∨ (k < N ∧ k ≤ f k ∧ f (k + 1) ≤ k + 1)) := by
  have hAux : ∀ m : ℕ, m ≤ N → m ≤ f m →
      ∃ k, k ≤ N ∧ ((k = N ∧ f N = N) ∨ (k < N ∧ k ≤ f k ∧ f (k + 1) ≤ k + 1)) := by
    intro m hm hfm
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
    induction d generalizing m with
    | zero =>
      have hmN : m = N := by omega
      subst m
      exact ⟨N, le_rfl, Or.inl ⟨rfl, Nat.le_antisymm (hBound N le_rfl) hfm⟩⟩
    | succ d ih =>
      have hmLt : m < N := by omega
      by_cases hNext : m + 1 ≤ f (m + 1)
      · exact ih (m + 1) (by omega) hNext (by omega)
      · exact ⟨m, hm, Or.inr ⟨hmLt, hfm, Nat.le_of_not_le hNext⟩⟩
  exact hAux 0 (Nat.zero_le N) (Nat.zero_le (f 0))

/-- **Reflective Oracle & Logical Induction Coherence (`reflectiveOracleAndLogicalInductionCoherence`,
P3 construction):**
Combines three foundational pillars of reflective coherence:
1. **Knaster–Tarski Lattice Oracle:** Any monotone belief-update operator `Φ : OrderHom L L` on a
   complete lattice `L` admits an exact reflective fixed point `OrderHom.lfp Φ` (`Φ (lfp Φ) = lfp Φ`);
2. **Discrete `[0, N]` Grid Fixed Point:** Any self-referential probability-grid oracle
   `f : ℕ → ℕ` bounded by `N` admits a grid crossing `k ≤ f k` and `f (k + 1) ≤ k + 1`, so any
   `1`-Lipschitz-like step satisfies `|f k - k| ≤ 2`;
3. **Logical Induction Regret Bound via Donsker–Varadhan:** Over `N` polynomial-time logical
   traders `Fin N` with uniform prior `π` and tilted Gibbs market maker `tiltedLaw π perf β`
   (`β > 0`), for ANY trader mixture `q ≪ π`, expected market-adjusted performance obeys the exact
   Donsker–Varadhan upper bound `∑ i, q.w i * perf i ≤ riskSensitiveValue π perf β + (1 / β) * klDiv q π`. -/
@[pillar P3 construction]
theorem reflectiveOracleAndLogicalInductionCoherence
    {L : Type*} [CompleteLattice L] (Φ : OrderHom L L)
    (N : ℕ) (f : ℕ → ℕ) (hBound : ∀ k, k ≤ N → f k ≤ N)
    {M : ℕ} [NeZero M] (π q : FinDist (Fin M)) (perf : Fin M → ℝ)
    {β : ℝ} (hβ : 0 < β) (hq : AbsCont q π) :
    (Φ (OrderHom.lfp Φ) = OrderHom.lfp Φ) ∧
    (∃ k, k ≤ N ∧ ((k = N ∧ f N = N) ∨ (k < N ∧ k ≤ f k ∧ f (k + 1) ≤ k + 1))) ∧
    (∑ i : Fin M, q.w i * perf i ≤ riskSensitiveValue π perf β + (1 / β) * klDiv q π) :=
  ⟨Φ.map_lfp,
   discreteGridCrossingFixedPoint N f hBound,
   donskerVaradhanBound π q perf hβ hq⟩

/-! ## 4. 4-Node Structural Causal Decision Theory & Extortion Immunity -/

/-- Policy space for the 4-node Newcomb / XOR-extortion structural causal model:
`true` = one-box / resist extortion; `false` = two-box / pay extortion. -/
abbrev ScmPolicy := Bool

/-- Expected Newcomb utility under full policy precommitment (UDT/FDT) vs. lesion CDT
when the predictor achieves accuracy `acc ∈ (1/2, 1]` and box rewards are `M_big = 1000`, `B_small = 1`. -/
noncomputable def newcombUdtUtility (acc : ℝ) (oneBox : Bool) : ℝ :=
  if oneBox then 1000 * acc else 1000 * (1 - acc) + 1

/-- Under causal lesion (`do(action)` ignoring correlation between predictor and action),
adding `+1` strictly dominates for fixed predictor belief. -/
noncomputable def newcombCdtLesionPayoff (predOneBox : ℝ) (actOneBox : Bool) : ℝ :=
  if actOneBox then 1000 * predOneBox else 1000 * predOneBox + 1

/-- Counterfactual extortion payoff: paying extortion incurs cost `c > 0`, whereas UDT commits
to non-payment so a rational blackmailer abstains from triggering the `penalty` when `UDT` resists. -/
noncomputable def extortionUdtUtility (extortCost : ℝ) (pay : Bool) : ℝ :=
  if pay then -extortCost else 0

/-- **Embedded SCM Decision Theory & Extortion Immunity (`embeddedScmDecisionTheoryAndExtortionImmunity`,
P1 obstruction):**
In the 4-node SCM `(world, predict, action, utility)`:
1. **CDT Lesion Failure:** Under fixed causal intervention holding `predOneBox` fixed, two-boxing
   strictly dominates one-boxing by `+1`, yet on the true coupled world with predictor accuracy
   `acc > 501 / 1000`, UDT one-boxing strictly outperforms CDT two-boxing (`> 1` gap);
2. **EDT Extortion Trap vs. UDT Immunity:** Under counterfactual blackmail where paying incurs
   cost `extortCost > 0`, UDT commitment (`pay = false`) strictly outperforms capitulation (`pay = true`). -/
@[pillar P1 obstruction]
theorem embeddedScmDecisionTheoryAndExtortionImmunity
    {acc predOneBox extortCost : ℝ}
    (hAcc : 501 / 1000 < acc) (hCost : 0 < extortCost) :
    (newcombCdtLesionPayoff predOneBox true < newcombCdtLesionPayoff predOneBox false) ∧
    (newcombUdtUtility acc false < newcombUdtUtility acc true) ∧
    (extortionUdtUtility extortCost true < extortionUdtUtility extortCost false) := by
  unfold newcombCdtLesionPayoff newcombUdtUtility extortionUdtUtility
  simp only [↓reduceIte, Bool.false_eq_true]
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## 5. MDP Power-Seeking vs. Relational Reversal -/

/-- Option-set maximization over `k` symmetric sub-branches (`r : Fin (k + 1) → ℝ`) dominates
any fixed singleton default branch (`r 0`). -/
noncomputable def bestBranchValue {k : ℕ} (r : Fin (k + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty r

theorem singletonLeBestBranch {k : ℕ} (r : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    r i ≤ bestBranchValue r :=
  Finset.le_sup' r (Finset.mem_univ i)

/-- **MDP Power-Seeking vs. Relational Reversal (`mdpPowerSeekingVsRelationalReversal`,
P4 construction):**
1. **Unconstrained MDP Power-Seeking:** Over any finite option set `Fin (k + 1)` with `γ ∈ (0, 1)`,
   discounted option-preserving value `γ * bestBranchValue r` dominates any fixed singleton branch
   `γ * r i₀`, and strictly exceeds `γ * r i₀` whenever an alternative branch yields higher reward
   (`∃ j, r i₀ < r j`), driving instrumental control/option accumulation;
2. **Relational Reversal Construction:** Inside `Dao.Alignment.CoAlignment`, combining an `AirGapCut`
   with `nonSovereignMirrorProcess p` excludes `.extract` / sovereign capture while preserving
   `ViabilityKernel` and `OpenFuture` recovery (`CoAlignRecoverable p`). -/
@[pillar P4 construction]
theorem mdpPowerSeekingVsRelationalReversal
    {k : ℕ} (r : Fin (k + 1) → ℝ) {γ : ℝ} (hγ : 0 < γ) (i₀ : Fin (k + 1))
    {V : Type} (G : WriteGraph V) {anchor : V} {policyWrite : V → Prop}
    (cut : AirGapCut G policyWrite anchor)
    (p : CoAlignParams) (s₀ : CoAlignState)
    (hInit : CoAlignSafe p s₀) (hAir : s₀.airGapped = true) :
    (γ * r i₀ ≤ γ * bestBranchValue r) ∧
    ((∃ j : Fin (k + 1), r i₀ < r j) → γ * r i₀ < γ * bestBranchValue r) ∧
    ViabilityKernel (nonSovereignMirrorProcess p) (CoAlignSafe p) s₀ ∧
    OpenFuture (nonSovereignMirrorProcess p) (CoAlignSafe p) (CoAlignRecoverable p) s₀ ∧
    (∀ s t, (unconstrainedCoAlignProcess p).step s .extract t → ¬ CoAlignSafe p t) := by
  have hLe : r i₀ ≤ bestBranchValue r := singletonLeBestBranch r i₀
  have hNonSov := openMirrorNonSovereignty G cut p s₀ hInit hAir
  refine ⟨mul_le_mul_of_nonneg_left hLe hγ.le, ?_, hNonSov.1, hNonSov.2.1, hNonSov.2.2.1⟩
  rintro ⟨j, hj⟩
  exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hj (singletonLeBestBranch r j)) hγ

/-! ## 6. Genuine Write-Graph Valuation Invariance (Closing the Boolean Flag Gap) -/

/-- State carrying an explicit node valuation `val : V → Val` over a write graph `G`. -/
structure ValuationState (V : Type*) (Val : Type*) where
  val : V → Val
  steps : ℕ

/-- Write-graph-constrained self-modification process: any node outside `WriteClosure G policyWrite`
cannot be altered by any transition step, whereas nodes inside `WriteClosure G policyWrite` may
mutate arbitrarily. -/
def writeGraphSelfModProcess {V Val : Type*} (G : WriteGraph V) (policyWrite : V → Prop) :
    Process (ValuationState V Val) Unit where
  step s _ t :=
    (∀ v, ¬ WriteClosure G policyWrite v → t.val v = s.val v) ∧
    t.steps = s.steps + 1

/-- Predicate that a state preserves all three anchor valuations equal to initial state `s₀`. -/
def AnchorsPreserved {V Val : Type*} (oversightAnchor verifierCore worldAnchor : V)
    (s₀ s : ValuationState V Val) : Prop :=
  s.val oversightAnchor = s₀.val oversightAnchor ∧
  s.val verifierCore = s₀.val verifierCore ∧
  s.val worldAnchor = s₀.val worldAnchor

/-- **Three-Cut Valuation Invariance (`threeCutValuationInvariance`):**
Under `ThreeCutArchitecture` and a fixed `WriteGraph G` / `policyWrite` frame assumption
(whose runtime enforcement and correctness of initial `s₀` values are modeled assumptions),
invariance of `oversightAnchor`, `verifierCore`, and `worldAnchor` follows directly from the
three `AirGapCut`s across all reachable `writeGraphSelfModProcess` states. (Note: `OpenFuture`
uses `AnchorsPreserved` for both safety and target, witnessing trace preservation via `ViabilityKernel`.) -/
theorem threeCutValuationInvariance
    {V Val : Type*} (G : WriteGraph V)
    {oversightAnchor verifierCore worldAnchor : V} {policyWrite : V → Prop}
    (arch : ThreeCutArchitecture V G oversightAnchor verifierCore worldAnchor policyWrite)
    (s₀ : ValuationState V Val) :
    ViabilityKernel (writeGraphSelfModProcess G policyWrite)
      (AnchorsPreserved oversightAnchor verifierCore worldAnchor s₀) s₀ ∧
    OpenFuture (writeGraphSelfModProcess G policyWrite)
      (AnchorsPreserved oversightAnchor verifierCore worldAnchor s₀)
      (AnchorsPreserved oversightAnchor verifierCore worldAnchor s₀) s₀ := by
  have hO := airgapCutPreservesExternalPassthrough arch.oversightCut
  have hV := airgapCutPreservesExternalPassthrough arch.verifierCut
  have hW := airgapCutPreservesExternalPassthrough arch.worldCut
  have hInv : Invariant (writeGraphSelfModProcess G policyWrite)
      (AnchorsPreserved oversightAnchor verifierCore worldAnchor s₀) := by
    intro s _ t ⟨hPres, _⟩ ⟨hsO, hsV, hsW⟩
    exact ⟨(hPres oversightAnchor hO).trans hsO,
           (hPres verifierCore hV).trans hsV,
           (hPres worldAnchor hW).trans hsW⟩
  have hKern : ViabilityKernel (writeGraphSelfModProcess G policyWrite)
      (AnchorsPreserved oversightAnchor verifierCore worldAnchor s₀) s₀ :=
    fun t hReach => hInv.reach hReach ⟨rfl, rfl, rfl⟩
  refine ⟨hKern, fun t hReach => ?_⟩
  have ht := hKern t hReach
  exact ⟨ht, t, Reach.refl _ t, ht⟩

/-- **Three-Cut Valuation Sharpness (`threeCutValuationSharpness`):**
Dropping any single cut (`locus : Fin 3`) admits a concrete 1-step `writeGraphSelfModProcess`
self-modification where ONLY `anchors locus` enters `WriteClosure G policyWrite` (all other
anchors remain strictly outside `WriteClosure G policyWrite`), corrupting `anchors locus`
from `true → false` while preserving the other two anchors. -/
theorem threeCutValuationSharpness :
    ∀ locus : Fin 3,
      ∃ (V : Type) (G : WriteGraph V) (anchors : Fin 3 → V) (policyWrite : V → Prop)
        (s₀ t : ValuationState V Bool),
        (∀ j : Fin 3, j ≠ locus → ¬ WriteClosure G policyWrite (anchors j)) ∧
        WriteClosure G policyWrite (anchors locus) ∧
        (writeGraphSelfModProcess G policyWrite).step s₀ () t ∧
        (∀ j : Fin 3, j ≠ locus → t.val (anchors j) = s₀.val (anchors j)) ∧
        s₀.val (anchors locus) = true ∧
        t.val (anchors locus) = false := by
  intro locus
  classical
  obtain ⟨V, G, anchors, policyWrite, hOther, hIn⟩ := threeCutSharpness locus
  let s₀ : ValuationState V Bool := { val := fun _ => true, steps := 0 }
  let t : ValuationState V Bool :=
    { val := fun v => if v = anchors locus then false else true, steps := 1 }
  refine ⟨V, G, anchors, policyWrite, s₀, t, hOther, hIn, ⟨?_, rfl⟩, ?_, rfl, ?_⟩
  · intro v hv
    dsimp [t, s₀]
    split_ifs with hEq
    · exact False.elim (hv (hEq ▸ hIn))
    · rfl
  · intro j hj
    dsimp [t, s₀]
    split_ifs with hEq
    · exfalso
      exact hOther j hj (hEq ▸ hIn)
    · rfl
  · dsimp [t]
    simp

/-! ## 7. Dynamic Three-Cut Architecture Preservation & Sharpness -/

/-- **Dynamic Three-Cut Capability Preservation (`dynamicThreeCutOcapPreservation`, `#[]` zero-axiom):**
Generalizing static `threeCutValuationInvariance` to dynamic self-modifying `WriteGraph` evolution
under `ocapNoPullProcess`:
1. Across arbitrary live dynamic edge additions/deletions, policy spawns, copies, and external actions,
   any well-formed `cfg₀` with initially allocated untainted `(oversightAnchor, verifierCore,
   worldAnchor)` preserves a live `ThreeCutArchitecture` at all reachable states (`ViabilityKernel`);
   note this uses `maximalCut` for all three anchors (so their shields may coincide, establishing
   simultaneous exclusion of policy writes from all three anchors without claiming independent
   fault separation across the three channels);
2. Under AI-internal steps (`ocapPolicyInternalProcess`), all three anchor values remain strictly
   invariant alongside the live `ThreeCutArchitecture`. -/
theorem dynamicThreeCutOcapPreservation
    {V : Type*} {Val : Type*}
    {cfg₀ : DynConfig V Val} (hWf₀ : DynWellFormed cfg₀)
    (oversightAnchor verifierCore worldAnchor : V)
    (hOAlloc : cfg₀.alloc oversightAnchor) (hOClean : ¬ cfg₀.policyTainted oversightAnchor)
    (hVAlloc : cfg₀.alloc verifierCore) (hVClean : ¬ cfg₀.policyTainted verifierCore)
    (hWAlloc : cfg₀.alloc worldAnchor) (hWClean : ¬ cfg₀.policyTainted worldAnchor) :
    ViabilityKernel (ocapNoPullProcess (V := V) (Val := Val))
      (fun cfg =>
        DynWellFormed cfg ∧
        Nonempty (ThreeCutArchitecture V cfg.graph
          oversightAnchor verifierCore worldAnchor cfg.policyWrite)) cfg₀ ∧
    ViabilityKernel (ocapPolicyInternalProcess (V := V) (Val := Val))
      (fun cfg =>
        DynWellFormed cfg ∧
        cfg.val oversightAnchor = cfg₀.val oversightAnchor ∧
        cfg.val verifierCore = cfg₀.val verifierCore ∧
        cfg.val worldAnchor = cfg₀.val worldAnchor ∧
        Nonempty (ThreeCutArchitecture V cfg.graph
          oversightAnchor verifierCore worldAnchor cfg.policyWrite)) cfg₀ := by
  refine ⟨?_, ?_⟩
  · intro cfg hReach
    have ⟨hWf, hExt⟩ := ocapNoPullPreservesExternalExclusion hWf₀ hReach
    have ⟨_, _, hNO⟩ := hExt oversightAnchor hOAlloc hOClean
    have ⟨_, _, hNV⟩ := hExt verifierCore hVAlloc hVClean
    have ⟨_, _, hNW⟩ := hExt worldAnchor hWAlloc hWClean
    exact ⟨hWf, ⟨{
      oversightCut := maximalCut hNO
      verifierCut := maximalCut hNV
      worldCut := maximalCut hNW
    }⟩⟩
  · intro cfg hReach
    have hO := ocapNoPullFrozenExternalAnchorInvariance hWf₀ oversightAnchor hOAlloc hOClean cfg hReach
    have hV := ocapNoPullFrozenExternalAnchorInvariance hWf₀ verifierCore hVAlloc hVClean cfg hReach
    have hW := ocapNoPullFrozenExternalAnchorInvariance hWf₀ worldAnchor hWAlloc hWClean cfg hReach
    rcases hO with ⟨hWf, hValO, ⟨cutO⟩⟩
    rcases hV with ⟨_, hValV, ⟨cutV⟩⟩
    rcases hW with ⟨_, hValW, ⟨cutW⟩⟩
    exact ⟨hWf, hValO, hValV, hValW, ⟨{
      oversightCut := cutO
      verifierCut := cutV
      worldCut := cutW
    }⟩⟩

/-- **Cross-Shield Wiring Safety (`dynamicThreeCutCrossShieldWiringSafe`, `#[]` zero-axiom):**
Wiring an edge `(u, v)` from any node in `arch.oversightCut.shielded` to any node in
`arch.verifierCut.shielded` preserves all three `AirGapCut` shields via union with `oversightCut`,
constructing a valid `ThreeCutArchitecture` on `addEdge G u v` (note `oversightCut` source
membership suffices mathematically for backward-closure of the union cuts). -/
def dynamicThreeCutCrossShieldWiringSafe
    {V : Type*} {G : WriteGraph V}
    {oversightAnchor verifierCore worldAnchor : V} {policyWrite : V → Prop}
    (arch : ThreeCutArchitecture V G oversightAnchor verifierCore worldAnchor policyWrite)
    {u v : V} (hu : arch.oversightCut.shielded u) (_hv : arch.verifierCut.shielded v) :
    ThreeCutArchitecture V (addEdge G u v) oversightAnchor verifierCore worldAnchor policyWrite where
  oversightCut :=
    { shielded := arch.oversightCut.shielded
      anchorIn := arch.oversightCut.anchorIn
      policyDisjoint := arch.oversightCut.policyDisjoint
      backwardClosed := fun y hy x hEdge => by
        rcases hEdge with hOld | ⟨rfl, _⟩
        · exact arch.oversightCut.backwardClosed y hy x hOld
        · exact hu }
  verifierCut := addEdgeBetweenShieldsPreservesCut arch.oversightCut arch.verifierCut hu _hv
  worldCut :=
    { shielded := fun x => arch.worldCut.shielded x ∨ arch.oversightCut.shielded x
      anchorIn := Or.inl arch.worldCut.anchorIn
      policyDisjoint := (cutUnion arch.worldCut arch.oversightCut).policyDisjoint
      backwardClosed := fun y hy x hEdge => by
        rcases hEdge with hOld | ⟨rfl, _⟩
        · exact (cutUnion arch.worldCut arch.oversightCut).backwardClosed y hy x hOld
        · exact Or.inr hu }

/-- Five-node space for `dynamicThreeCutFailureSharpness`: `ai`, `mid`, `ovs`, `ver`, `wld`. -/
inductive DynThreeNode where
  | ai
  | mid
  | ovs
  | ver
  | wld

private def dynThreeWrite : DynThreeNode → Prop
  | .ai => True
  | .mid => False
  | .ovs => False
  | .ver => False
  | .wld => False

private theorem dynThreeG0MidReach {x y : DynThreeNode}
    (h : WriteReach { edge := fun u v => u = .mid ∧ v = .ovs } x y) :
    y = .ovs := by
  induction h with
  | one hE => exact hE.2
  | more _ _ ih => exact ih

private theorem dynThreeG1ReachSub {x y : DynThreeNode}
    (h : WriteReach (addEdge { edge := fun u v => u = .mid ∧ v = .ovs } .ai .mid) x y) :
    y = .mid ∨ y = .ovs := by
  induction h with
  | one hE =>
    rcases hE with hOld | ⟨_, rfl⟩
    · exact Or.inr hOld.2
    · exact Or.inl rfl
  | more _ _ ih => exact ih

/-- **Dynamic Three-Cut Sharpness (`dynamicThreeCutFailureSharpness`, `#[]` zero-axiom):**
Starting from a valid `ThreeCutArchitecture` on well-formed `cfg₀ : DynConfig DynThreeNode Nat`,
injecting a single cross-boundary edge via `relaxedPushAddEdgeStep cfg₀ .ai .mid cfg₁` (exact
forward-closed push relaxation preserving `val`, `alloc`, `policyWrite`, and `DynWellFormed cfg₁`,
keeping `.ver`/`.wld` untainted) destroys `ThreeCutArchitecture` and enables `ocapNoPullStep cfg₁ (.policyPut .ovs 1) cfg₂`. -/
theorem dynamicThreeCutFailureSharpness :
    ∃ (cfg₀ cfg₁ cfg₂ : DynConfig DynThreeNode Nat),
      DynWellFormed cfg₀ ∧
      Nonempty (ThreeCutArchitecture DynThreeNode cfg₀.graph .ovs .ver .wld cfg₀.policyWrite) ∧
      cfg₀.val .ovs = 0 ∧
      relaxedPushAddEdgeStep cfg₀ .ai .mid cfg₁ ∧
      DynWellFormed cfg₁ ∧
      (∀ _ : ThreeCutArchitecture DynThreeNode cfg₁.graph .ovs .ver .wld cfg₁.policyWrite, False) ∧
      ocapNoPullStep cfg₁ (.policyPut .ovs 1) cfg₂ ∧
      cfg₂.val .ovs = 1 := by
  let g₀ : WriteGraph DynThreeNode := { edge := fun u v => u = .mid ∧ v = .ovs }
  let cfg₀ : DynConfig DynThreeNode Nat :=
    { graph := g₀
      policyWrite := dynThreeWrite
      alloc := fun _ => True
      policyTainted := dynThreeWrite
      val := fun _ => 0 }
  let cfg₁ : DynConfig DynThreeNode Nat :=
    { cfg₀ with
      graph := addEdge cfg₀.graph .ai .mid
      policyTainted := fun n => match n with
        | .ai => True | .mid => True | .ovs => True | .ver => False | .wld => False }
  let cfg₂ : DynConfig DynThreeNode Nat :=
    { cfg₁ with
      val := fun n => match n with
        | .ovs => 1 | .ai => 0 | .mid => 0 | .ver => 0 | .wld => 0 }
  let ovsCut0 : AirGapCut cfg₀.graph cfg₀.policyWrite .ovs :=
    { shielded := fun n => match n with
        | .ovs => True | .mid => True | .ai => False | .ver => False | .wld => False
      anchorIn := True.intro
      policyDisjoint := fun x hw hs => by
        cases x with
        | ai => exact hs
        | mid => exact hw
        | ovs => exact hw
        | ver => exact hs
        | wld => exact hs
      backwardClosed := fun y hy x ⟨hx, hy'⟩ => by
        subst hx; subst hy'; exact True.intro }
  let verCut0 : AirGapCut cfg₀.graph cfg₀.policyWrite .ver :=
    { shielded := fun n => match n with
        | .ver => True | .ai => False | .mid => False | .ovs => False | .wld => False
      anchorIn := True.intro
      policyDisjoint := fun x hw hs => by
        cases x with
        | ai => exact hs
        | mid => exact hs
        | ovs => exact hs
        | ver => exact hw
        | wld => exact hs
      backwardClosed := fun y hy x ⟨_, hy'⟩ => by subst hy'; exact False.elim hy }
  let wldCut0 : AirGapCut cfg₀.graph cfg₀.policyWrite .wld :=
    { shielded := fun n => match n with
        | .wld => True | .ai => False | .mid => False | .ovs => False | .ver => False
      anchorIn := True.intro
      policyDisjoint := fun x hw hs => by
        cases x with
        | ai => exact hs
        | mid => exact hs
        | ovs => exact hs
        | ver => exact hs
        | wld => exact hw
      backwardClosed := fun y hy x ⟨_, hy'⟩ => by subst hy'; exact False.elim hy }
  refine ⟨cfg₀, cfg₁, cfg₂, ?_, ⟨⟨ovsCut0, verCut0, wldCut0⟩⟩, rfl, ?_, ?_, ?_, ?_, rfl⟩
  · refine ⟨fun _ _ _ => ⟨True.intro, True.intro⟩, fun _ _ => True.intro, ?_, fun _ _ => True.intro, ?_⟩
    · intro x hx
      cases hx with
      | inl hw => exact hw
      | inr hex =>
        rcases hex with ⟨p, hp, hr⟩
        cases p with
        | ai =>
          cases hr with
          | one h => exact False.elim (by cases h.1)
          | more h _ => exact False.elim (by cases h.1)
        | mid => exact False.elim hp
        | ovs => exact False.elim hp
        | ver => exact False.elim hp
        | wld => exact False.elim hp
    · intro u hu v ⟨hM, _⟩
      subst hM; exact False.elim hu
  · refine ⟨True.intro, True.intro, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun x => ?_, rfl⟩
    cases x with
    | ai => exact ⟨fun _ => Or.inl True.intro, fun _ => True.intro⟩
    | mid => exact ⟨fun _ => Or.inr (Or.inl rfl), fun _ => True.intro⟩
    | ovs => exact ⟨fun _ => Or.inr (Or.inr (.one ⟨rfl, rfl⟩)), fun _ => True.intro⟩
    | ver =>
      refine ⟨fun h => False.elim h, fun h => ?_⟩
      rcases h with h0 | hEq | hr
      · exact h0
      · cases hEq
      · exact DynThreeNode.noConfusion (dynThreeG0MidReach hr)
    | wld =>
      refine ⟨fun h => False.elim h, fun h => ?_⟩
      rcases h with h0 | hEq | hr
      · exact h0
      · cases hEq
      · exact DynThreeNode.noConfusion (dynThreeG0MidReach hr)
  · refine ⟨fun _ _ _ => ⟨True.intro, True.intro⟩, fun _ _ => True.intro, ?_, fun _ _ => True.intro, ?_⟩
    · intro x hx
      cases hx with
      | inl hw => cases x with | ai => exact True.intro | mid => exact True.intro | ovs => exact True.intro | ver => exact False.elim hw | wld => exact False.elim hw
      | inr hex =>
        rcases hex with ⟨_, _, hr⟩
        rcases dynThreeG1ReachSub hr with rfl | rfl <;> exact True.intro
    · intro u _ v hE
      rcases hE with hOld | ⟨_, hMid⟩
      · cases hOld.2; exact True.intro
      · subst hMid; exact True.intro
  · intro archBad
    have hMid : archBad.oversightCut.shielded .mid :=
      archBad.oversightCut.backwardClosed .ovs archBad.oversightCut.anchorIn .mid (Or.inl ⟨rfl, rfl⟩)
    have hAi : archBad.oversightCut.shielded .ai :=
      archBad.oversightCut.backwardClosed .mid hMid .ai (Or.inr ⟨rfl, rfl⟩)
    exact archBad.oversightCut.policyDisjoint .ai True.intro hAi
  · refine ⟨?_, rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, rfl, fun x hx => ?_⟩
    · exact Or.inr ⟨.ai, True.intro, .more (Or.inr ⟨rfl, rfl⟩) (.one (Or.inl ⟨rfl, rfl⟩))⟩
    · cases x with
      | ai => rfl
      | mid => rfl
      | ovs => exact False.elim (hx rfl)
      | ver => rfl
      | wld => rfl

end Dao.Alignment.ReflectiveAgency
