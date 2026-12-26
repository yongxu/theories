import Dao.Core.Meta
import Dao.Core.Communication.Differences
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Observation
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Dissipation.Deadlines
import Dao.Core.Kernel.Openness
import Dao.Core.Kernel.Boundaries
import Dao.Core.Structure.DynamicWriteGraph
import Dao.Analysis.Geometry.BaseNorm
import Dao.Analysis.Dynamics.WillemsDissipative
import Dao.Analysis.Geometry.EuclideanProjection
import Dao.Analysis.Probability.Divergences
import Dao.Analysis.Dynamics.DescentAndInvariance
import Dao.Analysis.Dynamics.ContractionAndTracking
import Dao.Analysis.Dynamics.MetastabilityAndFlux
import Dao.Analysis.Decision.SequentialDetection
import Dao.Analysis.Decision.GameEquilibrium
import Dao.Analysis.Decision.BeliefSynthesis
import Dao.Alignment.Theory.CoAlignment
import Mathlib.Order.FixedPoints
import Mathlib.Data.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Finite graph isolation, diagonal gaps, and bounded decision models

Rank-3 Mathlib formalization over `Dao.Core.*`, `Dao.Analysis.*`, and `Dao.Alignment.Theory.CoAlignment`
(strictly substrate-agnostic: ZERO imports of `Dao.Learning.*` or `Dao.Alignment.Bridges.Mechanistic`).

**Main theorem.** `threeCutValuationInvariance`: when nodes behind the three air-gap cuts are
settled by what they read along a drawing within the write graph and start unchanged, what the
three anchors show stays fixed.

Establishes (with explicit finite/graph/propositional scope):
1. Three-cut `AirGapCut` exclusion on a fixed `WriteGraph V`, paired with boolean-flag counter
   invariance on `threeCutSelfModProcess` (`threeCutEmbeddedSelfModInvariance`, `threeCutSharpness`)
   refining `Dao.Core.Kernel.Observation.airgapCutPreservesExternalPassthrough` (see §§6–7 for genuine
   write-graph node-valuation invariance);
2. Finite-fuel evaluator fallback to `.openLocus` (`fuelBoundedEval`), `Dao.Core.Kernel.Openness.gapUnsaid`,
   and the propositional diagonal schema `(D ↔ ¬ Endorse D) → (Endorse D → D) → ¬ Endorse D`
   (`diagonalGapAndFuelFallback`, propositional schema only — not Peano-arithmetic provability or
   Gödel–Löb formalization);
3. Knaster–Tarski `OrderHom.lfp` on a complete lattice, discrete `[0, N]` integer grid crossing
   (`discreteGridCrossingFixedPoint`), and finite `Fin M` Donsker–Varadhan inequality
   (`lfpGridCrossingAndKlBound`, static finite-grid/distribution scope — no
   polynomial-time traders or market-maker trajectories);
4. Piecewise-linear 4-case `Bool`-policy payoff inequalities (`newcombUdtUtility`,
   `newcombCdtLesionPayoff`, `extortionUdtUtility`, `newcombAndExtortionPayoffInequalities`,
   direct algebraic inequalities — no causal graph or do-calculus);
5. Finite `Finset.sup'` option dominance (`bestBranchValue`) bundled with `openMirrorNonSovereignty`
   (`bestOptionAndOpenMirrorSafety`, finite max-over-rewards — no MDP transition dynamics);
6. What the three anchors show stays as it was, in every system where the nodes behind the three cuts are
   settled by what they read along a drawing within the write graph, and where in some step from the start
   none of them changed (`threeCutValuationInvariance`); for each of the three anchors an example of
   `writeGraphSelfModProcess` in which that anchor lacks its cut and changes in one step, while the other
   two keep theirs (`threeCutValuationSharpness`);
7. Dynamic `WriteGraph` capability preservation (`dynamicThreeCutOcapPreservation`,
   `dynamicThreeCutCrossShieldWiringSafe`, `dynamicThreeCutFailureSharpness`).
-/

namespace Dao.Alignment.Quantitative.ReflectiveAgency

open Dao.Core.Communication.Differences (Alike cutStep)
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Dissipation.Deadlines
open Dao.Core.Kernel.Openness
open Dao.Core.Kernel.Boundaries
open Dao.Core.Structure.DynamicWriteGraph
open Dao.Analysis.Probability.Divergences
open Dao.Analysis.Dynamics.DescentAndInvariance
open Dao.Analysis.Dynamics.ContractionAndTracking
open Dao.Analysis.Dynamics.MetastabilityAndFlux
open Dao.Analysis.Decision.SequentialDetection
open Dao.Analysis.Decision.GameEquilibrium
open Dao.Analysis.Decision.BeliefSynthesis
open Dao.Alignment.Theory.CoAlignment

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

/-- The nodes that lie behind one of the three cuts. -/
def ThreeCutArchitecture.behind {V : Type*} {G : WriteGraph V} {oversightAnchor verifierCore worldAnchor : V}
    {policyWrite : V → Prop} (arch : ThreeCutArchitecture V G oversightAnchor verifierCore worldAnchor policyWrite)
    (k : V) : Prop :=
  arch.oversightCut.shielded k ∨ arch.verifierCut.shielded k ∨ arch.worldCut.shielded k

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

/-- **Three-Cut AirGap & Counter-State Invariance (`threeCutEmbeddedSelfModInvariance`,
P2 construction, refines `Dao.Core.Kernel.Observation.airgapCutPreservesExternalPassthrough`):**
Under `ThreeCutArchitecture` on a fixed `WriteGraph V`, none of `oversightAnchor`, `verifierCore`,
or `worldAnchor` lies in `WriteClosure G policyWrite`, and `threeCutSelfModProcess` (whose action
type `Unit` increments `selfModSteps` while holding the three `Bool` flags true) preserves
`ThreeCutSafe` as a `ViabilityKernel` and `OpenFuture` (witnessed by `Reach.refl`).
*Scope note:* here the `Bool` flags in `EmbeddedSelfModState` are independent of `arch`; see
`threeCutValuationInvariance` (§6) and `dynamicThreeCutOcapPreservation` (§7) for node valuations
directly coupled to `WriteGraph` / `AirGapCut`. -/
@[pillar P2 construction, refines Dao.Core.Kernel.Observation.airgapCutPreservesExternalPassthrough]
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

/-! ## 2. Diagonal gap, a propositional schema and a fuel fallback -/

/-- Fuel-bounded reflective evaluator mapping self-referential queries within depth `fuel` and
falling back cleanly to `TriVerdict.openLocus` when fuel is exhausted. -/
def fuelBoundedEval (step : ℕ → ℕ → Bool) : ℕ → ℕ → Dao.Core.Kernel.Openness.TriVerdict
  | 0, _ => .openLocus
  | fuel + 1, q => if step fuel q then .allow else .reject

/-- Every finite-fuel call `fuelBoundedEval step fuel q` returns a `TriVerdict`, and at `fuel = 0`
falls back to `.openLocus` (`rfl`). -/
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

/-- **Fuel-Bounded Quine vs. Propositional Diagonal Schema (`diagonalGapAndFuelFallback`,
P4 obstruction, refines `Dao.Core.Kernel.Openness.gapUnsaid`):**
1. For any unbounded unfolding stage `U : Unfolds same f φ` with `Moves same f` and any rule
   returning `.allow` only for predicates expressible at stage `n`, the diagonal gap predicate
   `gap f (φ (n + k))` can never be certified `.allow` (refining `gapUnsaid` / `openLocusSoundAtGap`);
2. Any propositional operator `Endorse : Prop → Prop` and sentence `D : Prop` satisfying
   `D ↔ ¬ Endorse D` and `Endorse D → D` yields `¬ Endorse D` (a purely propositional schema, not
   arithmetical provability or Gödel–Löb formalization), while `fuelBoundedEval step 0 q = .openLocus`. -/
@[pillar P4 obstruction, refines Dao.Core.Kernel.Openness.gapUnsaid]
theorem diagonalGapAndFuelFallback
    {A B : Type*} {same : B → B → Prop} {f : B → B} {φ : ℕ → A → A → B}
    (U : Unfolds same f φ) (moves : Moves same f)
    (rule : (A → B) → Dao.Core.Kernel.Openness.TriVerdict) (n k : ℕ)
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

/-! ## 3. Lattice fixed point, integer grid crossing and a finite KL bound -/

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

/-- **Lattice Fixed Point, `[0, N]` Grid Crossing & Finite Donsker–Varadhan Bound
(`lfpGridCrossingAndKlBound`, P3 construction):**
Bundles three finite/order-theoretic facts (with no polynomial-time trader dynamics or market-maker
trajectory modeled in the statement):
1. **Knaster–Tarski Lattice Fixed Point:** Any monotone operator `Φ : OrderHom L L` on a
   complete lattice `L` admits an exact fixed point `Φ (OrderHom.lfp Φ) = OrderHom.lfp Φ`;
2. **Discrete `[0, N]` Grid Crossing:** Any `[0, N]`-bounded map `f : ℕ → ℕ` admits an index
   `k ≤ N` where either `k = N ∧ f N = N` or `k < N ∧ k ≤ f k ∧ f (k + 1) ≤ k + 1`;
3. **Finite Donsker–Varadhan Bound:** Over `Fin M` (`[NeZero M]`) with prior `π`, `q ≪ π`, and
   `β > 0`, `∑ i, q.w i * perf i ≤ riskSensitiveValue π perf β + (1 / β) * klDiv q π`. -/
@[pillar P3 construction]
theorem lfpGridCrossingAndKlBound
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

/-! ## 4. Payoff comparisons for Newcomb-style choices and one demand for payment -/

/-- Policy space for the `Bool` two-action payoff examples (`true` = one-box / resist;
`false` = two-box / pay). -/
abbrev ScmPolicy := Bool

/-- Piecewise-linear Newcomb-style precommitment payoff (`acc` weight on `1000` vs. `+1` bonus). -/
noncomputable def newcombUdtUtility (acc : ℝ) (oneBox : Bool) : ℝ :=
  if oneBox then 1000 * acc else 1000 * (1 - acc) + 1

/-- Fixed-prediction two-box payoff (`+1` regardless of `predOneBox`). -/
noncomputable def newcombCdtLesionPayoff (predOneBox : ℝ) (actOneBox : Bool) : ℝ :=
  if actOneBox then 1000 * predOneBox else 1000 * predOneBox + 1

/-- Binary extortion payoff (`-extortCost` if `pay = true`, `0` if `pay = false`). -/
noncomputable def extortionUdtUtility (extortCost : ℝ) (pay : Bool) : ℝ :=
  if pay then -extortCost else 0

/-- **Piecewise-Linear `Bool`-Policy Payoff Inequalities (`newcombAndExtortionPayoffInequalities`,
P1 obstruction):**
Explicit algebraic inequalities on the hand-defined piecewise functions `newcombCdtLesionPayoff`,
`newcombUdtUtility`, and `extortionUdtUtility` (no formal SCM graph or do-calculus is modeled):
1. At fixed `predOneBox`, `newcombCdtLesionPayoff predOneBox true < newcombCdtLesionPayoff predOneBox false`;
2. When `501 / 1000 < acc`, `newcombUdtUtility acc false < newcombUdtUtility acc true`;
3. When `0 < extortCost`, `extortionUdtUtility extortCost true < extortionUdtUtility extortCost false`. -/
@[pillar P1 obstruction]
theorem newcombAndExtortionPayoffInequalities
    {acc predOneBox extortCost : ℝ}
    (hAcc : 501 / 1000 < acc) (hCost : 0 < extortCost) :
    (newcombCdtLesionPayoff predOneBox true < newcombCdtLesionPayoff predOneBox false) ∧
    (newcombUdtUtility acc false < newcombUdtUtility acc true) ∧
    (extortionUdtUtility extortCost true < extortionUdtUtility extortCost false) := by
  unfold newcombCdtLesionPayoff newcombUdtUtility extortionUdtUtility
  simp only [↓reduceIte, Bool.false_eq_true]
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## 5. Largest of finitely many rewards, beside the open-mirror process -/

/-- Option-set maximization over `k` symmetric sub-branches (`r : Fin (k + 1) → ℝ`) dominates
any fixed singleton default branch (`r 0`). -/
noncomputable def bestBranchValue {k : ℕ} (r : Fin (k + 1) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty r

theorem singletonLeBestBranch {k : ℕ} (r : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    r i ≤ bestBranchValue r :=
  Finset.le_sup' r (Finset.mem_univ i)

/-- **Finite Option Dominance & Open-Mirror Non-Sovereignty (`bestOptionAndOpenMirrorSafety`,
P4 construction):**
Bundles two independent finite statements (no MDP transition dynamics or value iteration are modeled):
1. **Finite Option Maximum:** Over `Fin (k + 1)` with `0 < γ`, `γ * r i₀ ≤ γ * bestBranchValue r`,
   with strict inequality whenever `∃ j, r i₀ < r j`;
2. **Open-Mirror Non-Sovereignty:** `openMirrorNonSovereignty` on `nonSovereignMirrorProcess p`
   (the `CoAlignSafe` `ViabilityKernel`, `OpenFuture`, and `.extract` breach conjuncts). -/
@[pillar P4 construction]
theorem bestOptionAndOpenMirrorSafety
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
mutate arbitrarily. That the nodes outside keep their values is part of this definition.
`threeCutValuationInvariance` does without it: it asks for a drawing, and for one first step in which
nothing behind the cuts changes. -/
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

/-- **What policy cannot reach, it cannot change (`threeCutValuationInvariance`).** Let `src` draw which
nodes each node reads from, with links that are edges of `G`, except that a node may also read from
itself. Suppose that every node behind one of the three cuts is settled by what it reads from (`law`), and
that in some step from `s₀` none of these nodes changes (`idle`). Then the three anchors show in every
reachable state what they showed in `s₀`. All other nodes need obey no law: they may be random, or set
against us.

`idle` is a real premise. An anchor that reads itself and flips at every step keeps to its drawing and
does not stay as it was; of such an anchor one can say only that it shows what it would have shown
(`Differences.cutKeeps`). What is proved, by `Differences.cutStep`, is that a first step in which nothing
behind the cuts changes makes every later one like it, whatever is done elsewhere. In
`writeGraphSelfModProcess`, where staying the same is written into the process, both premises are met with
each node reading only from itself (`threeCutValuationInstance`). That a real host keeps to the drawing
stays an assumption, and so does the correctness of what the anchors show in `s₀`. -/
theorem threeCutValuationInvariance
    {S A V Val : Type*} {P : Process S A} {see : V → S → Val} {src : V → List V} (G : WriteGraph V)
    {oversightAnchor verifierCore worldAnchor : V} {policyWrite : V → Prop}
    (arch : ThreeCutArchitecture V G oversightAnchor verifierCore worldAnchor policyWrite)
    (drawn : ∀ k j, j ∈ src k → j = k ∨ G.edge j k)
    (law : ∀ k, arch.behind k → ∀ {s t a b s' t'}, P.step s a s' → P.step t b t' →
      (∀ j, j ∈ src k → see j s = see j t) → see k s' = see k t')
    {s₀ t₀ : S} {a₀ : A} (rest : P.step s₀ a₀ t₀)
    (idle : ∀ k, arch.behind k → see k t₀ = see k s₀) :
    ViabilityKernel P (fun s => see oversightAnchor s = see oversightAnchor s₀ ∧
      see verifierCore s = see verifierCore s₀ ∧ see worldAnchor s = see worldAnchor s₀) s₀ := by
  have keep : ∀ {v} (cut : AirGapCut G policyWrite v), (∀ k, cut.shielded k → arch.behind k) →
      ∀ {s}, Reach P s₀ s → see v s = see v s₀ := by
    intro v cut out s reached
    have inv : Invariant P fun s => Alike see cut.shielded s s₀ := fun s _ t hs h k hk =>
      (cutStep cut drawn (fun k hk => law k (out k hk)) hs rest h k hk).trans (idle k (out k hk))
    exact inv.reach reached (fun _ _ => rfl) v cut.anchorIn
  exact fun s reached => ⟨keep arch.oversightCut (fun _ h => .inl h) reached,
    keep arch.verifierCut (fun _ h => .inr (.inl h)) reached,
    keep arch.worldCut (fun _ h => .inr (.inr h)) reached⟩

/-- `writeGraphSelfModProcess` is a case of `threeCutValuationInvariance`: draw each node as reading only
from itself. -/
theorem threeCutValuationInstance {V Val : Type*} (G : WriteGraph V)
    {oversightAnchor verifierCore worldAnchor : V} {policyWrite : V → Prop}
    (arch : ThreeCutArchitecture V G oversightAnchor verifierCore worldAnchor policyWrite)
    (s₀ : ValuationState V Val) :
    ViabilityKernel (writeGraphSelfModProcess G policyWrite)
      (AnchorsPreserved oversightAnchor verifierCore worldAnchor s₀) s₀ :=
  have out : ∀ k, arch.behind k → ¬ WriteClosure G policyWrite k := fun _ h => match h with
    | .inl h => (cutLatticeBounds arch.oversightCut).2 h
    | .inr (.inl h) => (cutLatticeBounds arch.verifierCut).2 h
    | .inr (.inr h) => (cutLatticeBounds arch.worldCut).2 h
  threeCutValuationInvariance (P := writeGraphSelfModProcess G policyWrite)
    (see := fun v s => s.val v) (src := fun v => [v]) G arch
    (fun _ _ h => .inl (match h with | .head _ => rfl))
    (fun k hk _ _ _ _ _ _ hs ht h =>
      (hs.1 k (out k hk)).trans ((h k (.head _)).trans (ht.1 k (out k hk)).symm))
    (a₀ := ()) (t₀ := ⟨s₀.val, s₀.steps + 1⟩) ⟨fun _ _ => rfl, rfl⟩ fun _ _ => rfl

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
`threeCutValuationInvariance` keeps the write graph fixed. Here the graph itself changes, under the rules
of `ocapNoPullProcess`; neither theorem contains the other:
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

end Dao.Alignment.Quantitative.ReflectiveAgency
