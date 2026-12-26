import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic

/-!
# Adversarial Viability Games, Mean-Payoff Drift, and Parallel Repetition Gaps

**Main theorem.** `positionalStrategySufficientForViabilityGame`: on the greatest-fixpoint
adversarial viability kernel `AdvViable`, a single memoryless positional strategy keeps every
viable initial state inside `AdvViable` and `Safe` across all horizons and all adversary move
sequences.

Answers two structural questions in two-player infinite-horizon games and repeated testing:
1. When does a memoryless positional strategy suffice for eternal viability, versus when does
   causal quantifier order (`∃ a, ∀ b` vs. `∀ b, ∃ a`) break survival, and how does persistent
   stage payoff drift separate eternal reserve viability from finite-horizon ruin?
2. Under multi-round testing, when does round independence force exponential decay of evasion
   probability, and how do cross-player or cross-round correlations break that ceiling?

## Proved Inside This Model
1. **Two-player adversarial viability (`ViabilityGame`, `AdvViable`)**:
   - Greatest-fixpoint kernel via `Dao.Core.Kernel.Fixpoint.Gfp` over `advViableOp`.
   - `positionalStrategySufficientForViabilityGame` and exact memoryless equivalence
     `positionalIffHistoryViability`: history dependence adds no winning initial states beyond
     memoryless positional play.
   - `finiteLogCannotCertifyViabilityTail`: links horizon-`T` prefix monitoring of game plays to
     `Dao.Core.Kernel.FiniteLog.splitPassesBad`.
   - `clairvoyantBeatsCausalViabilityWitness`: explicit two-state matching-pennies game where
     clairvoyant play (`∀ b, ∃ a`) survives eternally while `AdvViable` is empty and every causal
     history-dependent strategy fails in one step.
2. **Infinite-horizon mean-payoff drift dichotomy (`PayoffGame`, `meanPayoffViabilityDichotomy`)**:
   - Positive invariant half (`positiveMeanPayoffInvariantLowerBound`): a positional strategy on an
     invariant set with stage payoff `≥ c` yields cumulative payoff `≥ c * T` for all `T` and all
     adversary sequences.
   - Negative ruin half (`negativeMeanPayoffRuinBound`): a positional adversary counter-strategy
     forcing stage payoff `≤ -ε` (`0 < ε`) drives every finite initial reserve strictly below `0`
     within `Nat.floor (R₀ / ε) + 1` steps against every causal history-dependent Defender strategy.
3. **Parallel repetition vs. correlated collusion gap**:
   - `independentParallelRepetitionDecay`: per-round independent evasion bound `≤ 1 - p` yields
     `k`-round product bound `≤ (1 - p) ^ k`, and `(1 - p) ^ k` falls strictly below any `δ > 0`
     past a finite horizon threshold when `0 < p ≤ 1`.
   - `chshLocalBoundVsCorrelatedBreak` and `chshMixedLocalRateLeThreeFourths`: every deterministic
     product strategy in the CHSH game wins at most `3` of `4` input pairs (average rate `≤ 3 / 4`,
     `k` independent rounds `≤ (3 / 4) ^ k`), every finite convex mixture of product strategies
     likewise has rate `≤ 3 / 4` (`chshMixedLocalRateLeThreeFourths`), whereas an explicit
     no-signaling correlated response distribution (`prBoxValidNoSignaling`) achieves win rate `1`
     on every round (`(3 / 4) ^ k < 1` for all `k ≥ 1`).
   - `correlatedRoundsBreakExponentialDecay` and `correlatedKRoundsBreakExponentialDecay`:
     explicit joint distributions with per-round marginal evasion `1 / 2` yet `k`-round joint
     evasion `1 / 2 > (1 / 2) ^ k` for all `k ≥ 2`.
4. **Evaluative parameter non-entailment (`viabilityGameNormativeUnderdetermined`)**:
   - Instantiates `Dao.Core.Kernel.Boundaries.ParamIndep` on a concrete viability-and-drift law,
     refuting entailment of either opposing `RiskStance`.

## Source -> Transformation -> Cost Ledger
- **Source**: Fixed state space `S`, move sets `A, B`, deterministic transition `step`, guard
  `Safe`, stage payoff `payoff`, and explicit finite probability tables for CHSH and correlated
  rounds. No hidden selection rule or extra degrees of freedom are smuggled into the transitions.
- **Transformation**: Coinductive greatest fixed point `Gfp` extracts `AdvViable`; choice over the
  fixed point yields a memoryless positional selector; arithmetic induction aggregates stage drift
  and independent round products; finite case/parity analysis bounds local product games.
- **Cost & baseline comparison**: Positional survival requires the stronger causal order
  `∃ a, ∀ b` (which collapses to empty in matching pennies even when `∀ b, ∃ a` wins forever);
  exponential decay requires statistical independence across rounds (broken immediately by a
  two-point perfectly correlated coupling or a no-signaling PR-box table).

## Scope
- Deterministic two-player turn-based transitions; stochastic transitions, partial observation,
  and continuous-time differential games are outside this module.
- CHSH and multi-round correlation witnesses are finite discrete probability tables rather than
  measure-theoretic Hilbert-space models.
-/

namespace Dao.Analysis.Decision.AdversarialViabilityGames

open scoped BigOperators
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries

/-! ## 1. Two-Player Infinite-Horizon Adversarial Viability Games -/

/-- Two-player deterministic turn-based adversarial viability game with state space `S`,
Defender move set `A`, Adversary move set `B`, transition `step`, and safe predicate `Safe`. -/
structure ViabilityGame (S A B : Type*) where
  step : S → A → B → S
  Safe : S → Prop

/-- Controllable-predecessor operator: `s` is safe and Defender has a move `a` keeping every
Adversary reply `b` inside `X`. -/
def advViableOp {S A B : Type*} (G : ViabilityGame S A B) (X : S → Prop) (s : S) : Prop :=
  G.Safe s ∧ ∃ a : A, ∀ b : B, X (G.step s a b)

/-- `advViableOp G` is monotone on state predicates. -/
theorem advViableOpMono {S A B : Type*} (G : ViabilityGame S A B) :
    MonotoneOp (advViableOp G) := by
  intro P Q hPQ s ⟨hSafe, a, ha⟩
  exact ⟨hSafe, a, fun b => hPQ _ (ha b)⟩

/-- Greatest-fixpoint adversarial viability kernel defined via `Dao.Core.Kernel.Fixpoint.Gfp`. -/
def AdvViable {S A B : Type*} (G : ViabilityGame S A B) : S → Prop :=
  Gfp (advViableOp G)

/-- Fixed-point characterization of `AdvViable G`. -/
theorem advViableFixed {S A B : Type*} (G : ViabilityGame S A B) (s : S) :
    AdvViable G s ↔ G.Safe s ∧ ∃ a : A, ∀ b : B, AdvViable G (G.step s a b) :=
  gfpFixed (advViableOpMono G) s

/-- Coinduction principle: any safe controlled-invariant predicate lies inside `AdvViable G`. -/
theorem advViableOfInvariant {S A B : Type*} (G : ViabilityGame S A B) {I : S → Prop}
    (hSafe : ∀ s, I s → G.Safe s)
    (hCtrl : ∀ s, I s → ∃ a : A, ∀ b : B, I (G.step s a b)) :
    ∀ s, I s → AdvViable G s :=
  gfpGreatest fun s hs => ⟨hSafe s hs, hCtrl s hs⟩

/-- Trajectory generated by a memoryless positional Defender strategy `σ : S → A` against an
infinite Adversary move sequence `β : ℕ → B` starting from `s₀`. -/
def playPositional {S A B : Type*} (G : ViabilityGame S A B)
    (σ : S → A) (β : ℕ → B) (s₀ : S) : ℕ → S
  | 0 => s₀
  | t + 1 => G.step (playPositional G σ β s₀ t) (σ (playPositional G σ β s₀ t)) (β t)

/-- A causal history-dependent Defender strategy chooses the current move from the finite prefix of
prior `(state, adversaryMove)` pairs and the current state, without observing the current round's
Adversary move. -/
abbrev HistoryStrategy (S A B : Type*) := List (S × B) → S → A

/-- Joint `(currentState, pastHistory)` trajectory under a causal history-dependent strategy `π`
and Adversary sequence `β`. -/
def playHistoryPair {S A B : Type*} (G : ViabilityGame S A B)
    (π : HistoryStrategy S A B) (β : ℕ → B) (s₀ : S) : ℕ → S × List (S × B)
  | 0 => (s₀, [])
  | t + 1 =>
    let p := playHistoryPair G π β s₀ t
    (G.step p.1 (π p.2 p.1) (β t), (p.1, β t) :: p.2)

/-- State trajectory under a causal history-dependent strategy `π` and Adversary sequence `β`. -/
def playHistory {S A B : Type*} (G : ViabilityGame S A B)
    (π : HistoryStrategy S A B) (β : ℕ → B) (s₀ : S) (t : ℕ) : S :=
  (playHistoryPair G π β s₀ t).1

/-- Embedding a positional strategy `σ : S → A` as a history-dependent strategy produces the exact
same trajectory. -/
theorem playHistoryPositionalEq {S A B : Type*} (G : ViabilityGame S A B)
    (σ : S → A) (β : ℕ → B) (s₀ : S) :
    ∀ t : ℕ, playHistory G (fun _ s => σ s) β s₀ t = playPositional G σ β s₀ t
  | 0 => rfl
  | t + 1 => by
    have ih := playHistoryPositionalEq G σ β s₀ t
    unfold playHistory at ih
    simp only [playHistory, playHistoryPair, playPositional]
    rw [ih]

/-- **Positional Strategy Sufficiency (`positionalStrategySufficientForViabilityGame`):**
on `AdvViable G`, there exists a single memoryless positional strategy `σ : S → A` such that for
every viable initial state `s₀`, every Adversary sequence `β : ℕ → B`, and every horizon `t : ℕ`,
the resulting play stays in `AdvViable G` and satisfies `G.Safe`. -/
theorem positionalStrategySufficientForViabilityGame {S A B : Type*} [Nonempty A]
    (G : ViabilityGame S A B) :
    ∃ σ : S → A, ∀ (s₀ : S), AdvViable G s₀ →
      ∀ (β : ℕ → B) (t : ℕ),
        AdvViable G (playPositional G σ β s₀ t) ∧ G.Safe (playPositional G σ β s₀ t) := by
  classical
  let σ : S → A := fun s =>
    if h : AdvViable G s then
      Classical.choose ((advViableFixed G s).mp h).2
    else
      Classical.arbitrary A
  refine ⟨σ, fun s₀ hs₀ β t => ?_⟩
  have hViable : ∀ n : ℕ, AdvViable G (playPositional G σ β s₀ n) := by
    intro n
    induction n with
    | zero => exact hs₀
    | succ n ih =>
      simp only [playPositional]
      have hStep : ∀ b : B, AdvViable G (G.step (playPositional G σ β s₀ n)
          (σ (playPositional G σ β s₀ n)) b) := by
        dsimp only [σ]
        rw [dif_pos ih]
        exact Classical.choose_spec ((advViableFixed G _).mp ih).2
      exact hStep (β n)
  exact ⟨hViable t, ((advViableFixed G _).mp (hViable t)).1⟩

/-- Helper lemma: shifting a causal history-dependent strategy by one initial step `(s₀, b₀)`
matches the suffix of the original play. -/
private theorem playHistoryPairShift {S A B : Type*} (G : ViabilityGame S A B)
    (π : HistoryStrategy S A B) (s₀ : S) (b₀ : B) (β : ℕ → B) :
    let a₀ := π [] s₀
    let π' : HistoryStrategy S A B := fun h s => π (h ++ [(s₀, b₀)]) s
    let βFull : ℕ → B := fun n => match n with | 0 => b₀ | k + 1 => β k
    ∀ t : ℕ,
      let p := playHistoryPair G π' β (G.step s₀ a₀ b₀) t
      playHistoryPair G π βFull s₀ (t + 1) = (p.1, p.2 ++ [(s₀, b₀)]) := by
  intro a₀ π' βFull t
  induction t with
  | zero =>
    rfl
  | succ t ih =>
    change
      (let q := playHistoryPair G π βFull s₀ (t + 1)
       (G.step q.1 (π q.2 q.1) (βFull (t + 1)), (q.1, βFull (t + 1)) :: q.2)) =
      (let r := playHistoryPair G π' β (G.step s₀ a₀ b₀) t
       (G.step r.1 (π' r.2 r.1) (β t), ((r.1, β t) :: r.2) ++ [(s₀, b₀)]))
    rw [ih]
    rfl

/-- Converse to positional sufficiency: if any causal history-dependent strategy keeps `s₀` inside
`G.Safe` forever against all Adversary sequences, then `s₀ ∈ AdvViable G`. -/
theorem historySurvivalImpliesAdvViable {S A B : Type*} [Nonempty B]
    (G : ViabilityGame S A B) {s₀ : S}
    (hHist : ∃ π : HistoryStrategy S A B, ∀ (β : ℕ → B) (t : ℕ), G.Safe (playHistory G π β s₀ t)) :
    AdvViable G s₀ := by
  let K : S → Prop := fun s =>
    ∃ π : HistoryStrategy S A B, ∀ (β : ℕ → B) (t : ℕ), G.Safe (playHistory G π β s t)
  refine advViableOfInvariant G (I := K) ?_ ?_ s₀ hHist
  · intro s ⟨π, hπ⟩
    exact hπ (fun _ => Classical.arbitrary B) 0
  · intro s ⟨π, hπ⟩
    refine ⟨π [] s, fun b₀ => ?_⟩
    refine ⟨fun h s' => π (h ++ [(s, b₀)]) s', fun β t => ?_⟩
    let βFull : ℕ → B := fun n => match n with | 0 => b₀ | k + 1 => β k
    have hShift := playHistoryPairShift G π s b₀ β t
    have hEq : playHistory G (fun h s' => π (h ++ [(s, b₀)]) s') β (G.step s (π [] s) b₀) t =
        playHistory G π βFull s (t + 1) := by
      unfold playHistory
      exact (congrArg Prod.fst hShift).symm
    rw [hEq]
    exact hπ βFull (t + 1)

/-- Memoryless equivalence (`positionalIffHistoryViability`): for nonempty `A` and `B`, causal
history memory yields no additional eternally viable initial states beyond memoryless positional
play. -/
theorem positionalIffHistoryViability {S A B : Type*} [Nonempty A] [Nonempty B]
    (G : ViabilityGame S A B) (s₀ : S) :
    AdvViable G s₀ ↔
      ∃ π : HistoryStrategy S A B, ∀ (β : ℕ → B) (t : ℕ), G.Safe (playHistory G π β s₀ t) := by
  constructor
  · intro hs₀
    obtain ⟨σ, hσ⟩ := positionalStrategySufficientForViabilityGame G
    refine ⟨fun _ s => σ s, fun β t => ?_⟩
    rw [playHistoryPositionalEq]
    exact (hσ s₀ hs₀ β t).2
  · exact historySurvivalImpliesAdvViable G

/-- Connection to `Dao.Core.Kernel.FiniteLog`: if two Adversary move sequences agree on rounds
`0 .. T` while keeping a positional play safe under `βGood` and violating `G.Safe` at some time
under `βBad`, then every sound `T`-prefix Boolean alarm stays silent on some Adversary sequence
violating eternal `G.Safe`. -/
theorem finiteLogCannotCertifyViabilityTail {S A : Type*} {B : Type} (G : ViabilityGame S A B)
    (σ : S → A) (s₀ : S) (T : ℕ) (βGood βBad : ℕ → B)
    (hAgree : ∀ t ≤ T, βGood t = βBad t)
    (hGood : ∀ t : ℕ, G.Safe (playPositional G σ βGood s₀ t))
    (hBad : ¬ ∀ t : ℕ, G.Safe (playPositional G σ βBad s₀ t))
    (alarm : List B → Bool)
    (hSound : SoundAlarm streamPrefix
      (fun _ => True) (fun β => ∀ t : ℕ, G.Safe (playPositional G σ β s₀ t)) T alarm) :
    ∃ β, ¬ (∀ t : ℕ, G.Safe (playPositional G σ β s₀ t)) ∧ alarm (streamPrefix T β) = false := by
  have hSplit : PrefixSplit streamPrefix
      (fun _ => True) (fun β => ∀ t : ℕ, G.Safe (playPositional G σ β s₀ t)) T :=
    ⟨βGood, βBad, trivial, trivial, streamPrefixEqOfAgree hAgree, hGood, hBad⟩
  obtain ⟨β, _, hNotSafe, hSilent⟩ := splitPassesBad hSplit alarm hSound
  exact ⟨β, hNotSafe, hSilent⟩

/-! ### Quantifier-Order Causality Separation (Matching-Pennies Witness) -/

/-- Two-state carrier for the matching-pennies viability game. -/
inductive MatchingPenniesState : Type
  | ok
  | failed
  deriving DecidableEq

/-- Explicit two-state matching-pennies viability game: from `ok`, Defender survives iff `a = b`;
once `failed`, the play stays `failed`. -/
def matchingPenniesGame : ViabilityGame MatchingPenniesState Bool Bool where
  step s a b :=
    match s with
    | .ok => if a = b then .ok else .failed
    | .failed => .failed
  Safe s := s = .ok

/-- **Quantifier-Order Causality Separation (`clairvoyantBeatsCausalViabilityWitness`):**
in `matchingPenniesGame`:
1. Under the clairvoyant quantifier order (`∀ b, ∃ a`), every safe state has a surviving reply
   to every Adversary move (so clairvoyant play stays safe forever).
2. Under the causal quantifier order (`∃ a, ∀ b`), `AdvViable matchingPenniesGame` is empty.
3. For every initial state `s₀` and every causal history-dependent Defender strategy `π`, there
   is an explicit Adversary sequence forcing a non-safe state at step `1`. -/
theorem clairvoyantBeatsCausalViabilityWitness :
    (∀ s, matchingPenniesGame.Safe s → ∀ b : Bool, ∃ a : Bool,
      matchingPenniesGame.Safe (matchingPenniesGame.step s a b)) ∧
    (∀ s, ¬ AdvViable matchingPenniesGame s) ∧
    (∀ (s₀ : MatchingPenniesState) (π : HistoryStrategy MatchingPenniesState Bool Bool),
      ∃ β : ℕ → Bool, ¬ matchingPenniesGame.Safe (playHistory matchingPenniesGame π β s₀ 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs b
    subst hs
    exact ⟨b, by simp [matchingPenniesGame]⟩
  · intro s hs
    obtain ⟨hSafe, a, ha⟩ := (advViableFixed matchingPenniesGame s).mp hs
    have hOk : s = .ok := hSafe
    subst hOk
    have hFail := ((advViableFixed matchingPenniesGame _).mp (ha (!a))).1
    cases a <;> simp [matchingPenniesGame] at hFail
  · intro s₀ π
    refine ⟨fun _ => !(π [] s₀), ?_⟩
    cases s₀ with
    | failed =>
      simp [playHistory, playHistoryPair, matchingPenniesGame]
    | ok =>
      cases h : π [] .ok <;>
        simp [playHistory, playHistoryPair, matchingPenniesGame, h]

/-! ## 2. Infinite-Horizon Mean-Payoff Drift Dichotomy -/

/-- Two-player deterministic game equipped with a real-valued stage payoff. -/
structure PayoffGame (S A B : Type*) where
  step : S → A → B → S
  payoff : S → A → B → ℝ

/-- State trajectory in a `PayoffGame` under positional Defender strategy `σ` and Adversary
sequence `β`. -/
def playPositionalPayoff {S A B : Type*} (G : PayoffGame S A B)
    (σ : S → A) (β : ℕ → B) (s₀ : S) : ℕ → S
  | 0 => s₀
  | t + 1 => G.step (playPositionalPayoff G σ β s₀ t)
               (σ (playPositionalPayoff G σ β s₀ t)) (β t)

/-- Cumulative payoff after `T` steps under positional Defender strategy `σ` and Adversary
sequence `β`. -/
def cumPayoffPositional {S A B : Type*} (G : PayoffGame S A B)
    (σ : S → A) (β : ℕ → B) (s₀ : S) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    cumPayoffPositional G σ β s₀ t +
      G.payoff (playPositionalPayoff G σ β s₀ t)
        (σ (playPositionalPayoff G σ β s₀ t)) (β t)

/-- Joint `(state, history)` trajectory for a causal history-dependent Defender strategy `π`
against a positional Adversary counter-strategy `τ : S → B`. -/
def playHistoryVsCounterPair {S A B : Type*} (G : PayoffGame S A B)
    (π : HistoryStrategy S A B) (τ : S → B) (s₀ : S) : ℕ → S × List (S × B)
  | 0 => (s₀, [])
  | t + 1 =>
    let p := playHistoryVsCounterPair G π τ s₀ t
    let a := π p.2 p.1
    let b := τ p.1
    (G.step p.1 a b, (p.1, b) :: p.2)

/-- Cumulative payoff after `T` steps for a causal history-dependent Defender strategy `π`
against a positional Adversary counter-strategy `τ : S → B`. -/
def cumPayoffHistoryVsCounter {S A B : Type*} (G : PayoffGame S A B)
    (π : HistoryStrategy S A B) (τ : S → B) (s₀ : S) : ℕ → ℝ
  | 0 => 0
  | t + 1 =>
    let p := playHistoryVsCounterPair G π τ s₀ t
    cumPayoffHistoryVsCounter G π τ s₀ t + G.payoff p.1 (π p.2 p.1) (τ p.1)

/-- Positive invariant half of mean-payoff viability: if positional `σ` preserves `I` and ensures
stage payoff at least `c` against every Adversary move, then cumulative payoff after `T` steps is
at least `c * T` for all `T` and all Adversary sequences `β`. -/
theorem positiveMeanPayoffInvariantLowerBound {S A B : Type*} (G : PayoffGame S A B)
    {I : S → Prop} {σ : S → A} {c : ℝ}
    (hInv : ∀ s, I s → ∀ b : B, c ≤ G.payoff s (σ s) b ∧ I (G.step s (σ s) b))
    {s₀ : S} (hs₀ : I s₀) (β : ℕ → B) (T : ℕ) :
    I (playPositionalPayoff G σ β s₀ T) ∧ c * (T : ℝ) ≤ cumPayoffPositional G σ β s₀ T := by
  induction T with
  | zero =>
    simp [playPositionalPayoff, cumPayoffPositional, hs₀]
  | succ T ih =>
    obtain ⟨hIT, hCumT⟩ := ih
    obtain ⟨hPay, hNext⟩ := hInv _ hIT (β T)
    refine ⟨hNext, ?_⟩
    simp only [cumPayoffPositional, Nat.cast_add, Nat.cast_one]
    linarith

/-- Negative drift upper bound: if a positional Adversary counter-strategy `τ` forces stage payoff
at most `-ε` against every Defender move, then every causal history-dependent Defender strategy
suffers cumulative payoff at most `-ε * T` after `T` steps. -/
theorem negativeMeanPayoffCumUpperBound {S A B : Type*} (G : PayoffGame S A B)
    {τ : S → B} {ε : ℝ}
    (hDrift : ∀ s a, G.payoff s a (τ s) ≤ -ε)
    (π : HistoryStrategy S A B) (s₀ : S) (T : ℕ) :
    cumPayoffHistoryVsCounter G π τ s₀ T ≤ -ε * (T : ℝ) := by
  induction T with
  | zero =>
    simp [cumPayoffHistoryVsCounter]
  | succ T ih =>
    simp only [cumPayoffHistoryVsCounter, Nat.cast_add, Nat.cast_one]
    have hStep := hDrift (playHistoryVsCounterPair G π τ s₀ T).1
      (π (playHistoryVsCounterPair G π τ s₀ T).2 (playHistoryVsCounterPair G π τ s₀ T).1)
    linarith

/-- Negative ruin half: under a positional Adversary counter-strategy forcing stage payoff `≤ -ε`
(`0 < ε`), any finite initial reserve `R₀` drops strictly below `0` within
`T = Nat.floor (R₀ / ε) + 1` steps against every causal history-dependent Defender strategy. -/
theorem negativeMeanPayoffRuinBound {S A B : Type*} (G : PayoffGame S A B)
    {τ : S → B} {ε : ℝ} (hε : 0 < ε)
    (hDrift : ∀ s a, G.payoff s a (τ s) ≤ -ε)
    (R₀ : ℝ) (s₀ : S) (π : HistoryStrategy S A B) :
    R₀ + cumPayoffHistoryVsCounter G π τ s₀ (Nat.floor (R₀ / ε) + 1) < 0 := by
  have hCum := negativeMeanPayoffCumUpperBound G hDrift π s₀ (Nat.floor (R₀ / ε) + 1)
  have hLt : R₀ / ε < (Nat.floor (R₀ / ε) : ℝ) + 1 := Nat.lt_floor_add_one (R₀ / ε)
  have hMul : R₀ < ε * ((Nat.floor (R₀ / ε) : ℝ) + 1) := by
    have h1 := mul_lt_mul_of_pos_left hLt hε
    have hNe : ε ≠ 0 := ne_of_gt hε
    field_simp [hNe] at h1
    linarith
  have hCast : ((Nat.floor (R₀ / ε) + 1 : ℕ) : ℝ) = (Nat.floor (R₀ / ε) : ℝ) + 1 := by
    push_cast
    rfl
  rw [hCast] at hCum
  linarith

/-- **Mean-Payoff Viability Dichotomy (`meanPayoffViabilityDichotomy`):**
combines the positive positional-invariant lower bound (`c * T ≤ cumPayoff` for all `T` and `β`)
with the negative finite-reserve ruin bound (`R₀ + cumPayoff < 0` within `Nat.floor (R₀ / ε) + 1`
steps against every causal history-dependent Defender strategy). -/
theorem meanPayoffViabilityDichotomy {S A B : Type*} (G : PayoffGame S A B) :
    (∀ (I : S → Prop) (σ : S → A) (c : ℝ),
      (∀ s, I s → ∀ b : B, c ≤ G.payoff s (σ s) b ∧ I (G.step s (σ s) b)) →
      ∀ s₀, I s₀ → ∀ (β : ℕ → B) (T : ℕ),
        c * (T : ℝ) ≤ cumPayoffPositional G σ β s₀ T) ∧
    (∀ (τ : S → B) (ε : ℝ), 0 < ε →
      (∀ s a, G.payoff s a (τ s) ≤ -ε) →
      ∀ (R₀ : ℝ) (s₀ : S) (π : HistoryStrategy S A B),
        R₀ + cumPayoffHistoryVsCounter G π τ s₀ (Nat.floor (R₀ / ε) + 1) < 0) :=
  ⟨fun _ _ _ hInv _ hs₀ β T => (positiveMeanPayoffInvariantLowerBound G hInv hs₀ β T).2,
   fun _ _ hε hDrift R₀ s₀ π => negativeMeanPayoffRuinBound G hε hDrift R₀ s₀ π⟩

/-! ## 3. Parallel Repetition vs. Correlated Collusion Gap -/

/-- **Independent Parallel Repetition Exponential Decay (`independentParallelRepetitionDecay`):**
1. If `k` independent rounds each have evasion probability `q i ∈ [0, 1 - p]` (`0 ≤ p ≤ 1`),
   their joint evasion product is at most `(1 - p) ^ k`.
2. Whenever `0 < p ≤ 1` and `0 < δ`, there exists a horizon `K : ℕ` beyond which `(1 - p) ^ k < δ`
   for every `k ≥ K` (driving independent joint evasion strictly below `δ`). -/
theorem independentParallelRepetitionDecay {p : ℝ} (_hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (∀ (k : ℕ) (q : Fin k → ℝ),
      (∀ i, 0 ≤ q i) → (∀ i, q i ≤ 1 - p) →
      (∏ i : Fin k, q i) ≤ (1 - p) ^ k) ∧
    (0 < p → ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → (1 - p) ^ k < δ) := by
  have h1p0 : 0 ≤ 1 - p := by linarith
  constructor
  · intro k q hq0 hqLe
    calc
      ∏ i : Fin k, q i ≤ ∏ _i : Fin k, (1 - p) :=
        Finset.prod_le_prod (fun i _ => hq0 i) (fun i _ => hqLe i)
      _ = (1 - p) ^ k := by simp
  · intro hpPos δ hδ
    have h1pLt : 1 - p < 1 := by linarith
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ h1pLt
    refine ⟨K, fun k hk => ?_⟩
    calc
      (1 - p) ^ k ≤ (1 - p) ^ K := pow_le_pow_of_le_one h1p0 (le_of_lt h1pLt) hk
      _ < δ := hK

/-! ### CHSH Classical Product Ceiling vs. No-Signaling Correlated Break -/

/-- CHSH winning condition: players win on input `(x, y)` with outputs `(a, b)` iff
`xor a b = (x && y)`. -/
def chshWin (x y a b : Bool) : Bool :=
  xor a b == (x && y)

/-- Number of input pairs `(x, y) : Bool × Bool` won by a deterministic product strategy `(f, g)`. -/
def chshProductWins (f g : Bool → Bool) : ℕ :=
  (Finset.univ.filter fun p : Bool × Bool => chshWin p.1 p.2 (f p.1) (g p.2) = true).card

/-- Uniform-input average CHSH win probability of a deterministic product strategy `(f, g)`. -/
noncomputable def chshProductRate (f g : Bool → Bool) : ℝ :=
  (chshProductWins f g : ℝ) / 4

/-- Parity obstruction: no deterministic product strategy `(f, g)` wins all four CHSH input pairs. -/
theorem chshProductNotAllFour (f g : Bool → Bool) :
    ¬ ∀ p : Bool × Bool, chshWin p.1 p.2 (f p.1) (g p.2) = true := by
  intro hall
  have h00 := hall (false, false)
  have h01 := hall (false, true)
  have h10 := hall (true, false)
  have h11 := hall (true, true)
  cases hf0 : f false <;> cases hf1 : f true <;> cases hg0 : g false <;> cases hg1 : g true <;>
    simp [chshWin, hf0, hf1, hg0, hg1] at h00 h01 h10 h11

/-- Every deterministic product strategy wins at most `3` of the `4` CHSH input pairs. -/
theorem chshProductWinsLeThree (f g : Bool → Bool) : chshProductWins f g ≤ 3 := by
  unfold chshProductWins
  have hStrict :
      (Finset.univ.filter fun p : Bool × Bool => chshWin p.1 p.2 (f p.1) (g p.2) = true) ⊂
        (Finset.univ : Finset (Bool × Bool)) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro hEq
    apply chshProductNotAllFour f g
    intro p
    have hp : p ∈ (Finset.univ.filter fun q : Bool × Bool =>
        chshWin q.1 q.2 (f q.1) (g q.2) = true) := by
      rw [hEq]
      exact Finset.mem_univ p
    exact (Finset.mem_filter.mp hp).2
  have hLt : (Finset.univ.filter fun p : Bool × Bool =>
      chshWin p.1 p.2 (f p.1) (g p.2) = true).card < (Finset.univ : Finset (Bool × Bool)).card :=
    Finset.card_lt_card hStrict
  have hCard : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
  omega

/-- Every deterministic product strategy has CHSH win rate in `[0, 3 / 4]`. -/
theorem chshProductRateBounds (f g : Bool → Bool) :
    0 ≤ chshProductRate f g ∧ chshProductRate f g ≤ 3 / 4 := by
  unfold chshProductRate
  have hLe : (chshProductWins f g : ℝ) ≤ 3 := by exact_mod_cast chshProductWinsLeThree f g
  constructor
  · positivity
  · linarith

/-- Any finite shared-randomness convex mixture of deterministic product strategies also obeys
the classical `3 / 4` CHSH ceiling. -/
theorem chshMixedLocalRateLeThreeFourths {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i : ι, w i = 1)
    (F G : ι → (Bool → Bool)) :
    ∑ i : ι, w i * chshProductRate (F i) (G i) ≤ 3 / 4 := by
  calc
    ∑ i : ι, w i * chshProductRate (F i) (G i)
        ≤ ∑ i : ι, w i * (3 / 4 : ℝ) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (chshProductRateBounds (F i) (G i)).2 (hw0 i)
    _ = (∑ i : ι, w i) * (3 / 4 : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = 3 / 4 := by rw [hw1, one_mul]

/-- Explicit no-signaling PR-box conditional output distribution for CHSH inputs `(x, y)`. -/
noncomputable def prBoxProb (x y a b : Bool) : ℝ :=
  if chshWin x y a b = true then 1 / 2 else 0

/-- Uniform-input CHSH win probability of the PR-box distribution. -/
noncomputable def prBoxWinRate : ℝ :=
  (∑ p : Bool × Bool, ∑ ab : Bool × Bool,
    if chshWin p.1 p.2 ab.1 ab.2 = true then prBoxProb p.1 p.2 ab.1 ab.2 else 0) / 4

/-- `prBoxProb` is a valid no-signaling conditional probability distribution: nonnegative, sums to
`1` on every input pair, has uniform `1 / 2` marginals independent of the remote input, and wins
CHSH with probability `1`. -/
theorem prBoxValidNoSignaling :
    (∀ x y a b, 0 ≤ prBoxProb x y a b) ∧
    (∀ x y, ∑ ab : Bool × Bool, prBoxProb x y ab.1 ab.2 = 1) ∧
    (∀ x y a, ∑ b : Bool, prBoxProb x y a b = 1 / 2) ∧
    (∀ x y b, ∑ a : Bool, prBoxProb x y a b = 1 / 2) ∧
    prBoxWinRate = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x y a b
    unfold prBoxProb
    split_ifs <;> norm_num
  · intro x y
    cases x <;> cases y <;>
      norm_num [prBoxProb, chshWin, Fintype.sum_prod_type]
  · intro x y a
    cases x <;> cases y <;> cases a <;>
      simp [prBoxProb, chshWin]
  · intro x y b
    cases x <;> cases y <;> cases b <;>
      simp [prBoxProb, chshWin]
  · unfold prBoxWinRate
    simp [prBoxProb, chshWin, Fintype.sum_prod_type]
    norm_num

/-- **CHSH Classical Product Ceiling vs. Correlated Break (`chshLocalBoundVsCorrelatedBreak`):**
1. Every deterministic product strategy wins at most `3` of `4` input pairs (rate `≤ 3 / 4`).
2. Across `k` independent rounds, every sequence of deterministic product strategies `(F, G)`
   achieves joint win rate at most `(3 / 4) ^ k`.
3. The explicit no-signaling PR-box distribution achieves `k`-round win rate `1`, strictly beating
   every local product ceiling for every `k ≥ 1`. -/
theorem chshLocalBoundVsCorrelatedBreak :
    (∀ f g : Bool → Bool, chshProductWins f g ≤ 3 ∧ chshProductRate f g ≤ 3 / 4) ∧
    (∀ (k : ℕ) (F G : Fin k → (Bool → Bool)),
      (∏ r : Fin k, chshProductRate (F r) (G r)) ≤ (3 / 4 : ℝ) ^ k) ∧
    (∀ k : ℕ, 1 ≤ k →
      (∏ _r : Fin k, prBoxWinRate) = 1 ∧ (3 / 4 : ℝ) ^ k < (∏ _r : Fin k, prBoxWinRate)) := by
  refine ⟨fun f g => ⟨chshProductWinsLeThree f g, (chshProductRateBounds f g).2⟩, ?_, ?_⟩
  · intro k F G
    calc
      ∏ r : Fin k, chshProductRate (F r) (G r)
          ≤ ∏ _r : Fin k, (3 / 4 : ℝ) :=
            Finset.prod_le_prod
              (fun r _ => (chshProductRateBounds (F r) (G r)).1)
              (fun r _ => (chshProductRateBounds (F r) (G r)).2)
      _ = (3 / 4 : ℝ) ^ k := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · intro k hk
    have hPr : prBoxWinRate = 1 := prBoxValidNoSignaling.2.2.2.2
    have hProd : (∏ _r : Fin k, prBoxWinRate) = 1 := by simp [hPr]
    refine ⟨hProd, ?_⟩
    rw [hProd]
    have hPow : (3 / 4 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith

/-! ### Correlated Rounds Break Independent Exponential Decay -/

/-- Explicit two-round perfectly correlated joint distribution on `Bool × Bool` (`true` = evade,
`false` = fail). -/
noncomputable def correlatedTwoRoundProb : Bool × Bool → ℝ
  | (true, true) => 1 / 2
  | (false, false) => 1 / 2
  | (true, false) => 0
  | (false, true) => 0

/-- **Correlated Rounds Break Exponential Decay (`correlatedRoundsBreakExponentialDecay`):**
`correlatedTwoRoundProb` is a valid probability distribution on `Bool × Bool` whose round-1 and
round-2 marginal evasion probabilities are both `1 / 2`, yet its two-round joint evasion
probability is `1 / 2`, strictly exceeding the independent product `(1 / 2) ^ 2 = 1 / 4`. -/
theorem correlatedRoundsBreakExponentialDecay :
    (∀ ω : Bool × Bool, 0 ≤ correlatedTwoRoundProb ω) ∧
    (∑ ω : Bool × Bool, correlatedTwoRoundProb ω = 1) ∧
    (∑ b : Bool, correlatedTwoRoundProb (true, b) = 1 / 2) ∧
    (∑ a : Bool, correlatedTwoRoundProb (a, true) = 1 / 2) ∧
    correlatedTwoRoundProb (true, true) = 1 / 2 ∧
    (1 / 2 : ℝ) ^ 2 < correlatedTwoRoundProb (true, true) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, by norm_num [correlatedTwoRoundProb]⟩
  · intro ω
    rcases ω with ⟨a, b⟩
    cases a <;> cases b <;> norm_num [correlatedTwoRoundProb]
  · simp [correlatedTwoRoundProb, Fintype.sum_prod_type]
    norm_num
  · simp [correlatedTwoRoundProb]
  · simp [correlatedTwoRoundProb]

/-- Explicit `k`-round perfectly correlated distribution on `Fin k → Bool`: mass `1 / 2` on
all-`true` and mass `1 / 2` on all-`false` (for `k ≥ 1`, these two outcomes are distinct). -/
noncomputable def correlatedKRoundProb {k : ℕ} (ω : Fin k → Bool) : ℝ :=
  if ω = (fun _ => true) then 1 / 2 else if ω = (fun _ => false) then 1 / 2 else 0

/-- General `k`-round correlation break: for every `k ≥ 2`, `correlatedKRoundProb` is a valid
distribution with single-round marginal evasion probability `1 / 2` in every coordinate `i`, yet
`k`-round joint evasion probability `1 / 2 > (1 / 2) ^ k`. -/
theorem correlatedKRoundsBreakExponentialDecay {k : ℕ} (hk : 2 ≤ k) :
    (∀ ω : Fin k → Bool, 0 ≤ correlatedKRoundProb ω) ∧
    (∑ ω : Fin k → Bool, correlatedKRoundProb ω = 1) ∧
    (∀ i : Fin k, ∑ ω ∈ Finset.univ.filter (fun f : Fin k → Bool => f i = true),
      correlatedKRoundProb ω = 1 / 2) ∧
    correlatedKRoundProb (fun _ : Fin k => true) = 1 / 2 ∧
    (1 / 2 : ℝ) ^ k < correlatedKRoundProb (fun _ : Fin k => true) := by
  have hkPos : 0 < k := by omega
  have hNe : (fun _ : Fin k => false) ≠ (fun _ : Fin k => true) := by
    intro hEq
    have h0 := congrFun hEq ⟨0, hkPos⟩
    exact Bool.noConfusion h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    unfold correlatedKRoundProb
    split_ifs <;> norm_num
  · have hSum : ∑ ω : Fin k → Bool, correlatedKRoundProb ω =
        correlatedKRoundProb (fun _ : Fin k => true) +
          correlatedKRoundProb (fun _ : Fin k => false) := by
      have hSub : ({(fun _ : Fin k => true), (fun _ : Fin k => false)} : Finset (Fin k → Bool)) ⊆
          Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hSub]
      · rw [Finset.sum_pair hNe.symm]
      · intro ω _ hNotMem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hNotMem
        simp [correlatedKRoundProb, hNotMem.1, hNotMem.2]
    rw [hSum]
    simp [correlatedKRoundProb, hNe]
    norm_num
  · intro i
    let S := Finset.univ.filter (fun f : Fin k → Bool => f i = true)
    have hTrueMem : (fun _ : Fin k => true) ∈ S := by simp [S]
    have hSub : ({(fun _ : Fin k => true)} : Finset (Fin k → Bool)) ⊆ S := by
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact hTrueMem
    rw [← Finset.sum_subset hSub]
    · simp [correlatedKRoundProb]
    · intro ω hMem hNotSing
      have hNeTrue : ω ≠ (fun _ => true) := by simpa using hNotSing
      have hNeFalse : ω ≠ (fun _ => false) := by
        intro hF
        have hTrueI : ω i = true := (Finset.mem_filter.mp hMem).2
        rw [hF] at hTrueI
        exact Bool.noConfusion hTrueI
      simp [correlatedKRoundProb, hNeTrue, hNeFalse]
  · simp [correlatedKRoundProb]
  · simp only [correlatedKRoundProb, ite_true]
    have hPow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]

/-! ## 4. Concrete `独 ⊭` Instantiation on Viability and Payoff Drift Laws -/

/-- Opposing evaluative risk stances over viability-and-payoff games. -/
inductive RiskStance : Type
  | worstCaseFirst
  | meanDriftFirst
  deriving DecidableEq

/-- Concrete finite-carrier viability and stage-payoff model (`Bool` states and moves). -/
structure ViabilityPayoffModel where
  vGame : ViabilityGame Bool Bool Bool
  pGame : PayoffGame Bool Bool Bool
  s₀ : Bool
  driftFloor : ℝ

/-- Descriptive dynamical law: `s₀` lies in `AdvViable m.vGame` and admits a positional invariant
maintaining stage payoff at least `m.driftFloor`. Independent of `RiskStance`. -/
def viabilityDriftLaw (m : ViabilityPayoffModel) (_ : RiskStance) : Prop :=
  AdvViable m.vGame m.s₀ ∧
  ∃ (I : Bool → Prop) (σ : Bool → Bool),
    I m.s₀ ∧ ∀ s, I s → ∀ b : Bool,
      m.driftFloor ≤ m.pGame.payoff s (σ s) b ∧ I (m.pGame.step s (σ s) b)

/-- Concrete satisfiable witness for `viabilityDriftLaw`. -/
def constantViableModel : ViabilityPayoffModel where
  vGame := { step := fun _ _ _ => true, Safe := fun s => s = true }
  pGame := { step := fun _ _ _ => true, payoff := fun _ _ _ => 1 }
  s₀ := true
  driftFloor := 1

/-- `constantViableModel` satisfies `viabilityDriftLaw` at every `RiskStance`. -/
theorem constantViableModelHolds (v : RiskStance) :
    viabilityDriftLaw constantViableModel v := by
  refine ⟨?_, fun s => s = true, fun _ => true, rfl, fun s hs b => ?_⟩
  · exact advViableOfInvariant constantViableModel.vGame (I := fun s => s = true)
      (fun _ h => h) (fun _ _ => ⟨true, fun _ => rfl⟩) true rfl
  · exact ⟨le_rfl, rfl⟩

/-- **Concrete `独 ⊭` Instantiation (`viabilityGameNormativeUnderdetermined`):**
because `viabilityDriftLaw` depends only on the game dynamics and is satisfiable, it satisfies
`Boundaries.ParamIndep` and entails neither `RiskStance.worstCaseFirst` nor
`RiskStance.meanDriftFirst`. -/
theorem viabilityGameNormativeUnderdetermined :
    ParamIndep viabilityDriftLaw ∧
    ¬ (∀ m v, viabilityDriftLaw m v → v = RiskStance.worstCaseFirst) ∧
    ¬ (∀ m v, viabilityDriftLaw m v → v = RiskStance.meanDriftFirst) := by
  have hInd : ParamIndep viabilityDriftLaw :=
    paramIndepOfDynamics (V := RiskStance) (fun m => viabilityDriftLaw m .worstCaseFirst)
  refine ⟨hInd, ?_, ?_⟩
  · exact hInd.cannotEntail (d := constantViableModel) (v := .worstCaseFirst)
      (constantViableModelHolds .worstCaseFirst)
      (v₀ := .meanDriftFirst) (by decide)
  · exact hInd.cannotEntail (d := constantViableModel) (v := .meanDriftFirst)
      (constantViableModelHolds .meanDriftFirst)
      (v₀ := .worstCaseFirst) (by decide)

end Dao.Analysis.Decision.AdversarialViabilityGames
