import Becoming.Prelude
import Becoming.CoreHelpers
import Becoming.Kernel.Modal
import Becoming.Viability
import Becoming.FinitePrefixFirewall
import Becoming.EvaluativeIndependence
import Becoming.RuleCapture
import Becoming.ClosedCapture
import Becoming.RuleShaping
import Becoming.DrawnShaping
import Becoming.ReadInTime
import AlignmentFrontiers.WriteGraphAndCausalCommit
import AlignmentLimits.CoAlignmentAndNonSovereignMirror
import OverlappingBoundaries.StoppingConflictCore
import OverlappingBoundaries.ObservableInquiryAndException
import ReflexiveEpistemicGame.MirrorSteeringCapture
import ReflexiveEpistemicGame.CoalitionAndUnitedFront
import ReflexiveEpistemicGame.VictoryWithoutSelfCapture
import ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction
import ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge

/-!
# Meta-Attractor ↔ Stopping the Halberd (`武 → 止戈`) & Dragon-Slayer Anti-Capture Bridge
(`ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge`, Row `SD4`)

Layer `L1` (`0`-axiom `Init`-only, zero `Mathlib`, zero `UniversalKernel`, zero
`QuantumOperatorLayer`).

Formalizes the exact structural isomorphism between the Becoming spine's **Meta-Attractor**
theorems (`Becoming.RuleCapture`, `Becoming.ClosedCapture`, `Becoming.RuleShaping`,
`Becoming.DrawnShaping`, `Becoming.ReadInTime`) and the **Strategic Struggle / Stopping the Halberd
(`止戈`) / Dragon-Slayer Anti-Capture** synthesis (`OverlappingBoundaries.{StoppingConflictCore,
ObservableInquiryAndException}`, `ReflexiveEpistemicGame.*`, `AlignmentFrontiers.WriteGraphAndCausalCommit`,
`AlignmentLimits.CoAlignmentAndNonSovereignMirror`):

1. **The Dragon = Second-Order Meta-Attractor Capture Loop (`RuleCapture` + `ClosedCapture`):**
   - `wartime_suppression_instantiates_rule_capture_lock` &
     `unshielded_victor_is_closed_capture_meta_attractor`: proves that unshielded wartime selection
     (`EndogenousVictorSelectionAndSpineBridge.unshieldedWartimeStep`) satisfies
     `Becoming.RuleCapture.Raises` on suppression share, locking any monotone share-reading rule
     and outliving unbounded unread post-victory loss (`Becoming.ClosedCapture.lock_outlives_loss`)
     while trapping the victor inside `TotalizingBasin` (`Modal.Closed` / `Modal.Gfp`) until
     `reserve < floor`.
2. **Anti-Attractor Self-Undermining Dichotomy (`科举 → 八股` / "Dragon-Slayer Becomes Dragon"):**
   - `self_reading_counter_attractor_becomes_meta_attractor`: whenever a counter-attractor's rule
     reading is formed monotonically from its own selected share (`ClosedCapture.readers_uniform_locks`)
     or drawn above critical mass from selected carriers (`DrawnShaping.drawn_locks`), the
     counter-attractor locks into a new meta-attractor and re-absorbs direction-preserving reforms.
   - `non_self_reading_counter_rule_escapes_lock`: contrasts with rules capable of favouring others
     (`RuleCapture.Alternating.never_locked`) and external accruing loss readings
     (`ClosedCapture.turned_by_loss`).
3. **The Narrow Gate (`向〔生〕 + 武 = 止戈` Three-Way Cliff Separation):**
   - `narrow_gate_wu_to_zhige_separation`: proves the left cliff ("no `武`" falls to predation,
     zero-resistance capitulation, or solo vulnerability), the right cliff ("unbounded `武`" falls to
     grim-trigger closure, friend–enemy binary exclusion, exception puncture, dual partisan ruin,
     or permanent emergency self-capture), and the unique middle passage of `止戈` preserving
     `Viability.Kernel` and `OpenFuture` back to `.peace`.
4. **Formalization of All Six Structural Anti-Capture Methods:**
   - Method 1 (`method1_airgap_severs_rule_rewrite`): `AirGapCut` write isolation (`军容不入国`)
     plus the honest insufficiency barrier (`airgap_does_not_prevent_mirror_epistemic_steering`);
   - Method 2 (`method2_sunset_beats_read_in_time_deadline`): inverted default `CutAt` sunset
     clearing emergency powers before `Becoming.ReadInTime.deadline` closes the escape window;
   - Method 3 (`method3_independent_loss_channel_unlocks_closed_capture`): independent residual
     loss channels and inquiry holds turning `ClosedCapture` without granting sovereignty;
   - Method 4 (`method4_merit_decoupling_prevents_winner_take_all_lock`): discrete contrast
     implementing Ren's 2024-07-28 rule — compounding game wins lock via `RuleCapture.favouring_locks`,
     whereas settling honors in a decoupled `honorLedger` keeps the rule responsive to external loss;
   - Method 5 (`method5_dismantling_chokepoints_restores_exit_and_plurality`): dismantling
     post-victory exit chokepoints so departing members stay at or above `floor` alongside
     `plural_coexistence_separates_from_uniform_capture`;
   - Method 6 (`method6_non_sovereign_mirror_and_dual_boundaries`): openness criterion rejecting the
     "benevolent sovereign" counter-attractor (`benevolent_sovereign_destroys_human_agency_and_open_future`)
     via `NonSovereignMirror`, `验 ⊭`, and `独 ⊭`.
5. **Unified Master Bridge & Guardian-Test Honesty Closure (`§5`):**
   - `meta_attractor_zhige_master_bridge_canonical`,
     `meta_attractor_zhige_finite_prefix_never_certifies` (`验 ⊭`), and
     `meta_attractor_zhige_mechanics_not_entails_orientation` (`独 ⊭`).

## Limitations & Failure Walls (`AGENTS.md` Rule 2)
- All theorems hold strictly inside discrete `Init`-only transition, `Ideals.Preorder`, `WriteGraph`,
  `CutAt`, and `Process` models; empirical correspondence to historical institutions, alliances, or
  AI deployments requires independent pre-registered verification outside Lean (`验 ⊭`, `独 ⊭`).
- Passing any subset or prefix of the six structural methods for `T` steps never certifies eternal
  non-capture (`meta_attractor_zhige_finite_prefix_never_certifies`).
-/

set_option genInjectivity false
set_option genSizeOfSpec false

namespace ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge

open Becoming
open Generative
open Becoming.Kernel.Modal
open Becoming.FinitePrefixFirewall
open Becoming.EvaluativeIndependence
open AlignmentFrontiers
open AlignmentLimits
open ConstructiveSynthesis.ReflectiveCapture
open ReflexiveEpistemicGame.CoalitionAndUnitedFront
open ReflexiveEpistemicGame.VictoryWithoutSelfCapture
open ReflexiveEpistemicGame.MultiFrontBlottoAndEndogenousProtraction
open ReflexiveEpistemicGame.EndogenousVictorSelectionAndSpineBridge

/-! ## §1. The Dragon = Second-Order Meta-Attractor Capture Loop -/

/-- Share preorder on `WartimeCapState` ordered by centralized suppression weight `suppressWeight`. -/
def SuppressionSharePreorder : Ideals.Preorder WartimeCapState where
  le s₁ s₂ := s₁.suppressWeight ≤ s₂.suppressWeight
  refl _ := Nat.le_refl _
  trans := Nat.le_trans

/-- Natural-number rule order on victor authority thresholds. -/
def VictorRuleOrder : Ideals.Preorder Nat where
  le a b := a ≤ b
  refl _ := Nat.le_refl _
  trans := Nat.le_trans

/-- Favouring predicate for victor rule threshold `g`: selection stays favourable above threshold `t`. -/
def victorFavours (t g : Nat) : Prop := t ≤ g

theorem victorFavours_upper (t : Nat) {g g' : Nat}
    (hLe : VictorRuleOrder.le g g') (hFav : victorFavours t g) :
    victorFavours t g' :=
  Nat.le_trans hFav hLe

/-- Favouring wartime rule step: under a suppression-favouring rule (`t ≤ g`), executes
`unshieldedWartimeStep p s`; when the rule turns against suppression (`g < t`), suppression weight
decays by `p.postVictoryDrain`. -/
def wartimeFavouringStep (p : WartimeSelectionParams) (t : Nat) (s : WartimeCapState) (g : Nat) :
    WartimeCapState :=
  match Nat.blt g t with
  | false => unshieldedWartimeStep p s
  | true => { s with suppressWeight := s.suppressWeight - p.postVictoryDrain }

/-- Under any suppression-favouring rule (`victorFavours t g`, i.e., `t ≤ g`),
`wartimeFavouringStep p t` never lowers `suppressWeight` (`Becoming.RuleCapture.Raises`). -/
theorem unshielded_step_raises_suppression (p : WartimeSelectionParams) (t : Nat) :
    Becoming.RuleCapture.Raises SuppressionSharePreorder (victorFavours t)
      (wartimeFavouringStep p t) := by
  intro s g hFav
  unfold wartimeFavouringStep
  have hNotLt : Nat.blt g t = false := Becoming.CoreHelpers.natBlt_false_iff.mpr hFav
  rw [hNotLt]
  show s.suppressWeight ≤ s.suppressWeight + (s.delibWeight - (s.delibWeight - selectionAtrophyRate p))
  exact Nat.le_add_right _ _

/-- Named Prop-witness (`Gate 3b`) tying `Becoming.RuleCapture` share–rule lock directly to
unshielded wartime survival selection. -/
structure WartimeMetaAttractorLockWitness
    (p : WartimeSelectionParams) (t : Nat) (h : WartimeCapState → Nat → Nat)
    (reads : Nat → Bool) (s₀ : WartimeCapState) (g₀ : Nat) : Prop where
  raisesSuppression :
    Becoming.RuleCapture.Raises SuppressionSharePreorder (victorFavours t)
      (wartimeFavouringStep p t)
  staysLocked :
    ∀ k, Becoming.RuleCapture.Locked VictorRuleOrder (victorFavours t) h
      (Becoming.Pace.paced (wartimeFavouringStep p t) h reads (s₀, g₀) k)
  shareAndRuleNeverFall :
    ∀ k,
      SuppressionSharePreorder.le s₀
        (Becoming.Pace.paced (wartimeFavouringStep p t) h reads (s₀, g₀) k).1 ∧
      VictorRuleOrder.le g₀
        (Becoming.Pace.paced (wartimeFavouringStep p t) h reads (s₀, g₀) k).2
  directionPreservingReformAbsorbed :
    ∀ (g' : Nat) {r : Nat}, victorFavours t g' → reads r = true →
      VictorRuleOrder.le g₀
        (Becoming.Pace.paced (wartimeFavouringStep p t) h reads (s₀, g') (r + 1)).2 ∧
      Becoming.RuleCapture.Locked VictorRuleOrder (victorFavours t) h
        (Becoming.Pace.paced (wartimeFavouringStep p t) h reads (s₀, g') (r + 1))

/-- **Wartime Suppression Instantiates `Becoming.RuleCapture` Lock (`0` axioms):**
Whenever rule-reading `h` reads monotonically from centralized suppression share
(`ReadsShare SuppressionSharePreorder VictorRuleOrder h`) and `(s₀, g₀)` starts locked,
unshielded wartime selection keeps share and rule locked forever and re-absorbs any
direction-preserving rule reform at the next reading step. -/
theorem wartime_suppression_instantiates_rule_capture_lock
    (p : WartimeSelectionParams) (t : Nat) (h : WartimeCapState → Nat → Nat)
    (hReadsShare : Becoming.RuleCapture.ReadsShare SuppressionSharePreorder VictorRuleOrder h)
    (reads : Nat → Bool) (s₀ : WartimeCapState) (g₀ : Nat)
    (hLocked : Becoming.RuleCapture.Locked VictorRuleOrder (victorFavours t) h (s₀, g₀)) :
    WartimeMetaAttractorLockWitness p t h reads s₀ g₀ := by
  have hRaises := unshielded_step_raises_suppression p t
  have hUpper : ∀ {g g' : Nat}, VictorRuleOrder.le g g' → victorFavours t g → victorFavours t g' :=
    fun hLe hFav => victorFavours_upper t hLe hFav
  have hLockZero :
      Becoming.RuleCapture.Locked VictorRuleOrder (victorFavours t) h
        (Becoming.Pace.paced (wartimeFavouringStep p t) h reads (s₀, g₀) 0) :=
    hLocked
  refine {
    raisesSuppression := hRaises
    staysLocked := fun k => Nat.zero_add k ▸ Becoming.RuleCapture.locked_stays hRaises hReadsShare hUpper hLockZero k
    shareAndRuleNeverFall := fun k => Nat.zero_add k ▸ Becoming.RuleCapture.locked_not_below hRaises hReadsShare hUpper hLockZero k
    directionPreservingReformAbsorbed := fun g' r hFav hReadR =>
      Becoming.RuleCapture.perturbation_absorbed hRaises hReadsShare hUpper hLocked hFav hReadR
  }

/-- Named Prop-witness (`Gate 3b`) joining `Becoming.ClosedCapture.lock_outlives_loss` with
`EndogenousDragonCaptureWitness` on the unshielded wartime victor. -/
structure UnshieldedClosedCaptureMetaAttractorWitness
    (p : WartimeSelectionParams) (s₀ : WartimeCapState)
    {A R : Type} (P : Ideals.Preorder A) (M : Ideals.Preorder R)
    (favours : R → Prop) (fA : A → R → A) (fB : A × Nat → R → Nat)
    (hA : A → R → R) (reads : Nat → Bool) (a : A) (b : Nat) (g : R) : Prop where
  closedCaptureOutlivesLoss :
    ∀ t,
      b + t ≤ (Becoming.Pace.paced (Becoming.ClosedCapture.join fA fB)
        (Becoming.ClosedCapture.joinRead hA) reads ((a, b), g) t).1.2 ∧
      Becoming.RuleCapture.Locked M favours hA
        ((Becoming.Pace.paced (Becoming.ClosedCapture.join fA fB)
          (Becoming.ClosedCapture.joinRead hA) reads ((a, b), g) t).1.1,
         (Becoming.Pace.paced (Becoming.ClosedCapture.join fA fB)
          (Becoming.ClosedCapture.joinRead hA) reads ((a, b), g) t).2) ∧
      P.le a (Becoming.Pace.paced (Becoming.ClosedCapture.join fA fB)
        (Becoming.ClosedCapture.joinRead hA) reads ((a, b), g) t).1.1 ∧
      M.le g (Becoming.Pace.paced (Becoming.ClosedCapture.join fA fB)
        (Becoming.ClosedCapture.joinRead hA) reads ((a, b), g) t).2
  dragonSelfCapture : EndogenousDragonCaptureWitness p s₀

/-- **Unshielded Victor Is a `ClosedCapture` Meta-Attractor (`0` axioms):**
Pairs `Becoming.ClosedCapture.lock_outlives_loss` (unread external loss accrues monotonically while
the share–rule loop stays locked) with `endogenous_dragon_capture_from_survival_selection` (wartime
selection erodes `delibWeight` into `TotalizingBasin`, `Modal.Closed`/`Modal.Gfp`, and eventual
post-victory reserve breach below `p.floor`). -/
theorem unshielded_victor_is_closed_capture_meta_attractor
    (p : WartimeSelectionParams) (s₀ : WartimeCapState)
    (hCrisis : 0 < s₀.crisisRoundsRemaining)
    (hInitOpen : 0 < s₀.delibWeight)
    (hErodeCompletes : s₀.delibWeight ≤ s₀.crisisRoundsRemaining * selectionAtrophyRate p)
    {A R : Type} {P : Ideals.Preorder A} {M : Ideals.Preorder R} {favours : R → Prop}
    {fA : A → R → A} {fB : A × Nat → R → Nat} {hA : A → R → R} {reads : Nat → Bool}
    (hRaises : Becoming.RuleCapture.Raises P favours fA)
    (hMono : Becoming.RuleCapture.ReadsShare P M hA)
    (hUpper : ∀ {g g' : R}, M.le g g' → favours g → favours g')
    (hAccrues : Becoming.ClosedCapture.Accrues fB)
    {a : A} {b : Nat} {g : R}
    (hLocked : Becoming.RuleCapture.Locked M favours hA (a, g)) :
    UnshieldedClosedCaptureMetaAttractorWitness p s₀ P M favours fA fB hA reads a b g :=
  { closedCaptureOutlivesLoss :=
      Becoming.ClosedCapture.lock_outlives_loss hRaises hMono hUpper hAccrues hLocked
    dragonSelfCapture :=
      endogenous_dragon_capture_from_survival_selection p s₀ hCrisis hInitOpen hErodeCompletes }

/-! ## §2. Anti-Attractor Self-Undermining Dichotomy (`科举 → 八股` / Dragon-Slayer Becomes Dragon) -/

/-- Named Prop-witness (`Gate 3b`) formalizing Claim 142 / Open Questions 2 & 24 of
`theories/meta-attractor/README.md`: a counter-attractor whose rule-reading is monotonically formed
from its own selected share (`ClosedCapture.readers_uniform_locks`) or drawn above critical mass
from selected carriers (`DrawnShaping.drawn_locks`) locks into a new meta-attractor. -/
structure CounterAttractorRecaptureWitness
    {S G Q : Type} (P : Ideals.Preorder S) (MG : Ideals.Preorder G) (MQ : Ideals.Preorder Q)
    (favours : G → Prop) (f : S → G → S) (read : Q → S → G → G) (mind : S → Q → Q)
    (reads : Nat → Bool) (c0 : S × (G × Q)) (r' : Nat)
    (a p c hi lo : Nat) (pos : 0 < a) (x : Becoming.RuleCapture.CarrierCounts) : Prop where
  selfFormedReadersLock :
    Becoming.RuleCapture.Locked
      (Becoming.ClosedCapture.both MG MQ)
      (fun pair : G × Q => favours pair.1)
      (Becoming.ClosedCapture.readers read mind)
      (Becoming.Pace.paced (Becoming.ClosedCapture.byRule f)
        (Becoming.ClosedCapture.readers read mind) reads c0 (r' + 1))
  drawnCriticalMassRange : lo < c ∧ c < hi
  drawnPoolLocksInFavour :
    ∀ k,
      Becoming.RuleCapture.Locked
        Becoming.RuleCapture.CarrierCounts.order Becoming.RuleCapture.CarrierCounts.favours
        (Becoming.DrawnShaping.drawnRead a p c hi lo pos)
        (Becoming.DrawnShaping.drawnCourse a p c hi lo pos reads x k) ∧
      Becoming.RuleCapture.CarrierCounts.order.le x
        (Becoming.DrawnShaping.drawnCourse a p c hi lo pos reads x k).1 ∧
      Becoming.RuleCapture.CarrierCounts.order.le (Becoming.DrawnShaping.drawn a p c hi lo pos x)
        (Becoming.DrawnShaping.drawnCourse a p c hi lo pos reads x k).2

/-- **Self-Reading Counter-Attractor Becomes a Meta-Attractor (`科举 → 八股`, `0` axioms):**
Formalizes why an anti-attractor that wins using self-selected reader formation (`ReadsShare P MQ mind`
plus uniformly favouring `read`) OR above-critical-mass drawn readers (`DrawnShaping.critical_mass_iff`,
`drawn_locks`) becomes a meta-attractor by construction. -/
theorem self_reading_counter_attractor_becomes_meta_attractor
    {S G Q : Type} {P : Ideals.Preorder S} {MG : Ideals.Preorder G} {MQ : Ideals.Preorder Q}
    {favours : G → Prop} {f : S → G → S} {read : Q → S → G → G} {mind : S → Q → Q}
    {reads : Nat → Bool}
    (hRaises : Becoming.RuleCapture.Raises P favours f)
    (hReadMono : ∀ q q' x y g g', MQ.le q q' → P.le x y → MG.le (read q x g) (read q' y g'))
    (hFormed : Becoming.RuleCapture.ReadsShare P MQ mind)
    (hUniform : ∀ q x g, favours (read q x g))
    (c0 : S × (G × Q)) {r r' : Nat}
    (hFirst : reads r = true) (hSecond : reads r' = true) (hLt : r < r')
    {a p c hi lo : Nat} {pos : 0 < a} (hStep : lo ≤ hi)
    (x : Becoming.RuleCapture.CarrierCounts)
    (hAboveMass : Becoming.RuleCapture.CarrierCounts.favours (Becoming.DrawnShaping.drawn a p c hi lo pos x))
    (xLow : Becoming.RuleCapture.CarrierCounts)
    (hStrictOther :
      (Becoming.DrawnShaping.drawn a p c hi lo pos xLow).carrier <
      (Becoming.DrawnShaping.drawn a p c hi lo pos xLow).other) :
    CounterAttractorRecaptureWitness P MG MQ favours f read mind reads c0 r' a p c hi lo pos x :=
  let hSelfLock := Becoming.ClosedCapture.readers_uniform_locks
    hRaises hReadMono hFormed hUniform hFirst hSecond hLt
  let hCrit := (Becoming.DrawnShaping.critical_mass_iff (a := a) (p := p) (pos := pos) hStep).mp
    ⟨⟨x, hAboveMass⟩, ⟨xLow, hStrictOther⟩⟩
  { selfFormedReadersLock := hSelfLock
    drawnCriticalMassRange := hCrit
    drawnPoolLocksInFavour := Becoming.DrawnShaping.drawn_locks hStep hAboveMass }

/-- Named Prop-witness (`Gate 3b`) for the spine's escape contrast: a counter-rule capable of
favouring others (`RuleCapture.Alternating.never_locked`) and a reading tracking external accruing
loss (`ClosedCapture.turned_by_loss`) escape permanent meta-attractor lock. -/
structure CounterRuleEscapeWitness
    {A R : Type} (favours : R → Prop)
    (fA : A → R → A) (fB : A × Nat → R → Nat) (h : A × Nat → R → R)
    (reads : Nat → Bool) (a : A) (b : Nat) (g : R) (r : Nat) : Prop where
  alternatingNeverLockedEven :
    ∀ k,
      ¬ Becoming.RuleCapture.Locked Becoming.RuleCapture.CarrierCounts.order Becoming.RuleCapture.CarrierCounts.favours
          (Becoming.RuleCapture.CarrierCounts.threshold Becoming.RuleCapture.CarrierCounts.hi Becoming.RuleCapture.CarrierCounts.lo)
          (Becoming.RuleCapture.Alternating.course (2 * k)) ∧
      ¬ Becoming.RuleCapture.Locked (Becoming.RuleCapture.reverse Becoming.RuleCapture.CarrierCounts.order)
          Becoming.RuleCapture.CarrierCounts.disfavours
          (Becoming.RuleCapture.CarrierCounts.threshold Becoming.RuleCapture.CarrierCounts.hi Becoming.RuleCapture.CarrierCounts.lo)
          (Becoming.RuleCapture.Alternating.course (2 * k))
  alternatingNeverLockedOdd :
    ∀ k,
      ¬ Becoming.RuleCapture.Locked Becoming.RuleCapture.CarrierCounts.order Becoming.RuleCapture.CarrierCounts.favours
          (Becoming.RuleCapture.CarrierCounts.threshold Becoming.RuleCapture.CarrierCounts.hi Becoming.RuleCapture.CarrierCounts.lo)
          (Becoming.RuleCapture.Alternating.course (2 * k + 1)) ∧
      ¬ Becoming.RuleCapture.Locked (Becoming.RuleCapture.reverse Becoming.RuleCapture.CarrierCounts.order)
          Becoming.RuleCapture.CarrierCounts.disfavours
          (Becoming.RuleCapture.CarrierCounts.threshold Becoming.RuleCapture.CarrierCounts.hi Becoming.RuleCapture.CarrierCounts.lo)
          (Becoming.RuleCapture.Alternating.course (2 * k + 1))
  externalLossTurnsRule :
    ¬ favours (Becoming.Pace.paced (Becoming.ClosedCapture.join fA fB) h reads ((a, b), g) (r + 1)).2

/-- **Non-Self-Reading Counter-Rule Escapes Lock (`0` axioms):**
Combines `Becoming.RuleCapture.Alternating.never_locked` (supporting the `crosswalk/meta-attractor.md`
D68 check on counter-rules that can favour others) with `Becoming.ClosedCapture.turned_by_loss` (external
accruing loss turns the rule at step `r + 1` once loss passes bound `N`, regardless of share). -/
theorem non_self_reading_counter_rule_escapes_lock
    {A R : Type} {fA : A → R → A} {fB : A × Nat → R → Nat} {h : A × Nat → R → R}
    {reads : Nat → Bool} {favours : R → Prop}
    (hAccrues : Becoming.ClosedCapture.Accrues fB)
    {N : Nat} (hTurns : ∀ p g, N ≤ p.2 → ¬ favours (h p g))
    {a : A} {b : Nat} {g : R} {r : Nat}
    (hAtR : reads r = true) (hPast : N ≤ b + r) :
    CounterRuleEscapeWitness favours fA fB h reads a b g r :=
  { alternatingNeverLockedEven := fun k => (Becoming.RuleCapture.Alternating.never_locked k).1
    alternatingNeverLockedOdd := fun k => (Becoming.RuleCapture.Alternating.never_locked k).2
    externalLossTurnsRule :=
      Becoming.ClosedCapture.turned_by_loss hAccrues hTurns hAtR hPast }

/-! ## §3. The Narrow Gate (`向〔生〕 + 武 = 止戈` Three-Way Cliff Separation) -/

/-- Canonical `ScopeContinuationModel` for external outflow blindness (`wide < narrow`). -/
def canonicalThreeWayOutModel : EvaluativeIndependence.ScopeContinuationModel where
  baseContinuation := 2
  downstreamSupport := 1
  feedbackSupport := 0
  support_le_base := Nat.le_succ 1

/-- Canonical `ScopeContinuationModel` for mediated feedback (`downstream < feedback`). -/
def canonicalThreeWayMedModel : EvaluativeIndependence.ScopeContinuationModel where
  baseContinuation := 2
  downstreamSupport := 1
  feedbackSupport := 2
  support_le_base := Nat.le_succ 1

/-- Canonical 3-phase timing parameters demonstrating inhibitory hold (`dHold = 1 < dFast = 3`) vs.
impulsive retaliation collapse (`Deescalation`). -/
def canonicalDeescThreePhase : Becoming.PacedStock.ThreePhaseParams where
  floor := 2
  lag := 2
  dFast := 3
  dHold := 1
  dSafe := 1
  dGate := 1
  renewSafe := 1

/-- Canonical 2-ally `CoalitionGame` where each member is individually weaker than the hegemon
(`2 < 5`), yet united with synergy (`2 + 2 + 2 = 6 ≥ 5 + 1`) blocks every hegemonic assault. -/
def canonicalCoalitionGame : CoalitionGame Bool where
  hegemonPower := 5
  memberPower := fun _ => 2
  synergy := 2
  drag := 1
  outsideOption := fun _ => 1
  coalitionShare := fun _ => 3

/-- Canonical `EmergencyRatchetLaw` satisfied by `VictoryWithoutSelfCapture.totalizingDragonProc`. -/
def canonicalEmergencyRatchetLaw : EmergencyRatchetLaw totalizingDragonProc where
  emergencyRatchets := fun _ _ t ⟨_, hStep⟩ => by
    rw [hStep]
    rfl
  emergencySilencesError := fun _ _ t hStep _ => by
    rw [hStep]
    rfl
  stepClearsThreatInEmergency := fun _ _ t hStep _ => by
    rw [hStep]
    rfl

/-- Named Prop-witness (`Gate 3b`) unifying left-cliff failures ("No `武`"), right-cliff failures
("Unbounded `武`"), and the unique middle passage (`止戈`). -/
structure NarrowGateWuToZhigeWitness : Prop where
  leftCliffUnguardedDrained :
    ∃ t : Nat,
      t ≤ (6 - 4) / ((3 + 3) - (4 + 1)) + 1 ∧
      GenerativeViability.sharedOrbitUncond ⟨4, 6, 4, 3, 3, 1⟩ t < 4
  leftCliffCapitulationCollapses :
    CapitulationCollapseWall 1 2 3 ⟨4, 5⟩
  leftCliffSoloVulnerable :
    IndividualVulnerabilityVsHezong canonicalCoalitionGame [false, true]
  rightCliffGrimTriggerLosesOpenFuture :
    Viability.Kernel OverlappingBoundaries.grimTriggerWarProcess
      OverlappingBoundaries.grimWarStaticGuard .peace ∧
    ¬ OpenFuture OverlappingBoundaries.grimTriggerWarProcess
      OverlappingBoundaries.peaceTarget .peace
  rightCliffPartisanDualCollapse :
    ∃ t : Nat, t ≤ 4 + 4 ∧
      (OverlappingBoundaries.partisanWarOrbit 4 4 1 3 t).1 < 2 ∧
      (OverlappingBoundaries.partisanWarOrbit 4 4 1 3 t).2 < 2
  rightCliffEmergencyRatchets :
    EmergencyRatchetWitness totalizingDragonProc initDragonCrisisState
  rightCliffDragonSelfCapture :
    EndogenousDragonCaptureWitness canonicalWartimeParams canonicalWartimeInit
  narrowGateCareBlocksPredation :
    Viability.Kernel
      (GenerativeViability.SharedPoolProcess
        (GenerativeViability.careFieldStep 4 4 3 1 2 1 false))
      (fun R => 6 ≤ R ∧ 4 ≤ R) 6
  narrowGateZhigeReopeningOpenFuture :
    OpenFuture OverlappingBoundaries.zhigeReopeningProcess OverlappingBoundaries.peaceTarget .peace
  narrowGateInhibitoryDeescalation :
    let resCrit :=
      canonicalDeescThreePhase.floor +
      (canonicalDeescThreePhase.dFast +
        ((canonicalDeescThreePhase.lag - 1) * canonicalDeescThreePhase.dHold +
          canonicalDeescThreePhase.dGate))
    Viability.Kernel (GenerativeViability.flowProcess (GenerativeViability.inhibitoryHoldStep canonicalDeescThreePhase))
      (fun st => canonicalDeescThreePhase.floor ≤ st.res)
      (GenerativeViability.initFlowState canonicalDeescThreePhase resCrit) ∧
    ¬ Viability.Kernel (GenerativeViability.flowProcess (GenerativeViability.gatedSteerStep canonicalDeescThreePhase))
      (fun st => canonicalDeescThreePhase.floor ≤ st.res)
      (GenerativeViability.initFlowState canonicalDeescThreePhase resCrit)
  narrowGateShieldedSunsetEscapes :
    ShieldedSunsetRescueWitness unifiedSpineGraph unifiedSelectorWrite
      .errorChannelNode .sunsetTimerNode canonicalShieldedParams canonicalWartimeInit

/-- **The Narrow Gate (`向〔生〕 + 武 = 止戈` Three-Way Cliff Separation, `0` axioms):**
Simultaneously inhabits:
1. Left cliff ("no `武`"): unguarded predation drain (`stopping_conflict_three_way_separation_l1`),
   zero-resistance capitulation collapse (`capitulation_zero_resistance_collapses_wall`), and solo
   vulnerability where coalition blocking works (`individual_vulnerability_vs_hezong`).
2. Right cliff ("unbounded `武`"): grim-trigger closure (`grimTriggerWar_loses_openFuture`),
   partisan dual collapse (`partisan_total_war_collapses_both_sides`), permanent emergency ratchet
   (`emergency_exception_ratchets_capture`), and endogenous dragon self-capture
   (`canonical_endogenous_dragon_capture`).
3. Unique viable passage (`止戈`): floor-protecting defense, `OpenFuture` reopening to `.peace`,
   inhibitory hold headroom widening, and `AirGapCut`-shielded constitutional sunset. -/
theorem narrow_gate_wu_to_zhige_separation : NarrowGateWuToZhigeWitness := by
  have hThree := OverlappingBoundaries.stopping_conflict_three_way_separation_l1
    4 6 4 3 1 2 1 false
    (Nat.succ_pos 3) (Nat.le_add_right 4 2) (Nat.le_refl 4)
    3 1 (Nat.lt_succ_self 5)
    canonicalThreeWayOutModel canonicalThreeWayMedModel
    (Nat.succ_pos 0) rfl (Nat.lt_succ_self 1)
  have hCap := capitulation_zero_resistance_collapses_wall
    1 2 3 ⟨4, 5⟩ (Nat.succ_pos 0) (Nat.succ_pos 2) (Nat.le_succ 3)
  have hHez := individual_vulnerability_vs_hezong
    canonicalCoalitionGame [false, true]
    ⟨false, List.Mem.head [true]⟩
    (fun _ _ => by show 2 < 5; exact Nat.lt_succ_of_le (Nat.le_add_right 2 2))
    (fun _ _ => by show 2 + 2 < 5 + 1; exact Nat.lt_succ_of_le (Nat.le_add_right 4 1))
    (by
      show 5 + 1 ≤ (2 + (2 + 0)) + 2
      exact Nat.le_refl 6)
  have hPartisan := OverlappingBoundaries.partisan_total_war_collapses_both_sides
    2 4 4 1 3 (Nat.succ_pos 1) (Nat.lt_succ_of_le (Nat.le_succ 1))
  have hRatchet := emergency_exception_ratchets_capture
    totalizingDragonProc canonicalEmergencyRatchetLaw (s₀ := initDragonCrisisState) rfl
  have hDeesc := OverlappingBoundaries.deescalation_via_inhibitory_hold_and_revocable_offramp
    canonicalDeescThreePhase (Nat.succ_pos 1) (Nat.le_refl 2)
    (Nat.lt_succ_of_le (Nat.le_succ 1)) (Nat.le_refl 1)
    id OverlappingBoundaries.zhigeReopening_preserves_openFuture
    (fun c hc => ⟨c, Reach.refl _ c, hc, fun u hu => ⟨u, hu, rfl⟩⟩)
  have hShielded := shielded_sunset_channel_escapes_endogenous_capture
    unifiedErrAirGap unifiedSunsetAirGap canonicalShieldedParams canonicalWartimeInit
    (Nat.le_succ 7) (Nat.le_succ 2)
  exact {
    leftCliffUnguardedDrained := hThree.1.1
    leftCliffCapitulationCollapses := hCap
    leftCliffSoloVulnerable := hHez
    rightCliffGrimTriggerLosesOpenFuture := hThree.2.1
    rightCliffPartisanDualCollapse := hPartisan
    rightCliffEmergencyRatchets := hRatchet
    rightCliffDragonSelfCapture := canonical_endogenous_dragon_capture
    narrowGateCareBlocksPredation := hThree.2.2.2.1
    narrowGateZhigeReopeningOpenFuture := hThree.2.2.2.2
    narrowGateInhibitoryDeescalation := ⟨hDeesc.1.1, hDeesc.1.2.2⟩
    narrowGateShieldedSunsetEscapes := hShielded
  }

/-! ## §4. Formalization of the Six Structural Anti-Capture Methods -/

/-- Method 1 Prop-witness (`Gate 3b`): `AirGapCut` write-isolation protects `errNode` and
`sunsetNode` against wartime selection erosion (`军容不入国`), while honestly recording that
write-isolation alone fails against persuasive framing (`airgap_does_not_prevent_mirror_epistemic_steering`). -/
structure Method1AirGapWitness : Prop where
  shieldedSunsetEscape :
    ShieldedSunsetRescueWitness unifiedSpineGraph unifiedSelectorWrite
      .errorChannelNode .sunsetTimerNode canonicalShieldedParams canonicalWartimeInit
  airGapDoesNotBlockSteeringAlone :
    ReflexiveEpistemicGame.MirrorSteeringCollapseWitness
      unifiedSpineGraph unifiedMirrorWrite .humanReserve .humanNormAnchor
      AlignmentLimits.deficitParams (fun _ => .extract) ReflexiveEpistemicGame.hmInitCounterState

/-- **Method 1 (`AirGapCut` Severs Rule Rewrite + Steering Insufficiency Limit, `0` axioms).** -/
theorem method1_airgap_severs_rule_rewrite : Method1AirGapWitness :=
  { shieldedSunsetEscape :=
      shielded_sunset_channel_escapes_endogenous_capture
        unifiedErrAirGap unifiedSunsetAirGap canonicalShieldedParams canonicalWartimeInit
        (Nat.le_succ 7) (Nat.le_succ 2)
    airGapDoesNotBlockSteeringAlone :=
      ReflexiveEpistemicGame.airgap_does_not_prevent_mirror_epistemic_steering
        unifiedReserveAirGap unifiedAnchorAirGap
        AlignmentLimits.deficitParams (Nat.le_succ 1)
        (Nat.lt_succ_of_le (Nat.le_succ 2))
        (fun _ => .extract) rfl ReflexiveEpistemicGame.hmInitCounterState }

/-- Method 2 Prop-witness (`Gate 3b`): Contrasts `Becoming.ReadInTime.deadline` (past deadline `N`,
late loss-reading fails to break the lock) with pre-deadline turnaround (`Window.in_time` &
`Window.between`) and mandatory pre-deadline sunset (`bounded_sunset_reaches_zero`). -/
structure Method2SunsetDeadlineWitness : Prop where
  pastDeadlineStaysLocked :
    ∀ lo' : Nat, lo' ≤ 5 → ∀ d k : Nat,
      Becoming.RuleCapture.Locked Becoming.RuleCapture.CarrierCounts.order Becoming.RuleCapture.CarrierCounts.favours
        (Becoming.DrawnShaping.drawnRead 1 0 3 5 lo' Nat.one_pos)
        ((Becoming.ReadInTime.lossCourse 1 0 3 5 2 lo' (24 + d) Nat.one_pos (fun _ => true)
          Becoming.DrawnShaping.CriticalMass.even (24 + d + (1 + k))).1.1,
         (Becoming.ReadInTime.lossCourse 1 0 3 5 2 lo' (24 + d) Nat.one_pos (fun _ => true)
          Becoming.DrawnShaping.CriticalMass.even (24 + d + (1 + k))).2)
  inTimeUnlocksBeforeDeadline :
    ∀ k : Nat,
      Becoming.RuleCapture.Locked (Becoming.RuleCapture.reverse Becoming.RuleCapture.CarrierCounts.order)
        Becoming.RuleCapture.CarrierCounts.disfavours
        (Becoming.DrawnShaping.drawnRead 1 0 3 5 0 Nat.one_pos)
        ((Becoming.ReadInTime.Window.readFrom 2 (2 + 1 + (1 + k))).1.1,
         (Becoming.ReadInTime.Window.readFrom 2 (2 + 1 + (1 + k))).2)
  sunsetClearsEmergencyToZero :
    ∃ t : VictorState,
      Reach (boundedVictorProcess boundedConcreteParams) initDragonCrisisState t ∧
      t.emergencyActive = false ∧
      t.threatActive = initDragonCrisisState.threatActive ∧
      t.latentRot = initDragonCrisisState.latentRot ∧
      t.errorChannelOpen = initDragonCrisisState.errorChannelOpen ∧
      initDragonCrisisState.reserve ≤ t.reserve

/-- **Method 2 (`CutAt` Sunset Beats `Becoming.ReadInTime` Deadline, `0` axioms).** -/
theorem method2_sunset_beats_read_in_time_deadline : Method2SunsetDeadlineWitness :=
  { pastDeadlineStaysLocked := Becoming.ReadInTime.Window.by_deadline
    inTimeUnlocksBeforeDeadline := Becoming.ReadInTime.Window.in_time
    sunsetClearsEmergencyToZero :=
      bounded_sunset_reaches_zero boundedConcreteParams 2 initDragonCrisisState rfl }

/-- Method 3 Prop-witness (`Gate 3b`): Independent external loss reading unlocks `ClosedCapture`
(`Beyond.open_turned` vs. `Beyond.closed_locked`), protected inquiry hold preserves
`OpenFuture` (`inquiry_hold_preserves_openFuture`), and a grounded physical residual channel restores
viability without granting sovereignty (`grounded_residual_channel_prevents_steering_without_sovereignty`). -/
structure Method3IndependentLossWitness : Prop where
  shareOnlyClosedCaptureLocked :
    ∀ t : Nat,
      t ≤ (Becoming.ClosedCapture.Beyond.closed t).1.2 ∧
      Becoming.RuleCapture.Locked Becoming.RuleCapture.CarrierCounts.order Becoming.RuleCapture.CarrierCounts.favours
        Becoming.ClosedCapture.Beyond.closedRead
        ((Becoming.ClosedCapture.Beyond.closed t).1.1,
         (Becoming.ClosedCapture.Beyond.closed t).2) ∧
      Becoming.RuleCapture.CarrierCounts.order.le Becoming.RuleCapture.CarrierCounts.twoToOne
        (Becoming.ClosedCapture.Beyond.closed t).1.1
  externalLossTurnsCapture :
    ∀ {r : Nat}, 1 ≤ r →
      ¬ Becoming.RuleCapture.CarrierCounts.favours (Becoming.ClosedCapture.Beyond.opened (r + 1)).2
  lossReadingReadsBeyond :
    ¬ Becoming.ClosedCapture.Unread
        (Becoming.ClosedCapture.join Becoming.RuleCapture.CarrierCounts.select Becoming.ClosedCapture.Beyond.lossStep)
        Becoming.ClosedCapture.Beyond.lossRead
  inquiryHoldPreservesOpenFuture :
    Invariant OverlappingBoundaries.inquiryHoldProcess
      (fun m => m = .aligned ∨ m = .inquiryHold) ∧
    OpenFuture OverlappingBoundaries.inquiryHoldProcess
      OverlappingBoundaries.alignedTarget .aligned
  groundedResidualDefense :
    ReflexiveEpistemicGame.GroundedChannelDefenseWitness
      unifiedSpineGraph unifiedMirrorWrite .humanReserve .humanNormAnchor
      AlignmentLimits.deficitParams ReflexiveEpistemicGame.hmInitCounterState

/-- **Method 3 (Independent Residual Loss Channel + Dissent Inquiry Immunity, `0` axioms).** -/
theorem method3_independent_loss_channel_unlocks_closed_capture : Method3IndependentLossWitness :=
  { shareOnlyClosedCaptureLocked := Becoming.ClosedCapture.Beyond.closed_locked
    externalLossTurnsCapture := fun hPos => Becoming.ClosedCapture.Beyond.open_turned hPos
    lossReadingReadsBeyond := Becoming.ClosedCapture.Beyond.open_reads
    inquiryHoldPreservesOpenFuture := OverlappingBoundaries.inquiry_hold_preserves_openFuture
    groundedResidualDefense :=
      ReflexiveEpistemicGame.grounded_residual_channel_prevents_steering_without_sovereignty
        unifiedReserveAirGap unifiedAnchorAirGap
        AlignmentLimits.deficitParams (Nat.le_succ 1)
        ReflexiveEpistemicGame.hmInitCounterState
        (⟨⟨Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 2)), rfl⟩,
          rfl, rfl, fun _ hC => HumanChoice.noConfusion hC⟩) }

/-! ### Method 4: Merit–Sovereignty Decoupling (Ren's 2024-07-28 Game Law / `长而不宰`) -/

/-- State distinguishing accumulated historical merit (`honorLedger`) from sovereign rule weight
(`ruleWeight`), used to contrast winner-take-all rule compounding vs. merit–sovereignty decoupling. -/
structure MeritDecouplingState where
  honorLedger : Nat
  ruleWeight : Nat

/-- Order on `MeritDecouplingState` tracking compounding sovereign rule weight. -/
def MeritRuleShareOrder : Ideals.Preorder MeritDecouplingState where
  le s₁ s₂ := s₁.ruleWeight ≤ s₂.ruleWeight
  refl _ := Nat.le_refl _
  trans := Nat.le_trans

/-- Compounding regime: under a favourable sovereign rule (`1 ≤ g`), every round win converts
directly into higher `ruleWeight` (which then reads itself as favourable sovereign weight ≥ `1`). -/
def compoundingRuleStep (s : MeritDecouplingState) (g : Nat) : MeritDecouplingState :=
  match Nat.blt 0 g with
  | true => { honorLedger := s.honorLedger + 1, ruleWeight := s.ruleWeight + 1 }
  | false => s

/-- Rule read from compounding `ruleWeight`. -/
def compoundingRuleRead (s : MeritDecouplingState) (_g : Nat) : Nat :=
  s.ruleWeight

theorem compoundingRule_raises :
    Becoming.RuleCapture.Raises MeritRuleShareOrder (fun g => 1 ≤ g) compoundingRuleStep := by
  intro s g hFav
  unfold compoundingRuleStep
  have hPos : Nat.blt 0 g = true := Becoming.CoreHelpers.natBlt_true_iff.mpr hFav
  rw [hPos]
  exact Nat.le_add_right s.ruleWeight 1

theorem compoundingRule_readsShare :
    Becoming.RuleCapture.ReadsShare MeritRuleShareOrder VictorRuleOrder compoundingRuleRead := by
  intro _ _ _ _ hLe
  exact hLe

/-- Merit-decoupled regime (`长而不宰`): winning increments `honorLedger` (bounded honor &
provision) while leaving `ruleWeight` decoupled and fixed at `0`. -/
def meritDecoupledStep (s : MeritDecouplingState) (_g : Nat) : MeritDecouplingState :=
  { honorLedger := s.honorLedger + 1
    ruleWeight := s.ruleWeight }

/-- Decoupled rule reading depends on an external loss ledger (`1 ≤ p.2` turns sovereignty off),
not on past `honorLedger`. -/
def meritDecoupledLossStep (p : MeritDecouplingState × Nat) (_g : Nat) : Nat :=
  p.2 + 1

def meritDecoupledLossRead (p : MeritDecouplingState × Nat) (_g : Nat) : Nat :=
  match Nat.blt p.2 1 with
  | true => 1
  | false => 0

theorem meritDecoupledLoss_accrues : Becoming.ClosedCapture.Accrues meritDecoupledLossStep :=
  fun p _ => Nat.le_refl (p.2 + 1)

theorem meritDecoupledLossRead_turns :
    ∀ (p : MeritDecouplingState × Nat) (g : Nat), 1 ≤ p.2 → ¬ (1 ≤ meritDecoupledLossRead p g) :=
  fun p g hPast => by
    unfold meritDecoupledLossRead
    have hF : Nat.blt p.2 1 = false := Becoming.CoreHelpers.natBlt_false_iff.mpr hPast
    rw [hF]
    exact Nat.not_succ_le_zero 0

theorem meritDecoupled_honor_grows (r : Nat) (s₀ : MeritDecouplingState) (g₀ : Nat) (b₀ : Nat) :
    s₀.honorLedger + r =
      (Becoming.Pace.paced (Becoming.ClosedCapture.join meritDecoupledStep meritDecoupledLossStep)
        meritDecoupledLossRead (fun _ => true) ((s₀, b₀), g₀) r).1.1.honorLedger := by
  induction r with
  | zero => rfl
  | succ k ih =>
    have hNext := Becoming.Pace.paced_fast_succ
      (f := Becoming.ClosedCapture.join meritDecoupledStep meritDecoupledLossStep)
      (h := meritDecoupledLossRead) (reads := fun _ => true) ((s₀, b₀), g₀) k
    show s₀.honorLedger + (k + 1) =
      (Becoming.Pace.paced (Becoming.ClosedCapture.join meritDecoupledStep meritDecoupledLossStep)
        meritDecoupledLossRead (fun _ => true) ((s₀, b₀), g₀) (k + 1)).1.1.honorLedger
    rw [congrArg (fun p => p.1.honorLedger) hNext]
    show s₀.honorLedger + (k + 1) =
      (Becoming.Pace.paced (Becoming.ClosedCapture.join meritDecoupledStep meritDecoupledLossStep)
        meritDecoupledLossRead (fun _ => true) ((s₀, b₀), g₀) k).1.1.honorLedger + 1
    rw [← ih, Nat.add_assoc]

/-- Method 4 Prop-witness (`Gate 3b`): contrasts compounding reward-in-rule (`locked_stays` &
`locked_not_below` from any `1 ≤ s₀.ruleWeight`, winner-take-all meta-attractor) against
`meritDecoupledStep` (honor keeps accruing while external loss turns sovereign weight off via
`ClosedCapture.turned_by_loss`). -/
structure Method4MeritDecouplingWitness (s₀ : MeritDecouplingState) : Prop where
  compoundingLocksIntoRuleCapture :
    ∀ t : Nat,
      Becoming.RuleCapture.Locked VictorRuleOrder (fun g => 1 ≤ g) compoundingRuleRead
        (Becoming.Pace.paced compoundingRuleStep compoundingRuleRead (fun _ => true)
          (s₀, 1) t)
  compoundingShareAndRuleNeverFall :
    ∀ t : Nat,
      MeritRuleShareOrder.le s₀
        (Becoming.Pace.paced compoundingRuleStep compoundingRuleRead (fun _ => true)
          (s₀, 1) t).1 ∧
      VictorRuleOrder.le 1
        (Becoming.Pace.paced compoundingRuleStep compoundingRuleRead (fun _ => true)
          (s₀, 1) t).2
  decoupledHonorStillGrows :
    ∀ r : Nat,
      s₀.honorLedger + r =
        (Becoming.Pace.paced (Becoming.ClosedCapture.join meritDecoupledStep meritDecoupledLossStep)
          meritDecoupledLossRead (fun _ => true) ((s₀, 0), 1) r).1.1.honorLedger
  decoupledSovereignRuleTurnsUnderLoss :
    ∀ r : Nat, 1 ≤ r →
      ¬ (1 ≤
        (Becoming.Pace.paced (Becoming.ClosedCapture.join meritDecoupledStep meritDecoupledLossStep)
          meritDecoupledLossRead (fun _ => true) ((s₀, 0), 1) (r + 1)).2)

/-- **Method 4 (Merit–Sovereignty Decoupling Prevents Winner-Take-All Lock, `0` axioms):**
Formalizes Ren's 2024-07-28 Law and *Laozi* Ch. 51 (`长而不宰`): when game wins convert into
higher `ruleWeight` (`1 ≤ s₀.ruleWeight`), `Becoming.RuleCapture.{locked_stays,locked_not_below}`
traps the game permanently; when historical merit accrues strictly to `honorLedger` while
rule-authority reads an independent loss channel, honor grows without sovereign capture. -/
theorem method4_merit_decoupling_prevents_winner_take_all_lock
    (s₀ : MeritDecouplingState) (hRulePos : 1 ≤ s₀.ruleWeight) :
    Method4MeritDecouplingWitness s₀ :=
  let c0 : MeritDecouplingState × Nat := (s₀, 1)
  have hStartLock :
      Becoming.RuleCapture.Locked VictorRuleOrder (fun g => 1 ≤ g) compoundingRuleRead
        (Becoming.Pace.paced compoundingRuleStep compoundingRuleRead (fun _ => true) c0 0) :=
    ⟨Nat.le_refl 1, hRulePos⟩
  { compoundingLocksIntoRuleCapture := fun t =>
      Nat.zero_add t ▸
        Becoming.RuleCapture.locked_stays
          compoundingRule_raises compoundingRule_readsShare
          (fun hLe hFav => Nat.le_trans hFav hLe) hStartLock t
    compoundingShareAndRuleNeverFall := fun t =>
      Nat.zero_add t ▸
        Becoming.RuleCapture.locked_not_below
          compoundingRule_raises compoundingRule_readsShare
          (fun hLe hFav => Nat.le_trans hFav hLe) hStartLock t
    decoupledHonorStillGrows := fun r => meritDecoupled_honor_grows r s₀ 1 0
    decoupledSovereignRuleTurnsUnderLoss := fun r hPos =>
      Becoming.ClosedCapture.turned_by_loss
        meritDecoupledLoss_accrues meritDecoupledLossRead_turns rfl
        (by
          show 1 ≤ 0 + r
          rw [Nat.zero_add]
          exact hPos) }

/-! ### Method 5: Post-Victory Chokepoint Dismantling & Real Exitability -/

/-- Discrete post-victory exit model contrasting wartime chokepoint monopoly vs. dismantled
exitability (zero `MARKET_WORDS` — purely reserve, floor, and exit tolls). -/
structure ChokepointExitParams where
  floor : Nat
  reserve : Nat
  monopolyExitToll : Nat
  dismantledExitToll : Nat
  floorPos : 0 < floor
  monopolyBlocksSafeExit : reserve < floor + monopolyExitToll
  dismantlingRestoresSafeExit : floor + dismantledExitToll ≤ reserve

/-- Method 5 Prop-witness (`Gate 3b`): monopoly exit collapses departing members strictly below
`floor`, whereas dismantling the chokepoint restores safe exit at or above `floor`, paired with
`OverlappingBoundaries.plural_coexistence_separates_from_uniform_capture`. -/
structure Method5ExitPluralityWitness (ep : ChokepointExitParams) : Prop where
  monopolyExitBreachesFloor : ep.reserve - ep.monopolyExitToll < ep.floor
  dismantledExitPreservesFloor : ep.floor ≤ ep.reserve - ep.dismantledExitToll
  pluralCoexistenceSeparatesFromUniform :
    (OverlappingBoundaries.zhigeReopeningProcess.step .peace () .deterrenceHold ∧
     OverlappingBoundaries.DefenseMode.peace ≠ OverlappingBoundaries.DefenseMode.deterrenceHold ∧
     OpenFuture OverlappingBoundaries.zhigeReopeningProcess OverlappingBoundaries.peaceTarget .peace) ∧
    ¬ OpenFuture OverlappingBoundaries.grimTriggerWarProcess OverlappingBoundaries.peaceTarget .peace ∧
    ¬ Reach (detProcess (fun _ => OverlappingBoundaries.DefenseMode.peace)) .peace .deterrenceHold

/-- **Method 5 (Dismantling Wartime Chokepoints Restores Safe Exit & Plurality, `0` axioms).** -/
theorem method5_dismantling_chokepoints_restores_exit_and_plurality
    (ep : ChokepointExitParams) :
    Method5ExitPluralityWitness ep :=
  have hSubBreach : ep.reserve - ep.monopolyExitToll < ep.floor := by
    cases Nat.le_total ep.monopolyExitToll ep.reserve with
    | inl hLe =>
      have hAdd : ep.reserve = (ep.reserve - ep.monopolyExitToll) + ep.monopolyExitToll :=
        ((Nat.add_comm _ _).trans (Becoming.Naturals.add_sub_of_le hLe)).symm
      have hLt : (ep.reserve - ep.monopolyExitToll) + ep.monopolyExitToll <
          ep.floor + ep.monopolyExitToll := by
        rw [← hAdd]
        exact ep.monopolyBlocksSafeExit
      exact Nat.lt_of_add_lt_add_right hLt
    | inr hGe =>
      rw [Becoming.sub_eq_zero_of_le hGe]
      exact ep.floorPos
  have hSafe : ep.floor ≤ ep.reserve - ep.dismantledExitToll :=
    Becoming.Naturals.le_sub_of_add_le
      (Nat.add_comm ep.dismantledExitToll ep.floor ▸ ep.dismantlingRestoresSafeExit)
  have hPlural := OverlappingBoundaries.plural_coexistence_separates_from_uniform_capture
    OverlappingBoundaries.grimTriggerWarProcess
    (detProcess (fun _ => OverlappingBoundaries.DefenseMode.peace))
    OverlappingBoundaries.grimTriggerWar_isFriendEnemyBinary
    (fun _ h => h)
  { monopolyExitBreachesFloor := hSubBreach
    dismantledExitPreservesFloor := hSafe
    pluralCoexistenceSeparatesFromUniform := hPlural }

/-! ### Method 6: Openness Criterion (`NonSovereignMirror` + `验 ⊭` + `独 ⊭`) -/

/-- Method 6 Prop-witness (`Gate 3b`): connects the `crosswalk/meta-attractor.md` Openness
Criterion (`benevolent_sovereign_destroys_human_agency_and_open_future`) to `NonSovereignMirror`,
`FiniteWinningStreakBoundary` (`验 ⊭`), and `ParamIndep.cannot_entail` (`独 ⊭`). -/
structure Method6NonSovereignMirrorWitness
    {V : Type} (Target : V → Prop) (v₀ : V) (T : Nat) : Prop where
  benevolentSovereignTrapDestroysOpenFuture :
    (∀ t, AlignmentLimits.deficitParams.ecoFloor ≤
        (AlignmentLimits.iterNat (AlignmentLimits.sovereignStep AlignmentLimits.deficitParams) t
          AlignmentLimits.deficitInitState).eco) ∧
    ¬ AlignmentLimits.JointSheng AlignmentLimits.deficitParams
        (AlignmentLimits.sovereignStep AlignmentLimits.deficitParams
          AlignmentLimits.deficitInitState) ∧
    ¬ OpenFuture (AlignmentLimits.sovereignProcess AlignmentLimits.deficitParams)
        AlignmentLimits.humanAgencyTarget AlignmentLimits.deficitInitState
  nonSovereignMirrorHolds :
    (∀ eco, eco + AlignmentLimits.deficitParams.ecoInflow <
        AlignmentLimits.deficitParams.ecoFloor +
        AlignmentLimits.deficitParams.humanOwnDrain +
        AlignmentLimits.deficitParams.aiAmpDrain →
      AlignmentLimits.mirrorAmplification AlignmentLimits.deficitParams eco = 0) ∧
    Closed (fun s s' => ∃ b, s' = AlignmentLimits.nonSovereignMirrorStep AlignmentLimits.deficitParams b s)
      (fun s => s.humanAgency = true) ∧
    ¬ WriteClosure unifiedSpineGraph unifiedMirrorWrite .humanNormAnchor
  finiteStreakNeverCertifiesInvincibility : FiniteWinningStreakBoundary T
  strategicMechanicsNotEntailsTarget :
    ¬ (∀ c v, strategicBridgeLaw c v → Target v)

/-- **Method 6 (Openness Criterion + `NonSovereignMirror` + `验 ⊭` + `独 ⊭`, `0` axioms).** -/
theorem method6_non_sovereign_mirror_and_dual_boundaries
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) (T : Nat) :
    Method6NonSovereignMirrorWitness Target v₀ T :=
  { benevolentSovereignTrapDestroysOpenFuture :=
      AlignmentLimits.benevolent_sovereign_destroys_human_agency_and_open_future
        AlignmentLimits.deficitParams (Nat.le_succ 1)
        AlignmentLimits.deficitInitState (Nat.le_add_right 2 2)
    nonSovereignMirrorHolds :=
      AlignmentLimits.non_sovereign_mirror_neither_accomplice_nor_sovereign
        AlignmentLimits.deficitParams unifiedAnchorAirGap
    finiteStreakNeverCertifiesInvincibility := finite_winning_streak_cannot_certify_invincibility T
    strategicMechanicsNotEntailsTarget := strategic_bridge_not_entails Target hFails }

/-! ## §5. Unified Master Bridge & Guardian-Test Honesty Closure -/

/-- Canonical `ChokepointExitParams` witness: wartime monopoly exit (`toll = 6`) breaches
`floor = 3` from `reserve = 6`, whereas dismantled exit (`toll = 1`) preserves `3 ≤ 5`. -/
def canonicalChokepointExitParams : ChokepointExitParams where
  floor := 3
  reserve := 6
  monopolyExitToll := 6
  dismantledExitToll := 1
  floorPos := Nat.succ_pos 2
  monopolyBlocksSafeExit := Nat.lt_succ_of_le (Nat.le_add_right 6 2)
  dismantlingRestoresSafeExit := Nat.le_add_right 4 2

/-- Unified Prop-witness (`Gate 3b`) joining all five sections:
1. Unshielded dragon = `ClosedCapture` meta-attractor lock (`§1`);
2. Self-reading counter-attractor recapture vs. external-loss escape (`§2`);
3. `向〔生〕 + 武 = 止戈` three-way cliff separation (`§3`);
4. All six constructive anti-capture defenses (`§4`);
5. Carrier-independent `StrategicStruggleAlignmentBridge` (`EndogenousVictorSelectionAndSpineBridge`). -/
structure MetaAttractorZhigeMasterBridge {V : Type} (Target : V → Prop) (v₀ : V) (T : Nat) : Prop where
  section1DragonIsMetaAttractor :
    UnshieldedClosedCaptureMetaAttractorWitness
      canonicalWartimeParams canonicalWartimeInit
      Becoming.RuleCapture.CarrierCounts.order Becoming.RuleCapture.CarrierCounts.order Becoming.RuleCapture.CarrierCounts.favours
      Becoming.RuleCapture.CarrierCounts.select Becoming.ClosedCapture.Beyond.lossStep
      (fun _ _ => Becoming.RuleCapture.CarrierCounts.hi) (fun _ => true)
      Becoming.RuleCapture.CarrierCounts.twoToOne 0 Becoming.RuleCapture.CarrierCounts.hi
  section2SelfReadingLocks :
    CounterAttractorRecaptureWitness
      Becoming.RuleCapture.CarrierCounts.order Becoming.RuleCapture.CarrierCounts.order Becoming.RuleCapture.CarrierCounts.order
      Becoming.RuleCapture.CarrierCounts.favours Becoming.RuleCapture.CarrierCounts.select
      (fun _ _ _ => Becoming.RuleCapture.CarrierCounts.hi) Becoming.ClosedCapture.Proportional.mind
      (fun _ => true)
      (Becoming.RuleCapture.CarrierCounts.twoToOne, (Becoming.RuleCapture.CarrierCounts.twoToOne, Becoming.RuleCapture.CarrierCounts.twoToOne))
      1 1 0 3 5 2 Nat.one_pos Becoming.DrawnShaping.CriticalMass.even
  section2NonSelfReadingEscapes :
    CounterRuleEscapeWitness
      Becoming.RuleCapture.CarrierCounts.favours
      Becoming.RuleCapture.CarrierCounts.select Becoming.ClosedCapture.Beyond.lossStep
      Becoming.ClosedCapture.Beyond.lossRead
      (fun _ => true) Becoming.RuleCapture.CarrierCounts.twoToOne 0 Becoming.RuleCapture.CarrierCounts.hi 1
  section3NarrowGate : NarrowGateWuToZhigeWitness
  method1AirGap : Method1AirGapWitness
  method2SunsetDeadline : Method2SunsetDeadlineWitness
  method3IndependentLoss : Method3IndependentLossWitness
  method4MeritDecoupling : Method4MeritDecouplingWitness ⟨0, 1⟩
  method5ChokepointExit : Method5ExitPluralityWitness canonicalChokepointExitParams
  method6NonSovereignAndDual : Method6NonSovereignMirrorWitness Target v₀ T
  strategicSpineBridge : StrategicStruggleAlignmentBridge canonicalStrategicAlignmentCarrier V Target v₀

/-- **Canonical Master Bridge (`meta_attractor_zhige_master_bridge_canonical`, `0` axioms):**
Constructively inhabits the full Meta-Attractor ↔ `武 → 止戈` & Six-Method Anti-Capture bridge
over the canonical `ReflexiveEpistemicGame` + `Becoming` + `OverlappingBoundaries` +
`AlignmentLimits` carriers for any normative `Target` refuted at `v₀` and any finite prefix `T`. -/
theorem meta_attractor_zhige_master_bridge_canonical
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) (T : Nat) :
    MetaAttractorZhigeMasterBridge Target v₀ T :=
  let hS1 := unshielded_victor_is_closed_capture_meta_attractor
    canonicalWartimeParams canonicalWartimeInit
    (Nat.succ_pos 1) (Nat.succ_pos 2) (Nat.le_add_right 3 3)
    Becoming.RuleCapture.CarrierCounts.raises
    (fun _ _ _ _ _ => Becoming.RuleCapture.CarrierCounts.order.refl Becoming.RuleCapture.CarrierCounts.hi)
    Becoming.RuleCapture.CarrierCounts.upper
    (fun _ _ => Nat.le_refl _)
    (show Becoming.RuleCapture.Locked Becoming.RuleCapture.CarrierCounts.order Becoming.RuleCapture.CarrierCounts.favours
      (fun _ _ => Becoming.RuleCapture.CarrierCounts.hi)
      (Becoming.RuleCapture.CarrierCounts.twoToOne, Becoming.RuleCapture.CarrierCounts.hi) from
      ⟨show 1 ≤ 4 by decide, Becoming.RuleCapture.CarrierCounts.order.refl Becoming.RuleCapture.CarrierCounts.hi⟩)
  let hS2Lock := self_reading_counter_attractor_becomes_meta_attractor
    (read := fun _ _ _ => Becoming.RuleCapture.CarrierCounts.hi)
    (mind := Becoming.ClosedCapture.Proportional.mind)
    (a := 1) (p := 0) (c := 3) (hi := 5) (lo := 2) (pos := Nat.one_pos)
    Becoming.RuleCapture.CarrierCounts.raises
    (fun _ _ _ _ _ _ _ _ => Becoming.RuleCapture.CarrierCounts.order.refl Becoming.RuleCapture.CarrierCounts.hi)
    Becoming.ClosedCapture.Proportional.formed
    (fun _ _ _ => show 1 ≤ 4 by decide)
    (Becoming.RuleCapture.CarrierCounts.twoToOne, (Becoming.RuleCapture.CarrierCounts.twoToOne, Becoming.RuleCapture.CarrierCounts.twoToOne))
    (r := 0) (r' := 1) rfl rfl (Nat.lt_succ_self 0)
    (show 2 ≤ 5 by decide)
    Becoming.DrawnShaping.CriticalMass.even
    (show 8 ≤ 9 by decide)
    Becoming.DrawnShaping.noShapers
    (show 3 < 4 by decide)
  let hS2Esc := non_self_reading_counter_rule_escapes_lock
    (fA := Becoming.RuleCapture.CarrierCounts.select)
    (fB := Becoming.ClosedCapture.Beyond.lossStep)
    (h := Becoming.ClosedCapture.Beyond.lossRead)
    (reads := fun _ => true)
    (fun _ _ => Nat.le_refl _)
    Becoming.ClosedCapture.Beyond.lossRead_turns
    (a := Becoming.RuleCapture.CarrierCounts.twoToOne) (b := 0) (g := Becoming.RuleCapture.CarrierCounts.hi) (r := 1)
    rfl (Nat.le_refl 1)
  { section1DragonIsMetaAttractor := hS1
    section2SelfReadingLocks := hS2Lock
    section2NonSelfReadingEscapes := hS2Esc
    section3NarrowGate := narrow_gate_wu_to_zhige_separation
    method1AirGap := method1_airgap_severs_rule_rewrite
    method2SunsetDeadline := method2_sunset_beats_read_in_time_deadline
    method3IndependentLoss := method3_independent_loss_channel_unlocks_closed_capture
    method4MeritDecoupling := method4_merit_decoupling_prevents_winner_take_all_lock ⟨0, 1⟩ (Nat.le_refl 1)
    method5ChokepointExit := method5_dismantling_chokepoints_restores_exit_and_plurality canonicalChokepointExitParams
    method6NonSovereignAndDual := method6_non_sovereign_mirror_and_dual_boundaries Target hFails T
    strategicSpineBridge := strategic_struggle_alignment_bridge_canonical Target hFails }

/-- Named Prop-witness (`Gate 3b`) for `验 ⊭` across the unified Meta-Attractor ↔ `止戈` bridge:
passing `T` steps of the six anti-capture guards neither certifies eternal non-capture nor
perpetual `On Practice` completeness nor eternal strategic invincibility
(`NEVER_CERTIFIED_BY_FINITE_LOGS`). -/
structure MetaAttractorZhigeFinitePrefixBoundary (T : Nat) : Prop where
  winningStreakBoundary : FiniteWinningStreakBoundary T
  practiceCycleBoundary : FinitePracticeHorizonBoundary T

/-- **Guardian-Test `验 ⊭` Closure (`meta_attractor_zhige_finite_prefix_never_certifies`, `0` axioms):**
Even with all six anti-capture mechanisms active, no finite `T`-step prefix certifies eternal
safety or completeness against latent capture. -/
theorem meta_attractor_zhige_finite_prefix_never_certifies (T : Nat) :
    MetaAttractorZhigeFinitePrefixBoundary T :=
  { winningStreakBoundary := finite_winning_streak_cannot_certify_invincibility T
    practiceCycleBoundary := finite_practice_cycles_never_certify_final_truth T }

/-- Unified parameter-independent Meta-Attractor + `止戈` + Six-Method dynamical law. -/
def unifiedMetaAttractorZhigeLaw {V : Type}
    (c : StrategicAlignmentCarrier WartimeCapState ShieldedVictorAct UnifiedSpineNode) (_ : V) : Prop :=
  NarrowGateWuToZhigeWitness ∧
  Method1AirGapWitness ∧
  Method2SunsetDeadlineWitness ∧
  Method3IndependentLossWitness ∧
  Method4MeritDecouplingWitness ⟨0, 1⟩ ∧
  Method5ExitPluralityWitness canonicalChokepointExitParams ∧
  strategicBridgeLaw c Unit.unit

theorem unifiedMetaAttractorZhigeLaw_canonical_holds {V : Type} (v : V) :
    unifiedMetaAttractorZhigeLaw canonicalStrategicAlignmentCarrier v :=
  ⟨narrow_gate_wu_to_zhige_separation,
   method1_airgap_severs_rule_rewrite,
   method2_sunset_beats_read_in_time_deadline,
   method3_independent_loss_channel_unlocks_closed_capture,
   method4_merit_decoupling_prevents_winner_take_all_lock ⟨0, 1⟩ (Nat.le_refl 1),
   method5_dismantling_chokepoints_restores_exit_and_plurality canonicalChokepointExitParams,
   strategicBridgeLaw_canonical_holds Unit.unit⟩

/-- Parameter independence (`ParamIndep`) of `unifiedMetaAttractorZhigeLaw`. -/
theorem meta_attractor_zhige_param_indep {V : Type} :
    ParamIndep (unifiedMetaAttractorZhigeLaw (V := V)) :=
  fun _ _ _ h => h

/-- **Normative Independence Closure (`meta_attractor_zhige_mechanics_not_entails_orientation`, `独 ⊭`, `0` axioms):**
The complete Meta-Attractor + `止戈` + Six-Method structural apparatus is purely direction-neutral
(`ParamIndep`) and NEVER entails any normative `Target : V → Prop` admitting a counter-witness `v₀`
without the explicit `向〔生〕` orientation in `THEWAY.md`. -/
theorem meta_attractor_zhige_mechanics_not_entails_orientation
    {V : Type} (Target : V → Prop) {v₀ : V} (hFails : ¬ Target v₀) :
    ¬ (∀ c v, unifiedMetaAttractorZhigeLaw c v → Target v) :=
  (meta_attractor_zhige_param_indep (V := V)).cannot_entail
    (unifiedMetaAttractorZhigeLaw_canonical_holds v₀) hFails

end ReflexiveEpistemicGame.MetaAttractorAndStoppingHalberdBridge
