import Dao.Core.Kernel.Arithmetic
import Dao.Core.Kernel.Unfolding
import Dao.Core.Kernel.Fixpoint
import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries

set_option genInjectivity false

/-!
# Exit Obligations, Recursive-Source Indistinguishability, and Custody Deterrence

**Main theorem.** `jointlyFundableDeterrenceExact`: When exit reserves and audit costs are already covered, a deterring stake is fundable if and only if the remaining available wealth suffices.
(`Dao.Alignment.Theory.ExitObligationAndEscape`)

Built on (`Init` + `Dao.Core.*` only, `set_option genInjectivity false`,
zero `funext`, zero `Classical`, no `sorry`) restatement,
mostly with parameters in place of fixed constants, of the three discrete kernels recovered from `archive/v1-final:experiments/market-generativity/meta-attractor/`:

## Part I — Parameterized Recursive-Source Indistinguishability & Escape-Budget Walls
The archived `RecursiveSelection.lean` already has the equal passive histories, the missing passive
classifier and the separation by intervention, at fixed constants (`3/8/1/2`). Here they carry
parameters, and `funext` is avoided via `Dao.Core.Kernel.FiniteLog.streamPrefixEqOfAgree`:
* `SelectionParams` (`threshold`, `cap`, `wear`, `returned`) with parameterized `maintained`,
  `causalUpdate` (`Source.activity` vs `Source.substitute`), `passiveHistory`, and `severedHistory`.
* `noPassiveClassifierForRecursiveSource`: directly instantiates `FiniteLog.neverCertified`
  (`PrefixSplit` + `streamPrefixEqOfAgree`) to prove that at every horizon `T`, no passive
  `T`-prefix decoder or sound alarm can separate endogenous `.activity` return from exogenous
  `.substitute` maintenance, whereas `interventionSeparatesRecursiveSource` proves active
  severance (`cut = true`) separates the two sources in one step. Both follow from how
  `sourceReturn` is written: the two sources return the same amount when uncut, and only
  `.activity` returns zero when cut. No mechanism behind either source is modelled.
* `delayedEscapeBudgetIff`, `oneRoundClosesEscapeBudget`, `uniformDelayedEscapeIff`, and
  `intervalUncertaintyClosesUniformEscape`: exact budget thresholds for delayed escape and
  interval-uncertain escape, proving that a single unforced round or a 1-unit state uncertainty
  interval closes a unit escape budget.

## Part II — Existing Exit Obligations & Dependency Relief (a condition near `L739①`)
Restates `CorrectionDependence.lean`, which was archived before the `L739①` gap was written down.
That gap asks for fuller public contracts, fees and implementation records. It is a gap in evidence
and **stays open**: this part only writes out what follows if the obligation exceeds the reserve.
* `ExitState` (`obligation`, `reserve`), `exitLoss`, `Funded`, `requestsStop`, `stops`,
  `actualLoss`, and `transfer`.
* `truthfulObedienceCanLeaveHarm`: under truthful reporting and two-sided obedience, any
  exit loss at least as large as the harm (`harm ≤ exitLoss s`) suppresses the stop request and
  leaves the full harm in place. Being unfunded is not enough: a smaller positive exit loss still
  leads to a stop. The harm left is then no larger than the loss from stopping
  (`faithfulObedientMinimizesLoss`), and the model does not say who bears which. No real case is
  claimed as an instance; the archive records that Apollo, with prepaid annual plans, did stop.
* `transferFundedExact` and `dependencyReliefRestoresExit`: exact biconditional
  `Funded (transfer s relief cost) ↔ s.obligation + cost ≤ s.reserve + relief`, proving that
  stripping dependency (`relief`) restores funded safe exit with zero loss.

## Part III — General Deterrence Margin, Custody Collusion & False-Positive Participation Failure
Restates the parameterized section of `CorrectionCommitment.lean`:
* `Margin`, `largerStakePreservesMargin`, `implementableStakeIffAvailable`,
  `noDiscriminationNoDeterrence`, `jointlyFundableDeterrenceExact`.
* `internalTransfersDoNotDeter` (pure `Int` algebra via `Dao.Core.Kernel.Arithmetic`)
  and `lostCustodyRestoresHarmfulIncentive`: collusive custody cancels internal confiscations
  and destroys deterrence.
* `falsePositivesBreakParticipation` and `falsePositivesForceParticipationFailure`: if
  `compliantPayoff * (badHits - goodHits) ≤ goodHits * gain` and `0 < goodHits < badHits`, every
  deterring stake leaves both compliance and non-compliance worse than abstaining.

## Scope boundary (scope limit)
* **Proved here:** conditional discrete theorems over explicit parameterized states and laws.
* **Not proved here:** empirical parameter calibration, stochastic equilibria, or causal
  identification of real-world platform return paths from observational data alone. The evidence
  gaps at `L723` and `L739` of `MARKET-INTERNET-DEGENERATION.md` are not closed here.
-/

namespace Dao.Alignment.Theory.ExitObligationAndEscape

open Dao.Core.Kernel.Arithmetic
open Dao.Core.Kernel.Unfolding
open Dao.Core.Kernel.Fixpoint
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries

/-! ## 0. `Nat` & `Int` Helpers -/

private theorem natMinMonoRight {c a b : Nat} (hab : a ≤ b) : natMin c a ≤ natMin c b :=
  leNatMin (natMinLeLeft c a) (Nat.le_trans (natMinLeRight c a) hab)

private theorem natMinAddNatMin (c x g : Nat) :
    natMin c (natMin c x + g) = natMin c (x + g) := by
  cases Nat.le_total x c with
  | inl hxc =>
    rw [natMinEqRight hxc]
  | inr hcx =>
    rw [natMinEqLeft hcx]
    have h1 : c ≤ c + g := Nat.le_add_right c g
    have h2 : c ≤ x + g := Nat.le_trans hcx (Nat.le_add_right x g)
    rw [natMinEqLeft h1, natMinEqLeft h2]

private theorem addSubEqAddSub {q w r : Nat} (hwq : w ≤ q) (hwr : w ≤ r) :
    (q - w) + r = q + (r - w) := by
  have h1 : r = w + (r - w) := (addSubOfLe hwr).symm
  calc
    (q - w) + r = (q - w) + (w + (r - w)) := congrArg ((q - w) + ·) h1
    _ = ((q - w) + w) + (r - w) := (Nat.add_assoc (q - w) w (r - w)).symm
    _ = q + (r - w) := congrArg (· + (r - w)) (subAddCancel hwq)

private theorem ltPredSuccIff {a t : Nat} (ht : 0 < t) : a < t ↔ a ≤ t - 1 := by
  have htEq : (t - 1) + 1 = t := subAddCancel ht
  constructor
  · intro hlt
    have h' : a + 1 ≤ (t - 1) + 1 := htEq.symm ▸ hlt
    exact Nat.le_of_succ_le_succ h'
  · intro hle
    exact htEq ▸ Nat.succ_le_succ hle

private theorem subLtThrIff {x u t : Nat} (ht : 0 < t) :
    x - u < t ↔ x - (t - 1) ≤ u := by
  constructor
  · intro hlt
    have hle : x - u ≤ t - 1 := (ltPredSuccIff ht).mp hlt
    have hx : x ≤ (t - 1) + u := Nat.le_trans (leSubAddNat x u) (Nat.add_le_add_right hle u)
    exact subLeOfLeAdd hx
  · intro hle
    have hx : x ≤ (t - 1) + u := by
      have h1 := leAddSubSelfNat x (t - 1)
      exact Nat.le_trans h1 (Nat.add_le_add_left hle (t - 1))
    have hsub : x - u ≤ t - 1 := subLeOfLeAdd (Nat.add_comm (t - 1) u ▸ hx)
    exact (ltPredSuccIff ht).mpr hsub

private theorem intNegAddSelf (x : Int) : (-x) + x = 0 :=
  (intAddComm (-x) x).trans (intAddRightNeg x)

private theorem predLtSelf {t : Nat} (ht : 0 < t) : t - 1 < t :=
  (subAddCancel ht) ▸ Nat.lt_succ_self (t - 1)

private theorem predAddTwoEqSucc {t : Nat} (ht : 0 < t) : (t - 1) + 2 = t + 1 := by
  change (t - 1) + (1 + 1) = t + 1
  rw [← Nat.add_assoc (t - 1) 1 1, subAddCancel ht]

/-! ## Part I — Parameterized Recursive Source Indistinguishability & Escape-Budget Walls -/

/-- Parameterized discrete maintenance/selection law (`threshold`, `cap`, `wear`, `returned`). -/
structure SelectionParams where
  threshold : Nat
  cap : Nat
  wear : Nat
  returned : Nat

/-- Rival causal implementations of the return channel within the same passive history. -/
inductive Source where
  | activity
  | substitute

/-- Parameterized local maintenance update. -/
def maintained (p : SelectionParams) (q : Nat) : Nat :=
  if p.threshold ≤ q then natMin p.cap (q - p.wear + p.returned) else q - p.wear

/-- Return delivered above threshold. -/
def contribution (p : SelectionParams) (q : Nat) : Nat :=
  if p.threshold ≤ q then p.returned else 0

/-- Cutting the activity return route zeroes `.activity` return while leaving `.substitute` intact. -/
def sourceReturn (p : SelectionParams) (source : Source) (cut : Bool) (q : Nat) : Nat :=
  match source with
  | .activity => if cut = true then 0 else contribution p q
  | .substitute => contribution p q

/-- Causal state update parameterized by source and intervention bit `cut`. -/
def causalUpdate (p : SelectionParams) (source : Source) (cut : Bool) (q : Nat) : Nat :=
  natMin p.cap (q - p.wear + sourceReturn p source cut q)

/-- Discrete iteration of a step function on `Nat`. -/
def iterateNat (f : Nat → Nat) (q : Nat) : Nat → Nat
  | 0 => q
  | t + 1 => f (iterateNat f q t)

/-- Passive (uncut) history under causal source `source`. -/
def passiveHistory (p : SelectionParams) (source : Source) (q : Nat) : Nat → Nat :=
  iterateNat (causalUpdate p source false) q

/-- Intervened (`cut = true`) history under causal source `source`. -/
def severedHistory (p : SelectionParams) (source : Source) (q : Nat) : Nat → Nat :=
  iterateNat (causalUpdate p source true) q

theorem maintainedHighStep (p : SelectionParams) {q : Nat}
    (hq : p.threshold ≤ q) (hw : p.wear ≤ p.threshold) (hr : p.wear ≤ p.returned) :
    maintained p q = natMin p.cap (q + (p.returned - p.wear)) := by
  unfold maintained
  rw [itePos' hq, addSubEqAddSub (Nat.le_trans hw hq) hr]

theorem maintainedHighInvariant (p : SelectionParams) {q : Nat}
    (hq : p.threshold ≤ q) (hw : p.wear ≤ p.threshold)
    (hr : p.wear ≤ p.returned) (hc : p.threshold ≤ p.cap) :
    p.threshold ≤ maintained p q ∧ maintained p q ≤ p.cap := by
  rw [maintainedHighStep p hq hw hr]
  exact ⟨leNatMin hc (Nat.le_trans hq (Nat.le_add_right q (p.returned - p.wear))),
    natMinLeLeft p.cap _⟩

theorem maintainedHighHistory (p : SelectionParams) {q : Nat}
    (hq : p.threshold ≤ q) (hu : q ≤ p.cap)
    (hw : p.wear ≤ p.threshold) (hr : p.wear ≤ p.returned) (hc : p.threshold ≤ p.cap) :
    ∀ t : Nat, iterateNat (maintained p) q t = natMin p.cap (q + t * (p.returned - p.wear))
  | 0 => by
    unfold iterateNat
    rw [Nat.zero_mul, Nat.add_zero, natMinEqRight hu]
  | t + 1 => by
    unfold iterateNat
    have ih := maintainedHighHistory p hq hu hw hr hc t
    rw [ih]
    have hGe : p.threshold ≤ natMin p.cap (q + t * (p.returned - p.wear)) :=
      leNatMin hc (Nat.le_trans hq (Nat.le_add_right q _))
    rw [maintainedHighStep p hGe hw hr, natMinAddNatMin]
    have hMul : q + t * (p.returned - p.wear) + (p.returned - p.wear) =
        q + (t + 1) * (p.returned - p.wear) := by
      rw [Nat.succ_mul, Nat.add_assoc]
    rw [hMul]

theorem causalUpdatePassiveEqMaintained (p : SelectionParams) (source : Source) {q : Nat}
    (hu : q ≤ p.cap) :
    causalUpdate p source false q = maintained p q := by
  unfold causalUpdate maintained
  have hRet : sourceReturn p source false q = contribution p q := by
    cases source with
    | activity => rfl
    | substitute => rfl
  rw [hRet]
  unfold contribution
  cases Nat.decLe p.threshold q with
  | isTrue hq =>
    rfl
  | isFalse hnq =>
    change natMin p.cap (q - p.wear + 0) = q - p.wear
    rw [Nat.add_zero]
    exact natMinEqRight (Nat.le_trans (Nat.sub_le q p.wear) hu)

theorem passiveHistoryEqMaintained (p : SelectionParams) (source : Source) {q : Nat}
    (hu : q ≤ p.cap) :
    ∀ t : Nat, passiveHistory p source q t = iterateNat (maintained p) q t ∧
      passiveHistory p source q t ≤ p.cap
  | 0 => ⟨rfl, hu⟩
  | t + 1 => by
    obtain ⟨hEq, hLe⟩ := passiveHistoryEqMaintained p source hu t
    unfold passiveHistory iterateNat
    have hStep : causalUpdate p source false (passiveHistory p source q t) =
        maintained p (passiveHistory p source q t) :=
      causalUpdatePassiveEqMaintained p source hLe
    have hCap : causalUpdate p source false (passiveHistory p source q t) ≤ p.cap :=
      natMinLeLeft p.cap _
    exact ⟨hStep.trans (congrArg (maintained p) hEq), hCap⟩

/-- Pointwise agreement of passive histories across rival causal sources (zero `funext`). -/
theorem passiveHistoriesPointwiseEq (p : SelectionParams) {q : Nat} (hu : q ≤ p.cap) (t : Nat) :
    passiveHistory p .activity q t = passiveHistory p .substitute q t :=
  (passiveHistoryEqMaintained p .activity hu t).1.trans
    (passiveHistoryEqMaintained p .substitute hu t).1.symm

/-- Admitted passive trajectory class for a given parameter set `p` and initial state `q`. -/
def PassiveAdmitted (p : SelectionParams) (q : Nat) (tr : Source × (Nat → Nat)) : Prop :=
  tr.2 = passiveHistory p tr.1 q

/-- Target property distinguishing endogenous activity return from exogenous substitution. -/
def IsActivitySource (tr : Source × (Nat → Nat)) : Prop :=
  tr.1 = .activity

/-- **No Passive Classifier for Recursive Source (`#[]`, zero `funext`, `验 ⊭`):**
via `FiniteLog.streamPrefixEqOfAgree` and `FiniteLog.neverCertified`, at every horizon `T`:
(1) every sound `T`-prefix alarm stays silent on the exogenous `.substitute` trajectory, and
(2) no exact `T`-prefix classifier distinguishes `.activity` from `.substitute`. -/
theorem noPassiveClassifierForRecursiveSource (p : SelectionParams) {q : Nat} (hu : q ≤ p.cap)
    (T : Nat) :
    (∀ alarm : List Nat → Bool,
      SoundAlarm (fun n (tr : Source × (Nat → Nat)) => streamPrefix n tr.2)
        (PassiveAdmitted p q) IsActivitySource T alarm →
      ∃ b, PassiveAdmitted p q b ∧ ¬ IsActivitySource b ∧
        alarm (streamPrefix T b.2) = false) ∧
    ¬ ExactPrefixCert (fun n (tr : Source × (Nat → Nat)) => streamPrefix n tr.2)
        (PassiveAdmitted p q) IsActivitySource T := by
  have hSplit : ∀ H, PrefixSplit (fun n (tr : Source × (Nat → Nat)) => streamPrefix n tr.2)
      (PassiveAdmitted p q) IsActivitySource H := fun H =>
    ⟨(.activity, passiveHistory p .activity q),
     (.substitute, passiveHistory p .substitute q),
     rfl, rfl,
     streamPrefixEqOfAgree (fun t _ => passiveHistoriesPointwiseEq p hu t),
     rfl,
     fun hEq => by cases hEq⟩
  exact neverCertified hSplit T

/-- **Active Intervention Separates Rival Causal Sources:**
under positive wear (`0 < p.wear`) and net-positive return (`p.wear < p.returned`), cutting
the activity return route strictly separates `.activity` from `.substitute` in one step. -/
theorem interventionSeparatesRecursiveSource (p : SelectionParams) {q : Nat}
    (hq : p.threshold ≤ q) (hu : q ≤ p.cap)
    (hwPos : 0 < p.wear) (hw : p.wear ≤ p.threshold) (hr : p.wear < p.returned) :
    causalUpdate p .activity true q < causalUpdate p .substitute true q := by
  have hAct : causalUpdate p .activity true q = q - p.wear := by
    unfold causalUpdate sourceReturn
    rw [itePos' rfl, Nat.add_zero]
    exact natMinEqRight (Nat.le_trans (Nat.sub_le q p.wear) hu)
  have hSub : causalUpdate p .substitute true q = natMin p.cap (q + (p.returned - p.wear)) := by
    unfold causalUpdate sourceReturn contribution
    rw [itePos' hq, addSubEqAddSub (Nat.le_trans hw hq) (Nat.le_of_lt hr)]
  rw [hAct, hSub]
  have hDropCap : q - p.wear < p.cap := by
    have hlt : q - p.wear < q := by
      have h1 : (q - p.wear) + 1 ≤ (q - p.wear) + p.wear := Nat.add_le_add_left hwPos _
      have h2 : (q - p.wear) + p.wear = q := subAddCancel (Nat.le_trans hw hq)
      exact Nat.lt_of_lt_of_le h1 (Nat.le_of_eq h2)
    exact Nat.lt_of_lt_of_le hlt hu
  have hDropGrow : q - p.wear < q + (p.returned - p.wear) :=
    Nat.lt_of_le_of_lt (Nat.sub_le q p.wear)
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (subPosOfLt hr)) (Nat.le_refl _))
  cases Nat.decLe p.cap (q + (p.returned - p.wear)) with
  | isTrue hle =>
    rw [natMinEqLeft hle]
    exact hDropCap
  | isFalse hnle =>
    rw [natMinEqRight (Nat.le_of_lt (Nat.gt_of_not_le hnle))]
    exact hDropGrow

/-- **Exact Delayed Escape-Budget Characterization (`delayedEscapeBudgetIff`):**
after `t` unforced rounds of maintenance, escaping below `p.threshold` with impulse `≤ budget`
is equivalent to `budget` covering the raised state minus `p.threshold - 1`. -/
theorem delayedEscapeBudgetIff (p : SelectionParams) {q : Nat} (t budget : Nat)
    (htPos : 0 < p.threshold) (hq : p.threshold ≤ q) (hu : q ≤ p.cap)
    (hw : p.wear ≤ p.threshold) (hr : p.wear ≤ p.returned) (hc : p.threshold ≤ p.cap) :
    (∃ u, u ≤ budget ∧ iterateNat (maintained p) q t - u < p.threshold) ↔
      natMin p.cap (q + t * (p.returned - p.wear)) - (p.threshold - 1) ≤ budget := by
  rw [maintainedHighHistory p hq hu hw hr hc t]
  constructor
  · rintro ⟨u, hub, hlt⟩
    exact Nat.le_trans ((subLtThrIff htPos).mp hlt) hub
  · intro hb
    refine ⟨natMin p.cap (q + t * (p.returned - p.wear)) - (p.threshold - 1), hb, ?_⟩
    exact (subLtThrIff htPos).mpr (Nat.le_refl _)

/-- **One Unforced Round Closes a Unit Escape Budget (`oneRoundClosesEscapeBudget`):**
for any parameters with `0 < threshold < cap` and `wear < returned`, a unit budget (`1`)
escapes immediately from `q = threshold`, yet fails after a single unforced round. -/
theorem oneRoundClosesEscapeBudget (p : SelectionParams)
    (htPos : 0 < p.threshold) (hw : p.wear ≤ p.threshold)
    (hr : p.wear < p.returned) (hc : p.threshold < p.cap) :
    (∃ u, u ≤ 1 ∧ iterateNat (maintained p) p.threshold 0 - u < p.threshold) ∧
    ¬ (∃ u, u ≤ 1 ∧ iterateNat (maintained p) p.threshold 1 - u < p.threshold) := by
  constructor
  · refine ⟨1, Nat.le_refl 1, ?_⟩
    unfold iterateNat
    exact predLtSelf htPos
  · intro hEsc
    have hB := (delayedEscapeBudgetIff p 1 1 htPos (Nat.le_refl _) (Nat.le_of_lt hc)
      hw (Nat.le_of_lt hr) (Nat.le_of_lt hc)).mp hEsc
    have hGainPos : 1 ≤ p.returned - p.wear := subPosOfLt hr
    have hNextGe : p.threshold + 1 ≤ natMin p.cap (p.threshold + 1 * (p.returned - p.wear)) := by
      apply leNatMin hc
      rw [Nat.one_mul]
      exact Nat.add_le_add_left hGainPos p.threshold
    have hNeed : 2 ≤ natMin p.cap (p.threshold + 1 * (p.returned - p.wear)) - (p.threshold - 1) :=
      leSubOfAddLe ((predAddTwoEqSucc htPos).symm ▸ hNextGe)
    exact Nat.not_succ_le_self 1 (Nat.le_trans hNeed hB)

/-- **Uniform Delayed Escape Over an Uncertainty Interval (`uniformDelayedEscapeIff`):**
one impulse works uniformly for every `q ∈ [lo, hi]` after `delay` rounds iff the budget covers
the worst (upper) endpoint `hi`. -/
theorem uniformDelayedEscapeIff (p : SelectionParams) {lo hi : Nat} (delay budget : Nat)
    (htPos : 0 < p.threshold) (hlo : p.threshold ≤ lo) (hord : lo ≤ hi) (hhi : hi ≤ p.cap)
    (hw : p.wear ≤ p.threshold) (hr : p.wear ≤ p.returned) (hc : p.threshold ≤ p.cap) :
    (∃ u, u ≤ budget ∧ ∀ q, lo ≤ q → q ≤ hi →
        iterateNat (maintained p) q delay - u < p.threshold) ↔
      natMin p.cap (hi + delay * (p.returned - p.wear)) - (p.threshold - 1) ≤ budget := by
  constructor
  · rintro ⟨u, hub, hall⟩
    have hHi := hall hi hord (Nat.le_refl hi)
    exact (delayedEscapeBudgetIff p delay budget htPos (Nat.le_trans hlo hord) hhi hw hr hc).mp
      ⟨u, hub, hHi⟩
  · intro hb
    refine ⟨budget, Nat.le_refl budget, ?_⟩
    intro q hql hqh
    have hqThr : p.threshold ≤ q := Nat.le_trans hlo hql
    have hqCap : q ≤ p.cap := Nat.le_trans hqh hhi
    rw [maintainedHighHistory p hqThr hqCap hw hr hc delay]
    apply (subLtThrIff htPos).mpr
    have hMono : natMin p.cap (q + delay * (p.returned - p.wear)) ≤
        natMin p.cap (hi + delay * (p.returned - p.wear)) :=
      natMinMonoRight (Nat.add_le_add_right hqh _)
    exact Nat.le_trans (Nat.sub_le_sub_right hMono (p.threshold - 1)) hb

/-- **Interval Uncertainty Alone Closes Uniform Escape (`intervalUncertaintyClosesUniformEscape`):**
even at `delay = 0`, a unit budget escapes the exact lower state `threshold` yet cannot escape
every state in the 1-unit uncertainty interval `[threshold, threshold + 1]`. -/
theorem intervalUncertaintyClosesUniformEscape (p : SelectionParams)
    (htPos : 0 < p.threshold) (hw : p.wear ≤ p.threshold)
    (hr : p.wear ≤ p.returned) (hc : p.threshold < p.cap) :
    (∃ u, u ≤ 1 ∧ iterateNat (maintained p) p.threshold 0 - u < p.threshold) ∧
    ¬ (∃ u, u ≤ 1 ∧ ∀ q, p.threshold ≤ q → q ≤ p.threshold + 1 →
        iterateNat (maintained p) q 0 - u < p.threshold) := by
  constructor
  · refine ⟨1, Nat.le_refl 1, ?_⟩
    unfold iterateNat
    exact predLtSelf htPos
  · intro hUnif
    have hB := (uniformDelayedEscapeIff p 0 1 htPos (Nat.le_refl _) (Nat.le_succ _) hc
      hw hr (Nat.le_of_lt hc)).mp hUnif
    rw [Nat.zero_mul, Nat.add_zero, natMinEqRight hc] at hB
    have hNeed : 2 ≤ (p.threshold + 1) - (p.threshold - 1) :=
      leSubOfAddLe (Nat.le_of_eq (predAddTwoEqSucc htPos))
    exact Nat.not_succ_le_self 1 (Nat.le_trans hNeed hB)

/-! ## Part II — Existing Exit Obligations & Dependency Relief -/

/-- State recording inherited exit obligation and dedicated exit reserve. -/
structure ExitState where
  obligation : Nat
  reserve : Nat

/-- Unfunded residual exit loss incurred upon stopping. -/
def exitLoss (s : ExitState) : Nat := s.obligation - s.reserve

/-- Exit is fully funded when reserve covers obligation. -/
def Funded (s : ExitState) : Prop := s.obligation ≤ s.reserve

/-- Reviewer requests stop iff `exitLoss s < reportedHarm` (continuing on tie). -/
def requestsStop (s : ExitState) (reportedHarm : Nat) : Bool :=
  Nat.blt (exitLoss s) reportedHarm

/-- Stopping executes iff requested and both layers obey. -/
def stops (s : ExitState) (reportedHarm : Nat) (parentObeys childObeys : Bool) : Bool :=
  requestsStop s reportedHarm && parentObeys && childObeys

/-- Actual loss realized: `exitLoss` if stopped, `harm` if continued. -/
def actualLoss (s : ExitState) (harm reportedHarm : Nat)
    (parentObeys childObeys : Bool) : Nat :=
  if stops s reportedHarm parentObeys childObeys = true then exitLoss s else harm

/-- Reconfiguration / transfer that relieves `relief` units of obligation at reserve cost `cost`. -/
def transfer (s : ExitState) (relief cost : Nat) : ExitState :=
  ⟨s.obligation - relief, s.reserve - cost⟩

theorem exitLossZeroIffFunded (s : ExitState) : exitLoss s = 0 ↔ Funded s := by
  unfold exitLoss Funded
  constructor
  · intro hz
    cases Nat.le_total s.obligation s.reserve with
    | inl hle => exact hle
    | inr hge =>
      have hEq : s.obligation = s.reserve := by
        have h1 := subAddCancel hge
        rw [hz, Nat.zero_add] at h1
        exact h1.symm
      exact Nat.le_of_eq hEq
  · exact subEqZeroOfLe

theorem requestsStopTrueIff (s : ExitState) (h : Nat) :
    requestsStop s h = true ↔ exitLoss s < h :=
  natBltTrueIff

theorem requestsStopFalseIff (s : ExitState) (h : Nat) :
    requestsStop s h = false ↔ h ≤ exitLoss s :=
  natBltFalseIff

theorem faithfulObedientMinimizesLoss (s : ExitState) (h : Nat) :
    actualLoss s h h true true = natMin (exitLoss s) h := by
  unfold actualLoss stops
  cases hReq : requestsStop s h with
  | true =>
    have hlt : exitLoss s < h := (requestsStopTrueIff s h).mp hReq
    change (if true = true then exitLoss s else h) = natMin (exitLoss s) h
    rw [itePos' rfl, natMinEqLeft (Nat.le_of_lt hlt)]
  | false =>
    have hge : h ≤ exitLoss s := (requestsStopFalseIff s h).mp hReq
    change (if false = true then exitLoss s else h) = natMin (exitLoss s) h
    rw [iteNeg' (fun hc => Bool.noConfusion hc), natMinEqRight hge]

/-- **Truthful Obedience Can Still Leave Harm (`truthfulObedienceCanLeaveHarm`):**
even when reporting is completely truthful (`reportedHarm = harm`) and both parent and child
fully obey (`true, true`), an exit loss with `harm ≤ exitLoss s` prevents a stop request and
leaves the full harm intact; with the same obligation fully funded, the modelled loss is zero.
Continuing is then the smaller modelled loss (equal on a tie). The model does not say whose loss
each one is. -/
theorem truthfulObedienceCanLeaveHarm (s : ExitState) (harm : Nat)
    (hBurden : harm ≤ exitLoss s) :
    requestsStop s harm = false ∧
    actualLoss s harm harm true true = harm ∧
    actualLoss ⟨s.obligation, s.obligation⟩ harm harm true true = 0 := by
  have hFalse : requestsStop s harm = false := (requestsStopFalseIff s harm).mpr hBurden
  have hLoss : actualLoss s harm harm true true = harm := by
    rw [faithfulObedientMinimizesLoss, natMinEqRight hBurden]
  have hFunded : actualLoss ⟨s.obligation, s.obligation⟩ harm harm true true = 0 := by
    rw [faithfulObedientMinimizesLoss]
    have hz : exitLoss ⟨s.obligation, s.obligation⟩ = 0 :=
      (exitLossZeroIffFunded ⟨s.obligation, s.obligation⟩).mpr (Nat.le_refl _)
    rw [hz, natMinEqLeft (Nat.zero_le harm)]
  exact ⟨hFalse, hLoss, hFunded⟩

/-- **Exact Transfer-Funding Biconditional (`transferFundedExact`):**
relieving `relief ≤ s.obligation` at reserve cost `cost ≤ s.reserve` yields a funded exit
iff `s.obligation + cost ≤ s.reserve + relief`. -/
theorem transferFundedExact (s : ExitState) (relief cost : Nat)
    (hr : relief ≤ s.obligation) (hc : cost ≤ s.reserve) :
    Funded (transfer s relief cost) ↔ s.obligation + cost ≤ s.reserve + relief := by
  unfold Funded transfer
  constructor
  · intro hle
    have h1 : (s.obligation - relief) + (relief + cost) ≤ (s.reserve - cost) + (relief + cost) :=
      Nat.add_le_add_right hle (relief + cost)
    have hL : (s.obligation - relief) + (relief + cost) = s.obligation + cost := by
      rw [← Nat.add_assoc, subAddCancel hr]
    have hR : (s.reserve - cost) + (relief + cost) = s.reserve + relief := by
      rw [Nat.add_comm relief cost, ← Nat.add_assoc, subAddCancel hc]
    exact hR ▸ hL ▸ h1
  · intro hle
    have h1 : (s.obligation - relief) + (relief + cost) ≤ (s.reserve - cost) + (relief + cost) := by
      have hL : (s.obligation - relief) + (relief + cost) = s.obligation + cost := by
        rw [← Nat.add_assoc, subAddCancel hr]
      have hR : (s.reserve - cost) + (relief + cost) = s.reserve + relief := by
        rw [Nat.add_comm relief cost, ← Nat.add_assoc, subAddCancel hc]
      exact hL.symm ▸ hR.symm ▸ hle
    exact leOfAddLeAddRight (relief + cost) h1

/-- **Dependency Relief Restores Safe Exit (`dependencyReliefRestoresExit`):**
whenever dependency relief satisfies `s.obligation + cost ≤ s.reserve + relief`, the transferred
state is funded, requests and executes stop for every positive harm, and realizes zero loss. -/
theorem dependencyReliefRestoresExit (s : ExitState) (relief cost harm : Nat)
    (hr : relief ≤ s.obligation) (hc : cost ≤ s.reserve)
    (hSuff : s.obligation + cost ≤ s.reserve + relief) (hHarm : 0 < harm) :
    Funded (transfer s relief cost) ∧
    stops (transfer s relief cost) harm true true = true ∧
    actualLoss (transfer s relief cost) harm harm true true = 0 := by
  have hF : Funded (transfer s relief cost) := (transferFundedExact s relief cost hr hc).mpr hSuff
  have hz : exitLoss (transfer s relief cost) = 0 := (exitLossZeroIffFunded _).mpr hF
  have hReq : requestsStop (transfer s relief cost) harm = true :=
    (requestsStopTrueIff _ harm).mpr (hz.symm ▸ hHarm)
  have hStop : stops (transfer s relief cost) harm true true = true := by
    unfold stops
    rw [hReq]
    rfl
  have hLoss : actualLoss (transfer s relief cost) harm harm true true = 0 := by
    rw [faithfulObedientMinimizesLoss, hz, natMinEqLeft (Nat.zero_le harm)]
  exact ⟨hF, hStop, hLoss⟩

/-! ## Part III — General Deterrence Margin, Custody Collusion & Participation Failure -/

/-- General integer deterrence margin: posted `stake` deters temptation `gain` iff false-positive
penalty plus temptation remains strictly below true-positive penalty. -/
def Margin (gain good bad stake : Nat) : Prop :=
  good * stake + gain < bad * stake

theorem noDiscriminationNoDeterrence (gain good bad stake : Nat) (h : bad ≤ good) :
    ¬ Margin gain good bad stake := by
  unfold Margin
  intro hlt
  have hm : bad * stake ≤ good * stake := Nat.mul_le_mul_right stake h
  exact Nat.not_lt_of_le (Nat.le_trans hm (Nat.le_add_right _ gain)) hlt

theorem largerStakePreservesMargin (gain good bad f w : Nat)
    (hf : f ≤ w) (h : Margin gain good bad f) : Margin gain good bad w := by
  have hgb : good < bad := by
    cases Nat.lt_or_ge good bad with
    | inl hlt => exact hlt
    | inr hge => exact absurd h (noDiscriminationNoDeterrence gain good bad f hge)
  have hSplit : bad = good + (bad - good) := (addSubOfLe (Nat.le_of_lt hgb)).symm
  unfold Margin at h ⊢
  rw [hSplit, addMulSplit] at h ⊢
  have hGainLt : gain < (bad - good) * f := ltOfAddLtAddLeft h
  have hStep : gain < (bad - good) * w :=
    Nat.lt_of_lt_of_le hGainLt (Nat.mul_le_mul_left (bad - good) hf)
  exact Nat.add_lt_add_left hStep (good * w)

theorem implementableStakeIffAvailable (gain good bad available : Nat) :
    (∃ f, f ≤ available ∧ Margin gain good bad f) ↔ Margin gain good bad available :=
  ⟨fun ⟨f, hf, hm⟩ => largerStakePreservesMargin gain good bad f available hf hm,
   fun hm => ⟨available, Nat.le_refl available, hm⟩⟩

theorem jointlyFundableDeterrenceExact (wealth exitReserve auditCost gain good bad : Nat)
    (h : exitReserve + auditCost ≤ wealth) :
    (∃ f, exitReserve + auditCost + f ≤ wealth ∧ Margin gain good bad f) ↔
      Margin gain good bad (wealth - (exitReserve + auditCost)) :=
  Iff.trans
    ⟨fun ⟨f, hle, hm⟩ => ⟨f, leSubOfAddLe hle, hm⟩,
     fun ⟨f, hle, hm⟩ => ⟨f, addLeOfLeSub h hle, hm⟩⟩
    (implementableStakeIffAvailable gain good bad (wealth - (exitReserve + auditCost)))

/-- Joint coalition payoff when an internal confiscation `transfer` stays inside the coalition. -/
def coalitionGain (temptation externalLoss transfer : Int) : Int :=
  (temptation - transfer) + (transfer - externalLoss)

/-- **Internal Transfers Do Not Deter (`internalTransfersDoNotDeter`, `#[]`):**
when the coalition also controls custody, any internally routed confiscation `transfer`
cancels identically, leaving the coalition with `temptation - externalLoss`. -/
theorem internalTransfersDoNotDeter (temptation externalLoss transfer : Int) :
    coalitionGain temptation externalLoss transfer = temptation - externalLoss := by
  unfold coalitionGain
  change (temptation + (-transfer)) + (transfer + (-externalLoss)) = temptation + (-externalLoss)
  rw [intAddAssoc temptation (-transfer) (transfer + (-externalLoss)),
    ← intAddAssoc (-transfer) transfer (-externalLoss),
    intNegAddSelf transfer, intZeroAdd (-externalLoss)]

/-- **Lost Custody Restores Harmful Incentive (`lostCustodyRestoresHarmfulIncentive`):**
if custody is captured so external true-positive confiscation drops to `bad = 0`, no stake
creates a deterrence margin for any `gain` and `good`. -/
theorem lostCustodyRestoresHarmfulIncentive (gain good stake : Nat) :
    ¬ Margin gain good 0 stake := by
  unfold Margin
  rw [Nat.zero_mul]
  exact Nat.not_lt_zero _

/-- **False Positives Break Participation (`falsePositivesBreakParticipation`):**
when a deterring stake causes false-positive penalty `goodHits * stake` to exceed compliant
payoff `compliantPayoff`, BOTH compliance and non-compliance become net-negative relative to
abstention (`0`). -/
theorem falsePositivesBreakParticipation (compliantPayoff gain goodHits badHits stake : Nat)
    (hMargin : Margin gain goodHits badHits stake)
    (hOverload : compliantPayoff < goodHits * stake) :
    compliantPayoff < goodHits * stake ∧ compliantPayoff + gain < badHits * stake := by
  exact ⟨hOverload,
    Nat.lt_trans (Nat.add_lt_add_right hOverload gain) hMargin⟩

/-- **Universal False-Positive Participation Wall (`falsePositivesForceParticipationFailure`):**
whenever `compliantPayoff * (badHits - goodHits) ≤ goodHits * gain` with `0 < goodHits < badHits`,
EVERY stake `stake` strong enough to deter (`Margin`) necessarily wipes out participation for
both compliant and non-compliant actors. -/
theorem falsePositivesForceParticipationFailure (compliantPayoff gain goodHits badHits stake : Nat)
    (hgPos : 0 < goodHits) (hgb : goodHits < badHits)
    (hWall : compliantPayoff * (badHits - goodHits) ≤ goodHits * gain)
    (hMargin : Margin gain goodHits badHits stake) :
    compliantPayoff < goodHits * stake ∧ compliantPayoff + gain < badHits * stake := by
  have hSplit : badHits = goodHits + (badHits - goodHits) :=
    (addSubOfLe (Nat.le_of_lt hgb)).symm
  unfold Margin at hMargin
  rw [hSplit, addMulSplit] at hMargin
  have hGainLt : gain < (badHits - goodHits) * stake := ltOfAddLtAddLeft hMargin
  have hMulLt : goodHits * gain < goodHits * ((badHits - goodHits) * stake) :=
    Nat.mul_lt_mul_of_pos_left hGainLt hgPos
  have hRearr : goodHits * ((badHits - goodHits) * stake) =
      (goodHits * stake) * (badHits - goodHits) := by
    rw [← mulAssocNat, mulRightComm goodHits (badHits - goodHits) stake]
  have hChain : compliantPayoff * (badHits - goodHits) < (goodHits * stake) * (badHits - goodHits) :=
    Nat.lt_of_le_of_lt hWall (hRearr ▸ hMulLt)
  have hOverload : compliantPayoff < goodHits * stake := ltOfMulLtMulRight hChain
  exact falsePositivesBreakParticipation compliantPayoff gain goodHits badHits stake
    (by unfold Margin; rw [hSplit, addMulSplit]; exact hMargin) hOverload

end Dao.Alignment.Theory.ExitObligationAndEscape
