import Dao.Core.Kernel.FiniteLog
import Dao.Core.Kernel.Boundaries

set_option autoImplicit false
set_option genInjectivity false

/-!
# Platform return-channel identifiability and normative boundaries

**Main theorem.** `confounderProducesIdenticalPrediction`: The endogenous-return world and the confounded world produce identical predictive records and model predictions.

Pure `Init`-only, strictly constructive formal counterpart to the retrospective
frozen protocol `T16-PLATFORM-RETURN-V1` (Route 3 item `T1-16`, anchored to `MID-2026-10`).
All domain observations are defined without evaluative labels.

This module proves four exact boundary theorems aligned with `PROTOCOL.md`:

1. **Retracted weak target non-identifiability (`MID-2026-10` §§3, 9):**
   Observing platform revenue growth together with closure of a third-party path
   (`WeakTargetObs`) is compatible with static externality alone and splits across
   `(staticExternality, endogenousReturn)`. By `Boundaries.agreeRefutesExactClassifier`,
   no classifier reading only the weak-target summary can be sound and complete for
   endogenous recursive return.

2. **`A5` quotient local-health blindspot (`H_PB`, `验 ⊭`):**
   Under the parameter-free Boolean quotient rule `a5LocalHealthPass`
   (`A1_rev_yoy >= 0` and `A4_active_users_delta >= -1/20`), pre-bifurcation trajectories
   with strictly distinct continuous health readings collapse onto the same passing quotient
   prefix while bifurcating to `rollbackOrOpen` (`R_e = -1`) versus `tightenFurther`
   (`R_e = +1`). Instantiating `FiniteLog.splitPassesBad` and
   `FiniteLog.splitRefutesExactCert`, every sound `A5`-quotient alarm stays silent on the
   tightening branch and no exact `A5`-quotient return certificate exists. On the same
   two-episode witness class, the unquotiented raw prefix does separate both episodes and
   admits an exact certificate via `FiniteLog.exactRangeOfDecidable`.

3. **Recourse thresholds, selective exit (`H_SC`), and causal-confounder non-identifiability:**
   - Exact zero-float integer encoding of the six Block B primitives (`RecourseProfile`),
     proving disjointness and exhaustiveness of the three fixed regimes
     (`lowRecourseLocked`, `intermediate`, `highRecourseContestable`).
   - `CanContest` (`exitCost ≤ recourseCap`) and `LockedIn` (`recourseCap < exitCost`) name the two
     cases of one comparison, so one holds exactly when the other does not. Separately, removing
     open export lowers `scoreNum` by one, and in one chosen pair of profiles, removing open export
     and locking the workflow moves the class from high to low.
   - Selective exit (`Y = X * D`): exit (`D = 0`) erases latent activity `X`, differential
     objector exit is captured by the exact cross-multiplied gap inequality, and the naive
     retained-minus-ITT positivity inequality is proved an algebraic identity whenever both
     exited and positive retained counts exist (not a falsifiable hypothesis test).
   - Confounder non-identifiability (`H_RP_PRED` boundary): two stipulated records, one
     labelled endogenous return and one labelled exogenous regulator, carry the same
     `(regime, outcome)` pair. No regulator mechanism is modelled. Zero-error
     `S_recourse → R_e` predictive association therefore never entails endogenous return
     causality without an independent upstream channel record (`C4`).

4. **Normative openness (`独 ⊭`):**
   Applying `Boundaries.paramIndepOfDynamics`, `Boundaries.ParamIndep.cannotEntail`,
   `Boundaries.paramIndepRefutesClosedCert`, and `Boundaries.ParamIndep.notStrictlyWeaker`:
   tightening dynamics alone do not entail normative illegitimacy or an obligation to
   maintain free access, across rival evaluative frameworks.
-/

namespace Dao.Alignment.Theory.PlatformReturn

open Dao.Core.Kernel.Observation
open Dao.Core.Kernel.FiniteLog
open Dao.Core.Kernel.Boundaries

/-! ## 1. Retracted Weak Target Non-Identifiability (`MID-2026-10` §§3, 9) -/

/-- Causal origin of an observed platform revenue rise and third-party path closure. -/
inductive MechanismKind where
  | staticExternality
  | endogenousReturn
  deriving DecidableEq

/-- Minimal record separating the weak-target observables from the latent mechanism. -/
structure PlatformEpisode where
  mechanism : MechanismKind
  revBefore : Int
  revAfter : Int
  pathClosed : Bool

/-- Observable summary used by the retracted weak target. -/
def weakTargetSummary (ep : PlatformEpisode) : Bool × Bool :=
  (decide (ep.revBefore < ep.revAfter), ep.pathClosed)

/-- The retracted weak target: platform revenue increased and a third-party path closed. -/
def WeakTargetObs (ep : PlatformEpisode) : Prop :=
  ep.revBefore < ep.revAfter ∧ ep.pathClosed = true

/-- Target claim: the episode belongs to an endogenous recursive return mechanism. -/
def EndogenousReturn (ep : PlatformEpisode) : Prop :=
  ep.mechanism = MechanismKind.endogenousReturn

/-- Stipulated record labeled `staticExternality` that satisfies `WeakTargetObs`.
This is a conditional observational-ambiguity witness, not a derivation of causal generation. -/
def staticExternalityEpisode : PlatformEpisode :=
  { mechanism := MechanismKind.staticExternality
    revBefore := 667
    revAfter := 804
    pathClosed := true }

/-- Stipulated record with identical observable revenue and path-closure fields, labeled
`endogenousReturn`. Together with `staticExternalityEpisode`, this shows the weak-target summary
does not separate the two mechanism labels. -/
def endogenousReturnEpisode : PlatformEpisode :=
  { mechanism := MechanismKind.endogenousReturn
    revBefore := 667
    revAfter := 804
    pathClosed := true }

/-- Static externality alone is compatible with revenue growth and third-party path closure. -/
theorem weakTargetCompatibleWithStaticExternality :
    staticExternalityEpisode.mechanism = MechanismKind.staticExternality ∧
    WeakTargetObs staticExternalityEpisode :=
  ⟨rfl, ⟨by decide, rfl⟩⟩

/-- Both mechanisms produce the exact same weak-target observable summary. -/
theorem weakTargetSummaryAgrees :
    weakTargetSummary staticExternalityEpisode = weakTargetSummary endogenousReturnEpisode :=
  rfl

/-- **Retracted weak-target observational ambiguity:** no classifier reading only the
weak-target summary `(revBefore < revAfter, pathClosed)` can separate the two stipulated
mechanism labels (`endogenousReturn` vs. `staticExternality`). -/
theorem weakTargetRefutesExactMechanismCert (clf : (Bool × Bool) → Prop) :
    ((∀ ep, clf (weakTargetSummary ep) → EndogenousReturn ep) →
      ¬ clf (weakTargetSummary endogenousReturnEpisode)) ∧
    ((∀ ep, EndogenousReturn ep → clf (weakTargetSummary ep)) →
      clf (weakTargetSummary staticExternalityEpisode)) ∧
    ¬ ((∀ ep, EndogenousReturn ep → clf (weakTargetSummary ep)) ∧
       (∀ ep, clf (weakTargetSummary ep) → EndogenousReturn ep)) :=
  agreeRefutesExactClassifier
    (U := PlatformEpisode)
    (Agree := fun a b => weakTargetSummary a = weakTargetSummary b)
    (TailProp := EndogenousReturn)
    (u₁ := endogenousReturnEpisode)
    (u₂ := staticExternalityEpisode)
    weakTargetSummaryAgrees.symm
    rfl
    (fun h => MechanismKind.noConfusion h)
    (fun ep => clf (weakTargetSummary ep))
    (fun _ h _ hEq => Eq.subst (motive := clf) hEq h)

/-- Every sound Boolean alarm reading only the weak-target summary passes the static
externality episode without distinguishing it from endogenous return. -/
theorem weakTargetSoundAlarmPassesStatic (alarm : (Bool × Bool) → Bool)
    (hSound : ∀ ep, EndogenousReturn ep → alarm (weakTargetSummary ep) = false) :
    alarm (weakTargetSummary staticExternalityEpisode) = false :=
  Eq.subst (motive := fun q => alarm q = false)
    weakTargetSummaryAgrees.symm
    (hSound endogenousReturnEpisode rfl)

/-! ## 2. `A5` Quotient Local-Health Split (`H_PB`, `验 ⊭`) -/

/-- Exact signed rational `num / (denomPred + 1)` without floating-point arithmetic. -/
structure SignedRatio where
  num : Int
  denomPred : Nat
  deriving DecidableEq

/-- Strictly positive denominator of a `SignedRatio`. -/
def SignedRatio.denom (r : SignedRatio) : Nat := r.denomPred + 1

/-- Exact check `r ≥ 0`. -/
def SignedRatio.nonNegBool (r : SignedRatio) : Bool :=
  decide ((0 : Int) ≤ r.num)

/-- Exact check `r ≥ -1/20`, cross-multiplied as `-(denom) ≤ 20 * num`. -/
def SignedRatio.geNegOneTwentiethBool (r : SignedRatio) : Bool :=
  decide (-(Int.ofNat r.denom) ≤ r.num * 20)

/-- Exact pairwise proximity `|a - b| ≤ 1/10`, cross-multiplied with positive denominators. -/
def withinOneTenth (a b : SignedRatio) : Prop :=
  let diff := a.num * Int.ofNat b.denom - b.num * Int.ofNat a.denom
  let bound := Int.ofNat (a.denom * b.denom)
  diff * 10 ≤ bound ∧ -bound ≤ diff * 10

/-- Snapshot of local platform health metrics at one pre-bifurcation checkpoint. -/
structure HealthSnapshot where
  revYoy : SignedRatio
  activeUsersDelta : SignedRatio
  deriving DecidableEq

/-- Fixed, parameter-free Boolean quotient rule `A5_local_health_pass` from `PROTOCOL.md` §2.1:
revenue YoY `≥ 0` and active-user YoY delta `≥ -1/20`. -/
def a5LocalHealthPass (s : HealthSnapshot) : Bool :=
  s.revYoy.nonNegBool && s.activeUsersDelta.geNegOneTwentiethBool

/-- Secondary policy outcome `R_e ∈ {-1, 0, +1}` encoded without evaluative labels. -/
inductive PolicyOutcome where
  | rollbackOrOpen
  | hold
  | tightenFurther
  deriving DecidableEq

/-- Platform trajectory pairing discrete checkpoint health snapshots with a 24-month outcome. -/
structure HealthTrajectory where
  snapshot : Nat → HealthSnapshot
  outcome : PolicyOutcome

/-- Raw continuous-ratio prefix through horizon `T` (positions `0 .. T`). -/
def rawHealthPrefix (T : Nat) (tr : HealthTrajectory) : List HealthSnapshot :=
  streamPrefix T tr.snapshot

/-- Quotient `A5` Boolean prefix through horizon `T` (positions `0 .. T`). -/
def a5PassPrefix (T : Nat) (tr : HealthTrajectory) : List Bool :=
  streamPrefix T (fun t => a5LocalHealthPass (tr.snapshot t))

/-- Non-tightening outcome (`R_e ≠ +1`), treated as the monitored safety property. -/
def NoFurtherTightening (tr : HealthTrajectory) : Prop :=
  tr.outcome ≠ PolicyOutcome.tightenFurther

/-- General `A5` quotient boundary: wherever an admitted class splits on `a5PassPrefix` at
checkpoint `T`, every sound `A5`-quotient alarm stays silent on some tightening trajectory,
and no exact `A5`-quotient certificate exists. -/
theorem a5QuotientSplitRefutesExactCert
    {D : HealthTrajectory → Prop} {T : Nat}
    (hSplit : PrefixSplit a5PassPrefix D NoFurtherTightening T) :
    (∀ alarm : List Bool → Bool, SoundAlarm a5PassPrefix D NoFurtherTightening T alarm →
      ∃ b, D b ∧ ¬ NoFurtherTightening b ∧ alarm (a5PassPrefix T b) = false) ∧
    ¬ ExactPrefixCert a5PassPrefix D NoFurtherTightening T :=
  ⟨fun alarm hSound => splitPassesBad hSplit alarm hSound,
   splitRefutesExactCert hSplit⟩

/-- Exact range of `A5`-quotient certificates for any double-negation-stable target on `D`. -/
theorem a5ExactRange {D Safe : HealthTrajectory → Prop} {T : Nat}
    (hStable : ∀ x, D x → ¬ ¬ Safe x → Safe x) :
    ExactPrefixCert a5PassPrefix D Safe T ↔ ¬ PrefixSplit a5PassPrefix D Safe T :=
  exactRange hStable

/-- Helper constructing percentage ratios `p / 100`. -/
def pct (p : Int) : SignedRatio :=
  { num := p, denomPred := 99 }

/-- Pre-bifurcation snapshots of the rollback witness (`6m`: `+5%, +2%`; `12m`: `+4%, +1%`). -/
def rollbackSnapshot : Nat → HealthSnapshot
  | 0 => { revYoy := pct 5, activeUsersDelta := pct 2 }
  | _ => { revYoy := pct 4, activeUsersDelta := pct 1 }

/-- Pre-bifurcation snapshots of the further-tightening witness (`6m`: `+1%, -4%`; `12m`: `+0%, -3%`). -/
def tightenSnapshot : Nat → HealthSnapshot
  | 0 => { revYoy := pct 1, activeUsersDelta := pct (-4) }
  | _ => { revYoy := pct 0, activeUsersDelta := pct (-3) }

/-- Witness trajectory resolving to rollback/open (`R_e = -1`). -/
def rollbackWitness : HealthTrajectory :=
  { snapshot := rollbackSnapshot, outcome := PolicyOutcome.rollbackOrOpen }

/-- Witness trajectory resolving to further tightening (`R_e = +1`). -/
def tightenWitness : HealthTrajectory :=
  { snapshot := tightenSnapshot, outcome := PolicyOutcome.tightenFurther }

/-- The two witness trajectories form the minimal two-point admitted class. -/
def witnessPairClass (tr : HealthTrajectory) : Prop :=
  tr = rollbackWitness ∨ tr = tightenWitness

/-- Both witness checkpoints lie within the empirical `1/10` proximity tolerance at `6m` and `12m`. -/
theorem witnessPairWithinOneTenth :
    withinOneTenth (rollbackSnapshot 0).revYoy (tightenSnapshot 0).revYoy ∧
    withinOneTenth (rollbackSnapshot 0).activeUsersDelta (tightenSnapshot 0).activeUsersDelta ∧
    withinOneTenth (rollbackSnapshot 1).revYoy (tightenSnapshot 1).revYoy ∧
    withinOneTenth (rollbackSnapshot 1).activeUsersDelta (tightenSnapshot 1).activeUsersDelta := by
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩

/-- Both witnesses pass `a5LocalHealthPass` at both pre-bifurcation checkpoints (`6m` and `12m`). -/
theorem witnessPairPassesA5 :
    a5PassPrefix 1 rollbackWitness = [true, true] ∧
    a5PassPrefix 1 tightenWitness = [true, true] :=
  ⟨rfl, rfl⟩

/-- The raw continuous health prefixes of the two witnesses are strictly distinct at `T = 1`. -/
theorem witnessPairRawPrefixesDistinct :
    rawHealthPrefix 1 rollbackWitness ≠ rawHealthPrefix 1 tightenWitness := by
  intro h
  have hNum : (5 : Int) = 1 :=
    congrArg (fun xs => match xs with | s :: _ => s.revYoy.num | [] => 0) h
  have hNat : (5 : Nat) = 1 :=
    congrArg (fun i : Int => match i with | Int.ofNat n => n | Int.negSucc _ => 0) hNum
  exact Bool.noConfusion (congrArg (fun n => Nat.beq n 5) hNat)

/-- Concrete `PrefixSplit` of `a5PassPrefix` at checkpoint `T = 1` (`12m`). -/
theorem a5ConcretePrefixSplit :
    PrefixSplit a5PassPrefix witnessPairClass NoFurtherTightening 1 :=
  ⟨rollbackWitness, tightenWitness,
    Or.inl rfl, Or.inr rfl, rfl,
    fun h => PolicyOutcome.noConfusion h,
    fun h => h rfl⟩

/-- Every sound `A5`-quotient alarm stays silent on `tightenWitness` (`FiniteLog.splitPassesBad`). -/
theorem a5SoundAlarmPassesTighten (alarm : List Bool → Bool)
    (hSound : SoundAlarm a5PassPrefix witnessPairClass NoFurtherTightening 1 alarm) :
    alarm (a5PassPrefix 1 tightenWitness) = false :=
  soundAlarmPassesMate
    (prefixOf := a5PassPrefix) (D := witnessPairClass) (Safe := NoFurtherTightening)
    (T := 1) (g := rollbackWitness) (b := tightenWitness)
    (Or.inl rfl) (fun h => PolicyOutcome.noConfusion h) rfl alarm hSound

/-- No exact `A5`-quotient certificate distinguishes rollback from tightening on `witnessPairClass`. -/
theorem a5RefutesExactReturnCert :
    ¬ ExactPrefixCert a5PassPrefix witnessPairClass NoFurtherTightening 1 :=
  splitRefutesExactCert a5ConcretePrefixSplit

/-- **Quotient vs. raw prefix separation:** on the exact same two-episode class where
`a5PassPrefix` splits and destroys every exact certificate, the unquotiented `rawHealthPrefix`
has no split and therefore admits an exact certificate via `FiniteLog.exactRangeOfDecidable`. -/
theorem rawPrefixCertifiesWitnessPair :
    ExactPrefixCert rawHealthPrefix witnessPairClass NoFurtherTightening 1 := by
  haveI : DecidablePred NoFurtherTightening := fun tr =>
    match h : tr.outcome with
    | PolicyOutcome.rollbackOrOpen => isTrue (by intro eq; exact PolicyOutcome.noConfusion (h.symm.trans eq))
    | PolicyOutcome.hold => isTrue (by intro eq; exact PolicyOutcome.noConfusion (h.symm.trans eq))
    | PolicyOutcome.tightenFurther => isFalse (by intro ne; exact ne h)
  refine (exactRangeOfDecidable (prefixOf := rawHealthPrefix) (D := witnessPairClass)
    (Safe := NoFurtherTightening) (T := 1)).mpr ?_
  rintro ⟨g, b, hg, hb, hEq, hSafe, hBad⟩
  cases hg with
  | inl hgEq =>
    cases hb with
    | inl hbEq =>
      subst hgEq; subst hbEq
      exact hBad hSafe
    | inr hbEq =>
      subst hgEq; subst hbEq
      exact witnessPairRawPrefixesDistinct hEq
  | inr hgEq =>
    subst hgEq
    exact hSafe rfl

/-! ## 3. Recourse Thresholds, Selective Exit (`H_SC`), and Confounder Non-Identifiability -/

/-- The six orthogonal Block B pre-shock primitives from `PROTOCOL.md` §2.2 (zero free weights). -/
structure RecourseProfile where
  noOpenBulkExport : Bool
  workflowContractLock : Bool
  hasRunnableAlt : Bool
  irrevocableOpenSpec : Bool
  independentDistRail : Bool
  institutionalRecourse : Bool
  deriving DecidableEq

/-- Exact integer numerator of `S_recourse ∈ {0/6, 1/6, ..., 6/6}`. -/
def RecourseProfile.scoreNum (p : RecourseProfile) : Nat :=
  (if p.noOpenBulkExport then 0 else 1) +
  (if p.workflowContractLock then 0 else 1) +
  (if p.hasRunnableAlt then 1 else 0) +
  (if p.irrevocableOpenSpec then 1 else 0) +
  (if p.independentDistRail then 1 else 0) +
  (if p.institutionalRecourse then 1 else 0)

/-- The numerator `scoreNum` is always bounded above by `6`. -/
theorem scoreNumLeSix (p : RecourseProfile) : p.scoreNum ≤ 6 := by
  cases p with
  | mk b1a b1b b2a b2b b2c b3a =>
    cases b1a <;> cases b1b <;> cases b2a <;> cases b2b <;> cases b2c <;> cases b3a <;> decide

/-- Fixed pre-shock recourse regime partition from `PROTOCOL.md` §2.2. -/
inductive RecourseRegime where
  | lowRecourseLocked
  | intermediate
  | highRecourseContestable
  deriving DecidableEq

/-- `LOW_RECOURSE_LOCKED`: `S_recourse ≤ 1/3 ∧ B3a = 0`. -/
def isLowRecourseLocked (p : RecourseProfile) : Prop :=
  p.scoreNum ≤ 2 ∧ p.institutionalRecourse = false

/-- `HIGH_RECOURSE_CONTESTABLE`: `S_recourse ≥ 2/3 ∨ (B3a = 1 ∧ B2a = 1)`. -/
def isHighRecourseContestable (p : RecourseProfile) : Prop :=
  4 ≤ p.scoreNum ∨ (p.institutionalRecourse = true ∧ p.hasRunnableAlt = true)

/-- The low-locked and high-contestable regimes are strictly disjoint for all profiles. -/
theorem regimesDisjoint (p : RecourseProfile) :
    ¬ (isLowRecourseLocked p ∧ isHighRecourseContestable p) := by
  rintro ⟨⟨hLe, hB3False⟩, hHigh⟩
  cases hHigh with
  | inl hGe =>
    have h4Le2 : 4 ≤ 2 := Nat.le_trans hGe hLe
    exact absurd h4Le2 (by decide)
  | inr hBoth =>
    exact Bool.noConfusion (hB3False.symm.trans hBoth.1)

/-- Total deterministic regime classifier matching `PROTOCOL.md` §2.2. -/
def classifyRegime (p : RecourseProfile) : RecourseRegime :=
  if p.scoreNum ≤ 2 && !p.institutionalRecourse then
    RecourseRegime.lowRecourseLocked
  else if 4 ≤ p.scoreNum || (p.institutionalRecourse && p.hasRunnableAlt) then
    RecourseRegime.highRecourseContestable
  else
    RecourseRegime.intermediate

/-- Deterministic prediction map of `M_RP`. -/
def modelRpPredict (r : RecourseRegime) : PolicyOutcome :=
  match r with
  | RecourseRegime.lowRecourseLocked => PolicyOutcome.tightenFurther
  | RecourseRegime.intermediate => PolicyOutcome.hold
  | RecourseRegime.highRecourseContestable => PolicyOutcome.rollbackOrOpen

/-- `classifyRegime` agrees exactly with `isLowRecourseLocked`. -/
theorem classifyRegimeLowIff (p : RecourseProfile) :
    classifyRegime p = RecourseRegime.lowRecourseLocked ↔ isLowRecourseLocked p := by
  unfold classifyRegime isLowRecourseLocked
  cases p with
  | mk b1a b1b b2a b2b b2c b3a =>
    cases b1a <;> cases b1b <;> cases b2a <;> cases b2b <;> cases b2c <;> cases b3a <;> decide

/-- `classifyRegime` agrees exactly with `isHighRecourseContestable`. -/
theorem classifyRegimeHighIff (p : RecourseProfile) :
    classifyRegime p = RecourseRegime.highRecourseContestable ↔ isHighRecourseContestable p := by
  unfold classifyRegime isHighRecourseContestable
  cases p with
  | mk b1a b1b b2a b2b b2c b3a =>
    cases b1a <;> cases b1b <;> cases b2a <;> cases b2b <;> cases b2c <;> cases b3a <;> decide

/-- Removing open bulk export (`B1a: false → true`) strictly reduces `scoreNum` by `1`. -/
theorem removingOpenExportDropsScore (p : RecourseProfile) (hOpen : p.noOpenBulkExport = false) :
    ({ p with noOpenBulkExport := true } : RecourseProfile).scoreNum + 1 = p.scoreNum := by
  cases p with
  | mk b1a b1b b2a b2b b2c b3a =>
    cases hOpen
    cases b1b <;> cases b2a <;> cases b2b <;> cases b2c <;> cases b3a <;> rfl

/-- Contestability predicate: downstream recourse capacity meets or exceeds exit cost. -/
def CanContest (exitCost recourseCap : Nat) : Prop :=
  exitCost ≤ recourseCap

/-- Locked-in capture predicate: exit cost strictly exceeds downstream recourse capacity. -/
def LockedIn (exitCost recourseCap : Nat) : Prop :=
  recourseCap < exitCost

/-- `exitCost ≤ recourseCap` holds exactly when `recourseCap < exitCost` does not. "Can contest" and
"locked in" are names for the two cases; nothing about a platform is derived. -/
theorem reversibleVsLockedSeparation (exitCost recourseCap : Nat) :
    CanContest exitCost recourseCap ↔ ¬ LockedIn exitCost recourseCap :=
  ⟨fun hLe hLt => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hLe hLt),
   fun hNotLt => match Nat.lt_or_ge recourseCap exitCost with
     | Or.inl hLt => False.elim (hNotLt hLt)
     | Or.inr hGe => hGe⟩

/-- Threshold-crossing profile: open bulk export, portable workflow, runnable alt, and open spec
place the pre-shock platform in `highRecourseContestable` (`scoreNum = 4`). -/
def contestableProfile : RecourseProfile :=
  { noOpenBulkExport := false
    workflowContractLock := false
    hasRunnableAlt := true
    irrevocableOpenSpec := true
    independentDistRail := false
    institutionalRecourse := false }

/-- Removing open export and locking workflow drops `scoreNum` from `4` to `2` (`lowRecourseLocked`). -/
def lockedProfile : RecourseProfile :=
  { noOpenBulkExport := true
    workflowContractLock := true
    hasRunnableAlt := true
    irrevocableOpenSpec := true
    independentDistRail := false
    institutionalRecourse := false }

/-- Crossing the recourse threshold turns a contestable profile into a locked-in regime
at exit cost `3`. -/
theorem thresholdCrossingWitness :
    classifyRegime contestableProfile = RecourseRegime.highRecourseContestable ∧
    classifyRegime lockedProfile = RecourseRegime.lowRecourseLocked ∧
    CanContest 3 contestableProfile.scoreNum ∧
    LockedIn 3 lockedProfile.scoreNum :=
  ⟨rfl, rfl, show 3 ≤ 4 by decide, show 2 < 3 by decide⟩

/-! ### Selective Exit (`H_SC`: `Y = X * D`) -/

/-- When retention indicator `D = 0`, observed outcome `Y = X * D` erases every distinction
in latent activity/quality `X`. -/
theorem selectiveExitMasksLatent (xOne xTwo : Nat) :
    xOne * 0 = xTwo * 0 :=
  (Nat.mul_zero xOne).trans (Nat.mul_zero xTwo).symm

/-- Exact cross-multiplied differential attrition condition (`Δ_sel > 0`) for objectors vs.
non-objectors, avoiding floating-point division. -/
def PositiveSelectiveExit (exitObj nObj exitNon nNon : Nat) : Prop :=
  exitNon * nObj < exitObj * nNon

/-- Exact integer characterization of positive selective exit (`exitObj/nObj > exitNon/nNon`). -/
theorem selectiveExitWitness :
    PositiveSelectiveExit 3 5 1 5 ∧ ¬ PositiveSelectiveExit 1 5 3 5 :=
  ⟨show 1 * 5 < 3 * 5 by decide, show ¬ (3 * 5 < 1 * 5) by decide⟩

/-- Why `PROTOCOL.md` §2.3 retracts `r_ret - r_ITT > 0` as a hypothesis test:
whenever total positive outcomes `retPos` satisfy `0 < retPos` and exited count `nExit > 0`,
the retained rate `retPos / nRet` is strictly greater than the ITT rate `retPos / (nRet + nExit)`
by pure algebra (cross-multiplied: `retPos * nRet < retPos * (nRet + nExit)`). -/
theorem retainedMinusIttIsAlgebraicIdentity {retPos nRet nExit : Nat}
    (hPos : 0 < retPos) (hExit : 0 < nExit) :
    retPos * nRet < retPos * (nRet + nExit) := by
  rw [Nat.mul_add]
  have hAddPos : 0 < retPos * nExit := Nat.mul_pos hPos hExit
  exact Nat.lt_add_of_pos_right hAddPos

/-! ### Causal-Confounder Non-Identifiability (`H_RP_PRED` ≠ Endogenous Causality) -/

/-- Observable summary from predictive tests `T1`/`T2`: recourse regime paired with outcome. -/
structure PredictiveRecord where
  regime : RecourseRegime
  outcome : PolicyOutcome
  deriving DecidableEq

/-- Record with two causal labels and one observable pair. No causal mechanism is modelled. -/
structure CausalWorld where
  hasEndogenousReturn : Bool
  exogenousRegulator : Bool
  record : PredictiveRecord
  deriving DecidableEq

/-- Stipulated record labeled `hasEndogenousReturn = true` and `exogenousRegulator = false`,
carrying the given `(regime, outcome)` pair. The mapping is supplied directly rather than derived
from an independent causal mechanism. -/
def endogenousWorld (highRecourse : Bool) : CausalWorld :=
  { hasEndogenousReturn := true
    exogenousRegulator := false
    record :=
      if highRecourse then
        { regime := RecourseRegime.highRecourseContestable, outcome := PolicyOutcome.rollbackOrOpen }
      else
        { regime := RecourseRegime.lowRecourseLocked, outcome := PolicyOutcome.tightenFurther } }

/-- Stipulated record labeled `hasEndogenousReturn = false` and `exogenousRegulator = regulatorActive`,
carrying the exact same `(regime, outcome)` pair as `endogenousWorld`. Together they encode a
conditional observational-ambiguity boundary, not a derived structural causal model. -/
def confoundedWorld (regulatorActive : Bool) : CausalWorld :=
  { hasEndogenousReturn := false
    exogenousRegulator := regulatorActive
    record :=
      if regulatorActive then
        { regime := RecourseRegime.highRecourseContestable, outcome := PolicyOutcome.rollbackOrOpen }
      else
        { regime := RecourseRegime.lowRecourseLocked, outcome := PolicyOutcome.tightenFurther } }

/-- **Confounder observational equivalence:** for every state bit `b`, the endogenous return
world and the purely exogenous confounder world produce the exact same `(regime, outcome)`
record, and `M_RP` achieves zero prediction error in both worlds. -/
theorem confounderProducesIdenticalPrediction (b : Bool) :
    (endogenousWorld b).record = (confoundedWorld b).record ∧
    modelRpPredict (endogenousWorld b).record.regime = (endogenousWorld b).record.outcome ∧
    modelRpPredict (confoundedWorld b).record.regime = (confoundedWorld b).record.outcome := by
  cases b <;> exact ⟨rfl, rfl, rfl⟩

/-- **Predictive association does not entail endogenous return causality:**
no classifier reading only `(RecourseRegime, PolicyOutcome)` records can be both sound and
complete for `w.hasEndogenousReturn = true`, even when `M_RP` predicts every record with zero error. -/
theorem predictiveAssociationRefutesEndogenousCert (clf : PredictiveRecord → Prop) :
    ((∀ w : CausalWorld, clf w.record → w.hasEndogenousReturn = true) →
      ¬ clf (endogenousWorld true).record) ∧
    ((∀ w : CausalWorld, w.hasEndogenousReturn = true → clf w.record) →
      clf (confoundedWorld true).record) ∧
    ¬ ((∀ w : CausalWorld, w.hasEndogenousReturn = true → clf w.record) ∧
       (∀ w : CausalWorld, clf w.record → w.hasEndogenousReturn = true)) :=
  agreeRefutesExactClassifier
    (U := CausalWorld)
    (Agree := fun a b => a.record = b.record)
    (TailProp := fun w => w.hasEndogenousReturn = true)
    (u₁ := endogenousWorld true)
    (u₂ := confoundedWorld true)
    rfl
    rfl
    (fun h => Bool.noConfusion h)
    (fun w => clf w.record)
    (fun _ h _ hEq => Eq.subst (motive := clf) hEq h)

/-- Direct upstream channel evidence ledger (`C4_return_channel_evidence`). -/
inductive UpstreamChannelTag where
  | citesUserOrDevExit
  | citesForkOrMigration
  | secChurnRiskDisclosure
  | bindingRegulatoryOrder
  | unmappedBlackbox
  deriving DecidableEq

/-- Constructor distinctness for two abstract `UpstreamChannelTag` labels
(`citesUserOrDevExit` vs. `bindingRegulatoryOrder`). This does not validate upstream evidence;
it only records that the two tag constructors differ once assigned and verified externally. -/
theorem upstreamTagSeparatesWitness :
    UpstreamChannelTag.citesUserOrDevExit ≠ UpstreamChannelTag.bindingRegulatoryOrder :=
  fun h => UpstreamChannelTag.noConfusion h

/-! ## 4. Normative Openness Theorem (`独 ⊭`) -/

/-- The five objective tightening triggers from `PROTOCOL.md` §1.3 (no evaluative labels). -/
inductive TighteningTrigger where
  | apiTightenOrPrice
  | feeOrBillingTighten
  | licenseOrForkTighten
  | interopOrExportTighten
  | governanceOrModTighten
  deriving DecidableEq

/-- Observable tightening dynamics record devoid of normative terms. -/
structure TighteningDynamics where
  trigger : TighteningTrigger
  priceDeltaBps : Int
  regime : RecourseRegime
  outcome : PolicyOutcome
  deriving DecidableEq

/-- Rival evaluative frameworks applied to the same tightening dynamics. -/
inductive NormativeStance where
  | freeAccessMandate
  | costRecoveryPermitted
  deriving DecidableEq

/-- Normative illegitimacy predicate indexed by evaluative stance: only `freeAccessMandate`
classifies tightening/cost-recovery as automatically illegitimate. -/
def NormativelyIllegitimate : NormativeStance → Prop
  | NormativeStance.freeAccessMandate => True
  | NormativeStance.costRecoveryPermitted => False

/-- Any purely dynamics-based predicate is parameter-independent of `NormativeStance`. -/
theorem tighteningLawParamIndep (law : TighteningDynamics → Prop) :
    ParamIndep (fun d (_ : NormativeStance) => law d) :=
  paramIndepOfDynamics law

/-- Concrete tightening dynamics witness: an API price increase (`+200 bps`) under a locked
regime resolving to further tightening. -/
def sampleTightening : TighteningDynamics :=
  { trigger := TighteningTrigger.apiTightenOrPrice
    priceDeltaBps := 200
    regime := RecourseRegime.lowRecourseLocked
    outcome := PolicyOutcome.tightenFurther }

/-- **Normative openness (`独 ⊭`):** even when a dynamics-only law holds on `sampleTightening`,
it cannot entail `NormativelyIllegitimate` across rival evaluative stances. -/
theorem tighteningDynamicsCannotEntailIllegitimacy
    (law : TighteningDynamics → Prop) (hObs : law sampleTightening) :
    ¬ (∀ d v, law d → NormativelyIllegitimate v) :=
  (tighteningLawParamIndep law).cannotEntail (Target := NormativelyIllegitimate)
    (d := sampleTightening) (v := NormativeStance.freeAccessMandate) hObs
    (v₀ := NormativeStance.costRecoveryPermitted) (fun h => h)

/-- Closed-certificate form of `独 ⊭`: no dynamics-only predicate can be both sound and
complete for `NormativelyIllegitimate` across rival evaluative stances. -/
theorem tighteningDynamicsRefutesClosedNormCert (law : TighteningDynamics → Prop) :
    ((∀ p : TighteningDynamics × NormativeStance, law p.1 → NormativelyIllegitimate p.2) →
      ¬ law sampleTightening) ∧
    ((∀ p : TighteningDynamics × NormativeStance, NormativelyIllegitimate p.2 → law p.1) →
      law sampleTightening) ∧
    ¬ ((∀ p : TighteningDynamics × NormativeStance, NormativelyIllegitimate p.2 → law p.1) ∧
       (∀ p : TighteningDynamics × NormativeStance, law p.1 → NormativelyIllegitimate p.2)) :=
  paramIndepRefutesClosedCert
    (law := fun d (_ : NormativeStance) => law d)
    (tighteningLawParamIndep law)
    (Target := NormativelyIllegitimate)
    (d := sampleTightening)
    (v := NormativeStance.freeAccessMandate)
    (v₀ := NormativeStance.costRecoveryPermitted)
    trivial
    (fun h => h)

/-- **Help-irrelevance corollary (`独 ⊭`):** beside a satisfied dynamics-only fact, no premise
accepted by `costRecoveryPermitted` can entail `NormativelyIllegitimate`. -/
theorem dynamicsCannotCloseNormativeGap
    (law : TighteningDynamics → Prop) (hObs : law sampleTightening)
    {premise : NormativeStance → Prop}
    (hPrem : premise NormativeStance.costRecoveryPermitted) :
    ¬ (∀ v, premise v → law sampleTightening → NormativelyIllegitimate v) :=
  fun hEntails =>
    (tighteningLawParamIndep law).notStrictlyWeaker
      (Target := NormativelyIllegitimate) (premise := premise)
      (d := sampleTightening) hEntails
      (v₀ := NormativeStance.costRecoveryPermitted) hObs
      ⟨NormativeStance.costRecoveryPermitted, hPrem, fun h => h⟩

end Dao.Alignment.Theory.PlatformReturn
