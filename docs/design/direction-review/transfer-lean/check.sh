#!/usr/bin/env bash
# Focused reproduction, including just the new slice of Dao.Test.Axioms.
set -euo pipefail
usage() {
  echo "Usage: $0 [--possibility|--ends|--concern|--routes|--materials|--diagrams|--assays|--moving [FILE.lean]]" >&2
  exit 2
}
consumer=
if (( $# == 2 )) && [[ ( $1 == --materials || $1 == --diagrams || $1 == --assays || $1 == --moving ) && -f $2 ]]; then
  case $2 in
    /*) consumer=$2 ;;
    *) consumer="$PWD/$2" ;;
  esac
elif (( $# > 1 )); then
  usage
fi
case ${1:-} in
  ""|--possibility|--ends|--concern|--routes|--materials|--diagrams|--assays|--moving) ;;
  *) usage ;;
esac
src=$(cd "$(dirname "$0")" && pwd)
base=$(dirname "$src")
cd "$src/../../../../formal"
out=$(mktemp -d "${TMPDIR:-/tmp}/common-reading.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_NUM_THREADS=1
# These slices compile only their own prerequisites against Lean.
if [[ ${1:-} == --materials || ${1:-} == --diagrams || ${1:-} == --assays || ${1:-} == --moving ]]; then
  export LEAN_PATH="$out"
else
  ./lakew build Dao.Core
  export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"

  # Use the repository's zero-axiom policy for generated and private declarations too.
  python3 - "$out/Focused.lean" <<'PY'
from pathlib import Path
import re
import sys

audit = Path("Dao/Test/Axioms.lean").read_text()
module = "Dao.Core.CommonReading"
guards = audit.split("-- `" + module + "`", 1)[1].split("\n", 1)[1].split("\n-- `", 1)[0]
names = re.findall(r"^theorem (\w+)", Path("Dao/Core/CommonReading.lean").read_text(), re.M)
if not names or names != re.findall(r"#print axioms Dao\.Core\.CommonReading\.(\w+)", guards):
    sys.exit("Core theorem list and guards disagree.")
policy = audit[audit.index("  let checkZeroAxiom ("):audit.index("  let checkStdAxioms (")]
Path(sys.argv[1]).write_text("import Lean\nimport Dao.Core\n" + guards + """
run_cmd do
  let env ← Lean.getEnv
  let mut total := 0
  let mut failures : Array String := #[]
""" + policy + """
  for (n, _) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    if modName == `Dao.Core.CommonReading then
      let ax ← Lean.collectAxioms n
      failures := checkZeroAxiom modName n ax failures
      total := total + 1
  if !failures.isEmpty || total == 0 then
    throwError "CommonReading audit failed {failures}"
  Lean.logInfo m!"CommonReading checked {total} declarations."
""")
print(f"Checking {len(names)} individual Core guards.")
PY
  lean -j1 -DwarningAsError=true "$out/Focused.lean"
fi

compile() {
  if ! lean -j1 -DwarningAsError=true -R "$1" -o "$out/$2.olean" "$1/$2.lean" >"$out/$2.log" 2>&1; then
    cat "$out/$2.log" >&2
    return 1
  fi
}

# Audit the complete module contents with the shared checker in
# addition to exact reports for individual public theorems.
verify() {
  local m
  printf 'import ProofAudit\n' > "$out/Scope.lean"
  for m in "$@"; do
    compile "$src" "$m"
    echo "import $m" >> "$out/Scope.lean"
    python3 - "$src/$m.lean" "$out/$m.log" <<'PY'
from pathlib import Path
import re
import sys

source, log = map(Path, sys.argv[1:])
names = re.findall(r"^theorem (\w+)", source.read_text(), re.M)
answers = log.read_text().splitlines()
if not names or len(names) != len(answers):
    sys.exit(f"{source.name} has missing or extra reports.\n" + log.read_text())
none = set("""
ThinReply.physical TwoReplies.sameStart TwoReplies.unchanged TurnScript.valid
TurnScript.transfer LastRead.common EarlierRead.cons EarlierRead.equal EarlierRead.covers
EarlierRead.ordinary EarlierRead.delayed TurnTiming.onTime LateSignal.weaker
VisibleStart.reverse VisibleStart.now
MovingAssay.first AssayScale.holdSame MarkDecision.single SpareFlight.freeChoice
TrialBudget.mirrorSpare
StrictRecord.recorded ProbeCount.length
DiagramEvidence.pool DiagramEvidence.fullIff DiagramEvidence.partIff DiagramEvidence.basis
DiagramEvidence.reduce ProbeBank.unions IsolatingRun.collective IsolatingRun.unit
RenewalLaw.finitePorts RenewalLaw.deterministic RenewalLaw.stored RenewalLaw.produced
RenewalLaw.openStep RenewalLaw.self UseLine.wf UseLine.closedAt UseLine.afterFirst
UseLine.first RecordLimit.starBinary RecordCompletion.retain Transcript.length
FailureCover.small CommonBasis.individual
ChoiceTests.signsIff ChoiceTests.misses BinaryEvidence.binary BinaryEvidence.fromNo
BinaryEvidence.self SmallCover.restrictTo FirstSelection.present FirstSelection.initial
DisjointAssembly.source DisjointAssembly.combine DisjointContext.sideReady SeedHistory.least
SeedHistory.down
RouteRecord.reached RouteRecord.position RouteRecord.endpoints RouteRecord.admitsEnd
RouteRecord.carry RouteRecord.familyIff RouteOpportunity.earlier RouteOpportunity.seenIff
RouteOpportunity.full RouteOpportunity.persists RouteOpportunity.absent
RouteOpportunity.greatest RouteExtension.empty RouteExtension.observeNext
RouteExtension.realize RouteExtension.append RouteExtension.before LastingReasons.apartLater
LastingReasons.apartOpen LastingReasons.foreverIff LastingReasons.common
ReasonFork.cannotRejoin ReasonFork.narrowed CommonOrigin.readIff CommonOrigin.across
LocalChoice.rejected Ongoing.path Ongoing.visible Ongoing.denied Ongoing.unionIff Ongoing.later
Ongoing.follows Fulfillment.remains Fulfillment.avoids Fulfillment.noJointTime
Unfinished.reconstruct Unfinished.exitStable Unfinished.apartTimes Unfinished.exitAt
Unfinished.possible LocalMenus.stageAt LocalMenus.stageFlat LocalMenus.below
LocalMenus.exitFlat LocalMenus.longer Beforehand.still Beforehand.atStop
Beforehand.thresholdsStable Beforehand.stopsStable MenuTest.ofAgree Prospective.active
Prospective.goes Prospective.pass PastNeeded.project PastNeeded.historyIff HistoryTime.tick
HistoryTime.available HistoryTime.lift HistoryTime.repeated HistoryTime.small
ReadingRoute.stableIff ReadingRoute.clear ReadingRoute.largest ReadingRoute.missed
ReadingRoute.underlying DelayTest.off DelayTest.outsideMax DelayTest.offId DelayTest.bare
SeparateEnds.sound ReadingSize.stable ReadingSize.current PhaseEnds.adjacent
RouteViews.timeMatch RouteViews.choices CycleEvidence.possible RouteConcern.steps
RouteConcern.agrees RouteConcern.asRanking RouteConcern.conflict
EvidenceClosure.largest EvidenceClosure.eligibleIff EvidenceClosure.refl EvidenceClosure.trans
EvidenceClosure.edge EvidenceClosure.mono EvidenceClosure.closed EvidenceClosure.direct
Coverage.included Coverage.compose Coverage.menu Coverage.coverIff Coverage.privateIff
DisclosedEnds.holds DisclosedEnds.basis DisclosedEnds.bare FiniteEvidence.allFragments
Incompatible.dense EvidenceSize.successor FutureRegions.cross FutureRegions.basis
SignedChoices.signs SignedChoices.byEndsIff SignedChoices.silence SignedChoices.rankedIff
SignedChoices.toNames SharedPolicy.weaken SharedPolicy.maximalIff SharedPolicy.common
SharedPolicy.update FiniteCharacter.identity FiniteCharacter.pass FiniteCharacter.first
Countdown.stepIff Countdown.separated Countdown.toZero Countdown.frozenShort Countdown.finitary
Countdown.frozenSeparates SignedMemory.same SignedMemory.retain RegionalMemory.incidence
ConcernTransfer.anchors ConcernTransfer.menus ConcernTransfer.path
ContactReading.passive Remaining.localRun Remaining.bumpAt Hidden.sole
FourChoice.noContest Abstain.solves Trial.sampled Contrast.trialEq
Scheduled.feasible Scheduled.present Executed.runAll Executed.rightIff Later.trials
HistoryChecks.chain HistoryChecks.pairwise HistoryChecks.onlyNext HistoryChecks.endpointIff
HistoryChecks.noMeeting PathLoss.divide PathLoss.self OrderLoss.opposite Overcheck.gather Overcheck.witnessed UnboundedMenu.initial
UnboundedMenu.physical UnboundedMenu.finiteDepth UnboundedMenu.impossible
Horizon.finite Horizon.uniformIff FuturePolicy.inspectIff FuturePolicy.samePolicy
HiddenMove.enabled HiddenMove.unchanged HiddenMove.oldGuarantees HiddenMove.responsibleIff HiddenMove.wait
""".split())
prop = set("""
ThinReply.sameRun ThinReply.sound TurnScript.undoLength EarlierRead.noCount
EarlierRead.acrossEarly EarlierRead.built ReleaseWindow.generated LateSignal.samePrefix
LateSignal.later FindRoutes.found PlanAssay.allSignsIff SameBatch.permutation
MovingAssay.live MovingAssay.tail AssayMarks.gain TestHorizon.shift TrialBudget.valid
EventualTest.runs StableSplit.second LiveRecord.original
RenewalLaw.finiteOutputs RecordLimit.binaryMenus Transcript.same Transcript.exact
MixedUse.empty
DisjointAssembly.nonempty DisjointContext.fixed DisjointContext.fixedSize
DisjointContext.growing ListedMenus.listIff ListedMenus.clean CheckCapacity.failed
RouteExtension.seenAppend Ongoing.directed Unfinished.everyTime Unfinished.achieved
Unfinished.never LocalMenus.stageFit Prospective.rule ReadingRoute.hitReady
OnlineReading.sameReport OnlineReading.update ForcedPhase.sameSide ForcedPhase.equivalent
PhaseEnds.stops PhaseReading.packed PhaseReading.toggles PhaseReading.fourSteps
PhaseReading.twoSteps CycleEvidence.shift OddCycle.bit OddCycle.recorded OddCycle.offer
OddCycle.noFlip
FiniteEvidence.supported Countdown.supported Countdown.tail Countdown.forced
SignedMemory.length SignedMemory.extend CheckEnds.exhaustive CheckEnds.edgesExact
ContactReading.nestedPowers CheckReading.probes Remaining.away Remaining.outside
Remaining.complete Influence.sourcesAppend Influence.sourcesOne Hidden.unused
Marks.append Marks.single Marks.off Reopen.onceEach Trial.listed Contrast.eligible
Scheduled.liftPlan Scheduled.liftIff SecondChance.sameLanguage Executed.traceIff
Executed.collectMenu Revise.sensors Later.menus Later.transfer Later.firstSound
HiddenMove.within HiddenMove.bothWays FieldReturn.faithful FieldReturn.difference FieldReturn.touch
FieldReturn.horizontal FieldReturn.crossing FieldReturn.feed FieldReturn.realize
FieldLimit.movesIff FieldLimit.returnsIff FieldLimit.row FieldLimit.shift FieldLimit.inside
FieldLimit.universalIff FieldStudy.answer FieldStudy.actual NewConflict.fromTriples NewConflict.toTriples
""".split())
choice = set("""
Transport.forced Transport.commuteIff Transport.one Transport.follows Transport.realized
Transport.reachIff Transport.prepareSource Transport.test Transport.decisionIff Transport.coarse
PathLoss.crossing PathLoss.groupIff PathLoss.firstIff PathLoss.witnessIff PathLoss.actionIff
OrderLoss.label OrderLoss.two OrderLoss.flipIff OrderLoss.fixedIff
NewConflict.triplesIff NewConflict.pairIff NewConflict.singleIff NewConflict.closesIff
NewConflict.ambiguous NewConflict.policyIff
HistoryChecks.histories HistoryChecks.changes HistoryChecks.historyIff HistoryChecks.reclassified
Overcheck.falseAlarm Overcheck.rejected UnboundedMenu.bound UnboundedMenu.notFinite UnboundedMenu.limit
Responsible.policyIff Horizon.readyIffAll FuturePolicy.fromTests HiddenMove.physical HiddenMove.boundary HiddenMove.shortMisses
FieldReturn.partner FieldReturn.linked FieldReturn.constant FieldLimit.extend FieldLimit.splitIff
FieldLimit.certIff FieldLimit.missed
""".split())
classical = set("""
ThinReply MarkReply TwoReplies ShortScript TurnScript FeedbackBudget LastRead EarlierRead
TurnTiming ReleaseWindow StartCondition WindowTime LateSignal LastSlot FindRoutes PlanAssay
VisibleStart MovePause ArrivalOrder ReleaseOrder EveryDeadline SameBatch
MovingAssay AssayMarks AssayScale MarkDecision SpareFlight LocalRivals BlindTrial Occupied
RemainingTests TestHorizon LongPreparation FlipRecord TrialBudget EventualTest StableSplit
LiveRecord SamePreparation ActualRecord
StrictRecord GateReading FlightUse AssaySize ProbeCount Reinforcement FlightCount Reopening
EffectReading FlightEnds DelayEffect ReadAssay
DiagramEvidence DiagramMatch ProbeBank IsolatingRun RenewalLaw UseLine RenewalProfile
RecordLimit RecordCompletion Transcript SingleCompletion FailureCover CommonBasis CommonUse
RenewalColumns RenewalLimit RenewalEvidence MixedUse
ChoiceTests CommonTest BinaryEvidence SmallCover MaterialCut FirstSelection DisjointAssembly
DisjointContext ScheduleChoice SeedHistory ScheduleBoundary BinaryWidth ProductGoals
ListedMenus CheckCapacity
RouteRecord RouteOpportunity RouteExtension LastingReasons ReasonFork CommonOrigin LocalChoice
Ongoing Fulfillment Unfinished LocalMenus Beforehand MenuTest Prospective PastNeeded
HistoryTime ReadingRoute DelayTest SeparateEnds ReadingSize OutcomeSeries RouteReadings
RegionTest OnlineReading ForcedPhase PhaseEnds PhaseReading RouteViews CycleEvidence LearnStops
RouteConcern OddCycle
EvidenceClosure Coverage DisclosedEnds FiniteEvidence Incompatible EvidenceSize FutureRegions
RequiredQuestion OutcomeEvidence DirectWitness Revision SharedPolicy ComparisonTable
PhysicalTable GoalLanguage FiniteCharacter PatternClosure GoalOrder StableSyntax Countdown
RecordMemory SignedMemory RegionalMemory ChangedOptions CheckEnds ReleaseChoice
""".split())
standard = set("""
MarkReply.atGate MarkReply.firstSign MarkReply.lastSign MarkReply.middle MarkReply.kept
ReleaseWindow.dropBound ReleaseWindow.held ReleaseWindow.speed ReleaseWindow.fast
WindowTime.fromCounts WindowTime.cross FindRoutes.missing FindRoutes.valid PlanAssay.lastIff
VisibleStart.sufficient VisibleStart.delay VisibleStart.available VisibleStart.computed
VisibleStart.script VisibleStart.samePlan MovePause.nilTime MovePause.shift MovePause.formed
MovePause.equalLoad ArrivalOrder.lay ArrivalOrder.make ArrivalOrder.formed ReleaseOrder.freeAt
ReleaseOrder.shortage SameBatch.known
MovingAssay.polarity MovingAssay.length MovingAssay.localStep AssayMarks.longer
Occupied.holdOne Occupied.waitOrGrow Occupied.prepare Occupied.smallLive TestHorizon.settled
LongPreparation.pairs LongPreparation.series LongPreparation.generated LongPreparation.freeAt
FlipRecord.swapped FlipRecord.reversed FlipRecord.past TrialBudget.listed LiveRecord.coincide
LiveRecord.sameRecord ActualRecord.emitted ActualRecord.produced
FlightUse.balance AssaySize.readout Reinforcement.bound Reinforcement.line Reinforcement.reach
Reinforcement.localLaw Reinforcement.universal FlightCount.step FlightCount.replay
FlightCount.formed FlightCount.law FlightCount.access EffectReading.present DelayEffect.rights
ReadAssay.represents ReadAssay.accepted ReadAssay.measured
UseLine.validAt UseLine.unbounded
BinaryEvidence.positive BinaryEvidence.negative SmallCover.count SmallCover.smallList
SmallCover.rows DisjointAssembly.meanings DisjointAssembly.possible DisjointAssembly.height
DisjointAssembly.atZero DisjointAssembly.joinAt DisjointAssembly.built
DisjointAssembly.stockIff DisjointContext.bound DisjointContext.execute DisjointContext.pack
DisjointContext.growingSize ScheduleChoice.worksIff ListedMenus.edgesIff
ListedMenus.positiveIff ListedMenus.negativeIff CheckCapacity.scanIff
RouteExtension.same HistoryTime.switch HistoryTime.supply OutcomeSeries.realize
PhaseReading.combine RouteViews.clock CycleEvidence.earlier CycleEvidence.later
CycleEvidence.past CycleEvidence.foundIff CycleEvidence.after LearnStops.repeated
LearnStops.pending LearnStops.mem LearnStops.picked LearnStops.noPair LearnStops.positive
OddCycle.rooted OddCycle.updates OddCycle.data OddCycle.readThree OddCycle.noStatic
OutcomeEvidence.realize ComparisonTable.coversIff PhysicalTable.reversed PatternClosure.within
StableSyntax.full RecordMemory.later
""".split())
quotient = set("""
EventualTest.reflect
IsolatingRun.formed RenewalLaw.unique RenewalProfile.available RenewalProfile.single
RenewalColumns.top MixedUse.view MixedUse.formed
""".split())
choice_only = set("""
FailureCover.meetIff FailureCover.identified
""".split())
for name, line in zip(names, answers):
    decl = f"{source.stem}.{name}"
    if source.stem in {"LearnedReading", "Possibility", "ReturnReading", "AdaptiveTest"} or decl in none or (
        source.stem == "Responsible" and decl != "Responsible.policyIff"
    ):
        expected = "does not depend on any axioms"
    elif decl in quotient:
        expected = "depends on axioms: [Quot.sound]"
    elif decl in choice_only:
        expected = "depends on axioms: [Classical.choice]"
    elif decl in prop:
        expected = "depends on axioms: [propext]"
    elif source.stem in classical and decl not in standard:
        expected = "depends on axioms: [propext, Classical.choice, Quot.sound]"
    elif source.stem in {"FutureEvents", "JointLoss", "SwapTest", "SwapSchedule"} or decl in choice:
        expected = "depends on axioms: [propext, Classical.choice, Quot.sound]"
    else:
        expected = "depends on axioms: [propext, Quot.sound]"
    if not line.endswith(f".{name}' {expected}"):
        sys.exit(f"Unexpected report for {source.name} {name}.\n" + line)
print(f"{source.stem} verified {len(names)} axiom reports.")
PY
  done
  {
    printf 'run_cmd Audit.auditModules [`%s' "$1"
    shift
    for m in "$@"; do printf ', `%s' "$m"; done
    printf ']\n'
  } >> "$out/Scope.lean"
  if ! lean -j1 -DwarningAsError=true "$out/Scope.lean" >"$out/Scope.log" 2>&1; then
    tail -24 "$out/Scope.log" >&2
    return 1
  fi
  grep 'checked .* named public theorems' "$out/Scope.log"
}

compile "$base" ProofAudit

choices() {
  verify ChoiceTests CommonTest BinaryEvidence SmallCover
}

assays() (
  out="$out/assays"
  mkdir "$out"
  export LEAN_PATH="$out:$LEAN_PATH"
  for m in Encounter Joint Evidence Collision Pairing Faces Control OldUse ReturnPath \
      FirstReturn Attainment TransferTest SplitChannels Reordered BothReturns Strength UseTransfer; do
    compile "$base/formation-of-concern" "$m"
  done
  verify StrictRecord GateReading FlightUse AssaySize ProbeCount Reinforcement FlightCount \
    Reopening EffectReading FlightEnds DelayEffect ReadAssay
  if [[ ${1:-} != --assays ]]; then
    for m in EarlyPairs BusyWindow LocalMarks ContactSites Spent Protection Admission Lasting \
        Origin OneReturn Exclusive Reopen Feedback; do
      compile "$base/formation-of-concern" "$m"
    done
    verify MovingAssay AssayMarks AssayScale MarkDecision SpareFlight LocalRivals BlindTrial \
      Occupied RemainingTests TestHorizon LongPreparation FlipRecord TrialBudget \
      EventualTest StableSplit LiveRecord SamePreparation ActualRecord \
      ThinReply MarkReply TwoReplies ShortScript TurnScript FeedbackBudget LastRead \
      EarlierRead TurnTiming ReleaseWindow StartCondition WindowTime LateSignal \
      LastSlot FindRoutes PlanAssay VisibleStart MovePause ArrivalOrder ReleaseOrder \
      EveryDeadline SameBatch
    lean -j1 -DwarningAsError=true "$src/CheckFeedback.lean"
  fi
  if [[ -n $consumer ]]; then
    lean -j1 -DwarningAsError=true "$consumer"
  fi
)

diagrams() (
  out="$out/diagrams"
  mkdir "$out"
  export LEAN_PATH="$out:$LEAN_PATH"
  if [[ ${1:-} == --diagrams ]]; then
    mkdir -p "$out/Dao/Core"
    for m in Meta Arithmetic Unfolding Observation Persistence Boundaries FiniteLog; do
      compile "$PWD" "Dao/Core/$m"
    done
    verify FiniteCharacter PatternClosure GoalOrder
  fi
  for m in FiniteChoice Assembly Network Wiring Catalogue OpenInputs Transfer WiringIdentity \
      FinitePart Splicing Substitution FiniteRange Material Novelty FirstLoss Locality \
      BranchAssignment SharedOrigin FirstUse Offers Requirements Reuse \
      SharedSubstitution TreeDiagram UniformTests; do
    compile "$base/causal-order/formation" "$m"
  done
  compile "$base/continuation" ChoiceAndUse
  compile "$base/continuation" SharedUse
  verify AdaptiveTest DiagramEvidence DiagramMatch ProbeBank IsolatingRun RenewalLaw UseLine \
    RenewalProfile RecordLimit RecordCompletion Transcript SingleCompletion \
    FailureCover CommonBasis CommonUse RenewalColumns RenewalLimit \
    RenewalEvidence MixedUse
  if [[ -n $consumer ]]; then
    lean -j1 -DwarningAsError=true "$consumer"
  fi
)

materials() (
  # Assemble against this checkout only. Keep unqualified formation
  # module names separate from other lines in the default run.
  out="$out/materials"
  mkdir "$out"
  export LEAN_PATH="$out:$LEAN_PATH"
  for m in Assembly Substitution FirstUse Offers Material Stock Onset Propagation \
      Novelty Depth Origin Impact; do
    compile "$base/causal-order/formation" "$m"
  done
  verify MaterialCut FirstSelection \
    DisjointAssembly DisjointContext ScheduleChoice SeedHistory ScheduleBoundary \
    BinaryWidth ProductGoals ListedMenus CheckCapacity
  if [[ -n $consumer ]]; then
    lean -j1 -DwarningAsError=true "$consumer"
  fi
)
if [[ ${1:-} == --materials || ${1:-} == --diagrams || ${1:-} == --assays || ${1:-} == --moving ]]; then
  compile "$base/causal-order" OrderBasis
  compile "$base/formation-of-concern" Choice
  verify EvidenceClosure Coverage SignedChoices ConcernTransfer FiniteEvidence \
    GoalLanguage
  if [[ $1 == --assays || $1 == --moving ]]; then
    verify ChoiceTests CommonTest
    assays "$1"
    exit 0
  fi
  choices
  if [[ $1 == --materials ]]; then
    verify ComparisonTable
    materials
  else
    diagrams --diagrams
  fi
  exit 0
fi

if [[ ${1:-} == --concern ]]; then
  compile "$base/formation-of-concern" Choice
  verify EvidenceClosure Coverage SignedChoices ConcernTransfer
  exit 0
fi
for m in OrderBasis Presentation Reconstruction Exchange Reachable; do
  compile "$base/causal-order" "$m"
done

routes() {
  compile "$base/formation-of-concern" Choice
  verify ConcernTransfer RouteRecord RouteOpportunity RouteExtension LastingReasons ReasonFork \
    CommonOrigin LocalChoice Ongoing Fulfillment Unfinished LocalMenus Beforehand \
    MenuTest Prospective PastNeeded HistoryTime ReadingRoute DelayTest SeparateEnds \
    ReadingSize OutcomeSeries RouteReadings RegionTest OnlineReading ForcedPhase \
    PhaseEnds PhaseReading RouteViews CycleEvidence LearnStops RouteConcern OddCycle
}
if [[ ${1:-} == --routes ]]; then
  compile "$base/causal-order" HistoryTree
  verify Possibility EvidenceClosure Coverage SignedChoices DisclosedEnds FiniteEvidence \
    Incompatible EvidenceSize FutureRegions GoalLanguage
  routes
  exit 0
fi
if [[ ${1:-} == --ends ]]; then
  verify Possibility Responsible Horizon
else
  for m in Identity Availability HistoryTree Paths; do
    compile "$base/causal-order" "$m"
  done
  for m in Turns Meeting; do
    compile "$base/formed-dependence/neighbors" "$m"
  done
  verify Possibility FutureEvents JointLoss Responsible Horizon FuturePolicy HiddenMove \
    Overcheck HistoryChecks UnboundedMenu PathLoss OrderLoss NewConflict
fi
if [[ ${1:-} == --possibility ]]; then
  exit 0
fi

compile "$base" BranchingWindow
for m in Inquiry Descent Transformers Matching Distinction FiniteTests ExistingResults; do
  compile "$base/causal-order/history" "$m"
done
verify EvidenceClosure Coverage DisclosedEnds FiniteEvidence Incompatible EvidenceSize FutureRegions \
  RequiredQuestion OutcomeEvidence DirectWitness SignedChoices Revision SharedPolicy \
  ComparisonTable PhysicalTable GoalLanguage FiniteCharacter PatternClosure GoalOrder StableSyntax \
  Countdown RecordMemory SignedMemory RegionalMemory ChangedOptions CheckEnds

# Release uses the group-valued Contact and has its own Transport.
# Keep both distinct from their namesakes in the learning proofs.
(
  out="$out/release"
  mkdir "$out"
  export LEAN_PATH="$out:$LEAN_PATH"
  for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dep"
  done
  compile "$base/formed-dependence" Contact
  for m in Reciprocal Loop; do
    compile "$base/formed-dependence/return" "$m"
  done
  for m in Output Transport Detour Criterion; do
    compile "$base/formed-dependence/release" "$m"
  done
  verify ReleaseChoice
)
if [[ ${1:-} == --ends ]]; then
  exit 0
fi

routes
choices
materials
diagrams
assays

for m in SeedWords SeedDepth SeedLearner SeedCapacity SeedLimit SeedPractice; do
  compile "$base/learning-seed" "$m"
done
compile "$base/learning-renewal" TwoReadings
compile "$base/learning-seed" SeedBridge
for m in ChangingEffects EffectLevels Contact Scope Turn Reversal; do
  compile "$base/changing-effects" "$m"
done
for m in ProcessOrder ProcessLanguage BranchWitness; do
  compile "$base/revisable-learning" "$m"
done

# The two research directories each have a Contact.lean. Keep the
# transport law qualified. Use a separate output path for unqualified field modules below.
for dep in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$dep"
done
mkdir -p "$out/formed-dependence"
compile "$base" formed-dependence/Contact

verify ReturnReading \
  LearnedReading ContactReading JumpReading Correction CheckReading \
  Remaining Influence ContactOrder Signal Hidden FourChoice Abstain Marks Reopen Trial Contrast \
  Scheduled SecondChance Executed JointSignal Revise Later CheckLater Transport

# Square and its successors use the other (group-valued) Contact.
# Keep each unqualified import in the tree in which it was proved.
(
  out="$out/grid"
  mkdir "$out"
  export LEAN_PATH="$out:$LEAN_PATH"
  for m in Contact Square Potential Rays RelayField Detect; do
    compile "$base/formed-dependence" "$m"
  done
  verify FieldReturn FieldLimit FieldStudy SwapTest SwapSchedule
)
