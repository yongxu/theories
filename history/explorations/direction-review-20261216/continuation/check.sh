#!/usr/bin/env bash
# Compile only the transitive sources of this argument, with an empty project cache.
set -euo pipefail
encounters=false
if [[ ${1:-} == --encounters ]]; then encounters=true; shift; fi
if (( $# > 1 )); then
  echo "Usage: bash check.sh [--encounters] [path/to/formal/.lake/packages]" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$here/.." && pwd)
if (( $# == 1 )); then packages=$(cd "$1" && pwd); fi
cd "$base/../../../formal"
packages=${packages:-"$PWD/.lake/packages"}
if [[ ! -d "$packages/mathlib/.lake/build/lib/lean/Mathlib" ]]; then
  echo "Supply the compiled formal/.lake/packages for this toolchain." >&2
  exit 2
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/continuation.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/Dao/Core"
export LEAN_NUM_THREADS=1 LEAN_PATH="$tmp"
for dir in "$packages"/*/.lake/build/lib/lean; do
  if [[ -d "$dir" ]]; then LEAN_PATH="$LEAN_PATH:$dir"; fi
done
compile() {
  local folder="$1" name
  shift
  for name in "$@"; do
    test ! -e "$tmp/$name.olean" || { echo "Duplicate module $name" >&2; exit 1; }
    lean -j1 -DwarningAsError=true -R "$folder" -o "$tmp/$name.olean" "$folder/$name.lean"
  done
}
compile "$PWD" Dao/Core/{Meta,Arithmetic,Unfolding,Observation}
compile "$base" ProofAudit
compile "$base/formation-of-concern" Choice
compile "$base/transfer-lean" EvidenceClosure Coverage SignedChoices ConcernTransfer ChoiceTests
compile "$base/causal-order" OrderBasis
compile "$base/causal-order/formation" FiniteChoice Assembly Network Wiring Catalogue OpenInputs \
  Transfer WiringIdentity FinitePart Splicing Substitution FiniteRange Material Novelty FirstLoss \
  Locality BranchAssignment SharedOrigin FirstUse Offers Requirements Reuse SharedSubstitution \
  TreeDiagram UniformTests
compile "$base/formed-dependence" Contact
compile "$base/formed-dependence/composites" Catalysis Two Build Record Scan Distinctions \
  Relay Follow Interference Shortcut Cage Models
compile "$base/learning-renewal" Combine
compile "$base/joint-redirection" JointDecision
compile "$here" ChoiceAndUse SharedUse LiveCalls LocalDecision Check

if [[ $encounters != true ]]; then exit 0; fi
# Additional transitive dependencies of the concrete encounter. Leave
# the short, abstract argument available independently on a shared machine.
mkdir -p "$tmp/Dao/Alignment"
compile "$PWD" Dao/Core/Persistence Dao/Core/Openness Dao/Core/Boundaries \
  Dao/Core/SituationOperator Dao/Core/ScaleUnit Dao/Core/SurgicalIntervention \
  Dao/Core/CoproductAndCovering Dao/Core/CausalPosetAndFeedback Dao/Core/Composition \
  Dao/Alignment/CoAlignment Dao/Core/AttentionAndCompression Dao/Core/CausalCompression \
  Dao/Core/Continuation
compile "$base/causal-order" Presentation Reconstruction Exchange Reachable Identity Availability
compile "$base/formed-dependence/neighbors" Turns Meeting
compile "$base/formed-dependence/division" LocalPulse PartitionLaw Delivery Obstruction TwoLeft \
  Retention Changing DynamicCut Inheritance ReflectionLaw ThreeWay Opportunity Expenditure \
  LastContact
compile "$base/formation-of-concern" Encounter Joint Evidence Collision Pairing Faces RevisionCost \
  Control Crossing Intervention Correction Access
compile "$base/transfer-lean" FiniteEvidence GoalLanguage CommonTest BinaryEvidence SmallCover \
  Possibility FutureEvents JointLoss
# The historical and the action modules both use Inquiry. Keep the
# former under a distinct module name in the temporary build only.
history="$base/causal-order/history"
cp "$history/Inquiry.lean" "$tmp/OriginInquiry.lean"
grep -qx 'import Inquiry' "$history/Matching.lean"
sed 's/^import Inquiry$/import OriginInquiry/' "$history/Matching.lean" > "$tmp/Matching.lean"
compile "$tmp" OriginInquiry
compile "$history" Transformers
compile "$tmp" Matching
compile "$history" UniformChoice

# Same three immutable sources as joint-redirection/check.sh.
archive=51a1415c6735e7d335ae750331a5ea5ef3d6c4eb:experiments/integrated-correction/general-framework/generative-basis/lean
for path in GenerativeCore universal-ethics/OrganizationalRuleInheritance universal-ethics/JointPracticeContinuation; do
  name=${path##*/}
  git show "$archive/$path.lean" > "$tmp/$name.lean"
  compile "$tmp" "$name"
done
compile "$base/learning-renewal" AdmissionReach
compile "$base/rework" RosterRevoke
compile "$base/propagation/relay" CausalDepth SingleChanges PortDelivery

compile "$base/joint-redirection" ChoiceAcrossTrials CommonAction Residue HiddenPartner \
  AnotherRoute CleanExit Attempts TryAll Feedback BeforeTheyMeet AlreadyThere FixedChanges \
  OnlyThree TrialRecord Inquiry Transmission LostCombination Reconsider Hearing Deadline Agreement \
  SecondHearing RelayDeadline Actuation Window OneWindow JointPoll ReviewBudget Spacing Rebuild \
  PulseEvidence Joined AfterDeparture HearingTime SavedCall
compile "$base/reading-in-time" ReportClock ReturnAttempts HeardCalls
compile "$base/joint-redirection" BetweenPartners WithoutTheFirst FirstSeparation MakingRoom \
  MovingTheDifference OneMorePartner KeepTheChoice ChooseLater ThreeReplies UnequalTime UseTheReply \
  TwoDeliveries TheTwoMeet ForcedProbe WhatWasPresent SeenByAnother CommonOpportunity \
  OneAttemptLater RestoringTheOthers CommonPrecursor TwoPossibleStocks EachCanMakeTheOther \
  NoFreeRecord WhichRecord AfterTheChoice RelativeToWhat HowMuchCanBeShared AtItsFirstAppearance \
  AnUnplannedLoss WhichItemsAreAtRisk BeforeTheFirstDifference AReversibleQuestion \
  WhenSomethingMustCease OnlyTheActualPartners AnInactiveProduct TwoPreparations WhoCanYield \
  HowLongCanItHelp ChangingWhomWeCount OneDevelopingHistory OutOfView WhatTheHandoffMustTell \
  WhoseLossIsForced WhatSwitchingCosts DifferentAtTheFirstCall PatternsOfExtension \
  AHistoryOfPromises WhichEventWasTheRecord ExchangeRoles RecognizedWithoutLabels KeepOrForget \
  WhatTheQuestionDisturbs AUsableRelation OnlyWhatWasRisked AtTheFirstPair WhatSufficesForTwo \
  TwoEarlierAnswers WhatTheRecordForces TwoThreeOrFour WhatTheNextOneNeeds CarryTheNewAnswer \
  WhenTheRecordMatters TwoQuestionsOneSource ExistingContacts TwoContactsForEach \
  PromisesWithoutARecord RecoveredParticipants WhatEachPlanLeaves DistinguishingParticipants \
  AllTheQuestionsAtOnce WhereBothBitsComeFrom Calendar TimelyProof Simultaneous RawReadings \
  NoBaseline Calibration SmallStock BeforePulse ThreeRuns ManySites Translation NoArchive \
  FromOneField ConservedReadings CurrentOnly TransportedSum HiddenTotal StillActive SameLaw \
  LaterActions SplitValues OmittedPlaces SignalAndCarrier TwoPlaces BornTogether SameHistory \
  WithTheFourth SwitchDirection LastUse ActualAmounts OnlyOneRun
compile "$base/reading-in-time" HandOver LastCall AtTheReceiver MissingEvidence Spread BeforeLoss \
  LocalExecution
compile "$base/joint-redirection" TheDifferenceAtTheReceiver NoRoomForASign WhenTheReportIsStale \
  LeavingAnOpening UndoingTheGap WhoActuallyLacksAPartner PassJustTheHit AcrossAllOrders \
  WithoutTheSlotLabels TheEighthCall TheUnansweredAttempt BeforeAnythingIsCleared \
  NothingHasToDisappear ReversingThePreparation WhatCompleteRemovalCosts RetainAPrefix \
  HowMuchMayRemain AtTheEarliestDeadline JustBeforeTheLastBirth WhoseNextQuestion \
  UnknownPreparation WhichPartnerRemains WhatMustBeAddressed KeepWhatTheCallRemoves \
  WhichIntermediatesWork OnlyMyEncounters WhoseOfferWorks EightPossibleContacts FourLocalStates \
  WhoCanAnswerHere AfterAnAnswer OneMoreQuestion TheNextCaller ThreeStatesMissOne FourAreNecessary \
  WhenTheRolesCoincide AfterARealWithdrawal AnotherLocalPast SixPossibleOrders IndependentChanges \
  TheOrdersInTheStock FreshFromBothSides CanChangeOnesMind WhenTheQuestionReturns \
  WhenTheCallerLeaves NoPermanentSpeaker AfterEachChange AtTheMomentOfTheCall WhichOfferIsSafe \
  ResponseConditions TwoDepartures UnseenExit TakingPart EitherSideCanAsk \
  ResponsesUnderBothOutcomes ComparedAfterActing AChangeOfOrder NeitherWasThere ThreeInsteadOfTwo \
  NoTimeToPrepare TheThreeContacts UseFirstWorkingContact SharedProbeOrMaker AskingAboutThePartner \
  OppositeDirections WhoComesFirst BringBackTheFormerPartner BeforeAndAfterTheWithdrawal
# The alternative duplicate law is the one used in the adjacent comparison.
compile "$base/formation-of-concern" SkippingActions DuplicateProduction UnfinishedWork \
  SameSuccessfulPast TwoObservedChoices ActionOrOutcome
compile "$base/joint-redirection" QuietAttempts Readiness OnlyTheHits TheSameSixSuccesses \
  AnActionAndItsRemainder
compile "$base/formation-of-concern" AfterTheSameHistory
compile "$here" OneMoreCall ContactMemory TwoEarlierChanges FirstReturnSignal WhenTheSignalMatters \
  WhichPreparation CarriedSignal ReturningReceiver RepeatedPassage RepeatedAnswer TwoTestsForAllRounds \
  NecessaryReadings FourReadings AfterTheMessage ReorderedPast RepeatedPreparation WhenRepliesBegin \
  SameEncounters FirstOldMessage WhenToPassBack DuringPreparation WhenToOpen \
  ThreeWaysBack HandingItBack CheckEncounters
python3 -B "$here/check_receipts.py"
python3 -B "$here/check_handoff.py"
