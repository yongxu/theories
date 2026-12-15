#!/usr/bin/env bash
# Rebuild the imported modules and audit every declaration in this directory.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
review=$(cd "$here/.." && pwd)
cd "$here/../../../../formal"
export LEAN_NUM_THREADS=1
./lakew build Dao.Core.CausalPosetAndFeedback Dao.Alignment.CoAlignment Dao.Core.Continuation \
  Dao.Core.Observation Mathlib.GroupTheory.SpecificGroups.Dihedral
out=$(mktemp -d "${TMPDIR:-/tmp}/joint-redirection.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean"
for lib in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
compile() {
  local dir=$1 name
  shift
  for name in "$@"; do
    test ! -e "$out/$name.olean" || { echo "Duplicate module $name" >&2; exit 1; }
    lean -j1 -DwarningAsError=true -R "$dir" -o "$out/$name.olean" "$dir/$name.lean"
  done
}
compile "$review" ProofAudit
compile "$review/organizing-action" Responses
compile "$review/causal-order" OrderBasis Presentation Reconstruction Exchange Identity Reachable Availability
compile "$review/causal-order/formation" Assembly Substitution FirstUse Offers Material Requirements Reuse
compile "$review/causal-order/formation" FiniteChoice Network Wiring Catalogue OpenInputs Transfer \
  WiringIdentity FinitePart Splicing FiniteRange Novelty FirstLoss Locality BranchAssignment \
  SharedOrigin SharedSubstitution TreeDiagram UniformTests Fold SupplyUpdate JointSimulation \
  JointSupply JointProduct
# Keep both distinct Inquiry modules without changing either source.
history="$review/causal-order/history"
cp "$history/Inquiry.lean" "$out/OriginInquiry.lean"
grep -qx 'import Inquiry' "$history/Matching.lean"
sed 's/^import Inquiry$/import OriginInquiry/' "$history/Matching.lean" > "$out/Matching.lean"
compile "$out" OriginInquiry
compile "$history" Transformers
compile "$out" Matching
compile "$history" UniformChoice
compile "$review/formed-dependence/neighbors" Turns Meeting
compile "$review/formed-dependence" Contact
compile "$review/formed-dependence/division" LocalPulse PartitionLaw Inheritance Delivery Obstruction \
  TwoLeft Retention Changing DynamicCut ReflectionLaw ThreeWay Opportunity Expenditure LastContact Divisors Four
renewal="$review/formed-dependence/renewal"
compile "$renewal" HandoffLimit LocalBalance UnfinishedPulse Residual UnitEnd Available Reaction TransferStar
# The two source directories both have Window.lean. Rename just the
# imported module and its single load site in the private build directory.
cp "$renewal/Window.lean" "$out/ReturnWindow.lean"
grep -qx 'import Window' "$renewal/Renew.lean"
sed 's/^import Window$/import ReturnWindow/' "$renewal/Renew.lean" > "$out/Renew.lean"
compile "$out" ReturnWindow Renew
compile "$renewal" RunAgain Carried Freedom Inside FormAgain SharedMode PulseReturn LastSignal
compile "$review/formed-dependence/relay" FreshRelay LocalReadings PulseRelay RemainingField
compile "$review/formed-dependence/composites" Catalysis Two Build Record Scan Distinctions \
  Relay Follow Interference Shortcut Cage Models
compile "$review/formation-of-concern" Choice Encounter Joint Evidence Collision Pairing Faces Control \
  RevisionCost Crossing Intervention Correction Access
compile "$review/transfer-lean" EvidenceClosure Coverage SignedChoices ConcernTransfer Possibility FutureEvents JointLoss \
  FiniteEvidence GoalLanguage ChoiceTests CommonTest BinaryEvidence SmallCover

# The three sources behind the older roster exercise are fixed by commit.
archive=51a1415c6735e7d335ae750331a5ea5ef3d6c4eb:experiments/integrated-correction/general-framework/generative-basis/lean
for path in GenerativeCore universal-ethics/OrganizationalRuleInheritance universal-ethics/JointPracticeContinuation; do
  name=${path##*/}
  git show "$archive/$path.lean" > "$out/$name.lean"
  compile "$out" "$name"
done
compile "$review/learning-renewal" AdmissionReach
compile "$review/rework" RosterRevoke

modules=(JointDecision LostCombination Reconsider Transmission Hearing Agreement SecondHearing
  ManyLosses Survival Extremes SharedReasons Overlap Sharing DistributedReasons
  Uncertain Deadline RelayDeadline Window Actuation
  OneWindow JointPoll PulseEvidence Joined AfterDeparture
  CommonAction Residue HiddenPartner AnotherRoute CleanExit Spacing Rebuild
  Attempts TryAll Feedback TrialRecord Inquiry ReviewBudget HearingTime SavedCall
  Calendar TimelyProof Simultaneous EarlierVote SameSchedule
  RawReadings NoBaseline Calibration ReconstructionTime SmallStock BeforePulse ThreeRuns
  ManySites Translation TwoPlaces BornTogether
  NoArchive
  OneNewComponent TwoReports Mixing Positions ThreeNames TwoNames
  NamedPoll NamedAction Intervening MissingMultiples FromThePair LocalNames
  HowMany SwapTheOrder
  OneSignature CountThePlan
  FromOneField ConservedReadings SplitValues CurrentOnly StillActive
  TransportedSum HiddenTotal SameLaw SignalAndCarrier LaterActions OmittedPlaces
  SameHistory WithTheFourth SwitchDirection
  LastUse ActualAmounts OnlyOneRun
  AcrossDivision Descendants CrossingAgain OpenOne OpenTwo TwoAreNeeded
  NewEncounter WhereAgain
  WhatWasKept
  TwoCurrents JointCurrents CommonScale AllComparisons HowFarTogether ThreeComparisons
  PairedCounts RelativeReadings IntegratedComparison
  FiniteComparisons TestSizes
  CountComparisons
  BetweenTurns OneAtATime ThroughOffers WhichCanAct BeyondTwo WhoseTurn
  OpeningAnother OutOfReach
  NoUnitSupply WithWhatRemains SignalDirection ThroughZero UntilTheEnd WhoseValues
  FromInvitations WhenEveryoneMeets AnotherOrigin LeftUnheard FirstSilence SameBackground
  OneMoreStart OneOpen OneFork SameOpening
  AnySender AloneAtTheCenter StillOutside OneExcluded EveryPair OutOfPhase OneSwap
  StayingAvailable WhenItArrives PrivateWindow
  LocalReplies NoAssignment WhoCanBegin TwoRepliesHere TwoLeftHere SameSilence
  ThirdReply AThirdPlace
  NoFourth BeforeItStopped
  WhichRefusal
  SpeakInTime ActOnTheSum TwoDivisionsHere FromActualAttempts DesignatedPlace
  CommonField WhatCouldReach ReadTheLastTwo WhoseActCanCount
  AllThatMatters OneAbleActor NoPublicClock TimeRemembered NoNameToCall WhoWasLeftOutside SixStillWriting
  LastCrossing BeforeTheCut FirstTwoReadings BeforeAndAfter SameFirstReadings
  OneSharedHistory OneNumber SameSmallMark OnlyWhenDifferent WhenToWrite
  FirstAtEachPlace NoOppositeShares TimingAtHand OnlyOnTheRight TooSoonToKnow
  BetweenPartners WithoutTheFirst BeforeTheyMeet FirstSeparation MakingRoom
  AlreadyThere TheTwoMeet ComingAfter TwoAtATime
  GiveWay StillATurn WhichChanges ActualSigns AllOrders
  WhereSignsComeFrom UseWhatRemains TheirOwnReadings EachParticipant
  AddressedByReading SameInstruction TheActualHandoff WhenSignsCoincide
  FixedChanges OnlyThree MovingTheDifference OneMorePartner KeepTheChoice
  ChooseLater ThreeReplies UnequalTime UseTheReply JustOne LeavingATrace
  TwoDeliveries WhatSurvives LastReports SameAnswers WhichInput
  OneUsefulDetail AtFirstCall FromTheWitness FirstLiveInput
  RequiredAnswer AcrossPositions OneRelay LocalTiming Provisional ActOnArrival
  ForcedProbe BeforeKnowing RoomToChoose
  WhatWasPresent CommonOpportunity OneAttemptLater RestoringTheOthers
  CommonPrecursor TheHiddenPair TwoPossibleStocks EachCanMakeTheOther NoFreeRecord
  DifferentRemains WhichRecord SeenByAnother AfterTheChoice WhatOutlivesTheChoice
  RelativeToWhat
  HowMuchCanBeShared TheMissingStep AtItsFirstAppearance DirectionPairs
  AChoiceAmongUses ThreeCommitments WhichPromise BeforeHandingOver MoreTimeEarlier OnlyAtTwo
  WhoCanPromise WhoseInformation WhenAPromiseIsPossible
  TwoWholeFamilies
  WhatIsImplicit WhatTheSmallerDeliveryCanDo WhenBothPartnersArePresent
  EightRequests WhichWayIsForced
  TenPossibleMarks CountingWhatCanFail AnySeven
  AtTheFirstConflict
  LeavingOneOpen
  MoreThanOneTrace TheLastPreparation NecessaryFirstContact StoppingOnYourOwn WhoseDeadline
  ActingOnAPromise NothingToSpare TheUnaskedQuestion TheSameMessage LaterNeedsFour
  AnUnplannedLoss BeforeTheFirstDifference AReversibleQuestion
  WhichItemsAreAtRisk WhenSomethingMustCease OnlyTheActualPartners WhoCanYield
  AnInactiveProduct TwoPreparations HowLongCanItHelp TheSameThreeContacts
  AtTheFirstPair NothingHasToDisappear
  UsingTheAnswer
  ChangingWhomWeCount OneDevelopingHistory
  OutOfView
  WhatTheHandoffMustTell WhoseLossIsForced
  PatternsOfExtension AHistoryOfPromises WhichEventWasTheRecord
  ExchangeRoles RecognizedWithoutLabels KeepOrForget WhenTheRecordMatters
  TwoQuestionsOneSource ExistingContacts TwoContactsForEach
  PromisesWithoutARecord RecoveredParticipants WhatEachPlanLeaves DistinguishingParticipants
  AllTheQuestionsAtOnce WhatSwitchingCosts
  WhatWeCanObserve
  DifferentAtTheFirstCall WhatTheQuestionDisturbs AUsableRelation
  OnlyWhatWasRisked WhatSufficesForTwo
  TwoEarlierAnswers WhatTheRecordForces TwoThreeOrFour
  WhatTheNextOneNeeds CarryTheNewAnswer WhereBothBitsComeFrom TheDifferenceAtTheReceiver
  NoRoomForASign WhenTheReportIsStale LeavingAnOpening UndoingTheGap
  WhoActuallyLacksAPartner PassJustTheHit AcrossAllOrders
  WithoutTheSlotLabels
  TheUnansweredAttempt BeforeAnythingIsCleared ReversingThePreparation
  WhatCompleteRemovalCosts RetainAPrefix HowMuchMayRemain AtTheEarliestDeadline
  JustBeforeTheLastBirth WhoseNextQuestion UnknownPreparation WhichPartnerRemains
  WhatMustBeAddressed TheEighthCall KeepWhatTheCallRemoves WhichIntermediatesWork
  OnlyMyEncounters WhoseOfferWorks EightPossibleContacts FourLocalStates
  WhoCanAnswerHere ThreeStatesMissOne FourAreNecessary AfterAnAnswer OneMoreQuestion
  WhenTheRolesCoincide TheNextCaller AfterARealWithdrawal
  AnotherLocalPast SixPossibleOrders CanChangeOnesMind WhenTheQuestionReturns
  WhenTheCallerLeaves IndependentChanges TheOrdersInTheStock FreshFromBothSides
  NoPermanentSpeaker AfterEachChange
  AtTheMomentOfTheCall
  WhichOfferIsSafe ResponseConditions TwoDepartures UnseenExit TakingPart
  EitherSideCanAsk AChangeOfOrder NeitherWasThere
  ChoiceAcrossTrials ResponsesUnderBothOutcomes ComparedAfterActing
  ThreeInsteadOfTwo ASecondPossibleVoice
  NoTimeToPrepare TheThreeContacts UseFirstWorkingContact SharedProbeOrMaker
  AskingAboutThePartner OppositeDirections WhoComesFirst BringBackTheFormerPartner
  BeforeAndAfterTheWithdrawal UseTheRequestedChange
  Readiness QuietAttempts OnlyTheHits TheSameSixSuccesses AnActionAndItsRemainder
  ADeadlineFromTheOutcome BeforeTheRemainingCall FromTheMissToTheCaller
  PayingAttentionToAbsence WhenSomeoneCanReturn WhatSurvivesRestoration WhichResultCounts
  WhenANewRuleRemains
  AnOfferUntilTheyMeet WhereTwoAnswersBecomeInevitable AfterAStandingOffer
  WillItStartAgain TwoMeetingsApart WheneverAPartnerComesBack NeitherEarlyNorLate
  FromFirstMeetingToLast AnInvitationAndAnotherDecision HearingTheSamePairAgain ChangingWhileStillOwed
  WhenMemoriesCanBeIgnored TwoWaysToSettle OneMemberInCommon WaitingThroughTheRest
  TheFirstPersonToHear FromTheInvitationToTheNextDecision AfterTheSameTwoContacts
  WhatTheNewSpeakerCanDo
  WithTwoDifferentSenders WhenOneInvitationEnablesAnother WhetherWaitingChangesTheStock
  WhoCanWaitForTheNewArrival
  AnOfferThatCanNeverMatter WhoInheritsAnInvitation
  AnInvitationAndItsLastChance FromPossibilityToActualEffect WhenOneMoreCannotBeEnough
  IfSomeoneElseIsAlreadyWaiting FromOneOldInvitationToTwo
  TestingWithoutLosingAnything WhoCanFindOutAndPutItBack OnlyTheContactsIJoin
  WhenLearningChangesWhoMayAct TheTwoActualRespondents WhoseEvidenceSurvives
  AnAbsenceOneCannotCheck CanTheEvidenceBeReturned TheShortestTests
  WhenKnowingIsCostly WhyTheTemporaryThingsCanGo FiveAttempts
  WhatProtectionCanHide AChoiceOfWhomToExpose TheOneWhoCanAskTwice
  OnlyOneFixedAbsence TwoPossibleInterruptions TheOneLeftBehind
  IfOnePersonAlwaysInitiates WhenTheSideCanChange
  TheThreeLocalRecords WhatTheThreeCanDo WhoCallsWhom EvenIfTheyKeepTrying
  VisibleAfterTheirOwnCalls AfterAllTheOffers WhatWasRemembered OnlyWhenTheyComeBack
  ARecordSharedByTwo EvenOnBothSides WhyThreeNeedsAPriority GoingFirstInTheOtherDirection
  EvenTheWholeFinalField OneChangeAtATime TestsOnTheWholeWay
  NoCompetitionAtAll AWholeCourse TheWholeWayBack
  CountsByProduct AnyOrderOfReturns SeenAndSecure WorkStillOwed
  KeepingADeadline ThreeTimesOfReturn TheTwoRoutesToV
  EvenIfTheReplyIsLate ASecondOpportunity SelectiveSharing
  OnlyWhatWasNotOffered TheThirdWay
  WhenNothingJoins ProjectTheNewborn HowFarItIs TheUnseenCanWait
  OnlyTheNamesTheySee ChangingTheRadius InOneTick IfTheSecondWaits WhenTheOtherCanAct
  AfterTwoMore
  KeepTheContact SignalAndContact WhilePending WhenTheCallsEnd
  AContactLeft OnlyTheSignal WhichLinksToAsk ThroughTheQuietLink
  BothGoneAtOnce LocalNotes UsingTheRecord WhoHoldsTheRecord
  FewerCalls AtEveryAttempt ReadingWhileWaiting FromAnEmptyRecord RecordsInUse
  OneUnreportedContact WhoRemovedIt TheFourthSource WhoCanStillAct AllFourWays BareRecords
  OneReader ReadingAtEachStep ByTheSameRule OnChanges OneEventOrTwo QuietTwice
  OuterLinks UnseenChanges PriorLayers AtAnyRadius HearingItAtHome
  EarlierNews OneOrNone
  SameTwoViews BeyondTheirOwnActions VisibleReplay
  WhoCouldSee
  FormationAtTheFork FromTheSameFour TwoActualWithdrawals AnImmediateReply
  WhatTheOrderCosts WaitingForTheAlarm AskingOnChange RequestInContext
  NoSpecialTiming WhoIsAsking WhenTheyAsk ConservedMenu WhatMayStillBegin
  SignalRestriction WithOnlyOldMarks InvitationTests WhatTheRosterForgets)
printf '%s.lean\n' "${modules[@]}" | LC_ALL=C sort > "$out/list"
(cd "$here" && printf '%s\n' *.lean | LC_ALL=C sort) | diff -u "$out/list" -
# The earlier inputs from joint-redirection are themselves used by
# the time-of-arrival work. Reuse its actual chain at the first new import.
for name in "${modules[@]}"; do
  if [[ "$name" == SpeakInTime ]]; then
    compile "$review/reading-in-time" ReportClock ReturnAttempts HeardCalls HandOver LastCall \
      AtTheReceiver TwoPulses WhoActs ShareReading AfterDivision AfterManyContacts \
      NoFixedInitiator WhoRemains ContactTrace LastRecipient DepthConflict ReadResponse \
      PrivateStop BothMayObject MissingEvidence Spread BeforeLoss LocalExecution \
      ContactEvidence WhoCouldKnow HowManyContacts
  fi
  # The concern study imports AfterEachChange above. Use its exact two
  # histories and its lower bounds before continuing with this extension.
  if [[ "$name" == OnlyTheHits ]]; then
    compile "$review/formation-of-concern" UnfinishedWork SameSuccessfulPast CostOfWaiting \
      TwoObservedChoices ActionOrOutcome LastChance
  fi
  # Use the structural criterion for whether the two partners can
  # ever meet, which itself uses the earlier material closure in Residue.
  if [[ "$name" == AnOfferThatCanNeverMatter ]]; then
    compile "$review/formed-dependence/possibility" SharedPreparation OneEncounter \
      AfterTheProduct InCompany AfterLoss
  fi
  # Ask what could actually be learnt if the earlier repetitions did
  # not determine the effect of a new duplicate.
  if [[ "$name" == TestingWithoutLosingAnything ]]; then
    compile "$review/formation-of-concern" SkippingActions DuplicateProduction AfterTheSameHistory \
      AskingAboutTheLaw WhenTheProbeMisleads WhatTestingCosts
  fi
  if [[ "$name" == CountsByProduct ]]; then
    # Reuse the same historical controller and name updates as ties/check.sh.
    for src in conditional/ResourceContinuation learning/ControllerRevision learning/ControlledRefinement; do
      dep=${src##*/}
      git show "$archive/$src.lean" | sed \
        -e 's/Conditional\.AccountLaw/Conditional.SustainLaw/g' \
        -e 's/Conditional\.account_law_pullback/Conditional.sustain_law_pullback/g' > "$out/$dep.lean"
      test ! -e "$out/$dep.olean"
      lean -j1 -R "$out" -o "$out/$dep.olean" "$out/$dep.lean" > "$out/$dep.log" 2>&1 ||
        { head -60 "$out/$dep.log"; exit 1; }
      if grep -E 'sorryAx|declaration uses .*sorry' "$out/$dep.log"; then exit 1; fi
    done
    formation="$review/formed-dependence"
    compile "$formation/perception" ContactSignals BeliefFromContact LearnByReturning WhichChange \
      ProtectedInquiry LimitsOfInquiry AnotherPartner WhatRemains WhatOneCanAsk WhoCanReturn OneTurn
    # SameSchedule in this directory is independent of the perception module.
    cp "$formation/perception/SameSchedule.lean" "$out/ContactSchedule.lean"
    grep -qx 'import SameSchedule' "$formation/invitations/FromTheLesson.lean"
    sed 's/^import SameSchedule$/import ContactSchedule/' "$formation/invitations/FromTheLesson.lean" \
      > "$out/FromTheLesson.lean"
    compile "$formation/invitations" FromMeetings EachOffer SeparateRequests WhatWillForm
    compile "$out" ContactSchedule FromTheLesson
    compile "$formation/invitations" WhoWasIntroduced
    compile "$formation/ties" LiveEnds EachEnd WhereItCameFrom OneLinkAway WhichEdge PassItOn \
      AnEarlyOpening PastIncidences TwoOrders KeptApart ActOnTheReport TwoIncomingEdges LostParent \
      DifferentParents EveryChoice AfterAnOpening RemainingEdges WhatJCanKnow AChangeAtThePeer \
      WhenKLeaves OneRecipient ControllerAtTheFork TwoWithdrawals WhileItTravels AnotherHasActed \
      WhoStillKnows WhatTheReturnOpens NoMoreJoins AllRemainingOrders TwoWaysToAnswer CanWait \
      OnlyTheFirstChoice WhoCanComeBack ShareOneChance BothCanReturn TheCallThatWaits WithholdingTheSecond \
      UntilItActs WheneverTheSecondActs
  fi
  compile "$here" "$name"
done
{
  echo 'import ProofAudit'
  printf 'import %s\n' "${modules[@]}"
  echo 'run_cmd Audit.auditModules ['
  printf '  `%s,\n' "${modules[@]}"
  echo ']'
} > "$out/JointAudit.lean"
compile "$out" JointAudit
python3 -B "$here/check_cases.py"
python3 -B "$here/check_attempts.py"
python3 -B "$here/check_raw.py"
python3 -B "$here/check_field.py"
python3 -B "$here/check_divide.py"
python3 -B "$here/check_comparisons.py"
python3 -B "$here/check_pulse.py"
python3 -B "$here/check_amount.py"
python3 -B "$here/check_turns.py"
python3 -B "$here/check_replies.py"
python3 -B "$here/check_objections.py"
python3 -B "$here/check_shared_field.py"
python3 -B "$here/check_before_cut.py"
python3 -B "$here/check_partners.py"
python3 -B "$here/check_handover.py"
python3 -B "$here/check_taking_turns.py"
python3 -B "$here/check_later.py"
python3 -B "$here/check_records.py"
python3 -B "$here/check_review.py"
python3 -B "$here/check_growth.py"
python3 -B "$here/check_prospects.py"
python3 -B "$here/check_promises.py"
python3 -B "$here/check_eight.py"
python3 -B "$here/check_self_stop.py"
python3 -B "$here/check_preserving.py"
python3 -B "$here/check_participants.py"
python3 -B "$here/check_consecutive.py"
python3 -B "$here/check_deadlines.py"
python3 -B "$here/check_removal.py"
python3 -B "$here/check_local_choice.py"
python3 -B "$here/check_replacement.py"
python3 -B "$here/check_unseen.py"
python3 -B "$here/check_direction.py"
python3 -B "$here/check_unfinished.py"
python3 -B "$here/check_standing.py"
python3 -B "$here/check_after_offer.py"
python3 -B "$here/check_last_attempt.py"
python3 -B "$here/check_background.py"
python3 -B "$here/check_discovery.py"
python3 -B "$here/check_later_evidence.py"
python3 -B "$here/check_when_information_is_lost.py"
python3 -B "$here/check_two_partners.py"
python3 -B "$here/check_local_offers.py"
