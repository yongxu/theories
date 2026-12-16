#!/usr/bin/env bash
# From a local checkout with archive/v1-final. No fetch or workspace build.
set -euo pipefail
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
lane=$(dirname "$here")
review=$(dirname "$lane")
cd "$review/../../../formal"
work=$(mktemp -d "${TMPDIR:-/tmp}/encounter-check.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
export LEAN_NUM_THREADS=1
deps=${ENCOUNTER_FORMAL_DIR:-$PWD}
export LEAN_PATH="$work:$deps/.lake/build/lib/lean"
for lib in "$deps"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
check_proof() {
  local dir=$1 name=$2
  echo "checking $name"
  lean -j1 -DwarningAsError=true -R "$dir" -o "$work/$name.olean" "$dir/$name.lean" > "$work/$name.log" 2>&1 ||
    { cat "$work/$name.log" >&2; exit 1; }
}
test "$(git rev-parse 'archive/v1-final^{commit}')" = 51a1415c6735e7d335ae750331a5ea5ef3d6c4eb
archive=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
from_archive() {
  local src=$1 name=$2
  mkdir -p "$work/$(dirname "$name")"
  git show "$archive/$src.lean" > "$work/$name.lean"
  lean -j1 -R "$work" -o "$work/$name.olean" "$work/$name.lean" > "$work/$name.log" 2>&1 ||
    { head -60 "$work/$name.log"; exit 1; }
  if grep -E 'sorryAx|declaration uses .*sorry' "$work/$name.log"; then exit 1; fi
  echo "$name checked"
}
from_archive GenerativeCore GenerativeCore
from_archive CoupledOccurrence CoupledOccurrence
from_archive deeper/FormationSymmetry FormationSymmetry
for m in Prelude CoreHelpers Kernel/FiniteCounting Grammar GrammarMap Kernel/Modal Kernel/DissipativeOpen Kernel/Enriched Kernel/Diagonal GrammarLaws Frame EdgeClosure SeedReach; do
  from_archive "becoming/Becoming/$m" "Becoming/$m"
done

check_proof "$review" ProofAudit
check_proof "$lane" Contact
check_proof "$lane/composites" Catalysis
for dep in SharedPreparation OneEncounter AfterTheProduct InCompany; do
  check_proof "$lane/possibility" "$dep"
done
for dep in ContactSignals BeliefFromContact LearnByReturning WhichChange ProtectedInquiry LimitsOfInquiry AnotherPartner WhatRemains WhatOneCanAsk WhoCanReturn OneTurn SameSchedule; do
  check_proof "$lane/perception" "$dep"
done
for dep in FromMeetings EachOffer SeparateRequests WhatWillForm FromTheLesson WhoWasIntroduced RecoveryWithoutAList WhenNothingStarts SharedPartner TwoEndings AWithdrawal WhenOrderMatters ThreeLosses AnotherCaller WithAnOutside PrivateRecords NamingOne NamingTwo SameSquare WhoWillTakeOver; do
  check_proof "$lane/invitations" "$dep"
done
for dep in LiveEnds EachEnd WhereItCameFrom OneLinkAway EveryChoice AChangeAtThePeer WhichEdge PassItOn KeptApart ActOnTheReport AnEarlyOpening PastIncidences TwoOrders AfterAnOpening RemainingEdges WhatJCanKnow WhenKLeaves; do
  check_proof "$lane/ties" "$dep"
done
for name in FromTheEvents OnDeparture WhenTheyCanAct GrowTheChoices JustBeforeItGoes WhyThatOne OnlyAtThisContact AfterTheNotice FromOneMoment WhatItUndoes AnAvoidableLoss WhatTheActingPairLacks OneFewerAction CountWhatHappens BeforeAnyRequest WhoKnowsItWhen TwoTruePossibilities WithOthers AfterOneChoice SeveralBeginnings AtTheSameBreak WhatBecomesOfTheOthers TheSameTest WhenChoiceMatters AThirdProduct HowAnotherReturns WhenItTurnsAround WithoutFreshness EveryResponse ThreeActualBeginnings WhichExtraLinks WhenTheTestsDiverge OneMoreBirth StillHereYetSilent IfTheRequestWaits TheSameLiveScene TheTwoOrders BeforeItWasOurs TwoLivesOfX VisibleInBoth WhichRecordRemains AnIdenticalView AfterTLeaves WhoWasThereThisTime FromOneSide AtBothEnds NoAnnouncement JustTheLiveBirths HowLittleWasNeeded WhoParticipated AcrossTwoLives AcrossAnInterval ThroughTheSecondContact TheMissedInterval AtTheThirdContact WhatTheReceiverRemembers WhoseChild TwoPrivateUpdates WhoseOpportunity ReceiverPair UnseenAtTheSender UnseenAtTheReceiver WhenToUseIt WhatBothStillMiss HowFarOneCanSee WhichReturnsCanBeSeen MakingAnotherWay OneLayerOut AuditEncounter; do
  check_proof "$here" "$name"
done
grep 'checked .* named public theorems' "$work/AuditEncounter.log"
