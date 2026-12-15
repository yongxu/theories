#!/usr/bin/env bash
# From a local checkout with archive/v1-final. No fetch or workspace build.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
lane=$(dirname "$here")
review=$(dirname "$lane")
cd "$review/../../../formal"
work=$(mktemp -d "${TMPDIR:-/tmp}/ties-check.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
export LEAN_NUM_THREADS=1
deps=${TIES_FORMAL_DIR:-$PWD}
test -f "$deps/.lake/build/lib/lean/Dao/Core/Observation.olean" || {
  echo 'Run ./lakew build Dao.Core.Observation in the formal checkout first.' >&2
  exit 1
}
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
  if [ "$name" = ControlledRefinement ]; then
    # Only these two historical references use the superseded names.
    sed -e 's/Conditional\.AccountLaw/Conditional.SustainLaw/g' \
        -e 's/Conditional\.account_law_pullback/Conditional.sustain_law_pullback/g' \
        "$work/$name.lean" > "$work/$name.updated"
    mv "$work/$name.updated" "$work/$name.lean"
  fi
  lean -j1 -R "$work" -o "$work/$name.olean" "$work/$name.lean" > "$work/$name.log" 2>&1 ||
    { head -60 "$work/$name.log"; exit 1; }
  if grep -E 'sorryAx|declaration uses .*sorry' "$work/$name.log"; then exit 1; fi
  echo "$name checked"
}
from_archive GenerativeCore GenerativeCore
from_archive conditional/ResourceContinuation ResourceContinuation
from_archive learning/ControllerRevision ControllerRevision
from_archive learning/ControlledRefinement ControlledRefinement

check_proof "$review" ProofAudit
check_proof "$lane" Contact
check_proof "$lane/composites" Catalysis
for dep in SharedPreparation OneEncounter AfterTheProduct InCompany; do
  check_proof "$lane/possibility" "$dep"
done
for dep in ContactSignals BeliefFromContact LearnByReturning WhichChange ProtectedInquiry LimitsOfInquiry AnotherPartner WhatRemains WhatOneCanAsk WhoCanReturn OneTurn SameSchedule; do
  check_proof "$lane/perception" "$dep"
done
for dep in FromMeetings EachOffer SeparateRequests WhatWillForm FromTheLesson WhoWasIntroduced RecoveryWithoutAList WhenNothingStarts SharedPartner TwoEndings AWithdrawal WhenOrderMatters ThreeLosses; do
  check_proof "$lane/invitations" "$dep"
done
for name in LiveEnds EachEnd WhereItCameFrom OneLinkAway EveryChoice AChangeAtThePeer WhichEdge PassItOn LostParent KeptApart ActOnTheReport AnEarlyOpening PastIncidences TwoOrders AfterAnOpening RemainingEdges WhatJCanKnow WhenKLeaves TheWrongLoss FromEarlierEncounters TwoIncomingEdges DifferentParents OneRecipient ControllerAtTheFork TwoWithdrawals WhileItTravels AnotherHasActed WhoStillKnows WholeComponent WhatTheReturnOpens OnceMore NoMoreJoins AllRemainingOrders CanWait OnlyTheFirstChoice TwoWaysToAnswer WhoCanComeBack TheCallThatWaits WithholdingTheSecond ShareOneChance BothCanReturn UntilItActs WheneverTheSecondActs OnlyTheAttachment SamePast AnotherChance WhichSurvives AuditTies; do
  check_proof "$here" "$name"
done
grep 'checked .* named public theorems' "$work/AuditTies.log"
