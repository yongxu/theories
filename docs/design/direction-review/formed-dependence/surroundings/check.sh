#!/usr/bin/env bash
# Reuse the pinned archive, private build directory and dependency checks.
set -euo pipefail
surroundings=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
source "$surroundings/../encounter/check.sh"

from_archive "becoming/Becoming/Gated" "Becoming/Gated"
for name in WithNothingNewToSee KeepJustTheBirths AllThatCanHappenOutside TwoHistoriesCanBeJoined EvenWithAClock WhenTheDangerIsNew ACloserLinkCanDisappear TheLastLinkWasOurs NoDepthHelps WhyItCanBeRebuilt AReportAtTheNextMeeting WhoCanTellUs AfterThreeOutsideContacts KnowingWhomToAskIsNotEnough AnExtraWitness WhatUCanMakeInTime AfterULeaves WhatWasStillOffered WithTheEarlierMeeting WhenTimingHelps WhatTheClockWasWorth WhatEachBirthOffers HowTheTwoAppear BothFromOneBirth TheOrderOfLiveBirths NoFreshProductIsLost WhenANameDrawsACycle WhereTwoStepsCanLead AOneStepDifference TheSameNameTwice AuditSurroundings; do
  check_proof "$surroundings" "$name"
done
echo "Auditing the surroundings"
grep 'checked .* named public theorems' "$work/AuditSurroundings.log"
