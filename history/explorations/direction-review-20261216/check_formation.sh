#!/usr/bin/env bash
# Rebuild just the interdependent modules of research files, using existing compiled
# Dao and Mathlib dependencies. Leave the checkout and its Lean cache alone.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/return-roles.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/WenBridges/Export" "$tmp/reports"
cp "$root/wen/bridges/export/NativeCorpus.lean" "$tmp/WenBridges/Export/"
cp "$root/wen/bridges"/{Common,ExactSummaryIffFibers}.lean "$tmp/WenBridges/"
cd "$root/formal"
paths=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$paths" WEN_BRIDGES_REPORT_DIR="$tmp/reports"
check_module() {
  local m=$1 origin=$2 log="$tmp/$1.log" count=$3
  echo "Checking $m"
  lean -j1 -DwarningAsError=true -R "$origin" -o "$tmp/$m.olean" "$origin/$m.lean" | tee "$log"
  if grep -F 'depends on axioms:' "$log" | grep -Ev '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
  if grep -Eq 'sorryAx|admit' "$log"; then exit 1; fi
  if (( count )); then
    test "$(grep -cE '(does not depend on any axioms|depends on axioms:)' "$log")" = "$count"
  fi
}
check_module WenBridges/Export/NativeCorpus "$tmp" 0
check_module WenBridges/Common "$tmp" 0
check_module WenBridges/ExactSummaryIffFibers "$tmp" 5
grep -Fq 'bridge exact_summary_iff_fibers: guard passed' "$tmp/WenBridges/ExactSummaryIffFibers.log"
# Take the import closure in order. Echo lives in the quantum subdirectory.
review_module() {
  local m=$1 origin=${2:-$here}
  check_module "$m" "$origin" "$(grep -c '^#print axioms ' "$origin/$m.lean")"
  case "$m" in
    FocusHandoff|JointTrace|WorkReserve|FixedContact|ContactReturn|RoleCycle|UnseenRefusal|\
    WornPaths|TwoPassages|RouteLog|GateRepair|Restart|TrialTimes|SpentSignal|SecondReading|FewSites)
      if grep -Fq 'depends on axioms:' "$tmp/$m.log"; then exit 1; fi ;;
  esac
}
review_module Echo "$here/quantum-systems"
for m in EncounterTrace EncounterRenewal EncounterChoice EncounterStart EncounterSuccession \
    LearnContact ReturnSupport PlacementTable OtherWrite SignalDeadline DistributedReturn \
    FocusHandoff JointTrace TripleGrowth \
    WorkReserve RoleCycle UnseenRefusal RoleOptions RoleGame RoleHorizon RoleReading \
    RoleRisk RoleDetermination OneSidedReport RoleChannel RoleChance RoleOrigins \
    RolePointer RoleSamples RoleLifetime FixedContact LeastSupply ContactReturn \
    MatchedOrigins OriginTest WornPaths TwoPassages RouteLog GateRepair Restart \
    TrialTimes SpentSignal SecondReading AllReaders FewSites TwoDrops PairRelay \
    RelayGeometry ThroughVote FixedStations \
    ReadingDelay ClockBoundary GapProbe GapResponse ProbeReport \
    AdaptiveTrials SingleGap LostRecords OnlineRecords NoisyTrials \
    TwoQuestions TrialInformation AgreementLimit QubitReport JointReadout \
    FixedPair StrategyFrontier MissingCorner DelayedChoice StoredMeasurement \
    LateMeasurement BranchChoices FocusPrice ThreeRecords \
    CarrierFrame CornerBound CornerReadout ComparisonOptimum CornerStrategies \
    StoredFrontier MeterAngle QuestionThreshold SingleCrossing CrossingWindow \
    LampOrder ProbePairs ProbeMenu FastMenu PeakLabels TwoErrors LampRecords \
    KeepUses OneName PublicLottery DelayDecision DelayPrices TransferError \
    TurnRecord Replacement RecordCost LaterDecision; do
  review_module "$m"
done
echo 'Checked the selected origins, roles, measurements and returns.'
