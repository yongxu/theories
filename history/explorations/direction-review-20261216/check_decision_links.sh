#!/usr/bin/env bash
# Use existing compiled Dao and Mathlib dependencies. With --cost, check
# the payoff reports and Wen. --correction also checks the archived rule.
# --meeting checks the one-way communication problem on Arm 0 of MAB1.
set -euo pipefail
if (( $# > 1 )) || [[ $# == 1 && $1 != --cost && $1 != --correction && $1 != --meeting ]]; then
  echo "Usage: bash check_decision_links.sh [--cost|--correction|--meeting]" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/decision-links.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/WenBridges/Export" "$tmp/reports"
cp "$root/wen/bridges/export/NativeCorpus.lean" "$tmp/WenBridges/Export/"
cp "$root/wen/bridges"/{Common,ExactSummaryIffFibers}.lean "$tmp/WenBridges/"
cd "$root/formal"
# A coordinator with matching compiled modules can supply the search
# path directly. This keeps replay independent of package resolution.
paths=${DAO_DECISION_PATH:-}
if [[ -z $paths ]]; then
  paths=$(lake env printenv LEAN_PATH)
fi
export LEAN_PATH="$tmp:$paths" WEN_BRIDGES_REPORT_DIR="$tmp/reports"
check_module() {
  local m=$1 origin=$2 log="$tmp/$1.log" count=$3
  echo "Checking $m"
  lean -j1 -DwarningAsError=true -R "$origin" -o "$tmp/$m.olean" "$origin/$m.lean" | tee "$log"
  if grep -Eq 'sorryAx|admit' "$log"; then exit 1; fi
  if (( count )); then
    test "$(grep -cE '(does not depend on any axioms|depends on axioms:)' "$log")" = "$count"
  fi
}
check_module WenBridges/Export/NativeCorpus "$tmp" 0
check_module WenBridges/Common "$tmp" 0
check_module WenBridges/ExactSummaryIffFibers "$tmp" 5
grep -Fq 'bridge exact_summary_iff_fibers: guard passed' "$tmp/WenBridges/ExactSummaryIffFibers.log"
# Cost and correction both use the actual exported Wen statement.
# Only --correction needs the local archive.
check_replies() {
  local m=$1
  shift
  local want="$tmp/$m.expected" got="$tmp/$m.actual" reply
  for reply in "$@"; do
    case $reply in
      0:*) printf "'%s' does not depend on any axioms\n" "${reply#0:}" ;;
      2:*) printf "'%s.%s' depends on axioms: [propext, Quot.sound]\n" "$m" "${reply#2:}" ;;
      *) printf "'%s.%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" "$m" "$reply" ;;
    esac
  done > "$want"
  grep -E 'does not depend on any axioms|depends on axioms:' "$tmp/$m.log" > "$got"
  diff -u "$want" "$got"
}
if [[ ${1:-} == --meeting ]]; then
  python3 -B -O "$here/check_meeting.py"
  check_module WhoCanTell "$here" 17
  check_replies WhoCanTell readings own better interior sameRate replayIff \
    reconstruct allQuestions 2:knownCount bestIff enough opposed needed enoughReplay \
    neededReplay hides 0:WhoCanTell.armZero
  check_module AFirstMeeting "$here" 4
  check_replies AFirstMeeting 2:blocks support fromStart contracts
  exit 0
fi
if [[ ${1:-} == --cost || ${1:-} == --correction ]]; then
  check_module CostFromWen "$here" 6
  check_replies CostFromWen exactIff allLaterIff shortAnswer upperTie lossAtOne twoMenus
  check_module PersonalRead "$here" 12
  check_replies PersonalRead differences unavailable oneOrder split bounds noSignal \
    oldLoss exactOwn bestOwn ownLoss oneBit zeroIff
  if [[ $1 == --cost ]]; then exit 0; fi
  base=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean/becoming/Becoming
  # Import only the eight declarations used here. Check the complete source
  # blobs before extracting the unmodified declarations and their proofs.
  git -C "$root" show "$base/Keeping.lean" > "$tmp/Keeping.lean"
  git -C "$root" show "$base/OpenedCorrection.lean" > "$tmp/OpenedCorrection.lean"
  test "$(git hash-object "$tmp/Keeping.lean")" = 75f574c54ccc4fbcc693bc0fc57463f1b666b9b8
  test "$(git hash-object "$tmp/OpenedCorrection.lean")" = 55380e4646656d8a942a2eb06f2fd5c4e2ea4122
  {
    sed -n '69p;73p;75p;183,186p;604p;608,633p' "$tmp/Keeping.lean"
    echo 'end GuardHorizon'
    sed -n '64p;70,84p;94,104p' "$tmp/OpenedCorrection.lean"
    echo 'end OpenedCorrection'
    echo 'end Becoming'
    for name in Becoming.GuardHorizon.uniform_policy_iff_fiber_feasible \
        Becoming.OpenedCorrection.correctable_iff Becoming.OpenedCorrection.finer_keeps; do
      echo "#print axioms $name"
    done
  } > "$tmp/OldCorrection.lean"
  check_module OldCorrection "$tmp" 3
  check_replies OldCorrection 0:Becoming.GuardHorizon.uniform_policy_iff_fiber_feasible \
    0:Becoming.OpenedCorrection.correctable_iff 0:Becoming.OpenedCorrection.finer_keeps
  check_module PayoffCorrection "$here" 6
  check_replies PayoffCorrection 0:PayoffCorrection.refineWith separateIff price \
    toleranceIff separatePass bothOrders
  exit 0
fi
for m in EncounterTrace EncounterRenewal EncounterChoice SupplyAim; do
  check_module "$m" "$here" "$(grep -c '^#print axioms ' "$here/$m.lean")"
  if grep -Fq 'depends on axioms:' "$tmp/$m.log"; then exit 1; fi
done
for m in ReturnSupport PlacementTable OtherWrite SignalDeadline DistributedReturn \
    FocusHandoff JointTrace DrawGame DrawAgreement DrawMix InformationGap \
    DecisionSufficiency Settlement PhaseQuestion PhysicalRecords; do
  check_module "$m" "$here" "$(grep -c '^#print axioms ' "$here/$m.lean")"
done
