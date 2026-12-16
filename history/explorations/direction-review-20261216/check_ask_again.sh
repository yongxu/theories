#!/usr/bin/env bash
# check_ask_again.sh [--with-action | --with-memory | --with-trial | --with-clock] [existing Dao.Core build directory]
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../../.." && pwd)
cd "$root/formal"
action=false
memory=false
trial=false
clock=false
case "${1:-}" in
  --with-action) action=true; shift ;;
  --with-memory) action=true; memory=true; shift ;;
  --with-trial) action=true; memory=true; trial=true; shift ;;
  --with-clock) action=true; memory=true; trial=true; clock=true; shift ;;
esac
build=${1:-"$PWD/.lake/build/lib/lean"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/ask-again.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/WenBridges/Export" "$tmp/reports"
cp "$root/wen/bridges/export/NativeCorpus.lean" "$tmp/WenBridges/Export/"
cp "$root/wen/bridges"/{Common,ExactSummaryIffFibers}.lean "$tmp/WenBridges/"
# The independent learning branch predates some of the supplied modules.
# Read missing sources from the original experiment without checking it out.
units=(EncounterTrace EncounterRenewal EncounterChoice EncounterStart EncounterSuccession
       VoiceValue VoiceReturn VoicePause VoiceOverlap LearnContact AskAgain)
pin=403f7b2b22
if [[ "$action" == true ]]; then
  units+=(VoiceOrder VoiceSplit BillAction)
  pin=f2a51ce019
fi
if [[ "$memory" == true ]]; then
  units+=(RememberLook)
fi
if [[ "$trial" == true ]]; then
  units+=(ChooseTrial)
fi
if [[ "$clock" == true ]]; then
  units+=(SoloClock ClockArchive ChooseClock ClockAction ClockLimit ClockCost
          KeepLook NextOpening OpeningReport ClockEyes ClockDesk ClockReply
          ClockLesson ClockQuestion AfterLesson ClockRival)
fi
for m in "${units[@]}"; do
  if [[ -f "$src/$m.lean" ]]; then
    cp "$src/$m.lean" "$tmp/"
  elif [[ "$clock" == true ]]; then
    echo "Missing source for the current clock experiment: $m.lean" >&2
    exit 1
  else
    git -C "$root" show "$pin:docs/design/direction-review/$m.lean" > "$tmp/$m.lean"
  fi
done
export LEAN_PATH="$tmp:$build" WEN_BRIDGES_REPORT_DIR="$tmp/reports"
for m in WenBridges/Export/NativeCorpus WenBridges/Common WenBridges/ExactSummaryIffFibers "${units[@]}"; do
  lean -j1 -DwarningAsError=true -R "$tmp" -o "$tmp/$m.olean" "$tmp/$m.lean" | tee "$tmp/$m.log"
  if grep -Fq 'depends on axioms:' "$tmp/$m.log"; then exit 1; fi
done
grep -Fq 'bridge exact_summary_iff_fibers: guard passed' "$tmp/WenBridges/ExactSummaryIffFibers.log"

# A duplicate cannot stand in for a missing theorem. Compare the names
# requested in the module and the actual replies against the same list.
verify() {
  local module=$1 name
  shift
  printf '#print axioms %s\n' "$@" > "$tmp/wanted"
  grep '^#print axioms ' "$tmp/$module.lean" > "$tmp/found"
  diff -u "$tmp/wanted" "$tmp/found"
  for name in "$@"; do
    printf "'%s.%s' does not depend on any axioms\n" "$module" "$name"
  done > "$tmp/wanted"
  grep 'does not depend on any axioms' "$tmp/$module.log" > "$tmp/found"
  diff -u "$tmp/wanted" "$tmp/found"
}
verify AskAgain witness insufficient settlement actual completed invitation collision \
    replay before discovery oldRule tie exactAfter heldOut falseLead price
if [[ "$action" == true ]]; then
  verify BillAction admitted noSingle regimes sameBills ambiguous noDecoder lock outcomes \
      reversal byHand alternative direct fallback withoutHistory
fi
if [[ "$memory" == true ]]; then
  verify RememberLook wholeControl receive report erased observations panels stepResult \
      timeline learned pathResult earlyLogging choice transferToC actions
fi
if [[ "$trial" == true ]]; then
  verify ChooseTrial exhausted collection generated selection runs prices refusal evidence \
      nextRead compareTrials effect cheaper copyLabels
fi
if [[ "$clock" == true ]]; then
  verify SoloClock timing played capture paid collision
  verify ClockArchive progress actual reuse fresh
  verify ChooseClock selection controls first swapMemory found
  verify ClockAction delivery lostVisit burden alternatives
  verify ClockLimit trace rightChoice adjacent fixedIff price tie
  verify ClockCost accounting priceOfEntry probeCost
  verify KeepLook oneBit collected learnsWhen correction
  verify NextOpening forecast difference oneMore repeatable blocked withdrawn disputed \
      afterDispute
  verify OpeningReport decode opens source overlap handoffIff sufficient paymentIff reopen
  verify ClockEyes close allEven sameVisits detail retainedPhase privatePay
  verify ClockDesk bills answerShape knows settledIff
  verify ClockReply contact localBit useful answerIff defer delivered
  verify ClockLesson records samePath origin course switch
  verify ClockQuestion training learnedBit trigger decision asksIff acts
  verify AfterLesson oneBit fitsToo newFile choice contrast
  verify ClockRival twoFits split evidence separated retry sameRequest sameOutcome
fi
