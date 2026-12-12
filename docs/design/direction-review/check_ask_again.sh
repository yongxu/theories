#!/usr/bin/env bash
# check_ask_again.sh [--with-action | --with-memory | --with-trial] [existing Dao.Core build directory]
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../../.." && pwd)
cd "$root/formal"
action=false
memory=false
trial=false
case "${1:-}" in
  --with-action) action=true; shift ;;
  --with-memory) action=true; memory=true; shift ;;
  --with-trial) action=true; memory=true; trial=true; shift ;;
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
for m in "${units[@]}"; do
  if [[ -f "$src/$m.lean" ]]; then
    cp "$src/$m.lean" "$tmp/"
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
test "$(grep -c '^#print axioms ' "$tmp/AskAgain.lean")" -eq 16
test "$(grep -c 'does not depend on any axioms' "$tmp/AskAgain.log")" -eq 16
if [[ "$action" == true ]]; then
  test "$(grep -c '^#print axioms ' "$tmp/BillAction.lean")" -eq 14
  test "$(grep -c 'does not depend on any axioms' "$tmp/BillAction.log")" -eq 14
fi
if [[ "$memory" == true ]]; then
  test "$(grep -c '^#print axioms ' "$tmp/RememberLook.lean")" -eq 14
  test "$(grep -c 'does not depend on any axioms' "$tmp/RememberLook.log")" -eq 14
fi
if [[ "$trial" == true ]]; then
  test "$(grep -c '^#print axioms ' "$tmp/ChooseTrial.lean")" -eq 13
  test "$(grep -c 'does not depend on any axioms' "$tmp/ChooseTrial.log")" -eq 13
fi
