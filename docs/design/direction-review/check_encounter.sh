#!/usr/bin/env bash
# Focused checks. The optional joint proof lives next to its assumptions in the note.
set -euo pipefail
case "$*" in
  ""|--with-shock|--with-start|--with-voice) ;;
  *) echo "usage: $0 [--with-shock | --with-start | --with-voice]" >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/encounter.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/WenBridges/Export" "$tmp/reports"
cp "$root/wen/bridges/export/NativeCorpus.lean" "$tmp/WenBridges/Export/"
cp "$root/wen/bridges"/{Common,ExactSummaryIffFibers}.lean "$tmp/WenBridges/"
cp "$here"/{EncounterTrace,EncounterRenewal,EncounterChoice}.lean "$tmp/"
if [[ "$*" == --with-start || "$*" == --with-voice ]]; then
  cp "$here"/{EncounterStart,EncounterCost,EncounterSuccession,EncounterBreak}.lean "$tmp/"
fi
if [[ "$*" == --with-voice ]]; then
  cp "$here"/{VoiceValue,VoiceReturn,VoicePause,VoiceOverlap,VoiceOrder,VoiceSplit,HandoffChoice}.lean "$tmp/"
fi
if [[ "$*" == --with-shock ]]; then
  cp "$here"/{TwoSeeds,SharedShock,ShockFromWen}.lean "$tmp/"
  awk '/^```lean$/ {take=1; next} /^```$/ {take=0} take' \
    "$here/ENCOUNTER-2026-12-12.zh.md" > "$tmp/EncounterJoin.lean"
fi
cd "$root/formal"
export LEAN_PATH="$tmp:$PWD/.lake/build/lib/lean" WEN_BRIDGES_REPORT_DIR="$tmp/reports"
check_module() {
  local unit=$1 expected=$2
  local log="$tmp/$unit.log"
  lean -j1 -DwarningAsError=true -R "$tmp" -o "$tmp/$unit.olean" "$tmp/$unit.lean" | tee "$log"
  if grep -Fq 'depends on axioms:' "$log"; then
    echo "Unexpected axiom in $unit" >&2
    exit 1
  fi
  if (( expected > 0 )); then
    test "$(grep -c 'does not depend on any axioms' "$log")" = "$expected"
  fi
}
check_module WenBridges/Export/NativeCorpus 0
check_module WenBridges/Common 0
check_module WenBridges/ExactSummaryIffFibers 5
grep -Fq 'bridge exact_summary_iff_fibers: guard passed' "$tmp/WenBridges/ExactSummaryIffFibers.log"
check_module EncounterTrace 10
check_module EncounterRenewal 8
check_module EncounterChoice 9
if [[ "$*" == --with-start || "$*" == --with-voice ]]; then
  check_module EncounterStart 3
  check_module EncounterCost 3
  check_module EncounterSuccession 7
  check_module EncounterBreak 6
fi
if [[ "$*" == --with-shock ]]; then
  check_module TwoSeeds 1
  check_module SharedShock 7
  check_module ShockFromWen 4
  check_module EncounterJoin 1
fi
if [[ "$*" == --with-voice ]]; then
  check_module VoiceValue 5
  check_module VoiceReturn 14
  check_module VoicePause 10
  check_module VoiceOverlap 10
  check_module VoiceOrder 12
  check_module VoiceSplit 11
  check_module HandoffChoice 8
  python3 -B "$here/check_voice.py" "$tmp/VoiceReturn.log"
fi
