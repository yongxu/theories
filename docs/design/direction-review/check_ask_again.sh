#!/usr/bin/env bash
# Only the import closure of AskAgain.lean. A linked checkout can supply
# an existing build of Dao.Core as the first argument.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../../.." && pwd)
cd "$root/formal"
build=${1:-"$PWD/.lake/build/lib/lean"}
tmp=$(mktemp -d "${TMPDIR:-/tmp}/ask-again.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/WenBridges/Export" "$tmp/reports"
cp "$root/wen/bridges/export/NativeCorpus.lean" "$tmp/WenBridges/Export/"
cp "$root/wen/bridges"/{Common,ExactSummaryIffFibers}.lean "$tmp/WenBridges/"
# The independent learning branch predates six of the supplied modules.
# Read missing sources from the original experiment without checking it out.
units=(EncounterTrace EncounterRenewal EncounterChoice EncounterStart EncounterSuccession
       VoiceValue VoiceReturn VoicePause VoiceOverlap LearnContact AskAgain)
for m in "${units[@]}"; do
  if [[ -f "$src/$m.lean" ]]; then
    cp "$src/$m.lean" "$tmp/"
  else
    git -C "$root" show "403f7b2b22:docs/design/direction-review/$m.lean" > "$tmp/$m.lean"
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
