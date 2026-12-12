#!/usr/bin/env bash
# Recheck the historical source with the same compiler as the current results.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../formal"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
export LEAN_PATH="$temp" LEAN_NUM_THREADS=1
src=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
git show "$src/encounter-entry/EncounterEntry.lean" > "$temp/EncounterEntry.lean"
lean -j1 -R "$temp" -o "$temp/EncounterEntry.olean" "$temp/EncounterEntry.lean"
mkdir -p "$temp/Dao/Core"
for m in Meta Arithmetic Unfolding Observation; do
  lean -j1 -o "$temp/Dao/Core/$m.olean" "Dao/Core/$m.lean"
done
lean -j1 -DwarningAsError=true "$here/EntryRecord.lean" > "$temp/check.log" 2>&1 ||
  { cat "$temp/check.log"; exit 1; }
cat "$temp/check.log"
for name in history execute gate reportIff window third control; do
  grep -Fxq "'EntryRecord.$name' does not depend on any axioms" "$temp/check.log"
done
