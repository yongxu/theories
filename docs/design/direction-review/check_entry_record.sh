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
for m in EntryRecord PendingEntry BeforeDelivery; do
  lean -j1 -DwarningAsError=true -R "$here" -o "$temp/$m.olean" "$here/$m.lean" > "$temp/$m.log" 2>&1 ||
    { cat "$temp/$m.log"; exit 1; }
  cat "$temp/$m.log"
done
{
  for name in history execute gate reportIff window third control; do
    echo "'EntryRecord.$name' does not depend on any axioms"
  done
  for name in necessary togetherIff noDebt unchanged missingBit order actionOnly; do
    if [ "$name" = order ]; then
      echo "'PendingEntry.$name' does not depend on any axioms"
    else
      echo "'PendingEntry.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
    fi
  done
  echo "'BeforeDelivery.erasure' does not depend on any axioms"
  for name in possibleIff originalIff refusal exposed receiptIff oneName namedWindow reversal nextPerson; do
    echo "'BeforeDelivery.$name' depends on axioms: [propext, Classical.choice, Quot.sound]"
  done
} > "$temp/expected"
cat "$temp/EntryRecord.log" "$temp/PendingEntry.log" "$temp/BeforeDelivery.log" > "$temp/actual"
diff -u "$temp/expected" "$temp/actual"
