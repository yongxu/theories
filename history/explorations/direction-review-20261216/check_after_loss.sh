#!/usr/bin/env bash
# Compile only the two archived mechanisms and their local dependencies.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../formal"
temp=$(mktemp -d)
trap 'rm -r -- "$temp"' EXIT
export LEAN_PATH="$temp" LEAN_NUM_THREADS=1
src=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
archive_module() {
  local path=$1 name=$2
  mkdir -p "$temp/$(dirname "$name")"
  git show "$src/$path.lean" > "$temp/$name.lean"
  lean -j1 -R "$temp" -o "$temp/$name.olean" "$temp/$name.lean"
}
archive_module encounter-entry/EncounterEntry EncounterEntry
archive_module GenerativeCore GenerativeCore
for m in Prelude CoreHelpers Kernel/Modal Kernel/FiniteCounting Kernel/Diagonal \
         Kernel/DissipativeOpen Kernel/Enriched; do
  archive_module "becoming/Becoming/$m" "Becoming/$m"
done
for m in OpenAnalogyRu DiachronicDrift CoLexicalization; do
  archive_module "living-language-dynamics/LivingLanguageDynamics/$m" "LivingLanguageDynamics/$m"
done
mkdir -p "$temp/Dao/Core"
for m in Meta Arithmetic Unfolding Observation; do
  lean -j1 -o "$temp/Dao/Core/$m.olean" "Dao/Core/$m.lean"
done
for m in EntryRecord PendingEntry BeforeDelivery; do
  lean -j1 -DwarningAsError=true -R "$here" -o "$temp/$m.olean" "$here/$m.lean"
done
lean -j1 -DwarningAsError=true -R "$here" -o "$temp/AfterLoss.olean" "$here/AfterLoss.lean" > "$temp/after.log" 2>&1 ||
  { cat "$temp/after.log"; exit 1; }
cat "$temp/after.log"
for name in history question trial distinguishes price deadline passes learned blind policy \
            installed transfer billIff sharp late retained consequence adaptive restoreIff limit; do
  grep -Eq "^'AfterLoss\\.$name' (does not depend on any axioms|depends on axioms: \\[(propext|Classical\\.choice|Quot\\.sound)(, (propext|Classical\\.choice|Quot\\.sound))*\\])$" "$temp/after.log"
done
test "$(wc -l < "$temp/after.log")" -eq 20

lean -j1 -DwarningAsError=true -R "$here" -o "$temp/ProtectAfterLoss.olean" "$here/ProtectAfterLoss.lean" > "$temp/protect.log" 2>&1 ||
  { cat "$temp/protect.log"; exit 1; }
cat "$temp/protect.log"
cat > "$temp/expected" <<'END'
'ProtectAfterLoss.permanent' depends on axioms: [propext, Quot.sound]
'ProtectAfterLoss.silentIff' depends on axioms: [propext, Quot.sound]
'ProtectAfterLoss.locked' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectAfterLoss.shelterWorks' depends on axioms: [propext, Quot.sound]
'ProtectAfterLoss.entryIff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectAfterLoss.learnIff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectAfterLoss.forcedWindow' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtectAfterLoss.oracleControl' depends on axioms: [propext, Quot.sound]
'ProtectAfterLoss.newVoice' does not depend on any axioms
'ProtectAfterLoss.dangerOnly' does not depend on any axioms
'ProtectAfterLoss.earlyBit' depends on axioms: [propext, Quot.sound]
END
diff -u "$temp/expected" "$temp/protect.log"

if [[ ${1:-} == --joint ]]; then
  lean -j1 -DwarningAsError=true -R "$here" -o "$temp/JointTrigger.olean" "$here/JointTrigger.lean" > "$temp/joint.log" 2>&1 ||
    { cat "$temp/joint.log"; exit 1; }
  cat "$temp/joint.log"
  cat > "$temp/joint.expected" <<'END'
'JointTrigger.discovery' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointTrigger.fires' depends on axioms: [propext, Quot.sound]
'JointTrigger.checked' depends on axioms: [propext, Quot.sound]
'JointTrigger.sound' depends on axioms: [propext, Quot.sound]
'JointTrigger.handoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointTrigger.monotone' depends on axioms: [propext, Quot.sound]
'JointTrigger.origin' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointTrigger.orderMatters' depends on axioms: [propext, Quot.sound]
'JointTrigger.noSingle' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointTrigger.consequence' depends on axioms: [propext, Quot.sound]
'JointTrigger.limits' depends on axioms: [propext, Quot.sound]
'JointTrigger.scope' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointTrigger.oneMore' depends on axioms: [propext, Quot.sound]
'JointTrigger.shared' depends on axioms: [propext, Quot.sound]
'JointTrigger.informedIff' depends on axioms: [propext, Quot.sound]
'JointTrigger.withFourth' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointTrigger.sameInstallation' depends on axioms: [propext, Quot.sound]
'JointTrigger.allNext' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointTrigger.exactAction' depends on axioms: [propext, Classical.choice, Quot.sound]
'JointTrigger.stillOpen' depends on axioms: [propext, Quot.sound]
END
  diff -u "$temp/joint.expected" "$temp/joint.log"

  lean -j1 -DwarningAsError=true -R "$here" -o "$temp/Diagnosis.olean" "$here/Diagnosis.lean" > "$temp/diagnosis.log" 2>&1 ||
    { cat "$temp/diagnosis.log"; exit 1; }
  cat "$temp/diagnosis.log"
  cat > "$temp/diagnosis.expected" <<'END'
'Diagnosis.hidden' depends on axioms: [propext, Quot.sound]
'Diagnosis.reached' depends on axioms: [propext, Quot.sound]
'Diagnosis.decision' depends on axioms: [propext, Classical.choice, Quot.sound]
'Diagnosis.scope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Diagnosis.missedChange' depends on axioms: [propext, Classical.choice, Quot.sound]
'Diagnosis.absent' depends on axioms: [propext, Quot.sound]
'Diagnosis.fresh' depends on axioms: [propext, Quot.sound]
'Diagnosis.reviewOne' depends on axioms: [propext, Classical.choice, Quot.sound]
'Diagnosis.fourthStillHidden' depends on axioms: [propext, Classical.choice, Quot.sound]
END
  diff -u "$temp/diagnosis.expected" "$temp/diagnosis.log"

  lean -j1 -DwarningAsError=true -R "$here" "$here/Recheck.lean" > "$temp/recheck.log" 2>&1 ||
    { cat "$temp/recheck.log"; exit 1; }
  cat "$temp/recheck.log"
  cat > "$temp/recheck.expected" <<'END'
'Recheck.paid' depends on axioms: [propext, Quot.sound]
'Recheck.handover' depends on axioms: [propext, Classical.choice, Quot.sound]
'Recheck.byBill' depends on axioms: [propext, Classical.choice, Quot.sound]
'Recheck.byInstrument' depends on axioms: [propext, Classical.choice, Quot.sound]
'Recheck.keepBill' depends on axioms: [propext, Quot.sound]
'Recheck.price' depends on axioms: [propext, Classical.choice, Quot.sound]
'Recheck.tooLate' depends on axioms: [propext, Classical.choice, Quot.sound]
END
  diff -u "$temp/recheck.expected" "$temp/recheck.log"
fi
