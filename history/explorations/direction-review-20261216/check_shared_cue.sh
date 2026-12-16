#!/usr/bin/env bash
# Rebuild just the retry and local-change proofs, with existing Dao cache.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:-$here/../../..}/formal"
temp=$(mktemp -d "${TMPDIR:-/tmp}/shared-cue.XXXXXXXX")
trap 'rm -r -- "$temp"' EXIT
export LEAN_PATH="$temp:$PWD/.lake/build/lib/lean" LEAN_NUM_THREADS=1
for m in ReturnSupport PlacementTable OtherWrite SignalDeadline DistributedReturn \
         FocusHandoff JointTrace WorkReserve EncounterTrace EncounterRenewal \
         FixedContact LearnContact WornPaths GateRepair TwoPassages Restart \
         TrialTimes LocalPeriod SharedCue RouteMemory RouteHandoff \
         CueOrder SwitchCost AfterProbe TwoSites ProbeChoice ProbeLimit MovingCue CueSource OneInput; do
  lean -j1 -DwarningAsError=true -R "$here" -o "$temp/$m.olean" "$here/$m.lean" \
    > "$temp/$m.log" 2>&1 || { cat "$temp/$m.log"; exit 1; }
  if grep -Eq 'sorryAx|admit' "$temp/$m.log"; then cat "$temp/$m.log"; exit 1; fi
done
verify() {
  local module=$1 name
  shift
  local log="$temp/$module.log"
  cat "$log"
  for name in "$@"; do
    grep -Fxq "'$module.$name' does not depend on any axioms" "$log" || {
      echo "Missing axiom-free result $module.$name" >&2
      exit 1
    }
  done
  test "$(grep -c 'does not depend on any axioms' "$log")" -eq "$#"
}
verify SharedCue operational demand budget onceOnly once switchCost windowChanges \
       window driven always sameRun sameWithRepair
verify RouteMemory withPhase atWork duplicate enough sameHistory gateIff necessary \
       bitFails tooSoon third unconnected paired corrected
verify RouteHandoff readBoth readOne replace before after decode sufficient \
       exact cuts sameVisible needed three bitFails late noInfo withHelp
verify CueOrder ordered forever impossible
verify SwitchCost mature delayed rerouted effect range cost earliest
verify AfterProbe opportunity finite prior phase next twice visible \
       blind eight obstruction
verify TwoSites single readings both
verify ProbeChoice required criterion works lateIff total sound unique nine
verify ProbeLimit late simple common admissible starvation fails eight lower
verify CueSource autonomous finite unbounded repeats valid learned address determined \
       sameTest willAct correct single past cannotCertify
verify OneInput quiet indistinguishable shape eligible passiveBound firstBit secondBit \
       fails exact oneBit informed noCommon noSelector inhabited cut
verify MovingCue update orbit output preview direct now enough shortfall
lean -j1 -DwarningAsError=true -R "$here" --run "$here/ProbeDesk.lean" > "$temp/ProbeDesk.log" 2>&1 ||
  { cat "$temp/ProbeDesk.log"; exit 1; }
verify ProbeDesk eighth exactLamp selection restart small exceeds
grep -E '^[0-9]+ [AB] ' "$temp/ProbeDesk.log" > "$temp/rows"
test "$(wc -l < "$temp/rows")" -eq 6
awk '/^<script id="samples" type="text\/plain">$/ {copy=1; next}
     /^<\/script>$/ {copy=0}
     copy {print}' "$here/when-to-test.zh.html" > "$temp/page"
diff -u "$temp/rows" "$temp/page"
printf 'Verified 123 named results without axioms and all 6 operating records.\n'
