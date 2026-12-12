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
         TrialTimes LocalPeriod SharedCue RouteMemory RouteHandoff; do
  lean -j1 -DwarningAsError=true -R "$here" -o "$temp/$m.olean" "$here/$m.lean" \
    > "$temp/$m.log" 2>&1 || { cat "$temp/$m.log"; exit 1; }
  if grep -Eq 'sorryAx|admit' "$temp/$m.log"; then cat "$temp/$m.log"; exit 1; fi
done
cat "$temp/SharedCue.log"
for name in operational demand budget onceOnly once window driven always sameRun sameWithRepair; do
  grep -Fxq "'SharedCue.$name' does not depend on any axioms" "$temp/SharedCue.log"
done
cat "$temp/RouteMemory.log"
for name in withPhase atWork duplicate enough sameHistory gateIff necessary bitFails tooSoon third unconnected paired corrected; do
  grep -Fxq "'RouteMemory.$name' does not depend on any axioms" "$temp/RouteMemory.log"
done
cat "$temp/RouteHandoff.log"
for name in readBoth readOne replace before after decode sufficient exact cuts sameVisible \
            needed three bitFails late noInfo withHelp; do
  grep -Fxq "'RouteHandoff.$name' does not depend on any axioms" "$temp/RouteHandoff.log"
done
printf 'Verified 10 shared-cue, 13 routing and 16 handoff results without axioms.\n'
