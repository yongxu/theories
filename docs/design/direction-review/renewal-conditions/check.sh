#!/usr/bin/env bash
# Focused replay in a clean directory. No lake update or external packages.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$(dirname "$here")
cd "$base/../../../formal"
out=$(mktemp -d "${TMPDIR:-/tmp}/renewal-conditions.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out" LEAN_NUM_THREADS=1
compile() {
  local module=$1 dir=$2
  lean -j1 -DwarningAsError=true -R "$dir" -o "$out/$module.olean" "$dir/$module.lean" \
    > "$out/$module.log" 2>&1 || { cat "$out/$module.log"; return 1; }
  if grep -Eq 'sorryAx|declaration uses .*sorry' "$out/$module.log"; then
    cat "$out/$module.log" >&2
    return 1
  fi
}
test "$(git rev-parse 'archive/v1-final^{commit}')" = 51a1415c6735e7d335ae750331a5ea5ef3d6c4eb
git show archive/v1-final:experiments/shared-renewal-capability/formal/RenewalLedger.lean \
  > "$out/RenewalLedger.lean"
compile RenewalLedger "$out"
for m in ReturnPass ReturnPressure ReturnMeeting ReturnReopen ReturnAudit; do
  compile "$m" "$base"
done
mkdir -p "$out/Dao/Core"
for m in Meta Arithmetic Unfolding Observation LocalRegeneration Persistence Composition \
         Openness Boundaries SituationOperator SurgicalIntervention ScaleUnit \
         AttentionAndCompression CausalCompression Continuation; do
  compile "Dao/Core/$m" .
done
for m in ReturnSupport PlacementTable OtherWrite SignalDeadline DistributedReturn FocusHandoff \
         JointTrace WorkReserve EncounterTrace EncounterRenewal FixedContact TripleGrowth LeastSupply; do
  compile "$m" "$base"
done
for m in ReturnFuel OpenAgain PreviousSide CarrierLedger FieldDrive PrefixCost OneCharge \
         Relay Budget Flickers Reserve Alternation PhaseOnLine; do
  compile "$m" "$here"
  tee -a "$out/results" < "$out/$m.log"
done
test "$(wc -l < "$out/results")" -eq 73
if grep -Ev "^'ReturnFuel[.][a-zA-Z.0-9_]+' (does not depend on any axioms|depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\])$" "$out/results"; then
  exit 1
fi
