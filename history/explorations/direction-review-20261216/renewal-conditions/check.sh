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
         Relay Budget Flickers Reserve Alternation PhaseOnLine CommonLine FirstClaim Product \
         SameWeather FirstReturn PairedTrace Placement \
         FourSites MoveBack RepairSignal RepairRun RepairLive RepairBill \
         FaultTrace FaultFutures FaultWindow FaultReaders FaultCases FaultLoss FaultRush Pause \
         FaultBranches AfterLast OneLeft FaultSharp \
         PastVisit VisitRun VisitSpread VisitLive VisitField VisitCost Travel Visitor Access VisitRows \
         DateBlind BlindBound BlindReader Timer TwoStates \
         TouchRun Shield TouchLimit OneTouch TouchPrice TouchErase AtTheEdge Reread Takers KeepByUse Third \
         MovingEdge NextNeed WalkingRun LastPayment FiveBooks AfterDemand WhichWay; do
  compile "$m" "$here"
  tee -a "$out/results" < "$out/$m.log"
done
python3 -B - "$out/results" <<'PYTHON'
import pathlib, re, sys

# A long theorem name can make Lean wrap the list after a comma.
lines = pathlib.Path(sys.argv[1]).read_text().replace(",\n ", ", ").splitlines()
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
for line in lines:
    m = re.fullmatch(r"'(ReturnFuel[.][a-zA-Z.0-9_]+)' (?:does not depend on any axioms|depends on axioms: \[(.+)\])", line)
    if not m or m[1] in seen or (m[2] and set(m[2].split(", ")) - allowed):
        raise SystemExit("Unexpected axiom report: " + line)
    seen.add(m[1])
if len(seen) != 359:
    raise SystemExit(f"Expected 359 distinct reports, got {len(seen)}")
PYTHON
# Reproduce the two sets of actions for each single shared short tick.
echo 'import PairedTrace' > "$out/RunPair.lean"
lean -j1 --run "$out/RunPair.lean" > "$out/paired.txt"
python3 -B - "$out/paired.txt" <<'PYTHON'
import hashlib, pathlib, sys

data = pathlib.Path(sys.argv[1]).read_bytes()
if hashlib.sha256(data).hexdigest() != "25810b85067adb9a8fca6b0c0faa2b1c2b1f32738a28f4128c1b65aee16d73cd":
    raise SystemExit("The paired trace changed. Recheck the events and bills.")
for row in data.decode().splitlines():
    tick, mode, a, b, cost = row.split()
    if len(a) != 13 or len(b) != 13 or (a+b).count("+") != int(cost):
        raise SystemExit("Inconsistent payment count at " + row)
    print(row)
PYTHON
echo 'import VisitRows' > "$out/ShowVisits.lean"
lean -j1 --run "$out/ShowVisits.lean" > "$out/visits.txt"
python3 -B "$here/check_visits.py" "$out/visits.txt"
