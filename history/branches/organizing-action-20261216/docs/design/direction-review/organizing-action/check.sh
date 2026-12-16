#!/usr/bin/env bash
# Focused check. Build just the existing Dao dependency and the local proofs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/organizing-action.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
cd "$root/formal"
export LEAN_NUM_THREADS=1
./lakew build Dao.Core.Continuation
export LEAN_PATH="$work:$PWD/.lake/build/lib/lean"
compile_module() {
  lean -j1 -DwarningAsError=true -R "$1" -o "$work/$2.olean" "$1/$2.lean"
}
for m in Collision Pairing Faces; do
  compile_module "$here/../formation-of-concern" "$m"
done
compile_module "$here/../learning-renewal" TwoReadings
for m in Responses Ports Balance Silence Loop Passive Physical Outside Future Reread TwoTraces NextQuestion Range Residue Continuous Separation Alternatives; do
  compile_module "$here" "$m"
done
for m in Transmission Cycle Burden ReturnPath Inherit Meetings Fork NewPulse TraceBit \
    Repetition Relay NewPartners NoClock Cadence CarryWork Intervene Routing Retention \
    FourStates Coupled Charges Orders Commitment PriorCount Limited Reopen During \
    Inscribe Joint Backlog Prompt Disturbance \
    StartTime FirstEvent Pen Author Provisional Patient Delivery ForkedEnd Contrary \
    Offer TwiceOpen Projection Disagreement OtherReading Perturb Cut \
    OldRepeat Revealing TwoCauses Repair Training Practice Eligibility Witness \
    Shared Auto Sequence PrivateCost Yoked Duration \
    InUse TwoBeats Unspent Starting Amend Choices Decisions Independence Replay TwoReadouts \
    OneLook Priority WhenToLook \
    ReturnWord Margins MessageBound Message UniversalCode Fastest LiveCode Turns TurnCost \
    NoEndCost Climb TwoKinds ReadBy NoEnd AnySender OneSign HearZero Missed EarlySilence \
    PlaceCount Price FirstTurn CheckThenWrite FirstSilence NoSilence AnswerBack FixedPolicy \
    Visitors LastJob Crossed OneClock AllLive LastChance Elapsed \
    TakeOver Reclaim LastLive NoBell StartWork TwoUnits \
    OneGlance UseAgain EmptyOrReturn OneRepair ClearingLimit \
    FirstRepeat BothSides InheritedWork Departure \
    SharedSensor SameVisit GateSignal; do
  compile_module "$here/feedback" "$m"
done
{
  compile_module "$here" Check
  compile_module "$here/feedback" FeedbackCheck
} | tee "$work/axioms"
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$work/axioms")" \
  -eq "$(grep -h '^#print axioms ' "$here/Check.lean" "$here/feedback/FeedbackCheck.lean" | wc -l)"
# Lean can wrap a long declaration name's axiom list after each comma.
# Join just those continuation lines before checking the whole list.
awk '/depends on axioms:/ {
  line = $0
  while (line ~ /,$/) {
    if ((getline) <= 0) exit 2
    line = line $0
  }
  print line
}' "$work/axioms" > "$work/lists"
test "$(wc -l < "$work/lists")" -eq "$(grep -Fc 'depends on axioms:' "$work/axioms")"
if grep -Ev 'depends on axioms: \[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$' "$work/lists"; then
  echo "Unexpected axiom report" >&2
  exit 1
fi
