#!/usr/bin/env bash
# Rebuild just this argument, including checked-in Wen and the archived controller.
set -euo pipefail
amount=0
case "${1-}" in
  '') supply=0 sensor=0 ;;
  --supply) supply=1 sensor=0 ;;
  --sensor) supply=1 sensor=1 ;;
  --amount) amount=1 supply=0 sensor=0 ;;
  *) echo "usage: bash check.sh [--supply|--sensor|--amount]" >&2; exit 2 ;;
esac
test "$#" -le 1
here=$(cd "$(dirname "$0")" && pwd)
notes=$(dirname "$here")
root=$(cd "$notes/../../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/withdrawal.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
cd "$root/formal"
search=${DAO_DECISION_PATH:-}
if [[ -z $search ]]; then search=$(lake env printenv LEAN_PATH); fi
export LEAN_PATH="$work:$search" LEAN_NUM_THREADS=1 WEN_BRIDGES_REPORT_DIR="$work/reports"
mkdir -p "$work/WenBridges/Export" "$work/reports"

check_component() {
  local name=$1 dir=$2 kind=${3:-strict} flags=(-j1)
  if [[ $kind == strict ]]; then flags+=(-DwarningAsError=true); fi
  echo "Checking $name"
  lean "${flags[@]}" -R "$dir" -o "$work/$name.olean" "$dir/$name.lean" > "$work/$name.log" 2>&1 ||
    { cat "$work/$name.log" >&2; exit 1; }
  if grep -Eq 'sorryAx|declaration uses .*sorry' "$work/$name.log"; then
    cat "$work/$name.log" >&2
    exit 1
  fi
}

# The tag contains the files used in check_entry_record.sh and check_after_loss.sh.
src=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
test "$(git rev-parse 'archive/v1-final^{commit}')" = 51a1415c6735e7d335ae750331a5ea5ef3d6c4eb
read_archived() {
  local path=$1 name=$2
  mkdir -p "$work/$(dirname "$name")"
  git show "$src/$path.lean" > "$work/$name.lean"
  check_component "$name" "$work" archived
}
read_archived encounter-entry/EncounterEntry EncounterEntry
if [[ $amount == 0 ]]; then
  read_archived GenerativeCore GenerativeCore
  for m in Prelude CoreHelpers Kernel/Modal Kernel/FiniteCounting Kernel/Diagonal Kernel/DissipativeOpen Kernel/Enriched; do
    read_archived "becoming/Becoming/$m" "Becoming/$m"
  done
  for m in OpenAnalogyRu DiachronicDrift CoLexicalization; do
    read_archived "living-language-dynamics/LivingLanguageDynamics/$m" "LivingLanguageDynamics/$m"
  done
fi
cp "$root/wen/bridges/export/NativeCorpus.lean" "$work/WenBridges/Export/"
cp "$root/wen/bridges/"{Common,ExactSummaryIffFibers}.lean "$work/WenBridges/"
for m in WenBridges/Export/NativeCorpus WenBridges/Common WenBridges/ExactSummaryIffFibers; do
  check_component "$m" "$work"
done
grep -Fq 'bridge exact_summary_iff_fibers: guard passed' "$work/WenBridges/ExactSummaryIffFibers.log"

if [[ $amount == 0 ]]; then
  for m in TwoSeeds SharedShock ShockFromWen EntryRecord PendingEntry BeforeDelivery AfterLoss ProtectAfterLoss EncounterTrace EncounterRenewal; do
    check_component "$m" "$notes"
  done
fi

# Require each named result, not just a count. Report the exact dependencies.
checked=0
amount_source_dir=
check_results() {
  # A file can continue an existing namespace (File:Namespace).
  local m=${1%:*} ns=${1#*:} thm
  shift
  check_component "$m" "${amount_source_dir:-$here}"
  for thm in "$@"; do
    grep -E "^'$ns\\.$thm' (does not depend on any axioms|depends on axioms: \\[(propext|Classical\\.choice|Quot\\.sound)(, (propext|Classical\\.choice|Quot\\.sound))*\\])$" "$work/$m.log"
    checked=$((checked + 1))
  done
  test "$(wc -l < "$work/$m.log")" -eq "$#"
}
check_results Revocable arbitrary keyIff messageIff jointOnly price one any
if [[ $amount == 1 ]]; then
  amount_source_dir="$notes/learning-renewal" check_results Support positive extract recover
  amount_source_dir="$notes/learning-renewal" check_results Linked needIff lastsIff at26
  check_results SourceMass same exchange select
  check_results NamedRecovery accurate indistinguishable boundary
  check_results SharedYield fifteenth amount first blind signs identical withdrawB lessNeeded enough pay twoBooks
  check_results AmountPrice noHelp zeroBits persistsIff oneBit priceIff arbitrary
  check_results ThresholdMenu side range all represents price
  check_component InquiryCost "$here"
  check_results ShortPaths covered atMost short size bottleneck
  check_results PaidEvidence reveals fragile reserve spare paths achieves frontier onceReads life
  check_component AmountConnections "$here"
  for claim in NamedRecovery.boundary SharedYield.twoBooks SharedYield.fifteenth \
      AmountPrice.oneBit AmountPrice.arbitrary ThresholdMenu.price PaidEvidence.frontier PaidEvidence.life; do
    grep -Fx "$claim: dependencies checked" "$work/AmountConnections.log"
  done
  test "$(wc -l < "$work/AmountConnections.log")" -eq 8
  echo "$checked named results checked"
  exit 0
fi
check_results NamedSources testMax context report price single exhaustion
check_results Overlap reached indistinguishable separated
check_results Handoff entered equalCost extraDelivery execute threshold crossings delivered
check_results Relearned isolateIff ambiguity installed shape effects oldOperations removal
check_results LaterNotice erasure replayed charged threshold linked recordIff lostIdentity fourthActs
check_results ActingNames second reached reads three
check_results Retest observed sufficientIff late unavoidable upper
check_results RetestPrice:Retest turn bitIff advance cost retestIff sameVisit nowIff
check_results LivingRecord written quiet hidden restore again last collapse beforeMatters
check_results ReturnVisit localRead lost criterion
check_results KeptAfterLoss startEq reports supply threshold localAnswer divergence
check_results GuidedVisit readyAfter localQuery immediate drift retrying
check_results RepeatedRead price litA litB persists
check_results RememberAct staysA staysB fragile
check_results ClosedHandoff repaired remembered casesAtTurn
check_results PatchChoice reached emitted service nextInput outcome accuracy budget actual
check_results PatchControls trace allowed faithfulIff witnesses
check_results AnotherReader run control reads cost exclusion noBit crossed
check_component Connections "$here"
cat "$work/Connections.log"

if [[ $supply == 1 ]]; then
  for m in ReturnSupport PlacementTable OtherWrite SignalDeadline DistributedReturn \
           FocusHandoff JointTrace WorkReserve FixedContact; do
    check_component "$m" "$notes"
  done
  check_results SharedLamp drawn visible together quiet written sends beforeWrite splitRead contact
  check_results SharedVisits localRead charged front peel stop memory
  check_results SupplyTrace loss refill wear witness exhausted shared criterion
  check_results SharedHandoff entry threshold previous gone casesAtTurn
  check_results LastPulse same stepSeen intact used unified unchanged reads paid collision necessary
  check_results SuppliedPatch sent early single receipts samePrice reports two contrast
  check_component SupplyConnections "$here"
  cat "$work/SupplyConnections.log"
fi

# Opt-in because this strand also imports the historical quantum modules.
if [[ $sensor == 1 ]]; then
  # Reuse the physical strand's import graph, source checks and axiom audit
  # for just its two physical roots. Never trust current files from the cache.
  python3 -B - "$notes/contact-readout/check.py" "${DAO_ECHO_FORMAL:-$root/formal}" \
      "$work/echo" "${DAO_ECHO_ARCHIVE:-}" <<'PY'
import importlib.util, argparse, sys
from pathlib import Path
module, formal, dest, cached = sys.argv[1:]
spec = importlib.util.spec_from_file_location("readout", module)
readout = importlib.util.module_from_spec(spec)
spec.loader.exec_module(readout)
readout.CHECKS = {name: readout.CHECKS[name] for name in ("Phases", "ContactEcho")}
out = Path(dest)
out.mkdir()
readout.replay(argparse.Namespace(formal=Path(formal), reuse_archive=Path(cached) if cached else None), out)
PY
  # This graph has a superset of the old Becoming modules. The Lean
  # loader resolves a package from the first matching directory.
  for source in "$work"/Becoming/*.lean "$work"/Becoming/Kernel/*.lean "$work"/GenerativeCore.lean; do
    cmp "$source" "$work/echo/${source#"$work/"}"
  done
  export LEAN_PATH="$work/echo:$LEAN_PATH"
  for m in EntryOutcome ContactEntry RepairVisit BitLimit ContactRepair; do
    check_component "$m" "$notes/contact-readout"
  done
  check_component LateRead "$notes/quantum-systems/late-read"
  check_results ReturnSensor used valid reduction realized trueRecord tight spare reversal
  check_results AccuracyFloor observed floorIff upper attained landmarks
  check_results ReaderLimit trade withoutSignal coincide restored split
  check_results SuppliedLimit sameSource sameSwitch budget holds depleted upper attained exampleAtHalf
  check_component SensorConnections "$here"
  cat "$work/SensorConnections.log"
fi
echo "$checked named results checked"
