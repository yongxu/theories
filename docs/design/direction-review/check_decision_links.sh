#!/usr/bin/env bash
# Use existing compiled Dao and Mathlib dependencies. With --cost, check
# just the population report and Wen. The default keeps the original two families.
set -euo pipefail
if (( $# > 1 )) || [[ $# == 1 && $1 != --cost ]]; then
  echo "Usage: bash check_decision_links.sh [--cost]" >&2
  exit 2
fi
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/decision-links.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/WenBridges/Export" "$tmp/reports"
cp "$root/wen/bridges/export/NativeCorpus.lean" "$tmp/WenBridges/Export/"
cp "$root/wen/bridges"/{Common,ExactSummaryIffFibers}.lean "$tmp/WenBridges/"
cd "$root/formal"
paths=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$paths" WEN_BRIDGES_REPORT_DIR="$tmp/reports"
check_module() {
  local m=$1 origin=$2 log="$tmp/$1.log" count=$3
  echo "Checking $m"
  lean -j1 -DwarningAsError=true -R "$origin" -o "$tmp/$m.olean" "$origin/$m.lean" | tee "$log"
  if grep -Eq 'sorryAx|admit' "$log"; then exit 1; fi
  if (( count )); then
    test "$(grep -cE '(does not depend on any axioms|depends on axioms:)' "$log")" = "$count"
  fi
}
check_module WenBridges/Export/NativeCorpus "$tmp" 0
check_module WenBridges/Common "$tmp" 0
check_module WenBridges/ExactSummaryIffFibers "$tmp" 5
grep -Fq 'bridge exact_summary_iff_fibers: guard passed' "$tmp/WenBridges/ExactSummaryIffFibers.log"
if [[ ${1:-} == --cost ]]; then
  check_module CostFromWen "$here" 6
  for name in exactIff allLaterIff shortAnswer upperTie lossAtOne twoMenus; do
    printf "'CostFromWen.%s' depends on axioms: [propext, Classical.choice, Quot.sound]\n" "$name"
  done > "$tmp/expected"
  grep -E 'does not depend on any axioms|depends on axioms:' "$tmp/CostFromWen.log" > "$tmp/actual"
  diff -u "$tmp/expected" "$tmp/actual"
  exit 0
fi
for m in EncounterTrace EncounterRenewal EncounterChoice SupplyAim; do
  check_module "$m" "$here" "$(grep -c '^#print axioms ' "$here/$m.lean")"
  if grep -Fq 'depends on axioms:' "$tmp/$m.log"; then exit 1; fi
done
for m in ReturnSupport PlacementTable OtherWrite SignalDeadline DistributedReturn \
    FocusHandoff JointTrace DrawGame DrawAgreement DrawMix InformationGap \
    DecisionSufficiency Settlement PhaseQuestion PhysicalRecords; do
  check_module "$m" "$here" "$(grep -c '^#print axioms ' "$here/$m.lean")"
done
