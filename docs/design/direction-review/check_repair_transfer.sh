#!/usr/bin/env bash
# Rebuild the local proof chain from source. Only external packages need cached oleans.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$src/../../.." && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/repair-transfer.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
mkdir -p "$out/Dao/Core" "$out/WenBridges/Export" "$out/reports"
cp "$repo/wen/bridges/export/NativeCorpus.lean" "$out/WenBridges/Export/"
cp "$repo/wen/bridges"/{Common,ExactSummaryIffFibers}.lean "$out/WenBridges/"
cd "$repo/formal"
export LEAN_PATH="$out" WEN_BRIDGES_REPORT_DIR="$out/reports" LEAN_NUM_THREADS=1
packages=${LAKE_PACKAGES_DIR:-"$PWD/.lake/packages"}
for dep in "$packages"/*; do
  export LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
done

check_repair_module() {
  local mod=$1 origin=$2 log="$out/$1.log"
  echo "Checking $mod"
  lean -j1 -DwarningAsError=true -R "$origin" -o "$out/$mod.olean" "$origin/$mod.lean" | tee "$log"
  if grep -Fq 'sorryAx' "$log"; then exit 1; fi
  case "$mod" in
    FibreRepair|RepairCalibration|RepairPractice|RepairFromRecord)
      test "$(grep -cF 'does not depend on any axioms' "$log")" = \
        "$(grep -c '^#print axioms ' "$origin/$mod.lean")" ;;
    *)
      if grep 'depends on axioms:' "$log" | grep -Ev '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi ;;
  esac
}

# Rebuild Observation before its consumers even if the checkout has old build products.
for mod in Meta Arithmetic Unfolding Observation Persistence Composition Openness Boundaries \
    SituationOperator SurgicalIntervention ScaleUnit AttentionAndCompression CausalCompression \
    Continuation LocalRegeneration RepairEvidence CoproductAndCovering CausalPosetAndFeedback JointKernel; do
  lean -j1 -R . -o "$out/Dao/Core/$mod.olean" "Dao/Core/$mod.lean" > "$out/dependency.log" ||
    { cat "$out/dependency.log" >&2; exit 1; }
done
for mod in FibreRepair RepairCalibration RepairPractice; do
  check_repair_module "$mod" "$src"
done
for mod in Export/NativeCorpus Common ExactSummaryIffFibers; do
  check_repair_module "WenBridges/$mod" "$out"
done
grep -Fq 'bridge exact_summary_iff_fibers: guard passed' "$out/WenBridges/ExactSummaryIffFibers.log"
for mod in RepairFromRecord TripleGrowth BlockScale FieldThreshold FieldEnvelope ComparisonField \
    ComparisonHorizon LineAndPlane RepairGeometry FeedbackBound ReturnSupport SignalDeadline \
    PlacementTable OtherWrite DistributedReturn FocusHandoff JointTrace WorkReserve EncounterTrace \
    EncounterRenewal FixedContact LeastSupply PairedDraw PairedRows; do
  check_repair_module "$mod" "$src"
done
echo "Repair transfer checks passed."
