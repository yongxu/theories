#!/usr/bin/env bash
# Focused reproduction with the checkout's prebuilt Dao and Mathlib modules.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$src/../../.." && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/repair-transfer.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
mkdir -p "$out/WenBridges/Export" "$out/reports"
cp "$repo/wen/bridges/export/NativeCorpus.lean" "$out/WenBridges/Export/"
cp "$repo/wen/bridges"/{Common,ExactSummaryIffFibers}.lean "$out/WenBridges/"
cd "$repo/formal"
export LEAN_PATH="$out:$PWD/.lake/build/lib/lean" WEN_BRIDGES_REPORT_DIR="$out/reports"
for dep in .lake/packages/*; do
  export LEAN_PATH="$LEAN_PATH:$PWD/$dep/.lake/build/lib/lean"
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
    RepairGeometry)
      if grep 'depends on axioms:' "$log" | grep -Ev '\[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi ;;
  esac
}

for mod in FibreRepair RepairCalibration RepairPractice; do
  check_repair_module "$mod" "$src"
done
for mod in Export/NativeCorpus Common ExactSummaryIffFibers; do
  check_repair_module "WenBridges/$mod" "$out"
done
grep -Fq 'bridge exact_summary_iff_fibers: guard passed' "$out/WenBridges/ExactSummaryIffFibers.log"
for mod in RepairFromRecord TripleGrowth FieldThreshold ComparisonHorizon LineAndPlane RepairGeometry; do
  check_repair_module "$mod" "$src"
done
echo "Repair transfer checks passed."
