#!/usr/bin/env bash
# Focused stock results. No project build and no changes to the checkout.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
export LEAN_NUM_THREADS=1
ELAN_TOOLCHAIN=$(cat ../../../../formal/lean-toolchain)
export ELAN_TOOLCHAIN
out=$(mktemp -d "${TMPDIR:-/tmp}/shared-stock.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out"
lean --version
compile_stock_module() {
  lean -j1 -DwarningAsError=true -o "$out/$1.olean" "$1.lean"
}
(cd .. && compile_stock_module ProofAudit)
for m in OrbitAudit BeforeAssigningScores TightRows SharedStock InAnyOrder UsingOnce RankedRuns TakingTurns WhichConvention
do
  compile_stock_module "$m"
done
cat > "$out/CheckStock.lean" <<'LEAN'
import ProofAudit
import WhichConvention
run_cmd Audit.auditModules [`TightRows, `SharedStock, `InAnyOrder, `UsingOnce, `RankedRuns, `TakingTurns,
  `WhichConvention]
LEAN
lean -j1 -DwarningAsError=true -R "$out" "$out/CheckStock.lean"
lean -j1 -DwarningAsError=true --run ReplayStock.lean > "$out/rows.csv"
python3 -B check_stock.py --lean "$out/rows.csv"
