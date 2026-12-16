#!/usr/bin/env bash
# Isolated check of the refusal results, without a workspace build.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
out=$(mktemp -d "${TMPDIR:-/tmp}/refusal-prices.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out" LEAN_NUM_THREADS=1
ELAN_TOOLCHAIN=$(cat ../../../../formal/lean-toolchain)
export ELAN_TOOLCHAIN
lean --version
compile_refusal_module() {
  lean -j1 -DwarningAsError=true -o "$out/$1.olean" "$1.lean"
}
(cd .. && compile_refusal_module ProofAudit)
for m in Choice OrbitAudit BeforeAssigningScores TightRows SharedStock \
         AfterOneUse Withdrawal LeavingIt Charges RefusalTest WhatARefusalTells \
         AThirdChoice CommonCharge AgainstWaiting FinerValues
do
  compile_refusal_module "$m"
done
cat > "$out/CheckRefusals.lean" <<'LEAN'
import ProofAudit
import Withdrawal
import FinerValues
run_cmd Audit.auditModules [`AfterOneUse, `Withdrawal, `LeavingIt, `Charges, `RefusalTest,
  `WhatARefusalTells, `AThirdChoice, `CommonCharge, `AgainstWaiting, `FinerValues]
LEAN
lean -j1 -DwarningAsError=true -R "$out" "$out/CheckRefusals.lean"
lean -j1 -DwarningAsError=true --run ReplayRefusals.lean > "$out/rows.csv"
python3 -B check_refusals.py --lean "$out/rows.csv"
