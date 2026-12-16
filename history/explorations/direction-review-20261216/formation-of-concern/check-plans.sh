#!/usr/bin/env bash
# Whole-plan proofs in a fresh directory. Only direct research dependencies.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/plan-tests.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out" LEAN_NUM_THREADS=1
ELAN_TOOLCHAIN=$(cat ../../../../formal/lean-toolchain)
export ELAN_TOOLCHAIN
lean --version
compile_plan_module() {
  lean -j1 -DwarningAsError=true -o "$out/$1.olean" "$1.lean"
}
(cd .. && compile_plan_module ProofAudit)
for m in OrbitAudit BeforeAssigningScores TightRows SharedStock \
         AfterOneUse LeavingIt Charges RefusalTest WhatARefusalTells \
         TakingEarlier OtherFutures AnyContinuation MenuHistory BranchSupply \
         WhatWouldBeLost WhenTied OrdersOfUse AnOpening TwoReceipts \
         OnlyOneChance OneFewerReceipt ThreeDates BothEarlier StillWhileWaiting \
         TimingCases AnIdleSlot AReasonToWait FirstInLine ShapeOfTime \
         NoHiddenPenalty AnotherWay CommittedPair
do
  compile_plan_module "$m"
done
cat > "$out/AuditPlans.lean" <<'LEAN'
import ProofAudit
import AnOpening
import OneFewerReceipt
import TimingCases
import ShapeOfTime
import AnotherWay
import CommittedPair
run_cmd Audit.auditModules [
  `TakingEarlier, `OtherFutures, `AnyContinuation, `MenuHistory, `BranchSupply,
  `WhatWouldBeLost, `WhenTied, `OrdersOfUse, `AnOpening, `TwoReceipts,
  `OnlyOneChance, `OneFewerReceipt, `ThreeDates, `BothEarlier, `StillWhileWaiting,
  `TimingCases, `AnIdleSlot, `AReasonToWait, `FirstInLine, `ShapeOfTime,
  `NoHiddenPenalty, `AnotherWay, `CommittedPair]
LEAN
lean -j1 -DwarningAsError=true -R "$out" "$out/AuditPlans.lean"
lean -j1 -DwarningAsError=true --run ReplayTiming.lean > "$out/timing.csv"
python3 -B check_timing.py --lean "$out/timing.csv"
