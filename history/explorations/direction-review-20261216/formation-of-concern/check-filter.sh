#!/usr/bin/env bash
# Reconstruct two unchosen paths and check the exact scope of the rival.
set -eu
cd "$(dirname "$0")"
out=$(mktemp -d "${TMPDIR:-/tmp}/concern-filter.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out" LEAN_NUM_THREADS=1
ELAN_TOOLCHAIN=$(cat ../../../../formal/lean-toolchain)
export ELAN_TOOLCHAIN
lean --version
compile_filter_module() {
  lean -j1 -DwarningAsError=true -o "$out/$1.olean" "$1.lean"
}
(cd .. && compile_filter_module ProofAudit)
for m in Choice AvoidableLoss TwoMoments SameHarm WhenABetterWayCounts \
         OneEpisode UnchosenExit WhatPricesCannotShow KeepingTheWinner \
         TheSameReply SameDecision NoCommitment UnequalRates
do
  compile_filter_module "$m"
done
cat > "$out/AuditFilter.lean" <<'LEAN'
import ProofAudit
import SameDecision
import NoCommitment
import UnequalRates
run_cmd Audit.auditModules [
  `AvoidableLoss, `TwoMoments, `SameHarm, `WhenABetterWayCounts,
  `OneEpisode, `UnchosenExit, `WhatPricesCannotShow, `KeepingTheWinner,
  `TheSameReply, `SameDecision, `NoCommitment, `UnequalRates]
LEAN
lean -j1 -DwarningAsError=true -R "$out" "$out/AuditFilter.lean"
lean -j1 -DwarningAsError=true --run ReplayExit.lean > "$out/replayed.csv"
python3 -B check_exit.py --lean "$out/replayed.csv"
python3 -B check_filter.py
