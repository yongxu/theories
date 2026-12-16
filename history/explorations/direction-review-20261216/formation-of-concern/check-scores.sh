#!/usr/bin/env bash
# Check the archived declarations and the score comparisons in one private build.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
export LEAN_NUM_THREADS=1
ELAN_TOOLCHAIN=$(cat ../../../../formal/lean-toolchain)
export ELAN_TOOLCHAIN
out=$(mktemp -d "${TMPDIR:-/tmp}/score-rows.XXXXXXXX")
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out"
lean --version
compile_score_module() {
  lean -j1 -DwarningAsError=true -o "$out/$1.olean" "$1.lean"
}
(cd .. && compile_score_module ProofAudit)
compile_score_module OrbitAudit
compile_score_module ArchiveScope
compile_score_module HighestPositions
compile_score_module BeforeAssigningScores
cat > "$out/CheckScoreRows.lean" <<'LEAN'
import ProofAudit
import ArchiveScope
import HighestPositions
import BeforeAssigningScores
run_cmd Audit.auditModules [`OrbitAudit, `ArchiveScope, `HighestPositions, `BeforeAssigningScores]
LEAN
lean -j1 -DwarningAsError=true -R "$out" "$out/CheckScoreRows.lean"
python3 -B check_excerpts.py
python3 -B score_tables.py
python3 -B check_tiers.py
