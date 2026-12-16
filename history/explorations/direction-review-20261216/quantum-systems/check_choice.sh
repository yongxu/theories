#!/usr/bin/env bash
# Replay the two-source handoff, including the existing Wen bridge.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/echo-choice.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/WenBridges/Export" "$tmp/reports"
cp "$root/wen/bridges/export/NativeCorpus.lean" "$tmp/WenBridges/Export/"
cp "$root/wen/bridges"/{Common,ExactSummaryIffFibers}.lean "$tmp/WenBridges/"
cp "$here"/../{EncounterTrace,EncounterRenewal,EncounterChoice}.lean "$tmp/"
cp "$here"/{Echo,EchoChoice}.lean "$tmp/"

cd "$root/formal/core-isolated"
export LEAN_NUM_THREADS=1
lake build Dao.Core.LocalRegeneration Dao.Core.ScaleUnit Dao.Core.Composition \
  Dao.Core.JointKernel Dao.Core.Continuation
export LEAN_PATH="$tmp:$PWD/.lake/build/lib/lean" WEN_BRIDGES_REPORT_DIR="$tmp/reports"
for mod in WenBridges/Export/NativeCorpus WenBridges/Common WenBridges/ExactSummaryIffFibers \
    EncounterTrace EncounterRenewal EncounterChoice Echo EchoChoice; do
  lean -j1 -DwarningAsError=true -R "$tmp" -o "$tmp/$mod.olean" "$tmp/$mod.lean"
done | tee "$tmp/proofs.log"
grep -Fq 'bridge exact_summary_iff_fibers: guard passed' "$tmp/proofs.log"
test "$(grep -Ec "^'Echo(Choice)?[.].*' does not depend on any axioms" "$tmp/proofs.log")" = 12
