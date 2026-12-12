#!/usr/bin/env bash
# Check just the three research modules and the single Wen law they use.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
bridge="$root/wen/bridges"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/shock-from-wen.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/WenBridges/Export" "$tmp/reports"
cp "$bridge/export/NativeCorpus.lean" "$tmp/WenBridges/Export/"
cp "$bridge"/{Common,ExactSummaryIffFibers}.lean "$tmp/WenBridges/"
cp "$here"/{TwoSeeds,SharedShock,ShockFromWen}.lean "$tmp/"
cd "$root/formal"
export LEAN_PATH="$tmp:$root/formal/.lake/build/lib/lean"
export WEN_BRIDGES_REPORT_DIR="$tmp/reports"
export LEAN_NUM_THREADS=1

check_shock_module() {
    local unit=$1 expected=$2
    local log="$tmp/$unit.log"
    echo "Checking $unit"
    lean -DwarningAsError=true -R "$tmp" -o "$tmp/$unit.olean" "$tmp/$unit.lean" | tee "$log"
    if grep -Fq 'depends on axioms:' "$log"; then
        echo "Unexpected axiom in $unit" >&2
        exit 1
    fi
    if (( expected > 0 )); then
        test "$(grep -c 'does not depend on any axioms' "$log")" = "$expected"
    fi
}

check_shock_module WenBridges/Export/NativeCorpus 0
check_shock_module WenBridges/Common 0
check_shock_module WenBridges/ExactSummaryIffFibers 5
grep -Fq 'bridge exact_summary_iff_fibers: guard passed' "$tmp/WenBridges/ExactSummaryIffFibers.log"
check_shock_module TwoSeeds 1
check_shock_module SharedShock 7
check_shock_module ShockFromWen 4
