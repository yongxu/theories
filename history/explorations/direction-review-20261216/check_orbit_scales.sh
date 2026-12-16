#!/usr/bin/env bash
# Check the two proof chains meeting at OrbitScales and the no-repair case
# of the encounter protocol. Keep generated files off-tree.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
d=$(mktemp -d "${TMPDIR:-/tmp}/orbit-scales.XXXXXXXX")
trap 'rm -r -- "$d"' EXIT
cd "$root/formal"
export LEAN_PATH="$d:$(lake env printenv LEAN_PATH)"
for m in BranchingWindow WordScales ExactStrides ThresholdDescent TripleGrowth \
    FiniteSeed OneBitStrides OrbitScales EncounterTrace EncounterRenewal EncounterWords; do
    echo "Checking $m"
    lean -j1 -DwarningAsError=true -R "$here" -o "$d/$m.olean" "$here/$m.lean" | tee "$d/$m.log"
    expected=$(grep -c '^#print axioms ' "$here/$m.lean")
    actual=$(grep -cE "(does not depend on any axioms|depends on axioms:)" "$d/$m.log")
    test "$expected" -gt 0 && test "$actual" = "$expected" || exit 1
    if grep -Eq 'sorryAx|admit' "$d/$m.log"; then exit 1; fi
done
