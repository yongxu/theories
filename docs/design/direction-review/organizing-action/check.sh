#!/usr/bin/env bash
# Focused check. Build just the existing Dao dependency and the local proofs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/organizing-action.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
cd "$root/formal"
export LEAN_NUM_THREADS=1
./lakew build Dao.Core.Continuation
export LEAN_PATH="$work:$PWD/.lake/build/lib/lean"
compile_module() {
  lean -j1 -DwarningAsError=true -R "$1" -o "$work/$2.olean" "$1/$2.lean"
}
for m in Collision Pairing Faces; do
  compile_module "$here/../formation-of-concern" "$m"
done
compile_module "$here/../learning-renewal" TwoReadings
for m in Responses Ports Balance Silence Loop Passive Physical Outside Future Reread TwoTraces NextQuestion Range Residue Continuous Separation Alternatives; do
  compile_module "$here" "$m"
done
compile_module "$here" Check | tee "$work/axioms"
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$work/axioms")" \
  -eq "$(grep -c '^#print axioms ' "$here/Check.lean")"
if grep -F 'depends on axioms:' "$work/axioms" |
    grep -Ev '\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$'; then
  echo "Unexpected axiom report" >&2
  exit 1
fi
