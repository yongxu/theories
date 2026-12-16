#!/usr/bin/env bash
# One research lane only. No changes to Lean or empirical aggregates.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/flourishing.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
cd "$root/formal"
./lakew build Dao.Core.Observation
paths=$(./lakew env printenv LEAN_PATH)
export LEAN_PATH="$work:$paths"
compile_module() {
  lean -j1 -DwarningAsError=true -R "$here" -o "$work/$1.olean" "$here/$1.lean"
}
for m in Meeting Breadth Deadline Outing Selection Witness; do
  compile_module "$m"
done
compile_module Check | tee "$work/axioms"
test "$(grep -Ec 'depends on axioms:|does not depend on any axioms' "$work/axioms")" \
  -eq "$(grep -c '^#print axioms ' "$here/Check.lean")"
if grep -F 'depends on axioms:' "$work/axioms" |
    grep -Ev '\[(propext|Quot\.sound|Classical\.choice)(, (propext|Quot\.sound|Classical\.choice))*\]$'; then
  echo "Unexpected axiom report" >&2
  exit 1
fi
cd "$here"
"${PYTHON:-python3.14}" -B verify.py
node check_view.mjs
