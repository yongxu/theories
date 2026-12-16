#!/usr/bin/env bash
# Only this investigation. Never edit the core aggregators or the stored trials.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/participation.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
python="${PYTHON:-python3.14}"
cd "$here"
bash dependencies.sh "$work"
"$python" -B -O cases.py --lean > "$work/menus.json"
"$python" -B -O two_cases.py --lean > "$work/chains.json"
cd "$root/formal"
export LEAN_PATH="$work:$(cat "$work/path")"
compile_module() {
  lean -j1 -DwarningAsError=true -R "$here" -o "$work/$1.olean" "$here/$1.lean"
}
for m in Obstruction Succession Inheritance Fork Crossing Withdrawal Unasked Pooling Visitor Payment Switch Gate Attribution TwoReadings Drift Replay; do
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
lean -j1 --run "$here/Replay.lean" "$work/menus.json"
lean -j1 --run "$here/Replay.lean" --two "$work/chains.json"
cd "$here"
"$python" -B -O replay.py
"$python" -B -O test_logic.py
"$python" -B -O test_handover.py
"$python" -B -O test_contest.py
"$python" -B -O report.py
"$python" -B -O view.py
node check_view.mjs
