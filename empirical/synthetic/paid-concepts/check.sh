#!/usr/bin/env bash
# Run from this checkout. Only --repeat regenerates the full paired observations.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
case "$*" in
  ""|--repeat) ;;
  *) echo "usage: bash check.sh [--repeat]" >&2; exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$root"
for file in PROTOCOL.zh.md run.py score.py; do
  rev=ff0bfa0221
  if [ "$file" = PROTOCOL.zh.md ]; then rev=e763dde4b1; fi
  git show "$rev:empirical/synthetic/paid-concepts/$file" | cmp - "$here/$file"
done
python3 -B "$here/score.py" "$here" > "$work/summary.json"
cmp "$work/summary.json" "$here/summary.json"
python3 -B "$here/verify.py" "$root"
python3 -B "$here/settlement.py"

cd "$root/formal"
export LEAN_PATH="$work" LEAN_NUM_THREADS=1
lean -j1 -DwarningAsError=true -R "$here" -o "$work/Price.olean" "$here/Price.lean"
lean -j1 -DwarningAsError=true -R "$here" -o "$work/Settlement.olean" "$here/Settlement.lean"
lean -j1 -DwarningAsError=true -R "$here" -o "$work/CheckPrice.olean" --run "$here/CheckPrice.lean" "$here" --defer > "$work/settlement.tsv"
cmp "$work/settlement.tsv" "$here/settlement.tsv"
names=(PaidConcepts.exact PaidConcepts.cheaper PaidConcepts.boundary PaidConcepts.impossible justified)
for t in limited plainPart paidPart original greatest canPostpone checkFunded checkPlan checkedChoice; do
  names+=("PaidConcepts.Settlement.$t")
done
{
  echo 'import CheckPrice'
  printf '#print axioms %s\n' "${names[@]}"
} > "$work/Claims.lean"
lean -j1 -DwarningAsError=true -R "$work" "$work/Claims.lean" | tee "$work/proofs"
for name in "${names[@]}"; do
  grep -F "'$name' " "$work/proofs" | grep -Eq " (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$"
done
test "$(wc -l < "$work/proofs")" -eq 14
if [ "$*" = --repeat ]; then
  python3 -B "$here/run.py" "$work/fresh"
  for name in runs.tsv charges.tsv; do
    cmp "$work/fresh/$name" "$here/$name"
  done
  echo "Both complete ledgers reproduced byte for byte."
fi
