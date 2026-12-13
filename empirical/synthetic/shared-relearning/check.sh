#!/usr/bin/env bash
# Standalone claim & account checks. Use --repeat to regenerate the observations.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
old="$here/../paid-concepts"
case "$*" in
  ""|--repeat|--separate) ;;
  *) echo "usage: bash check.sh [--repeat|--separate]" >&2; exit 2 ;;
esac
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$root"
for f in PROTOCOL.zh.md pair.py score.py; do
  rev=678c9928ec
  if [ "$f" = PROTOCOL.zh.md ]; then rev=64e212df48; fi
  git show "$rev:empirical/synthetic/shared-relearning/$f" | cmp - "$here/$f"
done
git show ff0bfa0221:empirical/synthetic/paid-concepts/run.py | cmp - "$old/run.py"
python3 -B "$here/score.py" "$here" > "$work/summary.json"
cmp "$work/summary.json" "$here/summary.json"
python3 -B "$here/diagnose.py" "$work" "$@"

cd "$root/formal"
export LEAN_PATH="$work" LEAN_NUM_THREADS=1
for m in Price Settlement; do
  lean -j1 -DwarningAsError=true -R "$old" -o "$work/$m.olean" "$old/$m.lean"
done
for m in Funding Terms; do
  lean -j1 -DwarningAsError=true -R "$here" -o "$work/$m.olean" "$here/$m.lean"
done
lean -j1 -DwarningAsError=true -R "$work" "$work/Endpoint.lean" | tee "$work/audit"
claims=(lower ceiling oriented unseen conserved flag firstLower veto firstIff separation repaidAtSecond repayment endMonotone)
terms=(Terms.noDivision Terms.parallel Terms.permit Terms.outcome Terms.fromBalance)
claims+=("${terms[@]}")
{
  echo 'import Terms'
  printf '#print axioms SharedLearning.%s\n' "${claims[@]}"
} > "$work/Claims.lean"
lean -j1 -DwarningAsError=true -R "$work" "$work/Claims.lean" | tee -a "$work/audit"
receipts=(missed rangeSettled otherThirty receipts302 receipts324 reverseFails noPrincipal taxed allTerms equalParts priceOfQuestion)
for name in "${receipts[@]}" "${claims[@]/#/SharedLearning.}"; do
  grep -F "'$name' " "$work/audit" | grep -Eq " (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$"
done
test "$(wc -l < "$work/audit")" -eq $(( ${#receipts[@]} + ${#claims[@]} ))
if [ "$*" = --repeat ]; then
  python3 -B "$here/pair.py" "$work/replay"
  for name in pairs.tsv charges.tsv; do
    cmp "$work/replay/$name" "$here/$name"
  done
  echo "Both observation files match."
fi
