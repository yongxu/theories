#!/usr/bin/env bash
# A focused check with only Lean's standard distribution and local Git objects.
set -euo pipefail
case "$*" in
  ""|--repeat|--separate|--compare) ;;
  *) echo "usage: bash check.sh [--repeat|--separate|--compare]" >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/paid-question.XXXXXXXX")
trap 'rm -r -- "$work"' EXIT
py=${PYTHON:-python3}
export OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1
cd "$root"
lane=docs/design/direction-review/withdrawal/inquiry
old=empirical/synthetic/paid-concepts
panel=empirical/synthetic/shared-relearning
pin=a350013cbd1d7459a1b15021b55430d6549f550f
original=f903280a884befee120b10d7f55d5b02dc312919
first=270671b53540dde19b0d5d28dc7958da44350c9b
frozen=0074f6b99a1a620951fb6bf5aa3db549b2eca801
program=d3b4f01aced57ea068f3d47b983ed37bb81ce24f
result=b2731fdf26083964be7cb3e737773b414294775e
git merge-base --is-ancestor "$first" "$frozen"
git merge-base --is-ancestor "$frozen" "$program"
git merge-base --is-ancestor "$program" "$result"
git show "$first:$lane/PLAN.zh.md" | cmp - "$here/PLAN.zh.md"
for name in FRESH.zh.md PanelLimit.lean fees.py results.json; do
  git show "$frozen:$lane/$name" | cmp - "$here/$name"
done
for name in fresh.py assess.py; do
  git show "$program:$lane/$name" | cmp - "$here/$name"
done
for name in pairs.tsv charges.tsv score.json; do
  git show "$result:$lane/new/$name" | cmp - "$here/new/$name"
done
"$py" -B "$here/fees.py" "$work"
cmp "$work/results.json" "$here/results.json"
"$py" -B "$here/assess.py" "$here/new" > "$work/score.json"
cmp "$work/score.json" "$here/new/score.json"
echo "Original and new scores reproduced."
"$py" -B "$here/certificate.py" "$work"
"$py" -B "$here/outcomes.py" "$work"

# The old contract proof was generated from its own ledger, before this join.
mkdir -p "$work/$old" "$work/$panel"
for name in run.py Price.lean Settlement.lean; do
  git show "$pin:$old/$name" > "$work/$old/$name"
done
for name in pair.py score.py diagnose.py Funding.lean Terms.lean Endpoint.lean.in Principal.lean.in pairs.tsv charges.tsv; do
  git show "$pin:$panel/$name" > "$work/$panel/$name"
done
for name in pair.py pairs.tsv charges.tsv; do
  git show "$original:$panel/$name" | cmp - "$work/$panel/$name"
done
"$py" -B "$work/$panel/diagnose.py" "$work"

cd "$root/formal"
export LEAN_PATH="$work" LEAN_NUM_THREADS=1
archive=51a1415c6735e7d335ae750331a5ea5ef3d6c4eb
entry=experiments/integrated-correction/general-framework/generative-basis/lean/encounter-entry
git show "$archive:$entry/EncounterEntry.lean" > "$work/EncounterEntry.lean"
count=0
check_module() {
  local module=$1 dir=$2 ns=$3 thm log="$work/$1.log"
  local flags=(-j1 -DwarningAsError=true)
  shift 3
  if [[ $module == EncounterEntry ]]; then flags=(-j1); fi
  lean "${flags[@]}" -R "$dir" -o "$work/$module.olean" "$dir/$module.lean" > "$log" 2>&1 ||
    { cat "$log" >&2; exit 1; }
  if grep -Eq 'sorryAx|declaration uses .*sorry' "$log"; then cat "$log" >&2; exit 1; fi
  if [[ $# == 0 ]]; then return; fi
  for thm in "$@"; do
    grep -F "'$ns$thm' " "$log" | grep -Eq ' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$'
    count=$((count + 1))
  done
  test "$(wc -l < "$log")" -eq "$#"
  echo "$module checked $*"
}
check_module EncounterEntry "$work" ""
check_module InquiryCost "$here/.." ""
for name in Price Settlement; do check_module "$name" "$work/$old" ""; done
for name in Funding Terms; do check_module "$name" "$work/$panel" ""; done
check_module Quote "$here" Quote. exact uniform total
check_module Balance "$here" Balance. small ordered same cross attain
check_module PanelLimit "$here" PanelLimit. upper frontier
check_module OfferPanel "$work" OfferPanel. fixedSplit fixedTotal originalPrice primaryMiss byBalance
check_module Carry "$here" Carry. beforeSecond seenRequired debt
check_module Endpoint "$work" "" missed rangeSettled otherThirty receipts302 receipts324 reverseFails noPrincipal taxed allTerms equalParts priceOfQuestion
check_module Closing "$work" Observed. earlyBlock reverse gap306 gap317 terms308 terms320 retained common anyAgreement lost comparison
check_module Agreement "$here" Agreement. localFacts conflict achieves frontier concrete
check_module Protection "$here" Protection. offer306 balances limits joint twoValues success frontier
echo "$count named results checked."
test "$count" -eq 52

case "$*" in
  --repeat)
    "$py" -B "$here/fresh.py" "$work/repeat"
    for name in pairs.tsv charges.tsv; do cmp "$work/repeat/$name" "$here/new/$name"; done
    echo "Both new observation files reproduced byte for byte." ;;
  --separate)
    "$py" -B "$here/separate.py" "$here/new" ;;
  --compare)
    "$py" -B "$here/compare.py" "$work"
    cmp "$work/comparison.tsv" "$here/comparison.tsv"
    echo "Both panels reproduced under all three schedules." ;;
esac
