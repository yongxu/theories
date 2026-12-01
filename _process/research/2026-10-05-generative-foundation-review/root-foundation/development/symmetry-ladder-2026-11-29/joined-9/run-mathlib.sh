#!/bin/bash
# Mathlib-side runs of row SY's joined tree (ninth tree, joined-9), one at a time through the round's queue.
# usage: run-mathlib.sh NAME [NAME ...]   (NAME = file stem in symmetry-ladder/)
J=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-9
L=/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean
cd "$L"
LP="$J/oleanpath:$(lake env printenv LEAN_PATH)"
LEAN="$(elan which lean)"
for n in "$@"; do
  start=$(date +%s)
  /Users/ren/theories/tmp/round-a-1129/leanq.sh env LEAN_PATH="$LP" "$LEAN" -R "$J/symmetry-ladder" \
    -o "$J/oleanpath/$n.olean" "$J/symmetry-ladder/$n.lean" > "$J/symmetry-ladder/$n.log" 2>&1
  echo "$n exit $? seconds $(( $(date +%s) - start ))" | tee -a "$J/symmetry-ladder/runs.log"
done
