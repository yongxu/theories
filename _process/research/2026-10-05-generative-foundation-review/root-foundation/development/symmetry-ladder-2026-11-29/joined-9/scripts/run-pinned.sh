#!/bin/bash
# Mathlib-side runs of joined-9 files with the pinned toolchain v4.30.0-rc2, through the shared queue.
# Never calls lake or elan (run-mathlib.sh calls `lake env` and `elan which lean`, which row SY's
# later sessions do not use). usage: run-pinned.sh NAME [NAME ...]  (NAME = file stem in symmetry-ladder/)
J=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-9
L=/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean
[ -d "$L/.lake/packages/mathlib/.lake/build/lib/lean" ] || { echo "run-pinned.sh: the shared Mathlib build is missing; nothing run" >&2; exit 3; }
LP="$J/oleanpath:$L/.lake/build/lib/lean"
for p in "$L"/.lake/packages/*; do [ -d "$p/.lake/build/lib/lean" ] && LP="$LP:$p/.lake/build/lib/lean"; done
LP="$LP:/Users/ren/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/lib/lean"
LEAN=/Users/ren/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean
for n in "$@"; do
  start=$(date +%s)
  /Users/ren/theories/tmp/round-a-1129/leanq.sh env LEAN_PATH="$LP" "$LEAN" -R "$J/symmetry-ladder" \
    -o "$J/oleanpath/$n.olean" "$J/symmetry-ladder/$n.lean" > "$J/symmetry-ladder/$n.log" 2>&1
  echo "$n exit $? seconds $(( $(date +%s) - start ))" | tee -a "$J/symmetry-ladder/runs.log"
done
