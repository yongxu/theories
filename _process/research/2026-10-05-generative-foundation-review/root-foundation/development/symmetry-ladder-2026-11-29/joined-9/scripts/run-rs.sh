#!/bin/bash
# Row RS: compile one file of the lane against row SY's joined-9, through the round's queue, pinned toolchain.
# Never calls lake: LEAN_PATH is built from the shared checkout's package builds, and the run stops if
# Mathlib's build is missing (on 30 Nov 2026 a `lake env` call there began cloning mathlib4 from GitHub).
# usage: run.sh NAME   (NAME = file stem in this lane)
D=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/rs-residue-spectrum
J=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-9
L=/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean
[ -d "$L/.lake/packages/mathlib/.lake/build/lib/lean" ] || { echo "run.sh: the shared Mathlib build is missing; nothing run" >&2; exit 3; }
mkdir -p "$D/oleanpath"
LP="$D/oleanpath:$J/oleanpath:$L/.lake/build/lib/lean"
for p in "$L"/.lake/packages/*; do [ -d "$p/.lake/build/lib/lean" ] && LP="$LP:$p/.lake/build/lib/lean"; done
LP="$LP:/Users/ren/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/lib/lean"
LEAN=/Users/ren/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean
n="$1"; start=$(date +%s)
/Users/ren/theories/tmp/round-a-1129/leanq.sh env LEAN_PATH="$LP" "$LEAN" -R "$D" -o "$D/oleanpath/$n.olean" "$D/$n.lean" > "$D/$n.log" 2>&1
code=$?
echo "$n exit $code seconds $(( $(date +%s) - start ))" | tee -a "$D/runs.log"
exit $code
