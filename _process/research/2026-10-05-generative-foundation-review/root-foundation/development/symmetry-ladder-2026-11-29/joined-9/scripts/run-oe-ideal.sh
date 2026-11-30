#!/bin/bash
# Row OE: compile one file of this lane against row SY's joined-9 (and rows RS, CJ lanes), through the
# shared queue (leanq.sh, at most 3 Lean runs machine-wide), pinned toolchain v4.30.0-rc2.
# Never calls lake: LEAN_PATH is built from the shared checkout's package builds; stops if Mathlib's build is missing.
# usage: ./run.sh NAME   (NAME = file stem in this lane; writes NAME.log and appends to runs.log)
D=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/oe-ideal
J=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-9
CJ=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/cj-channel-joins
RS=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/rs-residue-spectrum
L=/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean
[ -d "$L/.lake/packages/mathlib/.lake/build/lib/lean" ] || { echo "run.sh: the shared Mathlib build is missing; nothing run" >&2; exit 3; }
mkdir -p "$D/oleanpath"
LP="$D/oleanpath:$CJ/oleanpath:$RS/oleanpath:$J/oleanpath:$L/.lake/build/lib/lean"
for p in "$L"/.lake/packages/*; do [ -d "$p/.lake/build/lib/lean" ] && LP="$LP:$p/.lake/build/lib/lean"; done
LP="$LP:/Users/ren/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/lib/lean"
LEAN=/Users/ren/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean
n="$1"; start=$(date +%s)
/Users/ren/theories/tmp/round-a-1129/leanq.sh env LEAN_PATH="$LP" "$LEAN" -R "$D" -o "$D/oleanpath/$n.olean" "$D/$n.lean" > "$D/$n.log" 2>&1
code=$?
echo "$n exit $code seconds $(( $(date +%s) - start ))" | tee -a "$D/runs.log"
exit $code
