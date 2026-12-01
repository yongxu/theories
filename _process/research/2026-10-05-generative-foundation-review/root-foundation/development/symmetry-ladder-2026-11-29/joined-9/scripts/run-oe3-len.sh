#!/bin/bash
# Row OE3: compile one file of this lane against row SY's joined-9 and the lanes of rows RS, CJ, OE,
# through the shared queue (leanq.sh, at most 3 Lean runs machine-wide), pinned toolchain v4.30.0-rc2.
# Never calls lake: LEAN_PATH is built from the shared checkout's package builds; stops if Mathlib's build is missing.
# usage: ./run.sh NAME   (NAME = file stem in this lane; writes NAME.log and appends to runs.log)
D=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/oe3-len
B=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29
L=/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean
[ -d "$L/.lake/packages/mathlib/.lake/build/lib/lean" ] || { echo "run.sh: the shared Mathlib build is missing; nothing run" >&2; exit 3; }
mkdir -p "$D/oleanpath"
LP="$D/oleanpath"
for p in oe2-steps oe2-logic oe2-rate oe2-path oe2-par oe-rate oe-path oe-bound oe-c3 oe-ideal oe-par cj-channel-joins rs-residue-spectrum; do LP="$LP:$B/lanes/$p/oleanpath"; done
LP="$LP:$B/joined-9/oleanpath:$L/.lake/build/lib/lean"
for p in "$L"/.lake/packages/*; do [ -d "$p/.lake/build/lib/lean" ] && LP="$LP:$p/.lake/build/lib/lean"; done
LP="$LP:/Users/ren/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/lib/lean"
LEAN=/Users/ren/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean
n="$1"; start=$(date +%s)
/Users/ren/theories/tmp/round-a-1129/leanq.sh env LEAN_PATH="$LP" "$LEAN" -R "$D" -o "$D/oleanpath/$n.olean" "$D/$n.lean" > "$D/$n.log" 2>&1
code=$?
echo "$n exit $code seconds $(( $(date +%s) - start ))" | tee -a "$D/runs.log"
exit $code
