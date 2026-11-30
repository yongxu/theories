#!/bin/bash
# Row RS: compile one file of the lane against row SY's joined-9, through the round's queue, pinned toolchain.
# usage: run.sh NAME   (NAME = file stem in this lane)
D=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/lanes/rs-residue-spectrum
J=/Users/ren/theories/tmp/symmetry-ladder-2026-11-29/joined-9
L=/Users/ren/theories/experiments/integrated-correction/general-framework/generative-basis/lean
mkdir -p "$D/oleanpath"
cd "$L"
LP="$D/oleanpath:$J/oleanpath:$(lake +leanprover/lean4:v4.30.0-rc2 env printenv LEAN_PATH)"
LEAN=/Users/ren/.elan/toolchains/leanprover--lean4---v4.30.0-rc2/bin/lean
n="$1"; start=$(date +%s)
/Users/ren/theories/tmp/round-a-1129/leanq.sh env LEAN_PATH="$LP" "$LEAN" -R "$D" -o "$D/oleanpath/$n.olean" "$D/$n.lean" > "$D/$n.log" 2>&1
code=$?
echo "$n exit $code seconds $(( $(date +%s) - start ))" | tee -a "$D/runs.log"
exit $code
