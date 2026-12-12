#!/usr/bin/env bash
# From the actual Lean state to the records read by the handoff page.
# Optional RETURN_TRACE_LIB holds compiled *dependencies* from these sources.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/return-trace.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
cd "$root/formal"
core="$PWD/.lake/build/lib/lean"
export LEAN_PATH="$tmp:${RETURN_TRACE_LIB:-$tmp}:$core" LEAN_NUM_THREADS=1
compile() {
  local m=$1
  lean -j1 -DwarningAsError=true -R "$here" -o "$tmp/$m.olean" "$here/$m.lean" > "$tmp/$m.log" 2>&1 ||
    { cat "$tmp/$m.log"; return 1; }
  if grep -Eq 'sorryAx|admit' "$tmp/$m.log"; then cat "$tmp/$m.log"; return 1; fi
}
if [[ -z ${RETURN_TRACE_LIB:-} ]]; then
  for m in EncounterTrace EncounterRenewal LearnContact ReturnSupport PlacementTable \
           OtherWrite SignalDeadline DistributedReturn FocusHandoff JointTrace \
           WorkReserve FixedContact WornPaths ReturnPass ReturnPressure; do
    compile "$m"
  done
fi
compile ReturnTrace
compile ReturnMeeting
compile ReturnHistory
cat "$tmp/ReturnHistory.log"
test "$(grep -c 'does not depend on any axioms' "$tmp/ReturnHistory.log")" = 14
if grep -q 'depends on axioms:' "$tmp/ReturnHistory.log"; then exit 1; fi
cat "$tmp/ReturnTrace.log"
test "$(grep -c 'does not depend on any axioms' "$tmp/ReturnTrace.log")" = 17
if grep -q 'depends on axioms:' "$tmp/ReturnTrace.log"; then exit 1; fi
lean -j1 -DwarningAsError=true -R "$here" --run "$here/ReturnTracePage.lean" > "$tmp/rows"
test "$(wc -l < "$tmp/rows")" -eq 36
awk '/^<script id="records" type="text\/plain">$/ {copy=1; next}
     /^<\/script>$/ {copy=0}
     copy {print}' "$here/return-trace.zh.html" > "$tmp/page"
diff -u "$tmp/rows" "$tmp/page"
echo 'ReturnTrace and ReturnHistory passed 17 and 14 axiom checks. All 36 embedded states match Lean.'
