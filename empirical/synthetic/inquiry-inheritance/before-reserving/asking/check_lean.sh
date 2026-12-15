#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../../formal"
deps=$PWD
if [[ ! -d "$deps/.lake/packages/mathlib/.lake/build/lib/lean" ]]; then
  deps="$(dirname "$(git rev-parse --path-format=absolute --git-common-dir)")/formal"
  cmp lean-toolchain "$deps/lean-toolchain"
  cmp lake-manifest.json "$deps/lake-manifest.json"
fi
test -d "$deps/.lake/packages/mathlib/.lake/build/lib/lean"
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
mkdir -p "$out/Dao/Core"
export LEAN_PATH="$out" LEAN_NUM_THREADS=1
for lib in "$deps"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$lib" ]]; then export LEAN_PATH="$LEAN_PATH:$lib"; fi
done
src=$(cd ../docs/design/direction-review/inquiry-inheritance && pwd)
lean -j1 -DwarningAsError=true -R "$src" -o "$out/Stake.olean" "$src/Stake.lean" >"$out/Stake.log" ||
  { cat "$out/Stake.log" >&2; exit 1; }
for module in Meta Arithmetic Unfolding Observation; do
  lean -j1 -R . -o "$out/Dao/Core/$module.olean" "Dao/Core/$module.lean"
done
lean -j1 -DwarningAsError=true -R "$here" -o "$out/Reopening.olean" "$here/Reopening.lean" |
  tee "$out/verification.log"
awk '/^theorem / {print $2}' "$here/Reopening.lean" | sort > "$out/declared"
sed -nE "s/^'Reopening\.([a-zA-Z]+)' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])$/\1/p" "$out/verification.log" |
  sort > "$out/verified"
test -s "$out/declared"
diff -u "$out/declared" "$out/verified"
test "$(wc -l < "$out/verification.log")" -eq "$(wc -l < "$out/declared")"
