#!/usr/bin/env bash
# Check only this proof and its two local dependencies, in a temporary output tree.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../formal"
base=$(cd .. && pwd)
src="$base/docs/design/direction-review/inquiry-inheritance"
deps=$PWD
if [[ ! -d "$deps/.lake/packages/mathlib/.lake/build/lib/lean" ]]; then
  deps="$(dirname "$(git rev-parse --path-format=absolute --git-common-dir)")/formal"
  cmp lean-toolchain "$deps/lean-toolchain"
  cmp lake-manifest.json "$deps/lake-manifest.json"
fi
test -d "$deps/.lake/packages/mathlib/.lake/build/lib/lean"
out=$(mktemp -d)
trap 'rm -r -- "$out"' EXIT
export LEAN_PATH="$out" LEAN_NUM_THREADS=1
for lib in "$deps"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ -d "$lib" ]]; then export LEAN_PATH="$LEAN_PATH:$lib"; fi
done
for file in Stake Feedback; do
  lean -j1 -DwarningAsError=true -R "$src" -o "$out/$file.olean" "$src/$file.lean" > "$out/$file.log" ||
    { cat "$out/$file.log" >&2; exit 1; }
done
lean -j1 -DwarningAsError=true -R "$here" -o "$out/LastChance.olean" "$here/LastChance.lean" |
  tee "$out/check.log"
awk '/^theorem /{print $2}' "$here/LastChance.lean" | sort > "$out/declared"
sed -nE "s/^'LastChance\\.([a-zA-Z]+)' (does not depend on any axioms|depends on axioms: \\[(propext|Classical\\.choice|Quot\\.sound)(, (propext|Classical\\.choice|Quot\\.sound))*\\])$/\\1/p" "$out/check.log" |
  sort > "$out/verified"
test -s "$out/declared"
diff -u "$out/declared" "$out/verified"
test "$(wc -l < "$out/check.log")" -eq "$(wc -l < "$out/declared")"
