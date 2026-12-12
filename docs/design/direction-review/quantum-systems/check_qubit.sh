#!/usr/bin/env bash
# Reuse compiled dependencies only. No lake build, cache downloads or network.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../../formal"
cache=${1:-$PWD}
if ! cmp -s lean-toolchain "$cache/lean-toolchain" ||
   ! cmp -s lake-manifest.json "$cache/lake-manifest.json" ||
   [[ ! -f "$cache/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Analysis/Matrix/Order.olean" ]]; then
  echo 'Pass the formal directory of a checkout with matching compiled Mathlib.' >&2
  exit 1
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/qubit.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
export LEAN_PATH="$tmp"
for lib in "$cache"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
for mod in Echo Feedback QubitWitness; do
  lean -j1 -DwarningAsError=true -R "$here" -o "$tmp/$mod.olean" "$here/$mod.lean"
done
