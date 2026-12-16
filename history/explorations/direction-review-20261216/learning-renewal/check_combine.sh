#!/usr/bin/env bash
# Local, focused proof check. The optional path supplies compiled Mathlib packages only.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
if [[ $# -eq 1 ]]; then packages=$(cd "$1" && pwd); fi
cd "$here/../../../../formal"
packages=${packages:-"$PWD/.lake/packages"}
test -d "$packages/mathlib/.lake/build/lib/lean/Mathlib" || {
  echo "Supply the path to a built formal/.lake/packages for this Lean version." >&2
  exit 2
}
mkdir -p .lake
tmp=$(mktemp -d "$PWD/.lake/combine-check.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/Dao/Core"
export LEAN_NUM_THREADS=1 LEAN_PATH="$tmp"
for dir in "$packages"/*/.lake/build/lib/lean; do
  if [[ -d "$dir" ]]; then LEAN_PATH="$LEAN_PATH:$dir"; fi
done
for core in Meta Arithmetic Unfolding Observation; do
  lean -j1 -DwarningAsError=true -R . -o "$tmp/Dao/Core/$core.olean" "Dao/Core/$core.lean"
done
lean -j1 -DwarningAsError=true -R "$here" -o "$tmp/Combine.olean" "$here/Combine.lean" | tee "$tmp/log"
for name in compatible distinctLosses; do
  grep -Fxq "'Combine.$name' does not depend on any axioms" "$tmp/log"
done
for name in reask calibration secondProbe gainFloor bothNeeded recover indispensable leastRepair installed physicalBlock pivot; do
  grep -Fxq "'Combine.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$tmp/log" || {
    echo "Review the axiom report for Combine.$name" >&2
    exit 1
  }
done
