#!/bin/bash
# Run from a theories checkout with its pinned toolchain and mathlib cache.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:-$here/../../..}/formal"
temp=$(mktemp -d)
trap 'rm -r -- "$temp"' EXIT
mkdir -p "$temp/Dao/Core"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$temp:$(lake env printenv LEAN_PATH)"
lean --version
for name in Arithmetic Meta Unfolding Observation LocalRegeneration; do
  lean -j1 -DwarningAsError=true -R . -o "$temp/Dao/Core/$name.olean" "Dao/Core/$name.lean"
  printf 'compiled Dao.Core.%s\n' "$name"
done
lean -j1 -DwarningAsError=true "$here/LocalPeriod.lean" | tee "$temp/local"
for name in returns rise balance bound three unforced innerLaw fivePeriod continues sharp once necessary; do
  grep -Fxq "'LocalPeriod.$name' does not depend on any axioms" "$temp/local"
done
printf 'Verified 12 local results without axioms.\n'
lean -j1 -DwarningAsError=true "$here/DrivenLine.lean" | tee "$temp/axioms"
for name in balance budget atOrigin eventual unforced finiteReader noConverse; do
  grep -Fxq "'DrivenLine.$name' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temp/axioms"
done
printf 'Verified 7 declarations against the expected axiom list.\n'
