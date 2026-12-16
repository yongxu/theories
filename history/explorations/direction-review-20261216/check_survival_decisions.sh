#!/usr/bin/env bash
# One intact archived dependency. Do not switch the working tree or import
# the archive into Dao. Requires this repository's local archive/v1-final.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
tmp=$(mktemp -d "${TMPDIR:-/tmp}/survival-decisions.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir "$tmp/ProbabilityCore"
archive=archive/v1-final:experiments/integrated-correction/general-framework/generative-basis/lean
old="$tmp/ProbabilityCore/FiniteProbKrylov.lean"
git -C "$root" show "$archive/probability-core/ProbabilityCore/FiniteProbKrylov.lean" > "$old"
test "$(git -C "$root" hash-object "$old")" = f00d27b24fd3da0ba21313d141d2dc8d55d806e0
cd "$root/formal"
paths=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$tmp:$paths"
lean -j1 -R "$tmp" -o "$tmp/ProbabilityCore/FiniteProbKrylov.olean" "$old"
for m in InformationGap DecisionSufficiency SurvivalDecisions; do
  lean -j1 -DwarningAsError=true -R "$here" -o "$tmp/$m.olean" "$here/$m.lean" | tee "$tmp/$m.log"
  if grep -Eq 'sorryAx|admit' "$tmp/$m.log"; then exit 1; fi
  test "$(grep -cE '(does not depend on any axioms|depends on axioms:)' "$tmp/$m.log")" = \
    "$(grep -c '^#print axioms ' "$here/$m.lean")"
done
