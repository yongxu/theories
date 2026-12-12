#!/usr/bin/env bash
# Compile the contact traces and this learning example only. Pass an existing
# Dao.Core build directory as the first argument in a linked checkout.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$src/../../.." && pwd)
cd "$root/formal"
build=${1:-"$PWD/.lake/build/lib/lean"}
if [[ ! -f "$build/Dao/Core/LocalRegeneration.olean" || ! -f "$build/Dao/Core/Continuation.olean" ]]; then
  echo "Build Dao.Core.LocalRegeneration and Dao.Core.Continuation in formal first." >&2
  exit 1
fi
tmp=$(mktemp -d "${TMPDIR:-/tmp}/contact-learning.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
export LEAN_PATH="$tmp:$build"
for unit in EncounterTrace EncounterRenewal LearnContact CarryContact ContactChecks; do
  log="$tmp/$unit.log"
  lean -j1 -DwarningAsError=true -R "$src" -o "$tmp/$unit.olean" "$src/$unit.lean" | tee "$log"
  if grep -Fq 'depends on axioms:' "$log"; then
    echo "Unexpected dependency in $unit" >&2
    exit 1
  fi
  expected=$(grep -c '^#print axioms ' "$src/$unit.lean")
  test "$expected" -gt 0
  test "$(grep -c 'does not depend on any axioms' "$log")" -eq "$expected"
done
