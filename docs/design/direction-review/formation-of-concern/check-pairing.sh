#!/bin/sh
# Compile both rounds in a fresh directory with the repository toolchain.
set -eu
cd "$(dirname "$0")"
ELAN_TOOLCHAIN=$(cat ../../../../formal/lean-toolchain)
export ELAN_TOOLCHAIN
out=$(mktemp -d)
trap 'rm -f "$out"/*.olean "$out/axioms"; rmdir "$out"' EXIT
export LEAN_PATH="$out"
for name in Choice Encounter Joint Evidence Collision Pairing Faces Control RevisionCost Crossing Intervention Correction Access
do
  lean -DwarningAsError=true -o "$out/$name.olean" "$name.lean"
done
for check in Check CheckPairing
do
  lean -DwarningAsError=true "$check.lean" > "$out/axioms" || { cat "$out/axioms"; exit 1; }
  cat "$out/axioms"
  if grep -q 'sorryAx' "$out/axioms"; then exit 1; fi
done
