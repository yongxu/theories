#!/usr/bin/env bash
# Rebuild only the imported core and this investigation in a temporary tree.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$here/../.." && pwd)
cd "$base/../../../formal"
tmp=$(mktemp -d "${TMPDIR:-/tmp}/change-check.XXXXXXXX")
trap 'rm -r -- "$tmp"' EXIT
mkdir -p "$tmp/Dao/Core"
export LEAN_NUM_THREADS=1 LEAN_PATH="$tmp"
compile() {
  local folder="$1" name
  shift
  for name in "$@"; do
    printf 'checking %s\n' "$name"
    lean -j1 -DwarningAsError=true -R "$folder" -o "$tmp/$name.olean" "$folder/$name.lean"
  done
}
compile "$PWD" Dao/Core/{Meta,Arithmetic,Unfolding,Observation,Persistence,Composition}
compile "$PWD" Dao/Core/{Openness,Boundaries,SituationOperator,SurgicalIntervention,ScaleUnit}
compile "$PWD" Dao/Core/{AttentionAndCompression,CausalCompression,Continuation,Guarantee,Handoff}
compile "$PWD" Dao/Core/{JointKernel,Unit,LandedCatch}
compile "$base" ProofAudit
compile "$here" Power Decision Front Branches Ball Continue Records Policy When Fishery Fork Limits Separation Histories Check
